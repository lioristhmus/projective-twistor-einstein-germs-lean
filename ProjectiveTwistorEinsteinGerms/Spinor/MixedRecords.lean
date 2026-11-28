module

public import ProjectiveTwistorEinsteinGerms.Curvature.Converse
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Literal mixed component records and the original tensor-product inputs

This is an equivalence on every tensor, not just on pure tensors. Each component
is the source's slot-count component, with no binomial or factorial rescaling.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Spinor

open Module TensorProduct

variable (R : Type*) [CommRing R]

def symmetricBasis (n : ℕ) : Basis (Fin (n + 1)) R (symmetricForms R n) :=
  Basis.ofEquivFun (recordLinearEquiv R n)

theorem symmetricBasis_repr (n : ℕ) (ψ : symmetricForms R n) (k : Fin (n + 1)) :
    (symmetricBasis R n).repr ψ k = generalRecord R ψ k :=
  rfl

def mixedRecordLinearEquiv (n m : ℕ) :
    MixedInput R n m ≃ₗ[R] ((Fin (n + 1) × Fin (m + 1)) → R) :=
  ((symmetricBasis R n).tensorProduct (symmetricBasis R m)).equivFun

theorem mixedRecordLinearEquiv_apply (n m : ℕ) (U : MixedInput R n m)
    (a : Fin (n + 1)) (j : Fin (m + 1)) :
    mixedRecordLinearEquiv R n m U (a, j) = mixedComponent R n m a j U := by
  have h : (LinearMap.proj (a, j)).comp (mixedRecordLinearEquiv R n m).toLinearMap =
      mixedComponent R n m a j := by
    apply TensorProduct.ext'
    intro ψ φ
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe,
      mixedRecordLinearEquiv, Basis.equivFun_apply, Basis.tensorProduct_repr_tmul_apply,
      symmetricBasis_repr, mixedComponent_tmul, smul_eq_mul]
    exact mul_comm _ _
  exact congrArg (fun f => f U) h

theorem mixedComponent_inverse (n m : ℕ)
    (u : (Fin (n + 1) × Fin (m + 1)) → R) (a : Fin (n + 1)) (j : Fin (m + 1)) :
    mixedComponent R n m a j ((mixedRecordLinearEquiv R n m).symm u) = u (a, j) := by
  rw [← mixedRecordLinearEquiv_apply, LinearEquiv.apply_symm_apply]

theorem mixedComponent_ext {n m : ℕ} {U V : MixedInput R n m}
    (h : ∀ a j, mixedComponent R n m a j U = mixedComponent R n m a j V) : U = V := by
  apply (mixedRecordLinearEquiv R n m).injective
  funext k
  rcases k with ⟨a, j⟩
  simpa only [mixedRecordLinearEquiv_apply] using h a j

theorem mixedComponent_comm (n m : ℕ) (U : MixedInput R n m)
    (a : Fin (n + 1)) (j : Fin (m + 1)) :
    mixedComponent R m n j a
      (TensorProduct.comm R (symmetricForms R n) (symmetricForms R m) U) =
        mixedComponent R n m a j U := by
  have h : (mixedComponent R m n j a).comp
      (TensorProduct.comm R (symmetricForms R n) (symmetricForms R m)).toLinearMap =
        mixedComponent R n m a j := by
    apply TensorProduct.ext'
    intro ψ φ
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      mixedComponent_tmul]
    exact mul_comm _ _
  exact congrArg (fun f => f U) h

theorem existsUnique_mixedRecord (n m : ℕ)
    (u : (Fin (n + 1) × Fin (m + 1)) → R) :
    ∃! U : MixedInput R n m, ∀ a j, mixedComponent R n m a j U = u (a, j) := by
  refine ⟨(mixedRecordLinearEquiv R n m).symm u, mixedComponent_inverse R n m u, ?_⟩
  intro U hU
  apply (mixedRecordLinearEquiv R n m).injective
  rw [LinearEquiv.apply_symm_apply]
  funext k
  exact (mixedRecordLinearEquiv_apply R n m U k.1 k.2).trans (hU k.1 k.2)

end ProjectiveTwistorEinsteinGerms.Spinor
