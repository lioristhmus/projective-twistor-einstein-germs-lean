module

public import ProjectiveTwistorEinsteinGerms.Spinor.GeneralRecords
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Algebra.Algebra.Bilinear

/-!
# The source's two independent tensor-product free inputs

Both symmetric covariant factors are actual multilinear input spaces. The
mixed components are induced bilinearly on their tensor product. The zero-degree
scalar factors are removed by proved linear equivalences, connecting the source's
`W₀⁺/W₀⁻` to the previously constructed Einstein curvature without extra assumptions.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Spinor

open FixedTangent TensorProduct

variable (R : Type*) [CommRing R]

abbrev MixedInput (n m : ℕ) := symmetricForms R n ⊗[R] symmetricForms R m
abbrev FreePlus (r : ℕ) := MixedInput R (r + 4) r
abbrev FreeMinus (r : ℕ) := MixedInput R r (r + 4)
abbrev FreeLists := (r : ℕ) → FreePlus R r × FreeMinus R r

def componentEvaluation (n : ℕ) (k : Fin (n + 1)) : symmetricForms R n →ₗ[R] R :=
  (LinearMap.proj k).comp (recordLinearEquiv R n).toLinearMap

def mixedComponent (n m : ℕ) (a : Fin (n + 1)) (j : Fin (m + 1)) :
    MixedInput R n m →ₗ[R] R :=
  TensorProduct.lift ((LinearMap.mul R R).compl₁₂
    (componentEvaluation R n a) (componentEvaluation R m j))

theorem mixedComponent_tmul (n m : ℕ) (a : Fin (n + 1)) (j : Fin (m + 1))
    (ψ : symmetricForms R n) (φ : symmetricForms R m) :
    mixedComponent R n m a j (ψ ⊗ₜ[R] φ) = generalRecord R ψ a * generalRecord R φ j :=
  rfl

def formEvaluation (n : ℕ) (ξ : Space R) : symmetricForms R n →ₗ[R] R where
  toFun ψ := ψ.val (fun _ => ξ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Actual diagonal evaluation used by the source's evaluation norm. -/
def mixedEvaluation (n m : ℕ) (ξ π : Space R) : MixedInput R n m →ₗ[R] R :=
  TensorProduct.lift ((LinearMap.mul R R).compl₁₂
    (formEvaluation R n ξ) (formEvaluation R m π))

theorem mixedEvaluation_tmul (n m : ℕ) (ξ π : Space R)
    (ψ : symmetricForms R n) (φ : symmetricForms R m) :
    mixedEvaluation R n m ξ π (ψ ⊗ₜ[R] φ) =
      ψ.val (fun _ => ξ) * φ.val (fun _ => π) :=
  rfl

def zeroFormLinearEquiv : symmetricForms R 0 ≃ₗ[R] R :=
  (recordLinearEquiv R 0).trans (LinearEquiv.funUnique (Fin 1) R R)

def plusZeroLinearEquiv : FreePlus R 0 ≃ₗ[R] SymmetricFour R :=
  (TensorProduct.congr (LinearEquiv.refl R (SymmetricFour R)) (zeroFormLinearEquiv R)).trans
    (TensorProduct.rid R (SymmetricFour R))

def minusZeroLinearEquiv : FreeMinus R 0 ≃ₗ[R] SymmetricFour R :=
  (TensorProduct.congr (zeroFormLinearEquiv R) (LinearEquiv.refl R (SymmetricFour R))).trans
    (TensorProduct.lid R (SymmetricFour R))

theorem plusZero_record (U : FreePlus R 0) (k : Fin 5) :
    record (plusZeroLinearEquiv R U) k = mixedComponent R 4 0 k 0 U := by
  have h : ((LinearMap.proj k).comp (fourRecordLinearEquiv R).toLinearMap).comp
      (plusZeroLinearEquiv R).toLinearMap = mixedComponent R 4 0 k 0 := by
    apply TensorProduct.ext'
    intro ψ φ
    simp [plusZeroLinearEquiv, zeroFormLinearEquiv, mixedComponent_tmul,
      fourRecordLinearEquiv, recordLinearEquiv, generalRecord_four,
      LinearEquiv.funUnique_apply, mul_comm]
    exact congrArg (fun f : Fin 5 → R => f k)
      ((fourRecordLinearEquiv R).map_smul (generalRecord R φ 0) ψ)
  exact congrArg (fun f => f U) h

theorem minusZero_record (U : FreeMinus R 0) (k : Fin 5) :
    record (minusZeroLinearEquiv R U) k = mixedComponent R 0 4 0 k U := by
  have h : ((LinearMap.proj k).comp (fourRecordLinearEquiv R).toLinearMap).comp
      (minusZeroLinearEquiv R).toLinearMap = mixedComponent R 0 4 0 k := by
    apply TensorProduct.ext'
    intro ψ φ
    simp [minusZeroLinearEquiv, zeroFormLinearEquiv, mixedComponent_tmul,
      fourRecordLinearEquiv, recordLinearEquiv, generalRecord_four,
      LinearEquiv.funUnique_apply]
    exact congrArg (fun f : Fin 5 → R => f k)
      ((fourRecordLinearEquiv R).map_smul (generalRecord R ψ 0) φ)
  exact congrArg (fun f => f U) h

def freeZeroCurvature (Uplus : FreePlus ℂ 0) (Uminus : FreeMinus ℂ 0) (Λ : ℂ) :
    OrderZeroCurvature.Tensor :=
  OrderZeroCurvature.einstein (plusZeroLinearEquiv ℂ Uplus) (minusZeroLinearEquiv ℂ Uminus) Λ

theorem ricci_freeZeroCurvature (Uplus : FreePlus ℂ 0) (Uminus : FreeMinus ℂ 0)
    (Λ : ℂ) (b c : Index) :
    OrderZeroCurvature.ricci (freeZeroCurvature Uplus Uminus Λ) b c = Λ * metric b c :=
  OrderZeroCurvature.ricci_einstein _ _ Λ b c

theorem readPlus_freeZeroCurvature (Uplus : FreePlus ℂ 0) (Uminus : FreeMinus ℂ 0)
    (Λ : ℂ) (a b c d : SpinIndex) :
    OrderZeroCurvature.readPlus (OrderZeroCurvature.weylPart Λ
      (freeZeroCurvature Uplus Uminus Λ)) a b c d =
      mixedComponent ℂ 4 0 (countIndex a b c d) 0 Uplus := by
  rw [freeZeroCurvature, OrderZeroCurvature.readPlus_einstein, component_eq_record,
    plusZero_record]

theorem readMinus_freeZeroCurvature (Uplus : FreePlus ℂ 0) (Uminus : FreeMinus ℂ 0)
    (Λ : ℂ) (a b c d : SpinIndex) :
    OrderZeroCurvature.readMinus (OrderZeroCurvature.weylPart Λ
      (freeZeroCurvature Uplus Uminus Λ)) a b c d =
      mixedComponent ℂ 0 4 0 (countIndex a b c d) Uminus := by
  rw [freeZeroCurvature, OrderZeroCurvature.readMinus_einstein, component_eq_record,
    minusZero_record]

theorem freeZeroCurvature_inputs_injective {Uplus Vplus : FreePlus ℂ 0}
    {Uminus Vminus : FreeMinus ℂ 0} {Λ Μ : ℂ}
    (h : freeZeroCurvature Uplus Uminus Λ = freeZeroCurvature Vplus Vminus Μ) :
    Uplus = Vplus ∧ Uminus = Vminus ∧ Λ = Μ := by
  obtain ⟨hp, hm, hΛ⟩ := OrderZeroCurvature.einstein_inputs_injective h
  exact ⟨(plusZeroLinearEquiv ℂ).injective hp, (minusZeroLinearEquiv ℂ).injective hm, hΛ⟩

end ProjectiveTwistorEinsteinGerms.Spinor
