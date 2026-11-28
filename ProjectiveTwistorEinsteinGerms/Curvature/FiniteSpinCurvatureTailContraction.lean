module

public import ProjectiveTwistorEinsteinGerms.Spinor.FiniteBiTensorPullback
public import ProjectiveTwistorEinsteinGerms.Curvature.FiniteSpinOriginalChiralContraction

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FiniteSpinCurvatureTailContraction

open FixedTangent SpinConnectionAlgebra FullSpinGroup NestedFreeProjection ChiralCurvatureAction
open FiniteBiTensorPullback FiniteSpinOriginalChiralContraction
open scoped BigOperators

theorem sum_sum_assignments {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (F : ((α ⊕ β) → SpinIndex) → ℂ) :
    (∑ q : (α ⊕ β) → SpinIndex,F q) =
      ∑ u : α → SpinIndex,∑ v : β → SpinIndex,F (Sum.elim u v) := by
  calc
    _ = ∑ p : (α → SpinIndex) × (β → SpinIndex),
        F ((Equiv.sumArrowEquivProdArrow α β SpinIndex).symm p) :=
      Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow α β SpinIndex) _ _ (fun q => by simp)
    _ = _ := Fintype.sum_prod_type _

variable {ι κ : Type*}

/-- Only the original four curvature slots are contracted;ALL kappa slots remain. -/
def tailContraction : BiArray ι (κ ⊕ Fin 4) →ₗ[ℂ] BiArray ι κ where
  toFun T u p := contraction (fun z => T u (Sum.elim p z))
  map_add' T S := by
    funext u p
    exact contraction.map_add (fun z => T u (Sum.elim p z)) (fun z => S u (Sum.elim p z))
  map_smul' c T := by
    funext u p
    exact contraction.map_smul c (fun z => T u (Sum.elim p z))

theorem tailContraction_apply (T : BiArray ι (κ ⊕ Fin 4))
    (u : ι → SpinIndex) (p : κ → SpinIndex) :
    tailContraction T u p = contraction (fun z => T u (Sum.elim p z)) := rfl

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Genuine finite Spin invariance of the curvature tail;the derivative B kernel remains. -/
theorem tailContraction_biPullback (A : SpinMatrix) (B : Factor) (T : BiArray ι (κ ⊕ Fin 4)) :
    tailContraction (biPullback A (B : SpinMatrix) T) =
      biPullback A (B : SpinMatrix) (tailContraction T) := by
  classical
  funext u p
  have he : (fun z : Fin 4 → SpinIndex => biPullback A (B : SpinMatrix) T u (Sum.elim p z)) =
      ∑ v : ι → SpinIndex,∑ w : κ → SpinIndex,
        ((∏ i : ι,A (v i) (u i)) * (∏ j : κ,B (w j) (p j))) •
          fourPullback (B : SpinMatrix) (fun q => T v (Sum.elim w q)) := by
    funext z
    simp only [biPullback_apply,sum_sum_assignments,Fintype.prod_sum_type,
      Sum.elim_inl,Sum.elim_inr,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      fourPullback,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _hv
    apply Finset.sum_congr rfl
    intro w _hw
    apply Finset.sum_congr rfl
    intro q _hq
    ring
  simpa only [map_sum,map_smul,smul_eq_mul,contraction_factor,
    tailContraction_apply,biPullback_apply] using congrArg contraction he

end ProjectiveTwistorEinsteinGerms.FiniteSpinCurvatureTailContraction
