module

public import ProjectiveTwistorEinsteinGerms.Spinor.BiContractionSeparation
public import ProjectiveTwistorEinsteinGerms.Spinor.BiOpeningAlgebra
public import ProjectiveTwistorEinsteinGerms.Spinor.TensorRightLowerNorm
public import Mathlib.Algebra.MvPolynomial.Equiv

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.BiSpinSwap

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open BiTensorDiagonal BiTensorDifferentiation BiTensorSeparation
open NormalizedContractionDiagram ActualContractionTensor BiContractionSeparation
open AveragedTensorDiagonal TensorProductNorm BiOpeningAlgebra
open scoped BigOperators

/-- Exchange the two independent spin-variable layers, without identifying them. -/
def flip : BiPoly ≃ₐ[ℂ] BiPoly := commAlgEquiv ℂ SpinIndex SpinIndex

theorem flip_involutive (P : BiPoly) : flip (flip P) = P := by
  have h : flip.symm = flip := rfl
  simpa only [h] using flip.symm_apply_apply P

theorem flip_leftLift (P : Poly) : flip (leftLift P) = primedLift P :=
  commAlgEquiv_C P

theorem flip_primedLift (P : Poly) : flip (primedLift P) = leftLift P := by
  rw [← flip_leftLift, flip_involutive]

theorem flip_separate (P Q : Poly) : flip (separate P Q) = separate Q P := by
  simp only [separate, map_mul, flip_leftLift, flip_primedLift]
  exact mul_comm _ _

theorem separate_linear_ext (f g : BiPoly →ₗ[ℂ] BiPoly)
    (h : ∀ P Q : Poly, f (separate P Q) = g (separate P Q)) : f = g := by
  apply LinearMap.ext
  intro P
  induction P using MvPolynomial.induction_on' with
  | monomial d P =>
    rw [monomial_separate]
    exact h P (monomial d 1)
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ]

theorem flip_leftNormalized (n : ℕ) (w : List SpinIndex) (P : BiPoly) :
    flip (leftNormalized n w P) = rightNormalized n w (flip P) := by
  suffices h : flip.toLinearMap.comp (leftNormalized n w) =
      (rightNormalizedLinear n w).comp flip.toLinearMap by
    have he := congrArg (fun f : BiPoly →ₗ[ℂ] BiPoly => f P) h
    change flip (leftNormalized n w P) = rightNormalizedLinear n w (flip P) at he
    simpa only [rightNormalizedLinear_apply] using he
  apply separate_linear_ext
  intro f g
  change flip (leftNormalized n w (separate f g)) = rightNormalizedLinear n w (flip (separate f g))
  rw [rightNormalizedLinear_apply, leftNormalized_separate, flip_separate,
    flip_separate, rightNormalized_separate]

theorem flip_rightNormalized (n : ℕ) (w : List SpinIndex) (P : BiPoly) :
    flip (rightNormalized n w P) = leftNormalized n w (flip P) := by
  have h := flip_leftNormalized n w (flip P)
  rw [flip_involutive] at h
  have h' := congrArg flip h
  simpa only [flip_involutive] using h'.symm

theorem flip_monomial_monomial (d e : SpinIndex →₀ ℕ) (c : ℂ) :
    flip (monomial d (monomial e c)) = monomial e (monomial d c) := by
  exact AddMonoidAlgebra.commAlgEquiv_single_single (R := ℂ) d e c

/-- The exchange is the ORIGINAL tensor-product commutor on every mixed input. -/
theorem flip_joint (n m : ℕ) (U : MixedInput ℂ n m) :
    flip (jointDiagonal n m U) = jointDiagonal m n (TensorRightLowerNorm.swap n m U) := by
  rw [← arrayDiagonal_actual, ← arrayDiagonal_actual]
  simp only [arrayDiagonal, map_sum, flip_monomial_monomial]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  rw [TensorRightLowerNorm.swap_components]

theorem flip_jointValue {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (F : Fin a → BiPoly) :
    flip (jointValue D E p q F) = jointValue E D q p (fun v => flip (F v)) := by
  simp only [jointValue, map_sum, map_smul, map_prod, flip_leftNormalized, flip_rightNormalized]
  simp_rw [← normalized_commute]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro s _
  rw [mul_comm (alternatingWeight s) (alternatingWeight t)]

theorem flip_update {a : ℕ} (F : Fin a → BiPoly) (v : Fin a) (G : BiPoly) :
    (fun i => flip (Function.update F v G i)) = Function.update (fun i => flip (F i)) v (flip G) := by
  funext i
  by_cases hi : i = v <;> simp [Function.update, hi]

def contractRight (T : SpinIndex → BiPoly) : BiPoly := X 0 * T 0 + X 1 * T 1

def lowerRight (P : BiPoly) (c : SpinIndex) : BiPoly :=
  if c = 0 then -(X 1 * P) else X 0 * P

theorem flip_contractLeft (T : SpinIndex → BiPoly) :
    flip (contractLeft T) = contractRight (fun c => flip (T c)) := by
  simp only [contractLeft, contractRight, map_add, map_mul, flip, commAlgEquiv_C_X]

theorem flip_lowerLeft (P : BiPoly) (c : SpinIndex) :
    flip (lowerLeft P c) = lowerRight (flip P) c := by
  by_cases hc : c = 0 <;>
    simp [lowerLeft, lowerRight, hc, flip]

end ProjectiveTwistorEinsteinGerms.BiSpinSwap
end
