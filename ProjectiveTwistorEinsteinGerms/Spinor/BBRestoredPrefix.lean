module

public import ProjectiveTwistorEinsteinGerms.Spinor.ABCRestoredPrefix

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.BBRestoredPrefix

open FixedTangent Spinor MvPolynomial ActualABCAssembly TensorUpperIsometry
open BiTensorDiagonal BiTensorDifferentiation BiOpeningAlgebra BiSpinSwap BiOutputTransfer
open ActualSecondOpening QuadraticAlternatingAction
open scoped BigOperators

private theorem derivativeLeft_X_mul (a b : SpinIndex) (P : BiPoly) :
    derivativeLeft a (X b * P) = X b * derivativeLeft a P := by
  unfold derivativeLeft
  induction P using MvPolynomial.induction_on' with
  | monomial d p =>
      simp only [X, monomial_mul_monomial, one_mul, liftCoefficients_monomial]
  | add P Q hP hQ =>
      simp only [mul_add, map_add, hP, hQ]

/-- Original restored B, with its native order of the independent
spin factors. The coefficient-one free-index sum is exactly the local
transferLeft followed by the original primed raw lower. -/
theorem B_prefix (n m : ℕ) (F : Index → MixedInput ℂ (n + 2) m) (a : Index) :
    (∑ c : SpinIndex, ∑ d : SpinIndex,
      C (X c) * X d * jointDiagonal (n + 1) (m + 1) (restoreB n m (F (c, d)) a)) =
      lowerRight (transferLeft (n + 2)
        (fun c => contractRight (fun d => jointDiagonal (n + 2) m (F (c, d)))) a.1) a.2 := by
  rcases a with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_two, restoreB, TensorRightLowerNorm.joint_rightLower, joint_leftUpper,
      BiOutputTransfer.leftNormalized_single, transferLeft, contractLeft,
      contractRight, lowerRight, map_add, derivativeLeft_X_mul, complex_smul] <;> ring

end ProjectiveTwistorEinsteinGerms.BBRestoredPrefix
end
