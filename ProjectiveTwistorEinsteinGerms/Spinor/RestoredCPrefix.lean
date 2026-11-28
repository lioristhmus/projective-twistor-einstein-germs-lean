module

public import ProjectiveTwistorEinsteinGerms.Spinor.ABCRestoredPrefix

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.RestoredCPrefix

open FixedTangent Spinor MvPolynomial ActualABCAssembly
open BiTensorDiagonal BiOpeningAlgebra BiSpinSwap
open scoped BigOperators

/-- Literal original free-index sum of a full restored C family.
Both raw lower factors retain their original signs and coefficient ONE. -/
theorem C_prefix (n m : ℕ) (F : Index → MixedInput ℂ n m) (a : Index) :
    (∑ c : SpinIndex, ∑ d : SpinIndex,
      C (X c) * X d * jointDiagonal (n + 1) (m + 1) (restoreC n m (F (c, d)) a)) =
      lowerLeft (lowerRight
        (∑ c : SpinIndex, ∑ d : SpinIndex, C (X c) * X d * jointDiagonal n m (F (c, d))) a.2) a.1 := by
  rcases a with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_two, restoreC, TensorLowerNorm.joint_lower,
      TensorRightLowerNorm.joint_rightLower, lowerLeft, lowerRight] <;> ring

end ProjectiveTwistorEinsteinGerms.RestoredCPrefix
end
