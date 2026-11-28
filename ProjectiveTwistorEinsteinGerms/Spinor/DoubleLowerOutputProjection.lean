module

public import ProjectiveTwistorEinsteinGerms.Spinor.DoubleLowerOuterMass

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.DoubleLowerOutputProjection

open FixedTangent Spinor BiTensorDiagonal ActualChosenFactorTransfer TensorUpperIsometry
open BiOpeningAlgebra BiSpinSwap BiOutputTransfer

/-- The two original raw lower output inclusions, on a full mixed tensor. -/
def lowerBoth (n m : ℕ) (S : MixedInput ℂ n m) (a b : SpinIndex) : MixedInput ℂ (n + 1) (m + 1) :=
  TensorLowerNorm.lower n (m + 1) (TensorRightLowerNorm.rightLower n m S b) a

/-- Literal original alternating normalized slot coefficient. These small
definitions retain the original (q+1)/(q+2) normalization. -/
def stripTensorLeft (n m : ℕ) (T : SpinIndex → MixedInput ℂ (n + 1) m) : MixedInput ℂ n m :=
  (((n + 1 : ℕ) : ℂ) / ((n + 2 : ℕ) : ℂ)) • (leftUpper n m (T 1) 0 - leftUpper n m (T 0) 1)

def stripTensorRight (n m : ℕ) (T : SpinIndex → MixedInput ℂ n (m + 1)) : MixedInput ℂ n m :=
  (((m + 1 : ℕ) : ℂ) / ((m + 2 : ℕ) : ℂ)) • (rightUpper n m (T 1) 0 - rightUpper n m (T 0) 1)

theorem stripTensorLeft_joint (n m : ℕ) (T : SpinIndex → MixedInput ℂ (n + 1) m) :
    jointDiagonal n m (stripTensorLeft n m T) =
      stripLeft (n + 1) (fun a => jointDiagonal (n + 1) m (T a)) :=
  OppositeOutputProjection.actual_strip_left_joint n m T

theorem stripTensorRight_joint (n m : ℕ) (T : SpinIndex → MixedInput ℂ n (m + 1)) :
    jointDiagonal n m (stripTensorRight n m T) =
      stripRight (m + 1) (fun b => jointDiagonal n (m + 1) (T b)) :=
  OppositeOutputProjection.actual_strip_right_joint n m T

theorem left_upper_zero (n m : ℕ) (S : MixedInput ℂ n m) (a b : SpinIndex) :
    upperProjectLeft (n + 1) (m + 1) (fun c => lowerBoth n m S c b) a = 0 :=
  OppositeOutputProjection.actual_upper_left_lower_zero n (m + 1)
    (TensorRightLowerNorm.rightLower n m S b) a

theorem right_upper_zero (n m : ℕ) (S : MixedInput ℂ n m) (a b : SpinIndex) :
    upperProjectRight (n + 1) (m + 1) (lowerBoth n m S a) b = 0 := by
  have hf : lowerBoth n m S a =
      TensorRightLowerNorm.rightLower (n + 1) m (TensorLowerNorm.lower n m S a) := by
    funext d
    exact MixedSpinSlotOperations.lower_both n m S a d
  rw [hf]
  exact OppositeOutputProjection.actual_upper_right_lower_zero (n + 1) m
    (TensorLowerNorm.lower n m S a) b

theorem left_coefficient (n m : ℕ) (S : MixedInput ℂ n m) (b : SpinIndex) :
    stripTensorLeft n (m + 1) (fun a => lowerBoth n m S a b) =
      TensorRightLowerNorm.rightLower n m S b :=
  OppositeOutputProjection.actual_strip_left_lower n (m + 1)
    (TensorRightLowerNorm.rightLower n m S b)

theorem right_coefficient (n m : ℕ) (S : MixedInput ℂ n m) (a : SpinIndex) :
    stripTensorRight (n + 1) m (lowerBoth n m S a) = TensorLowerNorm.lower n m S a := by
  have hf : lowerBoth n m S a =
      TensorRightLowerNorm.rightLower (n + 1) m (TensorLowerNorm.lower n m S a) := by
    funext d
    exact MixedSpinSlotOperations.lower_both n m S a d
  rw [hf]
  exact OppositeOutputProjection.actual_strip_right_lower (n + 1) m (TensorLowerNorm.lower n m S a)

/-- The final double-lower coefficient is exactly the bare coefficient.
There is no additional scalar, arity loss or multiplicity for either choice. -/
theorem both_coefficients (n m : ℕ) (S : MixedInput ℂ n m) :
    stripTensorRight n m (fun b => stripTensorLeft n (m + 1) (fun a => lowerBoth n m S a b)) = S := by
  have hf : (fun b => stripTensorLeft n (m + 1) (fun a => lowerBoth n m S a b)) =
      TensorRightLowerNorm.rightLower n m S := funext (left_coefficient n m S)
  rw [hf]
  exact OppositeOutputProjection.actual_strip_right_lower n m S

theorem both_coefficients_reverse (n m : ℕ) (S : MixedInput ℂ n m) :
    stripTensorLeft n m (fun a => stripTensorRight (n + 1) m (lowerBoth n m S a)) = S := by
  have hf : (fun a => stripTensorRight (n + 1) m (lowerBoth n m S a)) =
      TensorLowerNorm.lower n m S := funext (right_coefficient n m S)
  rw [hf]
  exact OppositeOutputProjection.actual_strip_left_lower n m S

end ProjectiveTwistorEinsteinGerms.DoubleLowerOutputProjection
end
