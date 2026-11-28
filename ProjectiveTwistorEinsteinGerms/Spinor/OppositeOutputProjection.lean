module

public import ProjectiveTwistorEinsteinGerms.Spinor.OppositeContractionTransport

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OppositeOutputProjection

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial
open BiTensorDiagonal BiTensorDifferentiation BiOpeningAlgebra BiSpinSwap BiOutputTransfer
open ActualSecondOpening ActualChosenFactorTransfer TensorUpperIsometry TensorAverageAdjoint

private def lowerRightPoly (b : SpinIndex) : BiPoly →ₗ[ℂ] BiPoly where
  toFun P := lowerRight P b
  map_add' P Q := by
    by_cases hb : b = 0
    · simp only [lowerRight, ite_eq_left hb, mul_add]
      ring
    · simp only [lowerRight, ite_eq_right hb, mul_add]
  map_smul' z P := by by_cases hb : b = 0 <;> simp [lowerRight, hb]

private theorem flip_lower_right (P : BiPoly) (b : SpinIndex) :
    BiSpinSwap.flip (lowerRight P b) = lowerLeft (BiSpinSwap.flip P) b := by
  have h := congrArg BiSpinSwap.flip (flip_lowerLeft (BiSpinSwap.flip P) b)
  simpa only [flip_involutive] using h.symm

theorem derivative_left_lower_right (P : BiPoly) (a b : SpinIndex) :
    derivativeLeft a (lowerRight P b) = lowerRight (derivativeLeft a P) b := by
  simpa only [leftNormalized_single, Nat.cast_add, Nat.cast_zero, Nat.cast_one, zero_add, inv_one, one_smul] using
    (MixedSpinSlotOperations.left_normalized_lower_right (0 + 1) [a] P b)

theorem strip_left_lower_right (N : ℕ) (T : SpinIndex → BiPoly) (b : SpinIndex) :
    stripLeft N (fun a => lowerRight (T a) b) = lowerRight (stripLeft N T) b := by
  rw [stripLeft_apply, stripLeft_apply, derivative_left_lower_right, derivative_left_lower_right]
  change _ = lowerRightPoly b (_ • (_ - _))
  rw [map_smul, map_sub]
  rfl

theorem transfer_left_lower_right (N : ℕ) (T : SpinIndex → BiPoly) (a b : SpinIndex) :
    transferLeft N (fun c => lowerRight (T c) b) a = lowerRight (transferLeft N T a) b := by
  simp_rw [transferLeft, derivative_left_lower_right]
  rw [contractLeft_lowerRight]
  exact ((lowerRightPoly b).map_smul ((N : ℂ)⁻¹) (contractLeft (fun c => derivativeLeft a (T c)))).symm

theorem strip_right_lower_left (M : ℕ) (T : SpinIndex → BiPoly) (a : SpinIndex) :
    stripRight M (fun b => lowerLeft (T b) a) = lowerLeft (stripRight M T) a := by
  have h := congrArg BiSpinSwap.flip
    (strip_left_lower_right M (fun b => BiSpinSwap.flip (T b)) a)
  simpa only [flip_stripLeft, flip_lower_right, flip_lowerLeft, flip_involutive] using h

theorem transfer_right_lower_left (M : ℕ) (T : SpinIndex → BiPoly) (a b : SpinIndex) :
    transferRight M (fun d => lowerLeft (T d) a) b = lowerLeft (transferRight M T b) a := by
  have h := congrArg BiSpinSwap.flip
    (transfer_left_lower_right M (fun d => BiSpinSwap.flip (T d)) b a)
  simpa only [flip_transferLeft, flip_lower_right, flip_lowerLeft, flip_involutive] using h

theorem actual_transfer_left_lower_right (n m : ℕ)
    (T : SpinIndex → MixedInput ℂ (n + 1) m) (a b : SpinIndex) :
    transferTensorLeft n (m + 1) (fun c => TensorRightLowerNorm.rightLower (n + 1) m (T c) b) a =
      TensorRightLowerNorm.rightLower (n + 1) m (transferTensorLeft n m T a) b := by
  apply joint_diagonal_injective (n + 1) (m + 1)
  rw [transferTensorLeft_joint, TensorRightLowerNorm.joint_rightLower, transferTensorLeft_joint]
  simp_rw [TensorRightLowerNorm.joint_rightLower]
  exact transfer_left_lower_right (n + 1) (fun c => jointDiagonal (n + 1) m (T c)) a b

theorem actual_transfer_right_lower_left (n m : ℕ)
    (T : SpinIndex → MixedInput ℂ n (m + 1)) (a b : SpinIndex) :
    transferTensorRight (n + 1) m (fun d => TensorLowerNorm.lower n (m + 1) (T d) a) b =
      TensorLowerNorm.lower n (m + 1) (transferTensorRight n m T b) a := by
  apply joint_diagonal_injective (n + 1) (m + 1)
  rw [transferTensorRight_joint, TensorLowerNorm.joint_lower, transferTensorRight_joint]
  simp_rw [TensorLowerNorm.joint_lower]
  exact transfer_right_lower_left (m + 1) (fun d => jointDiagonal n (m + 1) (T d)) a b

theorem actual_upper_left_lower_right (n m : ℕ) (T : SpinIndex → MixedInput ℂ n m)
    (a b : SpinIndex) :
    upperProjectLeft n (m + 1) (fun c => TensorRightLowerNorm.rightLower n m (T c) b) a =
      TensorRightLowerNorm.rightLower n m (upperProjectLeft n m T a) b := by
  apply joint_diagonal_injective n (m + 1)
  rw [upperProjectLeft_joint, TensorRightLowerNorm.joint_rightLower, upperProjectLeft_joint]
  simp_rw [TensorRightLowerNorm.joint_rightLower]
  change leftNormalized (n + 1) [a]
    (contractLeft (fun c => lowerRight (jointDiagonal n m (T c)) b)) =
    lowerRight (leftNormalized (n + 1) [a] (contractLeft (fun c => jointDiagonal n m (T c)))) b
  rw [contractLeft_lowerRight, MixedSpinSlotOperations.left_normalized_lower_right]

theorem actual_upper_right_lower_left (n m : ℕ) (T : SpinIndex → MixedInput ℂ n m)
    (a b : SpinIndex) :
    upperProjectRight (n + 1) m (fun d => TensorLowerNorm.lower n m (T d) a) b =
      TensorLowerNorm.lower n m (upperProjectRight n m T b) a := by
  apply joint_diagonal_injective (n + 1) m
  rw [upperProjectRight_joint, TensorLowerNorm.joint_lower, upperProjectRight_joint]
  simp_rw [TensorLowerNorm.joint_lower]
  change rightNormalized (m + 1) [b]
    (contractRight (fun d => lowerLeft (jointDiagonal n m (T d)) a)) =
    lowerLeft (rightNormalized (m + 1) [b] (contractRight (fun d => jointDiagonal n m (T d)))) a
  rw [contractRight_lowerLeft, MixedSpinSlotOperations.right_normalized_lower_left]

private theorem joint_zero (n m : ℕ) : jointDiagonal n m (0 : MixedInput ℂ n m) = 0 := by
  simpa only [jointLinear_apply] using (jointLinear n m).map_zero

/-- The other raw lower has exactly zero upper projection, at every rank. -/
theorem actual_upper_right_lower_zero (n m : ℕ) (S : MixedInput ℂ n m) (b : SpinIndex) :
    upperProjectRight n (m + 1) (TensorRightLowerNorm.rightLower n m S) b = 0 := by
  apply joint_diagonal_injective n (m + 1)
  rw [upperProjectRight_joint, joint_zero]
  simp_rw [TensorRightLowerNorm.joint_rightLower]
  have hz : contractRight (fun d => lowerRight (jointDiagonal n m S) d) = 0 := by
    simp only [contractRight, lowerRight]
    norm_num
    ring
  change rightNormalized (m + 1 + 1) [b]
    (contractRight (fun d => lowerRight (jointDiagonal n m S) d)) = 0
  rw [hz]
  simp [rightNormalized, rightWordDerivative]

theorem actual_upper_left_lower_zero (n m : ℕ) (S : MixedInput ℂ n m) (a : SpinIndex) :
    upperProjectLeft (n + 1) m (TensorLowerNorm.lower n m S) a = 0 := by
  apply joint_diagonal_injective (n + 1) m
  rw [upperProjectLeft_joint, joint_zero]
  simp_rw [TensorLowerNorm.joint_lower]
  have hz : contractLeft (fun c => lowerLeft (jointDiagonal n m S) c) = 0 := by
    simp only [contractLeft, lowerLeft]
    norm_num
    ring
  change leftNormalized (n + 1 + 1) [a]
    (contractLeft (fun c => lowerLeft (jointDiagonal n m S) c)) = 0
  rw [hz, leftNormalized_single]
  simp

private theorem joint_sub (n m : ℕ) (U V : MixedInput ℂ n m) :
    jointDiagonal n m (U - V) = jointDiagonal n m U - jointDiagonal n m V := by
  simpa only [jointLinear_apply] using (jointLinear n m).map_sub U V

private theorem ratio_cancel (n : ℕ) :
    (((n + 1 : ℕ) : ℂ) / ((n + 2 : ℕ) : ℂ)) * ((n + 1 : ℕ) : ℂ)⁻¹ =
      ((n + 2 : ℕ) : ℂ)⁻¹ := by
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp

/-- Readback of the literal original alternating normalized slot coefficient. -/
theorem actual_strip_left_joint (n m : ℕ) (T : SpinIndex → MixedInput ℂ (n + 1) m) :
    jointDiagonal n m ((((n + 1 : ℕ) : ℂ) / ((n + 2 : ℕ) : ℂ)) •
      (leftUpper n m (T 1) 0 - leftUpper n m (T 0) 1)) =
      stripLeft (n + 1) (fun c => jointDiagonal (n + 1) m (T c)) := by
  rw [joint_smul, joint_sub, joint_leftUpper, joint_leftUpper,
    leftNormalized_single, leftNormalized_single, ← smul_sub, smul_smul, ratio_cancel]
  rfl

theorem actual_strip_right_joint (n m : ℕ) (T : SpinIndex → MixedInput ℂ n (m + 1)) :
    jointDiagonal n m ((((m + 1 : ℕ) : ℂ) / ((m + 2 : ℕ) : ℂ)) •
      (rightUpper n m (T 1) 0 - rightUpper n m (T 0) 1)) =
      stripRight (m + 1) (fun c => jointDiagonal n (m + 1) (T c)) := by
  rw [joint_smul, joint_sub, joint_rightUpper, joint_rightUpper]
  have hs (b : SpinIndex) (P : BiPoly) : rightNormalized (m + 1) [b] P =
      (((m + 1 : ℕ) : ℂ))⁻¹ • pderiv b P := by simp [rightNormalized, rightWordDerivative]
  rw [hs, hs, ← smul_sub, smul_smul, ratio_cancel]
  rfl

/-- Removing the other raw lower restores the exact tensor with scalar ONE. -/
theorem actual_strip_right_lower (n m : ℕ) (S : MixedInput ℂ n m) :
    ((((m + 1 : ℕ) : ℂ) / ((m + 2 : ℕ) : ℂ)) •
      (rightUpper n m (TensorRightLowerNorm.rightLower n m S 1) 0 -
        rightUpper n m (TensorRightLowerNorm.rightLower n m S 0) 1)) = S := by
  apply joint_diagonal_injective n m
  rw [actual_strip_right_joint]
  simp_rw [TensorRightLowerNorm.joint_rightLower]
  exact UnhitLowerSubstitution.strip_right_lower n m S

theorem actual_strip_left_lower (n m : ℕ) (S : MixedInput ℂ n m) :
    ((((n + 1 : ℕ) : ℂ) / ((n + 2 : ℕ) : ℂ)) •
      (leftUpper n m (TensorLowerNorm.lower n m S 1) 0 -
        leftUpper n m (TensorLowerNorm.lower n m S 0) 1)) = S := by
  apply joint_diagonal_injective n m
  rw [actual_strip_left_joint]
  simp_rw [TensorLowerNorm.joint_lower]
  exact UnhitLowerSubstitution.strip_left_lower n m S

end ProjectiveTwistorEinsteinGerms.OppositeOutputProjection
end
