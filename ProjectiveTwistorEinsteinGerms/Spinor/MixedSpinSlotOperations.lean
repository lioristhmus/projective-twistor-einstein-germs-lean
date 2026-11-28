module

public import ProjectiveTwistorEinsteinGerms.Spinor.OriginalLowerSubstitutionMass
public import ProjectiveTwistorEinsteinGerms.Spinor.AtomicSlotMass

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.MixedSpinSlotOperations

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial
open BiTensorDiagonal BiTensorDifferentiation BiOpeningAlgebra BiSpinSwap BiOutputTransfer
open ActualContractionTensor TensorUpperIsometry TensorAverageAdjoint ActualChosenFactorTransfer
open ActualFirstOpening ActualPrimedReplacement ActualUpperShift

private theorem right_word_C_mul (w : List SpinIndex) (L : Poly) (P : BiPoly) :
    rightWordDerivative w (C L * P) = C L * rightWordDerivative w P := by
  induction w generalizing P with
  | nil => rfl
  | cons a w ih =>
      simp only [rightWordDerivative, pderiv_mul, pderiv_C, zero_mul, zero_add]
      exact ih _

theorem right_normalized_lower_left (M : ℕ) (w : List SpinIndex) (P : BiPoly) (c : SpinIndex) :
    rightNormalized M w (lowerLeft P c) = lowerLeft (rightNormalized M w P) c := by
  by_cases hc : c = 0
  · simp only [lowerLeft, ite_eq_left hc, rightNormalized]
    have hn : rightWordDerivative w (-(C (X 1) * P)) =
        -(C (X 1) * rightWordDerivative w P) := by
      rw [show -(C (X 1) * P) = C (-(X 1)) * P by simp only [map_neg]; ring,
        right_word_C_mul, map_neg]
      ring
    rw [hn, smul_neg, mul_smul_comm]
  · simp only [lowerLeft, ite_eq_right hc, rightNormalized, right_word_C_mul, mul_smul_comm]

theorem left_normalized_lower_right (N : ℕ) (w : List SpinIndex) (P : BiPoly) (c : SpinIndex) :
    leftNormalized N w (lowerRight P c) = lowerRight (leftNormalized N w P) c := by
  have h := right_normalized_lower_left N w (BiSpinSwap.flip P) c
  have hf := congrArg BiSpinSwap.flip h
  simpa only [flip_rightNormalized, flip_lowerLeft, flip_involutive] using hf

theorem lower_left_right (P : BiPoly) (c d : SpinIndex) :
    lowerLeft (lowerRight P d) c = lowerRight (lowerLeft P c) d := by
  fin_cases c <;> fin_cases d <;> simp [lowerLeft, lowerRight] <;> ring

/-- Original raw lower in one factor and normalized slot in the other.
All equalities are on the actual full mixed tensors with their original averages. -/
theorem lower_left_upper_right (n m : ℕ) (U : MixedInput ℂ n (m + 1)) (c d : SpinIndex) :
    TensorLowerNorm.lower n m (rightUpper n m U d) c =
      rightUpper (n + 1) m (TensorLowerNorm.lower n (m + 1) U c) d := by
  apply joint_diagonal_injective (n + 1) m
  rw [TensorLowerNorm.joint_lower, joint_rightUpper, joint_rightUpper, TensorLowerNorm.joint_lower]
  exact (right_normalized_lower_left (m + 1) [d] (jointDiagonal n (m + 1) U) c).symm

theorem lower_right_upper_left (n m : ℕ) (U : MixedInput ℂ (n + 1) m) (c d : SpinIndex) :
    TensorRightLowerNorm.rightLower n m (leftUpper n m U c) d =
      leftUpper n (m + 1) (TensorRightLowerNorm.rightLower (n + 1) m U d) c := by
  apply joint_diagonal_injective n (m + 1)
  rw [TensorRightLowerNorm.joint_rightLower, joint_leftUpper, joint_leftUpper,
    TensorRightLowerNorm.joint_rightLower]
  exact (left_normalized_lower_right (n + 1) [c] (jointDiagonal (n + 1) m U) d).symm

theorem lower_both (n m : ℕ) (U : MixedInput ℂ n m) (c d : SpinIndex) :
    TensorLowerNorm.lower n (m + 1) (TensorRightLowerNorm.rightLower n m U d) c =
      TensorRightLowerNorm.rightLower (n + 1) m (TensorLowerNorm.lower n m U c) d := by
  apply joint_diagonal_injective (n + 1) (m + 1)
  rw [TensorLowerNorm.joint_lower, TensorRightLowerNorm.joint_rightLower,
    TensorRightLowerNorm.joint_rightLower, TensorLowerNorm.joint_lower]
  exact lower_left_right (jointDiagonal n m U) c d

theorem upper_both (n m : ℕ) (U : MixedInput ℂ (n + 1) (m + 1)) (c d : SpinIndex) :
    leftUpper n m (rightUpper (n + 1) m U d) c =
      rightUpper n m (leftUpper n (m + 1) U c) d := by
  apply joint_diagonal_injective n m
  rw [joint_leftUpper, joint_rightUpper, joint_rightUpper, joint_leftUpper]
  exact normalized_commute (n + 1) (m + 1) [c] [d] _

theorem replacement_lower_upper_right {a : ℕ} (p q : Fin a → ℕ)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) (v : Fin a) (k : ℕ) (hp : p v = k + 1)
    (W : MixedInput ℂ k (q v + 1)) (c d : SpinIndex) :
    lowerReplacement p q U v k hp (rightUpper k (q v) W d) c =
      upperReplacementRight p q U v
        (castTensor hp.symm rfl (TensorLowerNorm.lower k (q v + 1) W c)) d := by
  funext i
  apply joint_diagonal_injective (p i) (q i)
  rw [congrFun (joint_lowerReplacement p q U v k hp (rightUpper k (q v) W d) c) i,
    congrFun (joint_upperReplacementRight p q U v
      (castTensor hp.symm rfl (TensorLowerNorm.lower k (q v + 1) W c)) d) i]
  by_cases hi : i = v
  · subst i
    rw [Function.update_self, Function.update_self, joint_rightUpper,
      joint_castTensor, TensorLowerNorm.joint_lower]
    exact (right_normalized_lower_left (q v + 1) [d] (jointDiagonal k (q v + 1) W) c).symm
  · simp only [Function.update_of_ne hi]

theorem replacement_lower_upper_left {a : ℕ} (p q : Fin a → ℕ)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) (v : Fin a) (k : ℕ) (hq : q v = k + 1)
    (W : MixedInput ℂ (p v + 1) k) (c d : SpinIndex) :
    lowerReplacementRight p q U v k hq (leftUpper (p v) k W c) d =
      upperReplacementLeft p q U v
        (castTensor rfl hq.symm (TensorRightLowerNorm.rightLower (p v + 1) k W d)) c := by
  funext i
  apply joint_diagonal_injective (p i) (q i)
  rw [congrFun (joint_lowerReplacementRight p q U v k hq (leftUpper (p v) k W c) d) i,
    congrFun (joint_upperReplacementLeft p q U v
      (castTensor rfl hq.symm (TensorRightLowerNorm.rightLower (p v + 1) k W d)) c) i]
  by_cases hi : i = v
  · subst i
    rw [Function.update_self, Function.update_self, joint_leftUpper,
      joint_castTensor, TensorRightLowerNorm.joint_rightLower]
    exact (left_normalized_lower_right (p v + 1) [c] (jointDiagonal (p v + 1) k W) d).symm
  · simp only [Function.update_of_ne hi]

theorem replacement_lower_both {a : ℕ} (p q : Fin a → ℕ)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) (v : Fin a) (k l : ℕ)
    (hp : p v = k + 1) (hq : q v = l + 1) (W : MixedInput ℂ k l) (c d : SpinIndex) :
    lowerReplacement p q U v k hp
        (castTensor rfl hq.symm (TensorRightLowerNorm.rightLower k l W d)) c =
      lowerReplacementRight p q U v l hq
        (castTensor hp.symm rfl (TensorLowerNorm.lower k l W c)) d := by
  funext i
  apply joint_diagonal_injective (p i) (q i)
  rw [congrFun (joint_lowerReplacement p q U v k hp
    (castTensor rfl hq.symm (TensorRightLowerNorm.rightLower k l W d)) c) i,
    congrFun (joint_lowerReplacementRight p q U v l hq
      (castTensor hp.symm rfl (TensorLowerNorm.lower k l W c)) d) i]
  by_cases hi : i = v
  · subst i
    rw [Function.update_self, Function.update_self, joint_castTensor, joint_castTensor,
      TensorLowerNorm.joint_lower, TensorRightLowerNorm.joint_rightLower]
    exact lower_left_right (jointDiagonal k l W) c d
  · simp only [Function.update_of_ne hi]

end ProjectiveTwistorEinsteinGerms.MixedSpinSlotOperations
end
