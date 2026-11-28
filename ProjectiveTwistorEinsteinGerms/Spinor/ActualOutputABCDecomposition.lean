module

public import ProjectiveTwistorEinsteinGerms.Spinor.DoubleLowerOutputProjection
public import ProjectiveTwistorEinsteinGerms.Spinor.BiLowerStripPolynomial
public import ProjectiveTwistorEinsteinGerms.Spinor.ABCRawRestoration

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualOutputABCDecomposition

open FixedTangent Spinor BiTensorDiagonal BiTensorHomogeneous BiOpeningAlgebra BiSpinSwap
open ActualChosenFactorTransfer DoubleLowerOutputProjection TensorUpperIsometry ActualABCAssembly


private theorem left_strip_agrees (N : ℕ) (T : SpinIndex → BiPoly) :
    BiLowerStripPolynomial.stripLeft N T = BiOutputTransfer.stripLeft N T := by
  rw [BiOutputTransfer.stripLeft_apply]
  rfl

private theorem right_strip_agrees (N : ℕ) (T : SpinIndex → BiPoly) :
    BiLowerStripPolynomial.stripRight N T = BiOutputTransfer.stripRight N T := by
  rw [BiOutputTransfer.stripRight_apply]
  rfl

/-- Full actual output decomposition with the ORIGINAL normalized strip.
No pure-input, homogeneity or auxiliary projector premise is supplied. -/
theorem left_decomposition (n m : ℕ) (T : SpinIndex → MixedInput ℂ (n + 1) m) (a : SpinIndex) :
    T a = upperProjectLeft (n + 1) m T a + TensorLowerNorm.lower n m (stripTensorLeft n m T) a := by
  apply joint_diagonal_injective (n + 1) m
  rw [TensorAverageAdjoint.joint_add, upperProjectLeft_joint,
    TensorLowerNorm.joint_lower, stripTensorLeft_joint]
  have h := BiLowerStripPolynomial.left_lower_complement (n + 1)
    (fun c => jointDiagonal (n + 1) m (T c))
    (fun c d => joint_coeff_homogeneous (n + 1) m (T c) d) a
  have he := (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  simpa only [BiLowerStripPolynomial.upperLeft, Fin.sum_univ_two, contractLeft,
    BiLowerStripPolynomial.lowerLeft, left_strip_agrees] using he

theorem right_decomposition (n m : ℕ) (T : SpinIndex → MixedInput ℂ n (m + 1)) (b : SpinIndex) :
    T b = upperProjectRight n (m + 1) T b +
      TensorRightLowerNorm.rightLower n m (stripTensorRight n m T) b := by
  apply joint_diagonal_injective n (m + 1)
  rw [TensorAverageAdjoint.joint_add, upperProjectRight_joint,
    TensorRightLowerNorm.joint_rightLower, stripTensorRight_joint]
  have h := BiLowerStripPolynomial.right_lower_complement (m + 1)
    (fun c => jointDiagonal n (m + 1) (T c))
    (fun c d => joint_slice_homogeneous n (m + 1) (T c) d) b
  have he := (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  simpa only [BiLowerStripPolynomial.upperRight, Fin.sum_univ_two, contractRight,
    BiLowerStripPolynomial.lowerRight, right_strip_agrees] using he

theorem lower_left_add (n m : ℕ) (U V : MixedInput ℂ n m) (a : SpinIndex) :
    TensorLowerNorm.lower n m (U + V) a =
      TensorLowerNorm.lower n m U a + TensorLowerNorm.lower n m V a := by
  apply joint_diagonal_injective (n + 1) m
  simp only [TensorAverageAdjoint.joint_add, TensorLowerNorm.joint_lower]
  by_cases h : a = 0
  · simp only [ite_eq_left h, mul_add, neg_add_rev]
    exact add_comm _ _
  · simp only [ite_eq_right h, mul_add]

theorem lower_right_add (n m : ℕ) (U V : MixedInput ℂ n m) (b : SpinIndex) :
    TensorRightLowerNorm.rightLower n m (U + V) b =
      TensorRightLowerNorm.rightLower n m U b + TensorRightLowerNorm.rightLower n m V b := by
  apply joint_diagonal_injective n (m + 1)
  simp only [TensorAverageAdjoint.joint_add, TensorRightLowerNorm.joint_rightLower]
  by_cases h : b = 0
  · simp only [ite_eq_left h, mul_add, neg_add_rev]
    exact add_comm _ _
  · simp only [ite_eq_right h, mul_add]

/-- The actual family after restoring the selected left raw lower. -/
def leftLowerOutput (n m : ℕ) (T : SpinIndex → MixedInput ℂ n (m + 1))
    (ab : SpinIndex × SpinIndex) : MixedInput ℂ (n + 1) (m + 1) :=
  TensorLowerNorm.lower n (m + 1) (T ab.2) ab.1

def rightLowerOutput (n m : ℕ) (T : SpinIndex → MixedInput ℂ (n + 1) m)
    (ab : SpinIndex × SpinIndex) : MixedInput ℂ (n + 1) (m + 1) :=
  TensorRightLowerNorm.rightLower (n + 1) m (T ab.1) ab.2

/-- Literal A+C restoration, with no B contribution and no rescaling. -/
theorem left_lower_assembly (n m : ℕ) (T : SpinIndex → MixedInput ℂ n (m + 1)) :
    leftLowerOutput n m T =
      restoreA n m (contractTensorRight n (m + 1) T) + restoreC n m (stripTensorRight n m T) := by
  funext ab
  rcases ab with ⟨a, b⟩
  change TensorLowerNorm.lower n (m + 1) (T b) a = _
  rw [right_decomposition n m T b, lower_left_add]
  rfl

theorem right_lower_assembly (n m : ℕ) (T : SpinIndex → MixedInput ℂ (n + 1) m) :
    rightLowerOutput n m T =
      restoreB n m (contractTensorLeft (n + 1) m T) + restoreC n m (stripTensorLeft n m T) := by
  funext ab
  rcases ab with ⟨a, b⟩
  change TensorRightLowerNorm.rightLower (n + 1) m (T a) b = _
  rw [left_decomposition n m T a, lower_right_add, ← MixedSpinSlotOperations.lower_both]
  rfl

end ProjectiveTwistorEinsteinGerms.ActualOutputABCDecomposition
end
