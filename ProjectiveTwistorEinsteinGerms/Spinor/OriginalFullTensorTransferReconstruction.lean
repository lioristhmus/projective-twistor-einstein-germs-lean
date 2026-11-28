module

public import ProjectiveTwistorEinsteinGerms.Spinor.DoubleLowerOutputProjection
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalJstarABCSlotSource

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalFullTensorTransferReconstruction

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial
open BiTensorDiagonal BiTensorDifferentiation BiTensorHomogeneous
open BiOpeningAlgebra BiSpinSwap BiOutputTransfer ActualSecondOpening
open ActualChosenFactorTransfer DoubleLowerOutputProjection
open TensorAverageAdjoint TensorUpperIsometry TensorCreationAdjoint TensorRightLowerNorm
open ActualABCAssembly OriginalJstarABCSlotSource
open ActualSpencerFullTensor ActualSpencerAdjoint OriginalUpperRowsTensorBridge
open scoped BigOperators

private theorem lowerLeft_coeff (P : BiPoly) (a : SpinIndex) (d : SpinIndex →₀ ℕ) :
    (lowerLeft P a).coeff d = NormalizedFreeIndexPolynomial.lower (P.coeff d) a := by
  by_cases ha : a = 0 <;>
    simp [lowerLeft, NormalizedFreeIndexPolynomial.lower, ha, coeff_C_mul]

/-- Original upper/raw-lower decomposition on every full tensor, including
degree zero. Homogeneity follows from the input tensor itself. -/
theorem joint_decomposition_left (n m : ℕ) (T : SpinIndex → MixedInput ℂ n m) (a : SpinIndex) :
    jointDiagonal n m (T a) =
      leftNormalized (n + 1) [a] (contractLeft (fun c => jointDiagonal n m (T c))) +
        lowerLeft (stripLeft n (fun c => jointDiagonal n m (T c))) a := by
  apply MvPolynomial.ext
  intro d
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, leftNormalized_coeff, TensorLowerNorm.normalized_single,
    contractLeft_coeff, lowerLeft_coeff, stripLeft_coeff]
  exact congrFun (strip_decomposition n (fun c => (jointDiagonal n m (T c)).coeff d)
    (fun c => joint_coeff_homogeneous n m (T c) d)) a

/-- The independent primed factor has the same original decomposition. -/
theorem joint_decomposition_right (n m : ℕ) (T : SpinIndex → MixedInput ℂ n m) (a : SpinIndex) :
    jointDiagonal n m (T a) =
      rightNormalized (m + 1) [a] (contractRight (fun c => jointDiagonal n m (T c))) +
        lowerRight (stripRight m (fun c => jointDiagonal n m (T c))) a := by
  have h := joint_decomposition_left m n (fun c => swap n m (T c)) a
  simp only [← flip_joint] at h
  have hf := congrArg BiSpinSwap.flip h
  simpa only [map_add, flip_involutive, flip_leftNormalized,
    flip_contractLeft, flip_lowerLeft, flip_stripLeft] using hf

theorem reconstruct_left (n m : ℕ) (T : SpinIndex → MixedInput ℂ (n + 1) m) (a : SpinIndex) :
    T a = leftUpper (n + 1) m (contractTensorLeft (n + 1) m T) a +
      TensorLowerNorm.lower n m (stripTensorLeft n m T) a := by
  apply joint_diagonal_injective _ _
  rw [joint_add, joint_leftUpper, contractTensorLeft_joint,
    TensorLowerNorm.joint_lower, stripTensorLeft_joint]
  exact joint_decomposition_left (n + 1) m T a

theorem reconstruct_right (n m : ℕ) (T : SpinIndex → MixedInput ℂ n (m + 1)) (a : SpinIndex) :
    T a = rightUpper n (m + 1) (contractTensorRight n (m + 1) T) a +
      rightLower n m (stripTensorRight n m T) a := by
  apply joint_diagonal_injective _ _
  rw [joint_add, joint_rightUpper, contractTensorRight_joint,
    joint_rightLower, stripTensorRight_joint]
  exact joint_decomposition_right n (m + 1) T a

/-- The upper part of the actual transfer retains the old contraction. -/
theorem transfer_left_decomposition (n m : ℕ) (T : SpinIndex → MixedInput ℂ (n + 1) m)
    (a : SpinIndex) :
    transferTensorLeft n m T a =
      leftUpper (n + 1) m (contractTensorLeft (n + 1) m T) a +
        TensorLowerNorm.lower n m (stripTensorLeft n m (transferTensorLeft n m T)) a := by
  simpa only [contractTensorLeft_transfer] using
    reconstruct_left n m (transferTensorLeft n m T) a

theorem transfer_right_decomposition (n m : ℕ) (T : SpinIndex → MixedInput ℂ n (m + 1))
    (a : SpinIndex) :
    transferTensorRight n m T a =
      rightUpper n (m + 1) (contractTensorRight n (m + 1) T) a +
        rightLower n m (stripTensorRight n m (transferTensorRight n m T)) a := by
  simpa only [contractTensorRight_transfer] using
    reconstruct_right n m (transferTensorRight n m T) a

/-- The raw signed reciprocal leakage, without changing the lower normalization. -/
theorem strip_transfer_left_joint (n m : ℕ) (T : SpinIndex → MixedInput ℂ (n + 1) m) :
    jointDiagonal n m (stripTensorLeft n m (transferTensorLeft n m T)) =
      -(((n + 1 : ℕ) : ℂ))⁻¹ • stripLeft (n + 1)
        (fun c => jointDiagonal (n + 1) m (T c)) := by
  rw [stripTensorLeft_joint]
  simp_rw [transferTensorLeft_joint]
  exact stripLeft_transfer (n + 1) _ (by omega)

theorem strip_transfer_right_joint (n m : ℕ) (T : SpinIndex → MixedInput ℂ n (m + 1)) :
    jointDiagonal n m (stripTensorRight n m (transferTensorRight n m T)) =
      -(((m + 1 : ℕ) : ℂ))⁻¹ • stripRight (m + 1)
        (fun c => jointDiagonal n (m + 1) (T c)) := by
  rw [stripTensorRight_joint]
  simp_rw [transferTensorRight_joint]
  exact stripRight_transfer (m + 1) _ (by omega)

theorem contractTensorRight_sum (n m : ℕ) (T : SpinIndex → MixedInput ℂ n m) :
    contractTensorRight n m T = ∑ d : SpinIndex, rightCreate n m (T d) d := by
  apply joint_diagonal_injective _ _
  rw [contractTensorRight_joint, Fin.sum_univ_two, joint_add, joint_rightCreate, joint_rightCreate]
  rfl

theorem transferTensorRight_sum (n m : ℕ) (T : SpinIndex → MixedInput ℂ n (m + 1))
    (a : SpinIndex) :
    transferTensorRight n m T a =
      ∑ d : SpinIndex, rightCreate n m (rightUpper n m (T d) a) d := by
  apply joint_diagonal_injective _ _
  rw [transferTensorRight_joint, Fin.sum_univ_two, joint_add, joint_rightCreate,
    joint_rightCreate, joint_rightUpper, joint_rightUpper]
  simp only [transferRight, contractRight, rightNormalized, rightWordDerivative,
    List.length_singleton, Nat.descFactorial_one, mul_smul_comm, smul_add]

private theorem lower_add (n m : ℕ) (U V : MixedInput ℂ n m) (a : SpinIndex) :
    TensorLowerNorm.lower n m (U + V) a =
      TensorLowerNorm.lower n m U a + TensorLowerNorm.lower n m V a := by
  apply joint_diagonal_injective _ _
  simp only [joint_add, TensorLowerNorm.joint_lower]
  split_ifs <;> ring

private theorem rightLower_add (n m : ℕ) (U V : MixedInput ℂ n m) (a : SpinIndex) :
    rightLower n m (U + V) a = rightLower n m U a + rightLower n m V a := by
  apply joint_diagonal_injective _ _
  simp only [joint_add, joint_rightLower]
  split_ifs <;> ring

/-- Actual original A source = its double shift plus its opposite-spin
leakage, on arbitrary full input tensors. No source witness is assumed. -/
theorem restoreA_decomposition (n m : ℕ)
    (T : SpinIndex → SpinIndex → MixedInput ℂ n (m + 2)) :
    let S := fun d => contractTensorLeft n (m + 2) (fun c => T c d)
    JAdjointInput (n + 1) (m + 1)
      (tau (n + 1) (m + 1)
        (doubleReadout (n + 1) (m + 1) (fun cd ab => restoreA n m (T cd.1 cd.2) ab))) =
      restoreA (n + 1) (m + 1) (contractTensorRight (n + 1) (m + 2) S) +
        restoreC (n + 1) (m + 1)
          (stripTensorRight (n + 1) (m + 1) (transferTensorRight (n + 1) (m + 1) S)) := by
  dsimp only
  rw [restoreA_source]
  funext ab
  have h := congrArg (fun U => TensorLowerNorm.lower (n + 1) (m + 2) U ab.1)
    (transfer_right_decomposition (n + 1) (m + 1)
      (fun d => contractTensorLeft n (m + 2) (fun c => T c d)) ab.2)
  simpa only [transferTensorRight_sum, contractTensorLeft, lower_add,
    restoreA, restoreC, Pi.add_apply] using h

/-- The B source uses the other independent raw lower inclusion, with
the same coefficient-one shift and the original signed leakage. -/
theorem restoreB_decomposition (n m : ℕ)
    (T : SpinIndex → SpinIndex → MixedInput ℂ (n + 2) m) :
    let S := fun c => contractTensorRight (n + 2) m (T c)
    JAdjointInput (n + 1) (m + 1)
      (tau (n + 1) (m + 1)
        (doubleReadout (n + 1) (m + 1) (fun cd ab => restoreB n m (T cd.1 cd.2) ab))) =
      restoreB (n + 1) (m + 1) (contractTensorLeft (n + 2) (m + 1) S) +
        restoreC (n + 1) (m + 1)
          (stripTensorLeft (n + 1) (m + 1) (transferTensorLeft (n + 1) (m + 1) S)) := by
  dsimp only
  rw [restoreB_source]
  funext ab
  have h := congrArg (fun U => rightLower (n + 2) (m + 1) U ab.2)
    (transfer_left_decomposition (n + 1) (m + 1)
      (fun c => contractTensorRight (n + 2) m (T c)) ab.1)
  simpa only [transferTensorLeft, contractTensorRight_sum, rightLower_add,
    restoreB, restoreC, Pi.add_apply, ← MixedSpinSlotOperations.lower_both] using h

/-- The C source stays raw lower in both factors, including zero bare degrees. -/
theorem restoreC_decomposition (n m : ℕ)
    (T : SpinIndex → SpinIndex → MixedInput ℂ n m) :
    JAdjointInput (n + 1) (m + 1)
      (tau (n + 1) (m + 1)
        (doubleReadout (n + 1) (m + 1) (fun cd ab => restoreC n m (T cd.1 cd.2) ab))) =
      restoreC (n + 1) (m + 1)
        (contractTensorLeft n (m + 1) (fun c => contractTensorRight n m (T c))) := by
  simpa only [contractTensorLeft, contractTensorRight_sum] using restoreC_source n m T

end ProjectiveTwistorEinsteinGerms.OriginalFullTensorTransferReconstruction
end
