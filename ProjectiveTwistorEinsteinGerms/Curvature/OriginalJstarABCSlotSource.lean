module

public import ProjectiveTwistorEinsteinGerms.Curvature.ActualJstarPolynomial
public import ProjectiveTwistorEinsteinGerms.Spinor.ABCRawRestoration

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalJstarABCSlotSource

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial
open BiTensorDiagonal BiTensorDifferentiation
open ActualJstarPolynomial ActualSpencerFullTensor ActualSpencerAdjoint OriginalUpperRowsTensorBridge
open ActualABCAssembly TensorUpperIsometry TensorCreationAdjoint TensorRightLowerNorm TensorAverageAdjoint
open scoped BigOperators

private theorem rightNormalized_sum_left (N : ℕ) (a : SpinIndex) (T : SpinIndex → BiPoly) :
    rightNormalized N [a] (∑ c : SpinIndex, C (X c) * T c) =
      ∑ c : SpinIndex, C (X c) * rightNormalized N [a] (T c) := by
  simp [Fin.sum_univ_two, rightNormalized, rightWordDerivative, map_add, smul_add]

private theorem leftNormalized_X_mul (N : ℕ) (a c : SpinIndex) (P : BiPoly) :
    leftNormalized N [a] (X c * P) = X c * leftNormalized N [a] P := by
  apply MvPolynomial.ext
  intro d
  simp only [leftNormalized_coeff, coeff_X_mul']
  split_ifs
  · rfl
  · simpa only [normalizedLinear_apply] using (normalizedLinear N [a]).map_zero

private theorem leftNormalized_sum_right (N : ℕ) (a : SpinIndex) (T : SpinIndex → BiPoly) :
    leftNormalized N [a] (∑ c : SpinIndex, X c * T c) =
      ∑ c : SpinIndex, X c * leftNormalized N [a] (T c) := by
  rw [map_sum]
  simp_rw [leftNormalized_X_mul]

/-- The ACTUAL original J-star tau is two original factorial-averaged
creations. These are precisely the primitive maps used by the local
contractTensor/transferTensor definitions, written out without importing
their unrelated diagram proof dependencies. -/
theorem Jstar_averaged_left_right (n m : ℕ) (F : Index → Index → MixedInput ℂ n m) :
    JAdjointInput n m (tau n m (doubleReadout n m F)) =
      fun a => ∑ c : SpinIndex, create n (m + 1)
        (∑ d : SpinIndex, rightCreate n m (F (c, d) a) d) c := by
  funext a
  apply joint_diagonal_injective (n + 1) (m + 1)
  rw [joint_JAdjoint_tau]
  simp only [joint_sum, joint_create, joint_rightCreate]
  simp only [Finset.mul_sum, mul_assoc]

theorem Jstar_averaged_right_left (n m : ℕ) (F : Index → Index → MixedInput ℂ n m) :
    JAdjointInput n m (tau n m (doubleReadout n m F)) =
      fun a => ∑ d : SpinIndex, rightCreate (n + 1) m
        (∑ c : SpinIndex, create n m (F (c, d) a) c) d := by
  funext a
  apply joint_diagonal_injective (n + 1) (m + 1)
  rw [joint_JAdjoint_tau]
  simp only [joint_sum, joint_create, joint_rightCreate]
  simp only [Fin.sum_univ_two]
  ring

/-- Original A=-+ source, with the normalized upper in the other
physical spin factor and original raw lower signs, on all full tensors. -/
theorem restoreA_source (n m : ℕ) (T : SpinIndex → SpinIndex → MixedInput ℂ n (m + 2)) :
    JAdjointInput (n + 1) (m + 1)
      (tau (n + 1) (m + 1)
        (doubleReadout (n + 1) (m + 1) (fun cd ab => restoreA n m (T cd.1 cd.2) ab))) =
      fun ab => TensorLowerNorm.lower (n + 1) (m + 2)
        (∑ d : SpinIndex, rightCreate (n + 1) (m + 1)
          (rightUpper (n + 1) (m + 1)
            (∑ c : SpinIndex, create n (m + 2) (T c d) c) ab.2) d) ab.1 := by
  funext ab
  apply joint_diagonal_injective (n + 2) (m + 2)
  rw [joint_JAdjoint_tau, TensorLowerNorm.joint_lower]
  simp only [restoreA, TensorLowerNorm.joint_lower, joint_rightUpper,
    joint_sum, joint_rightCreate, joint_create]
  simp_rw [rightNormalized_sum_left]
  rcases ab with ⟨a, b⟩
  fin_cases a <;> simp [Fin.sum_univ_two] <;> ring

/-- Original B=+- source, with the original normalized upper and the
independent primed raw lower; no pure-tensor restriction. -/
theorem restoreB_source (n m : ℕ) (T : SpinIndex → SpinIndex → MixedInput ℂ (n + 2) m) :
    JAdjointInput (n + 1) (m + 1)
      (tau (n + 1) (m + 1)
        (doubleReadout (n + 1) (m + 1) (fun cd ab => restoreB n m (T cd.1 cd.2) ab))) =
      fun ab => TensorRightLowerNorm.rightLower (n + 2) (m + 1)
        (∑ c : SpinIndex, create (n + 1) (m + 1)
          (leftUpper (n + 1) (m + 1)
            (∑ d : SpinIndex, rightCreate (n + 2) m (T c d) d) ab.1) c) ab.2 := by
  funext ab
  apply joint_diagonal_injective (n + 2) (m + 2)
  rw [joint_JAdjoint_tau, TensorRightLowerNorm.joint_rightLower]
  simp only [restoreB, TensorRightLowerNorm.joint_rightLower, joint_leftUpper,
    joint_sum, joint_rightCreate, joint_create]
  simp_rw [leftNormalized_sum_right]
  rcases ab with ⟨a, b⟩
  fin_cases b <;> simp [Fin.sum_univ_two] <;> ring

/-- Original C=-- source: two original averaged creations and two raw
lower inclusions, coefficient ONE, including zero bare degrees. -/
theorem restoreC_source (n m : ℕ) (T : SpinIndex → SpinIndex → MixedInput ℂ n m) :
    JAdjointInput (n + 1) (m + 1)
      (tau (n + 1) (m + 1)
        (doubleReadout (n + 1) (m + 1) (fun cd ab => restoreC n m (T cd.1 cd.2) ab))) =
      restoreC (n + 1) (m + 1)
        (∑ c : SpinIndex, create n (m + 1)
          (∑ d : SpinIndex, rightCreate n m (T c d) d) c) := by
  funext ab
  apply joint_diagonal_injective (n + 2) (m + 2)
  rw [joint_JAdjoint_tau]
  simp only [restoreC, TensorLowerNorm.joint_lower, TensorRightLowerNorm.joint_rightLower,
    joint_sum, joint_create, joint_rightCreate]
  rcases ab with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two] <;> ring

end ProjectiveTwistorEinsteinGerms.OriginalJstarABCSlotSource
end
