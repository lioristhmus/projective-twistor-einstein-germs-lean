module

public import ProjectiveTwistorEinsteinGerms.Spinor.ActualSpinSlotAlgebra
public import ProjectiveTwistorEinsteinGerms.Spinor.ABCRawRestoration

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.MInputABCImageAction

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial
open OneSidedTensorAverage ActualSpinSlotAlgebra ActualLowerStripInput
open BiTensorDiagonal BiTensorDifferentiation BiTensorHomogeneous TensorAverageAdjoint
open TensorUpperIsometry ActualABCAssembly ActualSpencerSpectralComponents
open ActualSpencerComplementaryInverse TwoSpinExchangeCompression TwoSpinProjectionAlgebra
open scoped BigOperators

private theorem joint_zero (n m : ℕ) :
    jointDiagonal n m (0 : MixedInput ℂ n m) = 0 := by
  simpa only [jointLinear_apply] using (jointLinear n m).map_zero

private theorem leftInput_lower_zero (n m : ℕ) (T : SpinIndex → MixedInput ℂ n m) :
    leftInput (n + 1) m (fun ab => TensorLowerNorm.lower n m (T ab.2) ab.1) = 0 := by
  funext ab
  apply joint_diagonal_injective (n + 1) m
  change _ = jointDiagonal (n + 1) m (0 : MixedInput ℂ (n + 1) m)
  rw [joint_leftInput, joint_zero]
  have hz : (∑ c : SpinIndex, C (X c) *
      jointDiagonal (n + 1) m (TensorLowerNorm.lower n m (T ab.2) c)) = 0 := by
    simp [Fin.sum_univ_two, TensorLowerNorm.joint_lower]
    ring
  rw [hz, map_zero]

private theorem rightInput_lower_zero (n m : ℕ) (T : SpinIndex → MixedInput ℂ n m) :
    rightInput n (m + 1) (fun ab => TensorRightLowerNorm.rightLower n m (T ab.1) ab.2) = 0 := by
  funext ab
  apply joint_diagonal_injective n (m + 1)
  change _ = jointDiagonal n (m + 1) (0 : MixedInput ℂ n (m + 1))
  rw [joint_rightInput, joint_zero]
  have hz : (∑ c : SpinIndex, X c *
      jointDiagonal n (m + 1) (TensorRightLowerNorm.rightLower n m (T ab.1) c)) = 0 := by
    simp [Fin.sum_univ_two, TensorRightLowerNorm.joint_rightLower]
    ring
  rw [hz]
  simp [rightNormalized, rightWordDerivative]

private theorem leftInput_upper_fixed (n m : ℕ) (T : SpinIndex → MixedInput ℂ (n + 1) m) :
    leftInput n m (fun ab => TensorUpperIsometry.leftUpper n m (T ab.2) ab.1) =
      fun ab => TensorUpperIsometry.leftUpper n m (T ab.2) ab.1 := by
  funext ab
  apply joint_diagonal_injective n m
  rw [joint_leftInput, joint_leftUpper]
  have he : (∑ c : SpinIndex, C (X c) *
      jointDiagonal n m (TensorUpperIsometry.leftUpper n m (T ab.2) c)) =
      jointDiagonal (n + 1) m (T ab.2) := by
    apply MvPolynomial.ext
    intro d
    simp only [Fin.sum_univ_two, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      joint_leftUpper, coeff_C_mul, leftNormalized_coeff, TensorLowerNorm.normalized_single]
    exact NormalizedFreeIndexPolynomial.contract_upper n _
      (joint_coeff_homogeneous (n + 1) m (T ab.2) d)
  rw [he]

private theorem rightInput_upper_fixed (n m : ℕ) (T : SpinIndex → MixedInput ℂ n (m + 1)) :
    rightInput n m (fun ab => TensorUpperIsometry.rightUpper n m (T ab.1) ab.2) =
      fun ab => TensorUpperIsometry.rightUpper n m (T ab.1) ab.2 := by
  funext ab
  apply joint_diagonal_injective n m
  rw [joint_rightInput, joint_rightUpper]
  have he : (∑ c : SpinIndex, X c *
      jointDiagonal n m (TensorUpperIsometry.rightUpper n m (T ab.1) c)) =
      jointDiagonal n (m + 1) (T ab.1) := by
    apply BiTensorHomogeneous.coefficientSlice_ext
    intro d
    simp only [Fin.sum_univ_two, map_add, coefficientSlice_X_mul, joint_rightUpper,
      coefficientSlice_rightNormalized, TensorLowerNorm.normalized_single]
    exact NormalizedFreeIndexPolynomial.contract_upper m _
      (joint_slice_homogeneous n (m + 1) (T ab.1) d)
  rw [he]

private theorem projector_of_sides (n m : ℕ) (l r : Bool) (D : Index → MixedInput ℂ n m)
    (hL : leftInput n m D = if l then D else 0)
    (hR : rightInput n m D = if r then D else 0) :
    projectComponent n m l r D = D := by
  apply originalArray_injective n m
  rw [originalArray_projectComponent]
  have eL := congrArg (originalArray n m) hL
  have eR := congrArg (originalArray n m) hR
  rw [originalArray_leftInput] at eL
  rw [originalArray_rightInput] at eR
  cases l <;> cases r <;>
    simp_all [TwoSpinProjectionAlgebra.component, originalArray_zero]

/-- Actual raw A restoration lies in the ORIGINAL -+ image. -/
theorem A_image (n m : ℕ) (U : MixedInput ℂ n (m + 2)) :
    projectComponent (n + 1) (m + 1) false true (restoreA n m U) = restoreA n m U := by
  apply projector_of_sides
  · exact leftInput_lower_zero n (m + 1) (fun b => TensorUpperIsometry.rightUpper n (m + 1) U b)
  · have hform : restoreA n m U =
        (fun ab : Index => TensorUpperIsometry.rightUpper (n + 1) (m + 1)
          (TensorLowerNorm.lower n (m + 2) U ab.1) ab.2) := by
      funext ab
      exact (lower_upper n (m + 1) U ab.1 ab.2).symm
    change rightInput (n + 1) (m + 1) (restoreA n m U) = restoreA n m U
    rw [hform]
    exact rightInput_upper_fixed (n + 1) (m + 1) (TensorLowerNorm.lower n (m + 2) U)

/-- Actual raw B restoration lies in the ORIGINAL +- image. -/
theorem B_image (n m : ℕ) (U : MixedInput ℂ (n + 2) m) :
    projectComponent (n + 1) (m + 1) true false (restoreB n m U) = restoreB n m U := by
  apply projector_of_sides
  · have hform : restoreB n m U =
        (fun ab : Index => TensorUpperIsometry.leftUpper (n + 1) (m + 1)
          (TensorRightLowerNorm.rightLower (n + 2) m U ab.2) ab.1) := by
      funext ab
      exact (upper_lower (n + 1) m U ab.1 ab.2).symm
    change leftInput (n + 1) (m + 1) (restoreB n m U) = restoreB n m U
    rw [hform]
    exact leftInput_upper_fixed (n + 1) (m + 1) (TensorRightLowerNorm.rightLower (n + 2) m U)
  · exact rightInput_lower_zero (n + 1) m (TensorUpperIsometry.leftUpper (n + 1) m U)

/-- Actual raw C restoration lies in the ORIGINAL -- image. -/
theorem C_image (n m : ℕ) (U : MixedInput ℂ n m) :
    projectComponent (n + 1) (m + 1) false false (restoreC n m U) = restoreC n m U := by
  apply projector_of_sides
  · exact leftInput_lower_zero n (m + 1) (TensorRightLowerNorm.rightLower n m U)
  · have hform : restoreC n m U =
        (fun ab : Index => TensorRightLowerNorm.rightLower (n + 1) m
          (TensorLowerNorm.lower n m U ab.1) ab.2) := by
      funext ab
      exact lower_lower n m U ab.1 ab.2
    change rightInput (n + 1) (m + 1) (restoreC n m U) = 0
    rw [hform]
    exact rightInput_lower_zero (n + 1) m (TensorLowerNorm.lower n m U)

theorem MInput_A (n m : ℕ) (U : MixedInput ℂ n (m + 2)) :
    MInput n m (restoreA n m U) =
      (((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) + 1)) • restoreA n m U := by
  have hp := A_image n m U
  calc
    _ = MInput n m (projectComponent (n + 1) (m + 1) false true (restoreA n m U)) :=
      congrArg (MInput n m) hp.symm
    _ = _ := by
      unfold MInput
      rw [projectComponent_action, projectComponent_action, projectComponent_action]
      simp [hp]

theorem MInput_B (n m : ℕ) (U : MixedInput ℂ (n + 2) m) :
    MInput n m (restoreB n m U) =
      (((m + 1 : ℕ) : ℂ) / (((m + 1 : ℕ) : ℂ) + 1)) • restoreB n m U := by
  have hp := B_image n m U
  calc
    _ = MInput n m (projectComponent (n + 1) (m + 1) true false (restoreB n m U)) :=
      congrArg (MInput n m) hp.symm
    _ = _ := by
      unfold MInput
      rw [projectComponent_action, projectComponent_action, projectComponent_action]
      simp [hp]

theorem MInput_C (n m : ℕ) (U : MixedInput ℂ n m) :
    MInput n m (restoreC n m U) =
      ((((n + 1 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ)) /
        (((n + 1 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) - 1)) • restoreC n m U := by
  have hp := C_image n m U
  calc
    _ = MInput n m (projectComponent (n + 1) (m + 1) false false (restoreC n m U)) :=
      congrArg (MInput n m) hp.symm
    _ = _ := by
      unfold MInput
      rw [projectComponent_action, projectComponent_action, projectComponent_action]
      simp [hp]


private theorem projector_add (n m : ℕ) (l r : Bool) (D E : Index → MixedInput ℂ n m) :
    projectComponent n m l r (D + E) = projectComponent n m l r D + projectComponent n m l r E := by
  apply originalArray_injective n m
  rw [originalArray_projectComponent, originalArray_add, map_add,
    originalArray_add, originalArray_projectComponent, originalArray_projectComponent]

private theorem MInput_add (n m : ℕ) (D E : Index → MixedInput ℂ (n + 1) (m + 1)) :
    MInput n m (D + E) = MInput n m D + MInput n m E := by
  unfold MInput
  rw [projector_add, projector_add, projector_add]
  simp only [smul_add]
  module

private theorem restoreA_smul (n m : ℕ) (z : ℂ) (U : MixedInput ℂ n (m + 2)) :
    restoreA n m (z • U) = z • restoreA n m U := by
  funext ab
  change leftLowerLinear n (m + 1) ab.1 (rightUpperLinear n (m + 1) ab.2 (z • U)) =
    z • leftLowerLinear n (m + 1) ab.1 (rightUpperLinear n (m + 1) ab.2 U)
  rw [map_smul, map_smul]

private theorem restoreB_smul (n m : ℕ) (z : ℂ) (U : MixedInput ℂ (n + 2) m) :
    restoreB n m (z • U) = z • restoreB n m U := by
  funext ab
  change rightLowerLinear (n + 1) m ab.2 (leftUpperLinear (n + 1) m ab.1 (z • U)) =
    z • rightLowerLinear (n + 1) m ab.2 (leftUpperLinear (n + 1) m ab.1 U)
  rw [map_smul, map_smul]

private theorem restoreC_smul (n m : ℕ) (z : ℂ) (U : MixedInput ℂ n m) :
    restoreC n m (z • U) = z • restoreC n m U := by
  funext ab
  change leftLowerLinear n (m + 1) ab.1 (rightLowerLinear n m ab.2 (z • U)) =
    z • leftLowerLinear n (m + 1) ab.1 (rightLowerLinear n m ab.2 U)
  rw [map_smul, map_smul]

/-- The SAME original operator on the full restored ABC image is exact
blockwise coefficient scaling. There is no assumed span or projection
field, and no change of norm or restoration normalization. -/
theorem MInput_ABC_scaling (n m : ℕ)
    (A : MixedInput ℂ n (m + 2)) (B : MixedInput ℂ (n + 2) m) (C : MixedInput ℂ n m) :
    MInput n m (restoreA n m A + restoreB n m B + restoreC n m C) =
      restoreA n m ((((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) + 1)) • A) +
      restoreB n m ((((m + 1 : ℕ) : ℂ) / (((m + 1 : ℕ) : ℂ) + 1)) • B) +
      restoreC n m (((((n + 1 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ)) /
        (((n + 1 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) - 1)) • C) := by
  rw [MInput_add, MInput_add, MInput_A, MInput_B, MInput_C,
    restoreA_smul, restoreB_smul, restoreC_smul]

end ProjectiveTwistorEinsteinGerms.MInputABCImageAction
end
