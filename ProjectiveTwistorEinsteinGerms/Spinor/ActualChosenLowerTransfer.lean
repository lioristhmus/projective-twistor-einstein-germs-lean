module

public import ProjectiveTwistorEinsteinGerms.Spinor.ActualChosenFactorTransfer

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualChosenLowerTransfer

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial
open BiTensorDiagonal BiTensorDifferentiation BiTensorHomogeneous
open BiOpeningAlgebra BiSpinSwap ActualSecondOpening BiOutputTransfer
open TensorAverageAdjoint TensorUpperIsometry ActualChosenFactorTransfer

private theorem joint_sub (n m : ℕ) (U V : MixedInput ℂ n m) :
    jointDiagonal n m (U - V) = jointDiagonal n m U - jointDiagonal n m V := by
  simpa only [jointLinear_apply] using (jointLinear n m).map_sub U V

private theorem ratio_cancel (n : ℕ) :
    (((n + 1 : ℕ) : ℂ) / ((n + 2 : ℕ) : ℂ)) * ((n + 1 : ℕ) : ℂ)⁻¹ =
      ((n + 2 : ℕ) : ℂ)⁻¹ := by
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [div_eq_mul_inv]
  calc
    _ = ((((n + 1 : ℕ) : ℂ)) * (((n + 1 : ℕ) : ℂ))⁻¹) * (((n + 2 : ℕ) : ℂ))⁻¹ := by ring
    _ = _ := by rw [mul_inv_cancel₀ hn, one_mul]

private theorem right_single (m : ℕ) (a : SpinIndex) (P : BiPoly) :
    rightNormalized (m + 1) [a] P = (((m + 1 : ℕ) : ℂ))⁻¹ • pderiv a P := by
  simp [rightNormalized, rightWordDerivative]

private theorem left_lower_coeff (P : BiPoly) (a : SpinIndex) (d : SpinIndex →₀ ℕ) :
    (lowerLeft P a).coeff d = NormalizedFreeIndexPolynomial.lower (P.coeff d) a := by
  fin_cases a
  · change (-(C (X 1) * P)).coeff d = -(X 1 * P.coeff d)
    have h (Q : BiPoly) : (-Q).coeff d = -(Q.coeff d) := by
      simpa only [MvPolynomial.lcoeff_apply] using
        (MvPolynomial.lcoeff NormalizedFreeIndexPolynomial.Poly d).map_neg Q
    rw [h, coeff_C_mul]
  · change (C (X 0) * P).coeff d = X 0 * P.coeff d
    rw [coeff_C_mul]

private theorem right_lower_slice (P : BiPoly) (a : SpinIndex) (d : SpinIndex →₀ ℕ) :
    coefficientSlice d (lowerRight P a) =
      NormalizedFreeIndexPolynomial.lower (coefficientSlice d P) a := by
  fin_cases a
  · change coefficientSlice d (-(X 1 * P)) = -(X 1 * coefficientSlice d P)
    rw [(coefficientSlice d).map_neg, coefficientSlice_X_mul]
  · change coefficientSlice d (X 0 * P) = X 0 * coefficientSlice d P
    exact coefficientSlice_X_mul d 0 P

/-- Literal original slot contraction, exactly the formula in
ActualLowerStripInput.stripInputLeft; no alternative tensor normalization. -/
private theorem joint_left_strip (n m : ℕ) (T : SpinIndex → MixedInput ℂ (n + 1) m) :
    jointDiagonal n m ((((n + 1 : ℕ) : ℂ) / ((n + 2 : ℕ) : ℂ)) •
      (leftUpper n m (T 1) 0 - leftUpper n m (T 0) 1)) =
      stripLeft (n + 1) (fun c => jointDiagonal (n + 1) m (T c)) := by
  rw [joint_smul, joint_sub, joint_leftUpper, joint_leftUpper,
    BiOutputTransfer.leftNormalized_single, BiOutputTransfer.leftNormalized_single,
    ← smul_sub, smul_smul, ratio_cancel]
  rfl

private theorem joint_right_strip (n m : ℕ) (T : SpinIndex → MixedInput ℂ n (m + 1)) :
    jointDiagonal n m ((((m + 1 : ℕ) : ℂ) / ((m + 2 : ℕ) : ℂ)) •
      (rightUpper n m (T 1) 0 - rightUpper n m (T 0) 1)) =
      stripRight (m + 1) (fun c => jointDiagonal n (m + 1) (T c)) := by
  rw [joint_smul, joint_sub, joint_rightUpper, joint_rightUpper,
    right_single, right_single,
    ← smul_sub, smul_smul, ratio_cancel]
  rfl

/-- The actual normalized alternating slot coefficient gains exactly -1/N,
N=n+1. Homogeneity follows from the actual mixed tensor; it is not a premise. -/
theorem left_transfer (n m : ℕ) (T : SpinIndex → MixedInput ℂ (n + 1) m) :
    (((n + 1 : ℕ) : ℂ) / ((n + 2 : ℕ) : ℂ)) •
        (leftUpper n m (transferTensorLeft n m T 1) 0 -
          leftUpper n m (transferTensorLeft n m T 0) 1) =
      -((n + 1 : ℕ) : ℂ)⁻¹ •
        ((((n + 1 : ℕ) : ℂ) / ((n + 2 : ℕ) : ℂ)) •
          (leftUpper n m (T 1) 0 - leftUpper n m (T 0) 1)) := by
  apply joint_diagonal_injective n m
  rw [joint_left_strip, joint_smul, joint_left_strip]
  simp_rw [transferTensorLeft_joint]
  exact stripLeft_transfer (n + 1) (fun c => jointDiagonal (n + 1) m (T c)) (by omega)

theorem right_transfer (n m : ℕ) (T : SpinIndex → MixedInput ℂ n (m + 1)) :
    (((m + 1 : ℕ) : ℂ) / ((m + 2 : ℕ) : ℂ)) •
        (rightUpper n m (transferTensorRight n m T 1) 0 -
          rightUpper n m (transferTensorRight n m T 0) 1) =
      -((m + 1 : ℕ) : ℂ)⁻¹ •
        ((((m + 1 : ℕ) : ℂ) / ((m + 2 : ℕ) : ℂ)) •
          (rightUpper n m (T 1) 0 - rightUpper n m (T 0) 1)) := by
  apply joint_diagonal_injective n m
  rw [joint_right_strip, joint_smul, joint_right_strip]
  simp_rw [transferTensorRight_joint]
  exact stripRight_transfer (m + 1) (fun c => jointDiagonal n (m + 1) (T c)) (by omega)

/-- The actual lower complement uses the SAME original raw lower inclusion
and N/(N+1) alternating slot contraction, for arbitrary full mixed tensors. -/
theorem left_complement (n m : ℕ) (T : SpinIndex → MixedInput ℂ (n + 1) m) (a : SpinIndex) :
    T a - upperProjectLeft (n + 1) m T a =
      TensorLowerNorm.lower n m
        ((((n + 1 : ℕ) : ℂ) / ((n + 2 : ℕ) : ℂ)) •
          (leftUpper n m (T 1) 0 - leftUpper n m (T 0) 1)) a := by
  apply joint_diagonal_injective (n + 1) m
  rw [joint_sub, upperProjectLeft_joint, TensorLowerNorm.joint_lower, joint_left_strip]
  change jointDiagonal (n + 1) m (T a) -
      leftNormalized (n + 1 + 1) [a] (contractLeft (fun c => jointDiagonal (n + 1) m (T c))) =
    lowerLeft (stripLeft (n + 1) (fun c => jointDiagonal (n + 1) m (T c))) a
  apply MvPolynomial.ext
  intro d
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, leftNormalized_coeff,
    TensorLowerNorm.normalized_single, contractLeft_coeff, left_lower_coeff, stripLeft_coeff]
  have he := congrFun (strip_decomposition (n + 1)
    (fun c => (jointDiagonal (n + 1) m (T c)).coeff d)
    (fun c => BiTensorHomogeneous.joint_coeff_homogeneous (n + 1) m (T c) d)) a
  exact sub_eq_iff_eq_add.mpr (he.trans (add_comm _ _))

theorem right_complement (n m : ℕ) (T : SpinIndex → MixedInput ℂ n (m + 1)) (a : SpinIndex) :
    T a - upperProjectRight n (m + 1) T a =
      TensorRightLowerNorm.rightLower n m
        ((((m + 1 : ℕ) : ℂ) / ((m + 2 : ℕ) : ℂ)) •
          (rightUpper n m (T 1) 0 - rightUpper n m (T 0) 1)) a := by
  apply joint_diagonal_injective n (m + 1)
  rw [joint_sub, upperProjectRight_joint, TensorRightLowerNorm.joint_rightLower, joint_right_strip]
  change jointDiagonal n (m + 1) (T a) -
      rightNormalized (m + 1 + 1) [a] (contractRight (fun c => jointDiagonal n (m + 1) (T c))) =
    lowerRight (stripRight (m + 1) (fun c => jointDiagonal n (m + 1) (T c))) a
  apply BiTensorHomogeneous.coefficientSlice_ext
  intro d
  simp only [(coefficientSlice d).map_sub, coefficientSlice_rightNormalized,
    TensorLowerNorm.normalized_single, contractRight, (coefficientSlice d).map_add,
    coefficientSlice_X_mul, right_lower_slice, stripRight_apply,
    (coefficientSlice d).map_smul, coefficientSlice_pderiv]
  have he := congrFun (strip_decomposition (m + 1)
    (fun c => coefficientSlice d (jointDiagonal n (m + 1) (T c)))
    (fun c => BiTensorHomogeneous.joint_slice_homogeneous n (m + 1) (T c) d)) a
  exact sub_eq_iff_eq_add.mpr (he.trans (add_comm _ _))

theorem left_transfer_complement (n m : ℕ) (T : SpinIndex → MixedInput ℂ (n + 1) m)
    (a : SpinIndex) :
    transferTensorLeft n m T a - upperProjectLeft (n + 1) m (transferTensorLeft n m T) a =
      -((n + 1 : ℕ) : ℂ)⁻¹ • (T a - upperProjectLeft (n + 1) m T a) := by
  rw [left_complement, left_complement, left_transfer]
  apply joint_diagonal_injective (n + 1) m
  rw [joint_smul, TensorLowerNorm.joint_lower, TensorLowerNorm.joint_lower, joint_smul]
  by_cases ha : a = 0
  · simp only [ite_eq_left ha, mul_smul_comm, smul_neg]
  · simp only [ite_eq_right ha, mul_smul_comm]

theorem right_transfer_complement (n m : ℕ) (T : SpinIndex → MixedInput ℂ n (m + 1))
    (a : SpinIndex) :
    transferTensorRight n m T a - upperProjectRight n (m + 1) (transferTensorRight n m T) a =
      -((m + 1 : ℕ) : ℂ)⁻¹ • (T a - upperProjectRight n (m + 1) T a) := by
  rw [right_complement, right_complement, right_transfer]
  apply joint_diagonal_injective n (m + 1)
  rw [joint_smul, TensorRightLowerNorm.joint_rightLower, TensorRightLowerNorm.joint_rightLower, joint_smul]
  by_cases ha : a = 0
  · simp only [ite_eq_left ha, mul_smul_comm, smul_neg]
  · simp only [ite_eq_right ha, mul_smul_comm]

end ProjectiveTwistorEinsteinGerms.ActualChosenLowerTransfer
end
