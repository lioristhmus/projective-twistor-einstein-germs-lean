module

public import ProjectiveTwistorEinsteinGerms.Spinor.OneSidedTensorAverage
public import ProjectiveTwistorEinsteinGerms.Spinor.TensorRightLowerNorm
public import ProjectiveTwistorEinsteinGerms.Spinor.BiLowerStripPolynomial

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualLowerStripInput

open FixedTangent Spinor TensorProduct MvPolynomial BiTensorDiagonal BiTensorDifferentiation
open TensorAverageAdjoint OneSidedTensorAverage BiLowerStripPolynomial
open TwoSpinExchangeCompression ActualSpencerSpectralComponents
open scoped BigOperators

theorem joint_sub (n m : ℕ) (U V : MixedInput ℂ n m) :
    jointDiagonal n m (U - V) = jointDiagonal n m U - jointDiagonal n m V := by
  simpa only [jointLinear_apply] using (jointLinear n m).map_sub U V

/-- q/(q+1) for the original positive degree q=n+1. -/
def stripRatio (n : ℕ) : ℂ := ((n + 1 : ℕ) : ℂ) / ((n + 2 : ℕ) : ℂ)

theorem stripRatio_cancel (n : ℕ) :
    stripRatio n * (((n + 1 : ℕ) : ℂ))⁻¹ = (((n + 2 : ℕ) : ℂ))⁻¹ := by
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  unfold stripRatio
  rw [div_eq_mul_inv]
  calc
    _ = ((((n + 1 : ℕ) : ℂ)) * (((n + 1 : ℕ) : ℂ))⁻¹) * (((n + 2 : ℕ) : ℂ))⁻¹ := by ring
    _ = _ := by rw [mul_inv_cancel₀ hn, one_mul]

theorem stripRatio_norm_le_one (n : ℕ) : ‖stripRatio n‖ ≤ 1 := by
  unfold stripRatio
  rw [Complex.norm_div, Complex.norm_natCast, Complex.norm_natCast]
  apply (div_le_one (by positivity)).mpr
  exact_mod_cast Nat.le_succ (n + 1)

/-- The actual ORIGINAL normalized alternating slot contraction. -/
def stripInputLeft (n m : ℕ) (T : SpinIndex → MixedInput ℂ (n + 1) m) : MixedInput ℂ n m :=
  stripRatio n • (TensorUpperIsometry.leftUpper n m (T 1) 0 -
    TensorUpperIsometry.leftUpper n m (T 0) 1)

def stripInputRight (n m : ℕ) (T : SpinIndex → MixedInput ℂ n (m + 1)) : MixedInput ℂ n m :=
  stripRatio m • (TensorUpperIsometry.rightUpper n m (T 1) 0 -
    TensorUpperIsometry.rightUpper n m (T 0) 1)

theorem joint_stripInputLeft (n m : ℕ) (T : SpinIndex → MixedInput ℂ (n + 1) m) :
    jointDiagonal n m (stripInputLeft n m T) =
      stripLeft (n + 1) (fun c => jointDiagonal (n + 1) m (T c)) := by
  calc
    _ = stripRatio n •
        ((((n + 1 : ℕ) : ℂ))⁻¹ • derivativeLeft 0 (jointDiagonal (n + 1) m (T 1)) -
          (((n + 1 : ℕ) : ℂ))⁻¹ • derivativeLeft 1 (jointDiagonal (n + 1) m (T 0))) := by
      rw [stripInputLeft, joint_smul, joint_sub, TensorUpperIsometry.joint_leftUpper,
        TensorUpperIsometry.joint_leftUpper, leftNormalized_single, leftNormalized_single]
    _ = (((n + 2 : ℕ) : ℂ))⁻¹ •
        (derivativeLeft 0 (jointDiagonal (n + 1) m (T 1)) -
          derivativeLeft 1 (jointDiagonal (n + 1) m (T 0))) := by
      rw [← smul_sub, smul_smul, stripRatio_cancel]
    _ = _ := rfl

theorem joint_stripInputRight (n m : ℕ) (T : SpinIndex → MixedInput ℂ n (m + 1)) :
    jointDiagonal n m (stripInputRight n m T) =
      stripRight (m + 1) (fun c => jointDiagonal n (m + 1) (T c)) := by
  calc
    _ = stripRatio m •
        ((((m + 1 : ℕ) : ℂ))⁻¹ • pderiv 0 (jointDiagonal n (m + 1) (T 1)) -
          (((m + 1 : ℕ) : ℂ))⁻¹ • pderiv 1 (jointDiagonal n (m + 1) (T 0))) := by
      rw [stripInputRight, joint_smul, joint_sub, TensorUpperIsometry.joint_rightUpper,
        TensorUpperIsometry.joint_rightUpper, rightNormalized_single, rightNormalized_single]
    _ = (((m + 2 : ℕ) : ℂ))⁻¹ •
        (pderiv 0 (jointDiagonal n (m + 1) (T 1)) -
          pderiv 1 (jointDiagonal n (m + 1) (T 0))) := by
      rw [← smul_sub, smul_smul, stripRatio_cancel]
    _ = _ := rfl

theorem joint_lowerLeft (n m : ℕ) (U : MixedInput ℂ n m) (a : SpinIndex) :
    jointDiagonal (n + 1) m (TensorLowerNorm.lower n m U a) = lowerLeft (jointDiagonal n m U) a :=
  TensorLowerNorm.joint_lower n m U a

theorem joint_lowerRight (n m : ℕ) (U : MixedInput ℂ n m) (a : SpinIndex) :
    jointDiagonal n (m + 1) (TensorRightLowerNorm.rightLower n m U a) =
      lowerRight (jointDiagonal n m U) a := TensorRightLowerNorm.joint_rightLower n m U a

/-- Original positive-rank left lower complement, factored through the
actual normalized stripping and the unchanged original raw lower inclusion. -/
theorem actual_left_lower (n m : ℕ) (D : Index → MixedInput ℂ (n + 1) m) (a b : SpinIndex) :
    D (a, b) - leftInput (n + 1) m D (a, b) =
      TensorLowerNorm.lower n m (stripInputLeft n m (fun c => D (c, b))) a := by
  apply joint_diagonal_injective (n + 1) m
  rw [joint_sub, joint_leftInput, joint_lowerLeft, joint_stripInputLeft]
  exact left_lower_complement (n + 1) (fun c => jointDiagonal (n + 1) m (D (c, b)))
    (fun c d => BiTensorHomogeneous.joint_coeff_homogeneous (n + 1) m (D (c, b)) d) a

theorem actual_right_lower (n m : ℕ) (D : Index → MixedInput ℂ n (m + 1)) (a b : SpinIndex) :
    D (a, b) - rightInput n (m + 1) D (a, b) =
      TensorRightLowerNorm.rightLower n m (stripInputRight n m (fun c => D (a, c))) b := by
  apply joint_diagonal_injective n (m + 1)
  rw [joint_sub, joint_rightInput, joint_lowerRight, joint_stripInputRight]
  exact right_lower_complement (m + 1) (fun c => jointDiagonal n (m + 1) (D (a, c)))
    (fun c d => BiTensorHomogeneous.joint_slice_homogeneous n (m + 1) (D (a, c)) d) b

theorem zero_slot_average (T : OuterSpinSymmetrization.SlotArray (Option (Fin 0))) :
    OuterSpinSymmetrization.average T = T := by
  apply OuterSpinSymmetrization.average_eq_self
  intro π u
  apply congrArg T
  funext z
  have hn (s : Option (Fin 0)) : s = none := by
    cases s with
    | none => rfl
    | some i => exact Fin.elim0 i
  change u (π z) = u z
  rw [hn (π z), hn z]

theorem leftInput_zero (m : ℕ) (D : Index → MixedInput ℂ 0 m) : leftInput 0 m D = D := by
  apply originalArray_injective 0 m
  rw [originalArray_leftInput]
  funext u p
  exact congrFun (zero_slot_average (fun v => originalArray 0 m D v p)) u

theorem rightInput_zero (n : ℕ) (D : Index → MixedInput ℂ n 0) : rightInput n 0 D = D := by
  apply originalArray_injective n 0
  rw [originalArray_rightInput]
  funext u p
  exact congrFun (zero_slot_average (originalArray n 0 D u)) p

theorem left_rank_zero_complement (m : ℕ) (D : Index → MixedInput ℂ 0 m) :
    D - leftInput 0 m D = 0 := by
  rw [leftInput_zero]
  funext a
  exact sub_self (D a)

theorem right_rank_zero_complement (n : ℕ) (D : Index → MixedInput ℂ n 0) :
    D - rightInput n 0 D = 0 := by
  rw [rightInput_zero]
  funext a
  exact sub_self (D a)

end ProjectiveTwistorEinsteinGerms.ActualLowerStripInput
end
