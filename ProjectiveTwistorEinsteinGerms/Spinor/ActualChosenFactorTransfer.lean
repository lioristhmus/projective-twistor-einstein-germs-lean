module

public import ProjectiveTwistorEinsteinGerms.Spinor.BiOutputTransfer
public import ProjectiveTwistorEinsteinGerms.Spinor.BiTensorHomogeneous
public import ProjectiveTwistorEinsteinGerms.Spinor.TensorCreationAdjoint

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualChosenFactorTransfer

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial
open BiTensorDiagonal BiTensorDifferentiation BiTensorHomogeneous BiOpeningAlgebra BiSpinSwap
open ActualSecondOpening BiOutputTransfer TensorAverageAdjoint TensorCreationAdjoint TensorUpperIsometry
open scoped BigOperators

/-- Original factorial-averaged free-output insertion, coefficient ONE. -/
def contractTensorLeft (n m : ℕ) (T : SpinIndex → MixedInput ℂ n m) : MixedInput ℂ (n + 1) m :=
  ∑ c : SpinIndex, create n m (T c) c

theorem contractTensorLeft_joint (n m : ℕ) (T : SpinIndex → MixedInput ℂ n m) :
    jointDiagonal (n + 1) m (contractTensorLeft n m T) =
      contractLeft (fun c => jointDiagonal n m (T c)) := by
  rw [contractTensorLeft, Fin.sum_univ_two, joint_add, joint_create, joint_create]
  rfl

def contractTensorRight (n m : ℕ) (T : SpinIndex → MixedInput ℂ n m) : MixedInput ℂ n (m + 1) :=
  TensorRightLowerNorm.swap (m + 1) n
    (contractTensorLeft m n (fun c => TensorRightLowerNorm.swap n m (T c)))

theorem contractTensorRight_joint (n m : ℕ) (T : SpinIndex → MixedInput ℂ n m) :
    jointDiagonal n (m + 1) (contractTensorRight n m T) =
      contractRight (fun c => jointDiagonal n m (T c)) := by
  simp only [contractTensorRight, ← flip_joint, contractTensorLeft_joint,
    flip_contractLeft, flip_involutive]

/-- Literal normalized derivative followed by the ORIGINAL averaged
output insertion. This is an actual tensor family, not a polynomial proxy. -/
def transferTensorLeft (n m : ℕ) (T : SpinIndex → MixedInput ℂ (n + 1) m)
    (a : SpinIndex) : MixedInput ℂ (n + 1) m :=
  ∑ c : SpinIndex, create n m (leftUpper n m (T c) a) c

theorem transferTensorLeft_joint (n m : ℕ) (T : SpinIndex → MixedInput ℂ (n + 1) m) (a : SpinIndex) :
    jointDiagonal (n + 1) m (transferTensorLeft n m T a) =
      transferLeft (n + 1) (fun c => jointDiagonal (n + 1) m (T c)) a := by
  rw [transferTensorLeft, Fin.sum_univ_two, joint_add, joint_create, joint_create,
    joint_leftUpper, joint_leftUpper, leftNormalized_single, leftNormalized_single]
  simp only [transferLeft, contractLeft, mul_smul_comm, ← smul_add]

def transferTensorRight (n m : ℕ) (T : SpinIndex → MixedInput ℂ n (m + 1))
    (a : SpinIndex) : MixedInput ℂ n (m + 1) :=
  TensorRightLowerNorm.swap (m + 1) n
    (transferTensorLeft m n (fun c => TensorRightLowerNorm.swap n (m + 1) (T c)) a)

theorem transferTensorRight_joint (n m : ℕ) (T : SpinIndex → MixedInput ℂ n (m + 1)) (a : SpinIndex) :
    jointDiagonal n (m + 1) (transferTensorRight n m T a) =
      transferRight (m + 1) (fun c => jointDiagonal n (m + 1) (T c)) a := by
  simp only [transferTensorRight, ← flip_joint, transferTensorLeft_joint,
    flip_transferLeft, flip_involutive]

theorem contract_transfer_poly (N : ℕ) (D : SpinIndex → Poly)
    (hD : ∀ c, (D c).IsHomogeneous N) (hN : 0 < N) :
    contract (fun a => (N : ℂ)⁻¹ • contract (fun c => pderiv a (D c))) = contract D := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  calc
    _ = (N : ℂ)⁻¹ • (X 0 * (X 0 * pderiv 0 (D 0) + X 1 * pderiv 1 (D 0)) +
        X 1 * (X 0 * pderiv 0 (D 1) + X 1 * pderiv 1 (D 1))) := by
      simp only [contract, ← C_mul']
      ring
    _ = (N : ℂ)⁻¹ • (X 0 * ((N : ℂ) • D 0) + X 1 * ((N : ℂ) • D 1)) := by
      rw [euler_two N (D 0) (hD 0), euler_two N (D 1) (hD 1)]
    _ = contract D := by
      rw [mul_smul_comm, mul_smul_comm, ← smul_add, smul_smul, inv_mul_cancel₀ hn, one_smul]
      rfl

/-- Euler's identity is derived for the ORIGINAL actual mixed outputs
in each independent spin factor; no homogeneity or purity premise is added. -/
theorem contract_transfer_left_actual (N M : ℕ) (T : SpinIndex → MixedInput ℂ N M) (hN : 0 < N) :
    contractLeft (transferLeft N (fun c => jointDiagonal N M (T c))) =
      contractLeft (fun c => jointDiagonal N M (T c)) := by
  apply MvPolynomial.ext
  intro d
  simp only [contractLeft_coeff, transferLeft, coeff_smul, derivativeLeft_coeff]
  exact contract_transfer_poly N (fun c => (jointDiagonal N M (T c)).coeff d)
    (fun c => joint_coeff_homogeneous N M (T c) d) hN

theorem contract_transfer_right_actual (N M : ℕ) (T : SpinIndex → MixedInput ℂ N M) (hM : 0 < M) :
    contractRight (transferRight M (fun c => jointDiagonal N M (T c))) =
      contractRight (fun c => jointDiagonal N M (T c)) := by
  have h := contract_transfer_left_actual M N (fun c => TensorRightLowerNorm.swap N M (T c)) hM
  simp only [← flip_joint] at h
  have hf := congrArg BiSpinSwap.flip h
  simpa only [flip_contractLeft, flip_transferLeft, flip_involutive] using hf

theorem contractTensorLeft_transfer (n m : ℕ) (T : SpinIndex → MixedInput ℂ (n + 1) m) :
    contractTensorLeft (n + 1) m (transferTensorLeft n m T) = contractTensorLeft (n + 1) m T := by
  apply joint_diagonal_injective _ _
  rw [contractTensorLeft_joint, contractTensorLeft_joint]
  simp_rw [transferTensorLeft_joint]
  exact contract_transfer_left_actual (n + 1) m T (by omega)

theorem contractTensorRight_transfer (n m : ℕ) (T : SpinIndex → MixedInput ℂ n (m + 1)) :
    contractTensorRight n (m + 1) (transferTensorRight n m T) = contractTensorRight n (m + 1) T := by
  apply joint_diagonal_injective _ _
  rw [contractTensorRight_joint, contractTensorRight_joint]
  simp_rw [transferTensorRight_joint]
  exact contract_transfer_right_actual n (m + 1) T (by omega)

/-- Original averaged upper projection of a free exterior slot and the
symmetric output slots, using the original normalized upper inclusion. -/
def upperProjectLeft (n m : ℕ) (T : SpinIndex → MixedInput ℂ n m) (a : SpinIndex) : MixedInput ℂ n m :=
  leftUpper n m (contractTensorLeft n m T) a

def upperProjectRight (n m : ℕ) (T : SpinIndex → MixedInput ℂ n m) (a : SpinIndex) : MixedInput ℂ n m :=
  rightUpper n m (contractTensorRight n m T) a

theorem upperProjectLeft_joint (n m : ℕ) (T : SpinIndex → MixedInput ℂ n m) (a : SpinIndex) :
    jointDiagonal n m (upperProjectLeft n m T a) =
      leftNormalized (n + 1) [a] (contractLeft (fun c => jointDiagonal n m (T c))) := by
  rw [upperProjectLeft, joint_leftUpper, contractTensorLeft_joint]

theorem upperProjectRight_joint (n m : ℕ) (T : SpinIndex → MixedInput ℂ n m) (a : SpinIndex) :
    jointDiagonal n m (upperProjectRight n m T a) =
      rightNormalized (m + 1) [a] (contractRight (fun c => jointDiagonal n m (T c))) := by
  rw [upperProjectRight, joint_rightUpper, contractTensorRight_joint]

theorem contractTensorLeft_upper (n m : ℕ) (E : MixedInput ℂ (n + 1) m) :
    contractTensorLeft n m (leftUpper n m E) = E := by
  apply joint_diagonal_injective _ _
  rw [contractTensorLeft_joint]
  simp_rw [joint_leftUpper]
  apply MvPolynomial.ext
  intro d
  simp only [contractLeft_coeff, leftNormalized_coeff, TensorLowerNorm.normalized_single]
  exact contract_upper n _ (joint_coeff_homogeneous (n + 1) m E d)

theorem contractTensorRight_upper (n m : ℕ) (E : MixedInput ℂ n (m + 1)) :
    contractTensorRight n m (rightUpper n m E) = E := by
  apply joint_diagonal_injective _ _
  rw [contractTensorRight_joint]
  simp_rw [joint_rightUpper]
  have h := congrArg (jointDiagonal (m + 1) n)
    (contractTensorLeft_upper m n (TensorRightLowerNorm.swap n (m + 1) E))
  rw [contractTensorLeft_joint] at h
  simp_rw [joint_leftUpper] at h
  simp only [← flip_joint] at h
  have hf := congrArg BiSpinSwap.flip h
  simpa only [flip_contractLeft, flip_leftNormalized, flip_involutive] using hf

theorem upperProjectLeft_idempotent (n m : ℕ) (T : SpinIndex → MixedInput ℂ n m) :
    upperProjectLeft n m (upperProjectLeft n m T) = upperProjectLeft n m T := by
  funext a
  unfold upperProjectLeft
  rw [contractTensorLeft_upper]

theorem upperProjectRight_idempotent (n m : ℕ) (T : SpinIndex → MixedInput ℂ n m) :
    upperProjectRight n m (upperProjectRight n m T) = upperProjectRight n m T := by
  funext a
  unfold upperProjectRight
  rw [contractTensorRight_upper]

theorem upper_transfer_left (n m : ℕ) (T : SpinIndex → MixedInput ℂ (n + 1) m) (a : SpinIndex) :
    upperProjectLeft (n + 1) m (transferTensorLeft n m T) a =
      leftUpper (n + 1) m (contractTensorLeft (n + 1) m T) a := by
  rw [upperProjectLeft, contractTensorLeft_transfer]

theorem upper_transfer_right (n m : ℕ) (T : SpinIndex → MixedInput ℂ n (m + 1)) (a : SpinIndex) :
    upperProjectRight n (m + 1) (transferTensorRight n m T) a =
      rightUpper n (m + 1) (contractTensorRight n (m + 1) T) a := by
  rw [upperProjectRight, contractTensorRight_transfer]

end ProjectiveTwistorEinsteinGerms.ActualChosenFactorTransfer
end
