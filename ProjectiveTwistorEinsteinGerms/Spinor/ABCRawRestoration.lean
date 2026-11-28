module

public import ProjectiveTwistorEinsteinGerms.Spinor.TensorUpperIsometry
public import ProjectiveTwistorEinsteinGerms.Spinor.TensorRightLowerNorm

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualABCAssembly

open FixedTangent Spinor TensorUpperIsometry

/-- The unchanged original raw-lower restoration of a -+ stripped tensor. -/
def restoreA (n m : ℕ) (U : MixedInput ℂ n (m + 2)) :
    (SpinIndex × SpinIndex) → MixedInput ℂ (n + 1) (m + 1) :=
  fun a => TensorLowerNorm.lower n (m + 1) (rightUpper n (m + 1) U a.2) a.1

def restoreB (n m : ℕ) (U : MixedInput ℂ (n + 2) m) :
    (SpinIndex × SpinIndex) → MixedInput ℂ (n + 1) (m + 1) :=
  fun a => TensorRightLowerNorm.rightLower (n + 1) m (leftUpper (n + 1) m U a.1) a.2

def restoreC (n m : ℕ) (U : MixedInput ℂ n m) :
    (SpinIndex × SpinIndex) → MixedInput ℂ (n + 1) (m + 1) :=
  fun a => TensorLowerNorm.lower n (m + 1) (TensorRightLowerNorm.rightLower n m U a.2) a.1

end ProjectiveTwistorEinsteinGerms.ActualABCAssembly

namespace ProjectiveTwistorEinsteinGerms.ABCRawRestoration

open FixedTangent Spinor TensorProduct FullTensorHermitianNorm ActualABCAssembly TensorUpperIsometry
open scoped BigOperators

/-- All ordered components, including the two outer spin indices. This is
definitionally the original Spencer outerReadout, without its curvature imports. -/
def outerTensor (n m : ℕ) (D : (SpinIndex × SpinIndex) → MixedInput ℂ n m) :
    EuclideanSpace ℂ ((SpinIndex × SpinIndex) × FullIndex n m) :=
  WithLp.toLp 2 (fun s => fullTensor n m (D s.1) s.2)

theorem outerTensor_injective (n m : ℕ) : Function.Injective (outerTensor n m) := by
  intro D E h
  funext a
  apply fullTensor_injective n m
  ext s
  exact congrArg (fun T : EuclideanSpace ℂ ((SpinIndex × SpinIndex) × FullIndex n m) => T (a, s)) h

theorem outerTensor_add (n m : ℕ) (D E : (SpinIndex × SpinIndex) → MixedInput ℂ n m) :
    outerTensor n m (D + E) = outerTensor n m D + outerTensor n m E := by
  ext s
  exact congrArg (fun T : EuclideanSpace ℂ (FullIndex n m) => T s.2)
    ((fullTensor n m).map_add (D s.1) (E s.1))

theorem outerTensor_smul (n m : ℕ) (c : ℂ) (D : (SpinIndex × SpinIndex) → MixedInput ℂ n m) :
    outerTensor n m (c • D) = c • outerTensor n m D := by
  ext s
  exact congrArg (fun T : EuclideanSpace ℂ (FullIndex n m) => T s.2)
    ((fullTensor n m).map_smul c (D s.1))

theorem outerTensor_norm_sq (n m : ℕ) (D : (SpinIndex × SpinIndex) → MixedInput ℂ n m) :
    ‖outerTensor n m D‖ ^ 2 = ∑ a : SpinIndex × SpinIndex, fullNorm n m (D a) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  exact (EuclideanSpace.norm_sq_eq (fullTensor n m (D a))).symm

def lowerRatio (n : ℕ) : ℝ := ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)

theorem lowerRatio_nonneg (n : ℕ) : 0 ≤ lowerRatio n := by
  unfold lowerRatio
  positivity

theorem lowerRatio_le_two (n : ℕ) : lowerRatio n ≤ 2 := by
  unfold lowerRatio
  rw [div_le_iff₀ (by positivity)]
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Exact full-component norm identities, before taking the coarse bound. -/
theorem restoreA_energy (n m : ℕ) (U : MixedInput ℂ n (m + 2)) :
    ‖outerTensor (n + 1) (m + 1) (restoreA n m U)‖ ^ 2 =
      lowerRatio n * fullNorm n (m + 2) U ^ 2 := by
  rw [outerTensor_norm_sq, Fintype.sum_prod_type]
  change (∑ a : SpinIndex, ∑ b : SpinIndex,
    fullNorm (n + 1) (m + 1) (TensorLowerNorm.lower n (m + 1)
      (rightUpper n (m + 1) U b) a) ^ 2) = _
  rw [Finset.sum_comm]
  simp_rw [TensorLowerNorm.lower_energy]
  rw [← Finset.mul_sum, rightUpper_energy]
  rfl

theorem restoreB_energy (n m : ℕ) (U : MixedInput ℂ (n + 2) m) :
    ‖outerTensor (n + 1) (m + 1) (restoreB n m U)‖ ^ 2 =
      lowerRatio m * fullNorm (n + 2) m U ^ 2 := by
  rw [outerTensor_norm_sq, Fintype.sum_prod_type]
  change (∑ a : SpinIndex, ∑ b : SpinIndex,
    fullNorm (n + 1) (m + 1) (TensorRightLowerNorm.rightLower (n + 1) m
      (leftUpper (n + 1) m U a) b) ^ 2) = _
  simp_rw [TensorRightLowerNorm.rightLower_energy]
  rw [← Finset.mul_sum, leftUpper_energy]
  rfl

theorem restoreC_energy (n m : ℕ) (U : MixedInput ℂ n m) :
    ‖outerTensor (n + 1) (m + 1) (restoreC n m U)‖ ^ 2 =
      lowerRatio n * lowerRatio m * fullNorm n m U ^ 2 := by
  rw [outerTensor_norm_sq, Fintype.sum_prod_type]
  change (∑ a : SpinIndex, ∑ b : SpinIndex,
    fullNorm (n + 1) (m + 1) (TensorLowerNorm.lower n (m + 1)
      (TensorRightLowerNorm.rightLower n m U b) a) ^ 2) = _
  rw [Finset.sum_comm]
  simp_rw [TensorLowerNorm.lower_energy]
  rw [← Finset.mul_sum, TensorRightLowerNorm.rightLower_energy]
  exact (mul_assoc _ _ _).symm

theorem restoreA_norm_le (n m : ℕ) (U : MixedInput ℂ n (m + 2)) :
    ‖outerTensor (n + 1) (m + 1) (restoreA n m U)‖ ≤ 2 * fullNorm n (m + 2) U := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (fullNorm_nonneg _ _ _))).mp
  rw [restoreA_energy]
  have h := mul_le_mul_of_nonneg_right (lowerRatio_le_two n) (sq_nonneg (fullNorm n (m + 2) U))
  nlinarith [sq_nonneg (fullNorm n (m + 2) U)]

theorem restoreB_norm_le (n m : ℕ) (U : MixedInput ℂ (n + 2) m) :
    ‖outerTensor (n + 1) (m + 1) (restoreB n m U)‖ ≤ 2 * fullNorm (n + 2) m U := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (fullNorm_nonneg _ _ _))).mp
  rw [restoreB_energy]
  have h := mul_le_mul_of_nonneg_right (lowerRatio_le_two m) (sq_nonneg (fullNorm (n + 2) m U))
  nlinarith [sq_nonneg (fullNorm (n + 2) m U)]

theorem restoreC_norm_le (n m : ℕ) (U : MixedInput ℂ n m) :
    ‖outerTensor (n + 1) (m + 1) (restoreC n m U)‖ ≤ 2 * fullNorm n m U := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (fullNorm_nonneg _ _ _))).mp
  rw [restoreC_energy]
  have h := mul_le_mul (lowerRatio_le_two n) (lowerRatio_le_two m)
    (lowerRatio_nonneg m) (by norm_num : (0 : ℝ) ≤ 2)
  have h' := mul_le_mul_of_nonneg_right h (sq_nonneg (fullNorm n m U))
  nlinarith

end ProjectiveTwistorEinsteinGerms.ABCRawRestoration
end
