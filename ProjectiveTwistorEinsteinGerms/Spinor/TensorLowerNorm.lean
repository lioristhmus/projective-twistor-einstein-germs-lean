module

public import ProjectiveTwistorEinsteinGerms.Spinor.TensorCreationAdjoint

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.TensorLowerNorm

open FixedTangent Spinor MvPolynomial FullTensorHermitianNorm NormalizedFreeIndexPolynomial
open NormalizedLowerProduct TensorSlotDiagonal ActualTensorSlotDiagonal BiTensorDiagonal
open BiTensorDifferentiation AveragedTensorDiagonal TensorProductNorm
open TensorAverageAdjoint TensorUpperIsometry TensorCreationAdjoint
open scoped BigOperators

theorem normalized_single (n : ℕ) (a : SpinIndex) (P : Poly) :
    normalized (n + 1) [a] P = upper n P a := by
  simp [normalized, wordDerivative, upper]

theorem upper_creation_trace_polynomial (n : ℕ) (P : Poly) (hP : P.IsHomogeneous n) :
    (∑ b : SpinIndex, upper n (X b * P) b) =
      ((((n + 2 : ℕ) : ℂ)) / (((n + 1 : ℕ) : ℂ))) • P := by
  have he := euler_two n P hP
  simp only [Fin.sum_univ_two, upper, pderiv_mul, pderiv_X_self, one_mul]
  rw [← smul_add]
  have hh : (P + X 0 * pderiv 0 P) + (P + X 1 * pderiv 1 P) =
      (n : ℂ) • P + (2 : ℂ) • P := by
    rw [← he]
    simp only [smul_eq_C_mul, map_ofNat]
    ring
  rw [hh, ← add_smul, smul_smul]
  congr 1
  simp only [Nat.cast_add, Nat.cast_ofNat, div_eq_mul_inv]
  ring

theorem joint_coeff_homogeneous (n m : ℕ) (U : MixedInput ℂ n m) (d : SpinIndex →₀ ℕ) :
    ((jointDiagonal n m U).coeff d).IsHomogeneous n := by
  unfold jointDiagonal diagonalOver
  rw [coeff_sum]
  apply IsHomogeneous.sum
  intro t _
  by_cases h : slotExponent m t = d
  · simpa only [coeff_monomial, ite_eq_left h] using diagonal_homogeneous n (leftComponents n m U t)
  · rw [coeff_monomial, ite_eq_right h]
    exact (homogeneousSubmodule SpinIndex ℂ n).zero_mem

/-- Euler's identity for the actual original input, obtained through the
faithful joint diagonal and the literal degree-normalized upper operation. -/
theorem trace_create_upper (n m : ℕ) (U : MixedInput ℂ n m) :
    (∑ b : SpinIndex, leftUpper n m (create n m U b) b) =
      ((((n + 2 : ℕ) : ℂ)) / (((n + 1 : ℕ) : ℂ))) • U := by
  apply joint_diagonal_injective n m
  rw [joint_sum, joint_smul]
  simp_rw [joint_leftUpper, joint_create]
  apply MvPolynomial.ext
  intro d
  rw [coeff_sum, coeff_smul]
  simp_rw [leftNormalized_coeff, coeff_C_mul, normalized_single]
  exact upper_creation_trace_polynomial n _ (joint_coeff_homogeneous n m U d)

theorem creation_energy (n m : ℕ) (U : MixedInput ℂ n m) :
    (∑ b : SpinIndex, fullNorm (n + 1) m (create n m U b) ^ 2) =
      ((((n + 2 : ℕ) : ℝ)) / (((n + 1 : ℕ) : ℝ))) * fullNorm n m U ^ 2 := by
  have h : (∑ b : SpinIndex, (fullNorm (n + 1) m (create n m U b) : ℂ) ^ 2) =
      ((((n + 2 : ℕ) : ℂ)) / (((n + 1 : ℕ) : ℂ))) * (fullNorm n m U : ℂ) ^ 2 := by
    calc
      _ = ∑ b : SpinIndex, inner ℂ (fullTensor (n + 1) m (create n m U b))
          (fullTensor (n + 1) m (create n m U b)) := by
        apply Finset.sum_congr rfl
        intro b _
        exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (fullTensor (n + 1) m (create n m U b))).symm
      _ = ∑ b : SpinIndex, inner ℂ (fullTensor n m U)
          (fullTensor n m (leftUpper n m (create n m U b) b)) := by
        apply Finset.sum_congr rfl
        intro b _
        exact create_adjoint n m U (create n m U b) b
      _ = inner ℂ (fullTensor n m U)
          (fullTensor n m (∑ b : SpinIndex, leftUpper n m (create n m U b) b)) := by
        rw [map_sum, inner_sum]
      _ = _ := by
        rw [trace_create_upper, map_smul, inner_smul_right, inner_self_eq_norm_sq_to_K]
        rfl
  apply Complex.ofReal_injective
  push_cast
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using h

/-- The literal source orientation: iota(f)_0=-X^1 f, iota(f)_1=X^0 f.
The input has degree n=q-1, so the output degree is q=n+1. -/
def lower (n m : ℕ) (U : MixedInput ℂ n m) (a : SpinIndex) : MixedInput ℂ (n + 1) m :=
  if a = 0 then -(create n m U 1) else create n m U 0

theorem joint_lower (n m : ℕ) (U : MixedInput ℂ n m) (a : SpinIndex) :
    jointDiagonal (n + 1) m (lower n m U a) =
      if a = 0 then -(C (X 1) * jointDiagonal n m U) else C (X 0) * jointDiagonal n m U := by
  have hn : jointDiagonal (n + 1) m (-(create n m U 1)) =
      -(jointDiagonal (n + 1) m (create n m U 1)) := by
    simpa only [jointLinear_apply] using (jointLinear (n + 1) m).map_neg (create n m U 1)
  by_cases ha : a = 0
  · simp only [lower, ite_eq_left ha, hn, joint_create]
  · simp only [lower, ite_eq_right ha, joint_create]

theorem fullNorm_neg (n m : ℕ) (U : MixedInput ℂ n m) :
    fullNorm n m (-U) = fullNorm n m U := by
  have h : fullTensor n m (-U) = -(fullTensor n m U) := (fullTensor n m).map_neg U
  calc
    _ = ‖-(fullTensor n m U)‖ := congrArg norm h
    _ = _ := norm_neg _

theorem lower_energy (n m : ℕ) (U : MixedInput ℂ n m) :
    (∑ a : SpinIndex, fullNorm (n + 1) m (lower n m U a) ^ 2) =
      ((((n + 2 : ℕ) : ℝ)) / (((n + 1 : ℕ) : ℝ))) * fullNorm n m U ^ 2 := by
  have h0 : lower n m U 0 = -(create n m U 1) := rfl
  have h1 : lower n m U 1 = create n m U 0 := rfl
  rw [Fin.sum_univ_two, h0, h1, fullNorm_neg, add_comm]
  simpa only [Fin.sum_univ_two] using creation_energy n m U

def lowerReadout (n m : ℕ) (U : MixedInput ℂ n m) :
    EuclideanSpace ℂ (SpinIndex × FullIndex (n + 1) m) :=
  WithLp.toLp 2 (fun x => fullTensor (n + 1) m (lower n m U x.1) x.2)

/-- Exact source lower inclusion squared norm (q+1)/q, q=n+1>=1.
Every ordered output component and the arbitrary spectator spin factor
use the SAME full-tensor Hermitian readout. -/
theorem lowerReadout_norm_sq (n m : ℕ) (U : MixedInput ℂ n m) :
    ‖lowerReadout n m U‖ ^ 2 =
      ((((n + 2 : ℕ) : ℝ)) / (((n + 1 : ℕ) : ℝ))) * fullNorm n m U ^ 2 := by
  calc
    _ = ∑ a : SpinIndex, fullNorm (n + 1) m (lower n m U a) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      exact (EuclideanSpace.norm_sq_eq (fullTensor (n + 1) m (lower n m U a))).symm
    _ = _ := lower_energy n m U

theorem lowerReadout_norm_sq_le_two (n m : ℕ) (U : MixedInput ℂ n m) :
    ‖lowerReadout n m U‖ ^ 2 ≤ 2 * fullNorm n m U ^ 2 := by
  rw [lowerReadout_norm_sq]
  have hr : (((n + 2 : ℕ) : ℝ)) / (((n + 1 : ℕ) : ℝ)) ≤ 2 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))).mpr
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact mul_le_mul_of_nonneg_right hr (sq_nonneg _)

end ProjectiveTwistorEinsteinGerms.TensorLowerNorm
end
