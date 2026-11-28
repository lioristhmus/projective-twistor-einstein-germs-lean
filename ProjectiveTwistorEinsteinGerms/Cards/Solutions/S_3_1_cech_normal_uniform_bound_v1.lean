module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_normal_uniform_bound
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_3_1_cech_normal_uniform_bound_v1.jcount (m : ℤ) (n : ℕ) :
    cechJCount m n ≤ n + m.natAbs := by
  unfold cechJCount
  omega

theorem S_3_1_cech_normal_uniform_bound_v1.jsucc (m : ℤ) (n j : ℕ)
    (hj : j < cechJCount m n) : j + 1 ≤ n + m.natAbs := by
  have h := S_3_1_cech_normal_uniform_bound_v1.jcount m n
  unfold cechJCount at hj h
  omega

theorem S_3_1_cech_normal_uniform_bound_v1.fiber (n a : ℕ) (ha : a ≤ n) (w : CechFiber) :
    ‖cechFiberMonomial n a w‖ ≤ ‖w‖ ^ n := by
  unfold cechFiberMonomial
  rw [norm_mul, norm_pow, norm_pow]
  calc ‖w 0‖ ^ (n - a) * ‖w 1‖ ^ a ≤ ‖w‖ ^ (n - a) * ‖w‖ ^ a := by
        gcongr <;> exact norm_le_pi_norm w _
    _ = ‖w‖ ^ n := by rw [← pow_add, Nat.sub_add_cancel ha]

theorem S_3_1_cech_normal_uniform_bound_v1.zeta (m : ℤ) (n j : ℕ) (δ : ℝ) (p : CechPt)
    (hp : p ∈ cechOverlapDomain δ 2) (hj : j < cechJCount m n) :
    ‖p.2 ^ (-(j : ℤ) - 1)‖ ≤ 2 ^ (n + m.natAbs) := by
  have hp' : p ∈ cechChartDomain δ 2 ∧ p.2 ≠ 0 ∧ cechSouthCoord p ∈ cechChartDomain δ 2 := hp
  have hS : ‖(cechSouthCoord p).1‖ < δ ∧ ‖(cechSouthCoord p).2‖ < 2 := hp'.2.2
  have h2 : ‖p.2⁻¹‖ < 2 := hS.2
  rw [norm_inv] at h2
  have hexp : (-(j : ℤ) - 1) = -((j + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hexp, zpow_neg, zpow_natCast, norm_inv, norm_pow, ← inv_pow]
  calc (‖p.2‖⁻¹) ^ (j + 1) ≤ 2 ^ (j + 1) :=
        pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg _)) h2.le _
    _ ≤ 2 ^ (n + m.natAbs) :=
        pow_le_pow_right₀ (by norm_num) (S_3_1_cech_normal_uniform_bound_v1.jsucc m n j hj)

theorem S_3_1_cech_normal_uniform_bound_v1.ratio (B : ℝ) (hB : 0 < B) (n : ℕ) :
    B ^ n * (1 / (4 * B)) ^ n * 2 ^ n = (1 / 2 : ℝ) ^ n := by
  have hB0 : B ≠ 0 := hB.ne'
  rw [← mul_pow, ← mul_pow]
  congr 1
  field_simp
  ring

theorem S_3_1_cech_normal_uniform_bound_v1.summand (m : ℤ) (A B : ℝ) (hB : 0 < B)
    (c : ℕ → ℕ → ℕ → ℂ) (hc : ∀ n a j : ℕ, ‖c n a j‖ ≤ A * B ^ n)
    (n a j : ℕ) (ha : a ≤ n) (hj : j < cechJCount m n) (p : CechPt)
    (hp : p ∈ cechOverlapDomain (1 / (4 * B)) 2) :
    ‖c n a j * cechNormalMonomial n a j p‖ ≤ A * 2 ^ m.natAbs * (1 / 2 : ℝ) ^ n := by
  have hp' : p ∈ cechChartDomain (1 / (4 * B)) 2 ∧ p.2 ≠ 0 ∧
      cechSouthCoord p ∈ cechChartDomain (1 / (4 * B)) 2 := hp
  have hC : ‖p.1‖ < 1 / (4 * B) ∧ ‖p.2‖ < 2 := hp'.1
  have hδ : (0 : ℝ) < 1 / (4 * B) := div_pos one_pos (by linarith)
  have h1 := hc n a j
  have hA : 0 ≤ A * B ^ n := le_trans (norm_nonneg _) h1
  have h2 : ‖cechFiberMonomial n a p.1‖ ≤ (1 / (4 * B)) ^ n :=
    (S_3_1_cech_normal_uniform_bound_v1.fiber n a ha p.1).trans
      (pow_le_pow_left₀ (norm_nonneg _) hC.1.le n)
  have h3 := S_3_1_cech_normal_uniform_bound_v1.zeta m n j _ p hp hj
  unfold cechNormalMonomial
  rw [norm_mul, norm_mul]
  calc ‖c n a j‖ * (‖cechFiberMonomial n a p.1‖ * ‖p.2 ^ (-(j : ℤ) - 1)‖)
      ≤ (A * B ^ n) * ((1 / (4 * B)) ^ n * 2 ^ (n + m.natAbs)) :=
        mul_le_mul h1 (mul_le_mul h2 h3 (norm_nonneg _) (pow_nonneg hδ.le n))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hA
    _ = A * 2 ^ m.natAbs * (B ^ n * (1 / (4 * B)) ^ n * 2 ^ n) := by rw [pow_add]; ring
    _ = A * 2 ^ m.natAbs * (1 / 2 : ℝ) ^ n := by
        rw [S_3_1_cech_normal_uniform_bound_v1.ratio B hB n]

theorem S_3_1_cech_normal_uniform_bound_v1.term (m : ℤ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 < B)
    (c : ℕ → ℕ → ℕ → ℂ) (hc : ∀ n a j : ℕ, ‖c n a j‖ ≤ A * B ^ n) (n : ℕ) (p : CechPt)
    (hp : p ∈ cechOverlapDomain (1 / (4 * B)) 2) :
    ‖cechNormalTerm m c n p‖ ≤
      A * 2 ^ m.natAbs * (((n : ℝ) + 1) * ((n : ℝ) + m.natAbs)) * (1 / 2 : ℝ) ^ n := by
  unfold cechNormalTerm
  have hX : 0 ≤ A * 2 ^ m.natAbs * (1 / 2 : ℝ) ^ n :=
    mul_nonneg (mul_nonneg hA (by positivity)) (by positivity)
  have hJ : (cechJCount m n : ℝ) ≤ (n : ℝ) + m.natAbs := by
    exact_mod_cast S_3_1_cech_normal_uniform_bound_v1.jcount m n
  calc ‖∑ a ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (cechJCount m n),
        c n a j * cechNormalMonomial n a j p‖
      ≤ ∑ a ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (cechJCount m n),
        ‖c n a j * cechNormalMonomial n a j p‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _)
    _ ≤ ∑ a ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (cechJCount m n),
        A * 2 ^ m.natAbs * (1 / 2 : ℝ) ^ n :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun j hj =>
          S_3_1_cech_normal_uniform_bound_v1.summand m A B hB c hc n a j
            (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)) (Finset.mem_range.1 hj) p hp
    _ = ((n : ℝ) + 1) * (cechJCount m n : ℝ) * (A * 2 ^ m.natAbs * (1 / 2 : ℝ) ^ n) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ((n : ℝ) + 1) * ((n : ℝ) + m.natAbs) * (A * 2 ^ m.natAbs * (1 / 2 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ (by positivity)) hX
    _ = A * 2 ^ m.natAbs * (((n : ℝ) + 1) * ((n : ℝ) + m.natAbs)) * (1 / 2 : ℝ) ^ n := by
        ring

theorem S_3_1_cech_normal_uniform_bound_v1.summable (A : ℝ) (K : ℕ) :
    Summable fun n : ℕ => A * 2 ^ K * (((n : ℝ) + 1) * ((n : ℝ) + K)) * (1 / 2 : ℝ) ^ n := by
  have hr : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have h0 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 0 hr
  have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hr
  have h2 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 hr
  have hs := ((h2.add (h1.mul_left ((K : ℝ) + 1))).add (h0.mul_left (K : ℝ))).mul_left
    (A * 2 ^ K)
  refine hs.congr fun n => ?_
  ring

theorem S_3_1_cech_normal_uniform_bound_v1 : T_3_1_cech_normal_uniform_bound := by
  unfold T_3_1_cech_normal_uniform_bound
  intro m A B hA hB
  refine ⟨1 / (4 * B), 2, div_pos one_pos (by linarith), by norm_num,
    fun n => A * 2 ^ m.natAbs * (((n : ℝ) + 1) * ((n : ℝ) + m.natAbs)) * (1 / 2 : ℝ) ^ n,
    S_3_1_cech_normal_uniform_bound_v1.summable A m.natAbs, ?_⟩
  intro c hc n p hp
  exact S_3_1_cech_normal_uniform_bound_v1.term m A B hA hB c hc n p hp

end ProjectiveTwistorEinsteinGerms.Cards
