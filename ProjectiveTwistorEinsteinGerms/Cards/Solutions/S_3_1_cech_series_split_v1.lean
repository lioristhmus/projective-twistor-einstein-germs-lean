module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_series_split
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_power_series_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_laurent_regroup
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Calculus.FDeriv.Add

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- From `x r^n s^k ≤ M` with `s ≥ 1` to `x ≤ M (1/r)^n`. -/
theorem S_3_1_cech_series_split_v1.exp_bound {x M r s : ℝ} (hx : 0 ≤ x) (hr : 0 < r)
    (hs : 1 ≤ s) (n k : ℕ) (h : x * r ^ n * s ^ k ≤ M) : x ≤ M * r⁻¹ ^ n := by
  have h1 : x * r ^ n ≤ x * r ^ n * s ^ k :=
    le_mul_of_one_le_right (mul_nonneg hx (pow_nonneg hr.le n)) (one_le_pow₀ hs)
  have h2 : x * r ^ n ≤ M := le_trans h1 h
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hr n)]
  exact h2

/-- Coefficient bound for the south series in south coordinates. -/
theorem S_3_1_cech_series_split_v1.south_bound {b : ℕ → ℕ → ℤ → ℂ} {M r s : ℝ}
    (hM0 : 0 ≤ M) (hr : 0 < r) (hs : 1 < s)
    (hb : ∀ (k0 k1 : ℕ) (h : ℤ), ‖b k0 k1 h‖ * r ^ (k0 + k1) * s ^ h.natAbs ≤ M)
    (m : ℤ) (i : ℕ × ℕ × ℕ) :
    ‖(if m - ((i.1 + i.2.1 : ℕ) : ℤ) - (i.2.2 : ℤ) < 0 then
        b i.1 i.2.1 (m - ((i.1 + i.2.1 : ℕ) : ℤ) - (i.2.2 : ℤ)) else 0)‖ *
      r ^ (i.1 + i.2.1) * s ^ i.2.2 ≤ M * s ^ m.toNat := by
  have hs0 : 0 ≤ s := by linarith
  split_ifs with hc
  · have hk : i.2.2 ≤ (m - ((i.1 + i.2.1 : ℕ) : ℤ) - (i.2.2 : ℤ)).natAbs + m.toNat := by
      omega
    have e1 : s ^ i.2.2 ≤
        s ^ (m - ((i.1 + i.2.1 : ℕ) : ℤ) - (i.2.2 : ℤ)).natAbs * s ^ m.toNat := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hs.le hk
    have hb' := hb i.1 i.2.1 (m - ((i.1 + i.2.1 : ℕ) : ℤ) - (i.2.2 : ℤ))
    have e2 := mul_le_mul_of_nonneg_left e1
      (mul_nonneg (norm_nonneg (b i.1 i.2.1 (m - ((i.1 + i.2.1 : ℕ) : ℤ) - (i.2.2 : ℤ))))
        (pow_nonneg hr.le (i.1 + i.2.1)))
    refine le_trans e2 ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb' (pow_nonneg hs0 _)
  · rw [norm_zero, zero_mul, zero_mul]
    exact mul_nonneg hM0 (pow_nonneg hs0 _)

theorem S_3_1_cech_series_split_v1 (h₁ : T_3_1_cech_power_series_holomorphic)
    (h₂ : T_3_1_cech_laurent_regroup) : T_3_1_cech_series_split := by
  unfold T_3_1_cech_series_split
  intro m b M r s hM0 hr hs hb
  have hP := h₁
  unfold T_3_1_cech_power_series_holomorphic at hP
  have hR := h₂
  unfold T_3_1_cech_laurent_regroup at hR
  have hδ : r / 2 ≤ r := by linarith
  have hρ : (1 + s) / 2 ≤ s := by linarith
  have hNb : ∀ i : ℕ × ℕ × ℕ,
      ‖b i.1 i.2.1 (i.2.2 : ℤ)‖ * r ^ (i.1 + i.2.1) * s ^ i.2.2 ≤ M := by
    intro i
    simpa using hb i.1 i.2.1 (i.2.2 : ℤ)
  obtain ⟨hNd, hNs⟩ := hP (fun i => b i.1 i.2.1 (i.2.2 : ℤ)) M r s (r / 2) ((1 + s) / 2)
    hδ hρ hNb
  obtain ⟨hSd, hSs⟩ := hP (fun i => if m - ((i.1 + i.2.1 : ℕ) : ℤ) - (i.2.2 : ℤ) < 0 then
      b i.1 i.2.1 (m - ((i.1 + i.2.1 : ℕ) : ℤ) - (i.2.2 : ℤ)) else 0)
    (M * s ^ m.toNat) r s (r / 2) ((1 + s) / 2) hδ hρ
    (S_3_1_cech_series_split_v1.south_bound hM0 hr hs hb m)
  let aN : CechPt → ℂ := fun p => -(∑' i : ℕ × ℕ × ℕ,
    b i.1 i.2.1 (i.2.2 : ℤ) * (p.1 0 ^ i.1 * p.1 1 ^ i.2.1 * p.2 ^ i.2.2))
  let aS : CechPt → ℂ := fun q => ∑' i : ℕ × ℕ × ℕ,
    (if m - ((i.1 + i.2.1 : ℕ) : ℤ) - (i.2.2 : ℤ) < 0 then
      b i.1 i.2.1 (m - ((i.1 + i.2.1 : ℕ) : ℤ) - (i.2.2 : ℤ)) else 0) *
      (q.1 0 ^ i.1 * q.1 1 ^ i.2.1 * q.2 ^ i.2.2)
  refine ⟨fun n a j => if a ≤ n ∧ (j : ℤ) ≤ (n : ℤ) - m - 2 then
      b (n - a) a (-(j : ℤ) - 1) else 0, ?_, aN, aS, hNd.neg, hSd, ?_⟩
  · unfold CechNormalArray CechSupported CechExpBounded CechSurvivingIndex
    refine ⟨fun n a j hn => ite_eq_right hn, M, r⁻¹, hM0, inv_pos.2 hr, fun n a j => ?_⟩
    show ‖(if a ≤ n ∧ (j : ℤ) ≤ (n : ℤ) - m - 2 then b (n - a) a (-(j : ℤ) - 1) else 0)‖ ≤
      M * r⁻¹ ^ n
    split_ifs with hc
    · have h := hb (n - a) a (-(j : ℤ) - 1)
      rw [Nat.sub_add_cancel hc.1] at h
      exact S_3_1_cech_series_split_v1.exp_bound (norm_nonneg _) hr hs.le n _ h
    · rw [norm_zero]
      exact mul_nonneg hM0 (pow_nonneg (inv_pos.2 hr).le n)
  · intro p hp G hG
    have hp' : (‖p.1‖ < r / 2 ∧ ‖p.2‖ < (1 + s) / 2) ∧ p.2 ≠ 0 ∧
        (‖(cechSouthCoord p).1‖ < r / 2 ∧ ‖(cechSouthCoord p).2‖ < (1 + s) / 2) := hp
    obtain ⟨hpN, h0, hpS⟩ := hp'
    have hAN := (Summable.of_norm (hNs p hpN)).hasSum
    have hAS := (Summable.of_norm (hSs (cechSouthCoord p) hpS)).hasSum
    have key := hR m b p G _ _ h0 hG hAN hAS
    convert key using 1
    show G - (p.2 ^ m * aS (cechSouthCoord p) - aN p) = _
    simp only [aN, aS]
    ring

end ProjectiveTwistorEinsteinGerms.Cards
