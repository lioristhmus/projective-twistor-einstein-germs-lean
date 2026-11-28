module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_entire_polynomial_growth
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_iteratedDeriv_cauchy_bound
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Polynomial growth `‖f z‖ ≤ M ‖z‖ ^ n` outside the unit disk kills the Taylor coefficients
of order `k > n` (Cauchy estimate on large circles). -/
theorem S_holo_entire_polynomial_growth_v1.deriv_zero
    (hC : T_holo_iteratedDeriv_cauchy_bound) (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (n : ℕ) (M0 M : ℝ) (h0 : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z‖ ≤ M0)
    (h1 : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖f z‖ ≤ M * ‖z‖ ^ n) (k : ℕ) (hk : n < k) :
    iteratedDeriv k f 0 = 0 := by
  unfold T_holo_iteratedDeriv_cauchy_bound at hC
  have key : ∀ R : ℝ, 1 ≤ R →
      ‖iteratedDeriv k f 0‖ * R ≤ (k.factorial : ℝ) * (|M0| + |M|) := by
    intro R hR
    have hR0 : 0 < R := by linarith
    have hRn : 1 ≤ R ^ n := one_le_pow₀ hR
    have hbound : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f z‖ ≤ (|M0| + |M|) * R ^ n := by
      intro z hz
      rw [mem_closedBall_zero_iff] at hz
      rcases le_total ‖z‖ 1 with hz1 | hz1
      · calc ‖f z‖ ≤ M0 := h0 z hz1
          _ ≤ |M0| := le_abs_self M0
          _ ≤ |M0| * R ^ n := le_mul_of_one_le_right (abs_nonneg _) hRn
          _ ≤ |M0| * R ^ n + |M| * R ^ n := le_add_of_nonneg_right (by positivity)
          _ = (|M0| + |M|) * R ^ n := by ring
      · calc ‖f z‖ ≤ M * ‖z‖ ^ n := h1 z hz1
          _ ≤ |M| * ‖z‖ ^ n := mul_le_mul_of_nonneg_right (le_abs_self M) (by positivity)
          _ ≤ |M| * R ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz n) (abs_nonneg M)
          _ ≤ |M0| * R ^ n + |M| * R ^ n := le_add_of_nonneg_left (by positivity)
          _ = (|M0| + |M|) * R ^ n := by ring
    have hc := hC f 0 R (R + 1) ((|M0| + |M|) * R ^ n) hR0 (by linarith)
      hf.differentiableOn hbound k
    rw [le_div_iff₀ (pow_pos hR0 k)] at hc
    have hpow : R ^ (n + 1) ≤ R ^ k := pow_le_pow_right₀ hR (by omega)
    have hD0 : 0 ≤ ‖iteratedDeriv k f 0‖ := norm_nonneg _
    have h2 : R ^ n * (‖iteratedDeriv k f 0‖ * R) ≤
        R ^ n * ((k.factorial : ℝ) * (|M0| + |M|)) := by
      calc R ^ n * (‖iteratedDeriv k f 0‖ * R) = ‖iteratedDeriv k f 0‖ * R ^ (n + 1) := by ring
        _ ≤ ‖iteratedDeriv k f 0‖ * R ^ k := mul_le_mul_of_nonneg_left hpow hD0
        _ ≤ (k.factorial : ℝ) * ((|M0| + |M|) * R ^ n) := hc
        _ = R ^ n * ((k.factorial : ℝ) * (|M0| + |M|)) := by ring
    exact le_of_mul_le_mul_left h2 (pow_pos hR0 n)
  by_contra hne
  have hpos : 0 < ‖iteratedDeriv k f 0‖ := norm_pos_iff.mpr hne
  have hle1 := key 1 le_rfl
  rw [mul_one] at hle1
  have hR : 1 ≤ ((k.factorial : ℝ) * (|M0| + |M|) + 1) / ‖iteratedDeriv k f 0‖ := by
    rw [one_le_div hpos]
    linarith
  have hlast := key _ hR
  rw [mul_div_cancel₀ _ hpos.ne'] at hlast
  linarith

theorem S_holo_entire_polynomial_growth_v1 (hC : T_holo_iteratedDeriv_cauchy_bound) :
    T_holo_entire_polynomial_growth := by
  unfold T_holo_entire_polynomial_growth
  intro n f g hf hg hfg z
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  obtain ⟨Mg, hMg⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hg.continuousOn
  have h0 : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖f w‖ ≤ M0 := fun w hw => hM0 w (mem_closedBall_zero_iff.mpr hw)
  have h1 : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖f w‖ ≤ Mg * ‖w‖ ^ n := by
    intro w hw
    have hw0 : w ≠ 0 := by
      intro h
      rw [h, norm_zero] at hw
      linarith
    have hinv : ‖w⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hw
    rw [hfg w hw0, norm_mul, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (hMg _ (mem_closedBall_zero_iff.mpr hinv)) (by positivity)
  rw [← Complex.taylorSeries_eq_of_entire' (c := 0) (z := z) hf,
    tsum_eq_sum (s := Finset.range (n + 1))]
  · simp
  · intro k hk
    rw [Finset.mem_range, not_lt] at hk
    rw [S_holo_entire_polynomial_growth_v1.deriv_zero hC f hf n M0 Mg h0 h1 k (by omega)]
    simp

end ProjectiveTwistorEinsteinGerms.Cards
