module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_power_series_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_differentiable
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- `(t/R)^n R^n = t^n`. -/
theorem S_3_1_cech_power_series_holomorphic_v1.div_pow_mul {t R : ℝ} (hR : 0 < R) (n : ℕ) :
    (t / R) ^ n * R ^ n = t ^ n := by
  rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hR.ne')]

/-- Termwise bound when `‖w‖ ≤ t₀` and `|ζ| ≤ t₁`. -/
theorem S_3_1_cech_power_series_holomorphic_v1.term_bound {β : ℕ × ℕ × ℕ → ℂ}
    {C R S t0 t1 : ℝ} (hR : 0 < R) (hS : 0 < S) (ht0 : 0 ≤ t0) (ht1 : 0 ≤ t1)
    (hb : ∀ i : ℕ × ℕ × ℕ, ‖β i‖ * R ^ (i.1 + i.2.1) * S ^ i.2.2 ≤ C)
    (i : ℕ × ℕ × ℕ) {p : CechPt} (hp1 : ‖p.1‖ ≤ t0) (hp2 : ‖p.2‖ ≤ t1) :
    ‖β i * (p.1 0 ^ i.1 * p.1 1 ^ i.2.1 * p.2 ^ i.2.2)‖ ≤
      C * ((t0 / R) ^ i.1 * ((t0 / R) ^ i.2.1 * (t1 / S) ^ i.2.2)) := by
  have h0 : ‖p.1 0‖ ≤ t0 := le_trans (norm_le_pi_norm p.1 0) hp1
  have h1 : ‖p.1 1‖ ≤ t0 := le_trans (norm_le_pi_norm p.1 1) hp1
  have e1 : ‖β i * (p.1 0 ^ i.1 * p.1 1 ^ i.2.1 * p.2 ^ i.2.2)‖ ≤
      ‖β i‖ * (t0 ^ i.1 * t0 ^ i.2.1 * t1 ^ i.2.2) := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
    gcongr
  have c0 := S_3_1_cech_power_series_holomorphic_v1.div_pow_mul (t := t0) hR i.1
  have c1 := S_3_1_cech_power_series_holomorphic_v1.div_pow_mul (t := t0) hR i.2.1
  have c2 := S_3_1_cech_power_series_holomorphic_v1.div_pow_mul (t := t1) hS i.2.2
  have e2 : ‖β i‖ * (t0 ^ i.1 * t0 ^ i.2.1 * t1 ^ i.2.2) =
      (‖β i‖ * R ^ (i.1 + i.2.1) * S ^ i.2.2) *
        ((t0 / R) ^ i.1 * ((t0 / R) ^ i.2.1 * (t1 / S) ^ i.2.2)) := by
    calc ‖β i‖ * (t0 ^ i.1 * t0 ^ i.2.1 * t1 ^ i.2.2)
        = ‖β i‖ * (((t0 / R) ^ i.1 * R ^ i.1) * ((t0 / R) ^ i.2.1 * R ^ i.2.1) *
            ((t1 / S) ^ i.2.2 * S ^ i.2.2)) := by rw [c0, c1, c2]
      _ = (‖β i‖ * (R ^ i.1 * R ^ i.2.1) * S ^ i.2.2) *
            ((t0 / R) ^ i.1 * ((t0 / R) ^ i.2.1 * (t1 / S) ^ i.2.2)) := by ac_rfl
      _ = (‖β i‖ * R ^ (i.1 + i.2.1) * S ^ i.2.2) *
            ((t0 / R) ^ i.1 * ((t0 / R) ^ i.2.1 * (t1 / S) ^ i.2.2)) := by rw [pow_add]
  rw [e2] at e1
  refine le_trans e1 (mul_le_mul_of_nonneg_right (hb i) ?_)
  have q0 : 0 ≤ t0 / R := div_nonneg ht0 hR.le
  have q1 : 0 ≤ t1 / S := div_nonneg ht1 hS.le
  exact mul_nonneg (pow_nonneg q0 _) (mul_nonneg (pow_nonneg q0 _) (pow_nonneg q1 _))

/-- Local summable majorant on a small ball around a point of the chart piece. -/
theorem S_3_1_cech_power_series_holomorphic_v1.local {β : ℕ × ℕ × ℕ → ℂ}
    {C R S δ' ρ' : ℝ} (hδR : δ' ≤ R) (hρS : ρ' ≤ S)
    (hb : ∀ i : ℕ × ℕ × ℕ, ‖β i‖ * R ^ (i.1 + i.2.1) * S ^ i.2.2 ≤ C)
    {x : CechPt} (hx : x ∈ cechChartDomain δ' ρ') :
    ∃ ε : ℝ, 0 < ε ∧ Metric.ball x ε ⊆ cechChartDomain δ' ρ' ∧
      ∃ u : ℕ × ℕ × ℕ → ℝ, Summable u ∧
        ∀ i, ∀ y ∈ Metric.ball x ε,
          ‖β i * (y.1 0 ^ i.1 * y.1 1 ^ i.2.1 * y.2 ^ i.2.2)‖ ≤ u i := by
  obtain ⟨hx1, hx2⟩ := hx
  have hn1 := norm_nonneg x.1
  have hn2 := norm_nonneg x.2
  have hmin : 0 < min (δ' - ‖x.1‖) (ρ' - ‖x.2‖) := lt_min (by linarith) (by linarith)
  have hm1 := min_le_left (δ' - ‖x.1‖) (ρ' - ‖x.2‖)
  have hm2 := min_le_right (δ' - ‖x.1‖) (ρ' - ‖x.2‖)
  obtain ⟨ε, hε_def⟩ : ∃ ε : ℝ, ε = min (δ' - ‖x.1‖) (ρ' - ‖x.2‖) / 2 := ⟨_, rfl⟩
  have hε : 0 < ε := by linarith
  have hR : 0 < R := by linarith
  have hS : 0 < S := by linarith
  have hmem : ∀ y ∈ Metric.ball x ε, ‖y.1‖ ≤ ‖x.1‖ + ε ∧ ‖y.2‖ ≤ ‖x.2‖ + ε := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have a1 : ‖y.1 - x.1‖ ≤ ‖y - x‖ := norm_fst_le (y - x)
    have a2 : ‖y.2 - x.2‖ ≤ ‖y - x‖ := norm_snd_le (y - x)
    have b1 := norm_sub_norm_le y.1 x.1
    have b2 := norm_sub_norm_le y.2 x.2
    constructor <;> linarith
  have ht0 : 0 ≤ ‖x.1‖ + ε := by linarith
  have ht1 : 0 ≤ ‖x.2‖ + ε := by linarith
  have q0 : 0 ≤ (‖x.1‖ + ε) / R := div_nonneg ht0 hR.le
  have q1 : 0 ≤ (‖x.2‖ + ε) / S := div_nonneg ht1 hS.le
  have q0' : (‖x.1‖ + ε) / R < 1 := (div_lt_one hR).2 (by linarith)
  have q1' : (‖x.2‖ + ε) / S < 1 := (div_lt_one hS).2 (by linarith)
  refine ⟨ε, hε, ?_, fun i => C * (((‖x.1‖ + ε) / R) ^ i.1 *
      (((‖x.1‖ + ε) / R) ^ i.2.1 * ((‖x.2‖ + ε) / S) ^ i.2.2)), ?_, ?_⟩
  · intro y hy
    obtain ⟨hy1, hy2⟩ := hmem y hy
    exact ⟨by linarith, by linarith⟩
  · have g0 := summable_geometric_of_lt_one q0 q0'
    have g1 := summable_geometric_of_lt_one q1 q1'
    have g01 := Summable.mul_of_nonneg g0 g1 (fun k => pow_nonneg q0 k) (fun k => pow_nonneg q1 k)
    have g := Summable.mul_of_nonneg g0 g01 (fun k => pow_nonneg q0 k)
      (fun k => mul_nonneg (pow_nonneg q0 _) (pow_nonneg q1 _))
    exact g.mul_left C
  · intro i y hy
    obtain ⟨hy1, hy2⟩ := hmem y hy
    exact S_3_1_cech_power_series_holomorphic_v1.term_bound hR hS ht0 ht1 hb i hy1 hy2

theorem S_3_1_cech_power_series_holomorphic_v1 (h₁ : T_holo_series_differentiable) :
    T_3_1_cech_power_series_holomorphic := by
  unfold T_3_1_cech_power_series_holomorphic
  intro β C R S δ' ρ' hδR hρS hb
  have hH := h₁
  unfold T_holo_series_differentiable at hH
  have hU : IsOpen (cechChartDomain δ' ρ') :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  have hdiff : ∀ i : ℕ × ℕ × ℕ, DifferentiableOn ℂ
      (fun p : CechPt => β i * (p.1 0 ^ i.1 * p.1 1 ^ i.2.1 * p.2 ^ i.2.2))
      (cechChartDomain δ' ρ') := by
    intro i
    exact Differentiable.differentiableOn (by fun_prop)
  obtain ⟨hD, -⟩ := hH CechPt (ℕ × ℕ × ℕ) (cechChartDomain δ' ρ')
    (fun i p => β i * (p.1 0 ^ i.1 * p.1 1 ^ i.2.1 * p.2 ^ i.2.2)) hU hdiff
    (fun x hx => S_3_1_cech_power_series_holomorphic_v1.local hδR hρS hb hx)
  refine ⟨hD, fun p hp => ?_⟩
  obtain ⟨ε, hε, -, u, hu, hbd⟩ :=
    S_3_1_cech_power_series_holomorphic_v1.local hδR hρS hb hp
  exact Summable.of_nonneg_of_le (fun i => norm_nonneg _)
    (fun i => hbd i p (Metric.mem_ball_self hε)) hu

end ProjectiveTwistorEinsteinGerms.Cards
