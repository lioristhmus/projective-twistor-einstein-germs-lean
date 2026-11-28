module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_power_series_family
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_differentiable
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- `(t/R)^n R^n = t^n`. -/
theorem S_3_1_cech_power_series_family_v1.div_pow_mul {t R : ℝ} (hR : 0 < R) (n : ℕ) :
    (t / R) ^ n * R ^ n = t ^ n := by
  rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hR.ne')]

/-- Termwise bound when `‖w‖ ≤ t₀` and `|ζ| ≤ t₁`. -/
theorem S_3_1_cech_power_series_family_v1.term_bound {β : ℕ × ℕ × ℕ → ℂ}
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
  have c0 := S_3_1_cech_power_series_family_v1.div_pow_mul (t := t0) hR i.1
  have c1 := S_3_1_cech_power_series_family_v1.div_pow_mul (t := t0) hR i.2.1
  have c2 := S_3_1_cech_power_series_family_v1.div_pow_mul (t := t1) hS i.2.2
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

/-- A global geometric majorant on the chart piece `(δ', ρ')` when `δ' < R`, `ρ' < S`. -/
theorem S_3_1_cech_power_series_family_v1.majorant {β : ℕ × ℕ × ℕ → ℂ} {C R S δ' ρ' : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hδ0 : 0 ≤ δ') (hρ0 : 0 ≤ ρ')
    (hb : ∀ i : ℕ × ℕ × ℕ, ‖β i‖ * R ^ (i.1 + i.2.1) * S ^ i.2.2 ≤ C)
    (i : ℕ × ℕ × ℕ) (p : CechPt) (hp : p ∈ cechChartDomain δ' ρ') :
    ‖β i * (p.1 0 ^ i.1 * p.1 1 ^ i.2.1 * p.2 ^ i.2.2)‖ ≤
      C * ((δ' / R) ^ i.1 * ((δ' / R) ^ i.2.1 * (ρ' / S) ^ i.2.2)) :=
  S_3_1_cech_power_series_family_v1.term_bound hR hS hδ0 hρ0 hb i hp.1.le hp.2.le

/-- The majorant is summable. -/
theorem S_3_1_cech_power_series_family_v1.summable {C R S δ' ρ' : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hδ0 : 0 ≤ δ') (hδR : δ' < R) (hρ0 : 0 ≤ ρ') (hρS : ρ' < S) :
    Summable (fun i : ℕ × ℕ × ℕ =>
      C * ((δ' / R) ^ i.1 * ((δ' / R) ^ i.2.1 * (ρ' / S) ^ i.2.2))) := by
  have q0 : 0 ≤ δ' / R := div_nonneg hδ0 hR.le
  have q1 : 0 ≤ ρ' / S := div_nonneg hρ0 hS.le
  have q0' : δ' / R < 1 := (div_lt_one hR).2 hδR
  have q1' : ρ' / S < 1 := (div_lt_one hS).2 hρS
  have g0 := summable_geometric_of_lt_one q0 q0'
  have g1 := summable_geometric_of_lt_one q1 q1'
  have g01 := Summable.mul_of_nonneg g0 g1 (fun k => pow_nonneg q0 k) (fun k => pow_nonneg q1 k)
  have g := Summable.mul_of_nonneg g0 g01 (fun k => pow_nonneg q0 k)
    (fun k => mul_nonneg (pow_nonneg q0 _) (pow_nonneg q1 _))
  exact g.mul_left C

/-- Each term is jointly holomorphic in `(t, p)`. -/
theorem S_3_1_cech_power_series_family_v1.term_diff {k : ℕ} {T : Set (Fin k → ℂ)} {D : Set CechPt}
    {β : (Fin k → ℂ) → ℕ × ℕ × ℕ → ℂ} (i : ℕ × ℕ × ℕ)
    (hβ : DifferentiableOn ℂ (fun t => β t i) T) :
    DifferentiableOn ℂ (fun q : (Fin k → ℂ) × CechPt =>
      β q.1 i * (q.2.1 0 ^ i.1 * q.2.1 1 ^ i.2.1 * q.2.2 ^ i.2.2)) (T ×ˢ D) := by
  have h1 : DifferentiableOn ℂ (fun q : (Fin k → ℂ) × CechPt => β q.1 i) (T ×ˢ D) :=
    hβ.comp differentiableOn_fst (fun _ hq => hq.1)
  have g : Differentiable ℂ (fun p : CechPt => p.1 0 ^ i.1 * p.1 1 ^ i.2.1 * p.2 ^ i.2.2) := by
    fun_prop
  have h2 : Differentiable ℂ (fun q : (Fin k → ℂ) × CechPt =>
      q.2.1 0 ^ i.1 * q.2.1 1 ^ i.2.1 * q.2.2 ^ i.2.2) := g.comp differentiable_snd
  exact h1.mul h2.differentiableOn

theorem S_3_1_cech_power_series_family_v1 (h₁ : T_holo_series_differentiable) : T_3_1_cech_power_series_family := by
  unfold T_3_1_cech_power_series_family
  intro k T β C R S δ' ρ' hT hδ0 hδR hρ0 hρS hβd hb
  have hH := h₁
  unfold T_holo_series_differentiable at hH
  have hR : 0 < R := by linarith
  have hS : 0 < S := by linarith
  have hC : IsOpen (cechChartDomain δ' ρ') :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  have hU : IsOpen (T ×ˢ cechChartDomain δ' ρ') := hT.prod hC
  have hu := S_3_1_cech_power_series_family_v1.summable (C := C) hR hS hδ0 hδR hρ0 hρS
  obtain ⟨hD, -⟩ := hH ((Fin k → ℂ) × CechPt) (ℕ × ℕ × ℕ) (T ×ˢ cechChartDomain δ' ρ')
    (fun i q => β q.1 i * (q.2.1 0 ^ i.1 * q.2.1 1 ^ i.2.1 * q.2.2 ^ i.2.2)) hU
    (fun i => S_3_1_cech_power_series_family_v1.term_diff i (hβd i))
    (fun x hx => by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
      refine ⟨ε, hε, hball, _, hu, fun i y hy => ?_⟩
      have hyU := hball hy
      exact S_3_1_cech_power_series_family_v1.majorant hR hS hδ0 hρ0 (hb y.1 hyU.1) i y.2 hyU.2)
  refine ⟨hD, ⟨_, fun t ht p hp =>
    tsum_of_norm_bounded hu.hasSum (fun i => S_3_1_cech_power_series_family_v1.majorant hR hS hδ0 hρ0 (hb t ht) i p hp)⟩,
    fun t ht p hp => ?_⟩
  exact Summable.of_nonneg_of_le (fun i => norm_nonneg _)
    (fun i => S_3_1_cech_power_series_family_v1.majorant hR hS hδ0 hρ0 (hb t ht) i p hp) hu

end ProjectiveTwistorEinsteinGerms.Cards
