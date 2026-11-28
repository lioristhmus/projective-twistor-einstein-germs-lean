module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_geodesic_unique
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology BigOperators

/-- The geodesic vector field `(x, v) ↦ (v, -Γ(x)(v, v))` is analytic where `g` is analytic
with nonzero determinant. -/
theorem S_4_2_geodesic_unique_v1.field_analytic (g : MetricField) (y : Point × Point)
    (hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) y.1) (hd : (g y.1).det ≠ 0) :
    AnalyticAt ℂ (fun p : Point × Point => (p.2, -christoffelAction g p.1 p.2 p.2)) y := by
  have hs : AnalyticAt ℂ (fun z : ℂ × Point => z.2) ((0 : ℂ), y.1) := analyticAt_snd
  have h := GenericAnalyticGeodesic.analyticAt_vectorField (fun _ : ℂ => g) ((0 : ℂ), y)
    (fun a b => by
      have h1 := AnalyticAt.comp (g := fun x => g x a b) (f := fun z : ℂ × Point => z.2)
        (x := ((0 : ℂ), y.1)) (hg a b) hs
      exact h1) hd
  have hc : AnalyticAt ℂ (fun p : Point × Point => ((0 : ℂ), p)) y :=
    analyticAt_const.prod analyticAt_id
  have heq : (fun p : Point × Point => (p.2, -christoffelAction g p.1 p.2 p.2)) =
      (GenericAnalyticGeodesic.vectorField (fun _ : ℂ => g)) ∘
        (fun p : Point × Point => ((0 : ℂ), p)) := by
    funext p
    rfl
  rw [heq]
  exact h.comp hc

/-- Local uniqueness for `Y' = V(Y)` with `V` Lipschitz near the common initial value
(iterated mean value inequality on a small disc). -/
theorem S_4_2_geodesic_unique_v1.local_eq (V : Point × Point → Point × Point)
    (Y₁ Y₂ : ℂ → Point × Point) (t₀ : ℂ) (L : NNReal) (N : Set (Point × Point))
    (hN : N ∈ 𝓝 (Y₁ t₀)) (hL : LipschitzOnWith L V N)
    (hD : ∀ᶠ t in 𝓝 t₀, HasDerivAt Y₁ (V (Y₁ t)) t ∧ HasDerivAt Y₂ (V (Y₂ t)) t)
    (h0 : Y₁ t₀ = Y₂ t₀) : Y₁ =ᶠ[𝓝 t₀] Y₂ := by
  obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhds_iff.mp hN
  have hc₁ : ContinuousAt Y₁ t₀ := hD.self_of_nhds.1.continuousAt
  have hc₂ : ContinuousAt Y₂ t₀ := hD.self_of_nhds.2.continuousAt
  have e1 : ∀ᶠ t in 𝓝 t₀, Y₁ t ∈ ball (Y₁ t₀) δ :=
    hc₁.tendsto.eventually_mem (ball_mem_nhds _ hδ)
  have e2 : ∀ᶠ t in 𝓝 t₀, Y₂ t ∈ ball (Y₁ t₀) δ := by
    rw [h0]
    exact hc₂.tendsto.eventually_mem (ball_mem_nhds _ hδ)
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.mp (hD.and (e1.and e2))
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := L.coe_nonneg
  obtain ⟨ε', hε'pos, hε'ε, hε'L⟩ :
      ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε ∧ (L : ℝ) * ε' ≤ 1 / 2 := by
    refine ⟨min ε (1 / (2 * ((L : ℝ) + 1))), lt_min hε (by positivity), min_le_left _ _, ?_⟩
    have h1 : min ε (1 / (2 * ((L : ℝ) + 1))) ≤ 1 / (2 * ((L : ℝ) + 1)) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 hL0
    have h3 : (L : ℝ) * (1 / (2 * ((L : ℝ) + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hP : ∀ t ∈ ball t₀ ε',
      (HasDerivAt Y₁ (V (Y₁ t)) t ∧ HasDerivAt Y₂ (V (Y₂ t)) t) ∧
        Y₁ t ∈ ball (Y₁ t₀) δ ∧ Y₂ t ∈ ball (Y₁ t₀) δ := by
    intro t ht
    exact hεP (lt_of_lt_of_le (mem_ball.mp ht) hε'ε)
  have hbound : ∀ n : ℕ, ∀ t ∈ ball t₀ ε',
      ‖Y₁ t - Y₂ t‖ ≤ 2 * δ * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero =>
      intro t ht
      obtain ⟨-, h1, h2⟩ := hP t ht
      rw [mem_ball, dist_eq_norm] at h1 h2
      have h3 : ‖Y₁ t - Y₂ t‖ ≤ ‖Y₁ t - Y₁ t₀‖ + ‖Y₂ t - Y₁ t₀‖ := by
        calc ‖Y₁ t - Y₂ t‖ = ‖(Y₁ t - Y₁ t₀) - (Y₂ t - Y₁ t₀)‖ := by
              congr 1
              abel
          _ ≤ _ := norm_sub_le _ _
      rw [pow_zero, mul_one]
      linarith
    | succ n ih =>
      intro t ht
      have hderiv : ∀ s ∈ ball t₀ ε',
          HasDerivAt (fun u => Y₁ u - Y₂ u) (V (Y₁ s) - V (Y₂ s)) s :=
        fun s hs => (hP s hs).1.1.sub (hP s hs).1.2
      have hdb : ∀ s ∈ ball t₀ ε',
          ‖deriv (fun u => Y₁ u - Y₂ u) s‖ ≤ (L : ℝ) * (2 * δ * (1 / 2) ^ n) := by
        intro s hs
        rw [(hderiv s hs).deriv]
        obtain ⟨-, h1, h2⟩ := hP s hs
        calc ‖V (Y₁ s) - V (Y₂ s)‖ ≤ (L : ℝ) * ‖Y₁ s - Y₂ s‖ :=
              hL.norm_sub_le (hδN h1) (hδN h2)
          _ ≤ (L : ℝ) * (2 * δ * (1 / 2) ^ n) := mul_le_mul_of_nonneg_left (ih s hs) hL0
      have hmv := (convex_ball t₀ ε').norm_image_sub_le_of_norm_deriv_le
        (fun s hs => (hderiv s hs).differentiableAt) hdb (mem_ball_self hε'pos) ht
      simp only [h0, sub_self, sub_zero] at hmv
      have ht' : ‖t - t₀‖ ≤ ε' := by
        rw [← dist_eq_norm]
        exact (mem_ball.mp ht).le
      have hpos : 0 ≤ (L : ℝ) * (2 * δ * (1 / 2) ^ n) := by positivity
      calc ‖Y₁ t - Y₂ t‖ ≤ (L : ℝ) * (2 * δ * (1 / 2) ^ n) * ‖t - t₀‖ := hmv
        _ ≤ (L : ℝ) * (2 * δ * (1 / 2) ^ n) * ε' :=
            mul_le_mul_of_nonneg_left ht' hpos
        _ = ((L : ℝ) * ε') * (2 * δ * (1 / 2) ^ n) := by ring
        _ ≤ (1 / 2) * (2 * δ * (1 / 2) ^ n) :=
            mul_le_mul_of_nonneg_right hε'L (by positivity)
        _ = 2 * δ * (1 / 2) ^ (n + 1) := by ring
  have hzero : ∀ t ∈ ball t₀ ε', Y₁ t = Y₂ t := by
    intro t ht
    by_contra hne
    have hpos : 0 < ‖Y₁ t - Y₂ t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have h2δ : (0 : ℝ) < 2 * δ := by positivity
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hpos h2δ)
      (by norm_num : (1 / 2 : ℝ) < 1)
    have h1 := hbound n t ht
    have h2 : 2 * δ * (1 / 2) ^ n < ‖Y₁ t - Y₂ t‖ := by
      calc 2 * δ * (1 / 2) ^ n = (1 / 2) ^ n * (2 * δ) := by ring
        _ < ‖Y₁ t - Y₂ t‖ := (lt_div_iff₀ (by positivity)).mp hn
    linarith
  filter_upwards [ball_mem_nhds t₀ hε'pos] with t ht
  exact hzero t ht

theorem S_4_2_geodesic_unique_v1 : T_4_2_geodesic_unique := by
  unfold T_4_2_geodesic_unique
  intro g ρ₀ D f₁ f₂ t₀ hg hDo hDc ht₀ hd₁ hd₂ hf₁ hf₂ h0 h0'
  have hstate : ∀ f : ℂ → Point, DifferentiableOn ℂ f D →
      (∀ t ∈ D, ‖f t‖ < ρ₀ ∧
        HasDerivAt (deriv f) (-christoffelAction g (f t) (deriv f t) (deriv f t)) t) →
      ∀ t ∈ D, HasDerivAt (fun s => (f s, deriv f s))
        ((fun p : Point × Point => (p.2, -christoffelAction g p.1 p.2 p.2))
          (f t, deriv f t)) t := by
    intro f hd hf t ht
    have h1 : HasDerivAt f (deriv f t) t :=
      ((hd t ht).differentiableAt (hDo.mem_nhds ht)).hasDerivAt
    exact h1.prodMk (hf t ht).2
  have hy := hf₁ t₀ ht₀
  obtain ⟨L, N, hN, hL⟩ := (S_4_2_geodesic_unique_v1.field_analytic g (f₁ t₀, deriv f₁ t₀)
    (hg _ hy.1).1 (hg _ hy.1).2).hasStrictFDerivAt.exists_lipschitzOnWith
  have hloc : (fun s => (f₁ s, deriv f₁ s)) =ᶠ[𝓝 t₀] (fun s => (f₂ s, deriv f₂ s)) := by
    refine S_4_2_geodesic_unique_v1.local_eq
      (fun p : Point × Point => (p.2, -christoffelAction g p.1 p.2 p.2)) _ _ t₀ L N hN hL ?_ ?_
    · filter_upwards [hDo.mem_nhds ht₀] with t ht
      exact ⟨hstate f₁ hd₁ hf₁ t ht, hstate f₂ hd₂ hf₂ t ht⟩
    · simp only [h0, h0']
  have hloc1 : f₁ =ᶠ[𝓝 t₀] f₂ := hloc.mono fun s hs => congrArg Prod.fst hs
  exact (hd₁.analyticOnNhd hDo).eqOn_of_preconnected_of_eventuallyEq (hd₂.analyticOnNhd hDo)
    hDc ht₀ hloc1

end ProjectiveTwistorEinsteinGerms.Cards
