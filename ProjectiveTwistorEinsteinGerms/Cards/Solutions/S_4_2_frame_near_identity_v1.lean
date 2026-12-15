module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_frame_near_identity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_family_radial_frame
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators

/-- A radial frame on a ball restricts to every smaller ball. -/
theorem S_4_2_frame_near_identity_v1.mono (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (ρ ρ' : ℝ) (h : ρ' ≤ ρ) (hF : IsRadialFrameOn g ρ F) : IsRadialFrameOn g ρ' F :=
  ⟨hF.1, fun x hx => hF.2 x (Metric.ball_subset_ball h hx)⟩

/-- The radial frame of the given metric, from the uniform family version applied to the
constant family over `ℂ`, after bounding `g` and `g⁻¹` on a closed ball. -/
theorem S_4_2_frame_near_identity_v1.frame (hfam : T_4_1_family_radial_frame)
    (g : MetricField) (ρ₀ : ℝ) (hρ : 0 < ρ₀) (hg0 : g 0 = metric)
    (hg : ∀ y : Point, ‖y‖ < ρ₀ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧
      (∀ a b, g y a b = g y b a) ∧ (g y).det ≠ 0) :
    ∃ (s : ℝ) (F : Point → Matrix Index Index ℂ), 0 < s ∧ s < ρ₀ ∧ IsRadialFrameOn g s F := by
  unfold T_4_1_family_radial_frame at hfam
  have hsub : Metric.closedBall (0 : Point) (ρ₀ / 2) ⊆ Metric.ball 0 ρ₀ :=
    Metric.closedBall_subset_ball (half_lt_self hρ)
  have hmem : ∀ x ∈ Metric.closedBall (0 : Point) (ρ₀ / 2), ‖x‖ < ρ₀ := fun x hx =>
    mem_ball_zero_iff.mp (hsub hx)
  have hc1 : ContinuousOn (fun x (a b : Index) => g x a b)
      (Metric.closedBall (0 : Point) (ρ₀ / 2)) := by
    refine continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => ?_
    intro x hx
    exact ((hg x (hmem x hx)).1 a b).continuousAt.continuousWithinAt
  have hc2 : ContinuousOn (fun x (a b : Index) => (g x)⁻¹ a b)
      (Metric.closedBall (0 : Point) (ρ₀ / 2)) := by
    refine continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => ?_
    intro x hx
    obtain ⟨hga, -, hdet⟩ := hg x (hmem x hx)
    exact (AnalyticMatrixInverse.analyticAt_inverse_component g hga hdet a b).continuousAt
      |>.continuousWithinAt
  obtain ⟨C1, hC1⟩ :=
    (isCompact_closedBall (0 : Point) (ρ₀ / 2)).exists_bound_of_continuousOn hc1
  obtain ⟨C2, hC2⟩ :=
    (isCompact_closedBall (0 : Point) (ρ₀ / 2)).exists_bound_of_continuousOn hc2
  obtain ⟨ρ', hρ'pos, hρ'le, hF⟩ := hfam (ρ₀ / 2) (max C1 C2) (half_pos hρ)
  have hball : ∀ p : ℂ × Point, p ∈ (univ : Set ℂ) ×ˢ Metric.ball (0 : Point) (ρ₀ / 2) →
      ‖p.2‖ < ρ₀ ∧ p.2 ∈ Metric.closedBall (0 : Point) (ρ₀ / 2) :=
    fun p hp => ⟨hmem p.2 (Metric.ball_subset_closedBall hp.2),
      Metric.ball_subset_closedBall hp.2⟩
  have han : ∀ a b, AnalyticOnNhd ℂ (fun p : ℂ × Point => g p.2 a b)
      ((univ : Set ℂ) ×ˢ Metric.ball (0 : Point) (ρ₀ / 2)) := by
    intro a b p hp
    exact ((hg p.2 (hball p hp).1).1 a b).comp analyticAt_snd
  have hbd : ∀ p ∈ (univ : Set ℂ) ×ˢ Metric.ball (0 : Point) (ρ₀ / 2),
      (∀ a b, g p.2 a b = g p.2 b a) ∧ (g p.2).det ≠ 0 ∧
        ∀ a b, ‖g p.2 a b‖ ≤ max C1 C2 ∧ ‖(g p.2)⁻¹ a b‖ ≤ max C1 C2 := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := hball p hp
    obtain ⟨-, hsym, hdet⟩ := hg p.2 hp1
    refine ⟨hsym, hdet, fun a b => ⟨?_, ?_⟩⟩
    · exact ((norm_le_pi_norm (g p.2 a) b).trans
        ((norm_le_pi_norm (fun a b => g p.2 a b) a).trans (hC1 p.2 hp2))).trans
          (le_max_left _ _)
    · exact ((norm_le_pi_norm ((g p.2)⁻¹ a) b).trans
        ((norm_le_pi_norm (fun a b => (g p.2)⁻¹ a b) a).trans (hC2 p.2 hp2))).trans
          (le_max_right _ _)
  obtain ⟨F, -, hFr⟩ := hF ℂ univ (fun p => g p.2) isOpen_univ han hbd
  exact ⟨ρ', fun x => F (0, x), hρ'pos, lt_of_le_of_lt hρ'le (half_lt_self hρ),
    hFr 0 (mem_univ _) hg0⟩

theorem S_4_2_frame_near_identity_v1 (hfam : T_4_1_family_radial_frame) :
    T_4_2_frame_near_identity := by
  unfold T_4_2_frame_near_identity
  intro g ρ₀ hρ hg0 hg ε hε
  obtain ⟨s, F, hs, hsρ, hF⟩ := S_4_2_frame_near_identity_v1.frame hfam g ρ₀ hρ hg0 hg
  have h0 : (0 : Point) ∈ Metric.ball (0 : Point) s := Metric.mem_ball_self hs
  have hFa : ∀ i k, AnalyticAt ℂ (fun y => F y i k) 0 := (hF.2 0 h0).1
  have hdet0 : (F 0).det ≠ 0 := by
    rw [hF.1, Matrix.det_one]
    exact one_ne_zero
  have hnear : ∀ᶠ y in 𝓝 (0 : Point), ∀ a b : Index,
      ‖F y a b - (1 : Matrix Index Index ℂ) a b‖ ≤ ε ∧
      ‖(F y)⁻¹ a b - (1 : Matrix Index Index ℂ) a b‖ ≤ ε := by
    rw [eventually_all]
    intro a
    rw [eventually_all]
    intro b
    have h1 : Tendsto (fun y => F y a b) (𝓝 0) (𝓝 ((1 : Matrix Index Index ℂ) a b)) := by
      have := (hFa a b).continuousAt.tendsto
      rwa [hF.1] at this
    have h2 : Tendsto (fun y => (F y)⁻¹ a b) (𝓝 0)
        (𝓝 ((1 : Matrix Index Index ℂ) a b)) := by
      have := (AnalyticMatrixInverse.analyticAt_inverse_component F hFa hdet0 a b).continuousAt
        |>.tendsto
      rwa [hF.1, inv_one] at this
    have e1 := (tendsto_iff_norm_sub_tendsto_zero.mp h1).eventually (ge_mem_nhds hε)
    have e2 := (tendsto_iff_norm_sub_tendsto_zero.mp h2).eventually (ge_mem_nhds hε)
    filter_upwards [e1, e2] with y hy1 hy2
    exact ⟨hy1, hy2⟩
  obtain ⟨δ, hδ, hδy⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨min s δ, F, lt_min hs hδ, lt_of_le_of_lt (min_le_left _ _) hsρ,
    S_4_2_frame_near_identity_v1.mono g F s _ (min_le_left _ _) hF, fun y hy a b => ?_⟩
  exact hδy (by
    rw [dist_zero_right]
    exact lt_of_lt_of_le hy (min_le_right _ _)) a b

end ProjectiveTwistorEinsteinGerms.Cards
