module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_physical_overlap_germ_from_sky_gluing
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_physical_sky_overlap_buffer_near
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_physical_transition_from_sky_gluing
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_glue

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric

open scoped Topology

/-- The same open physical overlap works as amplitude and chart coordinates
move together. Its transition is the target hit of the very same short ray. -/
private theorem physicalOverlapGermFromSkyGluing (physicalSkyOverlapBuffer_near : T_6_3_physical_sky_overlap_buffer_near) (physicalTransitionFromSkyGluing : T_4_2_sky_branch → T_4_2_sky_glue → T_6_3_physical_transition_from_sky_gluing) (branch : T_4_2_sky_branch) (glue : T_4_2_sky_glue)
    (g : ℂ → MetricField) (F : ℂ → Point → Matrix Index Index ℂ) (γ : ℂ → Point → Point → ℂ → Point)
    (ρ R K T : ℝ) (e : K5Chart ≃ Bool × Bool) (φ : ℂ → K5Chart → K5Chart → P9Pt → P9Pt)
    (flow : ∀ᶠ ε in 𝓝 (0:ℂ), IsHitFlowData (g ε) (F ε) (γ ε) ρ R K T ∧ IsHitTransition (F ε) (γ ε) T R e (φ ε))
    (i j : K5Chart) (w : P9Pt) (inside : physicalSkyOverlapBuffer R (e i) (e j) w) :
    ∀ᶠ z : ℂ × P9Pt in 𝓝 (0,w), z.2 ∈ hitOverlap (F z.1) (γ z.1) T R (e i) (e j) ∧
      φ z.1 i j z.2 = (skyBranch (F z.1) (γ z.1) T R (hitBase (e i) z.2) (e j)
        (rechartHitDirection (e i) (e j) z.2)).1 := by
  filter_upwards [continuous_fst.continuousAt.tendsto.eventually flow,
    continuous_snd.continuousAt.tendsto.eventually (physicalSkyOverlapBuffer_near inside)] with u data hw
  exact physicalTransitionFromSkyGluing branch glue e (φ u.1) data.1 data.2 i j u.2 hw

/-- The card `T_6_3_physical_overlap_germ_from_sky_gluing`. -/
theorem S_6_3_physical_overlap_germ_from_sky_gluing_v1
    (h1 : T_6_3_physical_sky_overlap_buffer_near)
    (h2 : T_6_3_physical_transition_from_sky_gluing)
    (h3 : T_4_2_sky_branch)
    (h4 : T_4_2_sky_glue) :
    T_6_3_physical_overlap_germ_from_sky_gluing := by
  unfold T_6_3_physical_overlap_germ_from_sky_gluing
  intro g F γ ρ R K T e φ flow i j w inside
  exact @physicalOverlapGermFromSkyGluing h1 (fun _ _ => h2) h3 h4 g F γ ρ R K T e φ flow i j w inside

end ProjectiveTwistorEinsteinGerms.Cards
