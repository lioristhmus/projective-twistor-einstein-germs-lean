module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology

/-- The same open physical overlap works as amplitude and chart coordinates
move together. Its transition is the target hit of the very same short ray. -/
def T_6_3_physical_overlap_germ_from_sky_gluing : Prop :=
  ∀ (g : ℂ → MetricField), ∀ (F : ℂ → Point → Matrix Index Index ℂ), ∀ (γ : ℂ → Point → Point → ℂ → Point), ∀ (ρ : ℝ), ∀ (R : ℝ), ∀ (K : ℝ), ∀ (T : ℝ), ∀ (e : K5Chart ≃ Bool × Bool), ∀ (φ : ℂ → K5Chart → K5Chart → P9Pt → P9Pt), (∀ᶠ ε in 𝓝 (0:ℂ), IsHitFlowData (g ε) (F ε) (γ ε) ρ R K T ∧ IsHitTransition (F ε) (γ ε) T R e (φ ε)) → ∀ (i : K5Chart), ∀ (j : K5Chart), ∀ (w : P9Pt), (physicalSkyOverlapBuffer R (e i) (e j) w) → ∀ᶠ z : ℂ × P9Pt in 𝓝 (0,w), z.2 ∈ hitOverlap (F z.1) (γ z.1) T R (e i) (e j) ∧
      φ z.1 i j z.2 = (skyBranch (F z.1) (γ z.1) T R (hitBase (e i) z.2) (e j)
        (rechartHitDirection (e i) (e j) z.2)).1

end ProjectiveTwistorEinsteinGerms.Cards
