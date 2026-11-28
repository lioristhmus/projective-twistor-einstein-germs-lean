module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology

/-- Statement of `physicalTransitionFromSkyGluing`. -/
def T_6_3_physical_transition_from_sky_gluing : Prop :=
  ∀ {g : MetricField}, ∀ {F : Point → Matrix Index Index ℂ}, ∀ {γ : Point → Point → ℂ → Point}, ∀ {ρ : ℝ}, ∀ {R : ℝ}, ∀ {K : ℝ}, ∀ {T : ℝ}, ∀ (e : K5Chart ≃ Bool × Bool), ∀ (φ : K5Chart → K5Chart → P9Pt → P9Pt), (IsHitFlowData g F γ ρ R K T) → (IsHitTransition F γ T R e φ) → ∀ (i : K5Chart), ∀ (j : K5Chart), ∀ (w : P9Pt), (physicalSkyOverlapBuffer R (e i) (e j) w) → w ∈ hitOverlap F γ T R (e i) (e j) ∧
      φ i j w = (skyBranch F γ T R (hitBase (e i) w) (e j) (rechartHitDirection (e i) (e j) w)).1

end ProjectiveTwistorEinsteinGerms.Cards
