module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology

/-- On the marked sky the physical hit time is zero. Its target is the
actual physical core point of the adjoining normalized chart. -/
def T_6_3_compact_physical_transition_mark : Prop :=
  ∀ {g : MetricField}, ∀ {F : Point → Matrix Index Index ℂ}, ∀ {γ : Point → Point → ℂ → Point}, ∀ {ρ : ℝ}, ∀ {R : ℝ}, ∀ {K : ℝ}, ∀ {T : ℝ}, ∀ (P : GenerationPresentation), (IsGenerationPresentation P) → ∀ (φ : K5Chart → K5Chart → P9Pt → P9Pt), (IsHitFlowData g F γ ρ R K T) → (IsHitTransition F γ T R P.physicalChart φ) → ∀ (i : K5Chart), ∀ (j : K5Chart), ∀ (z : P9Pt), (CompactModelSkyOverlap i j z) → φ i j (generationFlatToPhysical z) = generationFlatToPhysical (k5Transition i j z)

end ProjectiveTwistorEinsteinGerms.Cards
