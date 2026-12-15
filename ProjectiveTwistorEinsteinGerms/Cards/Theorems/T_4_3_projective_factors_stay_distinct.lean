module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter
open scoped Topology

/-- Two charted families in the same marked projective factor that
differ at the central point remain distinct near that point. The
chart labels on the two sides may differ. -/
def T_4_3_projective_factors_stay_distinct : Prop :=
  ∀ (a b : Bool) (u v : MPt → ℂ),
    ContinuousAt u 0 → ContinuousAt v 0 → ¬ P1Same a (u 0) b (v 0) →
    ∀ᶠ x in 𝓝 (0 : MPt), ¬ P1Same a (u x) b (v x)

end ProjectiveTwistorEinsteinGerms.Cards
