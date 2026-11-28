module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- When `g x · inv x = 1`, the Ricci trace of the library (`Σ_{a,d} inv^{ad} R_{abcd}`, with
the last slot lowered by `g`) is the plain trace `Σ_a R^a_{c a b}` of the raised curvature
`R(∂_a, ∂_b) ∂_c`: `Ric(b, c) = tr (v ↦ R(v, ∂_b) ∂_c)`. -/
def T_4_ricci_trace : Prop :=
  ∀ (g inv : MetricField) (x : Point), g x * inv x = 1 →
    ∀ b c, WaveMetricGeometry.ricci g inv x b c = ∑ a, raisedCurvature g inv x a b c a

end ProjectiveTwistorEinsteinGerms.Cards
