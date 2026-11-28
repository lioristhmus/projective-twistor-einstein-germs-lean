module

public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves

/-- Cauchy estimate for a map with vanishing derivative at the origin. If `φ : Point → Point`
is analytic on `ball 0 r` (`r > 0`), bounded by `B` there, and `Dφ(0) = 0`, then
`‖Dφ(x)‖ ≤ 1/2` (operator norm) for every `x` with `‖x‖ < min (r/4) (r²/(64 (B + 1)))`. -/
def T_4_1_near_identity_cauchy : Prop :=
  ∀ (r B : ℝ) (φ : Point → Point), 0 < r →
    AnalyticOnNhd ℂ φ (Metric.ball (0 : Point) r) →
    (∀ y ∈ Metric.ball (0 : Point) r, ‖φ y‖ ≤ B) →
    fderiv ℂ φ 0 = 0 →
    ∀ x ∈ Metric.ball (0 : Point) (min (r / 4) (r ^ 2 / (64 * (B + 1)))),
      ‖fderiv ℂ φ x‖ ≤ 1 / 2

end ProjectiveTwistorEinsteinGerms.Cards
