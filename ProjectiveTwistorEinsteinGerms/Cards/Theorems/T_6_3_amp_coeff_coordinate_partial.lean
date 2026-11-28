module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_spatial_taylor_slice

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open MultiParameterNativeJets (coordinatePartial analyticAt_coordinatePartial)
open scoped Topology

/-- Internal auxiliary card (§6.3): for `f` analytic on `|ε| < r` times an open spatial set `U`,
one spatial coordinate derivative of the `k`-th amplitude coefficient at `x ∈ U` is the `k`-th
amplitude coefficient of the spatial coordinate derivative of `f`. -/
def T_6_3_amp_coeff_coordinate_partial : Prop :=
  ∀ (f : ℂ × Point → ℂ) {U : Set Point} {r : ℝ},
    IsOpen U → 0 < r → AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) r ×ˢ U) →
    ∀ (k : ℕ) (i : Index) {x : Point}, x ∈ U →
    coordPartial i (fun y => ampTaylorCoeff (fun ε => f (ε, y)) k) x =
      ampTaylorCoeff (fun ε => coordinatePartial i f (ε, x)) k

end ProjectiveTwistorEinsteinGerms.Cards
