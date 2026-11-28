module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_chart
public import Mathlib.MeasureTheory.Integral.CircleIntegral

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Cauchy's theorem on one `ζ`-slice of a chart piece: if `G` is holomorphic on the
chart piece `‖w‖ < δ, |ζ| < ρ` with `1 < ρ`, and `‖v⁰‖, ‖v¹‖ < δ`, then for every
exponent `k ≥ 0` the unit-circle integral of `ζ^k G(v, ζ)` vanishes. -/
def T_3_1_cech_slice_vanish : Prop :=
  ∀ (δ ρ : ℝ) (G : CechPt → ℂ) (v0 v1 : ℂ) (k : ℤ), 1 < ρ → ‖v0‖ < δ → ‖v1‖ < δ →
    DifferentiableOn ℂ G (cechChartDomain δ ρ) → 0 ≤ k →
      circleIntegral (fun z => z ^ k * G (![v0, v1], z)) 0 1 = 0

end ProjectiveTwistorEinsteinGerms.Cards
