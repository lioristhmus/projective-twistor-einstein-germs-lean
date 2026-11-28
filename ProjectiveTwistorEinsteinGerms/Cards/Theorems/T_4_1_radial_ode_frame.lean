module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- Radial parallel transport gives a radial frame (manuscript 516). Let `g` be analytic,
nondegenerate and symmetric on the ball of radius `r > 0`, with `g 0 = η`, and let `F` be
analytic there. Suppose that for each `x` in the ball, `Y x : ℝ → Matrix` solves the radial
transport equation `d/dt Y = -Γ(t x)(x, Y)` on `[0, 1]` (derivatives within `[0, 1]`), with
`Y x 0 = 1` and `F (t x) = Y x t` for `t ∈ [0, 1]`. Then `F` is a radially parallel
`g`-orthonormal frame on the ball with `F 0 = 1`. -/
def T_4_1_radial_ode_frame : Prop :=
  ∀ (g : MetricField) (r : ℝ) (F : Point → Matrix Index Index ℂ)
    (Y : Point → ℝ → Matrix Index Index ℂ),
    0 < r → g 0 = metric →
    (∀ x ∈ Metric.ball (0 : Point) r,
      (∀ a b, AnalyticAt ℂ (fun y => g y a b) x) ∧ (g x).det ≠ 0 ∧
        ∀ a b, g x a b = g x b a) →
    (∀ x ∈ Metric.ball (0 : Point) r, ∀ i k, AnalyticAt ℂ (fun y => F y i k) x) →
    (∀ x ∈ Metric.ball (0 : Point) r, Y x 0 = 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, F ((t : ℂ) • x) = Y x t) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ m k : Index,
        HasDerivWithinAt (fun u => Y x u m k)
          (-(∑ a : Index, ∑ b : Index,
            connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
              ((t : ℂ) • x) a b m * x a * Y x t b k)) (Set.Icc (0 : ℝ) 1) t) →
    IsRadialFrameOn g r F

end ProjectiveTwistorEinsteinGerms.Cards
