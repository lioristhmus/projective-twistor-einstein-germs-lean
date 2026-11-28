module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalAnalyticFormalRealization
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- Cauchy bound for Christoffel symbols (manuscript 516, "uniform estimates"): if the entries of
a metric field `g` are analytic on the ball of radius `ρ₀ > 0` and the entries of `g` and `g⁻¹`
are bounded there by `K`, then on the half ball every Christoffel symbol
`Γ^m_{ab} = g^{mn} (∂_a g_{bn} + ∂_b g_{an} - ∂_n g_{ab}) / 2` is bounded by `12 K² / ρ₀`. -/
def T_4_1_christoffel_cauchy_bound : Prop :=
  ∀ (ρ₀ K : ℝ) (g : MetricField), 0 < ρ₀ →
    (∀ x ∈ Metric.ball (0 : Point) ρ₀, ∀ a b, AnalyticAt ℂ (fun y => g y a b) x) →
    (∀ x ∈ Metric.ball (0 : Point) ρ₀, ∀ a b, ‖g x a b‖ ≤ K ∧ ‖(g x)⁻¹ a b‖ ≤ K) →
    ∀ x ∈ Metric.ball (0 : Point) (ρ₀ / 2), ∀ a b m : Index,
      ‖connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a b m‖ ≤
        12 * K * K / ρ₀

end ProjectiveTwistorEinsteinGerms.Cards
