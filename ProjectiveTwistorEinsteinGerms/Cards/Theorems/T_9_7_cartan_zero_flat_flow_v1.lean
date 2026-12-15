module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open scoped Topology Matrix BigOperators

/-- Zero physical amplitude of the same Cartan witness has the flat marked
frame and straight rays over the whole domains on which the witness evaluates
the chart data. Both the rays and their actual complex derivatives are read. -/
def T_9_7_cartan_zero_flat_flow_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k) (W : CartanGenerationWitness k),
    IsCartanGenerationWitness P a W → ∀ p ∈ a.base,
      (∀ x ∈ Metric.ball (0 : Point) W.chartRadius, W.frame p 0 x = 1) ∧
      (∀ x k : Point, ‖x‖ < W.chartRadius → ‖k‖ < W.velocityBound →
        ∀ t : ℂ, ‖t‖ < W.timeRadius →
          W.geodesic p 0 x k t = x + t • k ∧ deriv (W.geodesic p 0 x k) t = k)

end ProjectiveTwistorEinsteinGerms.Cards

end
