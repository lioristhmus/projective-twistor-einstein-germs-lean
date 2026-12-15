module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open scoped Topology Matrix BigOperators

/-- The actual Cartan witness has the flat model metric throughout its
normal ball at physical amplitude zero. Its actual affine connection there
vanishes. These conclusions use the two full records of this same witness. -/
def T_9_7_cartan_zero_flat_metric_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k) (W : CartanGenerationWitness k),
    IsCartanGenerationWitness P a W →
    ∀ p ∈ a.base, ∀ x ∈ Metric.ball (0 : Point) W.radius,
      W.metric p 0 x = FixedTangent.metric ∧
      ∀ b c d, connection (W.metric p 0) (ordinaryMetricInverse (W.metric p 0)) x b c d = 0

end ProjectiveTwistorEinsteinGerms.Cards

end
