module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_5_marked_trial_series

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves Amplitude MvPowerSeries Set Filter
open scoped BigOperators Topology

/-- Internal auxiliary card (Theorem 6.3): the finite stage commutes with spatial
differentiation of analytic series families. -/
def T_5_5_marked_stage_partial : Prop :=
  ∀ (N : ℕ) (i : Index) (F : MarkedTrial.analyticSeries),
    MarkedTrial.stage N (MarkedTrial.seriesPartial i F) =
      MvPowerSeries.pderiv i (MarkedTrial.stage N F)

end ProjectiveTwistorEinsteinGerms.Cards
