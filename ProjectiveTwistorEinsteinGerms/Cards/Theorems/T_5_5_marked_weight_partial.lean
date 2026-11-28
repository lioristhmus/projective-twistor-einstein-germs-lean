module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_5_marked_trial_metric

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude MvPowerSeries

/-- Internal auxiliary card (Theorem 5.5): the degree-`d` highest-amplitude polynomial of a
spatial derivative is the coordinate derivative of the degree-`(d+1)` polynomial. -/
def T_5_5_marked_weight_partial : Prop :=
  ∀ {N : ℕ} (d : ℕ) (f : MarkedTrial.Field N) (i : Index),
    MarkedTrial.weight d (MvPowerSeries.pderiv i f) = d5PD i (MarkedTrial.weight (d+1) f)

end ProjectiveTwistorEinsteinGerms.Cards
