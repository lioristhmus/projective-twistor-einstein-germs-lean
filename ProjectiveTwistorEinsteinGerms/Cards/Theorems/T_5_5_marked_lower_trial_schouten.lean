module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_5_marked_trial_metric

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude MvPowerSeries
open scoped BigOperators

/-- Internal auxiliary card (Theorem 5.5): if the lower-stage Ricci tensor of an invertible
trial metric is `L` times the lower-stage metric, the lower-stage trace-free Schouten
tensor vanishes, including all spatial derivatives. -/
def T_5_5_marked_lower_trial_schouten : Prop :=
  ∀ {N : ℕ} (g : MarkedTrial.Metric N), IsUnit g.det →
    ∀ (L : MvPowerSeries Index (JetAlgebra N)),
    (∀ a b, MarkedTrial.red N (MarkedTrial.trialRicci g a b) = L * MarkedTrial.red N (g a b)) →
    ∀ (a b : Index), MarkedTrial.red N (MarkedTrial.trialP g a b) = 0

end ProjectiveTwistorEinsteinGerms.Cards
