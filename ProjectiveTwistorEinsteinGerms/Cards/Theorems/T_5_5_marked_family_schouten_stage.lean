module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_5_marked_trial_series

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude MvPowerSeries
open scoped BigOperators

/-- Internal auxiliary card (Theorem 6.3): if `I` truncates to the inverse of the truncation
of `G`, the truncation of the family trace-free Schouten tensor of `(G, I)` is the trial
trace-free Schouten tensor of the truncated metric. -/
def T_5_5_marked_family_schouten_stage : Prop :=
  ∀ (N : ℕ) (G I : MarkedTrial.AMatrix),
    I.map (MarkedTrial.stage N) = (G.map (MarkedTrial.stage N))⁻¹ →
    ∀ (a b : Index),
      MarkedTrial.stage N (MarkedTrial.familyP G I a b) =
        MarkedTrial.trialP (G.map (MarkedTrial.stage N)) a b

end ProjectiveTwistorEinsteinGerms.Cards
