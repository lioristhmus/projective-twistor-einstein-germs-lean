module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_5_marked_trial_metric

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude MvPowerSeries
open scoped BigOperators

/-- Internal auxiliary card (Theorem 5.5): for an invertible trial metric with flat residue,
lower-stage Einstein Ricci and the contracted Schouten Bianchi identity, the divergence of
every highest-amplitude Schouten weight is closed. -/
def T_5_5_marked_weight_closed : Prop :=
  ∀ {N : ℕ} (g : MarkedTrial.Metric N), IsUnit g.det → MarkedTrial.HasFlatResidue g →
    ∀ (L : MvPowerSeries Index (JetAlgebra N)),
    (∀ a b, MarkedTrial.red N (MarkedTrial.trialRicci g a b) = L * MarkedTrial.red N (g a b)) →
    MarkedTrial.SchoutenBianchi g → ∀ (d : ℕ),
      d5Ext (d5Div (MarkedTrial.trialWeight (d+1) g)) = 0

end ProjectiveTwistorEinsteinGerms.Cards
