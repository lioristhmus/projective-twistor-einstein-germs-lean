module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_5_marked_trial_metric

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude MvPowerSeries

/-- Internal auxiliary card (Theorems 5.5, 6.3): for an invertible finite trial metric with flat amplitude
residue satisfying the lower Einstein equation, every stored Schouten weight is flat trace free. -/
def T_5_5_intrinsic_flat_trace_weight : Prop :=
  ∀ {N : ℕ} (g : MarkedTrial.Metric N), IsUnit g.det → MarkedTrial.HasFlatResidue g →
    ∀ (L : MvPowerSeries Index (JetAlgebra N)),
    (∀ a b, MarkedTrial.red N (MarkedTrial.trialRicci g a b) = L * MarkedTrial.red N (g a b)) →
    ∀ (d : ℕ), d5Trace (MarkedTrial.trialWeight d g) = 0

end ProjectiveTwistorEinsteinGerms.Cards
