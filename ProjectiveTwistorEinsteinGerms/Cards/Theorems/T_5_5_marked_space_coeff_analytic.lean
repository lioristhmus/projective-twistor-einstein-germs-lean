module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_5_marked_trial_series

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves ActualSpinTaylor Amplitude MvPowerSeries Filter Set
open scoped Topology BigOperators

/-- Internal auxiliary card (Theorem 6.3): each spatial monomial coefficient of a jointly
holomorphic germ depends analytically on amplitude at zero. -/
def T_5_5_marked_space_coeff_analytic : Prop :=
  ∀ {F : MarkedTrial.Family}, MarkedTrial.Joint F → ∀ (α : Index →₀ ℕ),
    AnalyticAt ℂ (fun e => MvPowerSeries.coeff α (MarkedTrial.spaceSeries F e)) 0

end ProjectiveTwistorEinsteinGerms.Cards
