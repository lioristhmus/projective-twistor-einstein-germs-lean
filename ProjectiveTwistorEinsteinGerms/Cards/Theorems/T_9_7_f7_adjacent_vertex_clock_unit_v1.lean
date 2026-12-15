module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude

/-- Adjacent physical clock jets give compatible finite vertex fundamental
units and adjoints in the same open conic window. -/
def T_9_7_f7_adjacent_vertex_clock_unit_v1 : Prop :=
  ∀ (N : ℕ) (U : Set F1PhasePt) (H H' : ℂ → F1PhasePt → ℂ),
    IsOpen U → f1IsConic U →
    (∀ w ∈ U, AnalyticAt ℂ (fun a => H a w) 0 ∧ AnalyticAt ℂ (fun a => H' a w) 0) →
    (∀ w ∈ U, jetTrunc N (fun a => a * H a w) = jetTrunc N (fun a => a * H' a w)) →
    let b := fun (K : ℂ → F1PhasePt → ℂ) n =>
      f1OfDrop 1 (f1SkewLift (fun w => ampTaylorCoeff (fun a => K a w) n))
    let V := f4FiniteFundUnit N (b H)
    let V' := f4FiniteFundUnit (N + 1) (b H')
    (∀ n ≤ N, f1ZIsAnalytic N U (f1JetCoeff N n V)) →
    f1JetEqOn N U (f1JetTrunc N V') V ∧
    f1JetEqOn N U (f1JetTrunc N (f1JetAdjoint (N + 1) (N + 1 : ℕ) V')) (f1JetAdjoint N N V)

end ProjectiveTwistorEinsteinGerms.Cards

end
