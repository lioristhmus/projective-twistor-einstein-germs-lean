module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude

/-- Internal auxiliary card (§6, polynomial lifts): the polynomial lift `ε ↦ q_b(ε)` of any
`b ∈ A_N` is analytic at every point of the amplitude plane. -/
def T_6_jet_lift_analytic : Prop :=
  ∀ (N : ℕ) (b : JetAlgebra N) (z : ℂ), AnalyticAt ℂ (jetLift N b) z

end ProjectiveTwistorEinsteinGerms.Cards
