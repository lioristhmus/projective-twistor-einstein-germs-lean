module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open ProjectiveTwistorEinsteinGerms.Amplitude

/-- Lifting and truncating: the coefficient-polynomial family of `a ∈ A_N` truncates back to
`a`. -/
def T_6_jet_trunc_lift : Prop :=
  ∀ (N : ℕ) (a : JetAlgebra N), jetTrunc N (jetLift N a) = a

end ProjectiveTwistorEinsteinGerms.Cards
