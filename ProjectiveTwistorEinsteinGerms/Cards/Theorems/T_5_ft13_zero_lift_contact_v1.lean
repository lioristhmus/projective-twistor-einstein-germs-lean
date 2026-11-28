module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_zero_lift_defs_v1

/-!
# Hamiltonian Contact-Vector Form of the Zero-Lift Triple Displacement (FT13)

Statement card asserting `FT13ZeroLiftContactSpec`: on any paired overlap triangle of the
zero-new-coefficient lift `ft13ZeroLift P previous`, the top-order triple displacement
`sec5TrialTripleDisplacement` equals `-p81ContactVector (sec5TrialTripleHamiltonian ...)`.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

def T_5_ft13_zero_lift_contact_v1 : Prop :=
  FT13ZeroLiftContactSpec

end ProjectiveTwistorEinsteinGerms.Cards
