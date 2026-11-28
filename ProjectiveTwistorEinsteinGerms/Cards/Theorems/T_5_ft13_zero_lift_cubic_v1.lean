module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_zero_lift_defs_v1

/-!
# Cubic Gauge and Holomorphicity of the Zero-Lift Triple Hamiltonian (FT13)

Statement card asserting `FT13ZeroLiftCubicSpec`: on any triple overlap domain of the
zero-new-coefficient lift `ft13ZeroLift P previous`, `sec5TrialTripleHamiltonian` lies in
`k5CubicGauge` and is complex-differentiable.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

def T_5_ft13_zero_lift_cubic_v1 : Prop :=
  FT13ZeroLiftCubicSpec

end ProjectiveTwistorEinsteinGerms.Cards
