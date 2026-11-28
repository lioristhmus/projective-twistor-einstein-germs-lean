module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_s4_defs_v1

/-!
# Analytic Trial Optical Potential Realization (`FT13TrialPotential`)

Statement card asserting `FT13TrialOpticalPotentialSpec`: for any analytic 1-parameter metric
germ `g` with `(g 0 0).det ≠ 0`, its order-`(N + 1)` symbol-closed trace-free Schouten
polynomials allow an analytic potential germ `f` realizing every `d5Obstruction (r + 2)` class.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

def T_5_ft13_trial_potential_v1 : Prop :=
  FT13TrialOpticalPotentialSpec

end ProjectiveTwistorEinsteinGerms.Cards
