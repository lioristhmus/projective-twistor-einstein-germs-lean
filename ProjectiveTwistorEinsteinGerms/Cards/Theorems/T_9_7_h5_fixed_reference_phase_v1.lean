module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_incidence_charts
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_trial_reference_phase_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- On the actual flat overlap and nonzero cone, the explicit H.5 reference
phase is the fixed phase used in the relative F.4 transport. -/
def T_9_7_h5_fixed_reference_phase_v1 : Prop :=
  ∀ (i j : K5Chart) (q : F1PhasePt), q ∈ f1ConicSector →
    f1PhaseToContact q ∈ k5Overlap i j →
    h5TrialRefPhase i j q = f1ContactSymplect (k5Transition i j) (k5Multiplier i j) q

end ProjectiveTwistorEinsteinGerms.Cards

end
