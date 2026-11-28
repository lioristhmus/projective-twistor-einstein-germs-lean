module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_s4_unconditional_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_s4_of_zero_seed_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_zero_seed_class_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_fixed_presentation_v1

/-!
# Proof of `T_5_ft14_step_s4_unconditional_v1`

Combines `T_5_ft14_step_s4_of_zero_seed_v1` with the unconditional `N = 0` seed-class vanishing
milestone `T_5_ft13_zero_seed_class_v1` and the fixed presentation properties in
`T_5_ft14_fixed_presentation_v1`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_ft14_step_s4_unconditional_v1_v1
    (hS4OfSeed : T_5_ft14_step_s4_of_zero_seed_v1)
    (hZeroSeed : T_5_ft13_zero_seed_class_v1)
    (hPres : T_5_ft14_fixed_presentation_v1) :
    T_5_ft14_step_s4_unconditional_v1 := by
  rcases hPres with ⟨_, _, _, _, _, _, _, _, _, hGen, _, hRep0, _⟩
  intro k a ha
  exact hS4OfSeed.2.2 a ha (hZeroSeed ft14MainPresentation 3 a hGen hRep0 ha)

end ProjectiveTwistorEinsteinGerms.Cards

end
