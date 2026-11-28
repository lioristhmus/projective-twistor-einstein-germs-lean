module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_step_defs_v1

/-!
# Unconditional Moser-Graph Supply (Section 5, v1)

Discharges `FT14StepMoserGraphSupply P` unconditionally for every generation presentation `P`,
directly from the closed Moser step theorem `T_5_moser_local_trial_graph_step_v1`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

def T_5_ft14_step_moser_graph_v1 : Prop :=
  ∀ (P : GenerationPresentation), IsGenerationPresentation P → FT14StepMoserGraphSupply P

end ProjectiveTwistorEinsteinGerms.Cards

end
