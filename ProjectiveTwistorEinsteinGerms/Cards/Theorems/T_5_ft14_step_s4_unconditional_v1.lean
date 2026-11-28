module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_step_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_repair_op_defs_v1

/-!
# 100% Unconditional S-4 Step Supply (`FT14StepS4Supply`) on `ft14MainPresentation` (`P_main`)

Milestone statement card completely discharging `FT14StepS4Supply ft14MainPresentation 3 a`
(defined in `D_5_ft14_step_defs_v1`) with zero open leaves.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

def T_5_ft14_step_s4_unconditional_v1 : Prop :=
  ∀ {k : ℕ} (a : GenerationInput k), IsGenerationInput a →
    FT14StepS4Supply ft14MainPresentation 3 a

end ProjectiveTwistorEinsteinGerms.Cards

end
