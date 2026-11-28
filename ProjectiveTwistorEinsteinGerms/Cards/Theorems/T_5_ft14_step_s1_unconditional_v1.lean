module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_step_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_repair_op_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_zero_lift_defs_v1

/-!
# 100% Unconditional S-1 Step Supply (`FT14StepS1Supply`) on `ft14MainPresentation` (`P_main`)

Milestone statement card completely discharging `FT14StepS1Supply` (defined in
`D_5_ft14_step_defs_v1`) with ZERO open leaves:
1. For any presentation `P` with `IsGenerationPresentation P` and an `FT13RepairOpSpec`
   repair extension, and any `1 < R_guard`, `IsGenerationInput a → FT14StepS1Supply P R_guard a`.
2. Unconditionally for `ft14MainPresentation` (`P_main`) at `R_guard = 3`:
   `∀ {k : ℕ} (a : GenerationInput k), IsGenerationInput a → FT14StepS1Supply ft14MainPresentation 3 a`.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

def T_5_ft14_step_s1_unconditional_v1 : Prop :=
  (∀ {k : ℕ} {P : GenerationPresentation},
    (IsGenerationPresentation P ∧
      ∃ (W : Submodule ℂ (K5Chart → K5Chart → K5Chart → P9Pt → ℂ))
        (K : W →ₗ[ℂ] (K5Chart → K5Chart → P9Pt → ℂ)),
        FT13RepairOpSpec W K ∧ P.repair = ft12ExtendRepair W K) →
    ∀ (R_guard : ℝ), 1 < R_guard →
    ∀ (a : GenerationInput k), IsGenerationInput a →
      FT14StepS1Supply P R_guard a) ∧
  (∀ {k : ℕ} (a : GenerationInput k), IsGenerationInput a →
    FT14StepS1Supply ft14MainPresentation 3 a)

end ProjectiveTwistorEinsteinGerms.Cards
