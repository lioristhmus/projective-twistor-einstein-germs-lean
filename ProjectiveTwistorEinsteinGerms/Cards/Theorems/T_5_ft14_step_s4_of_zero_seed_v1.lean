module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_repair_op_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_s4_defs_v1

/-!
# S-4 Main Wiring: `FT14ZeroSeedClassSpec → FT14StepS4Supply` on `ft14MainPresentation` (`P_main`)

Milestone statement card discharging `FT14StepCorrectedAtlasSpec` and wiring S-4
(`FT14StepS4Supply ft14MainPresentation 3 a`, defined in `D_5_ft14_step_defs_v1`)
directly to the single remaining `N = 0` seed-class vanishing contract
`FT14ZeroSeedClassSpec ft14MainPresentation 3 a`.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped NNReal

def T_5_ft14_step_s4_of_zero_seed_v1 : Prop :=
  FT14StepCorrectedAtlasSpec ∧
  (∀ {k : ℕ} {P : GenerationPresentation},
    (IsGenerationPresentation P ∧
      IsFixedSec5CochainOperations P ∧
      P.repair 0 = 0 ∧
      (∀ lower : C1HomogeneousPartial,
        P.liftCorrection = (appendixCGuardedC1Presentation P lower 3).liftCorrection) ∧
      ∀ m, 2 ≤ m → P.liftCorrection m 0 = 0) →
    ∀ (a : GenerationInput k), IsGenerationInput a →
      FT14ZeroSeedClassSpec P 3 a →
      FT14StepS4Supply P 3 a) ∧
  (∀ {k : ℕ} (a : GenerationInput k), IsGenerationInput a →
    FT14ZeroSeedClassSpec ft14MainPresentation 3 a →
    FT14StepS4Supply ft14MainPresentation 3 a)

end ProjectiveTwistorEinsteinGerms.Cards
