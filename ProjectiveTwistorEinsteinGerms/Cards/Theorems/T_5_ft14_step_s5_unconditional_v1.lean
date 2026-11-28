module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_repair_op_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_step_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_fixed_lift_model

/-!
# S-5 Unconditional Supply (`FT14StepS5Supply`, Section 5 Milestone, v1)

Milestone statement card discharging:
1. `FT14StepS5Supply P (R : ℝ) a` unconditionally for every guarded C.1 generation presentation `(P, R)`,
2. `FT14StepS5Supply P 3 a` for any presentation satisfying the 5-conjunct bundle, and
3. `FT14StepS5Supply ft14MainPresentation 3 a` unconditionally for `ft14MainPresentation` (`P_main`).
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped NNReal

def T_5_ft14_step_s5_unconditional_v1 : Prop :=
  (∀ {k : ℕ} {P : GenerationPresentation},
    IsGenerationPresentation P →
    ∀ (R : ℝ≥0) (lower : C1HomogeneousPartial),
    P.liftCorrection = (appendixCGuardedC1Presentation P lower R).liftCorrection →
    ∀ (a : GenerationInput k), FT14StepS5Supply P (R : ℝ) a) ∧
  (∀ {k : ℕ} {P : GenerationPresentation},
    (IsGenerationPresentation P ∧
      IsFixedSec5CochainOperations P ∧
      P.repair 0 = 0 ∧
      (∀ lower : C1HomogeneousPartial,
        P.liftCorrection = (appendixCGuardedC1Presentation P lower 3).liftCorrection) ∧
      ∀ m, 2 ≤ m → P.liftCorrection m 0 = 0) →
    ∀ (a : GenerationInput k), FT14StepS5Supply P 3 a) ∧
  (∀ {k : ℕ} (a : GenerationInput k), FT14StepS5Supply ft14MainPresentation 3 a)

end ProjectiveTwistorEinsteinGerms.Cards
