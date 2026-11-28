module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_step_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_repair_op_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_fixed_lift_model

/-!
# 100% Unconditional S-6 Metric Supply (`FT14StepS6MetricSupply`) on `ft14MainPresentation` (`P_main`)

Milestone statement card completely discharging `FT14StepS6MetricSupply` (defined in
`D_5_ft14_step_defs_v1`) with ZERO open leaves:
1. For any guarded Appendix C.1 presentation `(P, R_guard)` satisfying `IsGenerationPresentation P`,
   `FT14StepS6MetricSupply P (R_guard : ℝ) a` holds unconditionally.
2. Unconditionally for `ft14MainPresentation` (`P_main`) at `R_guard = 3`:
   `∀ {k : ℕ} (a : GenerationInput k), IsGenerationInput a → FT14StepS6MetricSupply ft14MainPresentation 3 a`.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped NNReal

def T_5_ft14_step_s6_unconditional_v1 : Prop :=
  (∀ {k : ℕ} (P : GenerationPresentation) (R_guard : ℝ≥0) (a : GenerationInput k),
    IsGenerationPresentation P →
    (∀ lower : C1HomogeneousPartial,
      P.liftCorrection = (appendixCGuardedC1Presentation P lower R_guard).liftCorrection) →
    FT14StepS6MetricSupply P (R_guard : ℝ) a) ∧
  (∀ {k : ℕ} (a : GenerationInput k), IsGenerationInput a →
    FT14StepS6MetricSupply ft14MainPresentation 3 a)

end ProjectiveTwistorEinsteinGerms.Cards
