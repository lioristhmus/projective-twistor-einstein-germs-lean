module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_cech_class_model

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial Metric Set
open scoped NNReal

/-- Internal auxiliary card (Appendix C.1): both the raw and the guarded fixed lifts of the
Fischer/Moore–Penrose presentation are scalar Čech cocycles on the inner tube. -/
def T_c_1_actual_fixed_lift_scalar_cocycle : Prop :=
  ∀ (P : GenerationPresentation), IsGenerationPresentation P →
    ∀ (lower : C1HomogeneousPartial) (R : ℝ≥0), 0 < R → ∀ (δ r : ℝ), r ≤ R →
    ∀ (m : ℕ) (c : D5C m),
      IsC1ScalarLiftCocycleOnTube δ r
          ((appendixCFischerMoorePenrosePresentation P lower R).liftCorrection m c) ∧
        IsC1ScalarLiftCocycleOnTube δ r
          ((appendixCGuardedC1Presentation P lower R).liftCorrection m c)

end ProjectiveTwistorEinsteinGerms.Cards
