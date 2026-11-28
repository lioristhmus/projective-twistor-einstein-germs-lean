module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_fixed_lift_model

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section

open FixedTangent MvPolynomial Metric Set
open scoped NNReal

def T_c_1_fixed_lift : Prop :=
  ∀ (lower : C1HomogeneousPartial),
    (∀ (P : GenerationPresentation) (_pres : IsGenerationPresentation P)
        (δ : ℝ) (_hδ : 0 < δ) (R : ℝ≥0) (_hR : (1 : ℝ) < R),
        HasSec5HolomorphicFixedPrimitives (appendixCFischerMoorePenrosePresentation P lower R)) ∧
    (∀ (P : GenerationPresentation) (_pres : IsGenerationPresentation P) (R : ℝ≥0) (r δ : ℝ)
        (_hδ : 0 < δ) (_hr : 1 < r) (_nested : r < R),
        HasSec5HolomorphicFixedPrimitives (appendixCGuardedC1Presentation P lower R)) ∧
    (∀ (P : GenerationPresentation) (R : ℝ≥0) (m : ℕ),
        (appendixCGuardedC1Presentation P lower R).liftCorrection m 0 = 0) ∧
    (∀ (P : GenerationPresentation) (R : ℝ≥0) (m : ℕ) (f g : D5C m) (α : ℂ),
        let Q := appendixCGuardedC1Presentation P lower R
        Q.liftCorrection m (f + α • g) = Q.liftCorrection m f + α • Q.liftCorrection m g) ∧
    (∀ (P : GenerationPresentation) (R : ℝ≥0) (_hR : 0 < R)
        (m : ℕ) (c : D5C m) (i j : K5Chart),
        AnalyticOnNhd ℂ ((appendixCGuardedC1Presentation P lower R).liftCorrection m c i j)
          (appendixCAngularLiftOverlap R i j)) ∧
    (∀ (P : GenerationPresentation) (_pres : IsGenerationPresentation P)
        (R : ℝ≥0) (r δ : ℝ) (_hδ : 0 < δ) (_hr : 1 < r) (_nested : r < R)
        (_repairZero : P.repair 0 = 0)
        (_repairCombine : ∀ (f g : K5Chart → K5Chart → K5Chart → P9Pt → ℂ) (α : ℂ),
          P.repair (f + α • g) = P.repair f + α • P.repair g),
        IsC1FixedCochainOperations (appendixCGuardedC1Presentation P lower R))

end

end ProjectiveTwistorEinsteinGerms.Cards
