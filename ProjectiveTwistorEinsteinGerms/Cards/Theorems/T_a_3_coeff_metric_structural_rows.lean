module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_a_3_coeff_native_system

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Spinor FiniteCurvature

def T_a_3_coeff_metric_structural_rows : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra ℂ R] (g : FormalNormalMetric.Metric R),
    FormalNormalMetric.IsMarkedMetric g → ∀ (Λ : R) (U : FreeLists R) (r : ℕ),
      (∀ x : AlgebraicRow r,
        coefficientMapOver r (atOrderJetOver r (originRawOver g)) (.inl x) =
          rightHandSideOver r Λ (originRawOver g) U (.inl x)) ∧
      (∀ x : BianchiRow r,
        coefficientMapOver r (atOrderJetOver r (originRawOver g)) (.inr (.inr (.inl x))) =
          rightHandSideOver r Λ (originRawOver g) U (.inr (.inr (.inl x)))) ∧
      (∀ x : CommutatorRow r,
        coefficientMapOver r (atOrderJetOver r (originRawOver g))
            (.inr (.inr (.inr (.inl x)))) =
          rightHandSideOver r Λ (originRawOver g) U (.inr (.inr (.inr (.inl x)))))

end ProjectiveTwistorEinsteinGerms.Cards
