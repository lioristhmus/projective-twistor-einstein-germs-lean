module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_a_3_coeff_native_system

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Spinor FiniteCurvature

def T_a_3_coeff_metric_ricci_rows : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra ℂ R] (g : FormalNormalMetric.Metric R) (Λ : R),
    FormalNormalMetric.IsMarkedMetric g →
    (∀ b c : Index, FormalParallelRicci.ricci g b c = MvPowerSeries.C Λ * g b c) →
    ∀ (U : FreeLists R) (r : ℕ) (x : RicciRow r),
      coefficientMapOver r (atOrderJetOver r (originRawOver g)) (.inr (.inl x)) =
        rightHandSideOver r Λ (originRawOver g) U (.inr (.inl x))

end ProjectiveTwistorEinsteinGerms.Cards
