module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_a_3_coeff_native_system

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Spinor FiniteCurvature

def T_a_4_coeff_records_determine_formal_metric : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra ℂ R] (U : FreeLists R) (Λ : R),
    (∃! g : FormalNormalMetric.Metric R,
      FormalNormalMetric.IsMarkedMetric g ∧ FormalNormalMetric.GeodesicNormal g ∧
      (∀ b c : Index, FormalParallelRicci.ricci g b c = MvPowerSeries.C Λ * g b c) ∧
      FreeRecordsOver g Λ U) ∧
    ∀ g : FormalNormalMetric.Metric R,
      FormalNormalMetric.IsMarkedMetric g → FormalNormalMetric.GeodesicNormal g →
      (∀ b c : Index, FormalParallelRicci.ricci g b c = MvPowerSeries.C Λ * g b c) →
      FreeRecordsOver g Λ U → FormalOriginalCompletedCurvature.HasCompletedCurvature g U Λ

end ProjectiveTwistorEinsteinGerms.Cards
