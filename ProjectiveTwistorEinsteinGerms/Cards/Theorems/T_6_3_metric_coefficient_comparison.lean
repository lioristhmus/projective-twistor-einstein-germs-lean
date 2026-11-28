module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_a_3_coeff_native_system

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Spinor FiniteCurvature

def T_6_3_metric_coefficient_comparison : Prop :=
  ∀ (N : ℕ) (R : Type) [CommRing R] [Algebra ℂ R] (φ : R →ₐ[ℂ] Amplitude.JetAlgebra N)
    (Λ : R) (g : FormalNormalMetric.Metric R)
    (h : FormalNormalMetric.Metric (Amplitude.JetAlgebra N)),
    FormalNormalMetric.IsMarkedMetric g → FormalNormalMetric.GeodesicNormal g →
    (∀ b c : Index, FormalParallelRicci.ricci g b c = MvPowerSeries.C Λ * g b c) →
    FormalNormalMetric.IsMarkedMetric h → FormalNormalMetric.GeodesicNormal h →
    (∀ b c : Index, FormalParallelRicci.ricci h b c = MvPowerSeries.C (φ Λ) * h b c) →
    (∀ (r : ℕ) (p : ProjectionRow r), recordOver h (φ Λ) r p = φ (recordOver g Λ r p)) →
    ∀ (i j : Index) (d : Index →₀ ℕ),
      MvPowerSeries.coeff d (h i j) = φ (MvPowerSeries.coeff d (g i j))

end ProjectiveTwistorEinsteinGerms.Cards
