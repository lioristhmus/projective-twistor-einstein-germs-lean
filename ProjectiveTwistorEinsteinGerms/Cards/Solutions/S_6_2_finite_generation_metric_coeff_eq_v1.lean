module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_finite_generation_metric_coeff_eq
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_metric_coefficient_comparison

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section GFTranscriptFormalMetric

open FixedTangent PlaneWaves CoordinateFields Filter Amplitude
open ActualNonlinearMetricPullback (pullback)
open scoped Topology

/-- Two finite marked normal Einstein formal metrics with the same amplitude-scaled
label and free records have the same coefficients (Proposition A.4 over `A_N`). -/
theorem S_6_2_finite_generation_metric_coeff_eq_v1.finiteGenerationMetric_coeff_eq
    (C_6_3_metric_coefficient_comparison : T_6_3_metric_coefficient_comparison) {N : ℕ} {Λ : ℂ} {U : OriginalInputRep}
    {G J : FormalNormalMetric.Metric (JetAlgebra N)}
    (hG : IsFiniteGenerationMetric N Λ U G) (hJ : IsFiniteGenerationMetric N Λ U J)
    (i j : Index) (d : Index →₀ ℕ) :
    MvPowerSeries.coeff d (G i j) = MvPowerSeries.coeff d (J i j) :=
  C_6_3_metric_coefficient_comparison N (JetAlgebra N) (AlgHom.id ℂ (JetAlgebra N))
    (generationFormalLambda N Λ) J G hJ.1 hJ.2.1 hJ.2.2.1 hG.1 hG.2.1 hG.2.2.1
    (fun r q => (hG.2.2.2 r q).trans (hJ.2.2.2 r q).symm) i j d

end GFTranscriptFormalMetric

/-- Two finite marked normal Einstein formal metrics with the same label and records agree (`finiteGenerationMetric_coeff_eq`). -/
theorem S_6_2_finite_generation_metric_coeff_eq_v1
    (C_6_3_metric_coefficient_comparison : T_6_3_metric_coefficient_comparison) :
    T_6_2_finite_generation_metric_coeff_eq :=
  S_6_2_finite_generation_metric_coeff_eq_v1.finiteGenerationMetric_coeff_eq C_6_3_metric_coefficient_comparison

end ProjectiveTwistorEinsteinGerms.Cards
