module

public import ProjectiveTwistorEinsteinGerms.Formal.OriginalCompletedCurvature

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalPrescribedMetric

open FixedTangent Spinor FormalNormalMetric FormalParallelTransport
open FormalActualVariationGram FormalActualJacobiRecovery FormalOriginalCompletedCurvature
open scoped BigOperators Matrix

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- The finite shifted initialized Jacobi readout has the original initial basis,
for EVERY K. No metric realization or curvature equation is an input. -/
theorem recurrenceReadout_initial (K : TimeMatrix R) :
    (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix (recurrenceReadout K) = 1 := by
  funext i j
  change MvPowerSeries.constantCoeff (recurrenceReadout K i j) =
    (1 : Matrix Index Index R) i j
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,recurrenceReadout_coeff]
  change MvPowerSeries.coeff 0 (PowerSeries.coeff 1
    (FormalJacobi.series K (fun k => MvPowerSeries.C (initialBasis j k)) i)) =
      initialBasis j i
  have hc := congrArg (MvPowerSeries.coeff (0 : Index →₀ ℕ))
    (FormalJacobi.series_coeff (R := Series R) (fun a b : Index => K a b)
      (fun k : Index => (MvPowerSeries.C (initialBasis (R := R) j k) : Series R)) 1 i)
  rw [FormalJacobi.coefficients] at hc
  simpa only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    MvPowerSeries.constantCoeff_C] using hc

theorem tangentMatrix_transpose : (tangentMatrix (R := R)).transpose = tangentMatrix := by
  funext i j
  change MvPowerSeries.C (metricOver R j i) = MvPowerSeries.C (metricOver R i j)
  rw [metricOver_symmetric R j i]

theorem tangentMatrix_initial :
    (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix tangentMatrix = metricOver R := by
  unfold tangentMatrix
  have h : (MvPowerSeries.constantCoeff : Series R →+* R).comp
      (MvPowerSeries.C : R →+* Series R) = RingHom.id R :=
    MvPowerSeries.constantCoeff_comp_C (σ := Index) (R := R)
  have hm : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix.comp
      (MvPowerSeries.C : R →+* Series R).mapMatrix =
        RingHom.id (Matrix Index Index R) := by
    rw [RingHom.mapMatrix_comp,h,RingHom.mapMatrix_id]
  exact congrArg (fun f : Matrix Index Index R →+* Matrix Index Index R => f (metricOver R)) hm

theorem recurrenceGram_symmetric (K : TimeMatrix R) (i j : Index) :
    recurrenceGram K i j = recurrenceGram K j i := by
  have h : (recurrenceGram K).transpose = recurrenceGram K := by
    unfold recurrenceGram
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,tangentMatrix_transpose,
      Matrix.mul_assoc]
  exact congrArg (fun M : Metric R => M j i) h

theorem recurrenceGram_initial (K : TimeMatrix R) :
    (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix (recurrenceGram K) =
      metricOver R := by
  rw [recurrenceGram,map_mul,map_mul]
  change ((MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix
      (recurrenceReadout K)).transpose *
    (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix tangentMatrix *
    (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix (recurrenceReadout K) = metricOver R
  rw [recurrenceReadout_initial,Matrix.transpose_one,tangentMatrix_initial,one_mul,mul_one]

theorem recurrenceGram_isMarkedMetric (K : TimeMatrix R) : IsMarkedMetric (recurrenceGram K) :=
  ⟨recurrenceGram_symmetric K,recurrenceGram_initial K⟩

/-- SAME original completed-C finite shifted Jacobi Gram construction. -/
def candidateMetric (U : FreeLists R) (Λ : R) : Metric R :=
  recurrenceGram (completedOperator U Λ)

theorem candidate_isMarkedMetric (U : FreeLists R) (Λ : R) :
    IsMarkedMetric (candidateMetric U Λ) :=
  recurrenceGram_isMarkedMetric (completedOperator U Λ)

theorem candidate_eq_realization (g : Metric R) (hg : IsMarkedMetric g)
    (hGeo : GeodesicNormal g) (U : FreeLists R) (Λ : R)
    (hC : HasCompletedCurvature g U Λ) : candidateMetric U Λ = g :=
  metric_eq_completed_Gram g hg hGeo U Λ hC

/-- Actual inverse and actual same-candidate LC formulas, without another metric witness.
Geodesic normality, prescribed curvature and Einstein residuals remain separate. -/
theorem candidate_connection_laws (U : FreeLists R) (Λ : R) :
    candidateMetric U Λ * inverse (candidateMetric U Λ) = 1 ∧
    inverse (candidateMetric U Λ) * candidateMetric U Λ = 1 ∧
    (∀ i j k : Index, christoffel (candidateMetric U Λ) i j k =
      christoffel (candidateMetric U Λ) i k j) ∧
    (∀ i j k : Index, MvPowerSeries.pderiv j (candidateMetric U Λ i k) =
      ∑ a : Index, (candidateMetric U Λ i a * christoffel (candidateMetric U Λ) a j k +
        candidateMetric U Λ k a * christoffel (candidateMetric U Λ) a j i)) := by
  have hg := candidate_isMarkedMetric U Λ
  exact ⟨metric_mul_inverse (candidateMetric U Λ) hg.2,
    inverse_mul_metric (candidateMetric U Λ) hg.2,
    christoffel_symmetric (candidateMetric U Λ) hg.1,
    metric_compatibility (candidateMetric U Λ) hg⟩

end ProjectiveTwistorEinsteinGerms.FormalPrescribedMetric
