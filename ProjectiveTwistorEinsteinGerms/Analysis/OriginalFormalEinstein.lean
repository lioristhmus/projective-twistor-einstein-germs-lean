module

public import ProjectiveTwistorEinsteinGerms.Formal.ParallelRicci
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalCompletedRicci

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalFormalEinstein

open FixedTangent Spinor HighestCurvature FormalNormalMetric FormalParallelRicci
open FormalOriginalCompletedCurvature FormalPrescribedMetric

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- The original complete curvature prescription implies Einstein for the SAME
marked geodesic-normal metric. No independent Einstein witness is a premise. -/
theorem einstein_of_completed_curvature (g : Metric R) (hg : IsMarkedMetric g)
    (hGeo : GeodesicNormal g) (U : FreeLists R) (Λ : R)
    (hC : HasCompletedCurvature g U Λ) (b c : Index) :
    ricci g b c = MvPowerSeries.C Λ * g b c :=
  einstein_of_parallel_trace g hg Λ
    (OriginalCompletedRicci.parallelCurvature_ricci g hGeo U Λ hC) b c

/-- Einstein of the explicit source-C metric over every complex coefficient
algebra, with its full curvature prescription already proved. -/
theorem candidate_Einstein (U : FreeLists R) (Λ : R) (b c : Index) :
    ricci (candidateMetric U Λ) b c = MvPowerSeries.C Λ * candidateMetric U Λ b c :=
  einstein_of_completed_curvature (candidateMetric U Λ) (candidate_isMarkedMetric U Λ)
    (FormalOriginalJacobiGauss.candidate_isGeodesicNormal U Λ) U Λ
    (OriginalPrescribedCurvatureExistence.candidate_hasCompletedCurvature U Λ) b c

/-- Formal existence and uniqueness with the original prescribed FULL C AND
Einstein, without an input reality restriction or a geometric witness premise. -/
theorem existsUnique_marked_normal_prescribed_Einstein (U : FreeLists R) (Λ : R) :
    ∃! g : Metric R, IsMarkedMetric g ∧ GeodesicNormal g ∧
      HasCompletedCurvature g U Λ ∧
      (∀ b c : Index, ricci g b c = MvPowerSeries.C Λ * g b c) := by
  refine ⟨candidateMetric U Λ,
    ⟨candidate_isMarkedMetric U Λ, FormalOriginalJacobiGauss.candidate_isGeodesicNormal U Λ,
      OriginalPrescribedCurvatureExistence.candidate_hasCompletedCurvature U Λ,
      candidate_Einstein U Λ⟩, ?_⟩
  intro g hg
  exact metric_unique_of_completed_curvature g (candidateMetric U Λ)
    hg.1 (candidate_isMarkedMetric U Λ) hg.2.1
    (FormalOriginalJacobiGauss.candidate_isGeodesicNormal U Λ) U Λ hg.2.2.1
    (OriginalPrescribedCurvatureExistence.candidate_hasCompletedCurvature U Λ)

end ProjectiveTwistorEinsteinGerms.OriginalFormalEinstein
