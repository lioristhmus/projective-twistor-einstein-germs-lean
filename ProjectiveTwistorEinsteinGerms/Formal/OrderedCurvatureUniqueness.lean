module

public import ProjectiveTwistorEinsteinGerms.Formal.ParallelCurvatureJacobi
public import ProjectiveTwistorEinsteinGerms.Formal.ActualJacobiRecovery

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalOrderedCurvatureUniqueness

open FixedTangent FormalNormalMetric FormalParallelTransport FormalRadialParallel
open FormalTimeRadialCurvature FormalOrderedTensorSlots FormalOrderedCovariantJets
open FormalOrderedCovariantTaylor FormalFourSlotTransform FormalParallelCurvatureJacobi
open FormalActualJacobiRecovery
open scoped BigOperators Matrix

variable {R : Type*} [CommRing R] [Algebra ℂ R]

def prescribedLower (C : (r : ℕ) → (Slots r → Index) → R) : TimeMatrix R := fun i j =>
  ∑ b : Index, ∑ c : Index,
    prescribedSeries C (four j b c i) * velocity b * velocity c

/-- Original r!-normalized prescribed full ordered curvature, raised with original eta. -/
def prescribedOperator (C : (r : ℕ) → (Slots r → Index) → R) : TimeMatrix R :=
  etaTime * prescribedLower C

theorem lowerJacobi_eq_prescribed (g : Metric R) (hGeo : GeodesicNormal g)
    (C : (r : ℕ) → (Slots r → Index) → R)
    (hjet : ∀ (r : ℕ) (v : Slots r → Index),
      MvPowerSeries.constantCoeff (curvatureJet g r v) = C r v) :
    lowerJacobi g = prescribedLower C := by
  funext i j
  unfold lowerJacobi prescribedLower
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  rw [parallelCurvature,curvature_eq_prescribedSeries g hGeo C hjet]

/-- Actual K is DERIVED from prescribed complete ordered jets, not an input equality. -/
theorem actualJacobi_eq_prescribed (g : Metric R) (hg : IsMarkedMetric g)
    (hGeo : GeodesicNormal g) (C : (r : ℕ) → (Slots r → Index) → R)
    (hjet : ∀ (r : ℕ) (v : Slots r → Index),
      MvPowerSeries.constantCoeff (curvatureJet g r v) = C r v) :
    parallelJacobiOperator g = prescribedOperator C := by
  exact (parallelJacobi_eq_raise g hg hGeo).trans
    (congrArg (fun M : TimeMatrix R => etaTime * M)
      (lowerJacobi_eq_prescribed g hGeo C hjet))

/-- Marked geodesic metrics with the SAME complete prescribed ordered curvature jets
are equal over the original commutative complex parameter algebra. Existence is separate. -/
theorem metric_unique_of_prescribed_ordered_curvature (g h : Metric R)
    (hg : IsMarkedMetric g) (hh : IsMarkedMetric h)
    (hgGeo : GeodesicNormal g) (hhGeo : GeodesicNormal h)
    (C : (r : ℕ) → (Slots r → Index) → R)
    (hgC : ∀ (r : ℕ) (v : Slots r → Index),
      MvPowerSeries.constantCoeff (curvatureJet g r v) = C r v)
    (hhC : ∀ (r : ℕ) (v : Slots r → Index),
      MvPowerSeries.constantCoeff (curvatureJet h r v) = C r v) : g = h :=
  metric_unique_of_actual_parallel_K g h hg hh hgGeo hhGeo
    ((actualJacobi_eq_prescribed g hg hgGeo C hgC).trans
      (actualJacobi_eq_prescribed h hh hhGeo C hhC).symm)

theorem metric_unique_of_ordered_curvature (g h : Metric R)
    (hg : IsMarkedMetric g) (hh : IsMarkedMetric h)
    (hgGeo : GeodesicNormal g) (hhGeo : GeodesicNormal h)
    (hjet : ∀ (r : ℕ) (v : Slots r → Index),
      MvPowerSeries.constantCoeff (curvatureJet g r v) =
        MvPowerSeries.constantCoeff (curvatureJet h r v)) : g = h :=
  metric_unique_of_prescribed_ordered_curvature g h hg hh hgGeo hhGeo
    (fun r v => MvPowerSeries.constantCoeff (curvatureJet g r v))
    (fun _ _ => rfl) (fun r v => (hjet r v).symm)

end ProjectiveTwistorEinsteinGerms.FormalOrderedCurvatureUniqueness
