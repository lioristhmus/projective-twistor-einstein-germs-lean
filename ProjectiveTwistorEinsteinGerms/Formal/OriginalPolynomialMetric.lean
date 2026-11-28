module

public import ProjectiveTwistorEinsteinGerms.Formal.PrescribedMetric
public import ProjectiveTwistorEinsteinGerms.Formal.JacobiReadoutNaturality

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalOriginalPolynomialMetric

open FixedTangent Spinor HighestCurvature FiniteCurvature
open FormalNormalMetric FormalParallelTransport FormalOrderedTensorSlots FormalOrderedCovariantJets
open FormalOrderedCurvatureUniqueness FormalActualJacobiRecovery FormalOriginalCompletedCurvature
open FormalPrescribedMetric FormalMetricNaturality FormalJacobiReadoutNaturality

/-- Literal source polynomialCandidate, with ALL original ordered slots. -/
def polynomialC (r : ℕ) (v : Slots r → Index) : RecordPolynomial :=
  polynomialCandidate r (fun q => v (Sum.inl q))
    (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) (v (Sum.inr 3))

def polynomialOperator : TimeMatrix RecordPolynomial := prescribedOperator polynomialC

/-- SAME finite shifted initialized Jacobi/eta Gram over the original record ring. -/
def polynomialMetric : Metric RecordPolynomial := recurrenceGram polynomialOperator

theorem polynomialMetric_isMarkedMetric : IsMarkedMetric polynomialMetric :=
  recurrenceGram_isMarkedMetric polynomialOperator

/-- The polynomial is a genuine actual ordered-curvature residual coefficient at the origin. -/
def originJetResidualPolynomial (r : ℕ) (v : Slots r → Index) : RecordPolynomial :=
  MvPowerSeries.constantCoeff (curvatureJet polynomialMetric r v) - polynomialC r v

def normalCoefficientPolynomial (d : Index →₀ ℕ) (i : Index) : RecordPolynomial :=
  MvPowerSeries.coeff d (quadraticContract (christoffel polynomialMetric i))

variable {R : Type*} [CommRing R] [Algebra ℂ R]

theorem evaluate_polynomialC (U : FreeLists R) (Λ : R) (r : ℕ) (v : Slots r → Index) :
    originalEvaluation U Λ (polynomialC r v) = completedC U Λ r v := rfl

theorem evaluate_polynomialOperator (U : FreeLists R) (Λ : R) :
    mapTimeMatrix (originalEvaluation U Λ) polynomialOperator = completedOperator U Λ :=
  map_prescribedOperator (originalEvaluation U Λ) polynomialC

theorem evaluate_polynomialMetric (U : FreeLists R) (Λ : R) :
    mapMetric (originalEvaluation U Λ) polynomialMetric = candidateMetric U Λ := by
  change mapMetric (originalEvaluation U Λ) (recurrenceGram polynomialOperator) =
    recurrenceGram (completedOperator U Λ)
  rw [map_recurrenceGram,evaluate_polynomialOperator]

/-- A uniform original record polynomial for EACH actual candidate coefficient over EVERY R. -/
theorem evaluate_metric_coefficient (U : FreeLists R) (Λ : R) (d : Index →₀ ℕ) (i j : Index) :
    originalEvaluation U Λ (MvPowerSeries.coeff d (polynomialMetric i j)) =
      MvPowerSeries.coeff d (candidateMetric U Λ i j) := by
  have he := congrArg (fun M : Metric R => MvPowerSeries.coeff d (M i j))
    (evaluate_polynomialMetric U Λ)
  exact he

theorem evaluate_polynomialInverse (U : FreeLists R) (Λ : R) :
    mapMetric (originalEvaluation U Λ) (inverse polynomialMetric) = inverse (candidateMetric U Λ) := by
  rw [mapMetric_inverse (originalEvaluation U Λ) polynomialMetric polynomialMetric_isMarkedMetric.2,
    evaluate_polynomialMetric]

theorem evaluate_inverse_coefficient (U : FreeLists R) (Λ : R) (d : Index →₀ ℕ) (i j : Index) :
    originalEvaluation U Λ (MvPowerSeries.coeff d (inverse polynomialMetric i j)) =
      MvPowerSeries.coeff d (inverse (candidateMetric U Λ) i j) := by
  have he := congrArg (fun M : Metric R => MvPowerSeries.coeff d (M i j))
    (evaluate_polynomialInverse U Λ)
  exact he

theorem evaluate_christoffel (U : FreeLists R) (Λ : R) (i j k : Index) :
    mapSeries (originalEvaluation U Λ) (christoffel polynomialMetric i j k) =
      christoffel (candidateMetric U Λ) i j k := by
  rw [mapSeries_christoffel (originalEvaluation U Λ) polynomialMetric polynomialMetric_isMarkedMetric.2,
    evaluate_polynomialMetric]

theorem evaluate_curvatureJet (U : FreeLists R) (Λ : R) (r : ℕ) (v : Slots r → Index) :
    mapSeries (originalEvaluation U Λ) (curvatureJet polynomialMetric r v) =
      curvatureJet (candidateMetric U Λ) r v := by
  rw [mapSeries_curvatureJet (originalEvaluation U Λ) polynomialMetric polynomialMetric_isMarkedMetric.2,
    evaluate_polynomialMetric]

theorem evaluate_curvatureJet_coefficient (U : FreeLists R) (Λ : R)
    (r : ℕ) (v : Slots r → Index) (d : Index →₀ ℕ) :
    originalEvaluation U Λ (MvPowerSeries.coeff d (curvatureJet polynomialMetric r v)) =
      MvPowerSeries.coeff d (curvatureJet (candidateMetric U Λ) r v) := by
  have he := congrArg (MvPowerSeries.coeff d) (evaluate_curvatureJet U Λ r v)
  exact he

theorem evaluate_curvatureJet_origin (U : FreeLists R) (Λ : R) (r : ℕ) (v : Slots r → Index) :
    originalEvaluation U Λ (MvPowerSeries.constantCoeff (curvatureJet polynomialMetric r v)) =
      MvPowerSeries.constantCoeff (curvatureJet (candidateMetric U Λ) r v) := by
  have he := congrArg MvPowerSeries.constantCoeff (evaluate_curvatureJet U Λ r v)
  exact he

/-- Literal polynomial evaluation equals the SAME actual origin-jet residual. No zero claim. -/
theorem evaluate_originJetResidualPolynomial (U : FreeLists R) (Λ : R)
    (r : ℕ) (v : Slots r → Index) :
    originalEvaluation U Λ (originJetResidualPolynomial r v) =
      MvPowerSeries.constantCoeff (curvatureJet (candidateMetric U Λ) r v) - completedC U Λ r v := by
  rw [originJetResidualPolynomial,map_sub,evaluate_curvatureJet_origin,evaluate_polynomialC]

theorem evaluate_normal_residual (U : FreeLists R) (Λ : R) (i : Index) :
    mapSeries (originalEvaluation U Λ) (quadraticContract (christoffel polynomialMetric i)) =
      quadraticContract (christoffel (candidateMetric U Λ) i) := by
  rw [mapSeries_normal_residual (originalEvaluation U Λ) polynomialMetric polynomialMetric_isMarkedMetric.2,
    evaluate_polynomialMetric]

/-- Uniform finite record polynomial for the actual normal coefficient. No residual vanishing premise. -/
theorem evaluate_normalCoefficientPolynomial (U : FreeLists R) (Λ : R)
    (d : Index →₀ ℕ) (i : Index) :
    originalEvaluation U Λ (normalCoefficientPolynomial d i) =
      MvPowerSeries.coeff d (quadraticContract (christoffel (candidateMetric U Λ) i)) := by
  have he := congrArg (MvPowerSeries.coeff d) (evaluate_normal_residual U Λ i)
  exact he

end ProjectiveTwistorEinsteinGerms.FormalOriginalPolynomialMetric
