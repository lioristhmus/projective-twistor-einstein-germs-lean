module

public import ProjectiveTwistorEinsteinGerms.Curvature.PolynomialCandidate
public import ProjectiveTwistorEinsteinGerms.Formal.OrderedCurvatureUniqueness

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalOriginalCompletedCurvature

open FixedTangent Spinor HighestCurvature FiniteCurvature
open FormalNormalMetric FormalParallelTransport FormalParallelVariation FormalTimeRadialCurvature
open FormalOrderedTensorSlots FormalOrderedCovariantJets FormalOrderedCurvatureUniqueness
open scoped BigOperators

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Literal original mixed-record assignment over the original complex parameter algebra.
Both independent chiral inputs and the scalar Lambda are retained. -/
def originalAssignment (U : FreeLists R) (Λ : R) : RecordVariable → R
  | .inl _ => Λ
  | .inr ⟨r, t, k⟩ => if t != 0 then mixedComponent R r (r + 4) k.2 k.1 (U r).2
      else mixedComponent R (r + 4) r k.1 k.2 (U r).1

def originalEvaluation (U : FreeLists R) (Λ : R) : RecordPolynomial →ₐ[ℂ] R :=
  MvPolynomial.aeval (originalAssignment U Λ)

/-- SAME original polynomialCandidate, evaluated in R with its ordered slots.
There is NO factorial in completed C itself; the Taylor construction supplies it. -/
def completedC (U : FreeLists R) (Λ : R) (r : ℕ) (v : Slots r → Index) : R :=
  originalEvaluation U Λ (polynomialCandidate r (fun q => v (Sum.inl q))
    (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) (v (Sum.inr 3)))

theorem originalAssignment_complex (U : FreeLists ℂ) (Λ : ℂ) :
    originalAssignment U Λ = recordAssignment U Λ := rfl

theorem originalEvaluation_complex (U : FreeLists ℂ) (Λ : ℂ) :
    originalEvaluation U Λ = recordEvaluation U Λ := rfl

theorem completedC_complex (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) (v : Slots r → Index) :
    completedC U Λ r v = candidateJet U Λ r (fun q => v (Sum.inl q))
      (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) (v (Sum.inr 3)) :=
  congrArg (fun J : HighestCurvature.Jet r => J (fun q => v (Sum.inl q))
    (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) (v (Sum.inr 3)))
      (evaluate_polynomialCandidate U Λ r)

def completedOperator (U : FreeLists R) (Λ : R) : TimeMatrix R :=
  prescribedOperator (completedC U Λ)

/-- Literal prescribed COMPLETE original ordered curvature list of the actual g. -/
def HasCompletedCurvature (g : Metric R) (U : FreeLists R) (Λ : R) : Prop :=
  ∀ (r : ℕ) (v : Slots r → Index),
    MvPowerSeries.constantCoeff (curvatureJet g r v) = completedC U Λ r v

/-- Completed-C agreement implies actual K agreement, as a conclusion. -/
theorem actualK_eq_completedOperator (g : Metric R) (hg : IsMarkedMetric g)
    (hGeo : GeodesicNormal g) (U : FreeLists R) (Λ : R)
    (hC : HasCompletedCurvature g U Λ) :
    parallelJacobiOperator g = completedOperator U Λ :=
  actualJacobi_eq_prescribed g hg hGeo (completedC U Λ) hC

theorem actualJacobi_completed_equation (g : Metric R) (hg : IsMarkedMetric g)
    (hGeo : GeodesicNormal g) (U : FreeLists R) (Λ : R)
    (hC : HasCompletedCurvature g U Λ) (v : Index → R) :
    FormalJacobi.IsSolution (completedOperator U Λ) (fun i => MvPowerSeries.C (v i))
      (jacobiField g v) := by
  rw [← actualK_eq_completedOperator g hg hGeo U Λ hC]
  exact FormalActualJacobiEquation.jacobiField_isSolution g hg hGeo v

/-- ALREADY constructed actual Jacobi variation equals the ORIGINAL completed-C
initialized coefficient recursion. Forward existence/residuals are separate gates. -/
theorem actualJacobi_eq_completed_series (g : Metric R) (hg : IsMarkedMetric g)
    (hGeo : GeodesicNormal g) (U : FreeLists R) (Λ : R)
    (hC : HasCompletedCurvature g U Λ) (v : Index → R) :
    jacobiField g v = FormalJacobi.series (completedOperator U Λ)
      (fun i => MvPowerSeries.C (v i)) := by
  calc
    _ = FormalJacobi.series (parallelJacobiOperator g)
        (fun i => MvPowerSeries.C (v i)) :=
      FormalActualJacobiEquation.jacobiField_eq_series g hg hGeo v
    _ = _ := by rw [actualK_eq_completedOperator g hg hGeo U Λ hC]

/-- Finite shifted Jacobi coefficient Gram from the SAME original completed C recovers g. -/
theorem metric_eq_completed_Gram (g : Metric R) (hg : IsMarkedMetric g)
    (hGeo : GeodesicNormal g) (U : FreeLists R) (Λ : R)
    (hC : HasCompletedCurvature g U Λ) :
    FormalActualJacobiRecovery.recurrenceGram (completedOperator U Λ) = g := by
  rw [← actualK_eq_completedOperator g hg hGeo U Λ hC]
  exact FormalActualJacobiRecovery.recurrenceGram_eq_metric g hg hGeo

/-- Conditional uniqueness for the SAME original completed C(U,Lambda).
The input is prescribed ordered curvature, not a Jacobi/frame/solution witness. -/
theorem metric_unique_of_completed_curvature (g h : Metric R)
    (hg : IsMarkedMetric g) (hh : IsMarkedMetric h)
    (hgGeo : GeodesicNormal g) (hhGeo : GeodesicNormal h)
    (U : FreeLists R) (Λ : R)
    (hgC : HasCompletedCurvature g U Λ) (hhC : HasCompletedCurvature h U Λ) : g = h :=
  metric_unique_of_prescribed_ordered_curvature g h hg hh hgGeo hhGeo
    (completedC U Λ) hgC hhC

end ProjectiveTwistorEinsteinGerms.FormalOriginalCompletedCurvature
