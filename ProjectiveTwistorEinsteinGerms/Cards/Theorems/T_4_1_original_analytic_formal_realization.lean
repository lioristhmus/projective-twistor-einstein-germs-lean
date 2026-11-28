module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalAnalyticFormalRealization

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField
open OriginalFlowPolynomialEvaluation OriginalNativeCartanChart OriginalNativeCartanCoframe
open OriginalHorizontalCartanMetric OriginalHorizontalMetricDomain OriginalHorizontalFrameEinstein
open OriginalHorizontalTensorAnchor OriginalHorizontalFreeRecord
open OriginalHorizontalNormalCoordinates OriginalHorizontalNormalRealization
open ActualMetricCovariantSlotCommutator ActualFullRiemannJets
open ActualPointMarkedScalarProjection ActualPointMarkedNativeCommutator
open ActualMarkedMetricTaylor (matrixTaylor)
open FormalNormalMetric FormalOrderedCovariantJets FormalOriginalCompletedCurvature
open FormalPrescribedMetric FormalOriginalPolynomialMetric FormalOriginalPolynomialPrefix
open FormalMetricNaturality FormalOriginalCoefficientAlgebra
open scoped Topology BigOperators Matrix

/-- Proposition 4.1, existing endpoint `original_analytic_formal_realization` (same type):
the pointwise analytic marked-normal Einstein realization of a bounded original record,
with its entire decoded record, Taylor identifications and germ uniqueness among marked
normal Einstein germs with the same free lists. -/
def T_4_1_original_analytic_formal_realization : Prop :=
  ∀ (R M : ℝ), 0 < R → 0 ≤ M → ∀ X₀ : Record R, ‖X₀‖ ≤ M →
  let U := freeFields (toFamily R X₀)
  let Λ := scalarField (toFamily R X₀)
  ∃ C : Chart horizontalBudget R M (fun i : Fin 10 => i) X₀,
    Constructed C ∧ HasCoframe C ∧ ∃ N : NormalChart C, ∃ ρ : ℝ,
      0 < ρ ∧ ρ ≤ C.radius ∧ MetricDomain C ρ ∧
      ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ NormalDomain N ρ r ∧ InverseDomain N ρ r s ∧
        normalMetric N 0 = FixedTangent.metric ∧
        (∀ b c : Index, fderiv ℂ (fun y => normalMetric N y b c) 0 = 0) ∧
        evaluation R X₀ FiniteCurvature.cosmologicalVariable = Λ ∧
        normalLambda N = Λ ∧
        normalRecoveredFamily N = toFamily R X₀ ∧
        (∀ n : ℕ, ∀ v : CoordinateCovariantJets.Slots n → Index,
          riemannJet (normalMetric N) n 0 v = evaluation R X₀ (polynomialTensor n v)) ∧
        matrixTaylor (normalMetric N) N.metric_analytic = candidateMetric U Λ ∧
        IsPrescribedMarkedNormalEinstein U Λ
          (matrixTaylor (normalMetric N) N.metric_analytic) ∧
        GaussNormal (matrixTaylor (normalMetric N) N.metric_analytic) ∧
        matrixTaylor (fun x => (normalMetric N x)⁻¹) (normal_inverse_analytic N) =
          inverse (candidateMetric U Λ) ∧
        (∀ b c n : Index,
          ActualSpinTaylor.taylor
              (fun x => CoordinateCurvature.lowerConnection
                (metricFirst (normalMetric N) x) b c n)
              (ActualMetricTaylorCurvature.analytic_lower
                (normalMetric N) N.metric_analytic b c n) =
            christoffelLower (candidateMetric U Λ) n b c) ∧
        (∀ b c m : Index,
          ActualSpinTaylor.taylor
              (fun x => connection (normalMetric N)
                (ordinaryMetricInverse (normalMetric N)) x b c m)
              (analyticAt_connection (normalMetric N) 0 N.metric_analytic
                (normal_metric_det_ne_zero N) b c m) =
            christoffel (candidateMetric U Λ) m b c) ∧
        (∀ a b c m : Index,
          ActualSpinTaylor.taylor
              (fun x => raisedCurvature (normalMetric N)
                (ordinaryMetricInverse (normalMetric N)) x a b c m)
              (ActualMetricTaylorCurvature.analytic_raised (normalMetric N) N.metric_analytic
                (normal_metric_det_ne_zero N) a b c m) =
            FormalMetricCurvature.curvature (candidateMetric U Λ) a b c m) ∧
        (∀ a b c d : Index,
          ActualSpinTaylor.taylor
              (fun x => curvature (normalMetric N)
                (ordinaryMetricInverse (normalMetric N)) x a b c d)
              (analyticAt_curvature (normalMetric N) 0 N.metric_analytic
                (normal_metric_det_ne_zero N) a b c d) =
            ∑ m : Index, candidateMetric U Λ d m *
              FormalMetricCurvature.curvature (candidateMetric U Λ) a b c m) ∧
        (∀ (n : ℕ) (v : CoordinateCovariantJets.Slots n → Index),
          ActualSpinTaylor.taylor (fun x => riemannJet (normalMetric N) n x v)
              (analyticAt_riemannJet (normalMetric N) 0 N.metric_analytic
                (normal_metric_det_ne_zero N) n v) =
            curvatureJet (candidateMetric U Λ) n v) ∧
        (∀ (d : Index →₀ ℕ) (i j : Index),
          MvPowerSeries.coeff d (matrixTaylor (normalMetric N) N.metric_analytic i j) =
            prefixEvaluationOver U Λ
              (polynomialPrefixBound (MvPowerSeries.coeff d (polynomialMetric i j)))
              (finiteOriginalPolynomial (MvPowerSeries.coeff d (polynomialMetric i j)))) ∧
        (∀ (d : Index →₀ ℕ) (i j : Index),
          MvPowerSeries.coeff d
              (matrixTaylor (fun x => (normalMetric N x)⁻¹) (normal_inverse_analytic N) i j) =
            prefixEvaluationOver U Λ
              (polynomialPrefixBound (MvPowerSeries.coeff d (inverse polynomialMetric i j)))
              (finiteOriginalPolynomial
                (MvPowerSeries.coeff d (inverse polynomialMetric i j)))) ∧
        (∀ (n : ℕ) (v : CoordinateCovariantJets.Slots n → Index) (d : Index →₀ ℕ),
          MvPowerSeries.coeff d
              (ActualSpinTaylor.taylor (fun x => riemannJet (normalMetric N) n x v)
                (analyticAt_riemannJet (normalMetric N) 0 N.metric_analytic
                  (normal_metric_det_ne_zero N) n v)) =
            prefixEvaluationOver U Λ
              (polynomialPrefixBound
                (MvPowerSeries.coeff d (curvatureJet polynomialMetric n v)))
              (finiteOriginalPolynomial
                (MvPowerSeries.coeff d (curvatureJet polynomialMetric n v)))) ∧
        (∀ K : ℕ, TensorCurvature.NativeFiniteCompletion K Λ
          (actualFamily (normalMetric N) 0 (LinearEquiv.refl ℂ Point))) ∧
        (∀ n : ℕ, FiniteCurvature.sourceProjection n Λ
          (framedFamily (LinearEquiv.refl ℂ Point) (riemannJet (normalMetric N)) 0) = U n) ∧
        (∀ h : MetricField,
          (hh : ∀ i j, AnalyticAt ℂ (fun x => h x i j) 0) →
          (∀ᶠ x in 𝓝 (0 : Point), ∀ i j, h x i j = h x j i) →
          h 0 = FixedTangent.metric →
          (∀ᶠ x in 𝓝 (0 : Point), ∀ b c,
            WaveMetricGeometry.ricci h (ordinaryMetricInverse h) x b c = Λ * h x b c) →
          (∀ᶠ x in 𝓝 (0 : Point), ∀ m,
            (∑ a : Index, ∑ b : Index,
              connection h (ordinaryMetricInverse h) x a b m * x a * x b) = 0) →
          (∀ n, FiniteCurvature.sourceProjection n Λ
            (framedFamily (LinearEquiv.refl ℂ Point) (riemannJet h) 0) = U n) →
          normalMetric N =ᶠ[𝓝 0] h ∧
          matrixTaylor h hh = candidateMetric U Λ ∧
          matrixTaylor h hh = matrixTaylor (normalMetric N) N.metric_analytic) ∧
        HasFDerivAt N.ψ
          (LinearEquiv.refl ℂ Point).toContinuousLinearEquiv.toContinuousLinearMap 0 ∧
        ActualNonlinearMetricPullback.pullback N.ψ (normalMetric N) =ᶠ[𝓝 0]
          actualMetric C

end ProjectiveTwistorEinsteinGerms.Cards
