module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalHorizontalFreeRecord

/-!
# Actual marked normal coordinates for the original constructed metric

NormalChart packages OUTPUT of the genuine geodesic/inverse construction. The
constructor below takes no chart, normality, inverse or first-jet witness.
Uniformity across bounded Record families remains a separate assertion.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalHorizontalNormalCoordinates

open FixedTangent PlaneWaves CoordinateFields Filter FiniteCurvature
open ActualGroupedAnalyticRecordSpace OriginalNativeCartanChart OriginalNativeCartanCoframe
open OriginalHorizontalCartanSlice OriginalHorizontalCartanMetric OriginalHorizontalMetricDomain
open OriginalHorizontalTensorAnchor OriginalHorizontalOrderedCurvature OriginalHorizontalFreeRecord
open OriginalFiniteWords OriginalFiniteWordCancellation OriginalFlowPolynomialEvaluation
open ActualNonlinearMetricPullback (pullback)
open ActualMarkedMetricTaylor (matrixTaylor frameMatrix)
open ActualFullRiemannJets ActualSpinTaylor
open scoped Topology BigOperators

variable {A R M : ℝ} {X₀ : Record R}

structure NormalChart (C : Chart A R M (fun i : Fin 10 => i) X₀) where
  χ : Point → Point
  ψ : Point → Point
  analytic : AnalyticAt ℂ χ 0
  inverse_analytic : AnalyticAt ℂ ψ 0
  mark : χ 0 = 0
  inverse_mark : ψ 0 = 0
  derivative : HasFDerivAt χ
    (LinearEquiv.refl ℂ Point).toContinuousLinearEquiv.toContinuousLinearMap 0
  left_inverse : (fun x => ψ (χ x)) =ᶠ[nhds 0] (fun x => x)
  right_inverse : (fun x => χ (ψ x)) =ᶠ[nhds 0] (fun x => x)
  metric_analytic : ∀ b c, AnalyticAt ℂ (fun y => pullback χ (actualMetric C) y b c) 0
  metric_mark : pullback χ (actualMetric C) 0 = metric
  radial : ∀ᶠ x in nhds (0 : Point), ∀ m : Index,
    (∑ a : Index, ∑ b : Index,
      connection (pullback χ (actualMetric C))
        (fun y => (pullback χ (actualMetric C) y)⁻¹) x a b m * x a * x b) = 0
  marked_taylor : FormalNormalMetric.IsMarkedMetric
    (matrixTaylor (pullback χ (actualMetric C)) metric_analytic)
  geodesic_taylor : FormalNormalMetric.GeodesicNormal
    (matrixTaylor (pullback χ (actualMetric C)) metric_analytic)
  first_metric_derivative : ∀ b c,
    fderiv ℂ (fun y => pullback χ (actualMetric C) y b c) 0 = 0

def normalMetric {C : Chart A R M (fun i : Fin 10 => i) X₀} (N : NormalChart C) : MetricField :=
  pullback N.χ (actualMetric C)

theorem identity_frameMatrix : frameMatrix (LinearEquiv.refl ℂ Point) = 1 :=
  LinearMap.toMatrix'_id

/-- All data in NormalChart are constructed from the SAME actual metric. -/
theorem exists_normalChart (C : Chart A R M (fun i : Fin 10 => i) X₀) :
    Nonempty (NormalChart C) := by
  have hzero : (0 : Point) ∈ Metric.ball 0 C.radius := Metric.mem_ball_self C.radius_pos
  have hg := fun b c => analyticAt_actualMetric_entry C 0 hzero b c
  have hd : (actualMetric C 0).det ≠ 0 := by
    rw [actualMetric_mark]
    exact isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse metric_mul_self)
  have hs : ∀ᶠ y in nhds (0 : Point), ∀ b c, actualMetric C y b c = actualMetric C y c b :=
    Eventually.of_forall (fun y b c => actualMetric_symmetric C y b c)
  have hGram : (frameMatrix (LinearEquiv.refl ℂ Point)).transpose * actualMetric C 0 *
      frameMatrix (LinearEquiv.refl ℂ Point) = metric := by
    rw [identity_frameMatrix, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, actualMetric_mark]
  obtain ⟨χ,ψ,hχ,hχ0,hψ,hψ0,hD,hleft,hright,hrad,hmarked,hgeodesic⟩ :=
    ActualGeodesicNormality.exists_marked_analytic_normal_chart (actualMetric C) 0 hg hd hs
      (LinearEquiv.refl ℂ Point) hGram
  let hA := ActualNonlinearMetricPullback.pullback_analytic χ hχ (actualMetric C) 0 hχ0 hg
  exact ⟨{
    χ := χ
    ψ := ψ
    analytic := hχ
    inverse_analytic := hψ
    mark := hχ0
    inverse_mark := hψ0
    derivative := hD
    left_inverse := hleft
    right_inverse := hright
    metric_analytic := hA
    metric_mark := ActualNonlinearMetricPullback.pullback_origin χ (actualMetric C) 0
      (LinearEquiv.refl ℂ Point) hχ0 hD hGram
    radial := hrad
    marked_taylor := hmarked
    geodesic_taylor := hgeodesic
    first_metric_derivative := ActualNormalMetricFirstJet.actual_fderiv_zero _ hA hmarked hgeodesic
  }⟩

theorem normal_metric_det_ne_zero {C : Chart A R M (fun i : Fin 10 => i) X₀}
    (N : NormalChart C) : (normalMetric N 0).det ≠ 0 := by
  change (pullback N.χ (actualMetric C) 0).det ≠ 0
  rw [N.metric_mark]
  exact isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse metric_mul_self)

theorem normal_metric_symmetric {C : Chart A R M (fun i : Fin 10 => i) X₀}
    (N : NormalChart C) (x : Point) (b c : Index) : normalMetric N x b c = normalMetric N x c b :=
  ActualNonlinearMetricPullback.pullback_symmetric_at N.χ (actualMetric C) x
    (fun i j => actualMetric_symmetric C (N.χ x) i j) b c

theorem normal_inverse_analytic {C : Chart A R M (fun i : Fin 10 => i) X₀}
    (N : NormalChart C) (b c : Index) :
    AnalyticAt ℂ (fun y => (normalMetric N y)⁻¹ b c) 0 :=
  AnalyticMatrixInverse.analyticAt_inverse_component (normalMetric N) N.metric_analytic
    (normal_metric_det_ne_zero N) b c

theorem normal_riemannJet_origin {C : Chart A R M (fun i : Fin 10 => i) X₀}
    (N : NormalChart C) (r : ℕ) (v : Slots r → Index) :
    riemannJet (normalMetric N) r 0 v = riemannJet (actualMetric C) r 0 v := by
  have hzero : (0 : Point) ∈ Metric.ball 0 C.radius := Metric.mem_ball_self C.radius_pos
  have he := ActualFullJetCoordinateNaturality.riemannJet_marked_origin N.χ (actualMetric C) 0
    N.analytic N.mark (fun b c => analyticAt_actualMetric_entry C 0 hzero b c)
    (Eventually.of_forall (fun y b c => actualMetric_symmetric C y b c))
    (normal_metric_det_ne_zero N) (LinearEquiv.refl ℂ Point) N.derivative r v
  change riemannJet (normalMetric N) r 0 v =
    FormalFiniteCovariantTensor.transform (fun i p => Pi.single i (1 : ℂ) p)
      (riemannJet (actualMetric C) r 0) v at he
  have hI : (fun i p : Index => (Pi.single i (1 : ℂ) : Point) p) =
      fun i p => if i = p then 1 else 0 := by
    funext i p
    simp only [Pi.single_apply, eq_comm]
  rw [hI, FormalFiniteCovariantTensor.transform_identity] at he
  exact he

theorem normal_riemannJet_record (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (hC : HasCoframe C) (ρ : ℝ) (hρ : 0 < ρ) (hρC : ρ ≤ C.radius)
    (hD : MetricDomain C ρ) (N : NormalChart C) (r : ℕ) (v : Slots r → Index) :
    riemannJet (normalMetric N) r 0 v = evaluation R X₀ (polynomialTensor r v) :=
  (normal_riemannJet_origin N r v).trans (riemannJet_mark C hC ρ hρ hρC hD r v)

theorem normalTaylor_FULL_record (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (hC : HasCoframe C) (ρ : ℝ) (hρ : 0 < ρ) (hρC : ρ ≤ C.radius)
    (hD : MetricDomain C ρ) (N : NormalChart C) (r : ℕ) (v : Slots r → Index) :
    MvPowerSeries.constantCoeff (FormalOrderedCovariantJets.curvatureJet
      (matrixTaylor (normalMetric N) N.metric_analytic) r v) =
        evaluation R X₀ (polynomialTensor r v) := by
  have ht := ActualMetricTaylorCurvature.taylor_riemannJet (normalMetric N) N.metric_analytic
    (normal_metric_det_ne_zero N) (Eventually.of_forall (normal_metric_symmetric N)) r v
  exact (congrArg MvPowerSeries.constantCoeff ht).symm.trans
    ((taylor_value _ (analyticAt_riemannJet (normalMetric N) 0 N.metric_analytic
      (normal_metric_det_ne_zero N) r v)).trans (normal_riemannJet_record C hC ρ hρ hρC hD N r v))

end ProjectiveTwistorEinsteinGerms.OriginalHorizontalNormalCoordinates
