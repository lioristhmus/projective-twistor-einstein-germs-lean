module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalHorizontalMetricDomain

/-!
# Genuine pullback of the original Cartan equations to the four-slice

Exterior derivatives use constant tangent vectors and actual Frechet
derivatives. The embedding is fixed linear, so no Hessian is suppressed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalHorizontalCartanPullback

open FixedTangent PlaneWaves SpinConnectionAlgebra FiniteCurvature DirectionalDerivatives
open ActualGroupedAnalyticRecordSpace OriginalCartanTransport OriginalNativeCartanChart
open OriginalNativeCartanCoframe OriginalNativeCartanForms OriginalNativeCartanStructure
open OriginalHorizontalCartanSlice OriginalHorizontalCartanMetric OriginalHorizontalMetricDomain
open OriginalFlowPolynomialEvaluation OriginalFiniteWords OriginalFiniteWordCancellation
open OriginalConstantBasisDataJacobiR1 OriginalEvaluatedCartanBracket
open scoped Topology BigOperators

def dForm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (a : E → E →L[ℂ] F) (x u v : E) : F :=
  fderiv ℂ (fun y => a y v) x u - fderiv ℂ (fun y => a y u) x v

theorem fderiv_eval_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (a : E → E →L[ℂ] F)
    (x u v : E) (ha : AnalyticAt ℂ a x) :
    fderiv ℂ (fun y => a y v) x u = (fderiv ℂ a x u) v := by
  rw [fderiv_clm_apply ha.differentiableAt (differentiableAt_const v)]
  simp

theorem dForm_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (a : E → E →L[ℂ] F)
    (x u v : E) (ha : AnalyticAt ℂ a x) :
    dForm a x u v = (fderiv ℂ a x u) v - (fderiv ℂ a x v) u := by
  rw [dForm, fderiv_eval_const a x u v ha, fderiv_eval_const a x v u ha]

theorem dForm_pullback {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (L : E →L[ℂ] F) (a : F → F →L[ℂ] G) (x u v : E) (ha : AnalyticAt ℂ a (L x)) :
    dForm (fun y => (a (L y)).comp L) x u v = dForm a (L x) (L u) (L v) := by
  have hd (w : E) : fderiv ℂ (fun y => a (L y) (L w)) x =
      (fderiv ℂ (fun z => a z (L w)) (L x)).comp L := by
    exact (((ha.differentiableAt.clm_apply (differentiableAt_const (L w))).hasFDerivAt).comp
      x L.hasFDerivAt).fderiv
  change fderiv ℂ (fun y => a (L y) (L v)) x u -
    fderiv ℂ (fun y => a (L y) (L u)) x v = _
  rw [hd v, hd u]
  rfl

variable {A R M : ℝ} {X₀ : Record R}

def sliceOmegaMatrix (C : Chart A R M (fun i : Fin 10 => i) X₀) (x u : Point) :
    Matrix Index Index ℂ := Matrix.of (sliceOmega C x u)

theorem sliceOmegaMatrix_native (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x u : Point) : sliceOmegaMatrix C x u = omegaMatrix C (embedding x) (embedding u) := rfl

theorem sliceOmegaMatrix_etaSkew (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x u : Point) : EtaSkew (sliceOmegaMatrix C x u) := by
  exact omega_etaSkew C (embedding x) (embedding u)

theorem slice_torsion (C : Chart A R M (fun i : Fin 10 => i) X₀) (hC : HasCoframe C)
    (x : Point) (hx : x ∈ Metric.ball 0 C.radius) (u v : Point) :
    dForm (sliceTheta C) x u v +
      (matrixAction (sliceOmegaMatrix C x u) (sliceTheta C x v) -
        matrixAction (sliceOmegaMatrix C x v) (sliceTheta C x u)) = 0 := by
  have hd : dForm (sliceTheta C) x u v =
      exterior (theta C) (embedding x) (embedding u) (embedding v) := by
    simpa only using! dForm_pullback embedding (theta C) x u v
      (analyticAt_theta C _ (embedding_mem_ball x _ hx))
  rw [hd]
  exact torsion_equation C hC _ (embedding_mem_ball x _ hx) (embedding u) (embedding v)

theorem slice_curvature (C : Chart A R M (fun i : Fin 10 => i) X₀) (hC : HasCoframe C)
    (x : Point) (hx : x ∈ Metric.ball 0 C.radius) (u v : Point) :
    Matrix.of (dForm (sliceOmega C) x u v) +
      matrixCommutator (sliceOmegaMatrix C x u) (sliceOmegaMatrix C x v) =
      tableCurvature (evaluatedCurvature (evaluation (outputRadius C.plan) (sliceRecord C x)))
        (sliceTheta C x u) (sliceTheta C x v) := by
  have hd : dForm (sliceOmega C) x u v =
      exterior (omega C) (embedding x) (embedding u) (embedding v) := by
    simpa only using! dForm_pullback embedding (omega C) x u v
      (analyticAt_omega C _ (embedding_mem_ball x _ hx))
  rw [hd]
  exact curvature_equation C hC _ (embedding_mem_ball x _ hx) (embedding u) (embedding v)

theorem slice_anchor (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Point) (hx : x ∈ Metric.ball 0 C.radius) (v : Point) (p : RecordPolynomial) :
    directional v (fun y => evaluation (outputRadius C.plan) (sliceRecord C y) p) x =
      evaluation (outputRadius C.plan) (sliceRecord C x)
        (OriginalActualDataJacobiR1.actualrho (sliceTheta C x v, sliceOmegaMatrix C x v) p) := by
  have he := evaluation_analyticAt (outputRadius C.plan) C.U (embedding x)
    (C.analytic_record _ (embedding_mem_ball x _ hx)) p
  have hd := (he.differentiableAt.hasFDerivAt.comp x embedding.hasFDerivAt).fderiv
  have hv := congrArg (fun L : Point →L[ℂ] ℂ => L v) hd
  change directional v (fun y => evaluation (outputRadius C.plan) (sliceRecord C y) p) x =
    directional (embedding v) (fun y => evaluation (outputRadius C.plan) (C.U y) p) (embedding x) at hv
  exact hv.trans (anchor_forms C (embedding x) (embedding_mem_ball x _ hx) (embedding v) p)

end ProjectiveTwistorEinsteinGerms.OriginalHorizontalCartanPullback
