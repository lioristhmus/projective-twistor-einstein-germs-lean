module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalHorizontalCurvature
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The SAME original cosmological constant on the constructed chart

All original polynomial anchors and the actual horizontal/vertical zero action
imply zero Frechet derivative on the connected original chart ball. The mark
identifies that constant with the original input, without shrinking the domain.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalHorizontalLambda

open FixedTangent PlaneWaves FiniteCurvature DirectionalDerivatives
open ActualGroupedAnalyticRecordSpace OriginalCartanTransport OriginalNativeCartanChart
open OriginalNativeCartanForms OriginalFlowPolynomialEvaluation OriginalFiniteWords
open OriginalFiniteWordCancellation OriginalHorizontalCartanSlice OriginalRecordPointHorizontal
open OriginalRecordVertical OriginalActualDataJacobiR1
open scoped Topology

variable {A R M : ℝ} {X₀ : Record R}

theorem actualrho_cosmological_zero (v : Point) (B : Matrix Index Index ℂ) :
    actualrho (v,B) cosmologicalVariable = 0 := by
  change HPoint v cosmologicalVariable + VRecord (Matrix.toLin' B) cosmologicalVariable = 0
  rw [(OriginalPaperLieDerivations.horizontal_law v).1, VRecord_cosmologicalVariable]
  exact zero_add 0

def nativeLambda (C : Chart A R M (fun i : Fin 10 => i) X₀) (x : Column) : ℂ :=
  evaluation (outputRadius C.plan) (C.U x) cosmologicalVariable

theorem nativeLambda_analytic (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Column) (hx : x ∈ Metric.ball 0 C.radius) : AnalyticAt ℂ (nativeLambda C) x :=
  evaluation_analyticAt (outputRadius C.plan) C.U x (C.analytic_record x hx) cosmologicalVariable

theorem nativeLambda_derivative_zero (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Column) (hx : x ∈ Metric.ball 0 C.radius) : fderiv ℂ (nativeLambda C) x = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  change directional v (nativeLambda C) x = 0
  have he := anchor_forms C x hx v cosmologicalVariable
  calc
    _ = evaluation (outputRadius C.plan) (C.U x)
        (actualrho (theta C x v, omega C x v) cosmologicalVariable) := he
    _ = evaluation (outputRadius C.plan) (C.U x) 0 :=
      congrArg (evaluation (outputRadius C.plan) (C.U x))
        (actualrho_cosmological_zero (theta C x v) (Matrix.of (omega C x v)))
    _ = 0 := map_zero _

theorem nativeLambda_constant (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Column) (hx : x ∈ Metric.ball 0 C.radius) :
    nativeLambda C x = evaluation R X₀ cosmologicalVariable := by
  have hzero : (0 : Column) ∈ Metric.ball 0 C.radius := by
    simpa only [Metric.mem_ball, dist_self] using C.radius_pos
  have hc : nativeLambda C x = nativeLambda C 0 :=
    Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ)
      (convex_ball (0 : Column) C.radius).isPreconnected
      (fun y hy => (nativeLambda_analytic C y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => nativeLambda_derivative_zero C y hy) hx hzero
  exact hc.trans (C.mark_evaluation cosmologicalVariable)

theorem sliceLambda_constant (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Point) (hx : x ∈ Metric.ball 0 C.radius) :
    evaluation (outputRadius C.plan) (sliceRecord C x) cosmologicalVariable =
      evaluation R X₀ cosmologicalVariable :=
  nativeLambda_constant C (embedding x) (embedding_mem_ball x C.radius hx)

end ProjectiveTwistorEinsteinGerms.OriginalHorizontalLambda
