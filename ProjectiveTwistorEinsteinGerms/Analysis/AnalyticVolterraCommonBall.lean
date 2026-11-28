module

public import ProjectiveTwistorEinsteinGerms.Analysis.VolterraPathReparameterization
public import Mathlib.Analysis.Analytic.ChangeOrigin

/-!
# The actual coefficient field and one common radial solution ball

The same joint analytic coefficient field is used at every scaled time.
The common ball simultaneously controls the actual radial lift, invertibility
of the actual Volterra operator and analyticity of endpoint evaluation.
Thus the path value at s is the endpoint value at the scaled time s*z.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.AnalyticVolterraCommonBall

open AnalyticRadialLift AnalyticVolterraPath VolterraPathReparameterization
open scoped Topology
open Filter

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [SMulCommClass ℝ ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]

def timeScale (s : Segment) (y : E × ℂ) : E × ℂ :=
  (y.1, ((s : ℝ) : ℂ) * y.2)

theorem timeScale_mem_ball (q₀ : E) {r : ℝ} (y : E × ℂ)
    (hy : y ∈ Metric.ball (q₀, 0) r) (s : Segment) :
    timeScale s y ∈ Metric.ball (q₀, 0) r := by
  have he : timeScale s y - (q₀, 0) = scale s (y - (q₀, 0)) := by
    apply Prod.ext
    · rfl
    · change ((s : ℝ) : ℂ) * y.2 - 0 = ((s : ℝ) : ℂ) * (y.2 - 0)
      simp only [sub_zero]
  rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
  rw [he]
  exact (scale_norm_le s (y - (q₀, 0))).trans_lt hy

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem timeScale_comp (s t : Segment) (y : E × ℂ) :
    timeScale t (timeScale s y) = timeScale (rescale s t) y := by
  apply Prod.ext
  · rfl
  · change ((t : ℝ) : ℂ) * (((s : ℝ) : ℂ) * y.2) =
      (((s : ℝ) * (t : ℝ) : ℝ) : ℂ) * y.2
    rw [Complex.ofReal_mul]
    ring

omit [NormedSpace ℝ F] [SMulCommClass ℝ ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
theorem radial_rescale (A : E × ℂ → F →L[ℂ] F)
    (R : E × ℂ → C(Segment, F →L[ℂ] F)) (q₀ : E) (r : ℝ)
    (hactual : ∀ y ∈ Metric.ball (q₀, 0) r, ∀ s : Segment, R y s = A (timeScale s y))
    (y : E × ℂ) (hy : y ∈ Metric.ball (q₀, 0) r) (s : Segment) :
    R (timeScale s y) = (R y).comp (rescale s) := by
  ext t v
  change R (timeScale s y) t v = R y (rescale s t) v
  rw [hactual (timeScale s y) (timeScale_mem_ball q₀ y hy s) t,
    hactual y hy (rescale s t), timeScale_comp]

variable [Nontrivial F]

/-- A common ball carrying the actual analytic coefficient and initialized
inverse-defined solution; every radial path is an endpoint reparameterization. -/
theorem exists_common_ball (A : E × ℂ → F →L[ℂ] F) (q₀ : E)
    (hA : AnalyticAt ℂ A (q₀, 0)) (v : F) :
    ∃ (R : E × ℂ → C(Segment, F →L[ℂ] F)) (U : E × ℂ → F) (r : ℝ),
      0 < r ∧ AnalyticOnNhd ℂ U (Metric.ball (q₀, 0) r) ∧
      (∀ y ∈ Metric.ball (q₀, 0) r, ∀ s : Segment, R y s = A (timeScale s y)) ∧
      (∀ y ∈ Metric.ball (q₀, 0) r, ‖operator (R y) y.2‖ < 1) ∧
      (∀ y ∈ Metric.ball (q₀, 0) r, ∀ s : Segment,
        solution (R y) y.2 v s = U (timeScale s y)) ∧
      (∀ y : E × ℂ, y ∈ Metric.ball (q₀, 0) r → U (y.1, 0) = v) := by
  obtain ⟨R, hR, hactual⟩ := exists_radial_lift A q₀ hA
  let oneSegment : Segment := ⟨1, zero_le_one, le_rfl⟩
  let zeroSegment : Segment := ⟨0, le_rfl, zero_le_one⟩
  let U : E × ℂ → F := fun y => solution (R y) y.2 v oneSegment
  have hY : AnalyticAt ℂ (fun y : E × ℂ => solution (R y) y.2 v) (q₀, 0) :=
    analyticAt_solution R q₀ hR v
  have hEval : AnalyticAt ℂ (fun f : C(Segment, F) => f oneSegment)
      (solution (R (q₀, 0)) 0 v) := by
    simpa only using! ContinuousLinearMap.analyticAt (𝕜 := ℂ)
      (E := C(Segment, F)) (F := F) (ContinuousMap.evalCLM ℂ oneSegment)
      (solution (R (q₀, 0)) 0 v)
  have hU : AnalyticAt ℂ U (q₀, 0) :=
    hEval.comp (f := fun y : E × ℂ => solution (R y) y.2 v) hY
  have hK := analyticAt_operator R q₀ hR
  have hsmall : ‖operator (R (q₀, 0)) (0 : ℂ)‖ < 1 := by
    have hz : ‖operator (R (q₀, 0)) (0 : ℂ)‖ = 0 := by
      calc
        _ = ‖(0 : Path F →L[ℂ] Path F)‖ := congrArg norm (operator_zero _)
        _ = 0 := ContinuousLinearMap.opNorm_zero (E := Path F) (F := Path F)
    exact hz.trans_lt zero_lt_one
  have hnorm : ∀ᶠ y in 𝓝 (q₀, 0), ‖operator (R y) y.2‖ < 1 := by
    have hn : ContinuousAt (fun y : E × ℂ => ‖operator (R y) y.2‖) (q₀, 0) := by
      simpa only using! ContinuousAt.norm (E := Path F →L[ℂ] Path F)
        (f := fun y : E × ℂ => operator (R y) y.2) hK.continuousAt
    exact hn.eventually
      (show ∀ᶠ t : ℝ in 𝓝 ‖operator (R (q₀, 0)) (0 : ℂ)‖, t < 1 from gt_mem_nhds hsmall)
  have hgood : ∀ᶠ y in 𝓝 (q₀, 0),
      (∀ s : Segment, R y s = A (timeScale s y)) ∧
        ‖operator (R y) y.2‖ < 1 ∧ AnalyticAt ℂ U y := by
    filter_upwards [hactual, hnorm, hU.eventually_analyticAt] with y ha hn hu
    exact ⟨ha, hn, hu⟩
  obtain ⟨r, hr, he⟩ := Metric.eventually_nhds_iff.mp hgood
  have hact : ∀ y ∈ Metric.ball (q₀, 0) r, ∀ s : Segment, R y s = A (timeScale s y) :=
    fun y hy => (he hy).1
  have hn : ∀ y ∈ Metric.ball (q₀, 0) r, ‖operator (R y) y.2‖ < 1 :=
    fun y hy => (he hy).2.1
  have hscale : ∀ y ∈ Metric.ball (q₀, 0) r, ∀ s : Segment,
      solution (R y) y.2 v s = U (timeScale s y) := by
    intro y hy s
    have hs : ‖operator ((R y).comp (rescale s)) (((s : ℝ) : ℂ) * y.2)‖ < 1 := by
      rw [← radial_rescale A R q₀ r hact y hy s]
      exact hn (timeScale s y) (timeScale_mem_ball q₀ y hy s)
    have hre := solution_reparameterization (R y) y.2 v (hn y hy) s hs oneSegment
    have hre' : solution ((R y).comp (rescale s)) (((s : ℝ) : ℂ) * y.2) v oneSegment =
        solution (R y) y.2 v s := by
      have hsone : rescale s oneSegment = s := by
        apply Subtype.ext
        change (s : ℝ) * 1 = (s : ℝ)
        exact mul_one _
      simpa only [hsone] using hre
    change solution (R y) y.2 v s = solution (R (timeScale s y))
      (((s : ℝ) : ℂ) * y.2) v oneSegment
    rw [radial_rescale A R q₀ r hact y hy s]
    exact hre'.symm
  refine ⟨R, U, r, hr, fun y hy => (he hy).2.2, hact, hn, hscale, ?_⟩
  intro y hy
  have hinit := solution_initial (R y) y.2 v (hn y hy)
  have hz := hscale y hy zeroSegment
  have hz' : timeScale zeroSegment y = (y.1, 0) := by
    apply Prod.ext
    · rfl
    · change (0 : ℂ) * y.2 = 0
      exact zero_mul _
  rw [hz'] at hz
  exact hz.symm.trans hinit

end ProjectiveTwistorEinsteinGerms.AnalyticVolterraCommonBall
