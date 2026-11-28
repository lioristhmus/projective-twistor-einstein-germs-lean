module

public import ProjectiveTwistorEinsteinGerms.Analysis.UniformVolterraEndpointOperator
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticLinearODE

/-!
An actual endpoint complex ODE on a SUPPLIED common ball. The coefficient
path is the actual radial restriction throughout that ball. No existence
radius is chosen here, and no independently chosen solution is introduced.
This interface applies to horizontal or vertical paths once their actual
common-ball coefficient and analyticity bridges have been proved.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.UniformVolterraEndpointODE

open AnalyticRadialLift AnalyticVolterraPath AnalyticVolterraCommonBall AnalyticLinearODE
open VolterraPathReparameterization UniformVolterraEndpointOperator
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [SMulCommClass ℝ ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]

/-- The actual endpoint obeys the complex ODE on the very same ball. -/
theorem endpoint_hasDerivAt
    (A : E × ℂ → F →L[ℂ] F) (C : E × ℂ → C(Segment, F →L[ℂ] F))
    (q₀ : E) (r : ℝ) (hr : 0 < r)
    (hC : AnalyticOnNhd ℂ C (Metric.ball (q₀, (0 : ℂ)) r))
    (hactual : ∀ y ∈ Metric.ball (q₀, (0 : ℂ)) r, ∀ s : Segment,
      C y s = A (timeScale s y))
    (hn : ∀ y ∈ Metric.ball (q₀, (0 : ℂ)) r, ‖operator (C y) y.2‖ < 1)
    (v : F) (y : E × ℂ) (hy : y ∈ Metric.ball (q₀, (0 : ℂ)) r) :
    HasDerivAt (fun z : ℂ => endpointOperator (C (y.1, z)) z v)
      (-(A y (endpointOperator (C y) y.2 v))) y.2 := by
  let U : E × ℂ → F := fun w => endpointOperator (C w) w.2 v
  have hU : AnalyticOnNhd ℂ U (Metric.ball (q₀, (0 : ℂ)) r) := by
    intro w hw
    exact analyticAt_variable_endpoint C (fun w => w.2) (fun _ => v) w
      (hC w hw) analyticAt_snd analyticAt_const (hn w hw)
  have hscale (w : E × ℂ) (hw : w ∈ Metric.ball (q₀, (0 : ℂ)) r)
      (s : Segment) : solution (C w) w.2 v s = U (timeScale s w) := by
    have hs : ‖operator ((C w).comp (rescale s)) (((s : ℝ) : ℂ) * w.2)‖ < 1 := by
      rw [← radial_rescale A C q₀ r hactual w hw s]
      exact hn (timeScale s w) (timeScale_mem_ball q₀ w hw s)
    have hre := solution_reparameterization (C w) w.2 v (hn w hw) s hs oneSegment
    have hsone : rescale s oneSegment = s := by
      apply Subtype.ext
      change (s : ℝ) * 1 = (s : ℝ)
      exact mul_one _
    have hre' : solution ((C w).comp (rescale s)) (((s : ℝ) : ℂ) * w.2) v oneSegment =
        solution (C w) w.2 v s := by simpa only [hsone] using hre
    change solution (C w) w.2 v s = solution (C (timeScale s w))
      (((s : ℝ) : ℂ) * w.2) v oneSegment
    rw [radial_rescale A C q₀ r hactual w hw s]
    exact hre'.symm
  by_cases hz : y.2 = 0
  · have hq : ‖y.1 - q₀‖ < r := by
      have hy' : ‖y - (q₀, 0)‖ < r := by
        simpa only [Metric.mem_ball, dist_eq_norm] using hy
      exact (norm_fst_le (y - (q₀, 0))).trans_lt hy'
    let w : ℂ := ((r / 2 : ℝ) : ℂ)
    have hhalf : 0 < r / 2 := half_pos hr
    have hw : w ≠ 0 := by
      intro hw0
      have he := congrArg Complex.re hw0
      change r / 2 = 0 at he
      exact (ne_of_gt hhalf) he
    have hwNorm : ‖w‖ < r := by
      change ‖((r / 2 : ℝ) : ℂ)‖ < r
      rw [Complex.norm_real, Real.norm_of_nonneg hhalf.le]
      exact half_lt_self hr
    have hyw : (y.1, w) ∈ Metric.ball (q₀, (0 : ℂ)) r := by
      rw [Metric.mem_ball, dist_eq_norm]
      change max ‖y.1 - q₀‖ ‖w - 0‖ < r
      rw [sub_zero]
      exact max_lt_iff.mpr ⟨hq, hwNorm⟩
    let zeroSegment : Segment := ⟨0, le_rfl, zero_le_one⟩
    have hzero : timeScale zeroSegment (y.1, w) = y := by
      apply Prod.ext
      · rfl
      · change (0 : ℂ) * w = y.2
        rw [zero_mul, hz]
    have hd := hasDerivAt_timeScale_of_ne_zero A C U q₀ r v hU hactual hn hscale
      (y.1, w) hyw zeroSegment hw
    rw [hzero] at hd
    exact hd
  · have hone : timeScale oneSegment y = y := by
      apply Prod.ext
      · rfl
      · exact one_mul y.2
    have hd := hasDerivAt_timeScale_of_ne_zero A C U q₀ r v hU hactual hn hscale
      y hy oneSegment hz
    rw [hone] at hd
    exact hd

/-- Initial b(q) varies with the base parameter, and is frozen in the time derivative. -/
theorem variable_initial_hasDerivAt
    (A : E × ℂ → F →L[ℂ] F) (C : E × ℂ → C(Segment, F →L[ℂ] F))
    (q₀ : E) (r : ℝ) (hr : 0 < r)
    (hC : AnalyticOnNhd ℂ C (Metric.ball (q₀, (0 : ℂ)) r))
    (hactual : ∀ y ∈ Metric.ball (q₀, (0 : ℂ)) r, ∀ s : Segment,
      C y s = A (timeScale s y))
    (hn : ∀ y ∈ Metric.ball (q₀, (0 : ℂ)) r, ‖operator (C y) y.2‖ < 1)
    (b : E → F) (y : E × ℂ) (hy : y ∈ Metric.ball (q₀, (0 : ℂ)) r) :
    HasDerivAt (fun z : ℂ => endpointOperator (C (y.1, z)) z (b y.1))
      (-(A y (endpointOperator (C y) y.2 (b y.1)))) y.2 :=
  endpoint_hasDerivAt A C q₀ r hr hC hactual hn (b y.1) y hy

end ProjectiveTwistorEinsteinGerms.UniformVolterraEndpointODE
