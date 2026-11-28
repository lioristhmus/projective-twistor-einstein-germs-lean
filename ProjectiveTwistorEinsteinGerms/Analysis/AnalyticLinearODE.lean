module

public import ProjectiveTwistorEinsteinGerms.Analysis.VolterraPathDerivative
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticVolterraCommonBall
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# An initialized holomorphic linear ODE from the actual Volterra inverse

The solution is the endpoint of the existing inverse-defined path on the
same common ball. Its complex derivative is compared with the actual real
segment derivative. At time zero a nonzero auxiliary direction inside the
same ball is used; no cancellation by the zero target time is performed.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.AnalyticLinearODE

open AnalyticRadialLift AnalyticVolterraPath AnalyticVolterraCommonBall Set
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [SMulCommClass ℝ ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]

omit [SMulCommClass ℝ ℂ F] [CompleteSpace F] in
theorem hasDerivAt_real_complex_line (f : ℂ → F) (w : ℂ) (s : ℝ) (d : F)
    (hf : HasDerivAt f d ((s : ℂ) * w)) :
    HasDerivAt (fun t : ℝ => f ((t : ℂ) * w)) (w • d) s := by
  have hc := hf.scomp (s : ℂ) (hasDerivAt_mul_const w)
  change HasDerivAt (fun t : ℂ => f (t * w)) (w • d) (s : ℂ) at hc
  have hr := hc.scomp s Complex.ofRealCLM.hasDerivAt
  change HasDerivAt (fun t : ℝ => f ((t : ℂ) * w))
    ((1 : ℂ) • (w • d)) s at hr
  simpa only [one_smul] using hr

theorem hasDerivAt_timeScale_of_ne_zero
    (A : E × ℂ → F →L[ℂ] F)
    (R : E × ℂ → C(Segment, F →L[ℂ] F)) (U : E × ℂ → F)
    (q₀ : E) (r : ℝ) (v : F)
    (hU : AnalyticOnNhd ℂ U (Metric.ball (q₀, 0) r))
    (hactual : ∀ y ∈ Metric.ball (q₀, 0) r, ∀ s : Segment, R y s = A (timeScale s y))
    (hnorm : ∀ y ∈ Metric.ball (q₀, 0) r, ‖operator (R y) y.2‖ < 1)
    (hscale : ∀ y ∈ Metric.ball (q₀, 0) r, ∀ s : Segment,
      solution (R y) y.2 v s = U (timeScale s y))
    (y : E × ℂ) (hy : y ∈ Metric.ball (q₀, 0) r)
    (s : Segment) (hw : y.2 ≠ 0) :
    HasDerivAt (fun ζ : ℂ => U (y.1, ζ))
      (-(A (timeScale s y) (U (timeScale s y)))) (timeScale s y).2 := by
  have hys := timeScale_mem_ball q₀ y hy s
  have hseed : AnalyticAt ℂ (fun ζ : ℂ => (y.1, ζ)) (timeScale s y).2 :=
    analyticAt_const.prod analyticAt_id
  have hslice : AnalyticAt ℂ (fun ζ : ℂ => U (y.1, ζ)) (timeScale s y).2 :=
    (hU (timeScale s y) hys).comp (f := fun ζ : ℂ => (y.1, ζ)) hseed
  let d : F := deriv (fun ζ : ℂ => U (y.1, ζ)) (timeScale s y).2
  have hg : HasDerivAt (fun ζ : ℂ => U (y.1, ζ)) d (timeScale s y).2 :=
    hslice.differentiableAt.hasDerivAt
  have hline := hasDerivAt_real_complex_line (fun ζ : ℂ => U (y.1, ζ))
    y.2 (s : ℝ) d hg
  have hpath := VolterraPathDerivative.solution_hasDerivWithinAt
    (R y) y.2 v (hnorm y hy) s
  have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      U (y.1, (t : ℂ) * y.2) =
        solution (R y) y.2 v (projIcc (0 : ℝ) 1 zero_le_one t) := by
    rw [projIcc_of_mem zero_le_one ht]
    exact (hscale y hy ⟨t, ht⟩).symm
  have hwithin := hpath.congr_of_mem heq s.property
  rw [hactual y hy s, hscale y hy s] at hwithin
  have hdirectional : y.2 • d =
      (-y.2) • (A (timeScale s y) (U (timeScale s y))) :=
    UniqueDiffWithinAt.eq_deriv (Icc (0 : ℝ) 1)
      (uniqueDiffOn_Icc_zero_one (s : ℝ) s.property)
      hline.hasDerivWithinAt hwithin
  have hd : d = -(A (timeScale s y) (U (timeScale s y))) := by
    have hi := congrArg (fun u : F => y.2⁻¹ • u) hdirectional
    simpa only [smul_smul, mul_neg, inv_mul_cancel₀ hw, one_smul, neg_one_smul] using hi
  exact hg.congr_deriv hd

variable [Nontrivial F]

/-- Actual endpoint construction, joint analyticity, initialization and the
complex ODE on one common ball, including its zero-time slice. -/
theorem exists_analytic_initialized_solution (A : E × ℂ → F →L[ℂ] F) (q₀ : E)
    (hA : AnalyticAt ℂ A (q₀, 0)) (v : F) :
    ∃ (U : E × ℂ → F) (r : ℝ), 0 < r ∧
      AnalyticOnNhd ℂ U (Metric.ball (q₀, 0) r) ∧
      (∀ y : E × ℂ, y ∈ Metric.ball (q₀, 0) r → U (y.1, 0) = v) ∧
      (∀ y : E × ℂ, y ∈ Metric.ball (q₀, 0) r →
        HasDerivAt (fun ζ : ℂ => U (y.1, ζ)) (-(A y (U y))) y.2) := by
  obtain ⟨R, U, r, hr, hU, hactual, hnorm, hscale, hinit⟩ :=
    exists_common_ball A q₀ hA v
  refine ⟨U, r, hr, hU, hinit, ?_⟩
  intro y hy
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
    have hyw : (y.1, w) ∈ Metric.ball (q₀, 0) r := by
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
    have hd := hasDerivAt_timeScale_of_ne_zero A R U q₀ r v hU hactual hnorm hscale
      (y.1, w) hyw zeroSegment hw
    rw [hzero] at hd
    exact hd
  · let oneSegment : Segment := ⟨1, zero_le_one, le_rfl⟩
    have hone : timeScale oneSegment y = y := by
      apply Prod.ext
      · rfl
      · change (1 : ℂ) * y.2 = y.2
        exact one_mul _
    have hd := hasDerivAt_timeScale_of_ne_zero A R U q₀ r v hU hactual hnorm hscale
      y hy oneSegment hz
    rw [hone] at hd
    exact hd

end ProjectiveTwistorEinsteinGerms.AnalyticLinearODE
