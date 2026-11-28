module

public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticNonlinearCommonBall
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticLinearODE

/-!
# The actual initialized autonomous complex ODE from nonlinear Volterra paths

A genuine pointwise composition lift supplies a continuous actual integrand
on the original segment. Real FTC and the actual endpoint reparameterization
are compared with the joint analytic endpoint's complex derivative. The zero
time slice uses a nonzero auxiliary direction in the same common ball.
No global continuity of the total vector field is assumed.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.AnalyticNonlinearODE

open AnalyticRadialLift AnalyticNonlinearVolterra AnalyticNonlinearVolterraUniqueness
open AnalyticNonlinearCommonBall Set
open scoped Topology Interval
open Filter

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [SMulCommClass ℝ ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [IsScalarTower ℝ ℂ F] in
theorem path_hasDerivWithinAt (A : E × F → F) (x₀ : F) (y : E × ℂ)
    (f R : Path F) (hf : Equation A x₀ y f)
    (hactual : ∀ s : Segment, R s = A (y.1, f s)) (s : Segment) :
    HasDerivWithinAt
      (fun u : ℝ => f (projIcc (0 : ℝ) 1 zero_le_one u))
      (y.2 • R s) (Icc (0 : ℝ) 1) (s : ℝ) := by
  let H : ℝ → F := IccExtend zero_le_one R
  have hH : Continuous H := R.continuous.Icc_extend'
  have hHs : H (s : ℝ) = R s := by
    exact IccExtend_of_mem zero_le_one R s.property
  have hfun : (fun u : ℝ => A (y.1, f (projIcc (0 : ℝ) 1 zero_le_one u))) = H := by
    funext u
    exact (hactual (projIcc (0 : ℝ) 1 zero_le_one u)).symm
  have hEq (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      f (projIcc (0 : ℝ) 1 zero_le_one u) = x₀ + y.2 • (∫ t in (0 : ℝ)..u, H t) := by
    rw [projIcc_of_mem zero_le_one hu]
    have he := hf ⟨u, hu⟩
    rw [hfun] at he
    exact he
  have hp := (hH.integral_hasStrictDerivAt (0 : ℝ) (s : ℝ)).hasDerivAt
  have hd := HasDerivAt.const_add x₀ (HasDerivAt.const_smul y.2 hp)
  have hd' : HasDerivAt (fun u : ℝ => x₀ + y.2 • (∫ t in (0 : ℝ)..u, H t))
      (y.2 • R s) (s : ℝ) := by simpa only [hHs, Pi.smul_apply] using hd
  exact hd'.hasDerivWithinAt.congr_of_mem hEq s.property

omit [CompleteSpace E] in
theorem hasDerivAt_timeScale_of_ne_zero (A : E × F → F) (x₀ : F)
    (Y R : E × ℂ → Path F) (U : E × ℂ → F) (q₀ : E) (r : ℝ)
    (hU : AnalyticOnNhd ℂ U (Metric.ball (q₀, 0) r))
    (hequation : ∀ y ∈ Metric.ball (q₀, 0) r, Equation A x₀ y (Y y))
    (hactual : ∀ y ∈ Metric.ball (q₀, 0) r, ∀ s : Segment,
      R y s = A (y.1, Y y s))
    (hscale : ∀ y ∈ Metric.ball (q₀, 0) r, ∀ s : Segment,
      Y y s = U (AnalyticVolterraCommonBall.timeScale s y))
    (y : E × ℂ) (hy : y ∈ Metric.ball (q₀, 0) r)
    (s : Segment) (hw : y.2 ≠ 0) :
    HasDerivAt (fun zeta : ℂ => U (y.1, zeta))
      (A (y.1, U (AnalyticVolterraCommonBall.timeScale s y)))
      (AnalyticVolterraCommonBall.timeScale s y).2 := by
  have hys := AnalyticVolterraCommonBall.timeScale_mem_ball q₀ y hy s
  have hseed : AnalyticAt ℂ (fun zeta : ℂ => (y.1, zeta))
      (AnalyticVolterraCommonBall.timeScale s y).2 := analyticAt_const.prod analyticAt_id
  have hslice : AnalyticAt ℂ (fun zeta : ℂ => U (y.1, zeta))
      (AnalyticVolterraCommonBall.timeScale s y).2 :=
    (hU (AnalyticVolterraCommonBall.timeScale s y) hys).comp
      (f := fun zeta : ℂ => (y.1, zeta)) hseed
  let d : F := deriv (fun zeta : ℂ => U (y.1, zeta))
    (AnalyticVolterraCommonBall.timeScale s y).2
  have hg : HasDerivAt (fun zeta : ℂ => U (y.1, zeta)) d
      (AnalyticVolterraCommonBall.timeScale s y).2 := hslice.differentiableAt.hasDerivAt
  have hline := AnalyticLinearODE.hasDerivAt_real_complex_line
    (fun zeta : ℂ => U (y.1, zeta)) y.2 (s : ℝ) d hg
  have hpath := path_hasDerivWithinAt A x₀ y (Y y) (R y)
    (hequation y hy) (hactual y hy) s
  have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      U (y.1, (t : ℂ) * y.2) = Y y (projIcc (0 : ℝ) 1 zero_le_one t) := by
    rw [projIcc_of_mem zero_le_one ht]
    exact (hscale y hy ⟨t, ht⟩).symm
  have hwithin := hpath.congr_of_mem heq s.property
  rw [hactual y hy s, hscale y hy s] at hwithin
  have hdirectional : y.2 • d =
      y.2 • A (y.1, U (AnalyticVolterraCommonBall.timeScale s y)) :=
    UniqueDiffWithinAt.eq_deriv (Icc (0 : ℝ) 1)
      (uniqueDiffOn_Icc_zero_one (s : ℝ) s.property)
      hline.hasDerivWithinAt hwithin
  have hd : d = A (y.1, U (AnalyticVolterraCommonBall.timeScale s y)) := by
    have hi := congrArg (fun u : F => y.2⁻¹ • u) hdirectional
    simpa only [smul_smul, inv_mul_cancel₀ hw, one_smul] using hi
  exact hg.congr_deriv hd

/-- An actual joint analytic initialized autonomous complex ODE on one common
ball, with the original fixed state-ball control and zero time included. -/
theorem exists_analytic_initialized_solution (A : E × F → F) (q₀ : E) (x₀ : F)
    (hA : AnalyticAt ℂ A (q₀, x₀)) :
    ∃ (Y : E × ℂ → Path F) (U : E × ℂ → F) (r rho : ℝ), 0 < r ∧ 0 < rho ∧
      AnalyticOnNhd ℂ Y (Metric.ball (q₀, 0) r) ∧
      AnalyticOnNhd ℂ U (Metric.ball (q₀, 0) r) ∧
      ∀ y ∈ Metric.ball (q₀, 0) r,
        Y y ∈ Metric.ball (ContinuousMap.const Segment x₀) rho ∧
        Equation A x₀ y (Y y) ∧
        (∀ s : Segment, Y y s = U (AnalyticVolterraCommonBall.timeScale s y)) ∧
        U (y.1, 0) = x₀ ∧
        HasDerivAt (fun zeta : ℂ => U (y.1, zeta)) (A (y.1, U y)) y.2 ∧
        ∀ f ∈ Metric.ball (ContinuousMap.const Segment x₀) rho,
          Equation A x₀ y f → f = Y y := by
  obtain ⟨Y, U, r₀, rho, hr₀, hrho, hY, hU, hprop⟩ :=
    exists_actual_common_ball A q₀ x₀ hA
  have hbase : (q₀, (0 : ℂ)) ∈ Metric.ball (q₀, 0) r₀ := Metric.mem_ball_self hr₀
  have hYb : Y (q₀, 0) = ContinuousMap.const Segment x₀ := by
    ext s
    simpa only [zero_smul, add_zero, ContinuousMap.const_apply] using
      (hprop (q₀, 0) hbase).2.1 s
  obtain ⟨N, rhoN, hrhoN, _hN, hNactual⟩ :=
    AnalyticPathComposition.exists_path_composition_common_ball A q₀ x₀ hA
  let R : E × ℂ → Path F := fun y => N (y.1, Y y)
  have hstate : AnalyticAt ℂ (fun y : E × ℂ => (y.1, Y y)) (q₀, 0) :=
    analyticAt_fst.prod (hY (q₀, 0) hbase)
  have hdomain : ∀ᶠ y in 𝓝 (q₀, (0 : ℂ)),
      (y.1, Y y) ∈ Metric.ball (q₀, ContinuousMap.const Segment x₀) rhoN := by
    have ht := hstate.continuousAt.tendsto
    rw [hYb] at ht
    exact ht.eventually (Metric.ball_mem_nhds _ hrhoN)
  have hgood : ∀ᶠ y in 𝓝 (q₀, (0 : ℂ)),
      y ∈ Metric.ball (q₀, 0) r₀ ∧
        (y.1, Y y) ∈ Metric.ball (q₀, ContinuousMap.const Segment x₀) rhoN := by
    filter_upwards [Metric.ball_mem_nhds (q₀, (0 : ℂ)) hr₀, hdomain] with y hy hd
    exact ⟨hy, hd⟩
  obtain ⟨r, hr, he⟩ := Metric.eventually_nhds_iff.mp hgood
  have hU' : AnalyticOnNhd ℂ U (Metric.ball (q₀, 0) r) := fun y hy => hU y (he hy).1
  have hequation : ∀ y ∈ Metric.ball (q₀, 0) r, Equation A x₀ y (Y y) :=
    fun y hy => (hprop y (he hy).1).2.1
  have hactual : ∀ y ∈ Metric.ball (q₀, 0) r, ∀ s : Segment,
      R y s = A (y.1, Y y s) := fun y hy s => hNactual (y.1, Y y) (he hy).2 s
  have hscale : ∀ y ∈ Metric.ball (q₀, 0) r, ∀ s : Segment,
      Y y s = U (AnalyticVolterraCommonBall.timeScale s y) :=
    fun y hy => (hprop y (he hy).1).2.2.1
  have hode : ∀ y ∈ Metric.ball (q₀, 0) r,
      HasDerivAt (fun zeta : ℂ => U (y.1, zeta)) (A (y.1, U y)) y.2 := by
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
        have hh := congrArg Complex.re hw0
        change r / 2 = 0 at hh
        exact (ne_of_gt hhalf) hh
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
      have hzero : AnalyticVolterraCommonBall.timeScale zeroSegment (y.1, w) = y := by
        apply Prod.ext
        · rfl
        · change (0 : ℂ) * w = y.2
          rw [zero_mul, hz]
      have hd := hasDerivAt_timeScale_of_ne_zero A x₀ Y R U q₀ r hU'
        hequation hactual hscale (y.1, w) hyw zeroSegment hw
      rw [hzero] at hd
      exact hd
    · let oneSegment : Segment := ⟨1, zero_le_one, le_rfl⟩
      have hone : AnalyticVolterraCommonBall.timeScale oneSegment y = y := by
        apply Prod.ext
        · rfl
        · change (1 : ℂ) * y.2 = y.2
          exact one_mul _
      have hd := hasDerivAt_timeScale_of_ne_zero A x₀ Y R U q₀ r hU'
        hequation hactual hscale y hy oneSegment hz
      rw [hone] at hd
      exact hd
  refine ⟨Y, U, r, rho, hr, hrho, fun y hy => hY y (he hy).1, hU', ?_⟩
  intro y hy
  have hp := hprop y (he hy).1
  exact ⟨hp.1, hequation y hy, hscale y hy, hp.2.2.2.1, hode y hy, hp.2.2.2.2⟩

end ProjectiveTwistorEinsteinGerms.AnalyticNonlinearODE
