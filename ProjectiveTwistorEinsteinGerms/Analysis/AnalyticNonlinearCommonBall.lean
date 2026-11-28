module

public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticNonlinearVolterraUniqueness
public import ProjectiveTwistorEinsteinGerms.Analysis.VolterraPathReparameterization
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticVolterraCommonBall

/-!
# Actual nonlinear path reparameterization on a common ball

Rescaling the original real segment contracts the original state sup norm.
The ordinary integral substitution includes scale zero. Both paths solve
the actual autonomous integral equation and lie in the same fixed state
ball, so the existing local inverse uniqueness identifies them. Endpoint
evaluation is jointly analytic. No reparameterization field is assumed.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.AnalyticNonlinearCommonBall

open AnalyticRadialLift AnalyticNonlinearVolterra AnalyticNonlinearVolterraUniqueness
open VolterraPathReparameterization Set
open scoped Topology Interval

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [SMulCommClass ℝ ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]

omit [NormedSpace ℝ F] [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
theorem norm_rescale_sub_const_le (f : Path F) (x₀ : F) (s : Segment) :
    ‖f.comp (rescale s) - ContinuousMap.const Segment x₀‖ ≤
      ‖f - ContinuousMap.const Segment x₀‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg (f - ContinuousMap.const Segment x₀))).mpr
  intro t
  change ‖f (rescale s t) - x₀‖ ≤ ‖f - ContinuousMap.const Segment x₀‖
  exact (f - ContinuousMap.const Segment x₀).norm_coe_le_norm (rescale s t)

omit [NormedSpace ℝ F] [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
theorem rescale_mem_state_ball (f : Path F) (x₀ : F) (rho : ℝ)
    (hf : f ∈ Metric.ball (ContinuousMap.const Segment x₀) rho) (s : Segment) :
    f.comp (rescale s) ∈ Metric.ball (ContinuousMap.const Segment x₀) rho := by
  rw [Metric.mem_ball, dist_eq_norm] at hf ⊢
  exact (norm_rescale_sub_const_le f x₀ s).trans_lt hf

omit [NormedSpace ℂ E] [CompleteSpace E] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [SMulCommClass ℝ ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
/-- Both sides use the same actual composition ball. -/
theorem actual_composition_rescale (N : E × Path F → Path F) (A : E × F → F)
    (q₀ : E) (x₀ : F) (rho : ℝ)
    (hactual : ∀ y ∈ Metric.ball (q₀, ContinuousMap.const Segment x₀) rho,
      ∀ t : Segment, N y t = A (y.1, y.2 t))
    (q : E) (hq : q ∈ Metric.ball q₀ rho) (f : Path F)
    (hf : f ∈ Metric.ball (ContinuousMap.const Segment x₀) rho) (s : Segment) :
    N (q, f.comp (rescale s)) = (N (q, f)).comp (rescale s) := by
  have hpair (g : Path F) (hg : g ∈ Metric.ball (ContinuousMap.const Segment x₀) rho) :
      (q, g) ∈ Metric.ball (q₀, ContinuousMap.const Segment x₀) rho := by
    rw [Metric.mem_ball, dist_eq_norm]
    change max ‖q - q₀‖ ‖g - ContinuousMap.const Segment x₀‖ < rho
    exact max_lt_iff.mpr ⟨by simpa only [Metric.mem_ball, dist_eq_norm] using hq,
      by simpa only [Metric.mem_ball, dist_eq_norm] using hg⟩
  ext t
  rw [hactual (q, f.comp (rescale s))
    (hpair _ (rescale_mem_state_ball f x₀ rho hf s)) t]
  change A (q, f (rescale s t)) = N (q, f) (rescale s t)
  exact (hactual (q, f) (hpair f hf) (rescale s t)).symm

omit [SMulCommClass ℝ ℂ F] [CompleteSpace F] in
/-- Ordinary interval substitution, including scale zero. -/
theorem integral_rescale (H : ℝ → F) (s t : Segment) :
    ((s : ℝ) : ℂ) • (∫ u in (0 : ℝ)..(t : ℝ), H ((s : ℝ) * u)) =
      ∫ u in (0 : ℝ)..((s : ℝ) * (t : ℝ)), H u := by
  have hreal (v : F) : ((s : ℝ) : ℂ) • v = (s : ℝ) • v :=
    IsScalarTower.algebraMap_smul ℂ (s : ℝ) v
  rw [hreal]
  simpa only [mul_zero] using
    intervalIntegral.smul_integral_comp_mul_left H (s : ℝ) (a := 0) (b := (t : ℝ))

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [SMulCommClass ℝ ℂ F] [CompleteSpace F] in
theorem equation_rescale (A : E × F → F) (x₀ : F) (y : E × ℂ) (f : Path F)
    (hf : Equation A x₀ y f) (s : Segment) :
    Equation A x₀ (AnalyticVolterraCommonBall.timeScale s y) (f.comp (rescale s)) := by
  intro t
  let H : ℝ → F := fun u => A (y.1, f (projIcc (0 : ℝ) 1 zero_le_one u))
  have hint : (∫ u in (0 : ℝ)..(t : ℝ),
      A (y.1, f (rescale s (projIcc (0 : ℝ) 1 zero_le_one u)))) =
      ∫ u in (0 : ℝ)..(t : ℝ), H ((s : ℝ) * u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hut : u ∈ Icc (0 : ℝ) (t : ℝ) := by
      simpa only [uIcc_of_le t.property.1] using hu
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hut.1, hut.2.trans t.property.2⟩
    dsimp only [H]
    rw [projIcc_rescale_of_mem s u hu']
  change f (rescale s t) = x₀ + (((s : ℝ) : ℂ) * y.2) •
    (∫ u in (0 : ℝ)..(t : ℝ),
      A (y.1, f (rescale s (projIcc (0 : ℝ) 1 zero_le_one u))))
  rw [hint]
  calc
    f (rescale s t) = x₀ + y.2 •
        (∫ u in (0 : ℝ)..((s : ℝ) * (t : ℝ)), H u) := hf (rescale s t)
    _ = x₀ + y.2 • (((s : ℝ) : ℂ) •
        (∫ u in (0 : ℝ)..(t : ℝ), H ((s : ℝ) * u))) := by
      rw [integral_rescale H s t]
    _ = _ := by rw [smul_smul, mul_comm y.2 ((s : ℝ) : ℂ)]

/-- The actual constructed nonlinear path is the radial path of its jointly
analytic endpoint, on one parameter ball and one fixed state ball. -/
theorem exists_actual_common_ball (A : E × F → F) (q₀ : E) (x₀ : F)
    (hA : AnalyticAt ℂ A (q₀, x₀)) :
    ∃ (Y : E × ℂ → Path F) (U : E × ℂ → F) (r rho : ℝ), 0 < r ∧ 0 < rho ∧
      AnalyticOnNhd ℂ Y (Metric.ball (q₀, 0) r) ∧
      AnalyticOnNhd ℂ U (Metric.ball (q₀, 0) r) ∧
      ∀ y ∈ Metric.ball (q₀, 0) r,
        Y y ∈ Metric.ball (ContinuousMap.const Segment x₀) rho ∧
        Equation A x₀ y (Y y) ∧
        (∀ s : Segment, Y y s = U (AnalyticVolterraCommonBall.timeScale s y)) ∧
        U (y.1, 0) = x₀ ∧
        ∀ f ∈ Metric.ball (ContinuousMap.const Segment x₀) rho,
          Equation A x₀ y f → f = Y y := by
  obtain ⟨Y, r, rho, hr, hrho, hY, hprop⟩ :=
    exists_actual_nonlinear_path_with_local_uniqueness A q₀ x₀ hA
  let oneSegment : Segment := ⟨1, zero_le_one, le_rfl⟩
  let zeroSegment : Segment := ⟨0, le_rfl, zero_le_one⟩
  let U : E × ℂ → F := fun y => Y y oneSegment
  have hU : AnalyticOnNhd ℂ U (Metric.ball (q₀, 0) r) := by
    intro y hy
    exact ((ContinuousMap.evalCLM ℂ oneSegment).analyticAt (Y y)).comp (hY y hy)
  have hscale : ∀ y ∈ Metric.ball (q₀, 0) r, ∀ s : Segment,
      Y y s = U (AnalyticVolterraCommonBall.timeScale s y) := by
    intro y hy s
    have hys := AnalyticVolterraCommonBall.timeScale_mem_ball q₀ y hy s
    have hp := hprop y hy
    have hps := hprop (AnalyticVolterraCommonBall.timeScale s y) hys
    have hc := rescale_mem_state_ball (Y y) x₀ rho hp.1 s
    have he := equation_rescale A x₀ y (Y y) hp.2.2.1 s
    have hsame : (Y y).comp (rescale s) = Y (AnalyticVolterraCommonBall.timeScale s y) :=
      hps.2.2.2 ((Y y).comp (rescale s)) hc he
    have hsone : rescale s oneSegment = s := by
      apply Subtype.ext
      change (s : ℝ) * 1 = (s : ℝ)
      exact mul_one _
    change Y y s = Y (AnalyticVolterraCommonBall.timeScale s y) oneSegment
    simpa only [ContinuousMap.comp_apply, hsone] using
      congrArg (fun f : Path F => f oneSegment) hsame
  refine ⟨Y, U, r, rho, hr, hrho, hY, hU, ?_⟩
  intro y hy
  have hp := hprop y hy
  have hz : AnalyticVolterraCommonBall.timeScale zeroSegment y = (y.1, 0) := by
    apply Prod.ext
    · rfl
    · change (0 : ℂ) * y.2 = 0
      exact zero_mul _
  have hinit : U (y.1, 0) = x₀ := by
    have he := hscale y hy zeroSegment
    rw [hz] at he
    exact he.symm.trans hp.2.1
  exact ⟨hp.1, hp.2.2.1, hscale y hy, hinit, hp.2.2.2⟩

end ProjectiveTwistorEinsteinGerms.AnalyticNonlinearCommonBall
