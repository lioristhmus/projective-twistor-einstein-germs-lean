module

public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticNonlinearVolterra

/-!
# Fixed-neighborhood uniqueness for the actual nonlinear Volterra path

The source of the actual analytic inverse supplies one fixed parameter and
state neighborhood where the parameter-preserving block map is injective.
The constructed path stays in that state ball on a common parameter ball.
The genuine composition lift then transfers uniqueness to the actual
integral equation. No global uniqueness or ODE derivative is asserted.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.AnalyticNonlinearVolterraUniqueness

open AnalyticRadialLift AnalyticNonlinearVolterra
open scoped Topology Interval
open Filter

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [SMulCommClass ℝ ℂ F] [CompleteSpace F]

def Equation (A : E × F → F) (x₀ : F) (y : E × ℂ) (f : Path F) : Prop :=
  ∀ s : Segment, f s = x₀ + y.2 • (∫ t in (0 : ℝ)..(s : ℝ),
    A (y.1, f (Set.projIcc (0 : ℝ) 1 zero_le_one t)))

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [SMulCommClass ℝ ℂ F] [CompleteSpace F] in
theorem equation_initial {A : E × F → F} {x₀ : F} {y : E × ℂ} {f : Path F}
    (h : Equation A x₀ y f) : f ⟨0, le_rfl, zero_le_one⟩ = x₀ := by
  simpa only [intervalIntegral.integral_same, smul_zero, add_zero] using
    h ⟨0, le_rfl, zero_le_one⟩

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] in
theorem residual_zero_iff_equation (N : E × Path F → Path F) (A : E × F → F)
    (x₀ : F) (y : E × ℂ) (f : Path F)
    (hactual : ∀ s : Segment, N (y.1, f) s = A (y.1, f s)) :
    residual N x₀ (y, f) = 0 ↔ Equation A x₀ y f := by
  constructor
  · intro hz
    have he : f - ContinuousMap.const Segment x₀ =
        y.2 • VolterraPrimitive.primitiveCLM (N (y.1, f)) := sub_eq_zero.mp hz
    have hp : f = ContinuousMap.const Segment x₀ +
        y.2 • VolterraPrimitive.primitiveCLM (N (y.1, f)) :=
      (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)
    intro s
    have hs := congrArg (fun g : Path F => g s) hp
    simpa only [ContinuousMap.add_apply, ContinuousMap.const_apply, ContinuousMap.smul_apply,
      VolterraPrimitive.primitiveCLM_apply, VolterraPrimitive.primitive_apply, hactual] using hs
  · intro he
    apply ContinuousMap.ext
    intro s
    change f s - x₀ - y.2 • (VolterraPrimitive.primitiveCLM (N (y.1, f)) s) = 0
    rw [VolterraPrimitive.primitiveCLM_apply, VolterraPrimitive.primitive_apply]
    simp only [hactual]
    rw [he s]
    abel

/-- One fixed parameter/state ball contained in the source of the actual inverse. -/
theorem exists_residual_uniqueness_ball (N : E × Path F → Path F) (q₀ : E) (x₀ : F)
    (hN : AnalyticAt ℂ N (q₀, ContinuousMap.const Segment x₀)) :
    ∃ rho : ℝ, 0 < rho ∧
      ∀ y ∈ Metric.ball (q₀, 0) rho, ∀ f ∈ Metric.ball (ContinuousMap.const Segment x₀) rho,
        ∀ g ∈ Metric.ball (ContinuousMap.const Segment x₀) rho,
          residual N x₀ (y, f) = 0 → residual N x₀ (y, g) = 0 → f = g := by
  let b : (E × ℂ) × Path F := ((q₀, 0), ContinuousMap.const Segment x₀)
  let G := blockMap N x₀
  let i := shear (E := E) (VolterraPrimitive.primitiveCLM
    (N (q₀, ContinuousMap.const Segment x₀)))
  have hd : HasStrictFDerivAt G (i : _ →L[ℂ] _) b := blockMap_hasStrictFDerivAt N q₀ x₀ hN
  let e := hd.toOpenPartialHomeomorph G
  have hs : b ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  obtain ⟨rho, hrho, hball⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds hs)
  refine ⟨rho, hrho, ?_⟩
  intro y hy f hf g hg hfr hgr
  have hsource (k : Path F) (hk : k ∈ Metric.ball (ContinuousMap.const Segment x₀) rho) :
      (y, k) ∈ e.source := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    change max ‖y - (q₀, 0)‖ ‖k - ContinuousMap.const Segment x₀‖ < rho
    exact max_lt_iff.mpr ⟨by simpa only [Metric.mem_ball, dist_eq_norm] using hy,
      by simpa only [Metric.mem_ball, dist_eq_norm] using hk⟩
  have heq : e (y, f) = e (y, g) := by
    apply Prod.ext
    · rfl
    · exact hfr.trans hgr.symm
  have hp : (y, f) = (y, g) := e.injOn (hsource f hf) (hsource g hg) heq
  exact congrArg Prod.snd hp

/-- The inverse-constructed path lies in a fixed state ball and is the unique
zero of the actual residual there, on a common parameter-time neighborhood. -/
theorem exists_analytic_residual_solution_with_local_uniqueness
    (N : E × Path F → Path F) (q₀ : E) (x₀ : F)
    (hN : AnalyticAt ℂ N (q₀, ContinuousMap.const Segment x₀)) :
    ∃ (Y : E × ℂ → Path F) (r rho : ℝ), 0 < r ∧ 0 < rho ∧
      AnalyticOnNhd ℂ Y (Metric.ball (q₀, 0) r) ∧
      Y (q₀, 0) = ContinuousMap.const Segment x₀ ∧
      ∀ y ∈ Metric.ball (q₀, 0) r,
        Y y ∈ Metric.ball (ContinuousMap.const Segment x₀) rho ∧
        residual N x₀ (y, Y y) = 0 ∧
        ∀ f ∈ Metric.ball (ContinuousMap.const Segment x₀) rho,
          residual N x₀ (y, f) = 0 → f = Y y := by
  obtain ⟨rho, hrho, huniq⟩ := exists_residual_uniqueness_ball N q₀ x₀ hN
  obtain ⟨Y, hY, hYb, hzero⟩ := exists_analytic_residual_solution N q₀ x₀ hN
  have hclose : ∀ᶠ y in 𝓝 (q₀, (0 : ℂ)),
      Y y ∈ Metric.ball (ContinuousMap.const Segment x₀) rho := by
    have ht := hY.continuousAt.tendsto
    rw [hYb] at ht
    exact ht.eventually (Metric.ball_mem_nhds _ hrho)
  have hgood : ∀ᶠ y in 𝓝 (q₀, (0 : ℂ)),
      AnalyticAt ℂ Y y ∧ y ∈ Metric.ball (q₀, 0) rho ∧
        Y y ∈ Metric.ball (ContinuousMap.const Segment x₀) rho ∧
        residual N x₀ (y, Y y) = 0 := by
    filter_upwards [hY.eventually_analyticAt, Metric.ball_mem_nhds (q₀, (0 : ℂ)) hrho,
      hclose, hzero] with y ha hy hc hz
    exact ⟨ha, hy, hc, hz⟩
  obtain ⟨r, hr, he⟩ := Metric.eventually_nhds_iff.mp hgood
  refine ⟨Y, r, rho, hr, hrho, fun y hy => (he hy).1, hYb, ?_⟩
  intro y hy
  have hg := he hy
  refine ⟨hg.2.2.1, hg.2.2.2, ?_⟩
  intro f hf hfr
  exact huniq y hg.2.1 f hf (Y y) hg.2.2.1 hfr hg.2.2.2

/-- Genuine pointwise composition transfers fixed-neighborhood uniqueness to
the actual autonomous nonlinear Volterra equation. -/
theorem exists_actual_nonlinear_path_with_local_uniqueness (A : E × F → F)
    (q₀ : E) (x₀ : F) (hA : AnalyticAt ℂ A (q₀, x₀)) :
    ∃ (Y : E × ℂ → Path F) (r rho : ℝ), 0 < r ∧ 0 < rho ∧
      AnalyticOnNhd ℂ Y (Metric.ball (q₀, 0) r) ∧
      ∀ y ∈ Metric.ball (q₀, 0) r,
        Y y ∈ Metric.ball (ContinuousMap.const Segment x₀) rho ∧
        Y y ⟨0, le_rfl, zero_le_one⟩ = x₀ ∧ Equation A x₀ y (Y y) ∧
        ∀ f ∈ Metric.ball (ContinuousMap.const Segment x₀) rho,
          Equation A x₀ y f → f = Y y := by
  obtain ⟨N, rhoN, hrhoN, hN, hactual⟩ :=
    AnalyticPathComposition.exists_path_composition_common_ball A q₀ x₀ hA
  obtain ⟨Y, rU, rhoU, hrU, hrhoU, hY, hYb, hprop⟩ :=
    exists_analytic_residual_solution_with_local_uniqueness N q₀ x₀ hN
  let rho := min rhoU rhoN
  have hrho : 0 < rho := lt_min hrhoU hrhoN
  have hYbase : AnalyticAt ℂ Y (q₀, 0) := hY _ (Metric.mem_ball_self hrU)
  have hclose : ∀ᶠ y in 𝓝 (q₀, (0 : ℂ)),
      Y y ∈ Metric.ball (ContinuousMap.const Segment x₀) rho := by
    have ht := hYbase.continuousAt.tendsto
    rw [hYb] at ht
    exact ht.eventually (Metric.ball_mem_nhds _ hrho)
  have hgood : ∀ᶠ y in 𝓝 (q₀, (0 : ℂ)),
      y ∈ Metric.ball (q₀, 0) rU ∧ y ∈ Metric.ball (q₀, 0) rho ∧
        Y y ∈ Metric.ball (ContinuousMap.const Segment x₀) rho := by
    filter_upwards [Metric.ball_mem_nhds (q₀, (0 : ℂ)) hrU,
      Metric.ball_mem_nhds (q₀, (0 : ℂ)) hrho, hclose] with y hu hy hc
    exact ⟨hu, hy, hc⟩
  obtain ⟨r, hr, he⟩ := Metric.eventually_nhds_iff.mp hgood
  have hNdomain (y : E × ℂ) (hy : y ∈ Metric.ball (q₀, 0) rho)
      (f : Path F) (hf : f ∈ Metric.ball (ContinuousMap.const Segment x₀) rho) :
      (y.1, f) ∈ Metric.ball (q₀, ContinuousMap.const Segment x₀) rhoN := by
    have hyNorm : ‖y - (q₀, 0)‖ < rho := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hy
    have hq : ‖y.1 - q₀‖ < rhoN :=
      (norm_fst_le (y - (q₀, 0))).trans_lt (hyNorm.trans_le (min_le_right rhoU rhoN))
    have hfNorm : ‖f - ContinuousMap.const Segment x₀‖ < rho := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hf
    rw [Metric.mem_ball, dist_eq_norm]
    change max ‖y.1 - q₀‖ ‖f - ContinuousMap.const Segment x₀‖ < rhoN
    exact max_lt_iff.mpr ⟨hq, hfNorm.trans_le (min_le_right rhoU rhoN)⟩
  refine ⟨Y, r, rho, hr, hrho, fun y hy => hY y (he hy).1, ?_⟩
  intro y hy
  have hu := (he hy).1
  have hyrho := (he hy).2.1
  have hYclose := (he hy).2.2
  have hp := hprop y hu
  have hYequation : Equation A x₀ y (Y y) :=
    (residual_zero_iff_equation N A x₀ y (Y y)
      (hactual (y.1, Y y) (hNdomain y hyrho (Y y) hYclose))).mp hp.2.1
  refine ⟨hYclose, equation_initial hYequation, hYequation, ?_⟩
  intro f hf heq
  have hfU : f ∈ Metric.ball (ContinuousMap.const Segment x₀) rhoU :=
    Metric.ball_subset_ball (min_le_left rhoU rhoN) hf
  have hfr : residual N x₀ (y, f) = 0 :=
    (residual_zero_iff_equation N A x₀ y f
      (hactual (y.1, f) (hNdomain y hyrho f hf))).mpr heq
  exact hp.2.2 f hfU hfr

end ProjectiveTwistorEinsteinGerms.AnalyticNonlinearVolterraUniqueness
