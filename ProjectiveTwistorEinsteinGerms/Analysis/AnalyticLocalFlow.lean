module

public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticNonlinearODE
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
Actual joint local solutions with variable initial point, obtained from the
existing fixed-state nonlinear ODE by displacement. The variational equation
is derived from the joint ODE and symmetric second Frechet derivatives.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.AnalyticLocalFlow

open Filter Set
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [NormedSpace ℂ E] in
theorem zero_section_mem_ball (q₀ q : E) (r : ℝ) (hq : q ∈ Metric.ball q₀ r) :
    (q, (0 : ℂ)) ∈ Metric.ball (q₀, 0) r := by
  have hq' : ‖q - q₀‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hq
  rw [Metric.mem_ball, dist_eq_norm]
  change max ‖q - q₀‖ ‖(0 : ℂ) - 0‖ < r
  simpa only [sub_self, norm_zero, max_eq_left (norm_nonneg (q - q₀))] using hq'

/-- A genuine jointly analytic family of solutions, with the original state norm. -/
theorem exists_joint_initialized_solution [NormedSpace ℝ E]
    [SMulCommClass ℝ ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] (Z : E → E) (q₀ : E)
    (hZ : AnalyticAt ℂ Z q₀) :
    ∃ (Φ : E × ℂ → E) (r : ℝ), 0 < r ∧
      AnalyticOnNhd ℂ Φ (Metric.ball (q₀, 0) r) ∧
      (∀ q ∈ Metric.ball q₀ r, Φ (q, 0) = q) ∧
      ∀ y ∈ Metric.ball (q₀, 0) r,
        HasDerivAt (fun t : ℂ => Φ (y.1, t)) (Z (Φ y)) y.2 := by
  let A : E × E → E := fun z => Z (z.1 + z.2)
  have hZ' : AnalyticAt ℂ Z (q₀ + 0) := by simpa only [add_zero] using hZ
  have hA : AnalyticAt ℂ A (q₀, (0 : E)) :=
    hZ'.comp (f := fun z : E × E => z.1 + z.2) (x := (q₀, 0))
      (analyticAt_fst.add analyticAt_snd)
  obtain ⟨_Y, U, r, _rho, hr, _hrho, _hY, hU, hData⟩ :=
    AnalyticNonlinearODE.exists_analytic_initialized_solution A q₀ (0 : E) hA
  let Φ : E × ℂ → E := fun y => y.1 + U y
  refine ⟨Φ, r, hr, (fun y hy => analyticAt_fst.add (hU y hy)), ?_, ?_⟩
  · intro q hq
    have hInit := (hData (q, 0) (zero_section_mem_ball q₀ q r hq)).2.2.2.1
    simp only [Φ, hInit, add_zero]
  · intro y hy
    have hODE := (hData y hy).2.2.2.2.1
    simpa only [Φ, A] using hODE.const_add y.1

/-- Restrict the constructed solution to any prescribed open neighborhood. -/
theorem exists_joint_solution_in_open [NormedSpace ℝ E]
    [SMulCommClass ℝ ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] (Z : E → E) (q₀ : E)
    (hZ : AnalyticAt ℂ Z q₀) (V : Set E) (hV : IsOpen V) (hq₀ : q₀ ∈ V) :
    ∃ (Φ : E × ℂ → E) (r : ℝ), 0 < r ∧
      AnalyticOnNhd ℂ Φ (Metric.ball (q₀, 0) r) ∧
      (∀ q ∈ Metric.ball q₀ r, Φ (q, 0) = q) ∧
      ∀ y ∈ Metric.ball (q₀, 0) r,
        Φ y ∈ V ∧ HasDerivAt (fun t : ℂ => Φ (y.1, t)) (Z (Φ y)) y.2 := by
  obtain ⟨Φ, r₀, hr₀, hΦ, hInit, hODE⟩ := exists_joint_initialized_solution Z q₀ hZ
  have hBase : q₀ ∈ Metric.ball q₀ r₀ := Metric.mem_ball_self hr₀
  have hValue : Φ (q₀, 0) = q₀ := hInit q₀ hBase
  have hNear : ∀ᶠ y in 𝓝 (q₀, (0 : ℂ)), Φ y ∈ V :=
    (hΦ (q₀, 0) (zero_section_mem_ball q₀ q₀ r₀ hBase)).continuousAt
      (by rw [hValue]; exact hV.mem_nhds hq₀)
  obtain ⟨s, hs, hImage⟩ := Metric.eventually_nhds_iff.mp hNear
  let r := min r₀ s
  have hr : 0 < r := lt_min hr₀ hs
  refine ⟨Φ, r, hr, (fun y hy => hΦ y (Metric.ball_subset_ball (min_le_left r₀ s) hy)),
    (fun q hq => hInit q (Metric.ball_subset_ball (min_le_left r₀ s) hq)), ?_⟩
  intro y hy
  exact ⟨hImage (Metric.ball_subset_ball (min_le_right r₀ s) hy),
    hODE y (Metric.ball_subset_ball (min_le_left r₀ s) hy)⟩

/-- The actual spatial partial derivative is the full derivative on (u,0). -/
theorem spatial_fderiv_apply (Φ : E × ℂ → E) (y : E × ℂ)
    (hΦ : DifferentiableAt ℂ Φ y) (u : E) :
    fderiv ℂ (fun q => Φ (q, y.2)) y.1 u = fderiv ℂ Φ y (u, 0) := by
  have hSlice := (hasFDerivAt_id (𝕜 := ℂ) y.1).prodMk (hasFDerivAt_const y.2 y.1)
  have hd := (hΦ.hasFDerivAt.comp y.1 hSlice).fderiv
  have hv := congrArg (fun L : E →L[ℂ] E => L u) hd
  simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, _root_.zero_apply] using hv

theorem time_fderiv_eq (Φ : E × ℂ → E) (Z : E → E) (y : E × ℂ)
    (hΦ : DifferentiableAt ℂ Φ y)
    (hODE : HasDerivAt (fun t : ℂ => Φ (y.1, t)) (Z (Φ y)) y.2) :
    fderiv ℂ Φ y (0, (1 : ℂ)) = Z (Φ y) := by
  have hSlice : HasDerivAt (fun t : ℂ => (y.1, t)) ((0 : E), (1 : ℂ)) y.2 := by
    simpa using ((hasDerivAt_const y.2 y.1).hasFDerivAt.prodMk
      (hasDerivAt_id' y.2).hasFDerivAt).hasDerivAt
  exact (hΦ.hasFDerivAt.comp_hasDerivAt y.2 hSlice).unique hODE

/-- Derive the actual variational ODE from the constructed joint ODE. -/
theorem variational_equation [CompleteSpace E] (Φ : E × ℂ → E) (Z : E → E)
    (q₀ : E) (r : ℝ) (hΦ : AnalyticOnNhd ℂ Φ (Metric.ball (q₀, 0) r))
    (hODE : ∀ z ∈ Metric.ball (q₀, 0) r,
      HasDerivAt (fun t : ℂ => Φ (z.1, t)) (Z (Φ z)) z.2)
    (y : E × ℂ) (hy : y ∈ Metric.ball (q₀, 0) r)
    (hZ : DifferentiableAt ℂ Z (Φ y)) (u : E) :
    HasDerivAt (fun t : ℂ => fderiv ℂ Φ (y.1, t) (u, 0))
      (fderiv ℂ Z (Φ y) (fderiv ℂ Φ y (u, 0))) y.2 := by
  have ha := hΦ y hy
  have hD := hΦ.fderiv y hy
  have hEval (a : E × ℂ) :
      HasFDerivAt (fun z => fderiv ℂ Φ z a)
        ((ContinuousLinearMap.apply ℂ E a).comp (fderiv ℂ (fderiv ℂ Φ) y)) y :=
    (ContinuousLinearMap.apply ℂ E a).hasFDerivAt.comp y hD.differentiableAt.hasFDerivAt
  have he : (fun z => fderiv ℂ Φ z (0, (1 : ℂ))) =ᶠ[𝓝 y] (fun z => Z (Φ z)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
    exact time_fderiv_eq Φ Z z (hΦ z hz).differentiableAt (hODE z hz)
  have hd := (he.fderiv (𝕜 := ℂ)).self_of_nhds
  change fderiv ℂ (fun z => fderiv ℂ Φ z (0, (1 : ℂ))) y = fderiv ℂ (Z ∘ Φ) y at hd
  rw [(hEval (0, (1 : ℂ))).fderiv, (hZ.hasFDerivAt.comp y ha.differentiableAt.hasFDerivAt).fderiv] at hd
  have hv := congrArg (fun L : (E × ℂ) →L[ℂ] E => L (u, 0)) hd
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at hv
  have hc : ContDiffAt ℂ ω Φ y := ha.contDiffAt
  have hSymm := hc.isSymmSndFDerivAt le_top
  have hSlice : HasDerivAt (fun t : ℂ => (y.1, t)) ((0 : E), (1 : ℂ)) y.2 := by
    simpa using ((hasDerivAt_const y.2 y.1).hasFDerivAt.prodMk
      (hasDerivAt_id' y.2).hasFDerivAt).hasDerivAt
  have hTime := (hEval (u, 0)).comp_hasDerivAt y.2 hSlice
  have hSlope : fderiv ℂ (fderiv ℂ Φ) y (0, (1 : ℂ)) (u, 0) =
      fderiv ℂ Z (Φ y) (fderiv ℂ Φ y (u, 0)) :=
    (hSymm.eq (0, (1 : ℂ)) (u, 0)).trans hv
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, hSlope] using hTime

theorem spatial_initial_derivative (Φ : E × ℂ → E) (q₀ : E) (r : ℝ)
    (hInit : ∀ q ∈ Metric.ball q₀ r, Φ (q, 0) = q)
    (q : E) (hq : q ∈ Metric.ball q₀ r) :
    fderiv ℂ (fun p => Φ (p, 0)) q = ContinuousLinearMap.id ℂ E := by
  have he : (fun p => Φ (p, 0)) =ᶠ[𝓝 q] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hq] with p hp
    exact hInit p hp
  simpa only [fderiv_id] using (he.fderiv (𝕜 := ℂ)).self_of_nhds

end ProjectiveTwistorEinsteinGerms.AnalyticLocalFlow
