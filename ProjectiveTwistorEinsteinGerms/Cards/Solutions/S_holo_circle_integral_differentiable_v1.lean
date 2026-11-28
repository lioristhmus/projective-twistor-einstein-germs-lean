module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_circle_integral_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_fderiv_cauchy_bound
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Uniform continuity in the second variable, uniformly in the first, on a compact product. -/
theorem S_holo_circle_integral_differentiable_v1.unif {E : Type} [NormedAddCommGroup E]
    (f : E → ℂ → ℂ) (K : Set E) (S : Set ℂ)
    (hKc : IsCompact (K ×ˢ S)) (hcK : ContinuousOn (fun p : E × ℂ => f p.1 p.2) (K ×ˢ S)) :
    ∀ η > 0, ∃ δ > 0, ∀ w ∈ S, ∀ w' ∈ S, dist w w' < δ → ∀ y ∈ K,
      ‖f y w - f y w'‖ ≤ η := by
  intro η hη
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    (hKc.uniformContinuousOn_of_continuous hcK) η hη
  refine ⟨δ, hδ, fun w hw w' hw' hww y hy => ?_⟩
  have hd : dist (y, w) (y, w') < δ := by
    rw [Prod.dist_eq]
    show max (dist y y) (dist w w') < δ
    rw [dist_self]
    exact max_lt hδ hww
  have := h (y, w) ⟨hy, hw⟩ (y, w') ⟨hy, hw'⟩ hd
  rw [dist_eq_norm] at this
  exact this.le

/-- The partial derivative at `x0` depends continuously on the second variable, by the
Cauchy estimate applied to differences. -/
theorem S_holo_circle_integral_differentiable_v1.cont (hc : T_holo_fderiv_cauchy_bound)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℂ → ℂ) (x0 : E) (r : ℝ)
    (hr : 0 < r) (S : Set ℂ)
    (hd : ∀ w ∈ S, DifferentiableOn ℂ (fun y => f y w) (Metric.ball x0 r))
    (huc : ∀ η > 0, ∃ δ > 0, ∀ w ∈ S, ∀ w' ∈ S, dist w w' < δ →
      ∀ y ∈ Metric.ball x0 r, ‖f y w - f y w'‖ ≤ η) :
    ContinuousOn (fun w => fderiv ℂ (fun y => f y w) x0) S := by
  unfold T_holo_fderiv_cauchy_bound at hc
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  obtain ⟨δ, hδ, hδ'⟩ := huc (ε / 2 * r) (mul_pos (half_pos hε) hr)
  refine ⟨δ, hδ, fun a ha hab => ?_⟩
  have hx0 : Metric.ball x0 r ∈ nhds x0 := Metric.ball_mem_nhds x0 hr
  have hda := (hd a ha).differentiableAt hx0
  have hdb := (hd b hb).differentiableAt hx0
  have key := hc E (fun y => f y a - f y b) x0 r (ε / 2 * r) hr
    ((hd a ha).fun_sub (hd b hb)) (fun y hy => hδ' a ha b hb hab y hy)
  rw [fderiv_fun_sub hda hdb, mul_div_cancel_right₀ _ hr.ne'] at key
  rw [dist_eq_norm]
  linarith

/-- Cauchy bound for the partial derivatives on the ball of radius `r`. -/
theorem S_holo_circle_integral_differentiable_v1.bound (hc : T_holo_fderiv_cauchy_bound)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℂ → ℂ) (x0 : E) (r M : ℝ)
    (hr : 0 < r) (S : Set ℂ)
    (hd : ∀ w ∈ S, DifferentiableOn ℂ (fun y => f y w) (Metric.closedBall x0 (2 * r)))
    (hM : ∀ p ∈ Metric.closedBall x0 (2 * r) ×ˢ S, ‖f p.1 p.2‖ ≤ M) :
    ∀ w ∈ S, ∀ x ∈ Metric.ball x0 r, ‖fderiv ℂ (fun y => f y w) x‖ ≤ M / r := by
  unfold T_holo_fderiv_cauchy_bound at hc
  intro w hw x hx
  have hsub : Metric.ball x r ⊆ Metric.closedBall x0 (2 * r) := by
    refine (Metric.ball_subset_ball' ?_).trans Metric.ball_subset_closedBall
    have := Metric.mem_ball.1 hx
    linarith
  exact hc E (fun y => f y w) x r M hr ((hd w hw).mono hsub)
    (fun y hy => hM (y, w) ⟨hsub hy, hw⟩)

/-- Facts about the circle parametrisation used below. -/
theorem S_holo_circle_integral_differentiable_v1.circ (c : ℂ) (R : ℝ) :
    Continuous (fun θ : ℝ => deriv (circleMap c R) θ) ∧
      ∀ θ : ℝ, ‖deriv (circleMap c R) θ‖ = |R| := by
  refine ⟨((continuous_circleMap 0 R).mul continuous_const).congr
    fun θ => (deriv_circleMap c R θ).symm, fun θ => ?_⟩
  rw [deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one]

theorem S_holo_circle_integral_differentiable_v1 (h₁ : T_holo_fderiv_cauchy_bound) :
    T_holo_circle_integral_differentiable := by
  unfold T_holo_circle_integral_differentiable
  intro E _ _ _ U f c R hU hcont hdiff x0 hx0
  have : ProperSpace E := FiniteDimensional.proper_rclike ℂ E
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x0 hx0
  obtain ⟨r, hr, hr3⟩ : ∃ r : ℝ, 0 < r ∧ 3 * r = ε := ⟨ε / 3, by linarith, by ring⟩
  have hK : Metric.closedBall x0 (2 * r) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hεU
  have hsmall : Metric.ball x0 r ⊆ Metric.closedBall x0 (2 * r) :=
    (Metric.ball_subset_ball (by linarith)).trans Metric.ball_subset_closedBall
  have hKc : IsCompact (Metric.closedBall x0 (2 * r) ×ˢ Metric.sphere c |R|) :=
    (isCompact_closedBall x0 (2 * r)).prod (isCompact_sphere c |R|)
  have hcK := hcont.mono (Set.prod_mono hK (subset_refl (Metric.sphere c |R|)))
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hcK
  have hγ : ∀ θ, circleMap c R θ ∈ Metric.sphere c |R| := circleMap_mem_sphere' c R
  have hfc : ∀ x ∈ U, Continuous fun θ : ℝ => f x (circleMap c R θ) := fun x hx =>
    hcont.comp_continuous (continuous_const.prodMk (continuous_circleMap c R))
      fun θ => ⟨hx, hγ θ⟩
  have huc := S_holo_circle_integral_differentiable_v1.unif f _ _ hKc hcK
  have hDc := (S_holo_circle_integral_differentiable_v1.cont h₁ f x0 r hr _
    (fun w hw => (hdiff w hw).mono (hsmall.trans hK)) (fun η hη => by
      obtain ⟨δ, hδ, h⟩ := huc η hη
      exact ⟨δ, hδ, fun w hw w' hw' hww y hy => h w hw w' hw' hww y (hsmall hy)⟩)
    ).comp_continuous (continuous_circleMap c R) hγ
  have hDb := S_holo_circle_integral_differentiable_v1.bound h₁ f x0 r M hr _
    (fun w hw => (hdiff w hw).mono hK) hM
  obtain ⟨hdc, hnd⟩ := S_holo_circle_integral_differentiable_v1.circ c R
  have H := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := MeasureTheory.volume) (a := 0) (b := 2 * Real.pi)
    (F := fun x θ => deriv (circleMap c R) θ • f x (circleMap c R θ))
    (F' := fun x θ => deriv (circleMap c R) θ • fderiv ℂ (fun y => f y (circleMap c R θ)) x)
    (bound := fun _ => |R| * (M / r)) (Metric.ball_mem_nhds x0 hr)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds x0 hr) fun x hx =>
      (hdc.smul (hfc x (hsmall.trans hK hx))).aestronglyMeasurable)
    ((hdc.smul (hfc x0 hx0)).intervalIntegrable _ _)
    (hdc.smul hDc).aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ _ x hx => by
      rw [norm_smul, hnd θ]
      exact mul_le_mul_of_nonneg_left (hDb _ (hγ θ) x hx) (abs_nonneg R))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ x hx =>
      (((hdiff _ (hγ θ)).differentiableAt
        (hU.mem_nhds (hsmall.trans hK hx))).hasFDerivAt).fun_const_smul _)
  exact H.differentiableAt.differentiableWithinAt

end ProjectiveTwistorEinsteinGerms.Cards
