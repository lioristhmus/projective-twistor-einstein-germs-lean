module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_interval_integral_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_fderiv_cauchy_bound
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Uniform continuity in the second variable, uniformly in the first, on a compact product. -/
theorem S_holo_interval_integral_fderiv_v1.unif {E : Type} [NormedAddCommGroup E]
    (f : E → ℝ → ℂ) (K : Set E) (S : Set ℝ)
    (hKc : IsCompact (K ×ˢ S)) (hcK : ContinuousOn (fun p : E × ℝ => f p.1 p.2) (K ×ˢ S)) :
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

/-- The partial derivative at `x0` depends continuously on the second variable. -/
theorem S_holo_interval_integral_fderiv_v1.cont (hc : T_holo_fderiv_cauchy_bound)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ → ℂ) (x0 : E) (r : ℝ)
    (hr : 0 < r) (S : Set ℝ)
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
theorem S_holo_interval_integral_fderiv_v1.bound (hc : T_holo_fderiv_cauchy_bound)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ → ℂ) (x0 : E) (r M : ℝ)
    (hr : 0 < r) (S : Set ℝ)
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

theorem S_holo_interval_integral_fderiv_v1 (h₁ : T_holo_fderiv_cauchy_bound) :
    T_holo_interval_integral_fderiv := by
  unfold T_holo_interval_integral_fderiv
  intro E _ _ _ U Φ a b hU hab hcont hdiff
  have : ProperSpace E := FiniteDimensional.proper_rclike ℂ E
  have hIoc : ∀ θ ∈ Set.uIoc a b, θ ∈ Set.Icc a b := fun θ hθ =>
    Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le hab] at hθ)
  have hint : ∀ x ∈ U, IntervalIntegrable (Φ x) MeasureTheory.volume a b := fun x hx =>
    ContinuousOn.intervalIntegrable_of_Icc hab
      (hcont.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => ⟨hx, hs⟩)
  have main : ∀ x0 ∈ U, HasFDerivAt (fun x => ∫ s in a..b, Φ x s)
      (∫ s in a..b, fderiv ℂ (fun y => Φ y s) x0) x0 ∧
      IntervalIntegrable (fun s => fderiv ℂ (fun y => Φ y s) x0) MeasureTheory.volume a b := by
    intro x0 hx0
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x0 hx0
    obtain ⟨r, hr, hr3⟩ : ∃ r : ℝ, 0 < r ∧ 3 * r = ε := ⟨ε / 3, by linarith, by ring⟩
    have hK : Metric.closedBall x0 (2 * r) ⊆ U :=
      (Metric.closedBall_subset_ball (by linarith)).trans hεU
    have hsmall : Metric.ball x0 r ⊆ Metric.closedBall x0 (2 * r) :=
      (Metric.ball_subset_ball (by linarith)).trans Metric.ball_subset_closedBall
    have hKc : IsCompact (Metric.closedBall x0 (2 * r) ×ˢ Set.Icc a b) :=
      (isCompact_closedBall x0 (2 * r)).prod isCompact_Icc
    have hcK := hcont.mono (Set.prod_mono hK (subset_refl (Set.Icc a b)))
    obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hcK
    have huc := S_holo_interval_integral_fderiv_v1.unif Φ _ _ hKc hcK
    have hDc := S_holo_interval_integral_fderiv_v1.cont h₁ Φ x0 r hr _
      (fun w hw => (hdiff w hw).mono (hsmall.trans hK)) (fun η hη => by
        obtain ⟨δ, hδ, h⟩ := huc η hη
        exact ⟨δ, hδ, fun w hw w' hw' hww y hy => h w hw w' hw' hww y (hsmall hy)⟩)
    have hDb := S_holo_interval_integral_fderiv_v1.bound h₁ Φ x0 r M hr _
      (fun w hw => (hdiff w hw).mono hK) hM
    have hDi : IntervalIntegrable (fun s => fderiv ℂ (fun y => Φ y s) x0)
        MeasureTheory.volume a b :=
      ContinuousOn.intervalIntegrable_of_Icc hab hDc
    have H := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := MeasureTheory.volume) (a := a) (b := b)
      (F := Φ) (F' := fun x s => fderiv ℂ (fun y => Φ y s) x)
      (bound := fun _ => M / r) (Metric.ball_mem_nhds x0 hr)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds x0 hr) fun x hx =>
        (hint x (hsmall.trans hK hx)).aestronglyMeasurable_restrict_uIoc)
      (hint x0 hx0) hDi.aestronglyMeasurable_restrict_uIoc
      (Filter.Eventually.of_forall fun θ hθ x hx => hDb θ (hIoc θ hθ) x hx)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun θ hθ x hx =>
        ((hdiff θ (hIoc θ hθ)).differentiableAt
          (hU.mem_nhds (hsmall.trans hK hx))).hasFDerivAt)
    exact ⟨H, hDi⟩
  refine ⟨fun x hx => (main x hx).1.differentiableAt.differentiableWithinAt,
    fun x hx v => ?_⟩
  rw [(main x hx).1.fderiv]
  exact ContinuousLinearMap.intervalIntegral_apply (main x hx).2 v

end ProjectiveTwistorEinsteinGerms.Cards
