module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_fderiv_cauchy_bound
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_holo_series_fderiv_v1 (h₁ : T_holo_fderiv_cauchy_bound) : T_holo_series_fderiv := by
  have hc := h₁
  unfold T_holo_fderiv_cauchy_bound at hc
  unfold T_holo_series_fderiv
  intro E _ _ ι U f hU hf hloc
  have key : ∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ Metric.ball x ε ⊆ U ∧ ∃ u : ι → ℝ, Summable u ∧
      (∀ i, ∀ y ∈ Metric.ball x ε, HasFDerivAt (f i) (fderiv ℂ (f i) y) y) ∧
      (∀ i, ∀ y ∈ Metric.ball x ε, ‖fderiv ℂ (f i) y‖ ≤ u i) := by
    intro x hx
    obtain ⟨ε, hε, hsub, u, hu, hb⟩ := hloc x hx
    have hε2 : 0 < ε / 2 := half_pos hε
    have hball : ∀ y ∈ Metric.ball x (ε / 2), Metric.ball y (ε / 2) ⊆ Metric.ball x ε := by
      intro y hy
      apply Metric.ball_subset_ball'
      have := Metric.mem_ball.1 hy
      linarith
    refine ⟨ε / 2, hε2, (Metric.ball_subset_ball (by linarith)).trans hsub,
      fun i => u i / (ε / 2), hu.div_const (ε / 2), fun i y hy => ?_, fun i y hy => ?_⟩
    · exact ((hf i).differentiableAt
        (hU.mem_nhds (hsub (hball y hy (Metric.mem_ball_self hε2))))).hasFDerivAt
    · exact hc E (f i) y (ε / 2) (u i) hε2 ((hf i).mono ((hball y hy).trans hsub))
        (fun z hz => hb i z (hball y hy hz))
  have hsum : ∀ y ∈ U, Summable (fun i => f i y) := by
    intro y hy
    obtain ⟨ε, hε, -, u, hu, hb⟩ := hloc y hy
    exact Summable.of_norm_bounded hu (fun i => hb i y (Metric.mem_ball_self hε))
  refine ⟨fun y hy v => ?_, fun v x hx => ?_⟩
  · obtain ⟨ε, hε, -, u, hu, hd, hd'⟩ := key y hy
    have H := hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
      (convex_ball y ε).isPreconnected hd hd' (Metric.mem_ball_self hε) (hsum y hy)
      (Metric.mem_ball_self hε)
    have hs : Summable (fun i => fderiv ℂ (f i) y) :=
      Summable.of_norm_bounded hu (fun i => hd' i y (Metric.mem_ball_self hε))
    have h2 := (ContinuousLinearMap.apply ℂ ℂ v).map_tsum hs
    simp only [ContinuousLinearMap.apply_apply] at h2
    rw [H.fderiv]
    exact h2
  · obtain ⟨ε, hε, hsub, u, hu, -, hd'⟩ := key x hx
    refine ⟨ε, hε, hsub, fun i => u i * ‖v‖, hu.mul_right ‖v‖, fun i y hy => ?_⟩
    exact (ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right (hd' i y hy) (norm_nonneg v))

end ProjectiveTwistorEinsteinGerms.Cards
