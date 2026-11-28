module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_fderiv_cauchy_bound
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_holo_series_differentiable_v1 (h₁ : T_holo_fderiv_cauchy_bound) :
    T_holo_series_differentiable := by
  have hc := h₁
  unfold T_holo_fderiv_cauchy_bound at hc
  unfold T_holo_series_differentiable
  intro E _ _ ι U f hU hf hloc
  have hsum : ∀ y ∈ U, Summable (fun i => f i y) := by
    intro y hy
    obtain ⟨ε, hε, -, u, hu, hb⟩ := hloc y hy
    exact Summable.of_norm_bounded hu (fun i => hb i y (Metric.mem_ball_self hε))
  refine ⟨fun x hx => ?_, fun y hy => (hsum y hy).hasSum⟩
  obtain ⟨ε, hε, hsub, u, hu, hb⟩ := hloc x hx
  have hε2 : 0 < ε / 2 := half_pos hε
  have hball : ∀ y ∈ Metric.ball x (ε / 2), Metric.ball y (ε / 2) ⊆ Metric.ball x ε := by
    intro y hy
    apply Metric.ball_subset_ball'
    have := Metric.mem_ball.1 hy
    linarith
  have hd : ∀ i y, y ∈ Metric.ball x (ε / 2) →
      HasFDerivAt (f i) (fderiv ℂ (f i) y) y := fun i y hy =>
    ((hf i).differentiableAt
      (hU.mem_nhds (hsub (hball y hy (Metric.mem_ball_self hε2))))).hasFDerivAt
  have hd' : ∀ i y, y ∈ Metric.ball x (ε / 2) → ‖fderiv ℂ (f i) y‖ ≤ u i / (ε / 2) :=
    fun i y hy => hc E (f i) y (ε / 2) (u i) hε2 ((hf i).mono ((hball y hy).trans hsub))
      (fun z hz => hb i z (hball y hy hz))
  have H := hasFDerivAt_tsum_of_isPreconnected (hu.div_const (ε / 2)) Metric.isOpen_ball
    (convex_ball x (ε / 2)).isPreconnected hd hd' (Metric.mem_ball_self hε2) (hsum x hx)
    (Metric.mem_ball_self hε2)
  exact H.differentiableAt.differentiableWithinAt

end ProjectiveTwistorEinsteinGerms.Cards
