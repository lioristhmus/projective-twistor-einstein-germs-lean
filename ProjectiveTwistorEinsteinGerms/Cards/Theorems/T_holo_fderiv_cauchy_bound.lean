module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Cauchy estimate for the Frechet derivative of a holomorphic function of several
(possibly infinitely many) complex variables: if `f` is complex differentiable on the
open ball of radius `R` around `x` and bounded by `C` there, then the operator norm of
its derivative at the center is at most `C / R`. -/
def T_holo_fderiv_cauchy_bound : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℂ) (x : E) (R C : ℝ),
    0 < R → DifferentiableOn ℂ f (Metric.ball x R) →
    (∀ y ∈ Metric.ball x R, ‖f y‖ ≤ C) →
      ‖fderiv ℂ f x‖ ≤ C / R

end ProjectiveTwistorEinsteinGerms.Cards
