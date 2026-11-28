module

public import Mathlib.MeasureTheory.Integral.CircleIntegral

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Holomorphic dependence of a circle integral on a parameter in a finite-dimensional
complex normed space: let `U ⊆ E` be open and `f : E → ℂ → ℂ`. If `(x, z) ↦ f x z` is
jointly continuous on `U × sphere c |R|`, and for every point `z` of the circle the
function `x ↦ f x z` is complex differentiable on `U`, then
`x ↦ ∮ z in C(c, R), f x z` is complex differentiable on `U`. (No holomorphy in `z` is
required; joint holomorphy on `U × V` for an open `V ⊇ sphere c |R|` implies both
hypotheses.) -/
def T_holo_circle_integral_differentiable : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (U : Set E) (f : E → ℂ → ℂ) (c : ℂ) (R : ℝ),
    IsOpen U →
    ContinuousOn (fun p : E × ℂ => f p.1 p.2) (U ×ˢ Metric.sphere c |R|) →
    (∀ z ∈ Metric.sphere c |R|, DifferentiableOn ℂ (fun x => f x z) U) →
    DifferentiableOn ℂ (fun x => circleIntegral (f x) c R) U

end ProjectiveTwistorEinsteinGerms.Cards
