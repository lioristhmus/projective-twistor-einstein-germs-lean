module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Weierstrass theorem for series of holomorphic functions of several complex
variables: if every `f i` is complex differentiable on the open set `U`, and every
point of `U` has a ball inside `U` on which the norms `‖f i y‖` are bounded by a
summable family `u i` (the family may depend on the point), then the pointwise sum
`∑' i, f i y` is complex differentiable on `U`, and the series really converges to
it at every point of `U`. -/
def T_holo_series_differentiable : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (ι : Type) (U : Set E)
    (f : ι → E → ℂ),
    IsOpen U → (∀ i, DifferentiableOn ℂ (f i) U) →
    (∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ Metric.ball x ε ⊆ U ∧
      ∃ u : ι → ℝ, Summable u ∧ ∀ i, ∀ y ∈ Metric.ball x ε, ‖f i y‖ ≤ u i) →
    DifferentiableOn ℂ (fun y => ∑' i, f i y) U ∧
      ∀ y ∈ U, HasSum (fun i => f i y) (∑' i, f i y)

end ProjectiveTwistorEinsteinGerms.Cards
