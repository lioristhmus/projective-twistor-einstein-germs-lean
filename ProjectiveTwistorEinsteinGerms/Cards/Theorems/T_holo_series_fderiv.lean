module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Termwise differentiation of a series of holomorphic functions of several complex
variables: under the hypotheses of `T_holo_series_differentiable` (every `f i` is complex
differentiable on the open set `U`, and every point of `U` has a ball inside `U` on which
`‖f i y‖ ≤ u i` with `u` summable), at every point `y` of `U` and in every direction `v`
the derivative of the pointwise sum is the sum of the derivatives,
`fderiv (∑' i, f i) y v = ∑' i, fderiv (f i) y v`; moreover, for every direction `v`, the
family of directional derivatives `y ↦ fderiv (f i) y v` again satisfies the same local
summable bound hypothesis on `U` (so the statement can be iterated). -/
def T_holo_series_fderiv : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (ι : Type) (U : Set E)
    (f : ι → E → ℂ),
    IsOpen U → (∀ i, DifferentiableOn ℂ (f i) U) →
    (∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ Metric.ball x ε ⊆ U ∧
      ∃ u : ι → ℝ, Summable u ∧ ∀ i, ∀ y ∈ Metric.ball x ε, ‖f i y‖ ≤ u i) →
    (∀ y ∈ U, ∀ v : E,
      fderiv ℂ (fun z => ∑' i, f i z) y v = ∑' i, fderiv ℂ (f i) y v) ∧
    (∀ v : E, ∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ Metric.ball x ε ⊆ U ∧
      ∃ u : ι → ℝ, Summable u ∧ ∀ i, ∀ y ∈ Metric.ball x ε, ‖fderiv ℂ (f i) y v‖ ≤ u i)

end ProjectiveTwistorEinsteinGerms.Cards
