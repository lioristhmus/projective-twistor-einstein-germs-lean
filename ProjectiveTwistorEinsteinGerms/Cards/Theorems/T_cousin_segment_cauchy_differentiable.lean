module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Holomorphy of a Cauchy-type integral along a path, jointly in a parameter and the free
point: let `E` be a finite-dimensional complex normed space, `O ⊆ E × ℂ` open, `g` complex
differentiable on `O`, `γ : ℝ → ℂ` continuous and `α ≤ β`. If `V ⊆ E × ℂ` is open and, for
every `p = (x, ζ) ∈ V` and `s ∈ [α, β]`, `γ s ≠ ζ` and `(x, γ s) ∈ O`, then
`(x, ζ) ↦ ∫_α^β (γ s - ζ)⁻¹ g(x, γ s) ds` is complex differentiable on `V`. -/
def T_cousin_segment_cauchy_differentiable : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (g : E × ℂ → ℂ) (O V : Set (E × ℂ)) (γ : ℝ → ℂ) (α β : ℝ),
    IsOpen O → IsOpen V → α ≤ β → Continuous γ → DifferentiableOn ℂ g O →
    (∀ p ∈ V, ∀ s ∈ Set.Icc α β, γ s ≠ p.2 ∧ (p.1, γ s) ∈ O) →
    DifferentiableOn ℂ (fun p : E × ℂ => ∫ s in α..β, (γ s - p.2)⁻¹ * g (p.1, γ s)) V

end ProjectiveTwistorEinsteinGerms.Cards
