module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Primitive along radial segments in the last complex variable. Let `E` be a
finite-dimensional complex normed space, `Ω ⊆ E × ℂ` open and star-shaped in the last variable
(`(q, t) ∈ Ω` and `σ ∈ [0, 1]` give `(q, σ t) ∈ Ω`), and `f` complex differentiable on `Ω`. Then
`G (q, t) = ∫₀¹ t f(q, s t) ds` is complex differentiable on `Ω`, and at every `(q, t) ∈ Ω` the
function `τ ↦ G (q, τ)` has complex derivative `f (q, t)` at `t`. -/
def T_holo_star_primitive : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Ω : Set (E × ℂ)) (f : E × ℂ → ℂ),
    IsOpen Ω → (∀ p ∈ Ω, ∀ σ : ℝ, σ ∈ Set.Icc (0 : ℝ) 1 → (p.1, (σ : ℂ) * p.2) ∈ Ω) →
    DifferentiableOn ℂ f Ω →
    DifferentiableOn ℂ (fun p : E × ℂ => ∫ s in (0 : ℝ)..1, p.2 * f (p.1, (s : ℂ) * p.2)) Ω ∧
    ∀ p ∈ Ω, HasDerivAt (fun τ : ℂ => ∫ s in (0 : ℝ)..1, τ * f (p.1, (s : ℂ) * τ)) (f p) p.2

end ProjectiveTwistorEinsteinGerms.Cards
