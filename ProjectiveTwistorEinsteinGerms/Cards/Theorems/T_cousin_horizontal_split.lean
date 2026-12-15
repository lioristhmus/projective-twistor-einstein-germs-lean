module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Additive splitting near a horizontal segment, with a holomorphic parameter. Let `E` be a
finite-dimensional complex normed space, `x₀ ∈ E`, `O ⊆ E × ℂ` open and `g` complex
differentiable on `O`, and suppose `O` contains `{x₀} × S` for the horizontal segment
`S = {x + im | a₁ ≤ x ≤ a₂}`. Then there are open sets `V₁, V₂, B` and functions `h₁`
(complex differentiable on `V₁`) and `h₂` (complex differentiable on `V₂`) such that `V₁`
contains `{x₀} ×` the closed lower half-strip `{im ≤ m, a₁ ≤ re ≤ a₂}`, `V₂` contains `{x₀} ×`
the closed upper half-strip `{m ≤ im, a₁ ≤ re ≤ a₂}`, `B` contains `{x₀} ×` the whole strip
`{a₁ ≤ re ≤ a₂}`, and `g = h₁ - h₂` on `V₁ ∩ V₂ ∩ B`. -/
def T_cousin_horizontal_split : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (g : E × ℂ → ℂ) (O : Set (E × ℂ)) (x₀ : E) (m a₁ a₂ : ℝ),
    IsOpen O → DifferentiableOn ℂ g O → a₁ ≤ a₂ →
    (∀ x ∈ Set.Icc a₁ a₂, (x₀, (x : ℂ) + (m : ℂ) * Complex.I) ∈ O) →
    ∃ (V₁ V₂ B : Set (E × ℂ)) (h₁ h₂ : E × ℂ → ℂ),
      IsOpen V₁ ∧ IsOpen V₂ ∧ IsOpen B ∧
      (∀ z : ℂ, z.im ≤ m → z.re ∈ Set.Icc a₁ a₂ → (x₀, z) ∈ V₁) ∧
      (∀ z : ℂ, m ≤ z.im → z.re ∈ Set.Icc a₁ a₂ → (x₀, z) ∈ V₂) ∧
      (∀ z : ℂ, z.re ∈ Set.Icc a₁ a₂ → (x₀, z) ∈ B) ∧
      DifferentiableOn ℂ h₁ V₁ ∧ DifferentiableOn ℂ h₂ V₂ ∧
      ∀ p ∈ V₁ ∩ V₂ ∩ B, g p = h₁ p - h₂ p

end ProjectiveTwistorEinsteinGerms.Cards
