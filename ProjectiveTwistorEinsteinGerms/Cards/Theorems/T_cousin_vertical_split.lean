module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Additive splitting near a vertical segment, with a holomorphic parameter. Let `E` be a
finite-dimensional complex normed space, `x₀ ∈ E`, `O ⊆ E × ℂ` open and `g` complex
differentiable on `O`, and suppose `O` contains `{x₀} × S` for the vertical segment
`S = {m + iy | b₁ ≤ y ≤ b₂}`. Then there are open sets `V₁, V₂, B` and functions `h₁`
(complex differentiable on `V₁`) and `h₂` (complex differentiable on `V₂`) such that `V₁`
contains `{x₀} ×` the closed left half-strip `{re ≤ m, b₁ ≤ im ≤ b₂}`, `V₂` contains `{x₀} ×`
the closed right half-strip `{m ≤ re, b₁ ≤ im ≤ b₂}`, `B` contains `{x₀} ×` the whole strip
`{b₁ ≤ im ≤ b₂}`, and `g = h₁ - h₂` on `V₁ ∩ V₂ ∩ B`. -/
def T_cousin_vertical_split : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (g : E × ℂ → ℂ) (O : Set (E × ℂ)) (x₀ : E) (m b₁ b₂ : ℝ),
    IsOpen O → DifferentiableOn ℂ g O → b₁ ≤ b₂ →
    (∀ y ∈ Set.Icc b₁ b₂, (x₀, (m : ℂ) + (y : ℂ) * Complex.I) ∈ O) →
    ∃ (V₁ V₂ B : Set (E × ℂ)) (h₁ h₂ : E × ℂ → ℂ),
      IsOpen V₁ ∧ IsOpen V₂ ∧ IsOpen B ∧
      (∀ z : ℂ, z.re ≤ m → z.im ∈ Set.Icc b₁ b₂ → (x₀, z) ∈ V₁) ∧
      (∀ z : ℂ, m ≤ z.re → z.im ∈ Set.Icc b₁ b₂ → (x₀, z) ∈ V₂) ∧
      (∀ z : ℂ, z.im ∈ Set.Icc b₁ b₂ → (x₀, z) ∈ B) ∧
      DifferentiableOn ℂ h₁ V₁ ∧ DifferentiableOn ℂ h₂ V₂ ∧
      ∀ p ∈ V₁ ∩ V₂ ∩ B, g p = h₁ p - h₂ p

end ProjectiveTwistorEinsteinGerms.Cards
