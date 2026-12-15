module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Two solutions of the same additive Cousin problem differ by one function. Let `X` be a
complex normed space, `W i ⊆ X` open sets, `c i j` a cochain, and `U₁, U₂ ⊆ X` open. If
`A₁ i` is complex differentiable on `W i ∩ U₁` with `c i j = A₁ j - A₁ i` on
`W i ∩ W j ∩ U₁`, and likewise `A₂` on `U₂`, then there is a single function `g`, complex
differentiable on `U₁ ∩ U₂ ∩ ⋃ i, W i`, with `g = A₂ i - A₁ i` on every `W i ∩ U₁ ∩ U₂`. -/
def T_cousin_difference : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (ι : Type) (W : ι → Set X)
    (c : ι → ι → X → ℂ) (U₁ U₂ : Set X) (A₁ A₂ : ι → X → ℂ),
    (∀ i, IsOpen (W i)) → IsOpen U₁ → IsOpen U₂ →
    (∀ i, DifferentiableOn ℂ (A₁ i) (W i ∩ U₁)) →
    (∀ i, DifferentiableOn ℂ (A₂ i) (W i ∩ U₂)) →
    (∀ i j, ∀ p ∈ W i ∩ W j ∩ U₁, c i j p = A₁ j p - A₁ i p) →
    (∀ i j, ∀ p ∈ W i ∩ W j ∩ U₂, c i j p = A₂ j p - A₂ i p) →
    ∃ g : X → ℂ, DifferentiableOn ℂ g (U₁ ∩ U₂ ∩ ⋃ i, W i) ∧
      ∀ i, ∀ p ∈ W i ∩ U₁ ∩ U₂, g p = A₂ i p - A₁ i p

end ProjectiveTwistorEinsteinGerms.Cards
