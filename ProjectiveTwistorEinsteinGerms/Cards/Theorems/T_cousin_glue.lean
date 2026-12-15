module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Gluing two solutions of an additive Cousin problem along a split of their difference.
Let `X` be a complex normed space, `W i ⊆ X` open sets and `c i j` a cochain. Let `U₁, U₂`
be open with solutions `A₁` on `U₁` and `A₂` on `U₂` (`A_k i` complex differentiable on
`W i ∩ U_k` and `c i j = A_k j - A_k i` on `W i ∩ W j ∩ U_k`). Let `V₁, V₂, B` be open and
`h₁, h₂` complex differentiable on `V₁`, `V₂`, with `h₁ - h₂ = A₂ i - A₁ i` on
`W i ∩ U₁ ∩ U₂ ∩ V₁ ∩ V₂ ∩ B` for every `i`. Then on `U = B ∩ ((U₁ ∩ V₁) ∪ (U₂ ∩ V₂))` there
is a solution `A`: `A i` is complex differentiable on `W i ∩ U` and `c i j = A j - A i` on
`W i ∩ W j ∩ U` (it is `A₁ + h₁` on the first piece and `A₂ + h₂` on the second). -/
def T_cousin_glue : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (ι : Type) (W : ι → Set X)
    (c : ι → ι → X → ℂ) (U₁ U₂ V₁ V₂ B : Set X) (A₁ A₂ : ι → X → ℂ) (h₁ h₂ : X → ℂ),
    (∀ i, IsOpen (W i)) → IsOpen U₁ → IsOpen U₂ → IsOpen V₁ → IsOpen V₂ → IsOpen B →
    (∀ i, DifferentiableOn ℂ (A₁ i) (W i ∩ U₁)) →
    (∀ i, DifferentiableOn ℂ (A₂ i) (W i ∩ U₂)) →
    (∀ i j, ∀ p ∈ W i ∩ W j ∩ U₁, c i j p = A₁ j p - A₁ i p) →
    (∀ i j, ∀ p ∈ W i ∩ W j ∩ U₂, c i j p = A₂ j p - A₂ i p) →
    DifferentiableOn ℂ h₁ V₁ → DifferentiableOn ℂ h₂ V₂ →
    (∀ i, ∀ p ∈ W i ∩ U₁ ∩ U₂ ∩ V₁ ∩ V₂ ∩ B, h₁ p - h₂ p = A₂ i p - A₁ i p) →
    ∃ A : ι → X → ℂ,
      (∀ i, DifferentiableOn ℂ (A i) (W i ∩ (B ∩ ((U₁ ∩ V₁) ∪ (U₂ ∩ V₂))))) ∧
      ∀ i j, ∀ p ∈ W i ∩ W j ∩ (B ∩ ((U₁ ∩ V₁) ∪ (U₂ ∩ V₂))), c i j p = A j p - A i p

end ProjectiveTwistorEinsteinGerms.Cards
