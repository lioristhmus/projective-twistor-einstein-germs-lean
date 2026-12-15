module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The additive Cousin problem near a closed rectangle of `ℂ`, with a holomorphic parameter.
Let `E` be a finite-dimensional complex normed space, `x₀ ∈ E`, and
`K = {z | a₁ ≤ re z ≤ a₂, b₁ ≤ im z ≤ b₂}`. Let `W i ⊆ E × ℂ` (`i ∈ ι`, any index type) be
open sets covering `{x₀} × K`, and let `c i j` be complex differentiable on `W i ∩ W j` with
the cocycle rule `c i j + c j k = c i k` on `W i ∩ W j ∩ W k`. Then there are an open
`U ⊇ {x₀} × K` and functions `A i`, complex differentiable on `W i ∩ U`, with
`c i j = A j - A i` on `W i ∩ W j ∩ U` (the convention `(δA)_{ij} = A_j - A_i`). -/
def T_cousin_rect_param : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (ι : Type) (W : ι → Set (E × ℂ)) (c : ι → ι → E × ℂ → ℂ) (x₀ : E) (a₁ a₂ b₁ b₂ : ℝ),
    (∀ i, IsOpen (W i)) →
    (∀ z : ℂ, z.re ∈ Set.Icc a₁ a₂ → z.im ∈ Set.Icc b₁ b₂ → ∃ i, (x₀, z) ∈ W i) →
    (∀ i j, DifferentiableOn ℂ (c i j) (W i ∩ W j)) →
    (∀ i j k, ∀ p ∈ W i ∩ W j ∩ W k, c i j p + c j k p = c i k p) →
    ∃ (U : Set (E × ℂ)) (A : ι → E × ℂ → ℂ), IsOpen U ∧
      (∀ z : ℂ, z.re ∈ Set.Icc a₁ a₂ → z.im ∈ Set.Icc b₁ b₂ → (x₀, z) ∈ U) ∧
      (∀ i, DifferentiableOn ℂ (A i) (W i ∩ U)) ∧
      ∀ i j, ∀ p ∈ W i ∩ W j ∩ U, c i j p = A j p - A i p

end ProjectiveTwistorEinsteinGerms.Cards
