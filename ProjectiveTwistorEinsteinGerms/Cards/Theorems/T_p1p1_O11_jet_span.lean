module

public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The sections of `𝒪(1,1)` vanishing to first order at a point span (Segre; manuscript 613):
in the north chart a section of `𝒪(1,1)` is `f(p) = u₀ + u₁ p₁ + u₂ p₂ + u₃ p₁ p₂`. If a set `S`
of coefficient vectors `u ∈ ℂ⁴` contains, for every point `p ∈ ℂ²`, a nonzero `u` with
`f(p) = 0`, `∂₁ f(p) = u₁ + u₃ p₂ = 0` and `∂₂ f(p) = u₂ + u₃ p₁ = 0`, then `S` spans `ℂ⁴`. -/
def T_p1p1_O11_jet_span : Prop :=
  ∀ S : Set (Fin 4 → ℂ),
    (∀ p : ℂ × ℂ, ∃ u ∈ S, u ≠ 0 ∧ u 0 + u 1 * p.1 + u 2 * p.2 + u 3 * (p.1 * p.2) = 0 ∧
      u 1 + u 3 * p.2 = 0 ∧ u 2 + u 3 * p.1 = 0) →
    Submodule.span ℂ S = ⊤

end ProjectiveTwistorEinsteinGerms.Cards
