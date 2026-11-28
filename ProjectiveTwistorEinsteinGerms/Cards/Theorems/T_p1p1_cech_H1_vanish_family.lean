module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Parametrized `H¹(ℙ¹ × ℙ¹, 𝒪(a,b)) = 0` for `a, b ≥ -1`: let `E` be a finite-dimensional
complex normed space, `P ⊆ E` open and `1 < R' < R`. If `c` is a family of `1`-cochains of the
four-chart product cover of radius `R`, jointly holomorphic in the parameter `t ∈ P` and the
point, and a cocycle for every `t ∈ P`, then there is a family `f` of `0`-cochains on the cover
of radius `R'`, jointly holomorphic on `P × (chart)`, with `c(t) = δ f(t)` on every double
overlap of the cover of radius `R'`, for every `t ∈ P`. -/
def T_p1p1_cech_H1_vanish_family : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (P : Set E) (a b : ℤ) (R R' : ℝ) (c : P1P1Chart → P1P1Chart → E → ℂ × ℂ → ℂ),
    IsOpen P → -1 ≤ a → -1 ≤ b → 1 < R' → R' < R →
    IsP1P1Family1 P R c → (∀ t ∈ P, IsP1P1Cocycle1 a b R (fun σ τ => c σ τ t)) →
      ∃ f : P1P1Chart → E → ℂ × ℂ → ℂ, IsP1P1Family0 P R' f ∧
        ∀ t ∈ P, ∀ σ τ : P1P1Chart, ∀ p ∈ p1p1Overlap R' σ τ,
          c σ τ t p = p1p1CechDelta0 a b (fun ρ => f ρ t) σ τ p

end ProjectiveTwistorEinsteinGerms.Cards
