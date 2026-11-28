module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Second step of the product-cover splitting (second factor, `b ≥ -1`, any `a`): let `E` be a
finite-dimensional complex normed space, `P ⊆ E` open, `1 < r < R`, and `c` a family of
`1`-cochains of the four-chart product cover of radius `R`, jointly holomorphic, a cocycle for
every `t ∈ P`, and vanishing on the first-factor edges `(NN, SN)` and `(NS, SS)`. Then there is a
family `f` of `0`-cochains on the cover of radius `r`, jointly holomorphic, whose Čech
differential agrees with `c` on all four edges `(NN, SN)`, `(NN, NS)`, `(NS, SS)`, `(SN, SS)` of
the cover of radius `r`, for every `t ∈ P`. -/
def T_p1p1_cech_split_factor2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (P : Set E) (a b : ℤ) (R r : ℝ) (c : P1P1Chart → P1P1Chart → E → ℂ × ℂ → ℂ),
    IsOpen P → -1 ≤ b → 1 < r → r < R → IsP1P1Family1 P R c →
    (∀ t ∈ P, IsP1P1Cocycle1 a b R (fun σ τ => c σ τ t)) →
    (∀ t ∈ P, ∀ p ∈ p1p1Overlap R (false, false) (true, false),
      c (false, false) (true, false) t p = 0) →
    (∀ t ∈ P, ∀ p ∈ p1p1Overlap R (false, true) (true, true),
      c (false, true) (true, true) t p = 0) →
      ∃ f : P1P1Chart → E → ℂ × ℂ → ℂ, IsP1P1Family0 P r f ∧
        ∀ t ∈ P,
          (∀ p ∈ p1p1Overlap r (false, false) (true, false),
            c (false, false) (true, false) t p =
              p1p1CechDelta0 a b (fun ρ => f ρ t) (false, false) (true, false) p) ∧
          (∀ p ∈ p1p1Overlap r (false, false) (false, true),
            c (false, false) (false, true) t p =
              p1p1CechDelta0 a b (fun ρ => f ρ t) (false, false) (false, true) p) ∧
          (∀ p ∈ p1p1Overlap r (false, true) (true, true),
            c (false, true) (true, true) t p =
              p1p1CechDelta0 a b (fun ρ => f ρ t) (false, true) (true, true) p) ∧
          (∀ p ∈ p1p1Overlap r (true, false) (true, true),
            c (true, false) (true, true) t p =
              p1p1CechDelta0 a b (fun ρ => f ρ t) (true, false) (true, true) p)

end ProjectiveTwistorEinsteinGerms.Cards
