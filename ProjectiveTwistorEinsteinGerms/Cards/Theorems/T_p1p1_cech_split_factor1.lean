module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- First step of the product-cover splitting (first factor, `a ≥ -1`): let `E` be a
finite-dimensional complex normed space, `P ⊆ E` open, `1 < r < R`, and `c` a family of
`1`-cochains of the four-chart product cover of radius `R`, jointly holomorphic. Then there is a
family `f` of `0`-cochains on the cover of radius `r`, jointly holomorphic, whose Čech
differential agrees with `c` on the two first-factor edges `(NN, SN)` and `(NS, SS)` of the
cover of radius `r` (`N` = `false`, `S` = `true`, first letter for the first factor), for every
`t ∈ P`. No cocycle condition is needed. -/
def T_p1p1_cech_split_factor1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (P : Set E) (a b : ℤ) (R r : ℝ) (c : P1P1Chart → P1P1Chart → E → ℂ × ℂ → ℂ),
    IsOpen P → -1 ≤ a → 1 < r → r < R → IsP1P1Family1 P R c →
      ∃ f : P1P1Chart → E → ℂ × ℂ → ℂ, IsP1P1Family0 P r f ∧
        ∀ t ∈ P,
          (∀ p ∈ p1p1Overlap r (false, false) (true, false),
            c (false, false) (true, false) t p =
              p1p1CechDelta0 a b (fun ρ => f ρ t) (false, false) (true, false) p) ∧
          (∀ p ∈ p1p1Overlap r (false, true) (true, true),
            c (false, true) (true, true) t p =
              p1p1CechDelta0 a b (fun ρ => f ρ t) (false, true) (true, true) p)

end ProjectiveTwistorEinsteinGerms.Cards
