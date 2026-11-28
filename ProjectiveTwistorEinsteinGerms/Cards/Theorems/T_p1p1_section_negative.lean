module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Sections of `𝒪(a, b)` on `ℙ¹ × ℙ¹` in the four standard product charts (the convention of
`IsP1P1Section`) vanish when `a < 0` or `b < 0`; in particular `H⁰(𝒪(-1, -1)) = 0`. -/
def T_p1p1_section_negative : Prop :=
  ∀ (a b : ℤ) (s : Bool → Bool → ℂ × ℂ → ℂ), (a < 0 ∨ b < 0) →
    (∀ i j : Bool, Differentiable ℂ (s i j)) →
    (∀ (j : Bool) (p : ℂ × ℂ), p.1 ≠ 0 → s false j p = p.1 ^ a * s true j (p.1⁻¹, p.2)) →
    (∀ (i : Bool) (p : ℂ × ℂ), p.2 ≠ 0 → s i false p = p.2 ^ b * s i true (p.1, p.2⁻¹)) →
      ∀ (i j : Bool) (p : ℂ × ℂ), s i j p = 0

end ProjectiveTwistorEinsteinGerms.Cards
