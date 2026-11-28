module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Sections of `𝒪(a, b)` on `ℙ¹ × ℙ¹`, `a, b ≥ 0`, in the four standard product charts
(`false` = north coordinate, `true` = south coordinate `1/·`, in each factor; the convention of
`IsP1P1Section`): every chart function is a polynomial of bidegree at most `(a, b)`. -/
def T_p1p1_section_polynomial : Prop :=
  ∀ (a b : ℕ) (s : Bool → Bool → ℂ × ℂ → ℂ),
    (∀ i j : Bool, Differentiable ℂ (s i j)) →
    (∀ (j : Bool) (p : ℂ × ℂ), p.1 ≠ 0 → s false j p = p.1 ^ (a : ℤ) * s true j (p.1⁻¹, p.2)) →
    (∀ (i : Bool) (p : ℂ × ℂ), p.2 ≠ 0 → s i false p = p.2 ^ (b : ℤ) * s i true (p.1, p.2⁻¹)) →
      ∀ i j : Bool, ∃ C : ℕ → ℕ → ℂ, ∀ p : ℂ × ℂ,
        s i j p = ∑ m ∈ Finset.range (a + 1), ∑ n ∈ Finset.range (b + 1),
          C m n * p.1 ^ m * p.2 ^ n

end ProjectiveTwistorEinsteinGerms.Cards
