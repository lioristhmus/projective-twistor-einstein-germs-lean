module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- `H⁰(ℙ¹ × ℙ¹, 𝒪(a,b))` on the four-chart product cover of radius `R > 1`: every holomorphic
`0`-cocycle `f` (a section of `𝒪(a,b)` over the cover) is the polynomial section
`p1p1PolyChart a b C` for some coefficients `C m n` (`0 ≤ m ≤ a`, `0 ≤ n ≤ b`): in chart `σ`,
`f_σ(p) = ∑ C m n p.1^(m or a-m) p.2^(n or b-n)`, the exponent reversed in a south factor. In
particular `f = 0` when `a < 0` or `b < 0`. -/
def T_p1p1_cech_H0 : Prop :=
  ∀ (a b : ℤ) (R : ℝ) (f : P1P1Chart → ℂ × ℂ → ℂ), 1 < R →
    IsP1P1Cochain0 R f → IsP1P1Cocycle0 a b R f →
      ∃ C : ℕ → ℕ → ℂ, ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R,
        f σ p = p1p1PolyChart a b C σ p

end ProjectiveTwistorEinsteinGerms.Cards
