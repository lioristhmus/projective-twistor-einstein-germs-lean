module

public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A function on `ℂ × ℂ` that is, for each fixed second variable, a polynomial of degree at
most `a` in the first variable, and, for each fixed first variable, a polynomial of degree at
most `b` in the second, is a polynomial of bidegree at most `(a, b)`. -/
def T_poly_separately_polynomial : Prop :=
  ∀ (a b : ℕ) (F : ℂ × ℂ → ℂ),
    (∀ w : ℂ, ∃ c : ℕ → ℂ, ∀ z : ℂ, F (z, w) = ∑ m ∈ Finset.range (a + 1), c m * z ^ m) →
    (∀ z : ℂ, ∃ d : ℕ → ℂ, ∀ w : ℂ, F (z, w) = ∑ n ∈ Finset.range (b + 1), d n * w ^ n) →
      ∃ C : ℕ → ℕ → ℂ, ∀ p : ℂ × ℂ,
        F p = ∑ m ∈ Finset.range (a + 1), ∑ n ∈ Finset.range (b + 1), C m n * p.1 ^ m * p.2 ^ n

end ProjectiveTwistorEinsteinGerms.Cards
