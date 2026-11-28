module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_polynomials

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The divergence is onto from symmetric trace-free polynomial two-tensors to polynomial
one-forms: every one-form `α` with homogeneous coefficients of degree `n` is `div A` for some
`A ∈ P_{n+1} ⊗ Sym²₀`. -/
def T_5_poly_div_onto : Prop :=
  ∀ (n : ℕ) (α : D5Vec), (∀ b, α b ∈ d5Hom n) → ∃ A ∈ d5SymTF (n + 1), d5Div A = α

end ProjectiveTwistorEinsteinGerms.Cards
