module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_polynomials

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Euler homotopy for closed polynomial one-forms: if `α` has homogeneous coefficients of
degree `k` and `dα = 0`, then `α = df` for `f = (k + 1)⁻¹ Σ_c x^c α_c`. -/
def T_5_poly_closed_one_exact : Prop :=
  ∀ (k : ℕ) (α : D5Vec), (∀ b, α b ∈ d5Hom k) → d5Ext α = 0 →
    ∀ b, d5PD b (((k : ℂ) + 1)⁻¹ • ∑ c, MvPolynomial.X c * α c) = α b

end ProjectiveTwistorEinsteinGerms.Cards
