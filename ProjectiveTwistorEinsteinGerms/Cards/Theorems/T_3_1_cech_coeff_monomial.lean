module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_normal
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_coeff

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The circle-integral coefficient functional separates the Laurent monomials
`(w⁰)^(n-a) (w¹)^a ζ^h`: it returns `1` on the matching monomial and `0` on every
other one, for all positive radii. -/
def T_3_1_cech_coeff_monomial : Prop :=
  ∀ (r s : ℝ), 0 < r → 0 < s →
    ∀ (n a : ℕ) (h : ℤ) (n' a' : ℕ) (h' : ℤ), a ≤ n → a' ≤ n' →
      cechCoeff r s n a h (fun p => cechFiberMonomial n' a' p.1 * p.2 ^ h') =
        if n = n' ∧ a = a' ∧ h = h' then 1 else 0

end ProjectiveTwistorEinsteinGerms.Cards
