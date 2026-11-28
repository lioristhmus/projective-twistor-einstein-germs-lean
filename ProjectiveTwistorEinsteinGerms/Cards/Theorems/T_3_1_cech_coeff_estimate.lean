module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_coeff

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Cauchy estimate for the coefficient functional: a bound `M` for `F` on the torus
`|w⁰| = |w¹| = r`, `|ζ| = s` gives `‖coefficient‖ ≤ M r^(-n) s^(-h)`. -/
def T_3_1_cech_coeff_estimate : Prop :=
  ∀ (F : CechPt → ℂ) (r s M : ℝ), 0 < r → 0 < s →
    (∀ w0 w1 z : ℂ, ‖w0‖ = r → ‖w1‖ = r → ‖z‖ = s → ‖F (![w0, w1], z)‖ ≤ M) →
    ∀ (n a : ℕ) (h : ℤ), a ≤ n →
      ‖cechCoeff r s n a h F‖ ≤ M * r ^ (-(n : ℤ)) * s ^ (-h)

end ProjectiveTwistorEinsteinGerms.Cards
