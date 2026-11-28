module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_normal
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_coeff

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Coefficient extraction inverts the normal series: for a supported array with
`‖c n a j‖ ≤ A Bⁿ` and a radius `0 < r` with `B r < 1`, the coefficient of
`(w⁰)^(n-a) (w¹)^a ζ^(-j-1)` of the normal series, taken on the torus of radii
`(r, r, 1)`, is `c n a j` (for every `a ≤ n`). -/
def T_3_1_cech_coeff_normal_series : Prop :=
  ∀ (m : ℤ) (c : ℕ → ℕ → ℕ → ℂ) (A B r : ℝ), CechSupported m c → 0 < B →
    (∀ n a j : ℕ, ‖c n a j‖ ≤ A * B ^ n) → 0 < r → B * r < 1 →
    ∀ n a j : ℕ, a ≤ n → cechCoeff r 1 n a (-(j : ℤ) - 1) (cechNormalSeries m c) = c n a j

end ProjectiveTwistorEinsteinGerms.Cards
