module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_coeff

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The coefficient functional on the torus of radii `(r, r, 1)` kills every function
holomorphic on a north chart piece `‖w‖ < δ, |ζ| < ρ` (`r < δ`, `1 < ρ`) at every
negative `ζ`-exponent `h < 0`. -/
def T_3_1_cech_coeff_north_vanish : Prop :=
  ∀ (δ ρ r : ℝ) (G : CechPt → ℂ), 1 < ρ → 0 < r → r < δ →
    DifferentiableOn ℂ G (cechChartDomain δ ρ) →
    ∀ (n a : ℕ) (h : ℤ), h < 0 → cechCoeff r 1 n a h G = 0

end ProjectiveTwistorEinsteinGerms.Cards
