module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_coeff

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The coefficient functional on the torus of radii `(r, r, 1)` kills the pull-back
`ζ^m G(w/ζ, 1/ζ)` of every function `G` holomorphic on a south chart piece
`‖v‖ < δ, |ξ| < ρ` (`r < δ`, `1 < ρ`) at every exponent `h > m - n` (with `a ≤ n`). -/
def T_3_1_cech_coeff_south_vanish : Prop :=
  ∀ (m : ℤ) (δ ρ r : ℝ) (G : CechPt → ℂ), 1 < ρ → 0 < r → r < δ →
    DifferentiableOn ℂ G (cechChartDomain δ ρ) →
    ∀ (n a : ℕ) (h : ℤ), a ≤ n → m - (n : ℤ) < h →
      cechCoeff r 1 n a h (fun p => p.2 ^ m * G (cechSouthCoord p)) = 0

end ProjectiveTwistorEinsteinGerms.Cards
