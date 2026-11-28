module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_normal
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_coeff

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The coefficient functional on the torus of radii `(r, r, 1)` kills every actual
Cech coboundary `ζ^m a_S(w/ζ, 1/ζ) - a_N(w, ζ)` (with `a_N`, `a_S` holomorphic on the
chart pieces `‖w‖ < δ, |ζ| < ρ`, `r < δ`, `1 < ρ`) at every surviving index of weight
`m`. -/
def T_3_1_cech_coeff_kills_coboundary : Prop :=
  ∀ (m : ℤ) (δ ρ r : ℝ) (aN aS : CechPt → ℂ), 1 < ρ → 0 < r → r < δ →
    DifferentiableOn ℂ aN (cechChartDomain δ ρ) → DifferentiableOn ℂ aS (cechChartDomain δ ρ) →
    ∀ n a j : ℕ, CechSurvivingIndex m n a j →
      cechCoeff r 1 n a (-(j : ℤ) - 1) (cechDiff m aN aS) = 0

end ProjectiveTwistorEinsteinGerms.Cards
