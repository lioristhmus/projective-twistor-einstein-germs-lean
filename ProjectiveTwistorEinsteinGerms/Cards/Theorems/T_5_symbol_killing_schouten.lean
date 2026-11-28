module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_polynomials

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The Schouten symbol of a conformal Killing gradient is a trace-free Hessian
(manuscript C.3, 2902: symmetric gradients have zero curvature and `𝖯(2fη) = −∂²f`):
`𝖯(𝖪ξ)° = Hess₀(¼ ∂^c ξ_c)` for every polynomial one-form `ξ`. -/
def T_5_symbol_killing_schouten : Prop :=
  ∀ ξ : D5Vec, d5SchoutenTF (d5Killing ξ) = d5Hess0 ((1 / 4 : ℂ) • d5DivVec ξ)

end ProjectiveTwistorEinsteinGerms.Cards
