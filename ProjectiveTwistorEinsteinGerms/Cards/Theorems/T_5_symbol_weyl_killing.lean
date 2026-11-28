module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_polynomials

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The linearized Weyl tensor annihilates conformal Killing variations: for every polynomial
one-form `ξ`, `C⁽¹⁾(𝖪ξ) = 0`, where `C⁽¹⁾(h) = R⁽¹⁾(h) − η ∧ 𝖯(h)` and
`(𝖪ξ)_ab = ∂_a ξ_b + ∂_b ξ_a − ½ ∂^c ξ_c η_ab`. -/
def T_5_symbol_weyl_killing : Prop :=
  ∀ ξ : D5Vec, d5LinWeyl (d5Killing ξ) = 0

end ProjectiveTwistorEinsteinGerms.Cards
