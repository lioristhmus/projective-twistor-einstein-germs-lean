module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_symbol_maps

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Basic properties of the radial vacuum metric
`v(U)_ab = x^p x^q (C_qbpa + C_qapb) / ((r+2)(r+3))`: every component is homogeneous of degree
`r + 2`, `v(U)` is symmetric, and `U ↦ v(U)` is `ℂ`-linear. -/
def T_5_symbol_radial_basic : Prop :=
  (∀ (r : ℕ) (U : Spinor.FreePlus ℂ r × Spinor.FreeMinus ℂ r) (a b : FixedTangent.Index),
      d5RadialMetric r U a b ∈ d5Hom (r + 2) ∧ d5RadialMetric r U a b = d5RadialMetric r U b a) ∧
    ∀ r : ℕ, IsLinearMap ℂ (d5RadialMetric r)

end ProjectiveTwistorEinsteinGerms.Cards
