module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_polynomials

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- `div Hess₀ f = ¾ d Δf` (manuscript D.5, 3268–3270): for every polynomial `f` and index
`b`, `(div Hess₀ f)_b = ¾ ∂_b Δf`. -/
def T_5_symbol_div_hess : Prop :=
  ∀ (f : D5Poly) (b : FixedTangent.Index), d5Div (d5Hess0 f) b = (3 / 4 : ℂ) • d5PD b (d5Lap f)

end ProjectiveTwistorEinsteinGerms.Cards
