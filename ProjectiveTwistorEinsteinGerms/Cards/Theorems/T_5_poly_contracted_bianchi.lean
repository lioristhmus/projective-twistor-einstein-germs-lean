module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_polynomials

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The linearized contracted Bianchi identity: for every symmetric polynomial two-tensor `h`,
`div 𝖱(h) = ½ d tr 𝖱(h)`, i.e. `(div 𝖱(h))_b = ½ ∂_b tr 𝖱(h)` for every `b`. -/
def T_5_poly_contracted_bianchi : Prop :=
  ∀ h : D5Tensor, (∀ a b, h a b = h b a) → ∀ b,
    d5Div (d5LinRicci h) b = (1 / 2 : ℂ) • d5PD b (d5Trace (d5LinRicci h))

end ProjectiveTwistorEinsteinGerms.Cards
