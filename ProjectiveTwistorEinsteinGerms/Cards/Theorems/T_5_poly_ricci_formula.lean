module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_polynomials

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The linearized Ricci tensor of a symmetric polynomial two-tensor `h` in terms of its
divergence, Laplacian and trace:
`𝖱(h)_bc = ½ (∂_c (div h)_b + ∂_b (div h)_c − Δ h_bc − ∂_b ∂_c tr h)`. -/
def T_5_poly_ricci_formula : Prop :=
  ∀ h : D5Tensor, (∀ a b, h a b = h b a) → ∀ b c,
    d5LinRicci h b c = (1 / 2 : ℂ) • (d5PD c (d5Div h b) + d5PD b (d5Div h c) -
      d5Lap (h b c) - d5PD b (d5PD c (d5Trace h)))

end ProjectiveTwistorEinsteinGerms.Cards
