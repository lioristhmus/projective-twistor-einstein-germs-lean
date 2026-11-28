module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_polynomials

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- First half of `im o_m = ker d_m` (manuscript D.5, 3268–3270): for `m ≥ 2` and every
`h ∈ P_m ⊗ Sym²₀`, `d div 𝖯(h)° = 0`. -/
def T_5_symbol_image_fwd : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ h ∈ d5SymTF m, d5Ext (d5Div (d5SchoutenTF h)) = 0

end ProjectiveTwistorEinsteinGerms.Cards
