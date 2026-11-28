module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_symbol_maps

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- `im o_m = ker d_m` on representatives (manuscript 1056, D.4 3258–3259, D.5 3268–3283,
C.5 3020–3036): for `m ≥ 2`, `d div 𝖯(h)° = 0` for every `h ∈ P_m ⊗ Sym²₀`, and every
`A ∈ P_{m−2} ⊗ Sym²₀` with `d div A = 0` is `𝖯(h)°` modulo `Hess₀ P_m` for some
`h ∈ P_m ⊗ Sym²₀`. -/
def T_5_symbol_image : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    (∀ h ∈ d5SymTF m, d5Ext (d5Div (d5SchoutenTF h)) = 0) ∧
    (∀ A ∈ d5SymTF (m - 2), d5Ext (d5Div A) = 0 →
      ∃ h ∈ d5SymTF m, d5SchoutenTF h - A ∈ d5HessImage m)

end ProjectiveTwistorEinsteinGerms.Cards
