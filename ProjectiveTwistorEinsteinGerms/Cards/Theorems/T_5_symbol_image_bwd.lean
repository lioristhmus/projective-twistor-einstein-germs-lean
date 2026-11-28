module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_polynomials

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Second half of `im o_m = ker d_m` (manuscript D.5, 3271–3283): for `m ≥ 2`, every
`A ∈ P_{m−2} ⊗ Sym²₀` with `d div A = 0` is `𝖯(h)°` modulo `Hess₀ P_m` for some
`h ∈ P_m ⊗ Sym²₀`. -/
def T_5_symbol_image_bwd : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ A ∈ d5SymTF (m - 2), d5Ext (d5Div A) = 0 →
    ∃ h ∈ d5SymTF m, d5SchoutenTF h - A ∈ d5HessImage m

end ProjectiveTwistorEinsteinGerms.Cards
