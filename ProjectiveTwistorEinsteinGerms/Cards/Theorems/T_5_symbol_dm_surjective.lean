module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_polynomials

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- `d_m` is onto (manuscript D.5, 3291–3301): for `m ≥ 4`, every closed polynomial
two-form of coefficient degree `m − 4` is `d div A` for some `A ∈ P_{m−2} ⊗ Sym²₀`. -/
def T_5_symbol_dm_surjective : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∀ ω ∈ d5ClosedTwo (m - 4), ∃ A ∈ d5SymTF (m - 2), d5Ext (d5Div A) = ω

end ProjectiveTwistorEinsteinGerms.Cards
