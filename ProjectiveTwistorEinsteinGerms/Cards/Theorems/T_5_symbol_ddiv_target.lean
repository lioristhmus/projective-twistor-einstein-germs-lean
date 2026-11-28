module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_symbol_spaces

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- `d div` maps `P_{m−2} ⊗ Sym²₀` into `Z²_{m−4}`: for `m ≥ 2` and a symmetric trace-free
two-tensor `A` with homogeneous coefficients of degree `m − 2`, the two-form `d(div A)` has
homogeneous coefficients of degree `m − 4`, is antisymmetric and closed when `m ≥ 4`, and
vanishes when `m < 4`. -/
def T_5_symbol_ddiv_target : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ A ∈ d5SymTF (m - 2), d5Ext (d5Div A) ∈ d5Target m

end ProjectiveTwistorEinsteinGerms.Cards
