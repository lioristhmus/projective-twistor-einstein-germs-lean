module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_symbol_maps

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- `Π ι = 1` on representatives (manuscript C.3, 2924 and `eq:gg-contact-cotton-kernel`):
for every `m ≥ 2` and `U ∈ W⁺_{m−2} ⊕ W⁻_{m−2}`, the free record of `v(U)°` is `U`. -/
def T_5_symbol_pi_iota : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ U : D5W m, d5RecordFun (m - 2) (d5TF (d5RadialMetric (m - 2) U)) = U

end ProjectiveTwistorEinsteinGerms.Cards
