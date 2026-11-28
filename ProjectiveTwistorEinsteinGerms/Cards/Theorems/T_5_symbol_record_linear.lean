module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_symbol_maps

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The free record readout `h ↦ Π[h]` (the averaged projection of Lemma A.2 applied to the
`r`-th derivatives at `0` of the linearized Weyl tensor `C⁽¹⁾(h)`) is `ℂ`-linear in the
polynomial two-tensor `h`, for every `r`. -/
def T_5_symbol_record_linear : Prop :=
  ∀ r : ℕ, IsLinearMap ℂ (d5RecordFun r)

end ProjectiveTwistorEinsteinGerms.Cards
