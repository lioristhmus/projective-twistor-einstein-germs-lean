module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_symbol_maps

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Manuscript C.3, 2926: for a Ricci-flat symmetric metric polynomial `h` (`𝖱(h) = 0`), the
ordered jet `J(v)_abcd = ∂_{v_1} ⋯ ∂_{v_r} C⁽¹⁾(h)_abcd |_{x=0}` of its linearized Weyl tensor
satisfies the compatibility equations of Lemma A.2 (algebraic symmetries, Ricci zero, symmetric
derivative slots, differential Bianchi in every derivative slot). -/
def T_5_symbol_jet_compatible : Prop :=
  ∀ (r : ℕ) (h : D5Tensor), (∀ a b, h a b = h b a) → d5LinRicci h = 0 →
    HighestCurvature.Compatible (d5RecordJet r h)

end ProjectiveTwistorEinsteinGerms.Cards
