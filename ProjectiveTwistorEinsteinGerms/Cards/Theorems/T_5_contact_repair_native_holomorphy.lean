module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_contact_repair_faces

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Internal auxiliary card (moser-field, Checks.ContactRepairNativeHolomorphy.contactRepairNativeHolomorphy): the native edge cochain of a holomorphic 2-cochain is a holomorphic 1-cochain on the smaller radius. -/
def T_5_contact_repair_native_holomorphy : Prop :=
  ∀ (r R : ℝ),
    (1 < r) →
    (r < R) →
    ∀ (c : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ),
    (IsP1P1Cochain2 R c) →
    (IsP1P1Cochain1 r (contactRepairNativeEdges r c))

end ProjectiveTwistorEinsteinGerms.Cards
