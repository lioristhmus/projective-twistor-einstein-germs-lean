module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- The underlying two-sided atlas graph restricts to the two specified
neighborhoods on which the parent presentations detect fine equality. -/
def T_h_4c2c_two_way_atlas_graph_v1 : Prop :=
  ∀ (ι κ α β : Type) [Nonempty α] [Nonempty β]
    (C1 : CalibratedAffineTuple ι) (C2 : CalibratedAffineTuple κ)
    (D1 : CalibratedAffineTuple α) (D2 : CalibratedAffineTuple β)
    (ref1 : α → ι) (ref2 : β → κ)
    (h : CalibratedAffineHom ι κ) (W1 : α → Set P9Pt) (W2 : β → Set P9Pt),
    IsHoloAtlas 5 C1.U C1.O C1.phi → IsHoloAtlas 5 C2.U C2.O C2.phi →
    IsHoloAtlas 5 D1.U D1.O D1.phi → IsHoloAtlas 5 D2.U D2.O D2.phi →
    (∀ a, h.Vsrc a ⊆ C1.U a) → (∀ b, h.Vtgt b ⊆ C2.U b) →
    IsAtlasMapOn C1.O C1.phi C2.O C2.phi h.Vsrc h.f →
    IsAtlasMapOn C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv →
    (∀ p q, AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f p q ↔
      AtlasMapsTo C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv q p) →
    (∀ a, IsOpen (W1 a) ∧ W1 a ⊆ h.Vsrc (ref1 a) ∧ W1 a ⊆ D1.U a) →
    (∀ b, IsOpen (W2 b) ∧ W2 b ⊆ h.Vtgt (ref2 b) ∧ W2 b ⊆ D2.U b) →
    (∀ (p q : α × P9Pt), AtlasSame D1.O D1.phi p q →
      AtlasSame C1.O C1.phi (ref1 p.1, p.2) (ref1 q.1, q.2)) →
    (∀ (p q : β × P9Pt), AtlasSame D2.O D2.phi p q →
      AtlasSame C2.O C2.phi (ref2 p.1, p.2) (ref2 q.1, q.2)) →
    (∀ (p q : α × P9Pt), p.2 ∈ W1 p.1 → q.2 ∈ W1 q.1 →
      AtlasSame C1.O C1.phi (ref1 p.1, p.2) (ref1 q.1, q.2) → AtlasSame D1.O D1.phi p q) →
    (∀ (p q : β × P9Pt), p.2 ∈ W2 p.1 → q.2 ∈ W2 q.1 →
      AtlasSame C2.O C2.phi (ref2 p.1, p.2) (ref2 q.1, q.2) → AtlasSame D2.O D2.phi p q) →
    let V1 := fun a => {y ∈ W1 a | ∃ q : β × P9Pt, q.2 ∈ W2 q.1 ∧
      AtlasSame C2.O C2.phi (h.f (ref1 a, y)) (ref2 q.1, q.2)}
    let V2 := fun b => {y ∈ W2 b | ∃ p : α × P9Pt, p.2 ∈ W1 p.1 ∧
      AtlasSame C1.O C1.phi (h.fInv (ref2 b, y)) (ref1 p.1, p.2)}
    (∀ a, IsOpen (V1 a) ∧ V1 a ⊆ D1.U a) ∧ (∀ b, IsOpen (V2 b) ∧ V2 b ⊆ D2.U b) ∧
    ∃ f : α × P9Pt → β × P9Pt, ∃ g : β × P9Pt → α × P9Pt,
      IsAtlasMapOn D1.O D1.phi D2.O D2.phi V1 f ∧
      IsAtlasMapOn D2.O D2.phi D1.O D1.phi V2 g ∧
      (∀ p : α × P9Pt, p.2 ∈ V1 p.1 → (f p).2 ∈ V2 (f p).1 ∧
        AtlasSame C2.O C2.phi (h.f (ref1 p.1, p.2)) (ref2 (f p).1, (f p).2)) ∧
      (∀ q : β × P9Pt, q.2 ∈ V2 q.1 → (g q).2 ∈ V1 (g q).1 ∧
        AtlasSame C1.O C1.phi (h.fInv (ref2 q.1, q.2)) (ref1 (g q).1, (g q).2)) ∧
      (∀ p q, AtlasMapsTo D1.O D1.phi D2.O D2.phi V1 f p q ↔
        AtlasMapsTo D2.O D2.phi D1.O D1.phi V2 g q p) ∧
      (∀ p q, AtlasMapsTo D1.O D1.phi D2.O D2.phi V1 f p q →
        AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f (ref1 p.1, p.2) (ref2 q.1, q.2)) ∧
      (∀ (p : α × P9Pt) (q : β × P9Pt), p.2 ∈ W1 p.1 → q.2 ∈ W2 q.1 →
        AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f (ref1 p.1, p.2) (ref2 q.1, q.2) →
        AtlasMapsTo D1.O D1.phi D2.O D2.phi V1 f p q)
end ProjectiveTwistorEinsteinGerms.Cards

end
