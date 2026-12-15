module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- Simultaneous shrinking around the full compact chart cores. Every actual
matching point of a prescribed finite contact diagram lies in its tested
parent. Repeated charts can be used to test shorter paths. -/
def T_9_7_finite_contact_tube_shrink_v1 : Prop :=
  ∀ (ι J : Type) [Fintype J]
    (U : ι → Set P9Pt) (O : ι → ι → Set P9Pt) (phi : ι → ι → P9Pt → P9Pt)
    (K : ι → Set P9Pt) (chart : J → Fin 4 → ι) (parent : J → Set P9Pt),
    IsHoloAtlas 5 U O phi → (∀ i, IsCompact (K i) ∧ K i ⊆ U i) →
    (∀ j, IsOpen (parent j)) →
    (∀ j (z : Fin 4 → P9Pt), (∀ a, z a ∈ K (chart j a)) →
      (∀ a b, z a ∈ O (chart j a) (chart j b) ∧ phi (chart j a) (chart j b) (z a) = z b) →
      z 0 ∈ parent j) →
    ∃ U' : ι → Set P9Pt,
      (∀ i, IsOpen (U' i) ∧ K i ⊆ U' i ∧ U' i ⊆ U i) ∧
      (∀ j (z : Fin 4 → P9Pt), (∀ a, z a ∈ U' (chart j a)) →
        (∀ a b, z a ∈ O (chart j a) (chart j b) ∧ phi (chart j a) (chart j b) (z a) = z b) →
        z 0 ∈ parent j)

end ProjectiveTwistorEinsteinGerms.Cards

end
