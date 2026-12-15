module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set
open scoped Topology

/-- One closed star lies entirely inside every assigned parent whose
closed core it meets. A parent may be indexed by a two- or three-label
joint incidence compiled from the two fixed presentations. This
controls off-core points without treating them as retained incidence. -/
def T_h_4c2d_whole_closed_star_for_every_incident_label_v1 : Prop :=
  ∀ {X I : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [Finite I]
    (K : Set X) (core : I → Set X) (parent : K → I → Set X),
    IsCompact K →
    (∀ i, IsClosed (core i)) →
    (∀ x : K, ∀ i, x.val ∈ core i → IsOpen (parent x i) ∧ x.val ∈ parent x i) →
    ∃ (N : ℕ) (W : Fin N → Set X) (center : Fin N → K),
      K ⊆ ⋃ b, W b ∧ (∀ b, IsOpen (W b)) ∧
      ∀ b i, (h4ClosedStar W b ∩ core i).Nonempty →
        (center b).val ∈ core i ∧ h4ClosedStar W b ⊆ parent (center b) i

end ProjectiveTwistorEinsteinGerms.Cards
end
