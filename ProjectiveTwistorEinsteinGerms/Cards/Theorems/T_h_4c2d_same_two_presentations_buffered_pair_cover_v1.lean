module

public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- Cover the exact same compact retained locus by a closed shrinking of
two already fixed finite open presentations. Each new pair is attached
to both of its original labels and retains the original open parents.
This is topological; simultaneous operator, root and Real readbacks
on these open neighborhoods are separate. -/
def T_h_4c2d_same_two_presentations_buffered_pair_cover_v1 : Prop :=
  ∀ {X A B : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [Finite A] [Finite B]
    (K : Set X) (S : A → Set X) (T : B → Set X),
    IsCompact K → (∀ a, IsOpen (S a)) → (∀ b, IsOpen (T b)) →
    K ⊆ ⋃ a, S a → K ⊆ ⋃ b, T b →
    ∃ (S' : A → Set X) (T' : B → Set X),
      (∀ a, IsOpen (S' a) ∧ closure (S' a) ⊆ S a) ∧
      (∀ b, IsOpen (T' b) ∧ closure (T' b) ⊆ T b) ∧
      let U := fun ab : A × B => S' ab.1 ∩ T' ab.2
      let C := fun ab : A × B => K ∩ closure (U ab)
      K ∩ (⋃ ab, U ab) = K ∧
      (∀ ab, IsOpen (U ab) ∧ IsCompact (C ab) ∧ closure (U ab) ⊆ S ab.1 ∩ T ab.2) ∧
      K ∩ (⋃ ab, C ab) = K

end ProjectiveTwistorEinsteinGerms.Cards

end
