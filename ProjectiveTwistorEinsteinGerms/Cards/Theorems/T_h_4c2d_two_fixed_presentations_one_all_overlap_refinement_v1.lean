module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import Mathlib.Topology.Compactness.LocallyCompact

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set
open scoped Topology

/-- Restrict two fixed finite presentations over the same retained compact
core, simultaneously for every ordered overlap of the prescribed arity.
The genuine local input is an assigned parent near each retained point
for every tuple of original labels active there. The chosen open tiles
are not assumed to be subsets of K; their full closures lie in the parent. -/
def T_h_4c2d_two_fixed_presentations_one_all_overlap_refinement_v1 : Prop :=
  ∀ {X A B : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [Finite A] [Finite B]
    (K : Set X) (S : A → Set X) (T : B → Set X) (r : ℕ)
    (parent : K → (Fin r → A × B) → Set X),
    IsCompact K → (∀ a, IsOpen (S a)) → (∀ b, IsOpen (T b)) →
    K ⊆ ⋃ a, S a → K ⊆ ⋃ b, T b →
    (∀ (x : K) (i : Fin r → A × B),
      (∀ k, x.val ∈ S (i k).1 ∩ T (i k).2) → IsOpen (parent x i) ∧ x.val ∈ parent x i) →
    ∃ (n : ℕ) (V : Fin n × (A × B) → Set X) (center : Fin n → K),
      K ⊆ ⋃ a, V a ∧ (∀ a, IsOpen (V a) ∧ closure (V a) ⊆ S a.2.1 ∩ T a.2.2) ∧
      ∀ (a : Fin n × (A × B)) (t : Fin r → Fin n × (A × B)) (y : X),
        y ∈ V a → (∀ k, y ∈ V (t k)) →
        let tags := fun k => (t k).2
        (∀ k, (center a.1).val ∈ S (tags k).1 ∩ T (tags k).2) ∧
        closure (V a) ⊆ parent (center a.1) tags ∧
        ∀ k, closure (V (t k)) ⊆ parent (center a.1) tags

end ProjectiveTwistorEinsteinGerms.Cards

end
