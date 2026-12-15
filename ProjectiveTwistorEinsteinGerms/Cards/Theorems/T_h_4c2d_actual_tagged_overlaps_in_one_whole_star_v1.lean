module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set
open scoped Topology

/-- Apply the whole-star bound to intersections of actual tagged windows
of any fixed finite arity. Each tile is the intersection with its own
old tagged open window. At an actual common overlap, the closures of
every participating tile lie in the same assigned analytic parent. -/
def T_h_4c2d_actual_tagged_overlaps_in_one_whole_star_v1 : Prop :=
  ∀ {X I : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [Finite I]
    (K : Set X) (U core : I → Set X) (r : ℕ)
    (parent : K → (Fin r → I) → Set X),
    IsCompact K → (∀ i, IsOpen (U i) ∧ U i ⊆ core i ∧ IsClosed (core i)) →
    K ⊆ ⋃ i, U i →
    (∀ (x : K) (i : Fin r → I),
      (∀ k, x.val ∈ core (i k)) → IsOpen (parent x i) ∧ x.val ∈ parent x i) →
    ∃ (n : ℕ) (W : Fin n → Set X) (center : Fin n → K),
      let V : Fin n × I → Set X := fun a => W a.1 ∩ U a.2
      K ⊆ ⋃ a, V a ∧ (∀ a, IsOpen (V a)) ∧
      ∀ (a : Fin n × I) (t : Fin r → Fin n × I) (y : X),
        y ∈ V a → (∀ k, y ∈ V (t k)) →
        let tags := fun k => (t k).2
        (∀ k, (center a.1).val ∈ core (tags k)) ∧
        closure (V a) ⊆ parent (center a.1) tags ∧
        ∀ k, closure (V (t k)) ⊆ parent (center a.1) tags

end ProjectiveTwistorEinsteinGerms.Cards

end
