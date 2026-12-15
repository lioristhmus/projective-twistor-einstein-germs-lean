module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import Mathlib.Topology.Compactness.LocallyCompact

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set
open scoped Topology

/-- A finite cover of K whose closed stars each lie in one of the
prescribed parents. No metric or common global coordinate chart. -/
def T_h_4c2d_topological_closed_star_without_metric_v1 : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (K : Set X) (P : K → Set X),
    IsCompact K → (∀ x : K, IsOpen (P x) ∧ x.val ∈ P x) →
    ∃ (N : ℕ) (W : Fin N → Set X) (center : Fin N → K),
      K ⊆ ⋃ b, W b ∧ (∀ b, IsOpen (W b)) ∧
      ∀ b, IsCompact (h4ClosedStar W b) ∧ h4ClosedStar W b ⊆ P (center b)

end ProjectiveTwistorEinsteinGerms.Cards
end
