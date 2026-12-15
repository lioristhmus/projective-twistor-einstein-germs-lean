module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- In a possibly non-Hausdorff ambient, if each retained point has a
Hausdorff open chart and all distinct retained pairs separate in that same
ambient, compactness gives one Hausdorff open germ containing the entire
retained set. No separation of unused raw chart points is required. -/
def T_h_4c2d_compact_pairwise_separated_open_germ_v1 : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (K : Set X),
    IsCompact K →
    (∀ x ∈ K, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ T2Space ↥U) →
    (∀ x ∈ K, ∀ y ∈ K, x ≠ y →
      ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V) →
    ∃ W : Set X, IsOpen W ∧ K ⊆ W ∧ T2Space ↥W

end ProjectiveTwistorEinsteinGerms.Cards

end
