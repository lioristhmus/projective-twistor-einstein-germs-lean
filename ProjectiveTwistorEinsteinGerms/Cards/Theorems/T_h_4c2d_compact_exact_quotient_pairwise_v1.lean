module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_hausdorff_open_germ_restriction_v1
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- Use the original open projection, not a new quotient. The exact
chart self-identification gives Hausdorff local charts automatically.
Only separation of distinct retained classes above the same
parameter has to be proved in the original total space. -/
def T_h_4c2d_compact_exact_quotient_pairwise_v1 : Prop :=
  ∀ {ι : Type} {A : ι → Type} [∀ i, TopologicalSpace (A i)] [∀ i, T2Space (A i)]
    {P : Type} [TopologicalSpace P] [T2Space P]
    (r : Setoid (Sigma A)) (K : Set (Quotient r)) (π : Quotient r → P),
    IsCompact K → Continuous π → IsOpenMap (Quotient.mk r) →
    (∀ i (x y : A i), r.r (Sigma.mk i x) (Sigma.mk i y) → x = y) →
    (∀ x ∈ K, ∀ y ∈ K, x ≠ y → π x = π y →
      ∃ U V : Set (Quotient r), IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V) →
    ∃ W : Set (Quotient r), IsOpen W ∧ K ⊆ W ∧ T2Space ↥W

end ProjectiveTwistorEinsteinGerms.Cards

end
