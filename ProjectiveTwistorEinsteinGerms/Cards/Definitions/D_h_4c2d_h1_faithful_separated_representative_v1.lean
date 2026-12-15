module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_hausdorff_open_germ_restriction_v1

@[expose] public section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Topology

/-- A faithful local representative of the actual retained contact germ:
open neighborhoods in the original chart domains are embedded in one
Hausdorff space, and their identifications agree exactly with the old quotient.
The supplied retained points are covered without enlarging their equivalence
relation or requiring unused parts of the old charts to be Hausdorff. -/
structure H1FaithfulSeparatedRepresentativeV1 {ι : Type} {A : ι → Type}
    [∀ i, TopologicalSpace (A i)] (r : Setoid (Sigma A)) (K : Set (Quotient r))
    (Z : Type) [TopologicalSpace Z] where
  cap : ∀ i, Set (A i)
  cap_open : ∀ i, IsOpen (cap i)
  e : ∀ i, ↥(cap i) → Z
  open_embedding : ∀ i, Topology.IsOpenEmbedding (e i)
  exact_graph : ∀ i j (x : ↥(cap i)) (y : ↥(cap j)),
    e i x = e j y ↔ r.r (Sigma.mk i x.val) (Sigma.mk j y.val)
  retains : ∀ z ∈ K, ∃ (i : ι) (x : ↥(cap i)), h4c2dGermQuotientChartV1 r i x.val = z

end ProjectiveTwistorEinsteinGerms.Cards
end
