module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_hausdorff_open_germ_restriction_v1

@[expose] public section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Topology

/-- The preimages of a supplied Hausdorff open subspace of the exact quotient give open
charts covering that subspace. The restricted relation is the original relation on the
two retained representatives; it is closed in the product of the restricted loci.
This does not assert that such a neighbourhood exists, or that the original quotient is T2. -/
def T_h_4c2d_hausdorff_open_germ_restriction_v1 : Prop :=
  ∀ (ι : Type) (A : ι → Type) [∀ i, TopologicalSpace (A i)] (r : Setoid (Sigma A)),
    IsOpenMap (Quotient.mk r) →
    (∀ i (x y : A i), r.r (Sigma.mk i x) (Sigma.mk i y) → x = y) →
    ∀ V : Set (Quotient r), IsOpen V → T2Space ↥V →
    (∀ i, IsOpen (h4c2dGermRestrictedLocusV1 r V i) ∧
      Topology.IsOpenEmbedding (h4c2dGermRestrictedChartV1 r V i)) ∧
    (∀ z : ↥V, ∃ (i : ι) (x : ↥(h4c2dGermRestrictedLocusV1 r V i)),
      h4c2dGermRestrictedChartV1 r V i x = z) ∧
    (∀ i j (x : ↥(h4c2dGermRestrictedLocusV1 r V i))
      (y : ↥(h4c2dGermRestrictedLocusV1 r V j)),
      h4c2dGermRestrictedChartV1 r V i x = h4c2dGermRestrictedChartV1 r V j y ↔
        r.r (Sigma.mk i x.val) (Sigma.mk j y.val)) ∧
    (∀ i j, IsClosed
      {w : ↥(h4c2dGermRestrictedLocusV1 r V i) × ↥(h4c2dGermRestrictedLocusV1 r V j) |
        r.r (Sigma.mk i w.1.val) (Sigma.mk j w.2.val)})

end ProjectiveTwistorEinsteinGerms.Cards
end
