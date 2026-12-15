module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_h1_faithful_separated_representative_v1

@[expose] public section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Topology

/-- The union of the old quotient images of the supplied local caps is one
open separated neighborhood of all retained points. Its open embedding
extends precisely the supplied chart embeddings, not a reselected chart. -/
def T_h_4c2d_h1_faithful_separated_representative_v1 : Prop :=
  ∀ {ι : Type} {A : ι → Type} [∀ i, TopologicalSpace (A i)]
    (r : Setoid (Sigma A)), IsOpenMap (Quotient.mk r) →
    ∀ (K : Set (Quotient r)) {Z : Type} [TopologicalSpace Z] [T2Space Z]
      (P : H1FaithfulSeparatedRepresentativeV1 r K Z),
    let W : Set (Quotient r) :=
      ⋃ i, Set.range (fun x : ↥(P.cap i) => h4c2dGermQuotientChartV1 r i x.val)
    IsOpen W ∧ K ⊆ W ∧ T2Space ↥W ∧
    ∃ e : ↥W → Z, Topology.IsOpenEmbedding e ∧
      ∀ i (x : ↥(P.cap i)) (hx : h4c2dGermQuotientChartV1 r i x.val ∈ W),
        e ⟨h4c2dGermQuotientChartV1 r i x.val, hx⟩ = P.e i x

end ProjectiveTwistorEinsteinGerms.Cards
end
