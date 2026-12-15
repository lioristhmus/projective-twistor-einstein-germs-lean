module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_h1_faithful_separated_representative_v1
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- Read the faithful representative from the ordinary inverse charts of
the supplied H.1 separated relative contact germ. Chart compatibility is
in the original quotient and the covered classes are the original ones. -/
def T_h_4c2d_original_coordinates_supply_faithful_germ_v1 : Prop :=
  ∀ {ι Z : Type} {A : ι → Type} [TopologicalSpace Z] [T2Space Z]
    [∀ i, TopologicalSpace (A i)] (r : Setoid (Sigma A)) (K : Set (Quotient r))
    (chart : ι → Set Z) (cap : ∀ i, Set (A i))
    (coord : ∀ i, ↥(chart i) ≃ₜ ↥(cap i)),
    (∀ i, IsOpen (chart i)) → (∀ i, IsOpen (cap i)) →
    (∀ i j (y : ↥(chart i)) (z : ↥(chart j)),
      y.val = z.val ↔ r.r (Sigma.mk i (coord i y).val) (Sigma.mk j (coord j z).val)) →
    (∀ w ∈ K, ∃ (i : ι) (y : ↥(chart i)),
      h4c2dGermQuotientChartV1 r i (coord i y).val = w) →
    Nonempty (H1FaithfulSeparatedRepresentativeV1 r K Z)

end ProjectiveTwistorEinsteinGerms.Cards

end
