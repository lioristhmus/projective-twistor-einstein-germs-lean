module

public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Topology

/-- The original indexed chart of a supplied setoid quotient. -/
def h4c2dGermQuotientChartV1 {ι : Type} {A : ι → Type} (r : Setoid (Sigma A))
    (i : ι) (x : A i) : Quotient r :=
  Quotient.mk r (Sigma.mk i x)

/-- Keep exactly those representatives whose quotient image is in the supplied open germ. -/
def h4c2dGermRestrictedLocusV1 {ι : Type} {A : ι → Type} (r : Setoid (Sigma A))
    (V : Set (Quotient r)) (i : ι) : Set (A i) :=
  h4c2dGermQuotientChartV1 r i ⁻¹' V

/-- The original chart map, restricted in the source and codomain without new identifications. -/
def h4c2dGermRestrictedChartV1 {ι : Type} {A : ι → Type} (r : Setoid (Sigma A))
    (V : Set (Quotient r)) (i : ι) (x : ↥(h4c2dGermRestrictedLocusV1 r V i)) : ↥V :=
  ⟨h4c2dGermQuotientChartV1 r i x.val, x.property⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
