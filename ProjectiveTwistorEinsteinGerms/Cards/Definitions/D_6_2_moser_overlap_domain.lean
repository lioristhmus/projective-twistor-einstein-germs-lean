module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_1_contact_lifts

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

set_option autoImplicit false

/-- Source of the parameter slice of a Moser chart, restricted to points
whose forward images lie in the domain of its chosen inverse. -/
def moserChartSource {E : Type} (M : E × P9Pt → P9Pt)
    (source target : Set (E × P9Pt)) (p : E) : Set P9Pt :=
  {x | (p,x) ∈ source ∧ (p,M (p,x)) ∈ target}

/-- The overlap of two Moser chart slices imposes the source gate, the
physical overlap and the image of the target gate. -/
def moserConjugateOverlap {ι : Type} (V O : ι → Set P9Pt) (φ M : P9Pt → P9Pt)
    (i j : ι) (targetChart : P9Pt → P9Pt) : Set P9Pt :=
  {x | x ∈ V i ∧ M x ∈ O j ∧ φ (M x) ∈ targetChart '' V j}

end ProjectiveTwistorEinsteinGerms.Cards
