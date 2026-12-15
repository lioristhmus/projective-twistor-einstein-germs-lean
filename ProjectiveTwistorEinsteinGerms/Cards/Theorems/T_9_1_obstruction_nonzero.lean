module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_1_contact_lifts

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The polynomial `r ζ a c (a + c)`, `c = r b + ζ s`, does not vanish identically on any
nonempty open subset of the overlap `r ζ ≠ 0`. -/
def T_9_1_obstruction_nonzero : Prop :=
  ∀ U : Set P9Pt, IsOpen U → U.Nonempty → U ⊆ p9Overlap →
    ∃ x ∈ U, x 2 * x 4 * x 0 * (x 2 * x 1 + x 4 * x 3) * (x 0 + x 2 * x 1 + x 4 * x 3) ≠ 0

end ProjectiveTwistorEinsteinGerms.Cards
