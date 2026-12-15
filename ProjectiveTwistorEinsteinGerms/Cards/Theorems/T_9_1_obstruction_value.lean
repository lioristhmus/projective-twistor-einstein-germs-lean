module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_1_contact_lifts

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- For the polynomial `M = 48 a^2 c (a + c)^2`, `c = r b + ζ s`, one has
`T ∂_s M = −288 r ζ a c (a + c)` everywhere (`eq:gg-mixed-nonclosure`). -/
def T_9_1_obstruction_value : Prop :=
  ∀ x : P9Pt,
    p9Obstruction
        (fun y => 48 * y 0 ^ 2 * (y 2 * y 1 + y 4 * y 3) * (y 0 + y 2 * y 1 + y 4 * y 3) ^ 2) x =
      -288 * x 2 * x 4 * x 0 * (x 2 * x 1 + x 4 * x 3) * (x 0 + x 2 * x 1 + x 4 * x 3)

end ProjectiveTwistorEinsteinGerms.Cards
