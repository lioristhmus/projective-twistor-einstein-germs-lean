module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_1_contact_lifts

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The explicit mixed bracket (proof of Proposition 9.1, manuscript 1731–1740). On the
overlap `r ζ ≠ 0`, with `F = a^4/ζ` and `G = e^4/r` (both are `y ↦ y_0^4 / y_2` in their
own base charts), `h_+(F) = −4 r a^3/ζ`, `h_-(G) = −4 ζ (a + c)^3 / r` with `c = r b + ζ s`,
and `{h_+(F), h_-(G)} = 48 a^2 c (a + c)^2`. -/
def T_9_1_explicit_bracket : Prop :=
  ∀ x ∈ p9Overlap,
    p9PosLift (fun y => y 0 ^ 4 / y 2) x = -4 * x 2 * x 0 ^ 3 / x 4 ∧
    p9NegLift (fun y => y 0 ^ 4 / y 2) x =
      -4 * x 4 * (x 0 + x 2 * x 1 + x 4 * x 3) ^ 3 / x 2 ∧
    p9Bracket (p9PosLift (fun y => y 0 ^ 4 / y 2)) (p9NegLift (fun y => y 0 ^ 4 / y 2)) x =
      48 * x 0 ^ 2 * (x 2 * x 1 + x 4 * x 3) * (x 0 + x 2 * x 1 + x 4 * x 3) ^ 2

end ProjectiveTwistorEinsteinGerms.Cards
