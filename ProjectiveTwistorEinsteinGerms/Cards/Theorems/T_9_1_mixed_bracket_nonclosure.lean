module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_1_contact_lifts

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Proposition 9.1 (manuscript 1721–1723). (1) The sum of the two bare contact-lift
subspaces is not closed under the contact bracket, even locally on the overlap `r ζ ≠ 0`:
on every nonempty open subset `U` of the overlap, the positive lift `h_+(F)` and the negative
lift `h_-(G)` of the manuscript's witnesses `F = a^4/ζ`, `G = e^4/r` (both are
`y ↦ y_0^4 / y_2` in their own base charts) lie in the two lift spaces over `U`, and their
bracket is not a sum of a positive and a negative lift on `U`. (2) Negative self-brackets
close: on every open set, the bracket of two negative lifts is again a negative lift.
(3) The formula for negative self-brackets (`eq:gg-negative-self-bracket`): for `G, K`
holomorphic on an open `V` of the dual chart, `B(G, K) = G_s K_e − G_e K_s` is holomorphic
on `V` and `{h_-(G), h_-(K)} = h_-(B(G, K))` at every point whose dual chart image lies in
`V`. -/
def T_9_1_mixed_bracket_nonclosure : Prop :=
  (∀ U : Set P9Pt, IsOpen U → U.Nonempty → U ⊆ p9Overlap →
      p9PosLift (fun y => y 0 ^ 4 / y 2) ∈ p9PosLiftSpace U ∧
      p9NegLift (fun y => y 0 ^ 4 / y 2) ∈ p9NegLiftSpace U ∧
      p9Bracket (p9PosLift (fun y => y 0 ^ 4 / y 2)) (p9NegLift (fun y => y 0 ^ 4 / y 2)) ∉
        p9LiftSum U) ∧
  (∀ U : Set P9Pt, IsOpen U → ∀ h ∈ p9NegLiftSpace U, ∀ k ∈ p9NegLiftSpace U,
      p9Bracket h k ∈ p9NegLiftSpace U) ∧
  (∀ (V : Set P9Base) (G K : P9Base → ℂ), IsOpen V → AnalyticOnNhd ℂ G V →
    AnalyticOnNhd ℂ K V →
      AnalyticOnNhd ℂ (p9NegSelfBracket G K) V ∧
        ∀ x : P9Pt, p9NegChart x ∈ V →
          p9Bracket (p9NegLift G) (p9NegLift K) x = p9NegLift (p9NegSelfBracket G K) x)

end ProjectiveTwistorEinsteinGerms.Cards
