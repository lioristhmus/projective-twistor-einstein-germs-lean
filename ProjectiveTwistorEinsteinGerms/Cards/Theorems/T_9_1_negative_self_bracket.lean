module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_1_contact_lifts

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Negative self-bracket (`eq:gg-negative-self-bracket`). If `G, K` are holomorphic on an
open `V` of the dual chart, then at every point whose dual chart image lies in `V`,
`{h_-(G), h_-(K)} = h_-(B(G, K))` with `B(G, K) = G_s K_e − G_e K_s`, and `B(G, K)` is
holomorphic on `V`. -/
def T_9_1_negative_self_bracket : Prop :=
  ∀ (V : Set P9Base) (G K : P9Base → ℂ), IsOpen V → AnalyticOnNhd ℂ G V →
    AnalyticOnNhd ℂ K V →
      AnalyticOnNhd ℂ (p9NegSelfBracket G K) V ∧
        ∀ x : P9Pt, p9NegChart x ∈ V →
          p9Bracket (p9NegLift G) (p9NegLift K) x = p9NegLift (p9NegSelfBracket G K) x

end ProjectiveTwistorEinsteinGerms.Cards
