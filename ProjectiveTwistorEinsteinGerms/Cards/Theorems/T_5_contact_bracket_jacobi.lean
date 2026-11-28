module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_1_contact_lifts

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The contact bracket `{h, k} = X_h k − h_{w⁰} k` of the chart (manuscript 702–712) is a Lie
bracket on holomorphic functions on an open set `U`: it is antisymmetric and satisfies the
Jacobi identity `{h, {k, l}} + {k, {l, h}} + {l, {h, k}} = 0` at every point of `U`. -/
def T_5_contact_bracket_jacobi : Prop :=
  ∀ (U : Set P9Pt), IsOpen U → ∀ (h k l : P9Pt → ℂ),
    AnalyticOnNhd ℂ h U → AnalyticOnNhd ℂ k U → AnalyticOnNhd ℂ l U →
    ∀ x ∈ U, p9Bracket h k x = -p9Bracket k h x ∧
      p9Bracket h (p9Bracket k l) x + p9Bracket k (p9Bracket l h) x +
        p9Bracket l (p9Bracket h k) x = 0

end ProjectiveTwistorEinsteinGerms.Cards
