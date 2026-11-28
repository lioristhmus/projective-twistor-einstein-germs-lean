module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_1_contact_lifts

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The exact contact fields of the chart (manuscript 702–712) satisfy
`[X_h, X_k] = X_{{h,k}}`: on an open set `U`, for `h`, `k`, `f` holomorphic on `U`,
`X_h(X_k f) − X_k(X_h f) = X_{{h,k}} f` at every point of `U`, with
`{h, k} = X_h k − h_{w⁰} k`. -/
def T_5_contact_field_commutator : Prop :=
  ∀ (U : Set P9Pt), IsOpen U → ∀ (h k f : P9Pt → ℂ),
    AnalyticOnNhd ℂ h U → AnalyticOnNhd ℂ k U → AnalyticOnNhd ℂ f U →
    ∀ x ∈ U, p9ContactField h (p9ContactField k f) x - p9ContactField k (p9ContactField h f) x =
      p9ContactField (p9Bracket h k) f x

end ProjectiveTwistorEinsteinGerms.Cards
