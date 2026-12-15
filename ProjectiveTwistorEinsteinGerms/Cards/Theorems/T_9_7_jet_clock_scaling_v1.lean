module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Substituting the physical clock \(a=t\varepsilon\) and multiplying
by the clock derivative \(\varepsilon\) restores the one amplitude order
needed after differentiating an order-\(N+1\) jet. -/
def T_9_7_jet_clock_scaling_v1 : Prop :=
  ∀ (N : ℕ) (f g : ℂ → ℂ),
    AnalyticAt ℂ f 0 → AnalyticAt ℂ g 0 → jetTrunc N f = jetTrunc N g →
    ∀ t : ℂ,
      jetTrunc (N + 1) (fun ε => ε * f (t * ε)) =
        jetTrunc (N + 1) (fun ε => ε * g (t * ε))

end ProjectiveTwistorEinsteinGerms.Cards

end
