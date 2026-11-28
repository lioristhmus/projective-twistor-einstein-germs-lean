module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- If `f, g` are holomorphic on `|ε| < r` and `‖f ε − g ε‖ ≤ C |ε|^{N+1}` there, then
`j_ε^N f = j_ε^N g`. -/
def T_6_jet_trunc_eq_of_bound : Prop :=
  ∀ (N : ℕ) (f g : ℂ → ℂ) (r C : ℝ), 0 < r →
    DifferentiableOn ℂ f (Metric.ball 0 r) → DifferentiableOn ℂ g (Metric.ball 0 r) →
    (∀ ε ∈ Metric.ball (0 : ℂ) r, ‖f ε - g ε‖ ≤ C * ‖ε‖ ^ (N + 1)) →
      jetTrunc N f = jetTrunc N g

end ProjectiveTwistorEinsteinGerms.Cards
