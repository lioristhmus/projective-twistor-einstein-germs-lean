module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A holomorphic family on `|ε| < r` with `‖f ε‖ ≤ C |ε|^{N+1}` there has vanishing Taylor
coefficients `a_0, …, a_N` at `0`. -/
def T_6_jet_coeff_vanish_of_bound : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : ℂ → E) (N : ℕ) (r C : ℝ), 0 < r →
    DifferentiableOn ℂ f (Metric.ball 0 r) →
    (∀ ε ∈ Metric.ball (0 : ℂ) r, ‖f ε‖ ≤ C * ‖ε‖ ^ (N + 1)) →
      ∀ n ≤ N, ampTaylorCoeff f n = 0

end ProjectiveTwistorEinsteinGerms.Cards
