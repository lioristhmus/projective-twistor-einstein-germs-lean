module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Cauchy estimate for one-variable holomorphic functions: if `f` is complex differentiable on
the open disk of radius `R'` about `c` and bounded by `K` on the closed disk of radius
`R < R'`, then `‖f^{(n)}(c)‖ ≤ n! K / R^n`. -/
def T_holo_iteratedDeriv_cauchy_bound : Prop :=
  ∀ (f : ℂ → ℂ) (c : ℂ) (R R' K : ℝ), 0 < R → R < R' →
    DifferentiableOn ℂ f (Metric.ball c R') →
    (∀ z ∈ Metric.closedBall c R, ‖f z‖ ≤ K) →
      ∀ n : ℕ, ‖iteratedDeriv n f c‖ ≤ (Nat.factorial n : ℝ) * K / R ^ n

end ProjectiveTwistorEinsteinGerms.Cards
