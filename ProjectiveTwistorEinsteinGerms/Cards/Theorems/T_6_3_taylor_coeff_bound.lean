module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Coefficient Cauchy estimate on `|ε| = T` (manuscript 1304–1305): if `Y` is holomorphic
for `|ε| < T`, continuous for `|ε| ≤ T` and bounded by `M` on `|ε| = T`, then
`‖[ε^n] Y‖ ≤ M / T^n` for every `n`. -/
def T_6_3_taylor_coeff_bound : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (Y : ℂ → E) (T M : ℝ), 0 < T →
    DifferentiableOn ℂ Y (Metric.ball 0 T) → ContinuousOn Y (Metric.closedBall 0 T) →
    (∀ z : ℂ, ‖z‖ = T → ‖Y z‖ ≤ M) →
      ∀ n : ℕ, ‖ampTaylorCoeff Y n‖ ≤ M / T ^ n

end ProjectiveTwistorEinsteinGerms.Cards
