module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Cauchy tail of Theorem 6.3 (manuscript 1290–1297, 1304–1305): let `Y` take values in a
complex Banach space, be holomorphic for `|ε| < T_c` and continuous for `|ε| ≤ T_c`, and
satisfy `‖Y‖ ≤ M` on `|ε| = T_c`. For every `1 < T_* < T_c`, its Taylor series at `0`
converges at `ε = 1` to `Y(1)`, and the degree-`N` coefficient polynomial evaluated at one
satisfies `‖Y(1) − X_N(1)‖ ≤ M T_*^{-N-1} / (1 − T_*^{-1})`. -/
def T_6_3_cauchy_tail : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (Y : ℂ → E) (Tc Tstar M : ℝ),
    1 < Tstar → Tstar < Tc →
    DifferentiableOn ℂ Y (Metric.ball 0 Tc) → ContinuousOn Y (Metric.closedBall 0 Tc) →
    (∀ z : ℂ, ‖z‖ = Tc → ‖Y z‖ ≤ M) →
      HasSum (fun n => ampTaylorCoeff Y n) (Y 1) ∧
      ∀ N : ℕ, ‖Y 1 - ampTaylorPoly Y N 1‖ ≤ M * (Tstar ^ (N + 1))⁻¹ / (1 - Tstar⁻¹)

end ProjectiveTwistorEinsteinGerms.Cards
