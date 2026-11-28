module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Taylor expansion on a disc: if `Y` is holomorphic for `|ε| < r`, then for `|z| < r`
the series `Σ_n z^n [ε^n] Y` converges to `Y z`. -/
def T_6_3_taylor_hasSum : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (Y : ℂ → E) (r : ℝ) (z : ℂ), DifferentiableOn ℂ Y (Metric.ball 0 r) → ‖z‖ < r →
      HasSum (fun n => z ^ n • ampTaylorCoeff Y n) (Y z)

end ProjectiveTwistorEinsteinGerms.Cards
