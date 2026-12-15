module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_normalized_jacobi_pair

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The normalized cosine and sine matrices and their velocities exist on
the full complex time disc of an arbitrary holomorphic screen source. -/
def T_5_3_normalized_jacobi_ode : Prop :=
  ∀ (T : ℝ) (R : ℂ → Matrix (Fin 2) (Fin 2) ℂ), 0 < T →
    (∀ i j, DifferentiableOn ℂ (fun t => R t i j) (Metric.ball 0 T)) →
    ∃ Y V Z W, IsNormalizedScreenJacobiPair T R Y V Z W

end ProjectiveTwistorEinsteinGerms.Cards
