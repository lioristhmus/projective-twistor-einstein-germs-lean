module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent Filter
open scoped Topology

/-- A regular surface of projective null directions determines its
tangent hyperplane. The homogeneous radial direction and the two
derivatives are computed from the same normalized velocity map. -/
def T_4_3_projective_tangent_hyperplane : Prop :=
  ∀ (V : (ℂ × ℂ) → MPt) (r : MPt → (ℂ × ℂ)) (z : ℂ × ℂ) (p : Index)
    (A B : MPt →ₗ[ℂ] ℂ),
    DifferentiableAt ℂ V z → DifferentiableAt ℂ r (V z) →
    (∀ᶠ w in 𝓝 z, r (V w) = w ∧ V w p = 1) →
    A ≠ 0 → B ≠ 0 → A (V z) = 0 → B (V z) = 0 →
    (∀ u, A (fderiv ℂ V z u) = 0 ∧ B (fderiv ℂ V z u) = 0) →
    ∃ μ : ℂ, μ ≠ 0 ∧ ∀ v, B v = μ * A v

end ProjectiveTwistorEinsteinGerms.Cards
