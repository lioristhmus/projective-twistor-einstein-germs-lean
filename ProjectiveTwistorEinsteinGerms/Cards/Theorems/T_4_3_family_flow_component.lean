module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- For the specified metric flow with holomorphically varying launches,
a marked position component has a joint C¹ germ and its affine-time
derivative at zero is the corresponding component of the true launch velocity. -/
def T_4_3_family_flow_component : Prop :=
  ∀ (g : MetricField) (γ : Point → Point → ℂ → Point) (R K T : ℝ),
    IsGeodesicFlowOn g R K T γ → 0 < T →
    ∀ (x k : (Fin 5 → ℂ) → Point) (y₀ : Fin 5 → ℂ) (p : Index),
      ‖x y₀‖ < R → ‖k y₀‖ < K →
      (∀ᶠ y in 𝓝 y₀, DifferentiableAt ℂ x y ∧ DifferentiableAt ℂ k y) →
      let H := fun u : (Fin 5 → ℂ) × ℂ => γ (x u.1) (k u.1) u.2 p
      ContDiffAt ℂ 1 H (y₀,0) ∧ H (y₀,0) = x y₀ p ∧
        deriv (fun t : ℂ => H (y₀,t)) 0 = k y₀ p

end ProjectiveTwistorEinsteinGerms.Cards

