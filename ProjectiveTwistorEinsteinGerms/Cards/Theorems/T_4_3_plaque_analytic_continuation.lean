module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- Fibrewise identities at affine time zero extend to a single common
neighbourhood of the family of short plaques. The radius in the original
fibrewise germ is allowed to depend on the ray parameter. -/
def T_4_3_plaque_analytic_continuation : Prop :=
  ∀ (y₀ : Fin 5 → ℂ) (f h : (Fin 5 → ℂ) → ℂ → Point),
    (∀ᶠ u in 𝓝 (y₀,(0 : ℂ)), AnalyticAt ℂ (f u.1) u.2 ∧ AnalyticAt ℂ (h u.1) u.2) →
    (∀ᶠ y in 𝓝 y₀, f y =ᶠ[𝓝 (0 : ℂ)] h y) →
    ∃ d : ℝ, 0 < d ∧ ∀ y ∈ Metric.ball y₀ d, ∀ t ∈ Metric.ball (0 : ℂ) d,
      f y t = h y t ∧ deriv (f y) t = deriv (h y) t

end ProjectiveTwistorEinsteinGerms.Cards

