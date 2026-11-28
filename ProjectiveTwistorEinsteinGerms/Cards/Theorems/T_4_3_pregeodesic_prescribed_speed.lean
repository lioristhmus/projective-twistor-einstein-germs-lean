module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- A prescribed admissible nonzero launch factor yields the velocity-matched
germ for the specified metric flow. This permits using an actual canonical
hit chart's normalized velocity as the launch, independently of the speed
of the given source fibre parametrization. -/
def T_4_3_pregeodesic_prescribed_speed : Prop :=
  ∀ (g : MetricField) (γ : Point → Point → ℂ → Point) (ρ R K T : ℝ)
    (c : ℂ → Point) (s : ℂ),
    (∀ y : Point, ‖y‖ < ρ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧
      (g y).det ≠ 0) → IsGeodesicFlowOn g R K T γ →
    ‖c s‖ < ρ → ‖c s‖ < R → 0 < T →
    AnalyticAt ℂ c s → deriv c s ≠ 0 →
    (∀ᶠ r in 𝓝 s, ∃ a : ℂ, deriv (deriv c) r +
      christoffelAction g (c r) (deriv c r) (deriv c r) = a • deriv c r) →
    ∀ a : ℂ, a ≠ 0 → ‖a • deriv c s‖ < K →
      let f := γ (c s) (a • deriv c s)
      ∃ τ σ : ℂ → ℂ, AnalyticAt ℂ τ s ∧ AnalyticAt ℂ σ 0 ∧
        τ s = 0 ∧ deriv τ s = a⁻¹ ∧ σ 0 = s ∧
        (∀ᶠ r in 𝓝 s, σ (τ r) = r ∧ ‖τ r‖ < T ∧ deriv τ r ≠ 0 ∧
          c r = f (τ r) ∧ deriv c r = deriv τ r • deriv f (τ r)) ∧
        (∀ᶠ t in 𝓝 (0 : ℂ), τ (σ t) = t ∧ f t = c (σ t))

end ProjectiveTwistorEinsteinGerms.Cards
