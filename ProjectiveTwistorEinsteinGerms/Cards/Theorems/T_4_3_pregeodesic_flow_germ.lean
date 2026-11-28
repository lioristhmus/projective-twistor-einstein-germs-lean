module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- Proposition 4.3(ii), line 642. For the specified geodesic flow of the same metric,
a regular holomorphic pregeodesic agrees locally, with its velocity, with the flow
launched at its own initial position and velocity after a normalized biholomorphic
change of time. The inverse relation gives the opposite inclusion of curve germs. -/
def T_4_3_pregeodesic_flow_germ : Prop :=
  ∀ (g : MetricField) (γ : Point → Point → ℂ → Point) (ρ R K T : ℝ)
    (c : ℂ → Point) (s : ℂ),
    (∀ y : Point, ‖y‖ < ρ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧
      (g y).det ≠ 0) → IsGeodesicFlowOn g R K T γ →
    ‖c s‖ < ρ → ‖c s‖ < R → ‖deriv c s‖ < K → 0 < T →
    AnalyticAt ℂ c s → deriv c s ≠ 0 →
    (∀ᶠ r in 𝓝 s, ∃ a : ℂ, deriv (deriv c) r +
      christoffelAction g (c r) (deriv c r) (deriv c r) = a • deriv c r) →
    let f := γ (c s) (deriv c s)
    ∃ k τ σ : ℂ → ℂ, AnalyticAt ℂ k s ∧ AnalyticAt ℂ τ s ∧ AnalyticAt ℂ σ 0 ∧
      τ s = 0 ∧ deriv τ s = 1 ∧ σ 0 = s ∧
      (∀ᶠ r in 𝓝 s, σ (τ r) = r ∧ ‖τ r‖ < T ∧ deriv τ r ≠ 0 ∧
        HasDerivAt (deriv τ) (k r * deriv τ r) r ∧
        deriv (deriv c) r + christoffelAction g (c r) (deriv c r) (deriv c r) =
          k r • deriv c r ∧ c r = f (τ r) ∧ deriv c r = deriv τ r • deriv f (τ r)) ∧
      (∀ᶠ t in 𝓝 (0 : ℂ), τ (σ t) = t ∧ f t = c (σ t))

end ProjectiveTwistorEinsteinGerms.Cards
