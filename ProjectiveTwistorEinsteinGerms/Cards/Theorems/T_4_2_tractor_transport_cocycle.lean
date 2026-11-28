module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_tractor_bundle

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

/-- Transport along the same geodesic composes (manuscript 600: exact cocycles). Under the
hypotheses of `T_4_2_tractor_transport_parallel`, if `‖x‖ < R`, `‖k‖ < K`, `‖τ‖ < T`, the point
`y = γ x k τ` has `‖y‖ < R`, the velocity `a γ'(τ)` has norm `< K`, `‖t‖ < T` and
`‖τ + a t‖ < T`, then `P y (a γ'(τ)) t · P x k τ = P x k (τ + a t)`. -/
def T_4_2_tractor_transport_cocycle : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (γ : Point → Point → ℂ → Point)
    (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (ρ₀ R K T : ℝ),
    (∀ y : Point, ‖y‖ < ρ₀ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧
      (∀ a b, g y a b = g y b a) ∧ (g y).det ≠ 0) →
    IsGeodesicFlowOn g R K T γ → IsTractorTransportOn Λ g R K T γ P →
    (∀ (x k : Point) (t : ℂ), ‖x‖ < R → ‖k‖ < K → ‖t‖ < T → ‖γ x k t‖ < ρ₀) →
    ∀ (x k : Point) (τ a : ℂ), ‖x‖ < R → ‖k‖ < K → ‖τ‖ < T →
      ‖γ x k τ‖ < R → ‖a • deriv (γ x k) τ‖ < K →
      ∀ t : ℂ, ‖t‖ < T → ‖τ + a * t‖ < T →
        P (γ x k τ) (a • deriv (γ x k) τ) t * P x k τ = P x k (τ + a * t)

end ProjectiveTwistorEinsteinGerms.Cards
