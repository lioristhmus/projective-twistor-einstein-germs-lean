module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Restarting the geodesic flow along the same ray (manuscript 594: transitions are hits along
the same short ray). Let `g` be analytic with nonzero determinant on the ball of radius `ρ₀`,
and `γ` the geodesic flow of `g` on `‖x‖ < R`, `‖k‖ < K`, `‖t‖ < T`, staying in that ball.
If `‖x‖ < R`, `‖k‖ < K`, `‖τ‖ < T`, and the point `x' = γ x k τ` and the rescaled velocity
`k' = a γ'(τ)` satisfy `‖x'‖ < R`, `‖k'‖ < K`, then `γ x' k' t = γ x k (τ + a t)` and
`γ'_{x', k'}(t) = a γ'_{x, k}(τ + a t)` whenever `‖t‖ < T` and `‖τ + a t‖ < T`. -/
def T_4_2_flow_reparam : Prop :=
  ∀ (g : MetricField) (γ : Point → Point → ℂ → Point) (ρ₀ R K T : ℝ),
    (∀ y : Point, ‖y‖ < ρ₀ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧ (g y).det ≠ 0) →
    IsGeodesicFlowOn g R K T γ →
    (∀ (x k : Point) (t : ℂ), ‖x‖ < R → ‖k‖ < K → ‖t‖ < T → ‖γ x k t‖ < ρ₀) →
    ∀ (x k : Point) (τ a : ℂ), ‖x‖ < R → ‖k‖ < K → ‖τ‖ < T →
      ‖γ x k τ‖ < R → ‖a • deriv (γ x k) τ‖ < K →
      ∀ t : ℂ, ‖t‖ < T → ‖τ + a * t‖ < T →
        γ (γ x k τ) (a • deriv (γ x k) τ) t = γ x k (τ + a * t) ∧
        deriv (γ (γ x k τ) (a • deriv (γ x k) τ)) t = a • deriv (γ x k) (τ + a * t)

end ProjectiveTwistorEinsteinGerms.Cards
