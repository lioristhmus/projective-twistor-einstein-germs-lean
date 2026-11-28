module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- Conservation of `g(γ', γ')` along the geodesic flow (Levi-Civita compatibility of the
Christoffel symbols; used for the null directions of manuscript 581–596). If `g` is analytic,
symmetric and nondegenerate on the ball of radius `ρ₀`, `γ` is the geodesic flow of `g` on
`‖x‖ < r`, `‖k‖ < K`, `‖t‖ < Tm`, and these geodesics stay in that ball, then
`g_{γ(t)}(γ'(t), γ'(t)) = g_x(k, k)` for all such `x, k, t`. -/
def T_4_2_geodesic_metric_conservation : Prop :=
  ∀ (g : MetricField) (ρ₀ r K Tm : ℝ) (γ : Point → Point → ℂ → Point),
    (∀ y : Point, ‖y‖ < ρ₀ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧
      (∀ a b, g y a b = g y b a) ∧ (g y).det ≠ 0) →
    IsGeodesicFlowOn g r K Tm γ →
    (∀ (x k : Point) (t : ℂ), ‖x‖ < r → ‖k‖ < K → ‖t‖ < Tm → ‖γ x k t‖ < ρ₀) →
    ∀ (x k : Point) (t : ℂ), ‖x‖ < r → ‖k‖ < K → ‖t‖ < Tm →
      metricPair (g (γ x k t)) (deriv (γ x k) t) (deriv (γ x k) t) = metricPair (g x) k k

end ProjectiveTwistorEinsteinGerms.Cards
