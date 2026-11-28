module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hilbert_contact

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Conservation of the Hilbert form along a variation of geodesics (manuscript 559–579; the
Jacobi field `J` of the variation `(δx, δk)` satisfies `g(γ', J) = const` when the variation
keeps `g(k, k)` fixed to first order). Let `g` be analytic, symmetric and nondegenerate on the
ball of radius `ρ₀ > R`, `γ` the geodesic flow on `‖x‖ < R`, `‖k‖ < K`, `‖t‖ < T`, jointly
analytic there, staying in the ball of radius `ρ₀`, with `g(γ', γ') = g_x(k, k)`. If the
derivative of `(x, k) ↦ g_x(k, k)` at `(x, k)` in the direction `(δx, δk)` is `0`, then for
`‖t‖ < T`: `g_{γ(t)}(γ'(t), DΓ(x, k, t)(δx, δk, 0)) = g_x(k, δx)`, where
`Γ(q) = γ q.1 q.2.1 q.2.2`. -/
def T_4_2_hilbert_jacobi : Prop :=
  ∀ (g : MetricField) (γ : Point → Point → ℂ → Point) (ρ₀ R K T : ℝ),
    (∀ y : Point, ‖y‖ < ρ₀ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧
      (∀ a b, g y a b = g y b a) ∧ (g y).det ≠ 0) →
    R < ρ₀ → IsGeodesicFlowOn g R K T γ →
    AnalyticOnNhd ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) (flowDom R K T) →
    (∀ (x k : Point) (t : ℂ), ‖x‖ < R → ‖k‖ < K → ‖t‖ < T → ‖γ x k t‖ < ρ₀) →
    (∀ (x k : Point) (t : ℂ), ‖x‖ < R → ‖k‖ < K → ‖t‖ < T →
      metricPair (g (γ x k t)) (deriv (γ x k) t) (deriv (γ x k) t) = metricPair (g x) k k) →
    ∀ (x k δx δk : Point), ‖x‖ < R → ‖k‖ < K →
      fderiv ℂ (fun p : Point × Point => metricPair (g p.1) p.2 p.2) (x, k) (δx, δk) = 0 →
      ∀ t : ℂ, ‖t‖ < T →
        metricPair (g (γ x k t)) (deriv (γ x k) t)
          (fderiv ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) (x, k, t) (δx, δk, 0)) =
        metricPair (g x) k δx

end ProjectiveTwistorEinsteinGerms.Cards
