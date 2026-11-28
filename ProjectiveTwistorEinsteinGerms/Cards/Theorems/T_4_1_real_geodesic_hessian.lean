module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalAnalyticFormalRealization

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves Filter Matrix
open scoped Topology BigOperators

/-- Pointwise geodesic equation for a chart from a real-time geodesic. If `χ` is analytic
at `x` and, for real `t` near `1`, `χ(t x) = X t` where `X` (with velocity `V`) solves
`X'' = -Γ(X)(X', X')` near `t = 1`, then the second derivative of `χ` at `x` in the radial
direction is the geodesic acceleration:
`hessianAction χ x x = -Γ(χ x)(Dχ(x) x, Dχ(x) x)` componentwise. -/
def T_4_1_real_geodesic_hessian : Prop :=
  ∀ (χ : Point → Point) (Γ : Point → Index → Index → Index → ℂ) (x : Point)
    (X V : ℝ → Point),
    AnalyticAt ℂ χ x →
    (∀ᶠ t in 𝓝 (1 : ℝ), χ (((t : ℝ) : ℂ) • x) = X t) →
    (∀ᶠ t in 𝓝 (1 : ℝ), HasDerivAt X (V t) t ∧
      HasDerivAt V (fun m => -(∑ a : Index, ∑ b : Index,
        Γ (X t) a b m * V t a * V t b)) t) →
    ∀ p : Index, ActualGeodesicAcceleration.hessianAction χ x x p =
      -(∑ a : Index, ∑ b : Index, Γ (χ x) a b p *
        (ActualNonlinearMetricPullback.jacobian χ x *ᵥ x) a *
        (ActualNonlinearMetricPullback.jacobian χ x *ᵥ x) b)

end ProjectiveTwistorEinsteinGerms.Cards
