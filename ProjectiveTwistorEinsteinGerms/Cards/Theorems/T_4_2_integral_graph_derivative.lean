module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Topology Filter


/-- In a genuine free-coordinate chart on an affine geodesic the lifted
representative is parallel along the reparametrized immersed base curve.
The derivative of its free coordinate is one. -/
def T_4_2_integral_graph_derivative : Prop :=
  ∀ (g : MetricField) (f : ℂ → Point) (θ : ℂ → ℂ) (u : ℂ) (p : Index),
    AnalyticAt ℂ f (θ u) → AnalyticAt ℂ θ u →
    HasDerivAt (deriv f) (-christoffelAction g (f (θ u)) (deriv f (θ u)) (deriv f (θ u))) (θ u) →
    (∀ᶠ y in 𝓝 u, f (θ y) p = y) →
    let c := fun y => f (θ y)
    let k := fun y => deriv f (θ y)
    AnalyticAt ℂ c u ∧ AnalyticAt ℂ k u ∧ deriv c u p = 1 ∧ deriv c u ≠ 0 ∧
      deriv c u = deriv θ u • k u ∧ deriv k u + christoffelAction g (c u) (deriv c u) (k u) = 0
end ProjectiveTwistorEinsteinGerms.Cards
