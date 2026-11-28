module

public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves
open scoped BigOperators

/-- Gram matrices under a near-identity linear map. If `L : Point →L[ℂ] Point` satisfies
`‖L - id‖ ≤ 1/2` (operator norm for the sup norm), `G` is invertible and the entries of `G`
and `G⁻¹` are bounded by `K`, then with `J` the matrix of `L`, `Jᵀ G J` is invertible and
the entries of `Jᵀ G J` and of its inverse are bounded by `64 K`. -/
def T_4_1_pullback_near_identity_bounds : Prop :=
  ∀ (K : ℝ) (L : Point →L[ℂ] Point) (G : Matrix Index Index ℂ),
    ‖L - ContinuousLinearMap.id ℂ Point‖ ≤ 1 / 2 → G.det ≠ 0 →
    (∀ a b, ‖G a b‖ ≤ K ∧ ‖G⁻¹ a b‖ ≤ K) →
    ((LinearMap.toMatrix' L.toLinearMap).transpose * G *
        LinearMap.toMatrix' L.toLinearMap).det ≠ 0 ∧
      ∀ a b,
        ‖((LinearMap.toMatrix' L.toLinearMap).transpose * G *
          LinearMap.toMatrix' L.toLinearMap) a b‖ ≤ 64 * K ∧
        ‖((LinearMap.toMatrix' L.toLinearMap).transpose * G *
          LinearMap.toMatrix' L.toLinearMap)⁻¹ a b‖ ≤ 64 * K

end ProjectiveTwistorEinsteinGerms.Cards
