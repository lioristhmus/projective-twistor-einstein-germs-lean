module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The standard tractor (manuscript 534–548), pointwise algebra. With `I = (1, 0, -Λ/6)`,
`X = (0, 0, 1)`, `θ(w) = (0, w, 0)`: the zeroth-order part of the connection kills `I`
(`D I = 0` for the constant section), sends `X` to `θ(v)` (`D_v X = θ(v)`), and acts on `θ(w)`
by `(-g(v, w), Γ(v, w), -(Λ/6) g(v, w))`; in frame components `H(I, I) = -Λ/3`,
`H(X, X) = 0`, `H(I, X) = H(X, I) = 1`, `H(I, θ) = H(X, θ) = 0`, `H(θ(μ), θ(μ')) = η(μ, μ')`. -/
def T_4_tractor_canonical_algebra : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (x v w μ μ' : Point),
    trConn Λ g x v (trVec 1 0 (-Λ / 6)) = 0 ∧
    trConn Λ g x v (trVec 0 0 1) = trVec 0 v 0 ∧
    trConn Λ g x v (trVec 0 w 0) =
      trVec (-metricPair (g x) v w) (christoffelAction g x v w)
        (-(Λ / 6) * metricPair (g x) v w) ∧
    trForm (trVec 1 0 (-Λ / 6)) (trVec 1 0 (-Λ / 6)) = -Λ / 3 ∧
    trForm (trVec 0 0 1) (trVec 0 0 1) = 0 ∧
    trForm (trVec 1 0 (-Λ / 6)) (trVec 0 0 1) = 1 ∧
    trForm (trVec 0 0 1) (trVec 1 0 (-Λ / 6)) = 1 ∧
    trForm (trVec 1 0 (-Λ / 6)) (trVec 0 μ 0) = 0 ∧
    trForm (trVec 0 0 1) (trVec 0 μ 0) = 0 ∧
    trForm (trVec 0 μ 0) (trVec 0 μ' 0) = metricPair FixedTangent.metric μ μ'

end ProjectiveTwistorEinsteinGerms.Cards
