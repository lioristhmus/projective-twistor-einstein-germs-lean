module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

/-- The curvature of the standard tractor connection (manuscript 549): with the coordinate
connection matrix `A = trConn` near `x` (differentiable at `x`), `g` symmetric near `x` and
nondegenerate at `x`, the curvature kills `X = (0, 0, 1)` and maps `θ(u) = (0, u, 0)` to
`θ(R(v, w)u - (Λ/3)(g(w, u) v - g(v, u) w))`, where `R` is the raised coordinate curvature of `g`
(`raisedCurvature g g⁻¹`). -/
def T_4_tractor_curvature : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (x : Point) (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)),
    (g x).det ≠ 0 → (∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a) →
    (∀ᶠ y in 𝓝 x, ∀ (l k : Fin 6) (v : MPt), A y l k v = trConn Λ g y v (Pi.single k 1) l) →
    (∀ l k, DifferentiableAt ℂ (fun y => A y l k) x) →
    ∀ v w u : MPt,
      (rayCurv A x v w).mulVec (trVec 0 0 1) = 0 ∧
      (rayCurv A x v w).mulVec (trVec 0 u 0) = trVec 0 (fun m =>
        (∑ a, ∑ b, ∑ c, v a * w b * u c * raisedCurvature g
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a b c m) -
        Λ / 3 * (metricPair (g x) w u * v m - metricPair (g x) v u * w m)) 0

end ProjectiveTwistorEinsteinGerms.Cards
