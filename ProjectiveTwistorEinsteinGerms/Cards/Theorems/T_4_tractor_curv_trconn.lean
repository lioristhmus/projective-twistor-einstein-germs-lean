module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

/-- The curvature of the coordinate tractor connection on a constant tractor `z`: if near `x`
the connection matrix is `A y l k v = (trConn Λ g y v e_k)_l` and `A` is differentiable at
`x`, then `F^D(v, w) z = ∂_v(trConn_w z) - ∂_w(trConn_v z) + trConn_v(trConn_w z)
- trConn_w(trConn_v z)` componentwise. -/
def T_4_tractor_curv_trconn : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (x : Point) (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)),
    (∀ᶠ y in 𝓝 x, ∀ (l k : Fin 6) (v : MPt), A y l k v = trConn Λ g y v (Pi.single k 1) l) →
    (∀ l k, DifferentiableAt ℂ (fun y => A y l k) x) →
    ∀ (v w : MPt) (z : Fin 6 → ℂ) (l : Fin 6),
      (rayCurv A x v w).mulVec z l =
        fderiv ℂ (fun y => trConn Λ g y w z l) x v - fderiv ℂ (fun y => trConn Λ g y v z l) x w +
          trConn Λ g x v (trConn Λ g x w z) l - trConn Λ g x w (trConn Λ g x v z) l

end ProjectiveTwistorEinsteinGerms.Cards
