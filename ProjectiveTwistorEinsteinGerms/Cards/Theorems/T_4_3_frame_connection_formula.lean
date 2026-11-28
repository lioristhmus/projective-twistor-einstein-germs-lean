module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

/-- The connection formula of Proposition 4.3 (manuscript 619–623): in a reconstruction frame
with `DH = 0` and `DI = 0` at `x` and `H(I, θ) = H(X, θ) = 0` near `x` (N1), the covariant
derivative `D_v θ(w) = ∂_v (θ(w)) + A(v) θ(w)` of `θ(w) = D_w X` splits as
`D_v θ(w) = pr(D_v θ(w)) - g(v, w) I - (Λ/3) g(v, w) X`, with `g(v, w) = H(θ(v), θ(w))` and
`pr = rayProj`; equivalently `H(X, D_v θ(w)) = -g(v, w)` and `H(I, D_v θ(w)) = 0`. -/
def T_4_3_frame_connection_formula : Prop :=
  ∀ (Λ : ℂ) (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ιI ξ : MPt → (Fin 6 → ℂ))
    (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ) (x : MPt),
    (∀ k l, DifferentiableAt ℂ (fun y => Hm y k l) x) →
    DifferentiableAt ℂ ιI x → DifferentiableAt ℂ ξ x →
    (∀ w, DifferentiableAt ℂ (fun y => rayTheta A ξ y w) x) →
    (∀ v k l, fderiv ℂ (fun y => Hm y k l) x v =
      ∑ m, (A x m k v * Hm x m l + Hm x k m * A x m l v)) →
    (∀ v l, fderiv ℂ ιI x v l + ∑ k, A x l k v * ιI x k = 0) →
    (∀ᶠ y in 𝓝 x, ∀ w, bundleForm (Hm y) (ιI y) (rayTheta A ξ y w) = 0 ∧
      bundleForm (Hm y) (ξ y) (rayTheta A ξ y w) = 0) →
    ∀ v w : MPt,
      (fderiv ℂ (fun y => rayTheta A ξ y w) x v +
          fun l => ∑ k, A x l k v * rayTheta A ξ x w k) =
        rayProj Λ (Hm x) (ιI x) (ξ x)
            (fderiv ℂ (fun y => rayTheta A ξ y w) x v +
              fun l => ∑ k, A x l k v * rayTheta A ξ x w k) -
          bundleForm (Hm x) (rayTheta A ξ x v) (rayTheta A ξ x w) • ιI x -
          ((Λ / 3) * bundleForm (Hm x) (rayTheta A ξ x v) (rayTheta A ξ x w)) • ξ x

end ProjectiveTwistorEinsteinGerms.Cards
