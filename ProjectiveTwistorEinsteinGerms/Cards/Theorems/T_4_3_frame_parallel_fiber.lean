module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

/-- `DH = 0` and `DI = 0` along a `q`-fiber direction (manuscript 615, the derivative part of
Proposition 4.3's "`DH = DI = 0`"). On the incidence space `F` (points `p = (x, z)`), let the
frame `e k` read a bundle with chartwise form `Hc` and section `Ic` through a chart coordinate
map `c`, with `Hm x k l = H(e_k, e_l)` and `I = Σ ιI_k e_k` near `p`. If `(v, w)` is killed by
`dc` (a `q`-fiber direction) and `∂_{(v,w)} e_k = Σ_l A(v)_{lk} e_l` (the frame condition of
`IsRayFrameAt`), and the frame is independent at `p`, then
`∂_v Hm = A(v)ᵀ Hm + Hm A(v)` and `∂_v ιI + A(v) ιI = 0` at `x`. -/
def T_4_3_frame_parallel_fiber : Prop :=
  ∀ (Hc : (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ) (Ic : (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (c : MPt × (ℂ × ℂ) → (Fin 5 → ℂ)) (e : Fin 6 → MPt × (ℂ × ℂ) → (Fin 6 → ℂ))
    (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ιI : MPt → (Fin 6 → ℂ))
    (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ) (p : MPt × (ℂ × ℂ)) (v : MPt) (w : ℂ × ℂ),
    DifferentiableAt ℂ c p → (∀ a b, DifferentiableAt ℂ (fun y => Hc y a b) (c p)) →
    DifferentiableAt ℂ Ic (c p) → (∀ k, DifferentiableAt ℂ (e k) p) →
    (∀ k l, DifferentiableAt ℂ (fun y => Hm y k l) p.1) → DifferentiableAt ℂ ιI p.1 →
    LinearIndependent ℂ (fun k => e k p) →
    (∀ᶠ q in 𝓝 p, (∀ k l, Hm q.1 k l = bundleForm (Hc (c q)) (e k q) (e l q)) ∧
      Ic (c q) = ∑ k, ιI q.1 k • e k q) →
    fderiv ℂ c p (v, w) = 0 →
    (∀ k, fderiv ℂ (e k) p (v, w) = ∑ l, A p.1 l k v • e l p) →
    (∀ k l, fderiv ℂ (fun y => Hm y k l) p.1 v =
      ∑ m, (A p.1 m k v * Hm p.1 m l + Hm p.1 k m * A p.1 m l v)) ∧
    (∀ l, fderiv ℂ ιI p.1 v l + ∑ k, A p.1 l k v * ιI p.1 k = 0)

end ProjectiveTwistorEinsteinGerms.Cards
