module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Transformation of the connection matrix under a change of frame, along one direction
(manuscript 613–615): let `e`, `e'` be families of six vector functions of `(x, z)` with
`e'_k = Σ_l M_{lk}(x) e_l` near `p`, where `e` is differentiable at `p` with independent values
there and the entries of `M` are differentiable at `p.1`. If, in the direction `(v, w)`,
`de_k = Σ_l A(v)_{lk} e_l` and `de'_k = Σ_l A'(v)_{lk} e'_l` at `p`, then
`M A'(v) = A(v) M + ∂_v M` at `p.1` (matrices `A(v)_{lk} = A p.1 l k v`). -/
def T_4_3_frame_change_fiber : Prop :=
  ∀ (e e' : Fin 6 → MPt × (ℂ × ℂ) → (Fin 6 → ℂ)) (M : MPt → Matrix (Fin 6) (Fin 6) ℂ)
    (A A' : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (p : MPt × (ℂ × ℂ)) (v : MPt) (w : ℂ × ℂ),
    (∀ k, DifferentiableAt ℂ (e k) p) → (∀ l k, DifferentiableAt ℂ (fun y => M y l k) p.1) →
    LinearIndependent ℂ (fun k => e k p) →
    (∀ᶠ q in nhds p, ∀ k, e' k q = ∑ l, M q.1 l k • e l q) →
    (∀ k, fderiv ℂ (e k) p (v, w) = ∑ l, A p.1 l k v • e l p) →
    (∀ k, fderiv ℂ (e' k) p (v, w) = ∑ l, A' p.1 l k v • e' l p) →
    M p.1 * Matrix.of (fun m k => A' p.1 m k v) =
      Matrix.of (fun l m => A p.1 l m v) * M p.1 +
        Matrix.of (fun l k => fderiv ℂ (fun y => M y l k) p.1 v)

end ProjectiveTwistorEinsteinGerms.Cards
