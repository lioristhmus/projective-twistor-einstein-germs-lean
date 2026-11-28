module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Change of reconstruction frame, algebraic part (manuscript 609–617). Let `M` be a matrix
function with `E'_k = Σ_l M_{lk} E_l` in mind: if `ξ'` and the entries of `M` are complex
differentiable at `x`, `ξ = M ξ'` near `x`, `Hm' x = Mᵀ Hm M` at `x`, and
`M A'(v) = A(v) M + ∂_v M` at `x` for every direction `v` (matrices `A(v)_{lk} = A x l k v`),
then `θ(v) = M θ'(v)` and the recovered metrics agree at `x`. Invertibility of `M` is not
assumed. -/
def T_4_3_frame_change_metric : Prop :=
  ∀ (A A' : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ξ ξ' : MPt → (Fin 6 → ℂ))
    (Hm Hm' M : MPt → Matrix (Fin 6) (Fin 6) ℂ) (x : MPt),
    DifferentiableAt ℂ ξ' x → (∀ l k, DifferentiableAt ℂ (fun y => M y l k) x) →
    (∀ᶠ y in nhds x, ξ y = (M y).mulVec (ξ' y)) →
    Hm' x = (M x).transpose * Hm x * M x →
    (∀ v : MPt, M x * Matrix.of (fun m k => A' x m k v) =
      Matrix.of (fun l m => A x l m v) * M x +
        Matrix.of (fun l k => fderiv ℂ (fun y => M y l k) x v)) →
    rayMetric A ξ Hm x = rayMetric A' ξ' Hm' x

end ProjectiveTwistorEinsteinGerms.Cards
