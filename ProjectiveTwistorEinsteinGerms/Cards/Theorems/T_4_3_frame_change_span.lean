module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The transformation law `M A'(v) = A(v) M + ∂_v M` of the connection matrices holds for every
direction `v` once it holds on a spanning set of directions (both sides are linear in `v`;
manuscript 615, "a unique linear function of the tangent direction"). -/
def T_4_3_frame_change_span : Prop :=
  ∀ (M : MPt → Matrix (Fin 6) (Fin 6) ℂ) (A A' : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
    (x : MPt) (S : Set MPt),
    Submodule.span ℂ S = ⊤ →
    (∀ v ∈ S, M x * Matrix.of (fun m k => A' x m k v) =
      Matrix.of (fun l m => A x l m v) * M x +
        Matrix.of (fun l k => fderiv ℂ (fun y => M y l k) x v)) →
    ∀ v : MPt, M x * Matrix.of (fun m k => A' x m k v) =
      Matrix.of (fun l m => A x l m v) * M x +
        Matrix.of (fun l k => fderiv ℂ (fun y => M y l k) x v)

end ProjectiveTwistorEinsteinGerms.Cards
