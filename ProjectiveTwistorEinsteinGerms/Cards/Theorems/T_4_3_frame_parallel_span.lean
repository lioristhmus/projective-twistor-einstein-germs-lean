module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- `DH = 0` and `DI = 0` in all directions from a spanning set of directions (manuscript 615:
"its derivative vanishes in all null directions, hence in all directions by linearity"): both
`∂_v Hm - (A(v)ᵀ Hm + Hm A(v))` and `∂_v ιI + A(v) ιI` are linear in `v`. -/
def T_4_3_frame_parallel_span : Prop :=
  ∀ (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ιI : MPt → (Fin 6 → ℂ))
    (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ) (x : MPt) (S : Set MPt),
    Submodule.span ℂ S = ⊤ →
    (∀ v ∈ S, (∀ k l, fderiv ℂ (fun y => Hm y k l) x v =
        ∑ m, (A x m k v * Hm x m l + Hm x k m * A x m l v)) ∧
      (∀ l, fderiv ℂ ιI x v l + ∑ k, A x l k v * ιI x k = 0)) →
    ∀ v : MPt, (∀ k l, fderiv ℂ (fun y => Hm y k l) x v =
        ∑ m, (A x m k v * Hm x m l + Hm x k m * A x m l v)) ∧
      (∀ l, fderiv ℂ ιI x v l + ∑ k, A x l k v * ιI x k = 0)

end ProjectiveTwistorEinsteinGerms.Cards
