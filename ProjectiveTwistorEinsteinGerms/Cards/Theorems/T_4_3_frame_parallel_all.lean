module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- `DH = 0` and `DI = 0` in every direction (manuscript 615, R15: the descended `H`, `I` have
vanishing derivative in every null direction, and the null directions span): for ray data and
a frame satisfying the frame conditions near the mark, at every `x` near the mark and for every
direction `v`, `∂_v Hm = A(v)ᵀ Hm + Hm A(v)` and `∂_v ιI + A(v) ιI = 0`. -/
def T_4_3_frame_parallel_all : Prop :=
  ∀ (Λ : ℂ) (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ) (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
    IsRayData Λ U O φ α c Q G H I Y T →
    ∀ (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ))
      (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ιI ξ : MPt → (Fin 6 → ℂ))
      (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ),
      (∀ᶠ x in nhds (0 : MPt), IsRayFrameAt O φ Q G H I Y T E A ιI ξ Hm x) →
      ∀ᶠ x in nhds (0 : MPt), ∀ v : MPt,
        (∀ k l, fderiv ℂ (fun y => Hm y k l) x v =
          ∑ m, (A x m k v * Hm x m l + Hm x k m * A x m l v)) ∧
        (∀ l, fderiv ℂ ιI x v l + ∑ k, A x l k v * ιI x k = 0)

end ProjectiveTwistorEinsteinGerms.Cards
