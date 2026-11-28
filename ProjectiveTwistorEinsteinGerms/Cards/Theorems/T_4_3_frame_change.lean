module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Change of reconstruction frame (manuscript 609–615, R4, R6–R8, R13): for ray data, two
frames `(E, A, ιI, ξ, Hm)` and `(E', A', ιI', ξ', Hm')` satisfying the frame conditions near
the mark are related near the mark by a matrix function `M` (in the proof,
`E'_k = Σ_l M_{lk} E_l` with `M` constant along each sky): `M` is complex differentiable,
`ξ = M ξ'`, `Hm' = Mᵀ Hm M`, and `M A'(v) = A(v) M + ∂_v M` for every direction `v`. -/
def T_4_3_frame_change : Prop :=
  ∀ (Λ : ℂ) (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ) (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
    IsRayData Λ U O φ α c Q G H I Y T →
    ∀ (E E' : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ))
      (A A' : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ιI ξ ιI' ξ' : MPt → (Fin 6 → ℂ))
      (Hm Hm' : MPt → Matrix (Fin 6) (Fin 6) ℂ),
      (∀ᶠ x in nhds (0 : MPt), IsRayFrameAt O φ Q G H I Y T E A ιI ξ Hm x) →
      (∀ᶠ x in nhds (0 : MPt), IsRayFrameAt O φ Q G H I Y T E' A' ιI' ξ' Hm' x) →
      ∃ M : MPt → Matrix (Fin 6) (Fin 6) ℂ, ∀ᶠ x in nhds (0 : MPt),
        (∀ l k, DifferentiableAt ℂ (fun y => M y l k) x) ∧
        ξ x = (M x).mulVec (ξ' x) ∧
        Hm' x = (M x).transpose * Hm x * M x ∧
        ∀ v : MPt, M x * Matrix.of (fun m k => A' x m k v) =
          Matrix.of (fun l m => A x l m v) * M x +
            Matrix.of (fun l k => fderiv ℂ (fun y => M y l k) x v)

end ProjectiveTwistorEinsteinGerms.Cards
