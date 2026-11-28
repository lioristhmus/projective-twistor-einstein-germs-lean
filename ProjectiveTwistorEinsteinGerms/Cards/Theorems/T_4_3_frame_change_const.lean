module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Two reconstruction frames differ by a matrix constant along each sky (manuscript 609–611,
R4, R7; `H⁰(ℙ¹ × ℙ¹, 𝒪) = ℂ`): for ray data and two frames satisfying the frame conditions near
the mark, there is a matrix function `M`, complex differentiable near the mark, with
`E'_k = Σ_l M_{lk} E_l` at every point of the sky `Q_x` in every chart containing it, for
`x` near the mark. -/
def T_4_3_frame_change_const : Prop :=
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
        ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart O (Q x a b z) i →
          ∀ k, E' x k a b z i = ∑ l, M x l k • E x l a b z i

end ProjectiveTwistorEinsteinGerms.Cards
