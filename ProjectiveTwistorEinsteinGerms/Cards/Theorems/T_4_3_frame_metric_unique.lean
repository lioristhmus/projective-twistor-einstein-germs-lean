module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Proposition 4.3 (i), independence of the frame (manuscript 609–617): for ray data
(`IsRayData`), two reconstruction frames that both satisfy the frame conditions
(`IsRayFrameAt`, without the regular-normal conditions) at every point near the mark recover
the same metric germ at the mark. Finiteness of the chart index type is not assumed. -/
def T_4_3_frame_metric_unique : Prop :=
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
      rayMetric A ξ Hm =ᶠ[nhds 0] rayMetric A' ξ' Hm'

end ProjectiveTwistorEinsteinGerms.Cards
