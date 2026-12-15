module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- The union of the skies over a small base neighborhood is a neighborhood of every
representative of each of those skies in the supplied ray atlas. The tested point may be
represented in any original ray chart, with the angular chart held fixed locally
(manuscript 613, 642–644). -/
def T_4_3_near_sky_chart_union : Prop :=
  ∀ (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
    IsSkyIncidence U O φ α c Q →
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z i y, AtlasSame O φ (Q x a b z) (i,y) →
      ∀ N ∈ 𝓝 x, ∀ᶠ y' in 𝓝 y, ∃ x' ∈ N, ∃ z', AtlasSame O φ (Q x' a b z') (i,y')

end ProjectiveTwistorEinsteinGerms.Cards
