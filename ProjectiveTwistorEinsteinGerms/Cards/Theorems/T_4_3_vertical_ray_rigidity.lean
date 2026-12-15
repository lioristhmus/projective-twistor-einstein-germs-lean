module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_object

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- A holomorphic endomorphism over the identity of the supplied ray atlas that respects
the transition matrices and preserves the selected section and affine lines is the
identity on all sufficiently near skies. The endomorphism is defined in open sets
which contain each representative of those skies. No isometry condition on the
endomorphism is needed (manuscript 611–615, 644). -/
def T_4_3_vertical_ray_rigidity : Prop :=
  ∀ (Λ : ℂ) (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
    IsRayObject Λ U O φ α c Q G H I Y T →
    ∀ (V : ι → Set (Fin 5 → ℂ)) (K : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ),
      (∀ i, IsOpen (V i)) →
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z i, AtlasInChart O (Q x a b z) i →
        atlasCoord φ (Q x a b z) i ∈ V i) →
      (∀ i a b, DifferentiableOn ℂ (fun y => K i y a b) (V i)) →
      (∀ i j y, y ∈ O i j → y ∈ V i → φ i j y ∈ V j →
        K j (φ i j y) * G i j y = G i j y * K i y) →
      (∀ i y, y ∈ V i → (K i y).mulVec (I i y) = I i y ∧
        (∃ u : ℂ, (K i y).mulVec (T i y) = u • T i y) ∧
        (∃ t : ℂ, (K i y).mulVec (Y i y) = Y i y + t • T i y)) →
      ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z i, AtlasInChart O (Q x a b z) i →
        K i (atlasCoord φ (Q x a b z) i) = 1

end ProjectiveTwistorEinsteinGerms.Cards
