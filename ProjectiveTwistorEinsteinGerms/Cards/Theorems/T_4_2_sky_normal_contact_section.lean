module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_normal_sections
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The physical contact form maps a global holomorphic normal section to a
holomorphic section of the actual contact line on the sky. The value can be
computed on every representative of the normal class. -/
def T_4_2_sky_normal_contact_section : Prop :=
  ∀ (ι : Type) (U : ι → Set (Fin 5 → ℂ)) O φ α c S x,
    IsHoloAtlas 5 U O φ → IsHoloContact U O φ α c → IsSkyAt O φ α c S x →
    (∀ a b z A, AtlasInChart O (S x a b z) A → IsAtlasHolAt O φ (S x a b) z A) →
    ∀ s, IsSkyNormalSection O φ (S x) s →
    ∃ l, IsSkyLineSection O φ c (S x) 0 0 l ∧
      ∀ a b z A, AtlasInChart O (S x a b z) A → ∀ v,
        (skyTangentRange φ (S x) a b z A).mkQ v = s a b z A →
          l a b z A = α A (atlasCoord φ (S x a b z) A) v
end ProjectiveTwistorEinsteinGerms.Cards
