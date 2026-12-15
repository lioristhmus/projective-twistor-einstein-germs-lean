module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_normal_sections
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Any global holomorphic normal section of a sky in the kernel of the
contact projection is zero. Local lifts may be chosen independently near
each point; all fiber values are actual normal quotient classes. -/
def T_4_2_sky_kernel_section : Prop :=
  ∀ (ι : Type) (U : ι → Set (Fin 5 → ℂ)) O φ α c S x,
    IsHoloAtlas 5 U O φ → IsHoloContact U O φ α c → IsSkyAt O φ α c S x →
    (∀ a b z A, AtlasInChart O (S x a b z) A → IsAtlasHolAt O φ (S x a b) z A) →
    ∀ s, IsSkyNormalSection O φ (S x) s →
    (∀ a b z A, AtlasInChart O (S x a b z) A → ∀ v,
      (skyTangentRange φ (S x) a b z A).mkQ v = s a b z A →
        α A (atlasCoord φ (S x a b z) A) v = 0) →
    ∀ a b z A, AtlasInChart O (S x a b z) A → s a b z A = 0
end ProjectiveTwistorEinsteinGerms.Cards
