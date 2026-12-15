module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The covector obtained by contracting a contact normal vector with the sky
tangent has the cotangent and contact-line transition laws simultaneously. -/
def T_4_2_sky_normal_transitions : Prop :=
  ∀ (ι : Type) (U : ι → Set (Fin 5 → ℂ)) O φ α c S x,
    IsHoloAtlas 5 U O φ → IsHoloContact U O φ α c → IsSkyAt O φ α c S x →
    (∀ a b z A, AtlasInChart O (S x a b z) A → IsAtlasHolAt O φ (S x a b) z A) →
    ∀ a b a' b' z z' A B, P1P1Same a b z a' b' z' →
      AtlasInChart O (S x a b z) A → AtlasInChart O (S x a' b' z') B →
      let h := fun y : ℂ × ℂ => (if a = a' then y.1 else y.1⁻¹, if b = b' then y.2 else y.2⁻¹)
      let q := fun y => atlasCoord φ (S x a b y) A
      let q' := fun y => atlasCoord φ (S x a' b' y) B
      let f := φ A B
      h z = z' ∧ q z ∈ O A B ∧ f (q z) = q' z' ∧
      (∀ t, fderiv ℂ q' z' (fderiv ℂ h z t) = fderiv ℂ f (q z) (fderiv ℂ q z t)) ∧
      ∀ v, α A (q z) v = 0 → ∀ t,
        formDeriv (α B) (q' z') (fderiv ℂ f (q z) v) (fderiv ℂ q' z' (fderiv ℂ h z t)) =
        c A B (q z) * formDeriv (α A) (q z) v (fderiv ℂ q z t)
end ProjectiveTwistorEinsteinGerms.Cards
