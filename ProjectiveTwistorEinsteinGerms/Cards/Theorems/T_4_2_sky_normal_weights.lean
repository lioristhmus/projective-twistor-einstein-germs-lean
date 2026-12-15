module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Divide the Levi covector by the actual nowhere vanishing sky frame.
In the two spin inversions the two components have the opposite weights;
the ambient contact charts may change at the same time. -/
def T_4_2_sky_normal_weights : Prop :=
  ∀ (ι : Type) (U : ι → Set (Fin 5 → ℂ)) O φ α c S x,
    IsHoloAtlas 5 U O φ → IsHoloContact U O φ α c → IsSkyAt O φ α c S x →
    (∀ a b z A, AtlasInChart O (S x a b z) A → IsAtlasHolAt O φ (S x a b) z A) →
    ∃ μ, IsSkyLineSection O φ c (S x) (-1) (-1) μ ∧ SkyNowhereZero O (S x) μ ∧
      let L := fun a b z A v (t : ℂ × ℂ) =>
        let q := fun y => atlasCoord φ (S x a b y) A
        formDeriv (α A) (q z) v (fderiv ℂ q z t) / μ a b z A
      let e₁ : ℂ × ℂ := (1,0)
      let e₂ : ℂ × ℂ := (0,1)
      (∀ b (z : ℂ × ℂ) A B, z.1 ≠ 0 →
        AtlasInChart O (S x false b z) A → AtlasInChart O (S x true b (z.1⁻¹,z.2)) B →
        let p := atlasCoord φ (S x false b z) A
        ∀ v, α A p v = 0 →
          let w := fderiv ℂ (φ A B) p v
          L false b z A v e₁ = z.1⁻¹ * (-(L true b (z.1⁻¹,z.2) B w e₁)) ∧
          L false b z A v e₂ = z.1 * L true b (z.1⁻¹,z.2) B w e₂) ∧
      (∀ a (z : ℂ × ℂ) A B, z.2 ≠ 0 →
        AtlasInChart O (S x a false z) A → AtlasInChart O (S x a true (z.1,z.2⁻¹)) B →
        let p := atlasCoord φ (S x a false z) A
        ∀ v, α A p v = 0 →
          let w := fderiv ℂ (φ A B) p v
          L a false z A v e₁ = z.2 * L a true (z.1,z.2⁻¹) B w e₁ ∧
          L a false z A v e₂ = z.2⁻¹ * (-(L a true (z.1,z.2⁻¹) B w e₂)))
end ProjectiveTwistorEinsteinGerms.Cards
