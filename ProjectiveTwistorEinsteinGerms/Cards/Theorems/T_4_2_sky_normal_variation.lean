module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_normal_sections
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Topology

/-- Differentiating the family in a base direction gives a global
holomorphic section of the intrinsic normal quotient of the same fiber.
The angular charts and the ambient charts may change simultaneously. -/
def T_4_2_sky_normal_variation : Prop :=
  ∀ (ι : Type) (U : ι → Set (Fin 5 → ℂ)) O φ α c S (x : MPt),
    IsHoloAtlas 5 U O φ → IsHoloContact U O φ α c →
    (∀ᶠ y in 𝓝 x, IsSkyAt O φ α c S y) →
    (∀ a b z A, AtlasInChart O (S x a b z) A →
      ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x,z),
        IsAtlasHolAt O φ (fun u : MPt × (ℂ × ℂ) => S u.1 a b u.2) p A) →
    ∀ v : MPt, IsSkyNormalSection O φ (S x) (fun a b z A =>
      (skyTangentRange φ (S x) a b z A).mkQ
        (fderiv ℂ (fun y => atlasCoord φ (S y a b z) A) x v))
end ProjectiveTwistorEinsteinGerms.Cards
