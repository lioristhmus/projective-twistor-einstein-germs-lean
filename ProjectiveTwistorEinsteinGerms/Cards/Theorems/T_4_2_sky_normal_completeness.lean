module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_normal_sections
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Topology

/-- On the fiber, every global holomorphic section of the actual normal
quotient is the point-family differential of a unique base tangent.
Local ambient lifts are enough; no global lift of a normal section is assumed. -/
def T_4_2_sky_normal_completeness : Prop :=
  ∀ (ι : Type) (U : ι → Set (Fin 5 → ℂ)) O φ α c S (x : MPt),
    IsHoloAtlas 5 U O φ → IsHoloContact U O φ α c →
    (∀ᶠ y in 𝓝 x, IsSkyAt O φ α c S y) →
    (∀ a b z A, AtlasInChart O (S x a b z) A →
      ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x,z),
        IsAtlasHolAt O φ (fun u : MPt × (ℂ × ℂ) => S u.1 a b u.2) p A) →
    let N := fun (v : MPt) a b (z : ℂ × ℂ) A =>
      (skyTangentRange φ (S x) a b z A).mkQ
        (fderiv ℂ (fun y => atlasCoord φ (S y a b z) A) x v)
    (∀ v, IsSkyNormalSection O φ (S x) (N v)) ∧
    ∀ s, IsSkyNormalSection O φ (S x) s →
      ∃! v : MPt, ∀ a b z A, AtlasInChart O (S x a b z) A → s a b z A = N v a b z A
end ProjectiveTwistorEinsteinGerms.Cards
