module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence
public import Mathlib.LinearAlgebra.Dual.Lemmas
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- On each sky the actual quotient of ambient tangent by angular tangent maps
onto the contact line. Its kernel is identified with sky covectors by the Levi
form in the local contact-line frame, with holomorphic coefficients. -/
def T_4_2_atlas_sky_normal : Prop :=
  ∀ (ι : Type) (U : ι → Set (Fin 5 → ℂ)) O φ α c S x,
    IsHoloAtlas 5 U O φ → IsHoloContact U O φ α c → IsSkyAt O φ α c S x →
    (∀ a b z A, AtlasInChart O (S x a b z) A → IsAtlasHolAt O φ (S x a b) z A) →
    ∀ a b z A, AtlasInChart O (S x a b z) A →
      let q := fun y => atlasCoord φ (S x a b y) A
      let p := q z
      let d := (fderiv ℂ q z).toLinearMap
      let N := (Fin 5 → ℂ) ⧸ LinearMap.range d
      (∀ v t, DifferentiableAt ℂ
        (fun z' => formDeriv (α A) (q z') v (fderiv ℂ q z' t)) z) ∧
      ∃ out : N →ₗ[ℂ] ℂ, Function.Surjective out ∧
        (∀ v, out ((LinearMap.range d).mkQ v) = α A p v) ∧
        ∃ identify : out.ker ≃ₗ[ℂ] Module.Dual ℂ (ℂ × ℂ),
          ∀ v (h : out ((LinearMap.range d).mkQ v) = 0) t,
            identify ⟨_,h⟩ t = formDeriv (α A) p v (d t)
end ProjectiveTwistorEinsteinGerms.Cards
