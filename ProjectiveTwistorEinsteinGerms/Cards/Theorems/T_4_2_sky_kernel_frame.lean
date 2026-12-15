module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Topology

/-- Trivialization of the kernel of the actual contact normal quotient in one
angular chart and contact frame. Evaluation remains holomorphic on any
locally holomorphic representative, which may vary with the point. -/
def T_4_2_sky_kernel_frame : Prop :=
  ∀ (ι : Type) (U : ι → Set (Fin 5 → ℂ)) O φ α c S x,
    IsHoloAtlas 5 U O φ → IsHoloContact U O φ α c → IsSkyAt O φ α c S x →
    (∀ a b z A, AtlasInChart O (S x a b z) A → IsAtlasHolAt O φ (S x a b) z A) →
    ∀ a b z A, AtlasInChart O (S x a b z) A →
    ∀ μ : ℂ × ℂ → ℂ, μ z ≠ 0 → DifferentiableAt ℂ μ z →
    let q := fun y => atlasCoord φ (S x a b y) A
    let d := (fderiv ℂ q z).toLinearMap
    let K := LinearMap.range d
    let coeff := fun y v t => formDeriv (α A) (q y) v (fderiv ℂ q y t) / μ y
    (∀ V : ℂ × ℂ → Fin 5 → ℂ, DifferentiableAt ℂ V z → ∀ t : ℂ × ℂ,
      DifferentiableAt ℂ (fun y => coeff y (V y) t) z) ∧
    ∃ out : ((Fin 5 → ℂ) ⧸ K) →ₗ[ℂ] ℂ, Function.Surjective out ∧
      (∀ v, out (K.mkQ v) = α A (q z) v) ∧
      ∃ frame : out.ker ≃ₗ[ℂ] (ℂ × ℂ), ∀ v (h : out (K.mkQ v) = 0),
        frame ⟨K.mkQ v,h⟩ = (coeff z v (1,0), coeff z v (0,1))
end ProjectiveTwistorEinsteinGerms.Cards
