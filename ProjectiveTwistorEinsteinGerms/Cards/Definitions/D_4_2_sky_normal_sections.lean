module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence
public import Mathlib.LinearAlgebra.Quotient.Basic
@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Topology

/-- The linear quotient of the ambient chart tangent by the sky tangent. -/
abbrev skyTangentRange {ι : Type} (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (σ : Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)) (a b : Bool) (z : ℂ × ℂ) (A : ι) :=
  LinearMap.range (fderiv ℂ (fun y => atlasCoord φ (σ a b y) A) z).toLinearMap

/-- A section on the whole sky, with values in the actual normal quotients.
Holomorphy is local: at each point a lift exists on a neighborhood.
On every overlap the differential of the ambient transition sends any
representative to the prescribed quotient class in the other chart. -/
def IsSkyNormalSection {ι : Type} (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (σ : Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (s : ∀ a b z A, (Fin 5 → ℂ) ⧸ skyTangentRange φ σ a b z A) : Prop :=
  (∀ a b z A, AtlasInChart O (σ a b z) A →
    ∃ V : ℂ × ℂ → Fin 5 → ℂ,
      ∀ᶠ y in 𝓝 z, DifferentiableAt ℂ V y ∧ AtlasInChart O (σ a b y) A ∧
        (skyTangentRange φ σ a b y A).mkQ (V y) = s a b y A) ∧
  (∀ a b z a' b' z' A B, P1P1Same a b z a' b' z' →
    AtlasInChart O (σ a b z) A → AtlasInChart O (σ a' b' z') B →
    ∀ v, (skyTangentRange φ σ a b z A).mkQ v = s a b z A →
      (skyTangentRange φ σ a' b' z' B).mkQ
        (fderiv ℂ (φ A B) (atlasCoord φ (σ a b z) A) v) = s a' b' z' B)
end ProjectiveTwistorEinsteinGerms.Cards
