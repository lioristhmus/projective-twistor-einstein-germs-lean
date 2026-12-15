module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_normal_sections
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Topology Set

/-- Open subsets of the sky in its four standard charts. Membership is independent
of the two spin coordinate representatives. -/
structure SkyOpenPatch where
  domain : Bool → Bool → Set (ℂ × ℂ)
  isOpen : ∀ a b, IsOpen (domain a b)
  invariant : ∀ {a b a' b' z z'}, P1P1Same a b z a' b' z' →
    (z ∈ domain a b ↔ z' ∈ domain a' b')

/-- Normal sections on an open patch. Values at absent indices are fixed to zero,
so equality of the functions is exactly equality of their visible fiber values. -/
def IsSkyNormalOn {ι : Type} (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (σ : Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)) (W : SkyOpenPatch)
    (s : ∀ a b z A, (Fin 5 → ℂ) ⧸ skyTangentRange φ σ a b z A) : Prop :=
  (∀ a b z A, ¬ (z ∈ W.domain a b ∧ AtlasInChart O (σ a b z) A) → s a b z A = 0) ∧
  (∀ a b z A, z ∈ W.domain a b → AtlasInChart O (σ a b z) A →
    ∃ V : ℂ × ℂ → Fin 5 → ℂ, ∀ᶠ y in 𝓝 z,
      y ∈ W.domain a b ∧ DifferentiableAt ℂ V y ∧ AtlasInChart O (σ a b y) A ∧
      (skyTangentRange φ σ a b y A).mkQ (V y) = s a b y A) ∧
  (∀ a b z a' b' z' A B, z ∈ W.domain a b → P1P1Same a b z a' b' z' →
    AtlasInChart O (σ a b z) A → AtlasInChart O (σ a' b' z') B →
    ∀ v, (skyTangentRange φ σ a b z A).mkQ v = s a b z A →
      (skyTangentRange φ σ a' b' z' B).mkQ
        (fderiv ℂ (φ A B) (atlasCoord φ (σ a b z) A) v) = s a' b' z' B)
end ProjectiveTwistorEinsteinGerms.Cards
