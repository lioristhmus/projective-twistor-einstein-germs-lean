module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_normal_on
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Topology

noncomputable section

/-- Coordinate change on the two spin factors of the same physical sky. -/
def skyAngularChange (a b a' b' : Bool) (z : ℂ × ℂ) : ℂ × ℂ :=
  (if a = a' then z.1 else z.1⁻¹, if b = b' then z.2 else z.2⁻¹)

/-- Holomorphic tangent sections on the four angular charts of an open of the sky.
The zero extension fixes all values outside the given open. -/
def IsSkyTangentOn (W : SkyOpenPatch) (v : Bool → Bool → ℂ × ℂ → ℂ × ℂ) : Prop :=
  (∀ a b z, z ∉ W.domain a b → v a b z = 0) ∧
  (∀ a b z, z ∈ W.domain a b → DifferentiableAt ℂ (v a b) z) ∧
  ∀ a b z a' b' z', z ∈ W.domain a b → P1P1Same a b z a' b' z' →
    fderiv ℂ (skyAngularChange a b a' b') z (v a b z) = v a' b' z'

/-- Sections of the ambient tangent bundle pulled back along this sky. Coordinates
transform by the derivative of the ambient transition at the sky image. -/
def IsSkyAmbientTangentOn {ι : Type} (W : SkyOpenPatch) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (σ : Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (w : Bool → Bool → ℂ × ℂ → ι → Fin 5 → ℂ) : Prop :=
  (∀ a b z A, ¬(z ∈ W.domain a b ∧ AtlasInChart O (σ a b z) A) → w a b z A = 0) ∧
  (∀ a b z A, z ∈ W.domain a b → AtlasInChart O (σ a b z) A →
    DifferentiableAt ℂ (fun y => w a b y A) z) ∧
  ∀ a b z a' b' z' A B, z ∈ W.domain a b → P1P1Same a b z a' b' z' →
    AtlasInChart O (σ a b z) A → AtlasInChart O (σ a' b' z') B →
    fderiv ℂ (φ A B) (atlasCoord φ (σ a b z) A) (w a b z A) = w a' b' z' B

def skyImmersionDifferentialOn {ι : Type} (W : SkyOpenPatch)
    (O : ι → ι → Set (Fin 5 → ℂ)) (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (σ : Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)) (v : Bool → Bool → ℂ × ℂ → ℂ × ℂ)
    (a b : Bool) (z : ℂ × ℂ) (A : ι) : Fin 5 → ℂ := by
  classical
  exact if z ∈ W.domain a b ∧ AtlasInChart O (σ a b z) A then
    fderiv ℂ (fun y => atlasCoord φ (σ a b y) A) z (v a b z) else 0
end
end ProjectiveTwistorEinsteinGerms.Cards
