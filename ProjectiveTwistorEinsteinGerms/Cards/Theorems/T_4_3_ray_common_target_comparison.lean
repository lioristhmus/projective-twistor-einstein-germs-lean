module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_ray_comparison_sky_onto

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- Two enriched ray comparisons over the identity base germ into a common ray
object can be joined using the inverse of the second. The input comparisons
cover the whole nearby skies, so the induced comparison factors in the ordered
angular variables and is defined along the central sky on both sides. -/
def T_4_3_ray_common_target_comparison : Prop :=
  ∀ (Λ : ℂ) (ι κ ν : Type) (S : RayTuple ι) (S' : RayTuple κ) (R : RayTuple ν),
    IsRayObjectT Λ S → IsRayObjectT Λ S' → IsRayObjectT Λ R →
    ∀ (h₁ : RayHom ι ν) (h₂ : RayHom κ ν),
      IsRayComparisonT S R h₁ → IsRayComparisonT S' R h₂ →
      (RayHom.base h₁) =ᶠ[𝓝 0] id → (RayHom.base h₂) =ᶠ[𝓝 0] id →
      RayComparisonSkyOnto S R h₁ → RayComparisonSkyOnto S' R h₂ →
      ∃ h : RayHom ι κ, IsRayComparisonT S S' h ∧ (RayHom.base h) =ᶠ[𝓝 0] id

end ProjectiveTwistorEinsteinGerms.Cards
