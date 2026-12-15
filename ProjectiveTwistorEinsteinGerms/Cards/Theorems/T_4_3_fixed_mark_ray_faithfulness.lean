module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_tuple

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- Faithfulness at the fixed mark, the last part of the third conjunct of
`T_4_3_ray_recognition`, with its original quantifiers. Two comparisons of the given
ray objects with the same marked base map agree as point-map and bundle-map germs
in the given atlases (manuscript 605–607, 644). -/
def T_4_3_fixed_mark_ray_faithfulness : Prop :=
  ∀ Λ : ℂ, ∀ (ι : Type), Fintype ι → ∀ S : RayTuple ι, IsRayObjectT Λ S →
    ∀ (κ : Type), Fintype κ → ∀ S' : RayTuple κ, IsRayObjectT Λ S' →
      ∀ g g', RayRecoversT S g → RayRecoversT S' g' →
        ∀ h h₂ : RayHom ι κ, IsRayComparisonT S S' h → IsRayComparisonT S S' h₂ →
          (RayHom.base h) =ᶠ[𝓝 (0 : MPt)] (RayHom.base h₂) → RayComparisonGermEqT S S' h h₂

end ProjectiveTwistorEinsteinGerms.Cards
