module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_tuple
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_isometry_via

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Proposition 4.3(iii)(b), manuscript line 644. Every given fixed-mark
isometry of two recovered metric germs lifts to a comparison of the original
ray objects, with the given isometry as its base germ. -/
def T_4_3_fixed_mark_isometry_lifts_ray_comparison : Prop :=
  ∀ (Λ : ℂ) (ι : Type), Fintype ι → ∀ S : RayTuple ι, IsRayObjectT Λ S →
    ∀ (κ : Type), Fintype κ → ∀ S' : RayTuple κ, IsRayObjectT Λ S' →
      ∀ g g', RayRecoversT S g → RayRecoversT S' g' →
        ∀ F : MPt → MPt, IsFixedMarkIsometryVia F g g' →
          ∃ h : RayHom ι κ, IsRayComparisonT S S' h ∧ (RayHom.base h) =ᶠ[nhds 0] F

end ProjectiveTwistorEinsteinGerms.Cards
