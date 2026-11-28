module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_tuple
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_isometry_via

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Proposition 4.3(iii)(a), manuscript line 644. For any two ray objects and any two
recovered metrics in the quantifiers of the recognition milestone, the given enriched
comparison induces a fixed-mark isometry via its own base map. -/
def T_4_3_ray_comparison_induced_isometry : Prop :=
  ∀ (Λ : ℂ) (ι : Type), Fintype ι → ∀ S : RayTuple ι, IsRayObjectT Λ S →
    ∀ (κ : Type), Fintype κ → ∀ S' : RayTuple κ, IsRayObjectT Λ S' →
      ∀ g g', RayRecoversT S g → RayRecoversT S' g' →
        ∀ h : RayHom ι κ, IsRayComparisonT S S' h → IsFixedMarkIsometryVia (RayHom.base h) g g'

end ProjectiveTwistorEinsteinGerms.Cards
