module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_ray_comparison_sky_onto
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- Keep the whole-sky surjectivity of the canonical recognition construction
(Proposition 4.3(ii), manuscript 642) for the inverse comparison in 4.3(iii)(b). -/
def T_4_3_ray_identification_onto : Prop :=
  ∀ (Λ : ℂ) (ι : Type), Fintype ι → ∀ (S : RayTuple ι), IsRayObjectT Λ S →
    ∀ g, RayRecoversT S g → ∀ (κ : Type), Fintype κ → ∀ (S' : RayTuple κ),
      IsRayObjectT Λ S' → IsCanonicalRayOf Λ g S' →
      ∃ h : RayHom ι κ, IsRayComparisonT S S' h ∧ (RayHom.base h) =ᶠ[𝓝 0] id ∧
        RayComparisonSkyOnto S S' h

end ProjectiveTwistorEinsteinGerms.Cards
