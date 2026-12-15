module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_tuple

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter
open scoped Topology

/-- Recognition, Proposition 4.3(ii), manuscript 642. The supplied ray
object and the canonical one of any recovered metric are compared by
an enriched morphism over the identity germ of the base. -/
def T_4_3_ray_identification : Prop :=
  ∀ (Λ : ℂ) (ι : Type), Fintype ι → ∀ (S : RayTuple ι), IsRayObjectT Λ S →
    ∀ g, RayRecoversT S g → ∀ (κ : Type), Fintype κ → ∀ (S' : RayTuple κ),
      IsRayObjectT Λ S' → IsCanonicalRayOf Λ g S' →
      ∃ h : RayHom ι κ, IsRayComparisonT S S' h ∧ (RayHom.base h) =ᶠ[𝓝 0] id

end ProjectiveTwistorEinsteinGerms.Cards
