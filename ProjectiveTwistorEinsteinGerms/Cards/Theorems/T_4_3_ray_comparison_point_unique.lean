module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_tuple

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- The point images of two comparisons agree on every sufficiently near complete
sky when their base germs agree. Both comparisons are defined at every such sky
point, and both image relations use the same original target atlas (manuscript 644). -/
def T_4_3_ray_comparison_point_unique : Prop :=
  ∀ (Λ : ℂ) (ι κ : Type) (S : RayTuple ι) (S' : RayTuple κ) (h₁ h₂ : RayHom ι κ),
    IsRayObjectT Λ S → IsRayObjectT Λ S' →
    IsRayComparisonT S S' h₁ → IsRayComparisonT S S' h₂ →
    (RayHom.base h₁) =ᶠ[𝓝 (0 : MPt)] (RayHom.base h₂) →
    match S, S', h₁, h₂ with
    | (_,O,φ,_,_,Q,_,_,_,_,_), (_,O',φ',_,_,_,_,_,_,_,_),
      (_,V₁,_,f₁,_,_), (_,V₂,_,f₂,_,_) =>
      ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z,
        (∃ q, AtlasMapsTo O φ O' φ' V₁ f₁ (Q x a b z) q) ∧
        (∀ q, AtlasMapsTo O φ O' φ' V₁ f₁ (Q x a b z) q ↔
          AtlasMapsTo O φ O' φ' V₂ f₂ (Q x a b z) q)

end ProjectiveTwistorEinsteinGerms.Cards
