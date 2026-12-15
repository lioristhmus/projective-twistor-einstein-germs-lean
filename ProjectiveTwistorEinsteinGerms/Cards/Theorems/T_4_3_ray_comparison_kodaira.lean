module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_tuple

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- An arbitrary fixed-mark comparison pulls back the projective Kodaira covector
of each actual image sky point, in any source chart in its domain. The derivative
of the base map and the multiplier of the given contact map occur in the formula
(manuscript 613–615, 644). -/
def T_4_3_ray_comparison_kodaira : Prop :=
  ∀ (Λ : ℂ) (ι κ : Type) (S : RayTuple ι) (S' : RayTuple κ) (h : RayHom ι κ),
    IsRayObjectT Λ S → IsRayObjectT Λ S' → IsRayComparisonT S S' h →
    match S, S', h with
    | (_,O,φ,α,_,Q,_,_,_,_,_), (_,O',φ',α',_,Q',_,_,_,_,_), (ψ,V,_,f,_,_) =>
      ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι),
        AtlasInChart O (Q x a b z) i → atlasCoord φ (Q x a b z) i ∈ V i →
        ∃ (a' b' : Bool) (z' : ℂ × ℂ) (j : κ) (μ : ℂ),
          AtlasSame O' φ' (f (i,atlasCoord φ (Q x a b z) i)) (Q' (ψ x) a' b' z') ∧
          AtlasInChart O' (Q' (ψ x) a' b' z') j ∧ μ ≠ 0 ∧
          ∀ v, skyKod φ' α' Q' (ψ x) (fderiv ℂ ψ x v) a' b' z' j =
            μ * skyKod φ α Q x v a b z i

end ProjectiveTwistorEinsteinGerms.Cards
