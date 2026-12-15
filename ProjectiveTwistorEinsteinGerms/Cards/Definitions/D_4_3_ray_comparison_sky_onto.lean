module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_tuple

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- Every point of each nearby target sky is in the image of its source sky
under the specified comparison. Both skies are read in all projective charts. -/
def RayComparisonSkyOnto {ι κ : Type} (S : RayTuple ι) (S' : RayTuple κ) (h : RayHom ι κ) : Prop :=
  match S, S', h with
  | (_, O, φ, _, _, Q, _, _, _, _, _), (_, O', φ', _, _, Q', _, _, _, _, _), (ψ, V, _, f, _, _) =>
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ), ∃ (a' b' : Bool) (z' : ℂ × ℂ),
      AtlasMapsTo O φ O' φ' V f (Q x a' b' z') (Q' (ψ x) a b z)

end ProjectiveTwistorEinsteinGerms.Cards
