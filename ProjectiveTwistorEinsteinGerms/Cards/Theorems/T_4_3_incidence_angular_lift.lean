module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- Recover the two angular coordinates near any point of an independently supplied sky
from its base parameter and its ray coordinate in a fixed ambient chart. The representative
of a nearby sky point may originally lie in any of the four projective charts.
This is the local lift used to differentiate an incidence-preserving comparison
(manuscript 613–615, 644). -/
def T_4_3_incidence_angular_lift : Prop :=
  ∀ (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
    IsSkyIncidence U O φ α c Q →
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ) (j : ι),
      AtlasInChart O (Q x a b z) j →
      let y := atlasCoord φ (Q x a b z) j
      ∃ L : MPt × (Fin 5 → ℂ) → ℂ × ℂ, L (x,y) = z ∧ DifferentiableAt ℂ L (x,y) ∧
        ∀ᶠ p in 𝓝 (x,y),
          (∃ a' b' z', AtlasSame O φ (Q p.1 a' b' z') (j,p.2)) →
          AtlasSame O φ (Q p.1 a b (L p)) (j,p.2)

end ProjectiveTwistorEinsteinGerms.Cards
