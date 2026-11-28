module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence
public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Smooth chart coordinates of the sky family: for a sky incidence and every `x` near the mark,
every sky point `(a, b, z)` has a chart `j` that contains the images of a whole neighborhood of
`(x, z)`, in which the coordinates `(y, z') ↦ atlasCoord φ (Q y a b z') j` are `C²` at
`(x, z)`. -/
def T_4_3_sky_coord_smooth : Prop :=
  ∀ (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
    IsSkyIncidence U O φ α c Q →
    ∀ᶠ x in nhds (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ), ∃ j : ι,
      (∀ᶠ p in nhds (x, z), AtlasInChart O (Q p.1 a b p.2) j) ∧
      ContDiffAt ℂ 2 (fun p : MPt × (ℂ × ℂ) => atlasCoord φ (Q p.1 a b p.2) j) (x, z)

end ProjectiveTwistorEinsteinGerms.Cards
