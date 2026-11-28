module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped Topology

/-- At every sky point over a sufficiently near base point, some marked base coordinate
is transverse to the ray fiber. For every such coordinate, the given incidence map in
a suitable atlas chart, augmented by that coordinate, has a local complex C² inverse.
Fixing the coordinate in the inverse gives the local transversal of the incidence. -/
def T_4_3_incidence_transverse_chart : Prop :=
  ∀ (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
    IsSkyIncidence U O φ α c Q →
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ), ∃ j : ι,
      let q := fun s : MPt × (ℂ × ℂ) => atlasCoord φ (Q s.1 a b s.2) j
      let trans := fun p : FixedTangent.Index => ∀ v : MPt × (ℂ × ℂ),
        fderiv ℂ q (x,z) v = 0 → v.1 p = 0 → v = 0
      (∀ᶠ s in 𝓝 (x,z), AtlasInChart O (Q s.1 a b s.2) j) ∧
      (∃ p, trans p) ∧ ∀ p, trans p →
        ∃ e : OpenPartialHomeomorph (MPt × (ℂ × ℂ)) ((Fin 5 → ℂ) × ℂ),
          (x,z) ∈ e.source ∧ (∀ s, e s = (q s, s.1 p)) ∧
          ContDiffAt ℂ 2 (fun s => (q s, s.1 p)) (x,z) ∧
          ContDiffAt ℂ 2 e.symm (q (x,z), x p)

end ProjectiveTwistorEinsteinGerms.Cards
