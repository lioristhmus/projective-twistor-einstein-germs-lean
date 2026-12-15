module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent Filter
open scoped Topology

/-- For any two actual transverse incidence boxes centered at the same
marked ray, their cut positions lie on the same first plaque and their
velocities are proportional there by a nonzero factor. The comparison
time varies holomorphically with the second ray label. -/
def T_4_3_two_incidence_cuts : Prop :=
  ∀ (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
    IsSkyIncidence U O φ α c Q → ∀ (a b a' b' : Bool) (z z' : ℂ × ℂ) (i j : ι) (p p' : Index)
      (e e' : OpenPartialHomeomorph (MPt × (ℂ × ℂ)) ((Fin 5 → ℂ) × ℂ)),
      let q := fun u : MPt × (ℂ × ℂ) => atlasCoord φ (Q u.1 a b u.2) i
      let q' := fun u : MPt × (ℂ × ℂ) => atlasCoord φ (Q u.1 a' b' u.2) j
      let y₀ := q (0,z)
      let y₀' := q' (0,z')
      let X := fun (y : Fin 5 → ℂ) (t : ℂ) => (e.symm (y,t)).1
      let X' := fun (y : Fin 5 → ℂ) (t : ℂ) => (e'.symm (y,t)).1
      AtlasSame O φ (Q 0 a' b' z') (Q 0 a b z) → AtlasInChart O (Q 0 a b z) i →
      (∀ᶠ u in 𝓝 ((0 : MPt),z'), AtlasInChart O (Q u.1 a' b' u.2) j) →
      (0,z) ∈ e.source → (0,z') ∈ e'.source →
      (∀ u, e u = (q u,u.1 p)) → (∀ u, e' u = (q' u,u.1 p')) →
      ContDiffAt ℂ 2 e.symm (y₀,0) → ContDiffAt ℂ 2 e'.symm (y₀',0) →
      let s := fun y => X' y 0 p
      DifferentiableAt ℂ s y₀' ∧ s y₀' = 0 ∧
        ∀ᶠ y in 𝓝 y₀', X (φ j i y) (s y) = X' y 0 ∧
          ∃ η : ℂ, η ≠ 0 ∧ deriv (X (φ j i y)) (s y) = η • deriv (X' y) 0

end ProjectiveTwistorEinsteinGerms.Cards

