module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter
open scoped Topology

/-- A second genuine incidence box can be read in the initial source
spin and ray charts on one common moving neighbourhood. Its own entire
time curves there have ray coordinate equal to the actual transition
of their second ray label. -/
def T_4_3_source_plaque_rechart : Prop :=
  ∀ (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
    IsSkyIncidence U O φ α c Q →
    ∀ (a b a' b' : Bool) (z z' : ℂ × ℂ) (i j : ι) (p' : FixedTangent.Index)
      (e : OpenPartialHomeomorph (MPt × (ℂ × ℂ)) ((Fin 5 → ℂ) × ℂ)),
      let q := Q (0 : MPt) a b z
      let q' := Q (0 : MPt) a' b' z'
      let y₀ := atlasCoord φ q' j
      AtlasSame O φ q' q → AtlasInChart O q i →
      (∀ᶠ u in 𝓝 ((0 : MPt),z'), AtlasInChart O (Q u.1 a' b' u.2) j) →
      (0,z') ∈ e.source →
      (∀ u, e u = (atlasCoord φ (Q u.1 a' b' u.2) j,u.1 p')) →
      ∃ H : (ℂ × ℂ) → ℂ × ℂ, H z' = z ∧ DifferentiableAt ℂ H z' ∧
        Tendsto (fun w : (Fin 5 → ℂ) × ℂ => ((e.symm w).1,H (e.symm w).2))
          (𝓝 (y₀,0)) (𝓝 ((0 : MPt),z)) ∧
        ∀ᶠ w in 𝓝 (y₀,(0 : ℂ)),
          AtlasSame O φ (Q (e.symm w).1 a b (H (e.symm w).2)) (i,φ j i w.1)

end ProjectiveTwistorEinsteinGerms.Cards

