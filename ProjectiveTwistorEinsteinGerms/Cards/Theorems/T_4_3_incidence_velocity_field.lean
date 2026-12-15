module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped Topology

/-- The actual inverse incidence chart gives a varying projected kernel
direction on the correspondence. A single maximal marked coordinate at
the centre bounds all the direction ratios there. -/
def T_4_3_incidence_velocity_field : Prop :=
  ∀ (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
    IsSkyIncidence U O φ α c Q →
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z₀ : ℂ × ℂ), ∃ (i : ι) (p : FixedTangent.Index)
      (e : OpenPartialHomeomorph (MPt × (ℂ × ℂ)) ((Fin 5 → ℂ) × ℂ)),
      let q := fun u : MPt × (ℂ × ℂ) => atlasCoord φ (Q u.1 a b u.2) i
      let X := fun (y : Fin 5 → ℂ) (t : ℂ) => (e.symm (y,t)).1
      let Z := fun (y : Fin 5 → ℂ) (t : ℂ) => (e.symm (y,t)).2
      let V := fun u : MPt × (ℂ × ℂ) => deriv (X (q u)) (u.1 p)
      let W := fun u : MPt × (ℂ × ℂ) => deriv (Z (q u)) (u.1 p)
      (x,z₀) ∈ e.source ∧ (∀ u, e u = (q u,u.1 p)) ∧
      ContDiffAt ℂ 2 e.symm (q (x,z₀),x p) ∧
      (∀ j, ‖V (x,z₀) j‖ ≤ 1) ∧
      ∀ᶠ u in 𝓝 (x,z₀), AtlasInChart O (Q u.1 a b u.2) i ∧ ContDiffAt ℂ 2 q u ∧
        DifferentiableAt ℂ V u ∧ V u p = 1 ∧ fderiv ℂ q u (V u,W u) = 0 ∧
        (X (q u) (u.1 p),Z (q u) (u.1 p)) = u ∧
        AnalyticAt ℂ (X (q u)) (u.1 p) ∧ AnalyticAt ℂ (Z (q u)) (u.1 p) ∧
        ∀ᶠ t in 𝓝 (u.1 p), q (X (q u) t,Z (q u) t) = q u

end ProjectiveTwistorEinsteinGerms.Cards
