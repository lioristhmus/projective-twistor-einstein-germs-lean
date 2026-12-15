module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter FixedTangent
open scoped Topology

/-- For an actual transverse incidence box, the inverse at (y,t) gives a
holomorphic family of base velocities, normalized by the chosen marked coordinate.
The two curves obtained by fixing y are holomorphic in time and remain on that fiber. -/
def T_4_3_box_normalized_velocity : Prop :=
  ∀ (q : MPt × (ℂ × ℂ) → (Fin 5 → ℂ)) (p : Index)
    (e : OpenPartialHomeomorph (MPt × (ℂ × ℂ)) ((Fin 5 → ℂ) × ℂ))
    (y₀ : Fin 5 → ℂ) (t₀ : ℂ),
    (y₀,t₀) ∈ e.target → (∀ u, e u = (q u,u.1 p)) →
    ContDiffAt ℂ 2 e.symm (y₀,t₀) →
    let X := fun (y : Fin 5 → ℂ) (t : ℂ) => (e.symm (y,t)).1
    let Z := fun (y : Fin 5 → ℂ) (t : ℂ) => (e.symm (y,t)).2
    let V := fun u : (Fin 5 → ℂ) × ℂ => deriv (X u.1) u.2
    ∀ᶠ u in 𝓝 (y₀,t₀), DifferentiableAt ℂ V u ∧ (V u) p = 1 ∧
      AnalyticAt ℂ (X u.1) u.2 ∧ AnalyticAt ℂ (Z u.1) u.2 ∧
      (∀ᶠ t in 𝓝 u.2, q (X u.1 t, Z u.1 t) = u.1 ∧ X u.1 t p = t)

end ProjectiveTwistorEinsteinGerms.Cards
