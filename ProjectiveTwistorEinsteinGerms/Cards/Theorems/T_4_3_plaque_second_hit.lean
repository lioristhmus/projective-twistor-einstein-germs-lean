module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- Two true transverse cuts of the same family of plaques provide a
canonical hit, with a single holomorphic hitting time. The first cut
launches its prescribed chart velocity. The second cut gives its
position and projective direction in its own chart. -/
def T_4_3_plaque_second_hit : Prop :=
  ∀ (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point) (T : ℝ)
    (c c' : Bool × Bool) (p : Index) (y₀ : Fin 5 → ℂ)
    (w w' : (Fin 5 → ℂ) → (Fin 5 → ℂ)) (X : (Fin 5 → ℂ) → ℂ → Point)
    (s : (Fin 5 → ℂ) → ℂ),
    let f := fun y => γ (hitBase c (w y)) (canonDir F c (w y))
    let H := fun u : (Fin 5 → ℂ) × ℂ => f u.1 u.2 p
    0 < T → ContDiffAt ℂ 1 H (y₀,0) → H (y₀,0) = 0 →
    deriv (fun t : ℂ => H (y₀,t)) 0 ≠ 0 → DifferentiableAt ℂ s y₀ → s y₀ = 0 →
    (∀ᶠ u in 𝓝 (y₀,(0 : ℂ)), f u.1 u.2 = X u.1 (H u) ∧
      deriv (f u.1) u.2 = (deriv (f u.1) u.2 p) • deriv (X u.1) (H u)) →
    (∀ᶠ y in 𝓝 y₀, X y (s y) = hitBase c' (w' y) ∧
      ∃ b : ℂ, deriv (X y) (s y) = b • canonDir F c' (w' y)) →
    ∃ τ : (Fin 5 → ℂ) → ℂ, DifferentiableAt ℂ τ y₀ ∧ τ y₀ = 0 ∧
      ∀ᶠ y in 𝓝 y₀, ∃ b : ℂ,
        canonHitAt F γ T (hitBase c (w y)) (canonDir F c (w y)) c' (w' y) b (τ y)

end ProjectiveTwistorEinsteinGerms.Cards

