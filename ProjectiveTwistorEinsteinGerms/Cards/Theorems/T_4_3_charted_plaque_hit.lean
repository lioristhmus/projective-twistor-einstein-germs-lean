module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- Two cuts centered at the same source ray with the same plaque data
give equivalent canonical representatives for all nearby equivalent
source representatives, including points off the central sky. -/
def T_4_3_charted_plaque_hit : Prop :=
  ∀ (ι κ : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (O' : κ → κ → Set (Fin 5 → ℂ))
    (φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (U' : κ → Set (Fin 5 → ℂ))
    (lab : κ → Bool × Bool) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (T : ℝ) (i j : ι) (k l : κ) (p : Index) (y₀ z₀ : Fin 5 → ℂ)
    (w w' : (Fin 5 → ℂ) → (Fin 5 → ℂ)) (X X' : (Fin 5 → ℂ) → ℂ → Point)
    (s : (Fin 5 → ℂ) → ℂ),
    let f := fun y => γ (hitBase (lab k) (w y)) (canonDir F (lab k) (w y))
    let H := fun u : (Fin 5 → ℂ) × ℂ => f u.1 u.2 p
    IsHoloAtlas 5 U O φ → AtlasSame O φ (i,y₀) (j,z₀) →
    (∀ u v, u ∈ U' k → v ∈ U' l →
        (∃ b τ, canonHitAt F γ T (hitBase (lab k) u) (canonDir F (lab k) u) (lab l) v b τ) →
          AtlasSame O' φ' (k,u) (l,v)) →
    0 < T → ContDiffAt ℂ 1 H (y₀,0) → H (y₀,0) = 0 →
    deriv (fun t : ℂ => H (y₀,t)) 0 ≠ 0 →
    (∀ᶠ u in 𝓝 (y₀,(0 : ℂ)), f u.1 u.2 = X u.1 (H u) ∧
        deriv (f u.1) u.2 = (deriv (f u.1) u.2 p) • deriv (X u.1) (H u)) →
    (∀ᶠ y in 𝓝 y₀, w y ∈ U' k) →
    DifferentiableAt ℂ s z₀ → s z₀ = 0 →
    (∀ᶠ z in 𝓝 z₀, X (φ j i z) (s z) = X' z 0 ∧
        ∃ η : ℂ, η ≠ 0 ∧ deriv (X (φ j i z)) (s z) = η • deriv (X' z) 0) →
    (∀ᶠ z in 𝓝 z₀, w' z ∈ U' l ∧ hitBase (lab l) (w' z) = X' z 0 ∧
        ∃ b : ℂ, b ≠ 0 ∧ deriv (X' z) 0 = b • canonDir F (lab l) (w' z)) →
    ∀ᶠ u in 𝓝 (y₀,z₀), AtlasSame O φ (i,u.1) (j,u.2) →
      AtlasSame O' φ' (k,w u.1) (l,w' u.2)

end ProjectiveTwistorEinsteinGerms.Cards
