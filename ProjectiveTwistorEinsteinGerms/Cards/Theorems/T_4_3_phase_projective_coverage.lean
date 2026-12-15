module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- Glue the actual local polar directions over a common neighbourhood
of the full projective sky. For each nearby base point their angular
assignment uses a single linear comparison in the same radial frame. -/
def T_4_3_phase_projective_coverage : Prop :=
  ∀ (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (g : MetricField) (F : Point → Matrix Index Index ℂ) (r : ℝ),
    IsSkyIncidence U O φ α c Q → IsRadialFrameOn g r F →
    (∀ᶠ x in 𝓝 (0 : MPt), ‖x‖ < r ∧ (∀ i j, g x i j = g x j i) ∧ (g x).det ≠ 0) →
    let Phase := fun (x : MPt) (s : Bool × Bool) (z : ℂ × ℂ) (i : ι) (d : Bool × Bool) (w : ℂ × ℂ) =>
      AtlasInChart O (Q x s.1 s.2 z) i ∧
      ∃ v : MPt, (∃ ν : ℂ, ν ≠ 0 ∧ ∀ u, metricPair (g x) v u = ν * skyKod φ α Q x u s.1 s.2 z i) ∧
        (∃ t : ℂ, t ≠ 0 ∧ v = t • (F x).mulVec (nullDir d w))
    (∀ (s : Bool × Bool) (z₀ : ℂ × ℂ), ∀ᶠ u in 𝓝 ((0 : MPt),z₀),
      ∃ i d w, Phase u.1 s u.2 i d w) →
    ∃ B : MPt → MPt ≃ₗ[ℂ] MPt,
      let Rel := fun (x : MPt) (s : Bool × Bool) (z : ℂ × ℂ) (d : Bool × Bool) (w : ℂ × ℂ) =>
        ∃ t : ℂ, t ≠ 0 ∧ B x (nullDir s z) = t • nullDir d w
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ s z, ∃ d w, Rel x s z d w) ∧
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ s z i d w, Phase x s z i d w → Rel x s z d w)

end ProjectiveTwistorEinsteinGerms.Cards
