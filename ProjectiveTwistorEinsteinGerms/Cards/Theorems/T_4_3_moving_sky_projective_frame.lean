module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

/-- At any one base point, one linear comparison works for all directions
and all actual source sky charts. Target directions are read in the
same radial frame of the same metric at that base point. -/
def T_4_3_moving_sky_projective_frame : Prop :=
  ∀ (ι : Type) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (g : MetricField) (F : Point → Matrix Index Index ℂ) (r : ℝ) (x : MPt),
    IsSkyAt O φ α c Q x → IsRadialFrameOn g r F → ‖x‖ < r →
    (∀ i j, g x i j = g x j i) → (g x).det ≠ 0 →
    ∃ B : MPt ≃ₗ[ℂ] MPt, ∀ a b z i, AtlasInChart O (Q x a b z) i →
      ∀ (v : MPt) (d : Bool × Bool) (w : ℂ × ℂ),
        (∃ ν : ℂ, ν ≠ 0 ∧ ∀ u, metricPair (g x) v u = ν * skyKod φ α Q x u a b z i) →
        (∃ t : ℂ, t ≠ 0 ∧ v = t • (F x).mulVec (nullDir d w)) →
        ∃ s : ℂ, s ≠ 0 ∧ B (nullDir (a,b) z) = s • nullDir d w

end ProjectiveTwistorEinsteinGerms.Cards
