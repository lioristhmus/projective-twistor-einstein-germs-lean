module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_incidence_comparison_patch

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology

/-- The central points at which the very same chosen incidence box,
comparison functions and metric data apply form an open set. -/
def T_4_3_recenter_incidence_patch : Prop :=
  ∀ (ι κ : Type) (g : MetricField) (U : ι → Set (Fin 5 → ℂ))
    (O : ι → ι → Set (Fin 5 → ℂ)) (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (U' : κ → Set (Fin 5 → ℂ)) (O' : κ → κ → Set (Fin 5 → ℂ))
    (φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α' : κ → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (Q' : MPt → Bool → Bool → ℂ × ℂ → κ × (Fin 5 → ℂ))
    (F : Point → Matrix Index Index ℂ) (lab : κ → Bool × Bool)
    (P : RayIncidencePatch ι κ) ,
    IsOpen {z : ℂ × ℂ | IsRayIncidencePatchAt g U O φ α Q U' O' φ' α' Q' F lab P z}

end ProjectiveTwistorEinsteinGerms.Cards
