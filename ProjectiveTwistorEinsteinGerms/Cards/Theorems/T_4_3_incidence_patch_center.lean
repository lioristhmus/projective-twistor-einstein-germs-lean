module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_incidence_comparison_patch

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology

/-- In any valid comparison patch, its actual central value lies on the target central sky at precisely its recorded projective direction. -/
def T_4_3_incidence_patch_center : Prop :=
  ∀ (ι κ : Type) (g : MetricField) (U : ι → Set (Fin 5 → ℂ))
    (O : ι → ι → Set (Fin 5 → ℂ)) (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (U' : κ → Set (Fin 5 → ℂ)) (O' : κ → κ → Set (Fin 5 → ℂ))
    (φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α' : κ → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (Q' : MPt → Bool → Bool → ℂ × ℂ → κ × (Fin 5 → ℂ))
    (F : Point → Matrix Index Index ℂ) (lab : κ → Bool × Bool)
    (P : RayIncidencePatch ι κ) (z : ℂ × ℂ),
    F 0 = 1 → IsRayIncidencePatchAt g U O φ α Q U' O' φ' α' Q' F lab P z →
    let c := P.sourceSpin
    let i := P.sourceChart
    let j := P.targetChart
    let d := lab j
    let y := atlasCoord φ (Q 0 c.1 c.2 z) i
    let w := P.forward y
    AtlasSame O φ (Q 0 c.1 c.2 z) (i,y) ∧
      AtlasSame O' φ' (j,w) (Q' 0 d.1 d.2 (hitDir w)) ∧
      ∃ v : MPt, (∃ ν : ℂ, ν ≠ 0 ∧ ∀ t, metricPair (g 0) v t = ν * skyKod φ α Q 0 t c.1 c.2 z i) ∧
        ∃ t : ℂ, t ≠ 0 ∧ v = t • nullDir d (hitDir w)

end ProjectiveTwistorEinsteinGerms.Cards
