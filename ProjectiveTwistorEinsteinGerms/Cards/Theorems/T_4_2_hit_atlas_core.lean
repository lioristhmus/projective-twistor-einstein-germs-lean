module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The hit charts form a holomorphic atlas (manuscript 581–594). Under
`IsHitFlowData g F γ ρ₀ R K T`, `0 < r ≤ R`, `3r ≤ Tm ≤ T`, and for any transitions `φ` with
`IsHitTransition`, the hit charts `U i = canonChart r (e i)`, the overlaps
`O i j = hitOverlap F γ Tm r (e i) (e j)` and `φ` form a five-dimensional holomorphic atlas
presentation (`IsHoloAtlas`, including the Hausdorff condition). -/
def T_4_2_hit_atlas_core : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitFlowData g F γ ρ₀ R K T → 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
    IsHitTransition F γ Tm r e φ →
    IsHoloAtlas 5 (fun i => canonChart r (e i))
      (fun i j => hitOverlap F γ Tm r (e i) (e j)) φ

end ProjectiveTwistorEinsteinGerms.Cards
