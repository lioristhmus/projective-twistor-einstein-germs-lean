module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

/-- The tangent of the actual sky is exactly the set of rays whose lifted base
variation vanishes modulo the null direction. The lift is contact exactly when its
base variation lies in the metric perpendicular of that same direction. -/
def T_5_3_sky_screen_evaluation : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitFlowData g F γ ρ R K T → 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
    IsHitTransition F γ Tm r e φ →
    ∀ (x : MPt), ‖x‖ < r / 5 → ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι),
    AtlasInChart (fun i j => hitOverlap F γ Tm r (e i) (e j))
      (skyFamily F γ Tm r e x a b z) i →
    let q := fun y : MPt × (ℂ × ℂ) => atlasCoord φ (skyFamily F γ Tm r e y.1 a b y.2) i
    let L := fderiv ℂ q (x,z)
    let D := fderiv ℂ (fun y => q (x,y)) z
    let k := (F x).mulVec (nullDir (a,b) z)
    let α := hilbertForm g F e i (q (x,z))
    Function.Surjective L ∧ ∀ (v : MPt) (w : ℂ × ℂ),
      (α (L (v,w)) = 0 ↔ metricPair (g x) k v = 0) ∧
      ((∃ u, D u = L (v,w)) ↔ ∃ c : ℂ, v = c • k)

end ProjectiveTwistorEinsteinGerms.Cards
