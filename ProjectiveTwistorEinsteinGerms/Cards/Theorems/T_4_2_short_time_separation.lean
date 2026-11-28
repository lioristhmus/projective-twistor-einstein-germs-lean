module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields WithLp

/-- Two arbitrary parameters in one buffered transverse ray chart satisfy
the time estimate in the distinguished coordinate. On the Hermitian inner
ball this bounds their difference by four times the radius. -/
def T_4_2_short_time_separation : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T : ℝ), IsHitFlowData g F γ ρ₀ R K T →
    ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ canonChart R c →
    let f := γ (hitBase c w) (canonDir F c w)
    let p := (p1Hat c.1,p1Hat c.2)
    ∀ s t : ℂ, ‖s‖ < T → ‖t‖ < T →
      ‖t-s‖ ≤ 2*‖f t p - f s p‖ ∧
      ∀ r : ℝ, ‖(toLp 2 (f s) : EuclideanSpace ℂ Index)‖ < r →
        ‖(toLp 2 (f t) : EuclideanSpace ℂ Index)‖ < r → ‖t-s‖ < 4*r
end ProjectiveTwistorEinsteinGerms.Cards
