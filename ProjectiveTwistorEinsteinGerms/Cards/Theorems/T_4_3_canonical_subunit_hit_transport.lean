module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

/-- A short anchor hit with velocity factor strictly inside the buffer
compares to every admitted hit from the same launch. The time of the
second hit is allowed to run through the whole stated time disc. -/
def T_4_3_canonical_subunit_hit_transport : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ R K Tm : ℝ),
    (∀ y : Point, ‖y‖ < ρ → (∀ i j, AnalyticAt ℂ (fun u => g u i j) y) ∧ (g y).det ≠ 0) →
    IsGeodesicFlowOn g R K Tm γ →
    (∀ (y k : Point) (t : ℂ), ‖y‖ < R → ‖k‖ < K → ‖t‖ < Tm → ‖γ y k t‖ < ρ) →
    ∀ (x k : Point) (c d : Bool × Bool) (w v : Fin 5 → ℂ) (b s τ σ : ℂ),
      ‖x‖ < R → ‖k‖ < K → ‖hitBase c w‖ < R → ‖canonDir F c w‖ < K →
      b ≠ 0 → ‖b‖ * (Tm + ‖τ‖) < Tm →
      canonHitAt F γ Tm x k c w b τ → canonHitAt F γ Tm x k d v s σ →
      canonHitAt F γ Tm (hitBase c w) (canonDir F c w) d v (b⁻¹ * s) (b * (σ - τ))

end ProjectiveTwistorEinsteinGerms.Cards
