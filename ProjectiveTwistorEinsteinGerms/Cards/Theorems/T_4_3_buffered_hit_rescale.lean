module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

/-- Re-read any actual normalized sky hit using another allowed launch
velocity on the same line, including its velocity scale and shorter
buffered complex time. -/
def T_4_3_buffered_hit_rescale : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ R K Tm : ℝ),
    (∀ y : Point, ‖y‖ < ρ → (∀ i j, AnalyticAt ℂ (fun u => g u i j) y) ∧ (g y).det ≠ 0) →
    IsGeodesicFlowOn g R K Tm γ →
    (∀ (y v : Point) (t : ℂ), ‖y‖ < R → ‖v‖ < K → ‖t‖ < Tm → ‖γ y v t‖ < ρ) →
    ∀ (x k : Point) (c : Bool × Bool) (w : Fin 5 → ℂ) (b τ a : ℂ),
      ‖x‖ < R → ‖k‖ < K → ‖a • k‖ < K → 1 ≤ ‖a‖ → canonHitAt F γ Tm x k c w b τ →
      canonHitAt F γ Tm x (a • k) c w (a*b) (τ/a)

end ProjectiveTwistorEinsteinGerms.Cards
