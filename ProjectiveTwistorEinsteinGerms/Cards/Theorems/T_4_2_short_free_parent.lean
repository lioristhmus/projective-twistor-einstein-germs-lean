module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric

/-- On the same disc of radius T/8 for every transverse chart point, the distinguished
spatial coordinate has a single holomorphic inverse time in the buffered flow disc. -/
def T_4_2_short_free_parent : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T : ℝ), IsHitFlowData g F γ ρ₀ R K T →
    ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ canonChart R c →
    let p := (p1Hat c.1, p1Hat c.2)
    let γw := γ (hitBase c w) (canonDir F c w)
    ∃ θ : ℂ → ℂ, DifferentiableOn ℂ θ (ball 0 (T / 8)) ∧ θ 0 = 0 ∧
      ∀ u ∈ ball 0 (T / 8), ‖θ u‖ ≤ 4 * ‖u‖ ∧ ‖θ u‖ < T / 2 ∧ γw (θ u) p = u ∧
        (∀ t : ℂ, ‖t‖ < T → γw t p = u → t = θ u)

end ProjectiveTwistorEinsteinGerms.Cards
