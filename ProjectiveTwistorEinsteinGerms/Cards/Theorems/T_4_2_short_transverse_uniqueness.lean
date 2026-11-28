module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_short_leaf_relation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Metric Set

/-- A nonempty whole inner graph determines its hit in the given transverse
parent, including when the hit lies outside the inner ball. -/
def T_4_2_short_transverse_uniqueness : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T : ℝ), IsHitFlowData g F γ ρ₀ R K T →
    ∀ (δ r : ℝ) (c : Bool × Bool) (w z : Fin 5 → ℂ) (θ η : ℂ → ℂ),
      0 < δ → w ∈ canonChart R c → z ∈ canonChart R c →
      let U := ball (0 : ℂ) δ
      let p := (p1Hat c.1,p1Hat c.2)
      let f := γ (hitBase c w) (canonDir F c w)
      let h := γ (hitBase c z) (canonDir F c z)
      DifferentiableOn ℂ θ U → DifferentiableOn ℂ η U →
      (∀ u ∈ U, ‖θ u‖ < T/2 ∧ f (θ u) p = u) →
      (∀ u ∈ U, ‖η u‖ < T/2 ∧ h (η u) p = u) →
      (shortGraphPlaque g r δ f θ).Nonempty →
      shortGraphPlaque g r δ f θ ⊆ shortGraphPlaque g r δ h η → w = z
end ProjectiveTwistorEinsteinGerms.Cards
