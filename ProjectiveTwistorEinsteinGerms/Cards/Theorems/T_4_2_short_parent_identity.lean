module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_short_leaf_relation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Metric Set

/-- Two actual geodesic graphs over the same free coordinate with the same
nonempty inner plaque agree on their entire buffered free-coordinate parent. -/
def T_4_2_short_parent_identity : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T : ℝ), IsHitFlowData g F γ ρ₀ R K T →
    ∀ (δ r : ℝ) (p : Index) (x k y l : Point) (θ η : ℂ → ℂ),
      ‖x‖ < R → ‖k‖ < K → ‖y‖ < R → ‖l‖ < K →
      let U := ball (0 : ℂ) δ
      let f := γ x k
      let h := γ y l
      DifferentiableOn ℂ θ U → DifferentiableOn ℂ η U →
      (∀ u ∈ U, ‖θ u‖ < T/2 ∧ f (θ u) p = u) →
      (∀ u ∈ U, ‖η u‖ < T/2 ∧ h (η u) p = u) →
      (shortGraphPlaque g r δ f θ).Nonempty →
      shortGraphPlaque g r δ f θ ⊆ shortGraphPlaque g r δ h η →
      EqOn (fun u => f (θ u)) (fun u => h (η u)) U
end ProjectiveTwistorEinsteinGerms.Cards
