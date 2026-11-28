module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves

/-- A jointly holomorphic family of marked metrics, with common entry bounds
for the metric and its inverse, admits joint radial frames and joint geodesic
flows realizing `IsHitFlowData` with common constants `ρ₀, R, 5, T`. -/
def T_4_2_family_hit_flow_data : Prop :=
  ∀ ρ₀ B : ℝ, 0 < ρ₀ →
    ∃ R T : ℝ, 0 < R ∧ 3 * R ≤ T ∧ R < ρ₀ ∧
      ∀ (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
        (U : Set Q) (g : Q × Point → Matrix Index Index ℂ),
        IsOpen U →
        (∀ a b, AnalyticOnNhd ℂ (fun p => g p a b) (U ×ˢ Metric.ball (0 : Point) ρ₀)) →
        (∀ p ∈ U ×ˢ Metric.ball (0 : Point) ρ₀,
          (∀ a b, g p a b = g p b a) ∧ (g p).det ≠ 0 ∧
          ∀ a b, ‖g p a b‖ ≤ B ∧ ‖(g p)⁻¹ a b‖ ≤ B) →
        (∀ q ∈ U, g (q, 0) = metric) →
        ∃ (F : Q × Point → Matrix Index Index ℂ) (γ : Q × (Point × Point × ℂ) → Point),
          (∀ a b, AnalyticOnNhd ℂ (fun p => F p a b) (U ×ˢ Metric.ball (0 : Point) R)) ∧
          AnalyticOnNhd ℂ γ (U ×ˢ flowDom R 5 T) ∧
          ∀ q ∈ U, IsHitFlowData (fun x => g (q, x)) (fun x => F (q, x))
            (fun x k t => γ (q, x, k, t)) ρ₀ R 5 T

end ProjectiveTwistorEinsteinGerms.Cards
