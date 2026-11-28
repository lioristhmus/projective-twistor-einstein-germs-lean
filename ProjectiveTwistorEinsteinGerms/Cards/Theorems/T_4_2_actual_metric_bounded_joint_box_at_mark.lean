module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- Internal auxiliary card (Proposition 4.2). Actual local joint metrics with physical hit data supply one box of
analyticity and common bounds for the metric and its ordinary inverse. -/
def T_4_2_actual_metric_bounded_joint_box_at_mark : Prop :=
  ∀ (g : ℂ → MetricField) (E : ℂ → Point → Matrix Index Index ℂ) (γ : ℂ → Point → Point → ℂ → Point) {ρ R K T : ℝ},
    (∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (g ε) (E ε) (γ ε) ρ R K T) →
    (∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) (0, 0)) →
    (∃ r M : ℝ, 0 < r ∧ r ≤ R ∧
    (∀ ε ∈ Metric.ball (0 : ℂ) r, IsHitFlowData (g ε) (E ε) (γ ε) ρ R K T) ∧
    (∀ i j, AnalyticOnNhd ℂ (fun z : ℂ × Point => g z.1 z.2 i j)
      (Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : Point) r)) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : Point) r,
      (∀ i j, g z.1 z.2 i j = g z.1 z.2 j i) ∧ (g z.1 z.2).det ≠ 0 ∧
      ∀ i j, ‖g z.1 z.2 i j‖ ≤ M ∧ ‖(g z.1 z.2)⁻¹ i j‖ ≤ M)

end ProjectiveTwistorEinsteinGerms.Cards
