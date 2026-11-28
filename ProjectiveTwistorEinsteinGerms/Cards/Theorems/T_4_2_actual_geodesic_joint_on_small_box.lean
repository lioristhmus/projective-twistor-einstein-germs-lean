module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- Internal auxiliary card (Proposition 4.2). Joint regularity of the actual selected flow on one launch ball and one
time disc follows from joint metric regularity just at the mark. The
flow of the bounded metric box is identified with each actual physical
flow by uniqueness in its original ambient metric ball. -/
def T_4_2_actual_geodesic_joint_on_small_box : Prop :=
  ∀ (g : ℂ → MetricField) (E : ℂ → Point → Matrix Index Index ℂ) (γ : ℂ → Point → Point → ℂ → Point) {ρ R K T : ℝ},
    (∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (g ε) (E ε) (γ ε) ρ R K T) →
    (∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) (0, 0)) →
    (∃ a b t : ℝ, 0 < a ∧ 0 < b ∧ 0 < t ∧ b ≤ R ∧ t ≤ T ∧
    AnalyticOnNhd ℂ (fun z : ℂ × (Point × Point × ℂ) => γ z.1 z.2.1 z.2.2.1 z.2.2.2)
      (Metric.ball (0 : ℂ) a ×ˢ flowDom b K t))

end ProjectiveTwistorEinsteinGerms.Cards
