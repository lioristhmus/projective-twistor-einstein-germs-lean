module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- Internal auxiliary card (Proposition 4.2). A metric germ jointly analytic in amplitude and space supplies a
jointly analytic actual radial frame. The prescribed frame is identified
with the analytic frame slice by slice by radial uniqueness. -/
def T_4_2_actual_radial_frame_joint_of_metric_at_mark : Prop :=
  ∀ (g : ℂ → MetricField) (E : ℂ → Point → Matrix Index Index ℂ) (γ : ℂ → Point → Point → ℂ → Point) {ρ R K T : ℝ},
    (∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (g ε) (E ε) (γ ε) ρ R K T) →
    (∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) (0, 0)) →
    (∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => E z.1 z.2 i j) (0, 0))

end ProjectiveTwistorEinsteinGerms.Cards
