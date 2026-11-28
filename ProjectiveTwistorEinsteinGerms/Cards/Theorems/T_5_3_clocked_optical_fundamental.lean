module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_cauchy
public import Mathlib.Analysis.Analytic.Basic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- Internal auxiliary card (§5.3). Initialize both optical columns on the same source cut. The actual
solution and its complex time ODE share one parameter and time ball. -/
def T_5_3_clocked_optical_fundamental : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (κ : E × ℂ → ℂ) (p : E),
    (AnalyticAt ℂ κ (p,0)) →
    (∃ (F : E × ℂ → Fin 2 → Fin 2 → ℂ) (r : ℝ), 0 < r ∧
    AnalyticOnNhd ℂ F (Metric.ball p r ×ˢ Metric.ball (0 : ℂ) r) ∧
    ∀ q ∈ Metric.ball p r, IsOpticalFundamentalOn (Metric.ball (0 : ℂ) r) (fun t => κ (q,t))
      (fun t => F (q,t)))

end ProjectiveTwistorEinsteinGerms.Cards
