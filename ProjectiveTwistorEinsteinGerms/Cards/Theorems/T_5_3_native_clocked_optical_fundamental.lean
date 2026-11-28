module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_native_clocked_optical_hessian
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_cauchy

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- Internal auxiliary card (§5.3). Run the initialized optical ODE using the genuine clocked Hessian. The
determinant at the marked time is the only regularity test on the graph. -/
def T_5_3_native_clocked_optical_fundamental : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (G : E × (MPt × K5Dir) → ℂ) (X : E × ℂ → MPt) (angle : E → K5Dir) (p : E),
    (AnalyticAt ℂ G (p,X (p,0),angle p)) →
    (AnalyticAt ℂ X (p,0)) →
    (AnalyticAt ℂ angle p) →
    ((matDeriv 1 (fun t => nativeClockedOpticalHessian G X angle (p,t)) 0).det ≠ 0) →
    (∃ (H : E × ℂ → Fin 2 → Fin 2 → ℂ) (r : ℝ), 0 < r ∧
    AnalyticOnNhd ℂ H (Metric.ball p r ×ˢ Metric.ball (0 : ℂ) r) ∧
    ∀ u ∈ Metric.ball p r, IsOpticalFundamentalOn (Metric.ball (0 : ℂ) r)
      (opticalPotential (fun t => nativeClockedOpticalHessian G X angle (u,t))) (fun t => H (u,t)))

end ProjectiveTwistorEinsteinGerms.Cards
