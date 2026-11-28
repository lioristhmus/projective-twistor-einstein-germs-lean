module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_native_clocked_optical_hessian

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- Internal auxiliary card (§5.3). -/
def T_5_3_native_clocked_hessian_analytic : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (G : E × (MPt × K5Dir) → ℂ) (X : E × ℂ → MPt) (angle : E → K5Dir) (p : E × ℂ),
    (AnalyticAt ℂ G (p.1,X p,angle p.1)) →
    (AnalyticAt ℂ X p) →
    (AnalyticAt ℂ angle p.1) →
    (AnalyticAt ℂ (nativeClockedOpticalHessian G X angle) p)

end ProjectiveTwistorEinsteinGerms.Cards
