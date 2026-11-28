module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNonlinearMetricPullback

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent CoordinateFields PlaneWaves Set Filter
open ActualNonlinearMetricPullback (jacobian pullback)
open scoped Topology

/-- Joint analyticity of the pullback by a joint evaluation map (`jointEvaluationPullback`). -/
def T_6_2_joint_evaluation_pullback : Prop :=
  ∀ {E : Type}
    [NormedAddCommGroup E]
    [NormedSpace ℂ E]
    (G : E × Point → Point)
    (g : E → MetricField)
    (p : E)
    (x : Point)
    (_ : AnalyticAt ℂ G (p,x))
    (_ : ∀ i j, AnalyticAt ℂ (fun v : E × Point => g v.1 v.2 i j) (p,G (p,x))),
    (∀ i j, AnalyticAt ℂ (fun v : E × Point => pullback (fun y => G (v.1,y)) (g v.1) v.2 i j) (p,x))

end ProjectiveTwistorEinsteinGerms.Cards
