module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_joint_evaluation_pullback
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNonlinearMetricPullback

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section JointEvaluationPullback

open FixedTangent CoordinateFields PlaneWaves Set Filter
open ActualNonlinearMetricPullback (jacobian pullback)
open scoped Topology

/-- The matrix here differentiates in the point variables of the very same
joint inverse evaluation map; it does not differentiate the parameters. -/
theorem S_6_2_joint_evaluation_pullback_v1.jointEvaluationPullback {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (G : E × Point → Point) (g : E → MetricField) (p : E) (x : Point)
    (reg : AnalyticAt ℂ G (p,x)) (mg : ∀ i j, AnalyticAt ℂ (fun v : E × Point => g v.1 v.2 i j) (p,G (p,x))) :
    ∀ i j, AnalyticAt ℂ (fun v : E × Point => pullback (fun y => G (v.1,y)) (g v.1) v.2 i j) (p,x) := by
  have entry (a i : Index) : AnalyticAt ℂ (fun q : E × Point => jacobian (fun y => G (q.1,y)) q.2 a i) (p,x) := by
    let v : Point := Pi.single i 1
    let ev := ContinuousLinearMap.apply ℂ Point ((0:E),v)
    let pr : Point →L[ℂ] ℂ := ContinuousLinearMap.proj a
    have an := ((pr.comp ev).analyticAt (fderiv ℂ G (p,x))).comp (f := fderiv ℂ G) reg.fderiv
    apply an.congr
    filter_upwards [reg.eventually_analyticAt] with q hq
    have inc := (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id (𝕜 := ℂ) q.2)
    have der := (hq.differentiableAt.hasFDerivAt.comp q.2 inc).fderiv
    exact (congrArg (fun l : Point →L[ℂ] Point => l v a) der).symm
  have mid (a b : Index) : AnalyticAt ℂ (fun q : E × Point => g q.1 (G q) a b) (p,x) :=
    AnalyticAt.comp (g := fun q : E × Point => g q.1 q.2 a b) (f := fun q : E × Point => (q.1,G q))
      (mg a b) (analyticAt_fst.prod reg)
  intro i j
  change AnalyticAt ℂ (fun q : E × Point => ∑ b : Index, (∑ a : Index,
    jacobian (fun y => G (q.1,y)) q.2 a i * g q.1 (G q) a b) * jacobian (fun y => G (q.1,y)) q.2 b j) (p,x)
  exact Finset.analyticAt_fun_sum _ fun b _ => (Finset.analyticAt_fun_sum _ fun a _ =>
    (entry a i).fun_mul (mid a b)).fun_mul (entry b j)

end JointEvaluationPullback

/-- Joint analyticity of the pullback by a joint evaluation map (`jointEvaluationPullback`). -/
theorem S_6_2_joint_evaluation_pullback_v1
 :
    T_6_2_joint_evaluation_pullback :=
  S_6_2_joint_evaluation_pullback_v1.jointEvaluationPullback 

end ProjectiveTwistorEinsteinGerms.Cards
