module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_hessian_joint_partial
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology

theorem S_5_3_native_hessian_joint_partial_v1.main {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (G : E × K5Dir → ℂ) (p : E × K5Dir)
    (hG : AnalyticAt ℂ G p) (a b : Fin 2) :
    nativeAngleHessian (fun q => G (p.1,q)) p.2 a b =
      fderiv ℂ (fun u => fderiv ℂ G u (jointAngleVector b)) p (jointAngleVector a) := by
  let lift := fun q : K5Dir => (p.1,q)
  let A : K5Dir →L[ℂ] E × K5Dir := (0 : K5Dir →L[ℂ] E).prod (ContinuousLinearMap.id ℂ K5Dir)
  have dl (q : K5Dir) : HasFDerivAt lift A q :=
    (hasFDerivAt_const p.1 q).prodMk (hasFDerivAt_id q)
  let h := fun u : E × K5Dir => fderiv ℂ G u (jointAngleVector b)
  have first : (fun q : K5Dir => fderiv ℂ (fun r => G (p.1,r)) q (Pi.single b 1)) =ᶠ[𝓝 p.2]
      h ∘ lift := by
    have near := (dl p.2).continuousAt.tendsto.eventually hG.eventually_analyticAt
    filter_upwards [near] with q hq
    exact congrArg (fun L : K5Dir →L[ℂ] ℂ => L (Pi.single b 1))
      ((hq.differentiableAt.hasFDerivAt.comp q (dl q)).fderiv)
  have reg : DifferentiableAt ℂ h p :=
    ((ContinuousLinearMap.apply ℂ ℂ (jointAngleVector b : E × K5Dir)).differentiableAt).comp p
      hG.fderiv.differentiableAt
  unfold nativeAngleHessian
  rw [first.fderiv_eq, (reg.hasFDerivAt.comp p.2 (dl p.2)).fderiv]
  rfl

theorem S_5_3_native_hessian_joint_partial_v1 : T_5_3_native_hessian_joint_partial :=
  @S_5_3_native_hessian_joint_partial_v1.main

end ProjectiveTwistorEinsteinGerms.Cards
