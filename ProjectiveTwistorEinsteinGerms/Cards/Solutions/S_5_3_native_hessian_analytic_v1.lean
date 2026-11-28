module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_hessian_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_hessian_joint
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

theorem S_5_3_native_hessian_analytic_v1.analyticIteratedDerivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (G : E × K5Dir → ℂ) (p : E × K5Dir)
    (h : AnalyticAt ℂ G p) (n : ℕ) : AnalyticAt ℂ (iteratedFDeriv ℂ n G) p := by
  have an : AnalyticOnNhd ℂ G {u | AnalyticAt ℂ G u} := fun _ hu => hu
  exact an.iteratedFDeriv n p h

theorem S_5_3_native_hessian_analytic_v1.main (nativeAngleHessian_eq_joint : T_5_3_native_hessian_joint) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (G : E × K5Dir → ℂ) (p : E × K5Dir)
    (hG : AnalyticAt ℂ G p) (a b : Fin 2) :
    AnalyticAt ℂ (fun u : E × K5Dir => nativeAngleHessian (fun q => G (u.1,q)) u.2 a b) p := by
  let v : Fin 2 → E × K5Dir := ![jointAngleVector a,jointAngleVector b]
  have h : AnalyticAt ℂ (fun u => iteratedFDeriv ℂ 2 G u v) p :=
    ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin 2 => E × K5Dir) ℂ v).analyticAt _).comp
      (analyticIteratedDerivative G p hG 2)
  exact h.congr (hG.eventually_analyticAt.mono fun u hgu => (nativeAngleHessian_eq_joint G u hgu a b).symm)

theorem S_5_3_native_hessian_analytic_v1 (h1 : T_5_3_native_hessian_joint) : T_5_3_native_hessian_analytic :=
  @S_5_3_native_hessian_analytic_v1.main h1

end ProjectiveTwistorEinsteinGerms.Cards
