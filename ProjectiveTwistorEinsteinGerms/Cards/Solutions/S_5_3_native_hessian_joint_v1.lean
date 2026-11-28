module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_hessian_joint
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

theorem S_5_3_native_hessian_joint_v1.analyticIteratedDerivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (G : E × K5Dir → ℂ) (p : E × K5Dir)
    (h : AnalyticAt ℂ G p) (n : ℕ) : AnalyticAt ℂ (iteratedFDeriv ℂ n G) p := by
  have an : AnalyticOnNhd ℂ G {u | AnalyticAt ℂ G u} := fun _ hu => hu
  exact an.iteratedFDeriv n p h

theorem S_5_3_native_hessian_joint_v1.main (nativeAngleHessian_eq_jointPartial : T_5_3_native_hessian_joint_partial) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (G : E × K5Dir → ℂ) (p : E × K5Dir)
    (hG : AnalyticAt ℂ G p) (a b : Fin 2) :
    nativeAngleHessian (fun q => G (p.1,q)) p.2 a b =
      iteratedFDeriv ℂ 2 G p ![jointAngleVector a,jointAngleVector b] := by
  rw [nativeAngleHessian_eq_jointPartial G p hG a b]
  rw [iteratedFDeriv_succ_apply_left,
    ← fderiv_continuousMultilinear_apply_const_apply (analyticIteratedDerivative G p hG 1).differentiableAt]
  simp only [iteratedFDeriv_one_apply,Fin.tail,Matrix.cons_val_zero]; rfl

theorem S_5_3_native_hessian_joint_v1 (h1 : T_5_3_native_hessian_joint_partial) : T_5_3_native_hessian_joint :=
  @S_5_3_native_hessian_joint_v1.main h1

end ProjectiveTwistorEinsteinGerms.Cards
