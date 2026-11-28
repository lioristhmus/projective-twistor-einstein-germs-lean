module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_hessian_symmetric
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology BigOperators

theorem S_5_3_native_hessian_symmetric_v1.main (f : K5Dir → ℂ) (q : K5Dir) (hf : AnalyticAt ℂ f q)
    (a b : Fin 2) : nativeAngleHessian f q a b = nativeAngleHessian f q b a := by
  have reg := hf.fderiv.differentiableAt
  have near : ∀ᶠ x in 𝓝 q, HasFDerivAt f (fderiv ℂ f x) x :=
    hf.eventually_analyticAt.mono fun _ h => h.differentiableAt.hasFDerivAt
  have read (v : K5Dir) (u : K5Dir) :
      fderiv ℂ (fun x => fderiv ℂ f x v) q u = fderiv ℂ (fderiv ℂ f) q u v := by
    rw [fderiv_clm_apply reg (differentiableAt_const _)]
    simp
  unfold nativeAngleHessian
  rw [read,read]
  exact second_derivative_symmetric_of_eventually near reg.hasFDerivAt (Pi.single a 1) (Pi.single b 1)

theorem S_5_3_native_hessian_symmetric_v1 : T_5_3_native_hessian_symmetric :=
  @S_5_3_native_hessian_symmetric_v1.main

end ProjectiveTwistorEinsteinGerms.Cards
