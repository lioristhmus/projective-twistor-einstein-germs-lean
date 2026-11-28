module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_optical_jet_analytic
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

theorem S_5_3_native_optical_jet_analytic_v1.analyticAt_anglePartial (f : K5Dir → ℂ) (q : K5Dir) (hf : AnalyticAt ℂ f q)
    (a : Fin 2) : AnalyticAt ℂ (fun p => fderiv ℂ f p (Pi.single a 1)) q :=
  ((ContinuousLinearMap.apply ℂ ℂ (Pi.single a 1 : K5Dir)).analyticAt _).comp hf.fderiv

theorem S_5_3_native_optical_jet_analytic_v1.main (f : K5Dir → ℂ) (q : K5Dir) (hf : AnalyticAt ℂ f q) :
    AnalyticAt ℂ (k5Jet1 f) q := by
  have proj (a : Fin 2) : AnalyticAt ℂ (fun p : K5Dir => p a) q :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) a).analyticAt q
  apply analyticAt_pi_iff.mpr
  intro a
  fin_cases a
  · exact hf.sub ((proj 0).mul (analyticAt_anglePartial f q hf 0))
  · exact analyticAt_anglePartial f q hf 0
  · exact proj 0
  · exact (analyticAt_anglePartial f q hf 1).neg
  · exact proj 1

theorem S_5_3_native_optical_jet_analytic_v1 : T_5_3_native_optical_jet_analytic :=
  @S_5_3_native_optical_jet_analytic_v1.main

end ProjectiveTwistorEinsteinGerms.Cards
