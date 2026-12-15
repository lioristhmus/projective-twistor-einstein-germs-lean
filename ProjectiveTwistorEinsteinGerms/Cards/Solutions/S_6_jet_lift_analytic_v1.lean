module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_lift_analytic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude

theorem S_6_jet_lift_analytic_v1.main (N : ℕ) (b : JetAlgebra N) (z : ℂ) :
    AnalyticAt ℂ (jetLift N b) z := by
  change AnalyticAt ℂ (fun ε => (coefficientPolynomial N b).eval ε) z
  generalize coefficientPolynomial N b = p
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.fun_add hq
  | monomial k a =>
      simp only [Polynomial.eval_monomial]
      fun_prop

theorem S_6_jet_lift_analytic_v1 : T_6_jet_lift_analytic := by
  unfold T_6_jet_lift_analytic
  exact S_6_jet_lift_analytic_v1.main

end ProjectiveTwistorEinsteinGerms.Cards
