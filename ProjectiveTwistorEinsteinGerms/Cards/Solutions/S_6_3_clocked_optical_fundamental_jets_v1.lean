module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_clocked_optical_fundamental_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_optical_cartan_coefficients
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_optical_fundamental_jet
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_clocked_optical_potential_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_clocked_optical_potential_jets
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import ProjectiveTwistorEinsteinGerms.Formal.TangentMetric
public import ProjectiveTwistorEinsteinGerms.Formal.JacobiLinearity
public import ProjectiveTwistorEinsteinGerms.Formal.JacobiSpatial
public import ProjectiveTwistorEinsteinGerms.Formal.JacobiPolynomial
public import ProjectiveTwistorEinsteinGerms.Formal.JacobiNaturality
public import ProjectiveTwistorEinsteinGerms.Formal.Jacobi
public import ProjectiveTwistorEinsteinGerms.Amplitude.LocalStructure
public import ProjectiveTwistorEinsteinGerms.Amplitude.SmallExtension
public import ProjectiveTwistorEinsteinGerms.Amplitude.Truncation
public import ProjectiveTwistorEinsteinGerms.Amplitude.Algebra
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Data.Matrix.Mul

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Set Filter
open scoped Topology

theorem S_6_3_clocked_optical_fundamental_jets_v1.main (eqn : T_6_3_optical_cartan_coefficients) (unique : T_6_3_optical_fundamental_jet) (analyticAt_clockedOpticalPotential : T_5_3_clocked_optical_potential_analytic) (opticalPotentialJets_of_clockedGraphJets : T_6_3_clocked_optical_potential_jets)
    (N : ℕ) {r : ℝ} (hr : 0 < r)
    (U : Set ℂ) (o : IsOpen U) (conn : IsPreconnected U) (zero : 0 ∈ U)
    (G H F E : ℂ × ℂ → Fin 2 → Fin 2 → ℂ)
    (gA : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) r ×ˢ U))
    (hA : AnalyticOnNhd ℂ H (Metric.ball (0 : ℂ) r ×ˢ U))
    (fA : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) r ×ˢ U))
    (eA : AnalyticOnNhd ℂ E (Metric.ball (0 : ℂ) r ×ˢ U))
    (unit : ∀ t ∈ U, (matDeriv 1 (fun u => G (0,u)) t).det ≠ 0)
    (uG : ∀ p ∈ Metric.ball (0 : ℂ) r ×ˢ U, (matDeriv 1 (fun t => G (p.1,t)) p.2).det ≠ 0)
    (uH : ∀ p ∈ Metric.ball (0 : ℂ) r ×ˢ U, (matDeriv 1 (fun t => H (p.1,t)) p.2).det ≠ 0)
    (f : ∀ ε ∈ Metric.ball (0 : ℂ) r,
      IsOpticalFundamentalOn U (opticalPotential (fun t => G (ε,t))) (fun t => F (ε,t)))
    (e : ∀ ε ∈ Metric.ball (0 : ℂ) r,
      IsOpticalFundamentalOn U (opticalPotential (fun t => H (ε,t))) (fun t => E (ε,t)))
    (same : ∀ t ∈ U, ∀ a b, jetTrunc N (fun ε => G (ε,t) a b) =
      jetTrunc N (fun ε => H (ε,t) a b)) :
    EqOn (fun t i j => jetTrunc N (fun ε => F (ε,t) i j))
      (fun t i j => jetTrunc N (fun ε => E (ε,t) i j)) U := by
  let K := fun u : ℂ × ℂ => opticalPotential (fun t => G (u.1,t)) u.2
  let L := fun u : ℂ × ℂ => opticalPotential (fun t => H (u.1,t)) u.2
  have kA : AnalyticOnNhd ℂ K (Metric.ball (0 : ℂ) r ×ˢ U) :=
    fun p hp => analyticAt_clockedOpticalPotential G p (gA p hp) (uG p hp)
  have lA : AnalyticOnNhd ℂ L (Metric.ball (0 : ℂ) r ×ˢ U) :=
    fun p hp => analyticAt_clockedOpticalPotential H p (hA p hp) (uH p hp)
  have data (J : ℂ × ℂ → Fin 2 → Fin 2 → ℂ)
      (a : AnalyticOnNhd ℂ J (Metric.ball (0 : ℂ) r ×ˢ U)) (i j : Fin 2) :
      AnalyticOnNhd ℂ (fun p => J p i j) (Metric.ball (0 : ℂ) r ×ˢ U) :=
    fun p hp => (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (a p hp) i)) j
  have fEq := eqn N U r K F o hr kA (data F fA) f
  have eEq := eqn N U r L E o hr lA (data E eA) e
  have potential (t : ℂ) (ht : t ∈ U) :
      jetTrunc N (fun ε => K (ε,t)) = jetTrunc N (fun ε => L (ε,t)) :=
    opticalPotentialJets_of_clockedGraphJets N G H hr U o t ht gA hA (unit t ht) same
  refine unique N U (fun t => jetTrunc N (fun ε => K (ε,t))) _ _ o conn zero fEq.1
    (eEq.1.trans fEq.1.symm) ?_
  rintro J (rfl | rfl) t ht j k hk
  · exact fEq.2 t ht j k hk
  · rw [potential t ht]
    exact eEq.2 t ht j k hk

theorem S_6_3_clocked_optical_fundamental_jets_v1 (h1 : T_6_3_optical_cartan_coefficients) (h2 : T_6_3_optical_fundamental_jet) (h3 : T_5_3_clocked_optical_potential_analytic) (h4 : T_6_3_clocked_optical_potential_jets) : T_6_3_clocked_optical_fundamental_jets :=
  @S_6_3_clocked_optical_fundamental_jets_v1.main h1 h2 h3 h4

end ProjectiveTwistorEinsteinGerms.Cards
