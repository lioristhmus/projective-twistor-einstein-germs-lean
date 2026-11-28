module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_clocked_optical_fundamental
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_clocked_hessian_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_clocked_optical_fundamental
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_clocked_optical_potential_analytic
public import Mathlib.Analysis.Complex.Basic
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
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Analytic.Constructions
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticLinearODE
public import ProjectiveTwistorEinsteinGerms.Analysis.VolterraPathDerivative
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticVolterraPath
public import ProjectiveTwistorEinsteinGerms.Analysis.VolterraPrimitive
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticRadialLift
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.ProjIcc
public import ProjectiveTwistorEinsteinGerms.Analysis.ContinuousPathOperator
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticVolterraCommonBall
public import ProjectiveTwistorEinsteinGerms.Analysis.VolterraPathReparameterization
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.TangentCone.Real

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

theorem S_5_3_native_clocked_optical_fundamental_v1.main (analyticAt_nativeClockedOpticalHessian : T_5_3_native_clocked_hessian_analytic) (analyticClockedOpticalFundamental : T_5_3_clocked_optical_fundamental) (analyticAt_clockedOpticalPotential : T_5_3_clocked_optical_potential_analytic) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (G : E × (MPt × K5Dir) → ℂ) (X : E × ℂ → MPt) (angle : E → K5Dir) (p : E)
    (g : AnalyticAt ℂ G (p,X (p,0),angle p)) (x : AnalyticAt ℂ X (p,0))
    (q : AnalyticAt ℂ angle p)
    (unit : (matDeriv 1 (fun t => nativeClockedOpticalHessian G X angle (p,t)) 0).det ≠ 0) :
    ∃ (H : E × ℂ → Fin 2 → Fin 2 → ℂ) (r : ℝ), 0 < r ∧
      AnalyticOnNhd ℂ H (Metric.ball p r ×ˢ Metric.ball (0 : ℂ) r) ∧
      ∀ u ∈ Metric.ball p r, IsOpticalFundamentalOn (Metric.ball (0 : ℂ) r)
        (opticalPotential (fun t => nativeClockedOpticalHessian G X angle (u,t))) (fun t => H (u,t)) := by
  have h := analyticAt_nativeClockedOpticalHessian G X angle (p,0) g x q
  exact analyticClockedOpticalFundamental
    (fun u => opticalPotential (fun t => nativeClockedOpticalHessian G X angle (u.1,t)) u.2) p
      (analyticAt_clockedOpticalPotential _ (p,0) h unit)

theorem S_5_3_native_clocked_optical_fundamental_v1 (h1 : T_5_3_native_clocked_hessian_analytic) (h2 : T_5_3_clocked_optical_fundamental) (h3 : T_5_3_clocked_optical_potential_analytic) : T_5_3_native_clocked_optical_fundamental :=
  @S_5_3_native_clocked_optical_fundamental_v1.main h1 h2 h3

end ProjectiveTwistorEinsteinGerms.Cards
