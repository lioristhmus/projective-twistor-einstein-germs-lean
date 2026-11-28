module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_clocked_hessian_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_hessian_analytic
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

theorem S_5_3_native_clocked_hessian_analytic_v1.main (nativeAngleHessian_analyticAt : T_5_3_native_hessian_analytic) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (G : E × (MPt × K5Dir) → ℂ) (X : E × ℂ → MPt) (angle : E → K5Dir) (p : E × ℂ)
    (g : AnalyticAt ℂ G (p.1,X p,angle p.1)) (x : AnalyticAt ℂ X p)
    (q : AnalyticAt ℂ angle p.1) :
    AnalyticAt ℂ (nativeClockedOpticalHessian G X angle) p := by
  let input := fun u : (E × ℂ) × K5Dir => (u.1.1,X u.1,u.2)
  let F := G ∘ input
  let lift := fun u : E × ℂ => (u,angle u.1)
  have hi : AnalyticAt ℂ input (p,angle p.1) :=
    (analyticAt_fst.comp analyticAt_fst).prod ((x.comp analyticAt_fst).prod analyticAt_snd)
  have f : AnalyticAt ℂ F (p,angle p.1) := g.comp (f := input) (x := (p,angle p.1)) hi
  have li : AnalyticAt ℂ lift p := analyticAt_id.prod (q.comp analyticAt_fst)
  exact analyticAt_pi_iff.mpr fun a => analyticAt_pi_iff.mpr fun b =>
    (nativeAngleHessian_analyticAt F (p,angle p.1) f a b).comp (f := lift) (x := p) li

theorem S_5_3_native_clocked_hessian_analytic_v1 (h1 : T_5_3_native_hessian_analytic) : T_5_3_native_clocked_hessian_analytic :=
  @S_5_3_native_clocked_hessian_analytic_v1.main h1

end ProjectiveTwistorEinsteinGerms.Cards
