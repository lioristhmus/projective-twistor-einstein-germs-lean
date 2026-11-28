module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_clocked_optical_fundamental
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticLinearODE
public import ProjectiveTwistorEinsteinGerms.Analysis.VolterraPathDerivative
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticVolterraPath
public import ProjectiveTwistorEinsteinGerms.Analysis.VolterraPrimitive
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticRadialLift
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

abbrev S_5_3_clocked_optical_fundamental_v1.OpticalMat := Fin 2 → Fin 2 → ℂ

def S_5_3_clocked_optical_fundamental_v1.opticalTopOperator : OpticalMat →L[ℂ] OpticalMat :=
  ContinuousLinearMap.pi fun a =>
    ![-(ContinuousLinearMap.proj 1 : OpticalMat →L[ℂ] (Fin 2 → ℂ)),0] a

def S_5_3_clocked_optical_fundamental_v1.opticalBottomOperator : OpticalMat →L[ℂ] OpticalMat :=
  ContinuousLinearMap.pi fun a =>
    ![0,(ContinuousLinearMap.proj 0 : OpticalMat →L[ℂ] (Fin 2 → ℂ))] a

theorem S_5_3_clocked_optical_fundamental_v1.main {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (κ : E × ℂ → ℂ) (p : E) (analytic : AnalyticAt ℂ κ (p,0)) :
    ∃ (F : E × ℂ → Fin 2 → Fin 2 → ℂ) (r : ℝ), 0 < r ∧
      AnalyticOnNhd ℂ F (Metric.ball p r ×ˢ Metric.ball (0 : ℂ) r) ∧
      ∀ q ∈ Metric.ball p r, IsOpticalFundamentalOn (Metric.ball (0 : ℂ) r) (fun t => κ (q,t))
        (fun t => F (q,t)) := by
  let A := fun u => opticalTopOperator + κ u • opticalBottomOperator
  have a : AnalyticAt ℂ A (p,0) := analyticAt_const.add (analytic.smul analyticAt_const)
  let identity : OpticalMat := (1 : Matrix (Fin 2) (Fin 2) ℂ)
  obtain ⟨F,r,hr,hol,origin,equation⟩ :=
    AnalyticLinearODE.exists_analytic_initialized_solution A p a identity
  have prod (q : E) (hq : q ∈ Metric.ball p r) (t : ℂ) (ht : t ∈ Metric.ball (0 : ℂ) r) :
      (q,t) ∈ Metric.ball (p,0) r := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hq,ht⟩
  refine ⟨F,r,hr,fun u hu => hol u (prod u.1 hu.1 u.2 hu.2),?_⟩
  intro q hq
  have zero := Metric.mem_ball_self (x := (0 : ℂ)) hr
  exact ⟨Metric.isOpen_ball,zero,origin (q,0) (prod q hq 0 zero),fun t ht b => by
    have d := equation (q,t) (prod q hq t ht)
    let read (a : Fin 2) : OpticalMat →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj b : (Fin 2 → ℂ) →L[ℂ] ℂ).comp (ContinuousLinearMap.proj a)
    have d₀ := (read 0).hasFDerivAt.comp_hasDerivAt t d
    have d₁ := (read 1).hasFDerivAt.comp_hasDerivAt t d
    exact ⟨by simpa [read,A,opticalTopOperator,opticalBottomOperator,Function.comp_def] using d₀,
      by simpa [read,A,opticalTopOperator,opticalBottomOperator,Function.comp_def] using d₁⟩⟩

theorem S_5_3_clocked_optical_fundamental_v1 : T_5_3_clocked_optical_fundamental :=
  @S_5_3_clocked_optical_fundamental_v1.main

end ProjectiveTwistorEinsteinGerms.Cards
