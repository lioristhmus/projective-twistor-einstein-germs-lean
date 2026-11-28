module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_native_hessian_along_rays
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_hessian_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_hessian_jet
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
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

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude Filter Set
open scoped Topology

def S_6_3_native_hessian_along_rays_v1.HessianAlongPoint (G : ℂ × (MPt × K5Dir) → ℂ) (q : K5Dir)
    (p : ℂ × MPt) (a : Fin 2 × Fin 2) : ℂ :=
  nativeAngleHessian (fun r => G (p.1,p.2,r)) q a.1 a.2

theorem S_6_3_native_hessian_along_rays_v1.main (nativeAngleHessian_analyticAt : T_5_3_native_hessian_analytic) (nativeAngleHessianJet_of_scalarJets : T_5_3_native_hessian_jet) (comp : T_6_jet_multivariate_comp_vec)
    (N : ℕ)
    (V : Set (MPt × K5Dir)) {r : ℝ} (hr : 0 < r) (openV : IsOpen V)
    (G H : ℂ × (MPt × K5Dir) → ℂ)
    (gA : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) r ×ˢ V))
    (hA : AnalyticOnNhd ℂ H (Metric.ball (0 : ℂ) r ×ˢ V))
    (same : ∀ u ∈ V, jetTrunc N (fun ε => G (ε,u)) = jetTrunc N (fun ε => H (ε,u)))
    (q : K5Dir) (x y : ℂ → MPt) (inside : (x 0,q) ∈ V)
    (xA : AnalyticAt ℂ x 0) (yA : AnalyticAt ℂ y 0) (point : jetTruncVec N x = jetTruncVec N y) :
    ∀ a b, jetTrunc N (fun ε => nativeAngleHessian (fun u => G (ε,x ε,u)) q a b) =
      jetTrunc N (fun ε => nativeAngleHessian (fun u => H (ε,y ε,u)) q a b) := by
  have chart (F : ℂ × (MPt × K5Dir) → ℂ)
      (fa : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) r ×ˢ V)) :
      AnalyticAt ℂ (HessianAlongPoint F q) (0,x 0) := by
    let p : (ℂ × MPt) × K5Dir := ((0,x 0),q)
    let reassoc := fun u : (ℂ × MPt) × K5Dir => (u.1.1,u.1.2,u.2)
    have A : AnalyticAt ℂ (fun y => F (reassoc y)) p :=
      (fa (0,x 0,q) ⟨Metric.mem_ball_self hr,inside⟩).comp (f := reassoc)
        ((analyticAt_fst.comp analyticAt_fst).prod
          ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
    apply analyticAt_pi_iff.mpr
    intro a
    exact (nativeAngleHessian_analyticAt (fun y => F (reassoc y)) p A a.1 a.2).comp
      (f := fun u : ℂ × MPt => (u,q)) (analyticAt_id.prod analyticAt_const)
  have nearby : ∀ᶠ w in 𝓝 (x 0), (w,q) ∈ V :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.eventually (openV.mem_nhds inside)
  have eq : ∀ᶠ w in 𝓝 (x 0), jetTruncVec N (fun ε => HessianAlongPoint G q (ε,w)) =
      jetTruncVec N (fun ε => HessianAlongPoint H q (ε,w)) := by
    filter_upwards [nearby] with w hw
    funext a
    exact nativeAngleHessianJet_of_scalarJets N V hr openV G H gA hA same (w,q) hw a.1 a.2
  have jet := comp FixedTangent.Index (Fin 2 × Fin 2) N (HessianAlongPoint G q) (HessianAlongPoint H q) x y
    xA yA (chart G gA) (chart H hA) eq point
  exact fun a b => congrFun jet (a,b)

theorem S_6_3_native_hessian_along_rays_v1 (h1 : T_5_3_native_hessian_analytic) (h2 : T_5_3_native_hessian_jet) (h3 : T_6_jet_multivariate_comp_vec) : T_6_3_native_hessian_along_rays :=
  @S_6_3_native_hessian_along_rays_v1.main h1 h2 h3

end ProjectiveTwistorEinsteinGerms.Cards
