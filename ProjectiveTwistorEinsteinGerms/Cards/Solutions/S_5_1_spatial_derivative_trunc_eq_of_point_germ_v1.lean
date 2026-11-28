module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_spatial_derivative_trunc_eq_of_point_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_spatial_deriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology

theorem S_5_1_spatial_derivative_trunc_eq_of_point_germ_v1.contactSpatialDerivativeTrunc_coeff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (commute : T_6_jet_coeff_spatial_deriv)
    (N k : ℕ) (F : ℂ × E → ℂ) (x v : E) (aF : AnalyticAt ℂ F (0,x)) :
    jetCoeff N (jetTrunc N (fun ε => fderiv ℂ (fun y => F (ε,y)) x v)) k =
      fderiv ℂ (fun y => jetCoeff N (jetTrunc N (fun ε => F (ε,y))) k) x v := by
  obtain ⟨r, hr, ball⟩ := aF.exists_ball_analyticOnNhd
  have box : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) r ×ˢ Metric.ball x r) := by
    apply ball.mono
    intro p hp
    rw [Metric.mem_ball,Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp hp.1) (Metric.mem_ball.mp hp.2)
  have comparison := (commute E (Metric.ball x r) r F N Metric.isOpen_ball hr box).2
    1 x (Metric.mem_ball_self hr) (fun _ => v) k
  simpa only [iteratedFDeriv_one_apply] using comparison.symm

theorem S_5_1_spatial_derivative_trunc_eq_of_point_germ_v1.main (basic : T_5_jet_coeff_basic) (commute : T_6_jet_coeff_spatial_deriv) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N : ℕ) (F G : ℂ × E → ℂ) (x v : E)
    (aF : AnalyticAt ℂ F (0,x)) (aG : AnalyticAt ℂ G (0,x))
    (same : (fun y => jetTrunc N (fun ε => F (ε,y))) =ᶠ[𝓝 x]
      (fun y => jetTrunc N (fun ε => G (ε,y)))) :
    jetTrunc N (fun ε => fderiv ℂ (fun y => F (ε,y)) x v) =
      jetTrunc N (fun ε => fderiv ℂ (fun y => G (ε,y)) x v) := by
  apply (basic N).2.2.2.2.2
  intro k _
  rw [contactSpatialDerivativeTrunc_coeff commute N k F x v aF,
    contactSpatialDerivativeTrunc_coeff commute N k G x v aG]
  have coeff : (fun y => jetCoeff N (jetTrunc N (fun ε => F (ε,y))) k) =ᶠ[𝓝 x]
      (fun y => jetCoeff N (jetTrunc N (fun ε => G (ε,y))) k) :=
    same.mono fun y h => congrArg (fun w => jetCoeff N w k) h
  rw [coeff.fderiv_eq (𝕜 := ℂ)]

theorem S_5_1_spatial_derivative_trunc_eq_of_point_germ_v1 (h1 : T_5_jet_coeff_basic) (h2 : T_6_jet_coeff_spatial_deriv) : T_5_1_spatial_derivative_trunc_eq_of_point_germ :=
  @S_5_1_spatial_derivative_trunc_eq_of_point_germ_v1.main h1 h2

end ProjectiveTwistorEinsteinGerms.Cards
