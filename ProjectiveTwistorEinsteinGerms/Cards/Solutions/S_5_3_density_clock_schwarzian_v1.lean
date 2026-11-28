module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_density_clock_schwarzian
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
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
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

theorem S_5_3_density_clock_schwarzian_v1.main (f σ : ℂ → ℂ) (u c : ℂ)
    (hσ : AnalyticAt ℂ σ u) (unit : σ u ≠ 0) (calibration : c ≠ 0)
    (clock : deriv f =ᶠ[𝓝 u] fun t => c * (σ t)⁻¹ ^ 2) :
    (1 / 2 : ℂ) * (iteratedDeriv 3 f u / deriv f u -
      (3 / 2 : ℂ) * (iteratedDeriv 2 f u / deriv f u) ^ 2) =
      -iteratedDeriv 2 σ u / σ u := by
  have invD (t : ℂ) (ha : AnalyticAt ℂ σ t) (hnt : σ t ≠ 0) :
      HasDerivAt (fun w => (σ w)⁻¹) (-(deriv σ t) / σ t ^ 2) t := by
    simpa [neg_div] using ha.differentiableAt.hasDerivAt.fun_inv hnt
  have second : deriv (deriv f) =ᶠ[𝓝 u]
      fun t => c * (-2 * ((σ t)⁻¹ ^ 3 * deriv σ t)) := by
    filter_upwards [clock.eventuallyEq_nhds,hσ.eventually_analyticAt,
      hσ.continuousAt.eventually_ne unit] with t ht hA htUnit
    rw [ht.deriv_eq]
    have hd := ((invD t hA htUnit).fun_pow 2).const_mul c
    rw [hd.deriv]
    simp only [Nat.reduceSub,pow_one,Nat.cast_ofNat,inv_pow]
    field_simp [htUnit]
  have third : deriv (deriv (deriv f)) u =
      c * (6 * (σ u)⁻¹ ^ 4 * (deriv σ u) ^ 2 - 2 * (σ u)⁻¹ ^ 3 * deriv (deriv σ) u) := by
    rw [second.deriv_eq]
    have hd := ((((invD u hσ unit).fun_pow 3).fun_mul
      hσ.deriv.differentiableAt.hasDerivAt).const_mul (-2)).const_mul c
    rw [hd.deriv]
    simp only [Nat.reduceSub,Nat.cast_ofNat,inv_pow]
    field_simp [unit]
    ring
  simp only [iteratedDeriv_succ,iteratedDeriv_zero]
  rw [clock.eq_of_nhds,second.eq_of_nhds,third]
  simp only [inv_pow]
  field_simp [unit,calibration]
  ring

theorem S_5_3_density_clock_schwarzian_v1 : T_5_3_density_clock_schwarzian :=
  @S_5_3_density_clock_schwarzian_v1.main

end ProjectiveTwistorEinsteinGerms.Cards
