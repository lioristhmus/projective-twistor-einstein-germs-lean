module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_density_residual_of_physical_potential
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_projective_covariance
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
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

theorem S_5_3_density_residual_of_physical_potential_v1.main (projective : T_5_3_projective_covariance) (cauchyDensityClockSchwarzian : T_5_3_density_clock_schwarzian)
    (S M : ℂ → Fin 2 → Fin 2 → ℂ) (f σ : ℂ → ℂ) (u c : ℂ)
    (hσ : AnalyticAt ℂ σ u) (unit : σ u ≠ 0) (calibration : c ≠ 0)
    (clockA : AnalyticAt ℂ f u)
    (clock : deriv f =ᶠ[𝓝 u] fun t => c * (σ t)⁻¹ ^ 2)
    (physicalA : AnalyticAt ℂ M (f u)) (regular : (matDeriv 1 M (f u)).det ≠ 0)
    (samePotential : opticalPotential S u = opticalPotential (M ∘ f) u) :
    iteratedDeriv 2 σ u + opticalPotential S u * σ u =
      (c ^ 2 * (σ u)⁻¹ ^ 3) * opticalPotential M (f u) := by
  have clockUnit : deriv f u ≠ 0 := by
    rw [clock.eq_of_nhds]
    exact mul_ne_zero calibration (pow_ne_zero _ (inv_ne_zero unit))
  have compare := (projective M f u physicalA clockA clockUnit regular).2
  have schwarzian := cauchyDensityClockSchwarzian f σ u c hσ unit calibration clock
  rw [← samePotential,schwarzian,clock.eq_of_nhds] at compare
  rw [compare]
  field_simp [unit,calibration]
  ring

theorem S_5_3_density_residual_of_physical_potential_v1 (h1 : T_5_3_projective_covariance) (h2 : T_5_3_density_clock_schwarzian) : T_5_3_density_residual_of_physical_potential :=
  @S_5_3_density_residual_of_physical_potential_v1.main h1 h2

end ProjectiveTwistorEinsteinGerms.Cards
