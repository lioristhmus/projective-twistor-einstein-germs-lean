module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_optical_fundamental_eq_on_same_potential
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_solution_transport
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

open Set

theorem S_5_3_optical_fundamental_eq_on_same_potential_v1.main (transport : T_5_3_solution_transport)
    (U : Set ℂ) (κ : ℂ → ℂ) (F H : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (conn : IsPreconnected U)
    (f : IsOpticalFundamentalOn U κ F) (h : IsOpticalFundamentalOn U κ H) : EqOn F H U := by
  intro t ht
  have values (j : Fin 2) :
      (![H t 0 j,H t 1 j] : Fin 2 → ℂ) = (F t).mulVec ![H 0 0 j,H 0 1 j] :=
    transport ℂ U κ F (fun u => H u 0 j) (fun u => H u 1 j) conn f
      (fun u hu => h.2.2.2 u hu j) t ht
  rw [h.2.2.1] at values
  apply Matrix.ext
  intro i j
  have two (A : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) :
      A.mulVec ![(1 : Matrix (Fin 2) (Fin 2) ℂ) 0 j,(1 : Matrix (Fin 2) (Fin 2) ℂ) 1 j] = A.col j := by
    have column : (![ (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 j,
        (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 j ] : Fin 2 → ℂ) = Pi.single j 1 := by
      funext k
      fin_cases k <;> fin_cases j <;> simp [Matrix.one_apply]
    rw [column,Matrix.mulVec_single_one]
  have e := (values j).trans (two (F t) j)
  fin_cases i
  · exact (congrFun e 0).symm
  · exact (congrFun e 1).symm

theorem S_5_3_optical_fundamental_eq_on_same_potential_v1 (h1 : T_5_3_solution_transport) : T_5_3_optical_fundamental_eq_on_same_potential :=
  @S_5_3_optical_fundamental_eq_on_same_potential_v1.main h1

end ProjectiveTwistorEinsteinGerms.Cards
