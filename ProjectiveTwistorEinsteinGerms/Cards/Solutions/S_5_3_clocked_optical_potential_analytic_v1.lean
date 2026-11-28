module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_clocked_optical_potential_analytic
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

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Set Filter
open scoped Topology BigOperators

theorem S_5_3_clocked_optical_potential_analytic_v1.analyticAt_clockedPartial {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (G : E × ℂ → ℂ) (p : E × ℂ)
    (h : AnalyticAt ℂ G p) (n : ℕ) :
    AnalyticAt ℂ (fun u : E × ℂ => iteratedDeriv n (fun t => G (u.1,t)) u.2) p := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ n ih =>
    let B := fun u : E × ℂ => iteratedDeriv n (fun t => G (u.1,t)) u.2
    let ev := ContinuousLinearMap.apply ℂ ℂ ((0,1) : E × ℂ)
    have a : AnalyticAt ℂ (fun u : E × ℂ => fderiv ℂ B u (0,1)) p :=
      (ev.analyticAt _).comp ih.fderiv
    apply a.congr
    filter_upwards [ih.eventually_analyticAt] with u hu
    have d := hu.differentiableAt.hasFDerivAt.comp_hasDerivAt u.2
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) u.1 u.2).hasDerivAt
    rw [iteratedDeriv_succ]
    exact d.deriv.symm

theorem S_5_3_clocked_optical_potential_analytic_v1.clockedMatDeriv_entry (S : ℂ → Fin 2 → Fin 2 → ℂ) (t : ℂ)
    (h : AnalyticAt ℂ S t) (n : ℕ) (a b : Fin 2) :
    matDeriv n S t a b = iteratedDeriv n (fun u => S u a b) t := by
  have reg (u : ℂ) (hu : AnalyticAt ℂ S u) : ∀ n, AnalyticAt ℂ (iteratedDeriv n S) u := by
    intro n
    induction n with
    | zero => simpa only [iteratedDeriv_zero] using hu
    | succ n ih => simpa only [iteratedDeriv_succ] using ih.deriv
  induction n generalizing t with
  | zero => simp [matDeriv,iteratedDeriv_zero]
  | succ n ih =>
    have eq : (fun u => iteratedDeriv n S u a b) =ᶠ[𝓝 t]
        fun u => iteratedDeriv n (fun v => S v a b) u :=
      h.eventually_analyticAt.mono fun u hu => ih u hu
    let read : (Fin 2 → Fin 2 → ℂ) →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj b : (Fin 2 → ℂ) →L[ℂ] ℂ).comp (ContinuousLinearMap.proj a)
    have d := read.hasFDerivAt.comp_hasDerivAt t (reg t h n).differentiableAt.hasDerivAt
    simp only [matDeriv,iteratedDeriv_succ,Matrix.of_apply]
    exact d.deriv.symm.trans eq.deriv_eq

abbrev S_5_3_clocked_optical_potential_analytic_v1.DerivativeIndex := Fin 3 × Fin 2 × Fin 2

abbrev S_5_3_clocked_optical_potential_analytic_v1.HessianMatrix := Matrix (Fin 2) (Fin 2) ℂ

def S_5_3_clocked_optical_potential_analytic_v1.matrixOfTimeDerivative (S : DerivativeIndex → ℂ) (k : Fin 3) : HessianMatrix :=
  fun a b => S (k,a,b)

def S_5_3_clocked_optical_potential_analytic_v1.potentialFromTimeDerivatives (M : DerivativeIndex → ℂ) : ℂ :=
  let A := (matrixOfTimeDerivative M 0)⁻¹
  let B := A * matrixOfTimeDerivative M 1
  (1 / 2 : ℂ) * ((1 / 2 : ℂ) • (A * matrixOfTimeDerivative M 2) -
    (3 / 4 : ℂ) • (B * B)).trace

theorem S_5_3_clocked_optical_potential_analytic_v1.analyticAt_potentialFromTimeDerivatives (M : DerivativeIndex → ℂ)
    (unit : (matrixOfTimeDerivative M 0).det ≠ 0) :
    AnalyticAt ℂ potentialFromTimeDerivatives M := by
  let A := fun M : DerivativeIndex → ℂ => (matrixOfTimeDerivative M 0)⁻¹
  let B := fun M : DerivativeIndex → ℂ => A M * matrixOfTimeDerivative M 1
  have var (k : Fin 3) (a b : Fin 2) :
      AnalyticAt ℂ (fun x : DerivativeIndex → ℂ => matrixOfTimeDerivative x k a b) M :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : DerivativeIndex => ℂ) (k,a,b)).analyticAt M
  have inv (a b : Fin 2) : AnalyticAt ℂ (fun x => A x a b) M :=
    AnalyticMatrixInverse.analyticAt_inverse_component (fun x => matrixOfTimeDerivative x 0) (var 0) unit a b
  have prod (F G : (DerivativeIndex → ℂ) → HessianMatrix)
      (f : ∀ a b, AnalyticAt ℂ (fun x => F x a b) M)
      (g : ∀ a b, AnalyticAt ℂ (fun x => G x a b) M) (a b : Fin 2) :
      AnalyticAt ℂ (fun x => (F x * G x) a b) M := by
    simp only [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum Finset.univ fun c _ => (f a c).mul (g c b)
  have base : ∀ a b, AnalyticAt ℂ (fun x => B x a b) M := prod A (fun x => matrixOfTimeDerivative x 1) inv (var 1)
  unfold potentialFromTimeDerivatives
  apply analyticAt_const.mul
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  apply Finset.analyticAt_fun_sum
  intro a _
  exact (analyticAt_const.mul (prod A (fun x => matrixOfTimeDerivative x 2) inv (var 2) a a)).sub
    (analyticAt_const.mul (prod B B base base a a))

theorem S_5_3_clocked_optical_potential_analytic_v1.main {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (G : E × ℂ → Fin 2 → Fin 2 → ℂ) (p : E × ℂ)
    (hG : AnalyticAt ℂ G p) (unit : (matDeriv 1 (fun t => G (p.1,t)) p.2).det ≠ 0) :
    AnalyticAt ℂ (fun u : E × ℂ => opticalPotential (fun t => G (u.1,t)) u.2) p := by
  let read := fun (u : E × ℂ) (a : DerivativeIndex) =>
    matDeriv (a.1.val+1) (fun t => G (u.1,t)) u.2 a.2.1 a.2.2
  have dr (a : DerivativeIndex) : AnalyticAt ℂ (fun u => read u a) p := by
    have gA := (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hG a.2.1)) a.2.2
    apply (analyticAt_clockedPartial (fun u => G u a.2.1 a.2.2) p gA (a.1.val+1)).congr
    filter_upwards [hG.eventually_analyticAt] with u hu
    exact (clockedMatDeriv_entry _ _
      (hu.comp (f := fun t : ℂ => (u.1,t)) (analyticAt_const.prod analyticAt_id)) _ _ _).symm
  have outer := analyticAt_potentialFromTimeDerivatives (read p) unit
  exact outer.comp (f := read) (x := p) (analyticAt_pi_iff.mpr dr)

theorem S_5_3_clocked_optical_potential_analytic_v1 : T_5_3_clocked_optical_potential_analytic :=
  @S_5_3_clocked_optical_potential_analytic_v1.main

end ProjectiveTwistorEinsteinGerms.Cards
