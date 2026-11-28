module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_optical_hit_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_matrix_mul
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

theorem S_6_3_optical_hit_jets_v1.main (read : T_6_jet_coeff_trunc_formula) (compose : T_6_jet_multivariate_comp_vec) (prod : T_6_jet_trunc_matrix_mul)
    (N : ℕ) (U : Set ℂ) (o : IsOpen U)
    (F H : ℂ × ℂ → Fin 2 → Fin 2 → ℂ) (τ ξ : ℂ → ℂ) (c d : ℂ → ℂˣ)
    (inside : τ 0 ∈ U) (τA : AnalyticAt ℂ τ 0) (ξA : AnalyticAt ℂ ξ 0)
    (fA : AnalyticAt ℂ F (0,τ 0)) (hA : AnalyticAt ℂ H (0,τ 0))
    (cA : AnalyticAt ℂ (fun ε => (c ε : ℂ)) 0) (dA : AnalyticAt ℂ (fun ε => (d ε : ℂ)) 0)
    (timeJet : jetTrunc N τ = jetTrunc N ξ)
    (unitJet : jetTrunc N (fun ε => (c ε : ℂ)) = jetTrunc N (fun ε => (d ε : ℂ)))
    (fixed : EqOn (fun t a b => jetTrunc N (fun ε => F (ε,t) a b))
      (fun t a b => jetTrunc N (fun ε => H (ε,t) a b)) U) :
    ∀ a b, jetTrunc N (fun ε => opticalHitMatrix (fun _ : Unit => c ε) (fun _ => τ ε)
      (fun t _ => F (ε,t)) () a b) =
      jetTrunc N (fun ε => opticalHitMatrix (fun _ : Unit => d ε) (fun _ => ξ ε)
        (fun t _ => H (ε,t)) () a b) := by
  have center : τ 0 = ξ 0 := by
    have e := congrArg (fun J => jetCoeff N J 0) timeJet
    rw [read N τ 0,read N ξ 0] at e
    simpa [ampTaylorCoeff] using e
  let Y := fun ε : ℂ => (fun _ : Unit => τ ε)
  let Z := fun ε : ℂ => (fun _ : Unit => ξ ε)
  let pull := fun p : ℂ × (Unit → ℂ) => (p.1,p.2 ())
  let entries (M : ℂ × ℂ → Fin 2 → Fin 2 → ℂ) :=
    fun (p : ℂ × (Unit → ℂ)) (j : Fin 2 × Fin 2) => M (pull p) j.1 j.2
  let pr : (ℂ × (Unit → ℂ)) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Unit => ℂ) ()).comp
      (ContinuousLinearMap.snd ℂ ℂ (Unit → ℂ))
  have prA : AnalyticAt ℂ (fun p : ℂ × (Unit → ℂ) => p.2 ()) (0,Y 0) := pr.analyticAt _
  have pullA : AnalyticAt ℂ pull (0,Y 0) := analyticAt_fst.prod prA
  have hol (M : ℂ × ℂ → Fin 2 → Fin 2 → ℂ) (h : AnalyticAt ℂ M (0,τ 0)) :
      AnalyticAt ℂ (entries M) (0,Y 0) := by
    apply analyticAt_pi_iff.mpr
    intro p
    exact ((analyticAt_pi_iff.mp (analyticAt_pi_iff.mp h p.1)) p.2).comp (f := pull)
      (x := (0,Y 0)) pullA
  have nearby : ∀ᶠ x in 𝓝 (Y 0), x () ∈ U :=
    ((continuous_apply ()).continuousAt (x := Y 0)).tendsto.eventually (o.mem_nhds inside)
  have move := compose Unit (Fin 2 × Fin 2) N (entries F) (entries H) Y Z
    (analyticAt_pi_iff.mpr fun _ => τA) (analyticAt_pi_iff.mpr fun _ => ξA)
    (hol F fA) (hol H hA) (show ∀ᶠ x in 𝓝 (Y 0), _ from nearby.mono fun x hx =>
      funext fun j => congrFun (congrFun (fixed hx) j.1) j.2)
    (funext fun _ => timeJet)
  let Left (u : ℂ → ℂˣ) (ε : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, (u ε : ℂ)]
  have leftA (u : ℂ → ℂˣ) (ua : AnalyticAt ℂ (fun ε => (u ε : ℂ)) 0) (a b : Fin 2) :
      AnalyticAt ℂ (fun ε => Left u ε a b) 0 := by
    fin_cases a <;> fin_cases b <;> first | exact ua | exact analyticAt_const
  have leftJet : (fun a b => jetTrunc N (fun ε => Left c ε a b)) =
      (fun a b => jetTrunc N (fun ε => Left d ε a b)) := by
    funext a b
    fin_cases a <;> fin_cases b <;> first | exact unitJet | rfl
  have hitA (M : ℂ × ℂ → Fin 2 → Fin 2 → ℂ) (s : ℂ → ℂ) (sa : AnalyticAt ℂ s 0)
      (ma : AnalyticAt ℂ M (0,s 0)) (a b : Fin 2) :
      AnalyticAt ℂ (fun ε => M (ε,s ε) a b) 0 :=
    ((analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ma a)) b).comp
      (f := fun ε : ℂ => (ε,s ε)) (x := 0) (analyticAt_id.prod sa)
  have rightJet : (fun a b => jetTrunc N (fun ε => F (ε,τ ε) a b)) =
      (fun a b => jetTrunc N (fun ε => H (ε,ξ ε) a b)) :=
    funext fun a => funext fun b => congrFun move (a,b)
  have f := prod N 2 (Left c) (fun ε => F (ε,τ ε)) (leftA c cA) (hitA F τ τA fA)
  have h := prod N 2 (Left d) (fun ε => H (ε,ξ ε)) (leftA d dA) (hitA H ξ ξA (center ▸ hA))
  rw [leftJet,rightJet] at f
  exact fun a b => congrFun (congrFun (f.trans h.symm) a) b

theorem S_6_3_optical_hit_jets_v1 (h1 : T_6_jet_coeff_trunc_formula) (h2 : T_6_jet_multivariate_comp_vec) (h3 : T_6_jet_trunc_matrix_mul) : T_6_3_optical_hit_jets :=
  @S_6_3_optical_hit_jets_v1.main h1 h2 h3

end ProjectiveTwistorEinsteinGerms.Cards
