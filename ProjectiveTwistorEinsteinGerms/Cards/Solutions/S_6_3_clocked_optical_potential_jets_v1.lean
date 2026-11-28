module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_clocked_optical_potential_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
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

theorem S_6_3_clocked_optical_potential_jets_v1.analyticAt_clockedPartial {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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

theorem S_6_3_clocked_optical_potential_jets_v1.clockedDerivativeJet_of_valueJets (commute : T_6_amp_coeff_spatial_deriv)
    (read : T_6_jet_coeff_trunc_formula) (N n : ℕ) (G H : ℂ × ℂ → ℂ)
    {r : ℝ} (hr : 0 < r) (U : Set ℂ) (o : IsOpen U) (t : ℂ) (ht : t ∈ U)
    (gA : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) r ×ˢ U))
    (hA : AnalyticOnNhd ℂ H (Metric.ball (0 : ℂ) r ×ˢ U))
    (same : ∀ u ∈ U, jetTrunc N (fun ε => G (ε,u)) = jetTrunc N (fun ε => H (ε,u))) :
    jetTrunc N (fun ε => iteratedDeriv n (fun s => G (ε,s)) t) =
      jetTrunc N (fun ε => iteratedDeriv n (fun s => H (ε,s)) t) := by
  unfold jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have bound := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have retained (f : ℂ → ℂ) : jetCoeff N (jetTrunc N f) k = ampTaylorCoeff f k := by
    rw [read N f k,ite_eq_left bound]
  have coeff : (fun s => ampTaylorCoeff (fun ε => G (ε,s)) k) =ᶠ[𝓝 t]
      fun s => ampTaylorCoeff (fun ε => H (ε,s)) k := by
    filter_upwards [o.mem_nhds ht] with s hs
    have e := congrArg (fun J => jetCoeff N J k) (same s hs)
    simpa only [retained] using e
  have g := (commute ℂ U r G o hr gA).2 k n t ht (fun _ => 1)
  have h := (commute ℂ U r H o hr hA).2 k n t ht (fun _ => 1)
  simp only [← iteratedDeriv_eq_iteratedFDeriv] at g h
  rw [← g,← h,Filter.EventuallyEq.iteratedDeriv_eq n coeff]

theorem S_6_3_clocked_optical_potential_jets_v1.clockedMatDeriv_entry (S : ℂ → Fin 2 → Fin 2 → ℂ) (t : ℂ)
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

abbrev S_6_3_clocked_optical_potential_jets_v1.DerivativeIndex := Fin 3 × Fin 2 × Fin 2

abbrev S_6_3_clocked_optical_potential_jets_v1.HessianMatrix := Matrix (Fin 2) (Fin 2) ℂ

def S_6_3_clocked_optical_potential_jets_v1.matrixOfTimeDerivative (S : DerivativeIndex → ℂ) (k : Fin 3) : HessianMatrix :=
  fun a b => S (k,a,b)

def S_6_3_clocked_optical_potential_jets_v1.potentialFromTimeDerivatives (M : DerivativeIndex → ℂ) : ℂ :=
  let A := (matrixOfTimeDerivative M 0)⁻¹
  let B := A * matrixOfTimeDerivative M 1
  (1 / 2 : ℂ) * ((1 / 2 : ℂ) • (A * matrixOfTimeDerivative M 2) -
    (3 / 4 : ℂ) • (B * B)).trace

theorem S_6_3_clocked_optical_potential_jets_v1.analyticAt_potentialFromTimeDerivatives (M : DerivativeIndex → ℂ)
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

theorem S_6_3_clocked_optical_potential_jets_v1.main (commute : T_6_amp_coeff_spatial_deriv) (read : T_6_jet_coeff_trunc_formula) (comp : T_6_jet_multivariate_comp_vec)
    (N : ℕ) (G H : ℂ × ℂ → Fin 2 → Fin 2 → ℂ)
    {r : ℝ} (hr : 0 < r) (U : Set ℂ) (o : IsOpen U) (t : ℂ) (ht : t ∈ U)
    (gA : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) r ×ˢ U))
    (hA : AnalyticOnNhd ℂ H (Metric.ball (0 : ℂ) r ×ˢ U))
    (unit : (matDeriv 1 (fun u => G (0,u)) t).det ≠ 0)
    (same : ∀ u ∈ U, ∀ a b, jetTrunc N (fun ε => G (ε,u) a b) =
      jetTrunc N (fun ε => H (ε,u) a b)) :
    jetTrunc N (fun ε => opticalPotential (fun u => G (ε,u)) t) =
      jetTrunc N (fun ε => opticalPotential (fun u => H (ε,u)) t) := by
  let X (F : ℂ × ℂ → Fin 2 → Fin 2 → ℂ) (ε : ℂ) (idx : DerivativeIndex) :=
    matDeriv (idx.1.val + 1) (fun u => F (ε,u)) t idx.2.1 idx.2.2
  have slice (F : ℂ × ℂ → Fin 2 → Fin 2 → ℂ)
      (fa : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) r ×ˢ U)) (ε : ℂ)
      (he : ε ∈ Metric.ball (0 : ℂ) r) : AnalyticAt ℂ (fun u => F (ε,u)) t :=
    (fa (ε,t) ⟨he,ht⟩).comp (f := fun u : ℂ => (ε,u)) (analyticAt_const.prod analyticAt_id)
  have entry (F : ℂ × ℂ → Fin 2 → Fin 2 → ℂ)
      (fa : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) r ×ˢ U)) (a b : Fin 2) :
      AnalyticOnNhd ℂ (fun u => F u a b) (Metric.ball (0 : ℂ) r ×ˢ U) :=
    fun u hu => (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (fa u hu) a)) b
  have germ (F : ℂ × ℂ → Fin 2 → Fin 2 → ℂ)
      (fa : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) r ×ˢ U)) (idx : DerivativeIndex) :
      (fun ε => X F ε idx) =ᶠ[𝓝 0] fun ε =>
        iteratedDeriv (idx.1.val + 1) (fun u => F (ε,u) idx.2.1 idx.2.2) t := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with ε he
    exact clockedMatDeriv_entry _ t (slice F fa ε he) _ _ _
  have analytic (F : ℂ × ℂ → Fin 2 → Fin 2 → ℂ)
      (fa : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) r ×ˢ U)) : AnalyticAt ℂ (X F) 0 := by
    apply analyticAt_pi_iff.mpr
    intro a
    have h := analyticAt_clockedPartial (fun u => F u a.2.1 a.2.2) (0,t)
      (entry F fa _ _ (0,t) ⟨Metric.mem_ball_self hr,ht⟩) (a.1.val + 1)
    exact (h.comp (f := fun ε : ℂ => (ε,t)) (analyticAt_id.prod analyticAt_const)).congr (germ F fa a).symm
  have truncCongr {f g : ℂ → ℂ} (he : f =ᶠ[𝓝 0] g) : jetTrunc N f = jetTrunc N g := by
    have hc (k : ℕ) : ampTaylorCoeff f k = ampTaylorCoeff g k :=
      congrArg (fun v : ℂ => ((k.factorial : ℂ))⁻¹ • v) (Filter.EventuallyEq.iteratedDeriv_eq k he)
    unfold jetTrunc jetTruncPoly
    simp_rw [hc]
  have input : jetTruncVec N (X G) = jetTruncVec N (X H) := by
    funext a
    exact (truncCongr (germ G gA a)).trans
      ((clockedDerivativeJet_of_valueJets commute read N (a.1.val + 1) (fun u => G u a.2.1 a.2.2)
        (fun u => H u a.2.1 a.2.2) hr U o t ht (entry G gA _ _) (entry H hA _ _)
        (fun u hu => same u hu _ _)).trans (truncCongr (germ H hA a)).symm)
  let outer := fun u : ℂ × (DerivativeIndex → ℂ) => fun _ : Unit => potentialFromTimeDerivatives u.2
  have outerA : AnalyticAt ℂ outer (0,X G 0) := by
    apply analyticAt_pi_iff.mpr
    intro _
    exact (analyticAt_potentialFromTimeDerivatives (X G 0) unit).comp
      (f := fun u : ℂ × (DerivativeIndex → ℂ) => u.2) (x := (0,X G 0)) analyticAt_snd
  exact congrFun (comp DerivativeIndex Unit N outer outer (X G) (X H) (analytic G gA) (analytic H hA)
    outerA outerA (Eventually.of_forall fun _ => rfl) input) ()

theorem S_6_3_clocked_optical_potential_jets_v1 (h1 : T_6_amp_coeff_spatial_deriv) (h2 : T_6_jet_coeff_trunc_formula) (h3 : T_6_jet_multivariate_comp_vec) : T_6_3_clocked_optical_potential_jets :=
  @S_6_3_clocked_optical_potential_jets_v1.main h1 h2 h3

end ProjectiveTwistorEinsteinGerms.Cards
