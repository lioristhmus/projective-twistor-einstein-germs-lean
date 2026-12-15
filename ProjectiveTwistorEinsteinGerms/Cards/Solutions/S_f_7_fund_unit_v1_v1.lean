module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_jet_bch_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_7_fund_unit_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases


/-!
# Proof of `T_f_7_fund_unit_v1` (`S_f_7_fund_unit_v1_v1`)

Stage-1 proof of Proposition F.7 Part 1 (finite fundamental unit `U_N`, Magnus log `X_N`,
amplitude-jet agreement, parameter-jet homomorphisms, jet right-inverse, and `Ad(U_N)` recursion).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators Topology
open Amplitude

/-! ### Part A: Directional Derivatives, JetAlgebra Helpers, ParamJet Homomorphism, Filtration Lowering -/

private def s7DirY (i : Fin 3) : F1PhasePt := (Pi.single i 1, 0)
private def s7DirP (i : Fin 3) : F1PhasePt := (0, Pi.single i 1)
private def s7DirD (v : F1PhasePt) (f : F1PhasePt → ℂ) (q : F1PhasePt) : ℂ := fderiv ℂ f q v

private theorem s7DY_eq (i : Fin 3) : f1DY i = s7DirD (s7DirY i) := rfl
private theorem s7DP_eq (i : Fin 3) : f1DP i = s7DirD (s7DirP i) := rfl

private theorem s7DirD_congr (v : F1PhasePt) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn (s7DirD v f) (s7DirD v g) U := fun _ hq =>
  congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v)
    (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hU.mem_nhds hq) hfg))

private theorem s7DirD_iter_congr (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn ((s7DirD v)^[n] f) ((s7DirD v)^[n] g) U := by
  induction n generalizing f g with
  | zero => exact hfg
  | succ n ih => intro q hq; simp only [Function.iterate_succ_apply]; exact ih (s7DirD_congr v hU hfg) hq

private theorem s7IterY_congr (α : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn (f1IterY α f) (f1IterY α g) U :=
  s7DirD_iter_congr (s7DirY 2) (α 2) hU
    (s7DirD_iter_congr (s7DirY 1) (α 1) hU (s7DirD_iter_congr (s7DirY 0) (α 0) hU hfg))

private theorem s7IterP_congr (β : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn (f1IterP β f) (f1IterP β g) U :=
  s7DirD_iter_congr (s7DirP 2) (β 2) hU
    (s7DirD_iter_congr (s7DirP 1) (β 1) hU (s7DirD_iter_congr (s7DirP 0) (β 0) hU hfg))

private theorem s7DirD_const (v : F1PhasePt) (c : ℂ) (q : F1PhasePt) :
    s7DirD v (fun _ => c) q = 0 := by
  unfold s7DirD; rw [fderiv_const_apply]; rfl

private theorem s7DirD_iter_zero (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) :
    ∀ q ∈ U, (s7DirD v)^[n] (fun _ => (0 : ℂ)) q = 0 := by
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro q hq; simp only [Function.iterate_succ_apply]
    rw [s7DirD_iter_congr v n hU (fun w _ => s7DirD_const v 0 w) hq]; exact ih q hq

private theorem s7IterY_zero (α : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U) :
    ∀ q ∈ U, f1IterY α (fun _ => (0 : ℂ)) q = 0 := fun q hq => by
  unfold f1IterY; simp only [s7DY_eq]
  rw [s7DirD_iter_congr (s7DirY 2) (α 2) hU (fun w hw =>
    (s7DirD_iter_congr (s7DirY 1) (α 1) hU (fun z hz => s7DirD_iter_zero (s7DirY 0) (α 0) hU z hz) hw).trans
      (s7DirD_iter_zero (s7DirY 1) (α 1) hU w hw)) hq]
  exact s7DirD_iter_zero (s7DirY 2) (α 2) hU q hq

private theorem s7IterP_zero (β : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U) :
    ∀ q ∈ U, f1IterP β (fun _ => (0 : ℂ)) q = 0 := fun q hq => by
  unfold f1IterP; simp only [s7DP_eq]
  rw [s7DirD_iter_congr (s7DirP 2) (β 2) hU (fun w hw =>
    (s7DirD_iter_congr (s7DirP 1) (β 1) hU (fun z hz => s7DirD_iter_zero (s7DirP 0) (β 0) hU z hz) hw).trans
      (s7DirD_iter_zero (s7DirP 1) (β 1) hU w hw)) hq]
  exact s7DirD_iter_zero (s7DirP 2) (β 2) hU q hq

private theorem s7DirD_analyticOnNhd (v : F1PhasePt) {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (s7DirD v f) U := fun q hq =>
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (hf q hq).fderiv

private theorem s7DirD_iter_analyticOnNhd (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt}
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ ((s7DirD v)^[n] f) U := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih => simpa only [Function.iterate_succ_apply] using ih (s7DirD_analyticOnNhd v hf)

private theorem s7DirD_smul (v : F1PhasePt) (c : ℂ) {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) : ∀ q ∈ U, s7DirD v (fun z => c * f z) q = c * s7DirD v f q := by
  intro q hq
  unfold s7DirD
  have h1 := ((hf q hq).differentiableAt.hasFDerivAt.const_mul c).fderiv
  exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) h1

private theorem s7DirD_iter_smul (v : F1PhasePt) (n : ℕ) (c : ℂ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ q ∈ U, (s7DirD v)^[n] (fun z => c * f z) q = c * (s7DirD v)^[n] f q := by
  induction n generalizing f with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro q hq; simp only [Function.iterate_succ_apply]
    rw [s7DirD_iter_congr v n hU (fun w hw => s7DirD_smul v c hf w hw) hq]
    exact ih (s7DirD_analyticOnNhd v hf) q hq

private theorem s7IterY_smul (α : Fin 3 → ℕ) (c : ℂ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ q ∈ U, f1IterY α (fun z => c * f z) q = c * f1IterY α f q := fun q hq => by
  unfold f1IterY; simp only [s7DY_eq]
  have h0 := s7DirD_iter_analyticOnNhd (s7DirY 0) (α 0) hf
  have h1 := s7DirD_iter_analyticOnNhd (s7DirY 1) (α 1) h0
  rw [s7DirD_iter_congr (s7DirY 2) (α 2) hU (fun w hw =>
    (s7DirD_iter_congr (s7DirY 1) (α 1) hU (fun z hz => s7DirD_iter_smul (s7DirY 0) (α 0) c hU hf z hz) hw).trans
      (s7DirD_iter_smul (s7DirY 1) (α 1) c hU h0 w hw)) hq]
  exact s7DirD_iter_smul (s7DirY 2) (α 2) c hU h1 q hq

private theorem s7IterP_smul (β : Fin 3 → ℕ) (c : ℂ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ q ∈ U, f1IterP β (fun z => c * f z) q = c * f1IterP β f q := fun q hq => by
  unfold f1IterP; simp only [s7DP_eq]
  have h0 := s7DirD_iter_analyticOnNhd (s7DirP 0) (β 0) hf
  have h1 := s7DirD_iter_analyticOnNhd (s7DirP 1) (β 1) h0
  rw [s7DirD_iter_congr (s7DirP 2) (β 2) hU (fun w hw =>
    (s7DirD_iter_congr (s7DirP 1) (β 1) hU (fun z hz => s7DirD_iter_smul (s7DirP 0) (β 0) c hU hf z hz) hw).trans
      (s7DirD_iter_smul (s7DirP 1) (β 1) c hU h0 w hw)) hq]
  exact s7DirD_iter_smul (s7DirP 2) (β 2) c hU h1 q hq

private theorem s7JointDirD_analyticOnNhd {D : Set ℂ} {U : Set F1PhasePt}
    (v : F1PhasePt) (hD : IsOpen D) (hU : IsOpen U)
    {F : ℂ × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => s7DirD v (fun z => F (x.1, z)) x.2) (D ×ˢ U) := by
  have hEq : Set.EqOn (fun x : ℂ × F1PhasePt => s7DirD v (fun z => F (x.1, z)) x.2)
      (fun x : ℂ × F1PhasePt => fderiv ℂ F x ((0 : ℂ), v)) (D ×ˢ U) := by
    intro x hx
    let ι : F1PhasePt → ℂ × F1PhasePt := fun z => (x.1, z)
    have hcomp := (hF x hx).differentiableAt.hasFDerivAt.comp (f := ι) x.2
      ((hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id x.2))
    unfold s7DirD; change fderiv ℂ (F ∘ ι) x.2 v = _; rw [hcomp.fderiv]; rfl
  have hAna : AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => fderiv ℂ F x ((0 : ℂ), v)) (D ×ˢ U) :=
    fun x hx => ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), v)).analyticAt _).comp (hF x hx).fderiv
  exact fun x hx => (hAna x hx).congr (Filter.eventually_of_mem ((hD.prod hU).mem_nhds hx) fun y hy => (hEq hy).symm)

private theorem s7JointDirD_iter_analyticOnNhd (v : F1PhasePt) (n : ℕ) {D : Set ℂ} {U : Set F1PhasePt}
    (hD : IsOpen D) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => (s7DirD v)^[n] (fun z => F (x.1, z)) x.2) (D ×ˢ U) := by
  induction n generalizing F with
  | zero => exact hF
  | succ n ih => simpa only [Function.iterate_succ_apply] using ih (s7JointDirD_analyticOnNhd v hD hU hF)

private theorem s7JointIterY_analyticOnNhd (α : Fin 3 → ℕ) {D : Set ℂ} {U : Set F1PhasePt}
    (hD : IsOpen D) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => f1IterY α (fun z => F (x.1, z)) x.2) (D ×ˢ U) :=
  s7JointDirD_iter_analyticOnNhd (s7DirY 2) (α 2) hD hU
    (s7JointDirD_iter_analyticOnNhd (s7DirY 1) (α 1) hD hU
      (s7JointDirD_iter_analyticOnNhd (s7DirY 0) (α 0) hD hU hF))

private theorem s7JointIterP_analyticOnNhd (β : Fin 3 → ℕ) {D : Set ℂ} {U : Set F1PhasePt}
    (hD : IsOpen D) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => f1IterP β (fun z => F (x.1, z)) x.2) (D ×ˢ U) :=
  s7JointDirD_iter_analyticOnNhd (s7DirP 2) (β 2) hD hU
    (s7JointDirD_iter_analyticOnNhd (s7DirP 1) (β 1) hD hU
      (s7JointDirD_iter_analyticOnNhd (s7DirP 0) (β 0) hD hU hF))

private theorem s7JointDeriv_analyticOnNhd {D : Set ℂ} {U : Set F1PhasePt}
    (hD : IsOpen D) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => deriv (fun τ => F (τ, x.2)) x.1) (D ×ˢ U) := by
  have hEq : Set.EqOn (fun x : ℂ × F1PhasePt => deriv (fun τ => F (τ, x.2)) x.1)
      (fun x : ℂ × F1PhasePt => fderiv ℂ F x (1, 0)) (D ×ˢ U) := by
    intro x hx
    have hι : HasDerivAt (fun τ : ℂ => (τ, x.2)) (1, 0) x.1 :=
      (hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2)
    exact ((hF x hx).differentiableAt.hasFDerivAt.comp_hasDerivAt x.1 hι).deriv
  have hAna : AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => fderiv ℂ F x (1, 0)) (D ×ˢ U) :=
    fun x hx => ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : F1PhasePt))).analyticAt _).comp (hF x hx).fderiv
  exact fun x hx => (hAna x hx).congr (Filter.eventually_of_mem ((hD.prod hU).mem_nhds hx) fun y hy => (hEq hy).symm)

private theorem s7JointIteratedDeriv_analyticOnNhd (n : ℕ) {D : Set ℂ} {U : Set F1PhasePt}
    (hD : IsOpen D) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => iteratedDeriv n (fun τ => F (τ, x.2)) x.1) (D ×ˢ U) := by
  induction n generalizing F with
  | zero => simpa only [iteratedDeriv_zero] using hF
  | succ n ih =>
    have hEq : (fun x : ℂ × F1PhasePt => iteratedDeriv (n + 1) (fun τ => F (τ, x.2)) x.1) =
        fun x => iteratedDeriv n (fun τ => deriv (fun s => F (s, x.2)) τ) x.1 := by
      ext x; exact congrFun (iteratedDeriv_succ' (f := fun τ => F (τ, x.2))) x.1
    rw [hEq]; exact ih (s7JointDeriv_analyticOnNhd hD hU hF)

private theorem s7Deriv_dirD_comm (v : F1PhasePt) {D : Set ℂ} {U : Set F1PhasePt}
    (hD : IsOpen D) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ U)) :
    ∀ a ∈ D, ∀ q ∈ U,
      HasDerivAt (fun τ => s7DirD v (fun z => F (τ, z)) q)
        (s7DirD v (fun z => deriv (fun τ => F (τ, z)) a) q) a := by
  intro a ha q hq
  let u1 : ℂ × F1PhasePt := (1, 0)
  let u2 : ℂ × F1PhasePt := (0, v)
  have hsym : fderiv ℂ (fun x => fderiv ℂ F x u2) (a, q) u1 =
      fderiv ℂ (fun x => fderiv ℂ F x u1) (a, q) u2 := by
    have h2 : ContDiffAt ℂ 2 F (a, q) := (hF (a, q) ⟨ha, hq⟩).contDiffAt.of_le le_top
    have hEq := h2.isSymmSndFDerivAt (by simp) u1 u2
    have hA : fderiv ℂ (fun x => fderiv ℂ F x u2) (a, q) u1 = fderiv ℂ (fderiv ℂ F) (a, q) u1 u2 := by
      have hcomp := (ContinuousLinearMap.apply ℂ ℂ u2).hasFDerivAt.comp (f := fderiv ℂ F) (a, q)
        (hF (a, q) ⟨ha, hq⟩).fderiv.differentiableAt.hasFDerivAt
      exact congrArg (fun L : (ℂ × F1PhasePt) →L[ℂ] ℂ => L u1) hcomp.fderiv
    have hB : fderiv ℂ (fun x => fderiv ℂ F x u1) (a, q) u2 = fderiv ℂ (fderiv ℂ F) (a, q) u2 u1 := by
      have hcomp := (ContinuousLinearMap.apply ℂ ℂ u1).hasFDerivAt.comp (f := fderiv ℂ F) (a, q)
        (hF (a, q) ⟨ha, hq⟩).fderiv.differentiableAt.hasFDerivAt
      exact congrArg (fun L : (ℂ × F1PhasePt) →L[ℂ] ℂ => L u2) hcomp.fderiv
    rw [hA, hB, hEq]
  have h1 : ∀ τ ∈ D, ∀ z ∈ U, s7DirD v (fun w => F (τ, w)) z = fderiv ℂ F (τ, z) u2 := by
    intro τ hτ z hz
    let ι : F1PhasePt → ℂ × F1PhasePt := fun w => (τ, w)
    have hcomp := (hF (τ, z) ⟨hτ, hz⟩).differentiableAt.hasFDerivAt.comp (f := ι) z
      ((hasFDerivAt_const τ z).prodMk (hasFDerivAt_id z))
    unfold s7DirD; change fderiv ℂ (F ∘ ι) z v = _; rw [hcomp.fderiv]; rfl
  have h2 : ∀ z ∈ U, deriv (fun τ => F (τ, z)) a = fderiv ℂ F (a, z) u1 := by
    intro z hz
    have hι : HasDerivAt (fun τ : ℂ => (τ, z)) u1 a := (hasDerivAt_id a).prodMk (hasDerivAt_const a z)
    exact ((hF (a, z) ⟨ha, hz⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt a hι).deriv
  have hRHS : s7DirD v (fun z => deriv (fun τ => F (τ, z)) a) q =
      fderiv ℂ (fun x => fderiv ℂ F x u1) (a, q) u2 := by
    rw [s7DirD_congr v hU h2 hq]
    let ι : F1PhasePt → ℂ × F1PhasePt := fun z => (a, z)
    have hana : AnalyticAt ℂ (fun x => fderiv ℂ F x u1) (a, q) :=
      ((ContinuousLinearMap.apply ℂ ℂ u1).analyticAt _).comp (hF (a, q) ⟨ha, hq⟩).fderiv
    have hcomp := hana.differentiableAt.hasFDerivAt.comp (f := ι) q
      ((hasFDerivAt_const a q).prodMk (hasFDerivAt_id q))
    unfold s7DirD; change fderiv ℂ ((fun x => fderiv ℂ F x u1) ∘ ι) q v = _; rw [hcomp.fderiv]; rfl
  rw [hRHS, ← hsym]
  have hana2 : AnalyticAt ℂ (fun x => fderiv ℂ F x u2) (a, q) :=
    ((ContinuousLinearMap.apply ℂ ℂ u2).analyticAt _).comp (hF (a, q) ⟨ha, hq⟩).fderiv
  have hι : HasDerivAt (fun τ : ℂ => (τ, q)) u1 a := (hasDerivAt_id a).prodMk (hasDerivAt_const a q)
  have hd := hana2.differentiableAt.hasFDerivAt.comp_hasDerivAt a hι
  exact hd.congr_of_eventuallyEq (Filter.eventually_of_mem (hD.mem_nhds ha) fun τ hτ => h1 τ hτ q hq)

private theorem s7IteratedDeriv_dirD_comm (v : F1PhasePt) (n : ℕ) {D : Set ℂ} {U : Set F1PhasePt}
    (hD : IsOpen D) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ U)) :
    ∀ a ∈ D, ∀ q ∈ U,
      iteratedDeriv n (fun τ => s7DirD v (fun z => F (τ, z)) q) a =
        s7DirD v (fun z => iteratedDeriv n (fun τ => F (τ, z)) a) q := by
  induction n generalizing F with
  | zero => intro _ _ _ _; simp [iteratedDeriv_zero]
  | succ n ih =>
    intro a ha q hq
    rw [iteratedDeriv_succ']
    have hev : deriv (fun τ => s7DirD v (fun z => F (τ, z)) q) =ᶠ[𝓝 a]
        fun τ => s7DirD v (fun z => deriv (fun s => F (s, z)) τ) q :=
      Filter.eventually_of_mem (hD.mem_nhds ha) fun τ hτ => (s7Deriv_dirD_comm v hD hU hF τ hτ q hq).deriv
    rw [hev.iteratedDeriv_eq n, ih (s7JointDeriv_analyticOnNhd hD hU hF) a ha q hq]
    exact s7DirD_congr v hU (fun z _ => (congrFun (iteratedDeriv_succ' (f := fun τ => F (τ, z))) a).symm) hq

private theorem s7IteratedDeriv_dirD_iter_comm (v : F1PhasePt) (m n : ℕ) {D : Set ℂ} {U : Set F1PhasePt}
    (hD : IsOpen D) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ U)) :
    ∀ a ∈ D, ∀ q ∈ U,
      iteratedDeriv n (fun τ => (s7DirD v)^[m] (fun z => F (τ, z)) q) a =
        (s7DirD v)^[m] (fun z => iteratedDeriv n (fun τ => F (τ, z)) a) q := by
  induction m generalizing F with
  | zero => intro _ _ _ _; rfl
  | succ m ih =>
    intro a ha q hq
    simp only [Function.iterate_succ_apply]
    rw [ih (s7JointDirD_analyticOnNhd v hD hU hF) a ha q hq]
    exact s7DirD_iter_congr v m hU (fun z hz => s7IteratedDeriv_dirD_comm v n hD hU hF a ha z hz) hq

private theorem s7IteratedDeriv_iterY_comm (α : Fin 3 → ℕ) (n : ℕ) {D : Set ℂ} {U : Set F1PhasePt}
    (hD : IsOpen D) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ U)) :
    ∀ a ∈ D, ∀ q ∈ U,
      iteratedDeriv n (fun τ => f1IterY α (fun z => F (τ, z)) q) a =
        f1IterY α (fun z => iteratedDeriv n (fun τ => F (τ, z)) a) q := by
  intro a ha q hq
  unfold f1IterY; simp only [s7DY_eq]
  have h0 := s7JointDirD_iter_analyticOnNhd (s7DirY 0) (α 0) hD hU hF
  have h1 := s7JointDirD_iter_analyticOnNhd (s7DirY 1) (α 1) hD hU h0
  rw [s7IteratedDeriv_dirD_iter_comm (s7DirY 2) (α 2) n hD hU h1 a ha q hq]
  exact s7DirD_iter_congr (s7DirY 2) (α 2) hU (fun w hw =>
    (s7IteratedDeriv_dirD_iter_comm (s7DirY 1) (α 1) n hD hU h0 a ha w hw).trans
      (s7DirD_iter_congr (s7DirY 1) (α 1) hU
        (fun z hz => s7IteratedDeriv_dirD_iter_comm (s7DirY 0) (α 0) n hD hU hF a ha z hz) hw)) hq

private theorem s7IteratedDeriv_iterP_comm (β : Fin 3 → ℕ) (n : ℕ) {D : Set ℂ} {U : Set F1PhasePt}
    (hD : IsOpen D) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (D ×ˢ U)) :
    ∀ a ∈ D, ∀ q ∈ U,
      iteratedDeriv n (fun τ => f1IterP β (fun z => F (τ, z)) q) a =
        f1IterP β (fun z => iteratedDeriv n (fun τ => F (τ, z)) a) q := by
  intro a ha q hq
  unfold f1IterP; simp only [s7DP_eq]
  have h0 := s7JointDirD_iter_analyticOnNhd (s7DirP 0) (β 0) hD hU hF
  have h1 := s7JointDirD_iter_analyticOnNhd (s7DirP 1) (β 1) hD hU h0
  rw [s7IteratedDeriv_dirD_iter_comm (s7DirP 2) (β 2) n hD hU h1 a ha q hq]
  exact s7DirD_iter_congr (s7DirP 2) (β 2) hU (fun w hw =>
    (s7IteratedDeriv_dirD_iter_comm (s7DirP 1) (β 1) n hD hU h0 a ha w hw).trans
      (s7DirD_iter_congr (s7DirP 1) (β 1) hU
        (fun z hz => s7IteratedDeriv_dirD_iter_comm (s7DirP 0) (β 0) n hD hU hF a ha z hz) hw)) hq

private theorem s7IteratedDeriv_finset_sum {ι : Type} (s : Finset ι) (n : ℕ) (a0 : ℂ)
    (G : ι → ℂ → ℂ) (hG : ∀ i ∈ s, AnalyticAt ℂ (G i) a0) :
    iteratedDeriv n (fun τ => ∑ i ∈ s, G i τ) a0 = ∑ i ∈ s, iteratedDeriv n (G i) a0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha iht =>
    have ht_ana : AnalyticAt ℂ (fun τ => ∑ i ∈ t, G i τ) a0 :=
      Finset.analyticAt_fun_sum t fun i hi => hG i (Finset.mem_insert_of_mem hi)
    have hfa : AnalyticAt ℂ (G a) a0 := hG a (Finset.mem_insert_self a t)
    have hadd : (fun τ => ∑ i ∈ insert a t, G i τ) = fun τ => G a τ + ∑ i ∈ t, G i τ :=
      funext fun τ => Finset.sum_insert ha
    rw [hadd]
    change iteratedDeriv n (G a + fun τ => ∑ i ∈ t, G i τ) a0 = _
    rw [iteratedDeriv_add hfa.contDiffAt ht_ana.contDiffAt,
      iht (fun i hi => hG i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private theorem s7IteratedDeriv_mul_div_fact {f g : ℂ → ℂ} {a0 : ℂ} (k : ℕ)
    (hf : AnalyticAt ℂ f a0) (hg : AnalyticAt ℂ g a0) :
    ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun τ => f τ * g τ) a0 =
      ∑ j ∈ Finset.range (k + 1),
        (((j.factorial : ℂ))⁻¹ * iteratedDeriv j f a0) *
          ((((k - j).factorial : ℂ))⁻¹ * iteratedDeriv (k - j) g a0) := by
  have hleib := iteratedDeriv_mul hf.contDiffAt hg.contDiffAt (n := k)
  rw [show (fun τ => f τ * g τ) = f * g from rfl, hleib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hchoose : (k.choose j : ℂ) * (j.factorial : ℂ) * ((k - j).factorial : ℂ) = (k.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hj0 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hkj0 : ((k - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j))
  have hratio : ((k.factorial : ℂ))⁻¹ * (k.choose j : ℂ) =
      ((j.factorial : ℂ))⁻¹ * (((k - j).factorial : ℂ))⁻¹ := by
    field_simp; linear_combination hchoose
  calc ((k.factorial : ℂ))⁻¹ * ((k.choose j : ℂ) * iteratedDeriv j f a0 * iteratedDeriv (k - j) g a0)
      = (((k.factorial : ℂ))⁻¹ * (k.choose j : ℂ)) * (iteratedDeriv j f a0 * iteratedDeriv (k - j) g a0) := by ring
    _ = (((j.factorial : ℂ))⁻¹ * (((k - j).factorial : ℂ))⁻¹) * (iteratedDeriv j f a0 * iteratedDeriv (k - j) g a0) := by rw [hratio]
    _ = _ := by ring

private theorem s7CoeffPoly_sum_param (N : ℕ) (c : ℕ → ℂ) :
    coefficientPolynomial N (∑ k ∈ Finset.range (N + 1), c k • parameter N ^ k) =
      ∑ k ∈ Finset.range (N + 1), Polynomial.C (c k) * Polynomial.X ^ k := by
  have hmk : (∑ k ∈ Finset.range (N + 1), c k • parameter N ^ k) =
      AdjoinRoot.mk (vanishingPolynomial N)
        (∑ k ∈ Finset.range (N + 1), Polynomial.C (c k) * Polynomial.X ^ k) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow]
    change c k • parameter N ^ k = AdjoinRoot.of (vanishingPolynomial N) (c k) * parameter N ^ k
    rw [Algebra.smul_def]; rfl
  rw [hmk]
  simp only [coefficientPolynomial, AdjoinRoot.modByMonicHom_mk]
  apply (Polynomial.modByMonic_eq_self_iff (vanishingPolynomial_monic N)).mpr
  rw [vanishingPolynomial, Polynomial.degree_X_pow]
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (N + 1))).mpr fun k hk => ?_
  have hkn : k < N + 1 := Finset.mem_range.mp hk
  exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le k (c k)) (WithBot.coe_lt_coe.mpr hkn)

private theorem s7JetCoeff_ofCoeffs (N k : ℕ) (hk : k ≤ N) (c : ℕ → F1ZSym) (d : ℤ) (y p : F1Coord) :
    f1JetCoeff N k (f1JetOfCoeffs N c) d y p = c k d y p := by
  unfold f1JetCoeff f1JetOfCoeffs
  rw [s7CoeffPoly_sum_param N, Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
  · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro j _ hjk; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hjk)]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot

private theorem s7JetEqOn_iff_coeff (N : ℕ) (U : Set F1PhasePt) (P Q : F1JetSym N) :
    f1JetEqOn N U P Q ↔ ∀ k ≤ N, f1ZEqOn U (f1JetCoeff N k P) (f1JetCoeff N k Q) := by
  constructor
  · intro h k _ d q hq; unfold f1JetCoeff; rw [h d q hq]
  · intro h d q hq
    have hpoly : coefficientPolynomial N (P d q.1 q.2) = coefficientPolynomial N (Q d q.1 q.2) := by
      ext k
      by_cases hk : k ≤ N
      · exact h k hk d q hq
      · have hdegP : (coefficientPolynomial N (P d q.1 q.2)).natDegree < N + 1 := by
          have hd := coefficientPolynomial_degree_lt N (P d q.1 q.2)
          by_cases hz : coefficientPolynomial N (P d q.1 q.2) = 0
          · simp [hz]
          · rw [Polynomial.degree_eq_natDegree hz] at hd; exact_mod_cast hd
        have hdegQ : (coefficientPolynomial N (Q d q.1 q.2)).natDegree < N + 1 := by
          have hd := coefficientPolynomial_degree_lt N (Q d q.1 q.2)
          by_cases hz : coefficientPolynomial N (Q d q.1 q.2) = 0
          · simp [hz]
          · rw [Polynomial.degree_eq_natDegree hz] at hd; exact_mod_cast hd
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    rw [← coefficientPolynomial_represents N (P d q.1 q.2),
      ← coefficientPolynomial_represents N (Q d q.1 q.2), hpoly]

private theorem s7JetCoeff_add (N k : ℕ) (P Q : F1JetSym N) (d : ℤ) (y p : F1Coord) :
    f1JetCoeff N k (f1JetAdd N P Q) d y p = f1JetCoeff N k P d y p + f1JetCoeff N k Q d y p := by
  unfold f1JetCoeff f1JetAdd; rw [map_add, Polynomial.coeff_add]

private theorem s7JetCoeff_sub (N k : ℕ) (P Q : F1JetSym N) (d : ℤ) (y p : F1Coord) :
    f1JetCoeff N k (f1JetSub N P Q) d y p = f1JetCoeff N k P d y p - f1JetCoeff N k Q d y p := by
  unfold f1JetCoeff f1JetSub; rw [map_sub, Polynomial.coeff_sub]

private theorem s7JetCoeff_neg (N k : ℕ) (P : F1JetSym N) (d : ℤ) (y p : F1Coord) :
    f1JetCoeff N k (f1JetNeg N P) d y p = -(f1JetCoeff N k P d y p) := by
  unfold f1JetCoeff f1JetNeg; rw [map_neg, Polynomial.coeff_neg]

private theorem s7JetCoeff_smul (N k : ℕ) (c : ℂ) (P : F1JetSym N) (d : ℤ) (y p : F1Coord) :
    f1JetCoeff N k (f1JetSmul N c P) d y p = c * f1JetCoeff N k P d y p := by
  unfold f1JetCoeff f1JetSmul; rw [map_smul, Polynomial.coeff_smul, smul_eq_mul]

private theorem s7JetCoeff_finset_sum {ι : Type} (s : Finset ι) (N k : ℕ) (F : ι → F1JetSym N)
    (d : ℤ) (y p : F1Coord) :
    f1JetCoeff N k (fun d y p => ∑ i ∈ s, F i d y p) d y p =
      ∑ i ∈ s, f1JetCoeff N k (F i) d y p := by
  unfold f1JetCoeff; rw [map_sum, Polynomial.finsetSum_coeff]

private theorem s7JetCoeff_one (N k : ℕ) (hk : k ≤ N) (d : ℤ) (y p : F1Coord) :
    f1JetCoeff N k (f1JetOne N) d y p = if k = 0 then f1ZOne d y p else 0 := by
  unfold f1JetOne; rw [s7JetCoeff_ofCoeffs N k hk]; split_ifs <;> rfl

private theorem s7JetCoeff_trunc (N k : ℕ) (hk : k ≤ N) (P : F1JetSym (N + 1))
    (d : ℤ) (y p : F1Coord) :
    f1JetCoeff N k (f1JetTrunc N P) d y p = f1JetCoeff (N + 1) k P d y p := by
  unfold f1JetTrunc f1JetScalarTrunc f1JetCoeff
  rw [s7CoeffPoly_sum_param N, Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
  · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro j _ hjk; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hjk)]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot

private theorem s7JetCoeff_zero_iff (N : ℕ) (x : Amplitude.JetAlgebra N) :
    x = 0 ↔ ∀ k ≤ N, (coefficientPolynomial N x).coeff k = 0 := by
  constructor
  · intro hx k _; rw [hx, map_zero, Polynomial.coeff_zero]
  · intro h
    have hpoly : coefficientPolynomial N x = 0 := by
      ext k
      by_cases hk : k ≤ N
      · rw [h k hk, Polynomial.coeff_zero]
      · have hdeg : (coefficientPolynomial N x).natDegree < N + 1 := by
          have hd := coefficientPolynomial_degree_lt N x
          by_cases hz : coefficientPolynomial N x = 0
          · simp [hz]
          · rw [Polynomial.degree_eq_natDegree hz] at hd; exact_mod_cast hd
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_zero]
    rw [← coefficientPolynomial_represents N x, hpoly, map_zero]

private theorem s7JetCoeff_one_iff (N : ℕ) (x : Amplitude.JetAlgebra N) :
    x = 1 ↔ ∀ k ≤ N, (coefficientPolynomial N x).coeff k = if k = 0 then 1 else 0 := by
  have h1 : (1 : Amplitude.JetAlgebra N) = ∑ k ∈ Finset.range (N + 1), (if k = 0 then (1 : ℂ) else 0) • parameter N ^ k := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h
  constructor
  · intro hx k hk
    rw [hx, h1, s7CoeffPoly_sum_param, Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro j _ hjk; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hjk)]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h
  · intro h
    have hsub : x - 1 = 0 := by
      rw [s7JetCoeff_zero_iff]
      intro k hk
      rw [map_sub, Polynomial.coeff_sub, h k hk]
      have hc1 : (coefficientPolynomial N (1 : Amplitude.JetAlgebra N)).coeff k = if k = 0 then 1 else 0 := by
        rw [h1, s7CoeffPoly_sum_param, Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
        · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
        · intro j _ hjk; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hjk)]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
      rw [hc1, sub_self]
    exact sub_eq_zero.mp hsub

/-- Factorial shift budget `(r + k)! ≤ k! * 2^(r + k) * r!`. -/
private theorem s7Fact_add_le (r k : ℕ) :
    ((r + k).factorial : ℝ) ≤ (k.factorial : ℝ) * (2 : ℝ) ^ (r + k) * (r.factorial : ℝ) := by
  have hch : (r + k).choose k ≤ 2 ^ (r + k) := by
    have hsum := Nat.sum_range_choose (r + k)
    rw [← hsum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hmul : (r + k).choose k * k.factorial * r.factorial = (r + k).factorial := by
    simpa [Nat.add_sub_cancel] using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k r)
  have h1 : ((r + k).factorial : ℝ) = ((r + k).choose k : ℝ) * (k.factorial : ℝ) * (r.factorial : ℝ) := by
    exact_mod_cast hmul.symm
  have h2 : ((r + k).choose k : ℝ) ≤ (2 : ℝ) ^ (r + k) := by exact_mod_cast hch
  rw [h1]
  calc ((r + k).choose k : ℝ) * (k.factorial : ℝ) * (r.factorial : ℝ)
      ≤ (2 : ℝ) ^ (r + k) * (k.factorial : ℝ) * (r.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
    _ = (k.factorial : ℝ) * (2 : ℝ) ^ (r + k) * (r.factorial : ℝ) := by ring

/-- Lowering the filtration order of an analytic symbol: if `P` is analytic of order `≤ M` and
vanishes above `m ≤ M` on `U`, then `P` is analytic of order `≤ m` on `U`. -/
private theorem s7ZIsAnalytic_of_filtration {U : Set F1PhasePt} {m M : ℤ} (hmM : m ≤ M)
    {P : F1ZSym} (hP : f1ZIsAnalytic M U P) (hF : f1InFiltration m U P) :
    f1ZIsAnalytic m U P := by
  set shift : ℕ := (M - m).toNat
  have hshift : M = m + (shift : ℤ) := by omega
  refine ⟨hF, hP.2.1, hP.2.2.1, fun r => ?_, fun K hK hKU => ?_⟩
  · have hEq : f1Piece (f1ToDrop m P) r = f1Piece (f1ToDrop M P) (r + shift) := by
      ext q; unfold f1Piece f1ToDrop; rw [show M - ((r + shift : ℕ) : ℤ) = m - (r : ℤ) by omega]
    rw [hEq]
    have h := hP.2.2.2.1 (r + shift)
    rw [show M - ((r + shift : ℕ) : ℤ) = m - (r : ℤ) by omega] at h
    exact h
  · obtain ⟨M0, A0, hM0, hA0, hbd⟩ := hP.2.2.2.2 K hK hKU
    refine ⟨M0 * A0 ^ shift * (2 : ℝ) ^ shift * (shift.factorial : ℝ), 2 * A0,
      by positivity, by positivity, fun r q hq => ?_⟩
    have h1 := hbd (r + shift) q hq
    unfold f1ToDrop at h1 ⊢
    rw [show M - ((r + shift : ℕ) : ℤ) = m - (r : ℤ) by omega] at h1
    calc ‖P (m - (r : ℤ)) q.1 q.2‖
        ≤ M0 * A0 ^ (r + shift) * ((r + shift).factorial : ℝ) := h1
      _ ≤ M0 * A0 ^ (r + shift) * ((shift.factorial : ℝ) * (2 : ℝ) ^ (r + shift) * (r.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (s7Fact_add_le r shift) (by positivity)
      _ = (M0 * A0 ^ shift * (2 : ℝ) ^ shift * (shift.factorial : ℝ)) * (2 * A0) ^ r * (r.factorial : ℝ) := by
          rw [pow_add, pow_add, mul_pow]; ring

/-- `f4ParamJet N a0` is multiplicative for formally analytic families on `ball a0 r_a × U`. -/
private theorem s7ParamJet_ZProd {a0 : ℂ} {r_a : ℝ} (hr : 0 < r_a) {U : Set F1PhasePt}
    (hU : IsOpen U) (N : ℕ) (m n : ℤ) (F G : ℂ → F1ZSym)
    (hF : f4FamilyIsFormalAnalytic m (Metric.ball a0 r_a) U F)
    (hG : f4FamilyIsFormalAnalytic n (Metric.ball a0 r_a) U G) :
    f1JetEqOn N U (f4ParamJet N a0 (fun a => f1ZProd m n (F a) (G a)))
      (f1JetProd N m n (f4ParamJet N a0 F) (f4ParamJet N a0 G)) := by
  have ha0 : a0 ∈ Metric.ball a0 r_a := Metric.mem_ball_self hr
  rw [s7JetEqOn_iff_coeff]
  intro k hk d q hq
  unfold f4ParamJet f1JetProd
  rw [s7JetCoeff_ofCoeffs N k hk, s7JetCoeff_ofCoeffs N k hk]
  by_cases hd : d ≤ m + n
  · set r := (m + n - d).toNat
    have hfun : (fun a => f1ZProd m n (F a) (G a) d q.1 q.2) =
        fun a => ∑ l' ∈ Finset.range (r + 1), ∑ s ∈ Finset.range (r + 1 - l'),
          f1MultiSum (r - l' - s) fun α =>
            ((f1MultiFact α : ℂ))⁻¹ *
              f1IterP α (fun z => F a (m - (l' : ℤ)) z.1 z.2) q *
              f1IterY α (fun z => G a (n - (s : ℤ)) z.1 z.2) q := by
      ext a; unfold f1ZProd f1OfDrop; rw [ite_eq_left hd]; rfl
    have hTermAna : ∀ (l' s : ℕ) (α : Fin 3 → ℕ),
        AnalyticAt ℂ (fun a =>
          ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (fun z => F a (m - (l' : ℤ)) z.1 z.2) q *
            f1IterY α (fun z => G a (n - (s : ℤ)) z.1 z.2) q) a0 := fun l' s α => by
      have hsec : AnalyticAt ℂ (fun a : ℂ => (a, q)) a0 := analyticAt_id.prod analyticAt_const
      exact (analyticAt_const.mul ((s7JointIterP_analyticOnNhd α Metric.isOpen_ball hU (hF.2.2.2.2 l').1
        (a0, q) ⟨ha0, hq⟩).comp (f := fun a : ℂ => (a, q)) hsec)).mul
        ((s7JointIterY_analyticOnNhd α Metric.isOpen_ball hU (hG.2.2.2.2 s).1
          (a0, q) ⟨ha0, hq⟩).comp (f := fun a : ℂ => (a, q)) hsec)
    have hSumAna : ∀ l' ∈ Finset.range (r + 1), AnalyticAt ℂ (fun a => ∑ s ∈ Finset.range (r + 1 - l'),
        f1MultiSum (r - l' - s) fun α => ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (fun z => F a (m - (l' : ℤ)) z.1 z.2) q *
          f1IterY α (fun z => G a (n - (s : ℤ)) z.1 z.2) q) a0 := fun l' _ =>
      Finset.analyticAt_fun_sum _ fun s _ => by
        unfold f1MultiSum; exact Finset.analyticAt_fun_sum _ fun _ _ => Finset.analyticAt_fun_sum _ fun _ _ => hTermAna l' s _
    rw [hfun, s7IteratedDeriv_finset_sum _ k a0 _ hSumAna, Finset.mul_sum]
    have hExpand : ∀ l' ∈ Finset.range (r + 1),
        ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => ∑ s ∈ Finset.range (r + 1 - l'),
          f1MultiSum (r - l' - s) fun α =>
            ((f1MultiFact α : ℂ))⁻¹ *
              f1IterP α (fun z => F a (m - (l' : ℤ)) z.1 z.2) q *
              f1IterY α (fun z => G a (n - (s : ℤ)) z.1 z.2) q) a0 =
        ∑ j ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (r + 1 - l'),
          f1MultiSum (r - l' - s) fun α =>
            ((f1MultiFact α : ℂ))⁻¹ *
              f1IterP α (f1Piece (f1ToDrop m (f1JetCoeff N j (f4ParamJet N a0 F))) l') q *
              f1IterY α (f1Piece (f1ToDrop n (f1JetCoeff N (k - j) (f4ParamJet N a0 G))) s) q := by
      intro l' _
      have hS : ∀ s ∈ Finset.range (r + 1 - l'), AnalyticAt ℂ (fun a => f1MultiSum (r - l' - s) fun α =>
          ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (fun z => F a (m - (l' : ℤ)) z.1 z.2) q *
            f1IterY α (fun z => G a (n - (s : ℤ)) z.1 z.2) q) a0 := fun s _ => by
        unfold f1MultiSum; exact Finset.analyticAt_fun_sum _ fun _ _ => Finset.analyticAt_fun_sum _ fun _ _ => hTermAna l' s _
      rw [s7IteratedDeriv_finset_sum _ k a0 _ hS, Finset.mul_sum]
      have hs_eq : ∀ s ∈ Finset.range (r + 1 - l'),
          ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => f1MultiSum (r - l' - s) fun α =>
            ((f1MultiFact α : ℂ))⁻¹ *
              f1IterP α (fun z => F a (m - (l' : ℤ)) z.1 z.2) q *
              f1IterY α (fun z => G a (n - (s : ℤ)) z.1 z.2) q) a0 =
          ∑ j ∈ Finset.range (k + 1), f1MultiSum (r - l' - s) fun α =>
            ((f1MultiFact α : ℂ))⁻¹ *
              f1IterP α (f1Piece (f1ToDrop m (f1JetCoeff N j (f4ParamJet N a0 F))) l') q *
              f1IterY α (f1Piece (f1ToDrop n (f1JetCoeff N (k - j) (f4ParamJet N a0 G))) s) q := by
        intro s _
        unfold f1MultiSum
        rw [s7IteratedDeriv_finset_sum _ k a0 _ (fun _ _ => Finset.analyticAt_fun_sum _ fun _ _ => hTermAna l' s _),
          Finset.mul_sum]
        have ha0_eq : ∀ a0' ∈ Finset.range (r - l' - s + 1),
            ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => ∑ a1' ∈ Finset.range (r - l' - s + 1 - a0'),
              ((f1MultiFact ![a0', a1', r - l' - s - a0' - a1'] : ℂ))⁻¹ *
                f1IterP ![a0', a1', r - l' - s - a0' - a1'] (fun z => F a (m - (l' : ℤ)) z.1 z.2) q *
                f1IterY ![a0', a1', r - l' - s - a0' - a1'] (fun z => G a (n - (s : ℤ)) z.1 z.2) q) a0 =
            ∑ j ∈ Finset.range (k + 1), ∑ a1' ∈ Finset.range (r - l' - s + 1 - a0'),
              ((f1MultiFact ![a0', a1', r - l' - s - a0' - a1'] : ℂ))⁻¹ *
                f1IterP ![a0', a1', r - l' - s - a0' - a1'] (f1Piece (f1ToDrop m (f1JetCoeff N j (f4ParamJet N a0 F))) l') q *
                f1IterY ![a0', a1', r - l' - s - a0' - a1'] (f1Piece (f1ToDrop n (f1JetCoeff N (k - j) (f4ParamJet N a0 G))) s) q := by
          intro a0' _
          rw [s7IteratedDeriv_finset_sum _ k a0 _ (fun _ _ => hTermAna l' s _), Finset.mul_sum]
          have ha1_eq : ∀ a1' ∈ Finset.range (r - l' - s + 1 - a0'),
              ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a =>
                ((f1MultiFact ![a0', a1', r - l' - s - a0' - a1'] : ℂ))⁻¹ *
                  f1IterP ![a0', a1', r - l' - s - a0' - a1'] (fun z => F a (m - (l' : ℤ)) z.1 z.2) q *
                  f1IterY ![a0', a1', r - l' - s - a0' - a1'] (fun z => G a (n - (s : ℤ)) z.1 z.2) q) a0 =
              ∑ j ∈ Finset.range (k + 1),
                ((f1MultiFact ![a0', a1', r - l' - s - a0' - a1'] : ℂ))⁻¹ *
                  f1IterP ![a0', a1', r - l' - s - a0' - a1'] (f1Piece (f1ToDrop m (f1JetCoeff N j (f4ParamJet N a0 F))) l') q *
                  f1IterY ![a0', a1', r - l' - s - a0' - a1'] (f1Piece (f1ToDrop n (f1JetCoeff N (k - j) (f4ParamJet N a0 G))) s) q := by
            intro a1' _
            set α : Fin 3 → ℕ := ![a0', a1', r - l' - s - a0' - a1']
            have hsec : AnalyticAt ℂ (fun a : ℂ => (a, q)) a0 := analyticAt_id.prod analyticAt_const
            have h1_ana : AnalyticAt ℂ (fun a => f1IterP α (fun z => F a (m - (l' : ℤ)) z.1 z.2) q) a0 :=
              (s7JointIterP_analyticOnNhd α Metric.isOpen_ball hU (hF.2.2.2.2 l').1 (a0, q) ⟨ha0, hq⟩).comp
                (f := fun a : ℂ => (a, q)) hsec
            have h2_ana : AnalyticAt ℂ (fun a => f1IterY α (fun z => G a (n - (s : ℤ)) z.1 z.2) q) a0 :=
              (s7JointIterY_analyticOnNhd α Metric.isOpen_ball hU (hG.2.2.2.2 s).1 (a0, q) ⟨ha0, hq⟩).comp
                (f := fun a : ℂ => (a, q)) hsec
            have hmul : (fun a => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (fun z => F a (m - (l' : ℤ)) z.1 z.2) q *
                f1IterY α (fun z => G a (n - (s : ℤ)) z.1 z.2) q) =
                fun a => ((f1MultiFact α : ℂ))⁻¹ * (f1IterP α (fun z => F a (m - (l' : ℤ)) z.1 z.2) q *
                  f1IterY α (fun z => G a (n - (s : ℤ)) z.1 z.2) q) := by ext a; ring
            rw [hmul, iteratedDeriv_const_mul_field, mul_left_comm, s7IteratedDeriv_mul_div_fact k h1_ana h2_ana,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjle : j ≤ N := by have := Finset.mem_range.mp hj; omega
            have hkjle : k - j ≤ N := by omega
            rw [s7IteratedDeriv_iterP_comm α j Metric.isOpen_ball hU (hF.2.2.2.2 l').1 a0 ha0 q hq,
              s7IteratedDeriv_iterY_comm α (k - j) Metric.isOpen_ball hU (hG.2.2.2.2 s).1 a0 ha0 q hq]
            have hP_smul : ((j.factorial : ℂ))⁻¹ * f1IterP α (fun z => iteratedDeriv j (fun a => F a (m - (l' : ℤ)) z.1 z.2) a0) q =
                f1IterP α (f1Piece (f1ToDrop m (f1JetCoeff N j (f4ParamJet N a0 F))) l') q := by
              have hAna_j : AnalyticOnNhd ℂ (fun z => iteratedDeriv j (fun a => F a (m - (l' : ℤ)) z.1 z.2) a0) U :=
                fun z hz => (s7JointIteratedDeriv_analyticOnNhd j Metric.isOpen_ball hU (hF.2.2.2.2 l').1
                  (a0, z) ⟨ha0, hz⟩).comp (f := fun u : F1PhasePt => (a0, u)) (analyticAt_const.prod analyticAt_id)
              have hEqP : Set.EqOn (fun z => ((j.factorial : ℂ))⁻¹ * iteratedDeriv j (fun a => F a (m - (l' : ℤ)) z.1 z.2) a0)
                  (f1Piece (f1ToDrop m (f1JetCoeff N j (f4ParamJet N a0 F))) l') U := fun z _ => by
                unfold f1Piece f1ToDrop f4ParamJet; rw [s7JetCoeff_ofCoeffs N j hjle]
              rw [← s7IterP_congr α hU hEqP hq, s7IterP_smul α _ hU hAna_j q hq]
            have hY_smul : (((k - j).factorial : ℂ))⁻¹ * f1IterY α (fun z => iteratedDeriv (k - j) (fun a => G a (n - (s : ℤ)) z.1 z.2) a0) q =
                f1IterY α (f1Piece (f1ToDrop n (f1JetCoeff N (k - j) (f4ParamJet N a0 G))) s) q := by
              have hAna_kj : AnalyticOnNhd ℂ (fun z => iteratedDeriv (k - j) (fun a => G a (n - (s : ℤ)) z.1 z.2) a0) U :=
                fun z hz => (s7JointIteratedDeriv_analyticOnNhd (k - j) Metric.isOpen_ball hU (hG.2.2.2.2 s).1
                  (a0, z) ⟨ha0, hz⟩).comp (f := fun u : F1PhasePt => (a0, u)) (analyticAt_const.prod analyticAt_id)
              have hEqY : Set.EqOn (fun z => (((k - j).factorial : ℂ))⁻¹ * iteratedDeriv (k - j) (fun a => G a (n - (s : ℤ)) z.1 z.2) a0)
                  (f1Piece (f1ToDrop n (f1JetCoeff N (k - j) (f4ParamJet N a0 G))) s) U := fun z _ => by
                unfold f1Piece f1ToDrop f4ParamJet; rw [s7JetCoeff_ofCoeffs N (k - j) hkjle]
              rw [← s7IterY_congr α hU hEqY hq, s7IterY_smul α _ hU hAna_kj q hq]
            rw [hP_smul, hY_smul]; ring
          rw [Finset.sum_congr rfl ha1_eq, Finset.sum_comm]
        rw [Finset.sum_congr rfl ha0_eq, Finset.sum_comm]
      rw [Finset.sum_congr rfl hs_eq, Finset.sum_comm]
    rw [Finset.sum_congr rfl hExpand, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold f1ZProd f1OfDrop; rw [ite_eq_left hd]; rfl
  · have hL0 : iteratedDeriv k (fun a => f1ZProd m n (F a) (G a) d q.1 q.2) a0 = 0 := by
      have heq : (fun a => f1ZProd m n (F a) (G a) d q.1 q.2) = fun _ => 0 := by
        ext a; unfold f1ZProd f1OfDrop; rw [ite_eq_right hd]
      rw [heq]; cases k <;> simp
    rw [hL0, mul_zero]
    symm; refine Finset.sum_eq_zero fun j _ => ?_
    unfold f1ZProd f1OfDrop; rw [ite_eq_right hd]

/-- `f4ParamJet N a0` commutes with `f1ZAdjoint m` for formally analytic families on `ball a0 r_a × U`. -/
private theorem s7ParamJet_ZAdjoint {a0 : ℂ} {r_a : ℝ} (hr : 0 < r_a) {U : Set F1PhasePt}
    (hU : IsOpen U) (hUc : f1IsConic U) (N : ℕ) (m : ℤ) (F : ℂ → F1ZSym)
    (hF : f4FamilyIsFormalAnalytic m (Metric.ball a0 r_a) U F) :
    f1JetEqOn N U (f4ParamJet N a0 (fun a => f1ZAdjoint m (F a)))
      (f1JetAdjoint N m (f4ParamJet N a0 F)) := by
  have ha0 : a0 ∈ Metric.ball a0 r_a := Metric.mem_ball_self hr
  let Lneg : ℂ × F1PhasePt →L[ℂ] ℂ × F1PhasePt :=
    (ContinuousLinearMap.fst ℂ ℂ F1PhasePt).prod
      (((ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod (-(ContinuousLinearMap.snd ℂ F1Coord F1Coord))).comp
        (ContinuousLinearMap.snd ℂ ℂ F1PhasePt))
  have hFneg : ∀ l : ℕ, AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => f1NegMom (fun z => F x.1 (m - (l : ℤ)) z.1 z.2) x.2)
      (Metric.ball a0 r_a ×ˢ U) := fun l x hx =>
    ((hF.2.2.2.2 l).1 (Lneg x) ⟨hx.1, by simpa [Lneg] using hUc x.2 hx.2 (-1) (by norm_num)⟩).comp (Lneg.analyticAt x)
  rw [s7JetEqOn_iff_coeff]
  intro k hk d q hq
  unfold f4ParamJet f1JetAdjoint
  rw [s7JetCoeff_ofCoeffs N k hk, s7JetCoeff_ofCoeffs N k hk]
  by_cases hd : d ≤ m
  · set r := (m - d).toNat
    have hfun : (fun a => f1ZAdjoint m (F a) d q.1 q.2) =
        fun a => ∑ l' ∈ Finset.range (r + 1), f1MultiSum (r - l') fun α =>
          ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (f1IterY α (fun z => f1NegMom (fun w => F a (m - (l' : ℤ)) w.1 w.2) z)) q := by
      ext a; unfold f1ZAdjoint f1OfDrop; rw [ite_eq_left hd]; rfl
    have hTermAna : ∀ (l' : ℕ) (α : Fin 3 → ℕ),
        AnalyticAt ℂ (fun a => ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (f1IterY α (fun z => f1NegMom (fun w => F a (m - (l' : ℤ)) w.1 w.2) z)) q) a0 := fun l' α => by
      have hsec : AnalyticAt ℂ (fun a : ℂ => (a, q)) a0 := analyticAt_id.prod analyticAt_const
      exact analyticAt_const.mul
        ((s7JointIterP_analyticOnNhd α Metric.isOpen_ball hU
          (s7JointIterY_analyticOnNhd α Metric.isOpen_ball hU (hFneg l')) (a0, q) ⟨ha0, hq⟩).comp
          (f := fun a : ℂ => (a, q)) hsec)
    have hSumAna : ∀ l' ∈ Finset.range (r + 1), AnalyticAt ℂ (fun a =>
        f1MultiSum (r - l') fun α => ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (f1IterY α (fun z => f1NegMom (fun w => F a (m - (l' : ℤ)) w.1 w.2) z)) q) a0 := fun l' _ => by
      unfold f1MultiSum; exact Finset.analyticAt_fun_sum _ fun _ _ => Finset.analyticAt_fun_sum _ fun _ _ => hTermAna l' _
    rw [hfun, s7IteratedDeriv_finset_sum _ k a0 _ hSumAna, Finset.mul_sum]
    unfold f1ZAdjoint f1OfDrop; rw [ite_eq_left hd]; unfold f1DropAdjoint
    refine Finset.sum_congr rfl fun l' _ => ?_
    unfold f1MultiSum
    rw [s7IteratedDeriv_finset_sum _ k a0 _ (fun _ _ => Finset.analyticAt_fun_sum _ fun _ _ => hTermAna l' _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a0' _ => ?_
    rw [s7IteratedDeriv_finset_sum _ k a0 _ (fun _ _ => hTermAna l' _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a1' _ => ?_
    set α : Fin 3 → ℕ := ![a0', a1', r - l' - a0' - a1']
    rw [iteratedDeriv_const_mul_field, mul_left_comm,
      s7IteratedDeriv_iterP_comm α k Metric.isOpen_ball hU
        (s7JointIterY_analyticOnNhd α Metric.isOpen_ball hU (hFneg l')) a0 ha0 q hq]
    have hYcomm : Set.EqOn
        (fun z => iteratedDeriv k (fun τ => f1IterY α (fun w => f1NegMom (fun u => F τ (m - (l' : ℤ)) u.1 u.2) w) z) a0)
        (fun z => f1IterY α (fun w => iteratedDeriv k (fun τ => f1NegMom (fun u => F τ (m - (l' : ℤ)) u.1 u.2) w) a0) z) U :=
      fun z hz => s7IteratedDeriv_iterY_comm α k Metric.isOpen_ball hU (hFneg l') a0 ha0 z hz
    rw [s7IterP_congr α hU hYcomm hq]
    have hAna_neg : AnalyticOnNhd ℂ
        (fun w => iteratedDeriv k (fun τ => f1NegMom (fun u => F τ (m - (l' : ℤ)) u.1 u.2) w) a0) U :=
      fun w hw => (s7JointIteratedDeriv_analyticOnNhd k Metric.isOpen_ball hU (hFneg l') (a0, w) ⟨ha0, hw⟩).comp
        (f := fun u : F1PhasePt => (a0, u)) (analyticAt_const.prod analyticAt_id)
    have hAna_Y : AnalyticOnNhd ℂ
        (f1IterY α (fun w => iteratedDeriv k (fun τ => f1NegMom (fun u => F τ (m - (l' : ℤ)) u.1 u.2) w) a0)) U :=
      fun w hw => (s7JointIterY_analyticOnNhd α Metric.isOpen_ball hU
        (s7JointIteratedDeriv_analyticOnNhd k Metric.isOpen_ball hU (hFneg l')) (a0, w) ⟨ha0, hw⟩).comp
        (f := fun u : F1PhasePt => (a0, u)) (analyticAt_const.prod analyticAt_id)
    have hEq_piece : Set.EqOn
        (fun w => ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun τ => f1NegMom (fun u => F τ (m - (l' : ℤ)) u.1 u.2) w) a0)
        (f1NegMom (f1Piece (f1ToDrop m (f1JetCoeff N k (f4ParamJet N a0 F))) l')) U := fun w _ => by
      unfold f1NegMom f1Piece f1ToDrop f4ParamJet; rw [s7JetCoeff_ofCoeffs N k hk]
    rw [← s7IterP_smul α ((k.factorial : ℂ))⁻¹ hU hAna_Y q hq,
      s7IterP_congr α hU (fun z hz => (s7IterY_smul α ((k.factorial : ℂ))⁻¹ hU hAna_neg z hz).symm.trans
        (s7IterY_congr α hU hEq_piece hz)) hq]; rfl
  · have hL0 : iteratedDeriv k (fun a => f1ZAdjoint m (F a) d q.1 q.2) a0 = 0 := by
      have heq : (fun a => f1ZAdjoint m (F a) d q.1 q.2) = fun _ => 0 := by
        ext a; unfold f1ZAdjoint f1OfDrop; rw [ite_eq_right hd]
      rw [heq]; cases k <;> simp
    rw [hL0, mul_zero]; unfold f1ZAdjoint f1OfDrop; rw [ite_eq_right hd]

/-- `f4ParamJet N a0` respects pointwise equality on `ball a0 r_a × U`. -/
private theorem s7ParamJet_congr {a0 : ℂ} {r_a : ℝ} (hr : 0 < r_a) {U : Set F1PhasePt}
    (N : ℕ) {F G : ℂ → F1ZSym}
    (hFG : ∀ a ∈ Metric.ball a0 r_a, f1ZEqOn U (F a) (G a)) :
    f1JetEqOn N U (f4ParamJet N a0 F) (f4ParamJet N a0 G) := by
  rw [s7JetEqOn_iff_coeff]
  intro k hk d q hq
  unfold f4ParamJet; rw [s7JetCoeff_ofCoeffs N k hk, s7JetCoeff_ofCoeffs N k hk]
  have hev : (fun a => F a d q.1 q.2) =ᶠ[𝓝 a0] fun a => G a d q.1 q.2 :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)) fun a ha => hFG a ha d q hq
  rw [hev.iteratedDeriv_eq k]

/-- `f4ParamJet N a0` sends `fun _ => P` to `f1JetOfCoeffs N (if k = 0 then P else 0)`. -/
private theorem s7ParamJet_const (N : ℕ) (a0 : ℂ) (P : F1ZSym) :
    f4ParamJet N a0 (fun _ => P) = f1JetOfCoeffs N (fun k => if k = 0 then P else f1ZZero) := by
  ext d y p
  unfold f4ParamJet f1JetOfCoeffs
  refine Finset.sum_congr rfl fun k _ => ?_
  cases k with
  | zero => simp
  | succ k =>
    have h0 : iteratedDeriv (k + 1) (fun _ : ℂ => P d y p) a0 = 0 := by
      rw [iteratedDeriv_succ', show deriv (fun _ : ℂ => P d y p) = fun _ => 0 from funext fun _ => deriv_const _ _]
      cases k <;> simp
    simp [h0, f1ZZero]

/-- `f1ZIsFormalAnalytic m U` of every Taylor jet coefficient of a formally analytic family. -/
private theorem s7ParamJet_formalAnalytic {a0 : ℂ} {r_a : ℝ} (hr : 0 < r_a) {U : Set F1PhasePt}
    (N : ℕ) {m : ℤ} {F : ℂ → F1ZSym}
    (hF : f4FamilyIsFormalAnalytic m (Metric.ball a0 r_a) U F) :
    ∀ k ≤ N, f1ZIsFormalAnalytic m U (f1JetCoeff N k (f4ParamJet N a0 F)) := by
  intro k hk
  have ha0 : a0 ∈ Metric.ball a0 r_a := Metric.mem_ball_self hr
  refine ⟨hF.2.1, hF.2.2.1, ?_, fun r => ?_⟩
  · intro d hd q hq
    unfold f4ParamJet; rw [s7JetCoeff_ofCoeffs N k hk]
    have hev : (fun a => F a d q.1 q.2) =ᶠ[𝓝 a0] fun _ => 0 :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ha0) fun a ha => hF.2.2.2.1 a ha d hd q hq
    rw [hev.iteratedDeriv_eq k]
    have h0 : iteratedDeriv k (fun _ : ℂ => (0 : ℂ)) a0 = 0 := by cases k <;> simp
    rw [h0, mul_zero]
  · have hEq : f1ZPiece (f1JetCoeff N k (f4ParamJet N a0 F)) (m - (r : ℤ)) =
        fun q => ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => F a (m - (r : ℤ)) q.1 q.2) a0 := by
      ext q; unfold f1ZPiece f4ParamJet; rw [s7JetCoeff_ofCoeffs N k hk]
    rw [hEq]
    refine ⟨fun q hq => analyticAt_const.mul ((s7JointIteratedDeriv_analyticOnNhd k Metric.isOpen_ball hF.2.1
      (hF.2.2.2.2 r).1 (a0, q) ⟨ha0, hq⟩).comp (f := fun u : F1PhasePt => (a0, u)) (analyticAt_const.prod analyticAt_id)),
      fun q hq c hc => ?_⟩
    have hev : (fun a => F a (m - (r : ℤ)) q.1 (c • q.2)) =ᶠ[𝓝 a0]
        fun a => c ^ (m - (r : ℤ)) * F a (m - (r : ℤ)) q.1 q.2 :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ha0) fun a ha => (hF.2.2.2.2 r).2 a ha q hq c hc
    dsimp only; rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_mul_field]; ring

/-- Analyticity and Gevrey-1 bounds of the Taylor coefficients `b k` of an analytic family on `ball 0 R_a × U`. -/
private theorem s7TaylorCoeff_isAnalytic {R_a : ℝ} (hRa : 0 < R_a) {U : Set F1PhasePt}
    {m : ℤ} {B : ℂ → F1ZSym}
    (hB : f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a) U B) (k : ℕ) :
    f1ZIsAnalytic m U (fun d y p => ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => B a d y p) 0) := by
  have hForm := s7ParamJet_formalAnalytic hRa k hB.1 k le_rfl
  have hEq : f1JetCoeff k k (f4ParamJet k 0 B) =
      fun d y p => ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => B a d y p) 0 := by
    ext d y p; unfold f4ParamJet; rw [s7JetCoeff_ofCoeffs k k le_rfl]
  rw [hEq] at hForm
  refine ⟨hForm.2.2.1, hForm.1, hForm.2.1, fun r => hForm.2.2.2 r, fun K hK hKU => ?_⟩
  set r0 : ℝ := R_a / 2
  have hr0 : 0 < r0 := half_pos hRa
  have hSsub : Metric.closedBall (0 : ℂ) r0 ⊆ Metric.ball (0 : ℂ) R_a :=
    Metric.closedBall_subset_ball (half_lt_self hRa)
  obtain ⟨M, A, hM, hA, hbd⟩ := hB.2 (Metric.closedBall 0 r0) K (isCompact_closedBall 0 r0) hSsub hK hKU
  refine ⟨M / r0 ^ k, A, by positivity, hA, fun r q hq => ?_⟩
  unfold f1ToDrop
  have hdiff : DifferentiableOn ℂ (fun a => B a (m - (r : ℤ)) q.1 q.2) (Metric.closedBall 0 r0) := fun a ha =>
    (((hB.1.2.2.2.2 r).1 (a, q) ⟨hSsub ha, hKU hq⟩).comp (f := fun τ : ℂ => (τ, q))
      (analyticAt_id.prod analyticAt_const)).differentiableAt.differentiableWithinAt
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr0
    (hdiff.diffContOnCl_ball subset_rfl)
    (fun z hz => (hbd z (Metric.sphere_subset_closedBall hz)).2.2 r q hq)
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hkf : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  calc ((k.factorial : ℝ))⁻¹ * ‖iteratedDeriv k (fun a => B a (m - (r : ℤ)) q.1 q.2) 0‖
      ≤ ((k.factorial : ℝ))⁻¹ * ((k.factorial : ℝ) * (M * A ^ r * (r.factorial : ℝ)) / r0 ^ k) :=
        mul_le_mul_of_nonneg_left hcauchy (by positivity)
    _ = M / r0 ^ k * A ^ r * (r.factorial : ℝ) := by field_simp

/-! ### Part B: Clause (3) — Finite Fundamental Unit `U_N(t, ε)`, Magnus Log `X_N`, and Jet Agreement -/

/-- Order-`m` analyticity of `f4FiniteFundCoeff b m`. -/
private theorem s7FundCoeff_analytic (hF1 : T_f_1_local_model_v1) {U : Set F1PhasePt}
    (hU : IsOpen U) (hUc : f1IsConic U) {b : ℕ → F1ZSym}
    (hb : ∀ k, f1ZIsAnalytic 1 U (b k)) :
    ∀ m : ℕ, f1ZIsAnalytic (m : ℤ) U (f4FiniteFundCoeff b m) := by
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simpa only [Nat.cast_zero, f4FiniteFundCoeff] using hZA.2.1 U hU hUc
    | succ m =>
      unfold f4FiniteFundCoeff
      refine hZA.2.2.2.2.1 U ((m + 1 : ℕ) : ℤ) _ _ ?_
      refine hZA.2.2.2.2.2.2.1 ℕ (Finset.range (m + 1)) U hU hUc ((m + 1 : ℕ) : ℤ) _ fun k hk => ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hprod := hZA.2.2.2.2.2.2.2.1 U 1 ((m - k : ℕ) : ℤ) (b k) (f4FiniteFundCoeff b (m - k))
        (hb k) (ih (m - k) (by omega))
      exact hZA.2.2.1 U (1 + ((m - k : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) (by omega) _ hprod

private theorem s7FundCoeff_zero (b : ℕ → F1ZSym) : f4FiniteFundCoeff b 0 = f1ZOne := by
  rw [f4FiniteFundCoeff]

private theorem s7FundCoeff_succ (b : ℕ → F1ZSym) (m : ℕ) :
    f4FiniteFundCoeff b (m + 1) =
      f1ZSmul (((m + 1 : ℕ) : ℂ))⁻¹
        (fun d y p => ∑ k ∈ Finset.range (m + 1),
          f1ZProd 1 ((m - k : ℕ) : ℤ) (b k) (f4FiniteFundCoeff b (m - k)) d y p) := by
  rw [f4FiniteFundCoeff]

/-- Helper: `f1ZAdjoint 0 f1ZOne = f1ZOne` on any open conic `U`. -/
private theorem s7ZAdjoint_one (hF1 : T_f_1_local_model_v1) {U : Set F1PhasePt}
    (hU : IsOpen U) (hUc : f1IsConic U) :
    f1ZEqOn U (f1ZAdjoint 0 f1ZOne) f1ZOne := by
  intro e z hz
  have hAeq : ∀ r, Set.EqOn (f1Piece (f1ToDrop 0 f1ZOne) r) (f1Piece f1DropOne r) U :=
    fun r w _ => by
      unfold f1Piece f1ToDrop f1ZOne f1OfDrop
      rw [ite_eq_left (by omega : 0 - (r : ℤ) ≤ 0), show (0 - (0 - (r : ℤ))).toNat = r by omega]
  have hEqD : ∀ k, f1DropAdjoint (f1ToDrop 0 f1ZOne) k z.1 z.2 = f1DropAdjoint f1DropOne k z.1 z.2 := fun k => by
    unfold f1DropAdjoint f1MultiSum
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    dsimp only
    have hNegEq : Set.EqOn (f1NegMom (f1Piece (f1ToDrop 0 f1ZOne) r)) (f1NegMom (f1Piece f1DropOne r)) U :=
      fun w hw => hAeq r (by simpa using hUc w hw (-1) (by norm_num))
    rw [show (z.1, z.2) = z from rfl, s7IterP_congr _ hU (fun w hw => s7IterY_congr _ hU hNegEq hw) hz]
  change (if e ≤ 0 then f1DropAdjoint (f1ToDrop 0 f1ZOne) (0 - e).toNat z.1 z.2 else 0) =
    (if e ≤ 0 then f1DropOne (0 - e).toNat z.1 z.2 else 0)
  by_cases he : e ≤ 0
  · rw [ite_eq_left he, ite_eq_left he, hEqD, hF1.2.2.2.2.2.2.2.2.2.1.2.2.2.2]
  · rw [ite_eq_right he, ite_eq_right he]

/-- Left-unitarity of the finite fundamental unit coefficients: `∑_{a=0}^k c_a^* ∘ c_{k-a} = δ_{k,0}`. -/
private theorem s7FundCoeff_left_unitary (hF1 : T_f_1_local_model_v1) {U : Set F1PhasePt}
    (hU : IsOpen U) (hUc : f1IsConic U) {b : ℕ → F1ZSym}
    (hb : ∀ k, f1ZIsAnalytic 1 U (b k))
    (hbskew : ∀ k, f1ZEqOn U (f1ZAdjoint 1 (b k)) (f1ZSmul (-1) (b k)))
    (N : ℕ) :
    ∀ k ≤ N, f1ZEqOn U
      (fun d y p => ∑ a ∈ Finset.range (k + 1),
        f1ZProd (N : ℤ) (N : ℤ) (f1ZAdjoint (N : ℤ) (f4FiniteFundCoeff b a))
          (f4FiniteFundCoeff b (k - a)) d y p)
      (if k = 0 then f1ZOne else f1ZZero) := by
  have h1b := hF1.2.1
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hZP := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hcA := s7FundCoeff_analytic hF1 hU hUc hb
  intro k hk
  cases k with
  | zero =>
    intro d q hq
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, ↓reduceIte]
    have h0 : f1ZEqOn U (f1ZAdjoint (N : ℤ) (f4FiniteFundCoeff b 0)) f1ZOne := by
      have h1 := (h1b U 0 (N : ℤ) 0 0 f1ZOne f1ZOne (by omega) le_rfl (hZA.2.1 U hU hUc) (hZA.2.1 U hU hUc)).2.1
      intro e z hz
      rw [s7FundCoeff_zero, h1 e z hz]
      exact s7ZAdjoint_one hF1 hU hUc e z hz
    rw [hZP.1 U hU (N : ℤ) (N : ℤ) _ f1ZOne _ f1ZOne h0 (fun _ _ _ => by rw [s7FundCoeff_zero]) d q hq,
      (h1b U 0 (N : ℤ) 0 (N : ℤ) f1ZOne f1ZOne (by omega) (by omega) (hZA.2.1 U hU hUc) (hZA.2.1 U hU hUc)).1 d q hq,
      hZP.2.2.2.1 U 0 f1ZOne (hZA.2.1 U hU hUc) d q hq]
  | succ m =>
    -- Prove `(m + 1) * ∑_{a=0}^{m+1} c_a^* ∘ c_{m+1-a} = 0` by splitting `m + 1 = a + (m + 1 - a)`!
    have hsmul_zero : ∀ d : ℤ, ∀ q ∈ U,
        (((m + 1 : ℕ) : ℂ)) *
          (∑ a ∈ Finset.range (m + 2),
            f1ZProd (N : ℤ) (N : ℤ) (f1ZAdjoint (N : ℤ) (f4FiniteFundCoeff b a))
              (f4FiniteFundCoeff b (m + 1 - a)) d q.1 q.2) = 0 := by
      intro d q hq
      have hsplit : (((m + 1 : ℕ) : ℂ)) *
          (∑ a ∈ Finset.range (m + 2),
            f1ZProd (N : ℤ) (N : ℤ) (f1ZAdjoint (N : ℤ) (f4FiniteFundCoeff b a))
              (f4FiniteFundCoeff b (m + 1 - a)) d q.1 q.2) =
          (∑ a ∈ Finset.range (m + 2), ((a : ℂ)) *
            f1ZProd (N : ℤ) (N : ℤ) (f1ZAdjoint (N : ℤ) (f4FiniteFundCoeff b a))
              (f4FiniteFundCoeff b (m + 1 - a)) d q.1 q.2) +
          (∑ a ∈ Finset.range (m + 2), (((m + 1 - a : ℕ) : ℂ)) *
            f1ZProd (N : ℤ) (N : ℤ) (f1ZAdjoint (N : ℤ) (f4FiniteFundCoeff b a))
              (f4FiniteFundCoeff b (m + 1 - a)) d q.1 q.2) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ham : a ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hcast : ((a : ℂ)) + (((m + 1 - a : ℕ) : ℂ)) = ((m + 1 : ℕ) : ℂ) := by
          exact_mod_cast Nat.add_sub_of_le ham
        rw [← add_mul, hcast]
      rw [hsplit]
      -- Term 1: drop `a = 0`, reindex `a = r + 1`, expand `(r+1) c_{r+1}^* = -∑_{j=0}^r c_{r-j}^* ∘ b_j`:
      have hT1 : (∑ a ∈ Finset.range (m + 2), ((a : ℂ)) *
            f1ZProd (N : ℤ) (N : ℤ) (f1ZAdjoint (N : ℤ) (f4FiniteFundCoeff b a))
              (f4FiniteFundCoeff b (m + 1 - a)) d q.1 q.2) =
          -(∑ r ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (r + 1),
            f1ZProd (N : ℤ) (N : ℤ)
              (f1ZProd (N : ℤ) 1 (f1ZAdjoint (N : ℤ) (f4FiniteFundCoeff b (r - j))) (b j))
              (f4FiniteFundCoeff b (m - r)) d q.1 q.2) := by
        rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_mul, add_zero, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hr1N : (r + 1 : ℤ) ≤ (N : ℤ) := by omega
        have hEq_adj : f1ZEqOn U (f1ZSmul ((r + 1 : ℕ) : ℂ) (f1ZAdjoint (N : ℤ) (f4FiniteFundCoeff b (r + 1))))
            (fun e y p => -(∑ j ∈ Finset.range (r + 1),
              f1ZProd (N : ℤ) 1 (f1ZAdjoint (N : ℤ) (f4FiniteFundCoeff b (r - j))) (b j) e y p)) := by
          have hr0 : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
          have hstep : f1ZEqOn U (f1ZSmul ((r + 1 : ℕ) : ℂ) (f4FiniteFundCoeff b (r + 1)))
              (fun e y p => ∑ j ∈ Finset.range (r + 1),
                f1ZProd 1 ((r - j : ℕ) : ℤ) (b j) (f4FiniteFundCoeff b (r - j)) e y p) := by
            intro e z _
            rw [s7FundCoeff_succ]; unfold f1ZSmul; dsimp only
            rw [← mul_assoc, mul_inv_cancel₀ hr0, one_mul]
          have h1 := hZP.2.2.2.2.2.2.2.2.2.2.2.2.2 (N : ℤ) U hU hUc ((r + 1 : ℕ) : ℂ) (f4FiniteFundCoeff b (r + 1))
            (fun l => ((hZA.2.2.1 U ((r + 1 : ℕ) : ℤ) (N : ℤ) (by omega) _ (hcA (r + 1))).2.2.2.1 l).1)
          have h2 := hZP.2.1 U hU hUc (N : ℤ) _ _ hstep
          -- Adjoint of finite sum = sum of adjoints:
          have hSumAdj : f1ZEqOn U (f1ZAdjoint (N : ℤ) (fun e y p => ∑ j ∈ Finset.range (r + 1),
              f1ZProd 1 ((r - j : ℕ) : ℤ) (b j) (f4FiniteFundCoeff b (r - j)) e y p))
              (fun e y p => ∑ j ∈ Finset.range (r + 1),
                f1ZAdjoint (N : ℤ) (f1ZProd 1 ((r - j : ℕ) : ℤ) (b j) (f4FiniteFundCoeff b (r - j))) e y p) := by
            have hind : ∀ (s : Finset ℕ) (F : ℕ → F1ZSym), (∀ j ∈ s, f1ZIsAnalytic (N : ℤ) U (F j)) →
                f1ZEqOn U (f1ZAdjoint (N : ℤ) (fun e y p => ∑ j ∈ s, F j e y p))
                  (fun e y p => ∑ j ∈ s, f1ZAdjoint (N : ℤ) (F j) e y p) := by
              classical
              intro s; induction s using Finset.induction_on with
              | empty =>
                intro F _ e z _
                simp only [Finset.sum_empty]
                unfold f1ZAdjoint f1OfDrop
                by_cases he : e ≤ (N : ℤ)
                · rw [ite_eq_left he]; unfold f1DropAdjoint f1MultiSum
                  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
                  dsimp only
                  have hz0 : f1NegMom (f1Piece (f1ToDrop (N : ℤ) (fun _ _ _ => 0)) a) = fun _ => 0 := rfl
                  rw [hz0, show f1IterY ![a0, a1, ((N : ℤ) - e).toNat - a - a0 - a1] (fun _ => (0 : ℂ)) = fun _ => 0 from
                      funext fun w => s7IterY_zero _ isOpen_univ w trivial,
                    s7IterP_zero _ isOpen_univ (z.1, z.2) trivial, mul_zero]
                · rw [ite_eq_right he]
              | insert j t hjt iht =>
                intro F hFt e z hz
                have hadd : (fun e y p => ∑ i ∈ insert j t, F i e y p) = f1ZAdd (F j) (fun e y p => ∑ i ∈ t, F i e y p) := by
                  ext e y p; exact Finset.sum_insert hjt
                have hFj := hFt j (Finset.mem_insert_self j t)
                have hFtA := hZA.2.2.2.2.2.2.1 ℕ t U hU hUc (N : ℤ) F fun i hi => hFt i (Finset.mem_insert_of_mem hi)
                rw [hadd, hZP.2.2.2.2.2.2.2.2.2.2.2.2.1 (N : ℤ) U hU hUc _ _ (fun l => (hFj.2.2.2.1 l).1) (fun l => (hFtA.2.2.2.1 l).1) e z hz]
                unfold f1ZAdd; dsimp only; rw [iht F (fun i hi => hFt i (Finset.mem_insert_of_mem hi)) e z hz, Finset.sum_insert hjt]
            refine hind (Finset.range (r + 1)) _ fun j hj => ?_
            have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            exact hZA.2.2.1 U (1 + ((r - j : ℕ) : ℤ)) (N : ℤ) (by omega) _
              (hZA.2.2.2.2.2.2.2.1 U 1 ((r - j : ℕ) : ℤ) _ _ (hb j) (hcA (r - j)))
          intro e z hz
          rw [← h1 e z hz, h2 e z hz, hSumAdj e z hz]; dsimp only; rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hProdA := hZA.2.2.2.2.2.2.2.1 U 1 ((r - j : ℕ) : ℤ) (b j) (f4FiniteFundCoeff b (r - j)) (hb j) (hcA (r - j))
          rw [(h1b U (1 + ((r - j : ℕ) : ℤ)) (N : ℤ) 0 0 _ f1ZOne (by omega) le_rfl hProdA (hZA.2.1 U hU hUc)).2.1 e z hz,
            hZP.2.2.2.2.2.2.2.2.2.2.2.1 U 1 ((r - j : ℕ) : ℤ) (b j) (f4FiniteFundCoeff b (r - j)) (hb j) (hcA (r - j)) e z hz]
          have h1' := (h1b U ((r - j : ℕ) : ℤ) (N : ℤ) 1 1 (f1ZAdjoint ((r - j : ℕ) : ℤ) (f4FiniteFundCoeff b (r - j)))
            (f1ZAdjoint 1 (b j)) (by omega) le_rfl (hZA.2.2.2.2.2.2.2.2.1 U _ _ (hcA (r - j)))
            (hZA.2.2.2.2.2.2.2.2.1 U _ _ (hb j))).1 e z hz
          have h2' := (h1b U ((r - j : ℕ) : ℤ) (N : ℤ) 0 0 (f4FiniteFundCoeff b (r - j)) f1ZOne (by omega) le_rfl
            (hcA (r - j)) (hZA.2.1 U hU hUc)).2.1
          rw [← h1', hZP.1 U hU (N : ℤ) 1 _ _ _ _ (fun e' z' hz' => (h2' e' z' hz').symm) (hbskew j) e z hz,
            hZP.2.2.2.2.2.2.2.2.1 (N : ℤ) 1 U hU (-1) _ (b j) (fun l => ((hb j).2.2.2.1 l).1) e z hz]
          unfold f1ZSmul; ring
        have hLHS_smul : ((r + 1 : ℕ) : ℂ) * f1ZProd (N : ℤ) (N : ℤ)
            (f1ZAdjoint (N : ℤ) (f4FiniteFundCoeff b (r + 1))) (f4FiniteFundCoeff b (m + 1 - (r + 1))) d q.1 q.2 =
            f1ZProd (N : ℤ) (N : ℤ) (f1ZSmul ((r + 1 : ℕ) : ℂ) (f1ZAdjoint (N : ℤ) (f4FiniteFundCoeff b (r + 1))))
              (f4FiniteFundCoeff b (m - r)) d q.1 q.2 := by
          rw [Nat.add_sub_add_right]
          exact (hZP.2.2.2.2.2.2.2.1 (N : ℤ) (N : ℤ) U hU ((r + 1 : ℕ) : ℂ) _ _
            (fun l => ((hZA.2.2.2.2.2.2.2.2.1 U (N : ℤ) _ (hZA.2.2.1 U _ (N : ℤ) (by omega) _ (hcA (r + 1)))).2.2.2.1 l).1) d q hq).symm
        rw [hLHS_smul,
          hZP.1 U hU (N : ℤ) (N : ℤ) _ _ _ _ hEq_adj (fun _ _ _ => rfl) d q hq]
        have hneg_smul : (fun e y p => -(∑ j ∈ Finset.range (r + 1),
            f1ZProd (N : ℤ) 1 (f1ZAdjoint (N : ℤ) (f4FiniteFundCoeff b (r - j))) (b j) e y p)) =
            f1ZSmul (-1) (fun e y p => ∑ j ∈ Finset.range (r + 1),
              f1ZProd (N : ℤ) 1 (f1ZAdjoint (N : ℤ) (f4FiniteFundCoeff b (r - j))) (b j) e y p) := by
          ext e y p; unfold f1ZSmul; ring
        have hSumA : ∀ j ∈ Finset.range (r + 1), f1ZIsAnalytic (N : ℤ) U
            (f1ZProd (N : ℤ) 1 (f1ZAdjoint (N : ℤ) (f4FiniteFundCoeff b (r - j))) (b j)) := by
          intro j hj
          have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hEqO : f1ZEqOn U (f1ZProd (N : ℤ) 1 (f1ZAdjoint (N : ℤ) (f4FiniteFundCoeff b (r - j))) (b j))
              (f1ZProd ((r - j : ℕ) : ℤ) 1 (f1ZAdjoint ((r - j : ℕ) : ℤ) (f4FiniteFundCoeff b (r - j))) (b j)) := by
            intro e z hz
            have h2' := (h1b U ((r - j : ℕ) : ℤ) (N : ℤ) 0 0 (f4FiniteFundCoeff b (r - j)) f1ZOne (by omega) le_rfl
              (hcA (r - j)) (hZA.2.1 U hU hUc)).2.1
            rw [hZP.1 U hU (N : ℤ) 1 _ _ _ _ h2' (fun _ _ _ => rfl) e z hz]
            exact (h1b U ((r - j : ℕ) : ℤ) (N : ℤ) 1 1 _ (b j) (by omega) le_rfl
              (hZA.2.2.2.2.2.2.2.2.1 U _ _ (hcA (r - j))) (hb j)).1 e z hz
          have hPA := hZA.2.2.1 U (((r - j : ℕ) : ℤ) + 1) (N : ℤ) (by omega) _
            (hZA.2.2.2.2.2.2.2.1 U _ 1 _ _ (hZA.2.2.2.2.2.2.2.2.1 U _ _ (hcA (r - j))) (hb j))
          exact hZA.2.2.2.2.2.2.2.2.2.1 U (N : ℤ) _ _ hPA (fun e z hz => (hEqO e z hz).symm)
        have hFA := hZA.2.2.2.2.2.2.1 ℕ (Finset.range (r + 1)) U hU hUc (N : ℤ) _ hSumA
        rw [hneg_smul, hZP.2.2.2.2.2.2.2.1 (N : ℤ) (N : ℤ) U hU (-1) _ _ (fun l => (hFA.2.2.2.1 l).1) d q hq]
        unfold f1ZSmul; rw [neg_one_mul, Finset.sum_neg_distrib]
        congr 1
        exact hZP.2.2.2.2.2.2.2.2.2.1 ℕ (Finset.range (r + 1)) (N : ℤ) (N : ℤ) U hU hUc _ _ hSumA d q hq
      -- Term 2: drop `a = m + 1`, expand `(m + 1 - a) c_{m + 1 - a} = ∑_{j=0}^{m-a} b_j ∘ c_{m - a - j}`:
      have hT2 : (∑ a ∈ Finset.range (m + 2), (((m + 1 - a : ℕ) : ℂ)) *
            f1ZProd (N : ℤ) (N : ℤ) (f1ZAdjoint (N : ℤ) (f4FiniteFundCoeff b a))
              (f4FiniteFundCoeff b (m + 1 - a)) d q.1 q.2) =
          ∑ a ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - a + 1),
            f1ZProd (N : ℤ) (N : ℤ)
              (f1ZProd (N : ℤ) 1 (f1ZAdjoint (N : ℤ) (f4FiniteFundCoeff b a)) (b j))
              (f4FiniteFundCoeff b (m - a - j)) d q.1 q.2 := by
        rw [Finset.sum_range_succ]; simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hEq_c : f1ZEqOn U (f1ZSmul ((m + 1 - a : ℕ) : ℂ) (f4FiniteFundCoeff b (m + 1 - a)))
            (fun e y p => ∑ j ∈ Finset.range (m - a + 1),
              f1ZProd 1 (N : ℤ) (b j) (f4FiniteFundCoeff b (m - a - j)) e y p) := by
          intro e z hz
          rw [show m + 1 - a = (m - a) + 1 by omega]
          have h0 : (((m - a + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
          rw [s7FundCoeff_succ]; unfold f1ZSmul; dsimp only
          rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjma : j ≤ m - a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact ((h1b U 1 1 ((m - a - j : ℕ) : ℤ) (N : ℤ) (b j) (f4FiniteFundCoeff b (m - a - j))
            le_rfl (by omega) (hb j) (hcA (m - a - j))).1 e z hz).symm
        have hSumB : ∀ j ∈ Finset.range (m - a + 1), f1ZIsAnalytic (N : ℤ) U
            (f1ZProd 1 (N : ℤ) (b j) (f4FiniteFundCoeff b (m - a - j))) := by
          intro j hj
          have hjma : j ≤ m - a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hEqO := (h1b U 1 1 ((m - a - j : ℕ) : ℤ) (N : ℤ) (b j) (f4FiniteFundCoeff b (m - a - j))
            le_rfl (by omega) (hb j) (hcA (m - a - j))).1
          have hPA := hZA.2.2.1 U (1 + ((m - a - j : ℕ) : ℤ)) (N : ℤ) (by omega) _
            (hZA.2.2.2.2.2.2.2.1 U 1 _ _ _ (hb j) (hcA (m - a - j)))
          exact hZA.2.2.2.2.2.2.2.2.2.1 U (N : ℤ) _ _ hPA (fun e z hz => (hEqO e z hz).symm)
        have hRHS_smul : (((m + 1 - a : ℕ) : ℂ)) * f1ZProd (N : ℤ) (N : ℤ)
            (f1ZAdjoint (N : ℤ) (f4FiniteFundCoeff b a)) (f4FiniteFundCoeff b (m + 1 - a)) d q.1 q.2 =
            f1ZProd (N : ℤ) (N : ℤ) (f1ZAdjoint (N : ℤ) (f4FiniteFundCoeff b a))
              (f1ZSmul ((m + 1 - a : ℕ) : ℂ) (f4FiniteFundCoeff b (m + 1 - a))) d q.1 q.2 :=
          (hZP.2.2.2.2.2.2.2.2.1 (N : ℤ) (N : ℤ) U hU _ _ _
            (fun l => ((hZA.2.2.1 U ((m + 1 - a : ℕ) : ℤ) (N : ℤ) (by omega) _ (hcA (m + 1 - a))).2.2.2.1 l).1) d q hq).symm
        rw [hRHS_smul, hZP.1 U hU (N : ℤ) (N : ℤ) _ _ _ _ (fun _ _ _ => rfl) hEq_c d q hq,
          hZP.2.2.2.2.2.2.2.2.2.2.1 ℕ (Finset.range (m - a + 1)) (N : ℤ) (N : ℤ) U hU hUc _ _ hSumB d q hq]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjma : j ≤ m - a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hCa := hZA.2.2.2.2.2.2.2.2.1 U (a : ℤ) _ (hcA a)
        have hCaN := hZA.2.2.1 U (a : ℤ) (N : ℤ) (by omega) _ hCa
        have hCaj := hcA (m - a - j)
        have hAdj_eq := (h1b U (a : ℤ) (N : ℤ) 0 0 (f4FiniteFundCoeff b a) f1ZOne (by omega) le_rfl
          (hcA a) (hZA.2.1 U hU hUc)).2.1
        have h1' : f1ZProd (N : ℤ) (N : ℤ) (f1ZAdjoint (N : ℤ) (f4FiniteFundCoeff b a))
              (f1ZProd 1 (N : ℤ) (b j) (f4FiniteFundCoeff b (m - a - j))) d q.1 q.2 =
            f1ZProd (a : ℤ) (1 + ((m - a - j : ℕ) : ℤ)) (f1ZAdjoint (a : ℤ) (f4FiniteFundCoeff b a))
              (f1ZProd 1 ((m - a - j : ℕ) : ℤ) (b j) (f4FiniteFundCoeff b (m - a - j))) d q.1 q.2 := by
          rw [hZP.1 U hU (N : ℤ) (N : ℤ) _ _ _ _ hAdj_eq
            (h1b U 1 1 ((m - a - j : ℕ) : ℤ) (N : ℤ) (b j) (f4FiniteFundCoeff b (m - a - j))
              le_rfl (by omega) (hb j) hCaj).1 d q hq]
          exact (h1b U (a : ℤ) (N : ℤ) (1 + ((m - a - j : ℕ) : ℤ)) (N : ℤ) _ _ (by omega) (by omega) hCa
            (hZA.2.2.2.2.2.2.2.1 U 1 _ _ _ (hb j) hCaj)).1 d q hq
        have h2' : f1ZProd (N : ℤ) (N : ℤ)
              (f1ZProd (N : ℤ) 1 (f1ZAdjoint (N : ℤ) (f4FiniteFundCoeff b a)) (b j))
              (f4FiniteFundCoeff b (m - a - j)) d q.1 q.2 =
            f1ZProd ((a : ℤ) + 1) ((m - a - j : ℕ) : ℤ)
              (f1ZProd (a : ℤ) 1 (f1ZAdjoint (a : ℤ) (f4FiniteFundCoeff b a)) (b j))
              (f4FiniteFundCoeff b (m - a - j)) d q.1 q.2 := by
          have hL : f1ZEqOn U (f1ZProd (N : ℤ) 1 (f1ZAdjoint (N : ℤ) (f4FiniteFundCoeff b a)) (b j))
              (f1ZProd (a : ℤ) 1 (f1ZAdjoint (a : ℤ) (f4FiniteFundCoeff b a)) (b j)) := fun e z hz => by
            rw [hZP.1 U hU (N : ℤ) 1 _ _ _ _ hAdj_eq (fun _ _ _ => rfl) e z hz]
            exact (h1b U (a : ℤ) (N : ℤ) 1 1 _ (b j) (by omega) le_rfl hCa (hb j)).1 e z hz
          rw [hZP.1 U hU (N : ℤ) (N : ℤ) _ _ _ _ hL (fun _ _ _ => rfl) d q hq]
          exact (h1b U ((a : ℤ) + 1) (N : ℤ) ((m - a - j : ℕ) : ℤ) (N : ℤ) _ _ (by omega) (by omega)
            (hZA.2.2.2.2.2.2.2.1 U (a : ℤ) 1 _ _ hCa (hb j)) hCaj).1 d q hq
        rw [h1', h2', ← hZP.2.2.1 U (a : ℤ) 1 ((m - a - j : ℕ) : ℤ) _ (b j) _ hCa (hb j) hCaj d q hq]
      -- The two double sums are identical up to reindexing `(r, j) ↔ (a = r - j, j)`!
      rw [hT1, hT2]
      have hReindex : (∑ r ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (r + 1),
            f1ZProd (N : ℤ) (N : ℤ)
              (f1ZProd (N : ℤ) 1 (f1ZAdjoint (N : ℤ) (f4FiniteFundCoeff b (r - j))) (b j))
              (f4FiniteFundCoeff b (m - r)) d q.1 q.2) =
          ∑ a ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - a + 1),
            f1ZProd (N : ℤ) (N : ℤ)
              (f1ZProd (N : ℤ) 1 (f1ZAdjoint (N : ℤ) (f4FiniteFundCoeff b a)) (b j))
              (f4FiniteFundCoeff b (m - a - j)) d q.1 q.2 := by
        -- Rewrite both as sums over `(a, j)` in `range (m+1) ×ˢ range (m+1)` with `a + j ≤ m`:
        let F : ℕ → ℕ → ℂ := fun a j =>
          f1ZProd (N : ℤ) (N : ℤ)
            (f1ZProd (N : ℤ) 1 (f1ZAdjoint (N : ℤ) (f4FiniteFundCoeff b a)) (b j))
            (f4FiniteFundCoeff b (m - a - j)) d q.1 q.2
        have hL : (∑ r ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (r + 1),
            f1ZProd (N : ℤ) (N : ℤ)
              (f1ZProd (N : ℤ) 1 (f1ZAdjoint (N : ℤ) (f4FiniteFundCoeff b (r - j))) (b j))
              (f4FiniteFundCoeff b (m - r)) d q.1 q.2) =
            ∑ p ∈ (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun p => p.1 + p.2 ≤ m), F p.1 p.2 := by
          rw [Finset.sum_sigma']
          refine Finset.sum_bij (fun x _ => (x.1 - x.2, x.2)) ?_ ?_ ?_ ?_
          · intro ⟨r, j⟩ h
            simp only [Finset.mem_sigma, Finset.mem_range] at h
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
          · intro ⟨r1, j1⟩ h1 ⟨r2, j2⟩ h2 heq
            simp only [Finset.mem_sigma, Finset.mem_range] at h1 h2
            have h1' : r1 < m + 1 ∧ j1 < r1 + 1 := h1
            have h2' : r2 < m + 1 ∧ j2 < r2 + 1 := h2
            have heq' : r1 - j1 = r2 - j2 ∧ j1 = j2 := Prod.mk.injEq .. |>.mp heq
            exact Sigma.ext (show r1 = r2 by omega) (heq_of_eq heq'.2)
          · intro ⟨a, j⟩ h
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
            exact ⟨⟨a + j, j⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega,
              by simp only [Nat.add_sub_cancel]⟩
          · intro ⟨r, j⟩ h
            simp only [Finset.mem_sigma, Finset.mem_range] at h
            simp only [F, show m - (r - j) - j = m - r by omega]
        have hR : (∑ a ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - a + 1), F a j) =
            ∑ p ∈ (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun p => p.1 + p.2 ≤ m), F p.1 p.2 := by
          rw [Finset.sum_sigma']
          refine Finset.sum_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
          · intro ⟨a, j⟩ h
            simp only [Finset.mem_sigma, Finset.mem_range] at h
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
          · intro ⟨a1, j1⟩ _ ⟨a2, j2⟩ _ heq
            simp only [Prod.mk.injEq] at heq; exact Sigma.ext heq.1 (heq_of_eq heq.2)
          · intro ⟨a, j⟩ h
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
            exact ⟨⟨a, j⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, rfl⟩
          · intro _ _; rfl
        exact hL.trans hR.symm
      rw [hReindex, neg_add_cancel]
    intro d q hq
    simp only [Nat.succ_ne_zero, ↓reduceIte, f1ZZero]
    have h0 : (((m + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    exact (mul_eq_zero.mp (hsmul_zero d q hq)).resolve_left h0

/-- Left inverse in `1 + ε (F_N ⊗ A_N)` is automatically a two-sided inverse. -/
private theorem s7Jet_right_inv_of_left_inv (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1)
    {N : ℕ} {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {L R : F1JetSym N}
    (hL : ∀ r ≤ N, f1ZIsAnalytic (N : ℤ) U (f1JetCoeff N r L))
    (hR : ∀ r ≤ N, f1ZIsAnalytic (N : ℤ) U (f1JetCoeff N r R))
    (hR0 : f1ZEqOn U (f1JetCoeff N 0 R) f1ZOne)
    (hLR : f1JetEqOn N U (f1JetProd N (N : ℤ) (N : ℤ) L R) (f1JetOne N)) :
    f1JetEqOn N U (f1JetProd N (N : ℤ) (N : ℤ) R L) (f1JetOne N) := by
  have h1b := hF1.2.1
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hZP := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hProdA := hBCH.1.2.2.2.2.2.2.2.1
  have hAssoc := hBCH.1.2.2.1
  have hRL_A := hProdA N (N : ℤ) (N : ℤ) U hU hUc R L hR hL
  -- `(R ∘ L) ∘ R = R ∘ (L ∘ R) = R ∘ 1 = R`:
  have hRLR : f1JetEqOn N U
      (f1JetProd N ((N : ℤ) + (N : ℤ)) (N : ℤ) (f1JetProd N (N : ℤ) (N : ℤ) R L) R) R := by
    intro d q hq
    rw [hAssoc N U hU hUc (N : ℤ) (N : ℤ) (N : ℤ) R L R hR hL hR d q hq,
      hBCH.1.1 N U hU (N : ℤ) ((N : ℤ) + (N : ℤ)) R R _ (f1JetOne N) (fun _ _ _ => rfl) hLR d q hq,
      hBCH.1.2.1 N U hU (N : ℤ) (N : ℤ) 0 ((N : ℤ) + (N : ℤ)) le_rfl (by omega) R (f1JetOne N)
        hR (hBCH.1.2.2.2.2.2.2.2.2.2.1 N U hU hUc) d q hq,
      hBCH.1.2.2.2.2.1 N U hU hUc (N : ℤ) R hR d q hq]
  -- Prove `(R ∘ L)_k = (1)_k` by strong induction on `k ≤ N` using `(R ∘ L) ∘ R = R` and `R_0 = 1`:
  rw [s7JetEqOn_iff_coeff]
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk d q hq
    have hcoeff := (s7JetEqOn_iff_coeff N U _ _).mp hRLR k hk d q hq
    change f1JetCoeff N k (f1JetOfCoeffs N fun k d y p => ∑ a ∈ Finset.range (k + 1),
      f1ZProd ((N : ℤ) + (N : ℤ)) (N : ℤ) (f1JetCoeff N a (f1JetProd N (N : ℤ) (N : ℤ) R L))
        (f1JetCoeff N (k - a) R) d y p) d q.1 q.2 = _ at hcoeff
    rw [s7JetCoeff_ofCoeffs N k hk, Finset.sum_range_succ] at hcoeff
    have hRLk : f1ZIsAnalytic ((N : ℤ) + (N : ℤ)) U (f1JetCoeff N k (f1JetProd N (N : ℤ) (N : ℤ) R L)) := hRL_A k hk
    have hlast : f1ZProd ((N : ℤ) + (N : ℤ)) (N : ℤ) (f1JetCoeff N k (f1JetProd N (N : ℤ) (N : ℤ) R L))
        (f1JetCoeff N (k - k) R) d q.1 q.2 = f1JetCoeff N k (f1JetProd N (N : ℤ) (N : ℤ) R L) d q.1 q.2 := by
      rw [Nat.sub_self, hZP.1 U hU _ _ _ _ _ f1ZOne (fun _ _ _ => rfl) hR0 d q hq,
        (h1b U _ _ 0 (N : ℤ) _ f1ZOne le_rfl (by omega) hRLk (hZA.2.1 U hU hUc)).1 d q hq,
        hZP.2.2.2.2.1 U _ _ hRLk d q hq]
    cases k with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add] at hcoeff
      rw [hlast] at hcoeff
      rw [hcoeff, hR0 d q hq, s7JetCoeff_one N 0 (Nat.zero_le N), ite_eq_left rfl]
    | succ m =>
      have hprefix : (∑ a ∈ Finset.range (m + 1),
          f1ZProd ((N : ℤ) + (N : ℤ)) (N : ℤ) (f1JetCoeff N a (f1JetProd N (N : ℤ) (N : ℤ) R L))
            (f1JetCoeff N (m + 1 - a) R) d q.1 q.2) = f1JetCoeff N (m + 1) R d q.1 q.2 := by
        rw [Finset.sum_eq_single 0]
        · rw [Nat.sub_zero, hZP.1 U hU _ _ _ f1ZOne _ _
            (fun e z hz => (ih 0 (Nat.succ_pos m) (Nat.zero_le N) e z hz).trans (by rw [s7JetCoeff_one N 0 (Nat.zero_le N), ite_eq_left rfl]))
            (fun _ _ _ => rfl) d q hq,
            (h1b U 0 ((N : ℤ) + (N : ℤ)) (N : ℤ) (N : ℤ) f1ZOne _ (by omega) le_rfl (hZA.2.1 U hU hUc) (hR (m + 1) hk)).1 d q hq,
            hZP.2.2.2.1 U (N : ℤ) _ (hR (m + 1) hk) d q hq]
        · intro a ha ha0
          have halt : a < m + 1 := Finset.mem_range.mp ha
          have hZa : f1ZEqOn U (f1JetCoeff N a (f1JetProd N (N : ℤ) (N : ℤ) R L)) f1ZZero := fun e z hz => by
            rw [ih a halt (by omega) e z hz, s7JetCoeff_one N a (by omega), ite_eq_right ha0]; rfl
          rw [hZP.1 U hU _ _ _ f1ZZero _ _ hZa (fun _ _ _ => rfl) d q hq]
          unfold f1ZProd f1OfDrop
          by_cases hle : d ≤ ((N : ℤ) + (N : ℤ)) + (N : ℤ)
          · rw [ite_eq_left hle]; unfold f1DropProd f1MultiSum
            refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
              Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
            dsimp only
            have hz : f1Piece (f1ToDrop ((N : ℤ) + (N : ℤ)) f1ZZero) r = fun _ => 0 := rfl
            rw [hz, s7IterP_zero _ isOpen_univ (q.1, q.2) trivial, mul_zero, zero_mul]
          · rw [ite_eq_right hle]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) hnot
      rw [hprefix, hlast] at hcoeff
      rw [s7JetCoeff_one N (m + 1) hk, ite_eq_right (Nat.succ_ne_zero m)]
      exact add_left_cancel (hcoeff.trans (add_zero _).symm)

/-- Recursive coefficients `g_r` of `Ad(U_N(1))(P_const)`: `g_0 = P`, `g_{r+1} = (r+1)⁻¹ ∑_{j=0}^r [b_j, g_{r-j}]`. -/
private def s7FundAdCoeff (b : ℕ → F1ZSym) (m : ℤ) (P : F1ZSym) : ℕ → F1ZSym
  | 0 => P
  | r + 1 =>
      f1ZSmul (((r + 1 : ℕ) : ℂ))⁻¹
        (fun d y p =>
          ∑ j ∈ Finset.range (r + 1),
            f1ZComm 1 m (b j) (s7FundAdCoeff b m P (r - j)) d y p)

private theorem s7FundAdCoeff_analytic (hF1 : T_f_1_local_model_v1) {U : Set F1PhasePt}
    (hU : IsOpen U) (hUc : f1IsConic U) {b : ℕ → F1ZSym} {m : ℤ} {P : F1ZSym}
    (hb : ∀ k, f1ZIsAnalytic 1 U (b k)) (hP : f1ZIsAnalytic m U P) :
    ∀ r : ℕ, f1ZIsAnalytic m U (s7FundAdCoeff b m P r) := by
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    cases r with
    | zero => unfold s7FundAdCoeff; exact hP
    | succ r =>
      unfold s7FundAdCoeff
      refine hZA.2.2.2.2.1 U m _ _ ?_
      refine hZA.2.2.2.2.2.2.1 ℕ (Finset.range (r + 1)) U hU hUc m _ fun j hj => ?_
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hc := hZA.2.2.2.2.2.2.2.2.2.2 U 1 m (b j) (s7FundAdCoeff b m P (r - j)) (hb j) (ih (r - j) (by omega))
      simpa only [show (1 : ℤ) + m - 1 = m by omega] using hc

private theorem s7FundAdCoeff_succ (b : ℕ → F1ZSym) (m : ℤ) (P : F1ZSym) (r : ℕ) :
    s7FundAdCoeff b m P (r + 1) =
      f1ZSmul (((r + 1 : ℕ) : ℂ))⁻¹
        (fun d y p => ∑ j ∈ Finset.range (r + 1),
          f1ZComm 1 m (b j) (s7FundAdCoeff b m P (r - j)) d y p) := by
  rw [s7FundAdCoeff]

/-- Exact identity `Ad(U_N(1))(P_const) = f1JetOfCoeffs N (s7FundAdCoeff b m P)` on `U`,
proving both filtration preservation `Ad(U_N(1))(P_const) ∈ F_m ⊗ A_N` and the coefficient recursion! -/
private theorem s7FundUnit_ad_eq_coeffs (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1)
    {N : ℕ} {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {b : ℕ → F1ZSym} (hb : ∀ k, f1ZIsAnalytic 1 U (b k))
    (hbskew : ∀ k, f1ZEqOn U (f1ZAdjoint 1 (b k)) (f1ZSmul (-1) (b k)))
    {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    let U1 : F1JetSym N := f4FiniteFundUnit N b
    let P_const : F1JetSym N := f1JetOfCoeffs N fun k => if k = 0 then P else f1ZZero
    f1JetEqOn N U
      (f1JetAd N (N : ℤ) m U1 (f1JetAdjoint N (N : ℤ) U1) P_const)
      (f1JetOfCoeffs N (s7FundAdCoeff b m P)) := by
  intro U1 P_const
  have h1b := hF1.2.1
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hZP := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hcA := s7FundCoeff_analytic hF1 hU hUc hb
  have hgA := s7FundAdCoeff_analytic hF1 hU hUc hb hP
  let G : F1JetSym N := f1JetOfCoeffs N (s7FundAdCoeff b m P)
  have hU1_c : ∀ r ≤ N, f1ZEqOn U (f1JetCoeff N r U1) (f4FiniteFundCoeff b r) := fun r hr d q _ => by
    unfold U1 f4FiniteFundUnit f4FiniteFundUnitAt; rw [s7JetCoeff_ofCoeffs N r hr]
    unfold f1ZSmul; rw [one_pow, one_mul]
  have hU1_A : ∀ r ≤ N, f1ZIsAnalytic (N : ℤ) U (f1JetCoeff N r U1) := fun r hr =>
    hZA.2.2.2.2.2.2.2.2.2.1 U (N : ℤ) _ _
      (hZA.2.2.1 U (r : ℤ) (N : ℤ) (by omega) _ (hcA r)) (fun d q hq => (hU1_c r hr d q hq).symm)
  have hG_A : ∀ r ≤ N, f1ZIsAnalytic m U (f1JetCoeff N r G) := fun r hr =>
    hZA.2.2.2.2.2.2.2.2.2.1 U m _ _ (hgA r) (fun d q _ => by unfold G; rw [s7JetCoeff_ofCoeffs N r hr])
  have hPc_A : ∀ r ≤ N, f1ZIsAnalytic m U (f1JetCoeff N r P_const) := fun r hr => by
    refine hZA.2.2.2.2.2.2.2.2.2.1 U m (if r = 0 then P else f1ZZero) _ ?_
      (fun d q _ => by unfold P_const; rw [s7JetCoeff_ofCoeffs N r hr])
    by_cases hr0 : r = 0
    · rw [ite_eq_left hr0]; exact hP
    · rw [ite_eq_right hr0]; exact hZA.1 U hU hUc m
  -- Step 1: Prove `G ∘ U1 = U1 ∘ P_const` coefficientwise by strong induction on `k ≤ N`!
  have hGU_eq_UP : f1JetEqOn N U (f1JetProd N m (N : ℤ) G U1) (f1JetProd N (N : ℤ) m U1 P_const) := by
    rw [s7JetEqOn_iff_coeff]
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have hLHS_eq : f1ZEqOn U (f1JetCoeff N k (f1JetProd N m (N : ℤ) G U1))
          (fun d y p => ∑ a ∈ Finset.range (k + 1),
            f1ZProd m (N : ℤ) (s7FundAdCoeff b m P a) (f4FiniteFundCoeff b (k - a)) d y p) := fun d q hq => by
        unfold f1JetProd; rw [s7JetCoeff_ofCoeffs N k hk]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        exact hZP.1 U hU m (N : ℤ) _ _ _ _ (fun e z _ => by unfold G; rw [s7JetCoeff_ofCoeffs N a (by omega)])
          (hU1_c (k - a) (by omega)) d q hq
      have hRHS_eq : f1ZEqOn U (f1JetCoeff N k (f1JetProd N (N : ℤ) m U1 P_const))
          (f1ZProd (N : ℤ) m (f4FiniteFundCoeff b k) P) := fun d q hq => by
        unfold f1JetProd; rw [s7JetCoeff_ofCoeffs N k hk]
        rw [Finset.sum_eq_single k]
        · rw [Nat.sub_self]
          exact hZP.1 U hU (N : ℤ) m _ _ _ _ (hU1_c k hk)
            (fun e z _ => by unfold P_const; rw [s7JetCoeff_ofCoeffs N 0 (Nat.zero_le N), ite_eq_left rfl]) d q hq
        · intro a ha hak
          have hka0 : k - a ≠ 0 := by have := Finset.mem_range.mp ha; omega
          have h0 : f1ZEqOn U (f1JetCoeff N (k - a) P_const) f1ZZero := fun e z _ => by
            unfold P_const; rw [s7JetCoeff_ofCoeffs N (k - a) (by omega), ite_eq_right hka0]
          rw [hZP.1 U hU (N : ℤ) m _ _ _ f1ZZero (fun _ _ _ => rfl) h0 d q hq]
          unfold f1ZProd f1OfDrop
          by_cases hd : d ≤ (N : ℤ) + m
          · rw [ite_eq_left hd]; unfold f1DropProd f1MultiSum
            refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
              Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
            dsimp only
            have hz : f1Piece (f1ToDrop m f1ZZero) s = fun _ => 0 := rfl
            rw [hz, s7IterY_zero _ isOpen_univ (q.1, q.2) trivial, mul_zero]
          · rw [ite_eq_right hd]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hnot
      cases k with
      | zero =>
        intro d q hq
        rw [hLHS_eq d q hq, hRHS_eq d q hq]
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, s7FundAdCoeff, f4FiniteFundCoeff]
        rw [(h1b U m m 0 (N : ℤ) P f1ZOne le_rfl (by omega) hP (hZA.2.1 U hU hUc)).1 d q hq,
          hZP.2.2.2.2.1 U m P hP d q hq,
          (h1b U 0 (N : ℤ) m m f1ZOne P (by omega) le_rfl (hZA.2.1 U hU hUc) hP).1 d q hq,
          hZP.2.2.2.1 U m P hP d q hq]
      | succ r =>
        intro d q hq
        rw [hLHS_eq d q hq, hRHS_eq d q hq]
        have hr0 : (((r + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        apply mul_left_cancel₀ hr0
        -- Split `(r+1) ∑_{a=0}^{r+1} g_a ∘ c_{r+1-a} = ∑ a g_a ∘ c_{r+1-a} + ∑ (r+1-a) g_a ∘ c_{r+1-a}`:
        have hsplit : (((r + 1 : ℕ) : ℂ)) * (∑ a ∈ Finset.range (r + 2),
              f1ZProd m (N : ℤ) (s7FundAdCoeff b m P a) (f4FiniteFundCoeff b (r + 1 - a)) d q.1 q.2) =
            (∑ a ∈ Finset.range (r + 2), ((a : ℂ)) *
              f1ZProd m (N : ℤ) (s7FundAdCoeff b m P a) (f4FiniteFundCoeff b (r + 1 - a)) d q.1 q.2) +
            (∑ a ∈ Finset.range (r + 2), (((r + 1 - a : ℕ) : ℂ)) *
              f1ZProd m (N : ℤ) (s7FundAdCoeff b m P a) (f4FiniteFundCoeff b (r + 1 - a)) d q.1 q.2) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a ha => ?_
          have har : a ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          have hcast : ((a : ℂ)) + (((r + 1 - a : ℕ) : ℂ)) = ((r + 1 : ℕ) : ℂ) := by
            exact_mod_cast Nat.add_sub_of_le har
          rw [← add_mul, hcast]
        -- Term 1 (`a = u + 1`): `∑_{u=0}^r ∑_{j=0}^u ([b_j, g_{u-j}] ∘ c_{r-u})`
        have hT1 : (∑ a ∈ Finset.range (r + 2), ((a : ℂ)) *
              f1ZProd m (N : ℤ) (s7FundAdCoeff b m P a) (f4FiniteFundCoeff b (r + 1 - a)) d q.1 q.2) =
            (∑ u ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (u + 1),
              f1ZProd 1 (m + (N : ℤ)) (b j) (f1ZProd m (N : ℤ) (s7FundAdCoeff b m P (u - j)) (f4FiniteFundCoeff b (r - u))) d q.1 q.2) -
            (∑ u ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (u + 1),
              f1ZProd m (1 + (N : ℤ)) (s7FundAdCoeff b m P (u - j)) (f1ZProd 1 (N : ℤ) (b j) (f4FiniteFundCoeff b (r - u))) d q.1 q.2) := by
          rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_mul, add_zero, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun u hu => ?_
          have hur : u ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
          have hu0 : (((u + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
          have hEq_g : f1ZEqOn U (f1ZSmul ((u + 1 : ℕ) : ℂ) (s7FundAdCoeff b m P (u + 1)))
              (fun e y p => ∑ j ∈ Finset.range (u + 1), f1ZComm 1 m (b j) (s7FundAdCoeff b m P (u - j)) e y p) := fun e z _ => by
            rw [s7FundAdCoeff_succ]; unfold f1ZSmul; dsimp only
            rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
          have hCommA : ∀ j ∈ Finset.range (u + 1), f1ZIsAnalytic m U (f1ZComm 1 m (b j) (s7FundAdCoeff b m P (u - j))) := fun j hj => by
            have h := hZA.2.2.2.2.2.2.2.2.2.2 U 1 m (b j) (s7FundAdCoeff b m P (u - j)) (hb j) (hgA (u - j))
            simpa only [show (1 : ℤ) + m - 1 = m by omega] using h
          have hLsmul : ((u + 1 : ℕ) : ℂ) * f1ZProd m (N : ℤ) (s7FundAdCoeff b m P (u + 1)) (f4FiniteFundCoeff b (r + 1 - (u + 1))) d q.1 q.2 =
              f1ZProd m (N : ℤ) (f1ZSmul ((u + 1 : ℕ) : ℂ) (s7FundAdCoeff b m P (u + 1))) (f4FiniteFundCoeff b (r - u)) d q.1 q.2 := by
            rw [Nat.add_sub_add_right]
            exact (hZP.2.2.2.2.2.2.2.1 m (N : ℤ) U hU _ _ _ (fun l => ((hgA (u + 1)).2.2.2.1 l).1) d q hq).symm
          rw [hLsmul,
            hZP.1 U hU m (N : ℤ) _ _ _ _ hEq_g (fun _ _ _ => rfl) d q hq,
            hZP.2.2.2.2.2.2.2.2.2.1 ℕ (Finset.range (u + 1)) m (N : ℤ) U hU hUc _ _ hCommA d q hq]
          dsimp only
          refine Finset.sum_congr rfl fun j hj => ?_
          have hju : j ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hA1 := hZA.2.2.2.2.2.2.2.1 U 1 m (b j) (s7FundAdCoeff b m P (u - j)) (hb j) (hgA (u - j))
          have hA2 := hZA.2.2.2.2.2.2.2.1 U m 1 (s7FundAdCoeff b m P (u - j)) (b j) (hgA (u - j)) (hb j)
          have hCru := hZA.2.2.1 U ((r - u : ℕ) : ℤ) (N : ℤ) (by omega) _ (hcA (r - u))
          have hsub_eq : f1ZComm 1 m (b j) (s7FundAdCoeff b m P (u - j)) =
              f1ZAdd (f1ZProd 1 m (b j) (s7FundAdCoeff b m P (u - j)))
                (f1ZSmul (-1) (f1ZProd m 1 (s7FundAdCoeff b m P (u - j)) (b j))) := by
            ext e y p; unfold f1ZComm f1ZSub f1ZAdd f1ZSmul; ring
          have h2A : f1ZIsAnalytic (1 + m) U (f1ZSmul (-1) (f1ZProd m 1 (s7FundAdCoeff b m P (u - j)) (b j))) :=
            hZA.2.2.1 U (m + 1) (1 + m) (by omega) _ (hZA.2.2.2.2.1 U (m + 1) (-1) _ hA2)
          rw [← (h1b U m (1 + m) (N : ℤ) (N : ℤ) _ (f4FiniteFundCoeff b (r - u)) (by omega) le_rfl (hCommA j hj) hCru).1 d q hq,
            hsub_eq,
            hZP.2.2.2.2.2.1 (1 + m) (N : ℤ) U hU _ _ _ (fun l => (hA1.2.2.2.1 l).1) (fun l => (h2A.2.2.2.1 l).1) d q hq]
          unfold f1ZAdd
          rw [hZP.2.2.2.2.2.2.2.1 (1 + m) (N : ℤ) U hU (-1) _ _ (fun l => ((hZA.2.2.1 U (m + 1) (1 + m) (by omega) _ hA2).2.2.2.1 l).1) d q hq,
            hZP.2.2.1 U 1 m (N : ℤ) (b j) (s7FundAdCoeff b m P (u - j)) (f4FiniteFundCoeff b (r - u)) (hb j) (hgA (u - j)) hCru d q hq]
          have hord2 : f1ZProd (1 + m) (N : ℤ) (f1ZProd m 1 (s7FundAdCoeff b m P (u - j)) (b j)) (f4FiniteFundCoeff b (r - u)) d q.1 q.2 =
              f1ZProd m (1 + (N : ℤ)) (s7FundAdCoeff b m P (u - j)) (f1ZProd 1 (N : ℤ) (b j) (f4FiniteFundCoeff b (r - u))) d q.1 q.2 := by
            rw [(h1b U (m + 1) (1 + m) (N : ℤ) (N : ℤ) _ _ (by omega) le_rfl hA2 hCru).1 d q hq]
            exact hZP.2.2.1 U m 1 (N : ℤ) (s7FundAdCoeff b m P (u - j)) (b j) (f4FiniteFundCoeff b (r - u)) (hgA (u - j)) (hb j) hCru d q hq
          unfold f1ZSmul; rw [hord2]; ring
        -- Term 2 (`a ≤ r`): `∑_{a=0}^r ∑_{j=0}^{r-a} g_a ∘ (b_j ∘ c_{r-a-j})` — cancels the negative part of `hT1`!
        have hT2 : (∑ a ∈ Finset.range (r + 2), (((r + 1 - a : ℕ) : ℂ)) *
              f1ZProd m (N : ℤ) (s7FundAdCoeff b m P a) (f4FiniteFundCoeff b (r + 1 - a)) d q.1 q.2) =
            ∑ a ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (r - a + 1),
              f1ZProd m (1 + (N : ℤ)) (s7FundAdCoeff b m P a) (f1ZProd 1 (N : ℤ) (b j) (f4FiniteFundCoeff b (r - a - j))) d q.1 q.2 := by
          rw [Finset.sum_range_succ]; simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
          refine Finset.sum_congr rfl fun a ha => ?_
          have har : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          have hEq_c : f1ZEqOn U (f1ZSmul ((r + 1 - a : ℕ) : ℂ) (f4FiniteFundCoeff b (r + 1 - a)))
              (fun e y p => ∑ j ∈ Finset.range (r - a + 1),
                f1ZProd 1 (N : ℤ) (b j) (f4FiniteFundCoeff b (r - a - j)) e y p) := fun e z hz => by
            rw [show r + 1 - a = (r - a) + 1 by omega]
            have h0 : (((r - a + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
            rw [s7FundCoeff_succ]; unfold f1ZSmul; dsimp only
            rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjra : j ≤ r - a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            exact ((h1b U 1 1 ((r - a - j : ℕ) : ℤ) (N : ℤ) (b j) (f4FiniteFundCoeff b (r - a - j))
              le_rfl (by omega) (hb j) (hcA (r - a - j))).1 e z hz).symm
          have hSumB : ∀ j ∈ Finset.range (r - a + 1), f1ZIsAnalytic (1 + (N : ℤ)) U
              (f1ZProd 1 (N : ℤ) (b j) (f4FiniteFundCoeff b (r - a - j))) := fun j hj => by
            have hjra : j ≤ r - a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            exact hZA.2.2.2.2.2.2.2.1 U 1 (N : ℤ) _ _ (hb j) (hZA.2.2.1 U _ (N : ℤ) (by omega) _ (hcA (r - a - j)))
          have hSmulR : (((r + 1 - a : ℕ) : ℂ)) * f1ZProd m (N : ℤ) (s7FundAdCoeff b m P a) (f4FiniteFundCoeff b (r + 1 - a)) d q.1 q.2 =
              f1ZProd m (1 + (N : ℤ)) (s7FundAdCoeff b m P a) (f1ZSmul ((r + 1 - a : ℕ) : ℂ) (f4FiniteFundCoeff b (r + 1 - a))) d q.1 q.2 := by
            have hCA := hZA.2.2.1 U ((r + 1 - a : ℕ) : ℤ) (N : ℤ) (by omega) _ (hcA (r + 1 - a))
            rw [← (h1b U m m (N : ℤ) (1 + (N : ℤ)) _ _ le_rfl (by omega) (hgA a) hCA).1 d q hq]
            exact (hZP.2.2.2.2.2.2.2.2.1 m (1 + (N : ℤ)) U hU _ _ _
              (fun l => ((hZA.2.2.1 U (N : ℤ) (1 + (N : ℤ)) (by omega) _ hCA).2.2.2.1 l).1) d q hq).symm
          rw [hSmulR, hZP.1 U hU m (1 + (N : ℤ)) _ _ _ _ (fun _ _ _ => rfl) hEq_c d q hq,
            hZP.2.2.2.2.2.2.2.2.2.2.1 ℕ (Finset.range (r - a + 1)) m (1 + (N : ℤ)) U hU hUc _ _ hSumB d q hq]
        -- Reindex the negative sum in `hT1` to cancel `hT2` identically, and reindex the positive sum by `(j, u - j)` to match RHS!
        have hCancel : (∑ u ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (u + 1),
              f1ZProd m (1 + (N : ℤ)) (s7FundAdCoeff b m P (u - j)) (f1ZProd 1 (N : ℤ) (b j) (f4FiniteFundCoeff b (r - u))) d q.1 q.2) =
            ∑ a ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (r - a + 1),
              f1ZProd m (1 + (N : ℤ)) (s7FundAdCoeff b m P a) (f1ZProd 1 (N : ℤ) (b j) (f4FiniteFundCoeff b (r - a - j))) d q.1 q.2 := by
          let F : ℕ → ℕ → ℂ := fun a j =>
            f1ZProd m (1 + (N : ℤ)) (s7FundAdCoeff b m P a) (f1ZProd 1 (N : ℤ) (b j) (f4FiniteFundCoeff b (r - a - j))) d q.1 q.2
          have hL : (∑ u ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (u + 1),
              f1ZProd m (1 + (N : ℤ)) (s7FundAdCoeff b m P (u - j)) (f1ZProd 1 (N : ℤ) (b j) (f4FiniteFundCoeff b (r - u))) d q.1 q.2) =
              ∑ p ∈ (Finset.range (r + 1) ×ˢ Finset.range (r + 1)).filter (fun p => p.1 + p.2 ≤ r), F p.1 p.2 := by
            rw [Finset.sum_sigma']
            refine Finset.sum_bij (fun x _ => (x.1 - x.2, x.2)) ?_ ?_ ?_ ?_
            · intro ⟨u, j⟩ h; simp only [Finset.mem_sigma, Finset.mem_range] at h
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
            · intro ⟨u1, j1⟩ h1 ⟨u2, j2⟩ h2 heq
              simp only [Finset.mem_sigma, Finset.mem_range] at h1 h2
              have h1' : u1 < r + 1 ∧ j1 < u1 + 1 := h1
              have h2' : u2 < r + 1 ∧ j2 < u2 + 1 := h2
              have heq' : u1 - j1 = u2 - j2 ∧ j1 = j2 := Prod.mk.injEq .. |>.mp heq
              exact Sigma.ext (show u1 = u2 by omega) (heq_of_eq heq'.2)
            · intro ⟨a, j⟩ h; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
              exact ⟨⟨a + j, j⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, by simp only [Nat.add_sub_cancel]⟩
            · intro ⟨u, j⟩ h; simp only [Finset.mem_sigma, Finset.mem_range] at h
              simp only [F, show r - (u - j) - j = r - u by omega]
          have hR : (∑ a ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (r - a + 1), F a j) =
              ∑ p ∈ (Finset.range (r + 1) ×ˢ Finset.range (r + 1)).filter (fun p => p.1 + p.2 ≤ r), F p.1 p.2 := by
            rw [Finset.sum_sigma']
            refine Finset.sum_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
            · intro ⟨a, j⟩ h; simp only [Finset.mem_sigma, Finset.mem_range] at h
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
            · intro ⟨a1, j1⟩ _ ⟨a2, j2⟩ _ heq; simp only [Prod.mk.injEq] at heq; exact Sigma.ext heq.1 (heq_of_eq heq.2)
            · intro ⟨a, j⟩ h; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
              exact ⟨⟨a, j⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, rfl⟩
            · intro _ _; rfl
          exact hL.trans hR.symm
        -- Surviving positive sum in `hT1`: swap `(u, j)` to `(j, a = u - j)` and apply IH `∑_a g_a ∘ c_{r-j-a} = c_{r-j} ∘ P`!
        have hPos : (∑ u ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (u + 1),
              f1ZProd 1 (m + (N : ℤ)) (b j) (f1ZProd m (N : ℤ) (s7FundAdCoeff b m P (u - j)) (f4FiniteFundCoeff b (r - u))) d q.1 q.2) =
            ∑ j ∈ Finset.range (r + 1), ∑ a ∈ Finset.range (r - j + 1),
              f1ZProd 1 (m + (N : ℤ)) (b j) (f1ZProd m (N : ℤ) (s7FundAdCoeff b m P a) (f4FiniteFundCoeff b (r - j - a))) d q.1 q.2 := by
          let F : ℕ → ℕ → ℂ := fun j a =>
            f1ZProd 1 (m + (N : ℤ)) (b j) (f1ZProd m (N : ℤ) (s7FundAdCoeff b m P a) (f4FiniteFundCoeff b (r - j - a))) d q.1 q.2
          have hL : (∑ u ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (u + 1),
              f1ZProd 1 (m + (N : ℤ)) (b j) (f1ZProd m (N : ℤ) (s7FundAdCoeff b m P (u - j)) (f4FiniteFundCoeff b (r - u))) d q.1 q.2) =
              ∑ p ∈ (Finset.range (r + 1) ×ˢ Finset.range (r + 1)).filter (fun p => p.1 + p.2 ≤ r), F p.1 p.2 := by
            rw [Finset.sum_sigma']
            refine Finset.sum_bij (fun x _ => (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
            · intro ⟨u, j⟩ h; simp only [Finset.mem_sigma, Finset.mem_range] at h
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
            · intro ⟨u1, j1⟩ h1 ⟨u2, j2⟩ h2 heq
              simp only [Finset.mem_sigma, Finset.mem_range] at h1 h2
              have h1' : u1 < r + 1 ∧ j1 < u1 + 1 := h1
              have h2' : u2 < r + 1 ∧ j2 < u2 + 1 := h2
              have heq' : j1 = j2 ∧ u1 - j1 = u2 - j2 := Prod.mk.injEq .. |>.mp heq
              exact Sigma.ext (show u1 = u2 by omega) (heq_of_eq heq'.1)
            · intro ⟨j, a⟩ h; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
              exact ⟨⟨j + a, j⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, by simp only [Nat.add_sub_cancel_left]⟩
            · intro ⟨u, j⟩ h; simp only [Finset.mem_sigma, Finset.mem_range] at h
              simp only [F, show r - j - (u - j) = r - u by omega]
          have hR : (∑ j ∈ Finset.range (r + 1), ∑ a ∈ Finset.range (r - j + 1), F j a) =
              ∑ p ∈ (Finset.range (r + 1) ×ˢ Finset.range (r + 1)).filter (fun p => p.1 + p.2 ≤ r), F p.1 p.2 := by
            rw [Finset.sum_sigma']
            refine Finset.sum_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
            · intro ⟨j, a⟩ h; simp only [Finset.mem_sigma, Finset.mem_range] at h
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
            · intro ⟨j1, a1⟩ _ ⟨j2, a2⟩ _ heq; simp only [Prod.mk.injEq] at heq; exact Sigma.ext heq.1 (heq_of_eq heq.2)
            · intro ⟨j, a⟩ h; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
              exact ⟨⟨j, a⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, rfl⟩
            · intro _ _; rfl
          exact hL.trans hR.symm
        rw [hsplit, hT1, hT2, hCancel, sub_add_cancel, hPos]
        -- Now evaluate RHS `(r + 1) * (c_{r+1} ∘ P) = ∑_{j=0}^r (b_j ∘ c_{r-j}) ∘ P = ∑_{j=0}^r b_j ∘ (c_{r-j} ∘ P)`:
        have hRHS_exp : (((r + 1 : ℕ) : ℂ)) * f1ZProd (N : ℤ) m (f4FiniteFundCoeff b (r + 1)) P d q.1 q.2 =
            ∑ j ∈ Finset.range (r + 1),
              f1ZProd 1 (m + (N : ℤ)) (b j) (f1ZProd (N : ℤ) m (f4FiniteFundCoeff b (r - j)) P) d q.1 q.2 := by
          have hEq_cr : f1ZEqOn U (f1ZSmul ((r + 1 : ℕ) : ℂ) (f4FiniteFundCoeff b (r + 1)))
              (fun e y p => ∑ j ∈ Finset.range (r + 1), f1ZProd 1 ((r - j : ℕ) : ℤ) (b j) (f4FiniteFundCoeff b (r - j)) e y p) :=
            fun e z _ => by
              rw [s7FundCoeff_succ]; unfold f1ZSmul; dsimp only
              rw [← mul_assoc, mul_inv_cancel₀ hr0, one_mul]
          have hSumC : ∀ j ∈ Finset.range (r + 1), f1ZIsAnalytic (N : ℤ) U
              (f1ZProd 1 ((r - j : ℕ) : ℤ) (b j) (f4FiniteFundCoeff b (r - j))) := fun j hj => by
            have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            exact hZA.2.2.1 U (1 + ((r - j : ℕ) : ℤ)) (N : ℤ) (by omega) _
              (hZA.2.2.2.2.2.2.2.1 U 1 _ _ _ (hb j) (hcA (r - j)))
          change f1ZSmul ((r + 1 : ℕ) : ℂ) (f1ZProd (N : ℤ) m (f4FiniteFundCoeff b (r + 1)) P) d q.1 q.2 = _
          rw [← hZP.2.2.2.2.2.2.2.1 (N : ℤ) m U hU _ _ _
              (fun l => ((hZA.2.2.1 U ((r + 1 : ℕ) : ℤ) (N : ℤ) (by omega) _ (hcA (r + 1))).2.2.2.1 l).1) d q hq,
            hZP.1 U hU (N : ℤ) m _ _ _ _ hEq_cr (fun _ _ _ => rfl) d q hq,
            hZP.2.2.2.2.2.2.2.2.2.1 ℕ (Finset.range (r + 1)) (N : ℤ) m U hU hUc _ _ hSumC d q hq]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hProdA := hZA.2.2.2.2.2.2.2.1 U 1 ((r - j : ℕ) : ℤ) (b j) (f4FiniteFundCoeff b (r - j)) (hb j) (hcA (r - j))
          rw [(h1b U (1 + ((r - j : ℕ) : ℤ)) (N : ℤ) m m _ P (by omega) le_rfl hProdA hP).1 d q hq,
            hZP.2.2.1 U 1 ((r - j : ℕ) : ℤ) m (b j) (f4FiniteFundCoeff b (r - j)) P (hb j) (hcA (r - j)) hP d q hq]
          have hInner : f1ZEqOn U (f1ZProd ((r - j : ℕ) : ℤ) m (f4FiniteFundCoeff b (r - j)) P)
              (f1ZProd (N : ℤ) m (f4FiniteFundCoeff b (r - j)) P) := fun e z hz =>
            ((h1b U ((r - j : ℕ) : ℤ) (N : ℤ) m m _ P (by omega) le_rfl (hcA (r - j)) hP).1 e z hz).symm
          rw [← (h1b U 1 1 (((r - j : ℕ) : ℤ) + m) (m + (N : ℤ)) (b j) _ le_rfl (by omega) (hb j)
              (hZA.2.2.2.2.2.2.2.1 U _ m _ P (hcA (r - j)) hP)).1 d q hq,
            hZP.1 U hU 1 (m + (N : ℤ)) _ _ _ _ (fun _ _ _ => rfl) hInner d q hq]
        rw [hRHS_exp]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hTermA : ∀ a ∈ Finset.range (r - j + 1), f1ZIsAnalytic (m + (N : ℤ)) U
            (f1ZProd m (N : ℤ) (s7FundAdCoeff b m P a) (f4FiniteFundCoeff b (r - j - a))) := fun a ha => by
          have ha' : a ≤ r - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          exact hZA.2.2.2.2.2.2.2.1 U m (N : ℤ) _ _ (hgA a) (hZA.2.2.1 U _ (N : ℤ) (by omega) _ (hcA (r - j - a)))
        change (fun d y p => ∑ a ∈ Finset.range (r - j + 1),
          f1ZProd 1 (m + (N : ℤ)) (b j) (f1ZProd m (N : ℤ) (s7FundAdCoeff b m P a) (f4FiniteFundCoeff b (r - j - a))) d y p) d q.1 q.2 = _
        rw [← hZP.2.2.2.2.2.2.2.2.2.2.1 ℕ (Finset.range (r - j + 1)) 1 (m + (N : ℤ)) U hU hUc (b j) _ hTermA d q hq]
        -- By IH at `r - j < r + 1`, `∑_{a=0}^{r-j} g_a ∘ c_{r-j-a} = c_{r-j} ∘ P`:
        have hIH_eq : f1ZEqOn U (fun e y p => ∑ a ∈ Finset.range (r - j + 1),
              f1ZProd m (N : ℤ) (s7FundAdCoeff b m P a) (f4FiniteFundCoeff b (r - j - a)) e y p)
            (f1ZProd (N : ℤ) m (f4FiniteFundCoeff b (r - j)) P) := by
          have h1 := ih (r - j) (by omega) (by omega)
          intro e z hz
          have hL1 : f1JetCoeff N (r - j) (f1JetProd N m (N : ℤ) G U1) e z.1 z.2 =
              ∑ a ∈ Finset.range (r - j + 1), f1ZProd m (N : ℤ) (s7FundAdCoeff b m P a) (f4FiniteFundCoeff b (r - j - a)) e z.1 z.2 := by
            unfold f1JetProd; rw [s7JetCoeff_ofCoeffs N (r - j) (by omega)]
            refine Finset.sum_congr rfl fun a ha => ?_
            have ha' : a ≤ r - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            exact hZP.1 U hU m (N : ℤ) _ _ _ _ (fun e' z' _ => by unfold G; rw [s7JetCoeff_ofCoeffs N a (by omega)])
              (hU1_c (r - j - a) (by omega)) e z hz
          have hR1 : f1JetCoeff N (r - j) (f1JetProd N (N : ℤ) m U1 P_const) e z.1 z.2 =
              f1ZProd (N : ℤ) m (f4FiniteFundCoeff b (r - j)) P e z.1 z.2 := by
            unfold f1JetProd; rw [s7JetCoeff_ofCoeffs N (r - j) (by omega), Finset.sum_eq_single (r - j)]
            · rw [Nat.sub_self]
              exact hZP.1 U hU (N : ℤ) m _ _ _ _ (hU1_c (r - j) (by omega))
                (fun e' z' _ => by unfold P_const; rw [s7JetCoeff_ofCoeffs N 0 (Nat.zero_le N), ite_eq_left rfl]) e z hz
            · intro a ha hne
              have hne0 : r - j - a ≠ 0 := by have := Finset.mem_range.mp ha; omega
              have h0 : f1ZEqOn U (f1JetCoeff N (r - j - a) P_const) f1ZZero := fun e' z' _ => by
                unfold P_const; rw [s7JetCoeff_ofCoeffs N (r - j - a) (by omega), ite_eq_right hne0]
              rw [hZP.1 U hU (N : ℤ) m _ _ _ f1ZZero (fun _ _ _ => rfl) h0 e z hz]
              unfold f1ZProd f1OfDrop
              by_cases hde : e ≤ (N : ℤ) + m
              · rw [ite_eq_left hde]; unfold f1DropProd f1MultiSum
                refine Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun s' _ =>
                  Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
                dsimp only; have hz0 : f1Piece (f1ToDrop m f1ZZero) s' = fun _ => 0 := rfl
                rw [hz0, s7IterY_zero _ isOpen_univ (z.1, z.2) trivial, mul_zero]
              · rw [ite_eq_right hde]
            · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self (r - j))) hnot
          dsimp only; rw [← hL1, h1 e z hz, hR1]
        exact hZP.1 U hU 1 (m + (N : ℤ)) _ _ _ _ (fun _ _ _ => rfl) hIH_eq d q hq
  -- Step 2: Multiply `U1 ∘ P_const = G ∘ U1` on the right by `U1^*` (using `U1 ∘ U1^* = 1`):
  have hU1_LU : f1JetEqOn N U (f1JetProd N (N : ℤ) (N : ℤ) (f1JetAdjoint N (N : ℤ) U1) U1) (f1JetOne N) := by
    rw [s7JetEqOn_iff_coeff]
    intro k hk d q hq
    unfold f1JetProd; rw [s7JetCoeff_ofCoeffs N k hk]
    have hsum : (∑ a ∈ Finset.range (k + 1), f1ZProd (N : ℤ) (N : ℤ)
        (f1JetCoeff N a (f1JetAdjoint N (N : ℤ) U1)) (f1JetCoeff N (k - a) U1) d q.1 q.2) =
        ∑ a ∈ Finset.range (k + 1), f1ZProd (N : ℤ) (N : ℤ)
          (f1ZAdjoint (N : ℤ) (f4FiniteFundCoeff b a)) (f4FiniteFundCoeff b (k - a)) d q.1 q.2 := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hAeq : f1ZEqOn U (f1JetCoeff N a (f1JetAdjoint N (N : ℤ) U1)) (f1ZAdjoint (N : ℤ) (f4FiniteFundCoeff b a)) := by
        intro e z hz; unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs N a (by omega)]
        exact hZP.2.1 U hU hUc (N : ℤ) _ _ (hU1_c a (by omega)) e z hz
      exact hZP.1 U hU (N : ℤ) (N : ℤ) _ _ _ _ hAeq (hU1_c (k - a) (by omega)) d q hq
    have hLU_pt := s7FundCoeff_left_unitary hF1 hU hUc hb hbskew N k hk d q hq
    dsimp only at hLU_pt
    rw [hsum, hLU_pt, s7JetCoeff_one N k hk]
    split_ifs <;> rfl
  have hU1_RU := s7Jet_right_inv_of_left_inv hF1 hBCH hU hUc
    (hBCH.1.2.2.2.2.2.2.2.2.1 N (N : ℤ) U U1 hU1_A) hU1_A (by simpa only [s7FundCoeff_zero] using hU1_c 0 (Nat.zero_le N)) hU1_LU
  have hAdjA := hBCH.1.2.2.2.2.2.2.2.2.1 N (N : ℤ) U U1 hU1_A
  intro d q hq
  unfold f1JetAd
  rw [hBCH.1.1 N U hU ((N : ℤ) + m) (N : ℤ) _ (f1JetProd N m (N : ℤ) G U1) _ _
      (fun e z hz => (hGU_eq_UP e z hz).symm) (fun _ _ _ => rfl) d q hq,
    hBCH.1.2.1 N U hU (m + (N : ℤ)) ((N : ℤ) + m) (N : ℤ) (N : ℤ) (by omega) le_rfl _ _
      (hBCH.1.2.2.2.2.2.2.2.1 N m (N : ℤ) U hU hUc G U1 hG_A hU1_A) hAdjA d q hq,
    hBCH.1.2.2.1 N U hU hUc m (N : ℤ) (N : ℤ) G U1 (f1JetAdjoint N (N : ℤ) U1) hG_A hU1_A hAdjA d q hq,
    hBCH.1.1 N U hU m ((N : ℤ) + (N : ℤ)) G G _ (f1JetOne N) (fun _ _ _ => rfl) hU1_RU d q hq,
    hBCH.1.2.1 N U hU m m 0 ((N : ℤ) + (N : ℤ)) le_rfl (by omega) G (f1JetOne N)
      hG_A (hBCH.1.2.2.2.2.2.2.2.2.2.1 N U hU hUc) d q hq,
    hBCH.1.2.2.2.2.1 N U hU hUc m G hG_A d q hq]

/-- If `Δ ∈ F_M(U)` (`1 ≤ M`) satisfies `[Δ, y_s] ∈ F_0(U)` for all `s : Fin 3`, then `Δ ∈ F_1(U)`
by downward induction on degree via `{σ_d Δ, y_s} = ∂_{p_s}(σ_d Δ) = 0` and Euler's identity! -/
private theorem s7Order_le_one_of_comm_y (hF1 : T_f_1_local_model_v1) {U : Set F1PhasePt}
    {M : ℤ} (hM1 : 1 ≤ M) {Δ : F1ZSym} (hΔ : f1ZIsAnalytic M U Δ)
    (hcomm : ∀ s : Fin 3, f1InFiltration 0 U (f1ZComm M 0 Δ (f1ZCoordY s))) :
    f1InFiltration 1 U Δ := by
  have hU : IsOpen U := hΔ.2.1
  have hUc : f1IsConic U := hΔ.2.2.1
  have h1b := hF1.2.1
  have h5 := hF1.2.2.2.2.2.2.2.2.2.1
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hYs_ana : ∀ s : Fin 3, f1ZIsAnalytic 0 U (f1ZCoordY s) := fun s => by
    refine ⟨fun d hd q _ => by unfold f1ZCoordY f1OfDrop; rw [ite_eq_right (by omega)],
      hU, hUc, fun r => ⟨fun q _ => by
        unfold f1Piece f1ToDrop f1ZCoordY f1OfDrop f1DropQ0
        have hEq : (fun z : F1PhasePt => if 0 - (r : ℤ) ≤ 0 then if (0 - (0 - (r : ℤ))).toNat = 0 then z.1 s else 0 else 0) =
            fun z => if r = 0 then z.1 s else 0 := by
          ext z; rw [ite_eq_left (by omega : 0 - (r : ℤ) ≤ 0), show (0 - (0 - (r : ℤ))).toNat = r by omega]
        rw [hEq]
        by_cases hr : r = 0
        · simp only [hr, ↓reduceIte]
          exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) s).comp
            (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
        · simp only [hr, ↓reduceIte]; exact analyticAt_const,
      fun q _ c hc => by
        unfold f1Piece f1ToDrop f1ZCoordY f1OfDrop f1DropQ0
        rw [ite_eq_left (by omega : 0 - (r : ℤ) ≤ 0), show (0 - (0 - (r : ℤ))).toNat = r by omega]
        cases r <;> simp⟩,
      fun K hK _ => by
        by_cases hne : K.Nonempty
        · have hc : ContinuousOn (fun q : F1PhasePt => ‖q.1 s‖) K :=
            (((continuous_apply s).comp continuous_fst).norm).continuousOn
          obtain ⟨q0, _, hq0⟩ := hK.exists_isMaxOn hne hc
          refine ⟨‖q0.1 s‖, 1, norm_nonneg _, one_pos, fun r q hq => ?_⟩
          unfold f1ToDrop f1ZCoordY f1OfDrop f1DropQ0
          rw [ite_eq_left (by omega : 0 - (r : ℤ) ≤ 0), show (0 - (0 - (r : ℤ))).toNat = r by omega]
          cases r with
          | zero => simpa using isMaxOn_iff.mp hq0 q hq
          | succ r => simp only [Nat.succ_ne_zero, ↓reduceIte, norm_zero]; positivity
        · refine ⟨0, 1, le_rfl, one_pos, fun r q hq => absurd ⟨q, hq⟩ hne⟩⟩
  have hDown : ∀ k : ℕ, (1 : ℤ) ≤ M - (k : ℤ) → f1InFiltration (M - (k : ℤ)) U Δ := by
    intro k
    induction k with
    | zero => intro _; simpa using hΔ.1
    | succ k ih =>
      intro hk1
      set d : ℤ := M - (k : ℤ)
      have hd2 : 2 ≤ d := by omega
      have hFil_d : f1InFiltration d U Δ := ih (by omega)
      have hΔ_d : f1ZIsAnalytic d U Δ := s7ZIsAnalytic_of_filtration (by omega : d ≤ M) hΔ hFil_d
      intro e he q hq
      by_cases hed : e = d
      · subst hed
        have hDP0 : ∀ s : Fin 3, f1DP s (f1Principal d Δ) q = 0 := by
          intro s
          have hComm_eq : f1ZComm M 0 Δ (f1ZCoordY s) (d - 1) q.1 q.2 =
              f1ZComm d 0 Δ (f1ZCoordY s) (d - 1) q.1 q.2 := by
            unfold f1ZComm f1ZSub
            rw [(h1b U d M 0 0 Δ (f1ZCoordY s) (by omega) le_rfl hΔ_d (hYs_ana s)).1 (d - 1) q hq,
              (h1b U 0 0 d M (f1ZCoordY s) Δ le_rfl (by omega) (hYs_ana s) hΔ_d).1 (d - 1) q hq]
          have hZero : f1ZComm d 0 Δ (f1ZCoordY s) (d - 1) q.1 q.2 = 0 := by
            rw [← hComm_eq]; exact hcomm s (d - 1) (by omega) q hq
          have hPoiss := (h5.2.2.1 U d 0 Δ (f1ZCoordY s)).2 q hq
          simp only [add_zero, f1Principal] at hPoiss
          rw [hPoiss] at hZero
          have hPr_y : f1Principal 0 (f1ZCoordY s) = fun w => w.1 s := by
            ext w; unfold f1Principal f1ZCoordY f1OfDrop f1DropQ0; simp
          rw [hPr_y] at hZero
          -- `f1Poisson f (fun w => w.1 s) q = f1DP s f q`:
          have hDP_y : ∀ i : Fin 3, f1DP i (fun w : F1PhasePt => w.1 s) q = 0 := fun i => by
            let L : F1PhasePt →L[ℂ] ℂ := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) s).comp
              (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
            change fderiv ℂ (fun w => L w) q (0, Pi.single i 1) = 0; rw [L.fderiv]; simp [L]
          have hDY_y : ∀ i : Fin 3, f1DY i (fun w : F1PhasePt => w.1 s) q = if i = s then 1 else 0 := fun i => by
            let L : F1PhasePt →L[ℂ] ℂ := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) s).comp
              (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
            change fderiv ℂ (fun w => L w) q (Pi.single i 1, 0) = _; rw [L.fderiv]
            by_cases his : i = s <;> simp [L, his]
          have hPeq : f1Poisson (f1Principal d Δ) (fun w => w.1 s) q = f1DP s (f1Principal d Δ) q := by
            unfold f1Poisson
            simp only [hDP_y, hDY_y, mul_zero, sub_zero, mul_ite, mul_one]
            rw [Finset.sum_ite_eq' Finset.univ s, ite_eq_left (Finset.mem_univ s)]
          rw [hPeq] at hZero; exact hZero
        have hPrEq : f1Piece (f1ToDrop d Δ) 0 = f1Principal d Δ := by
          ext w; simp [f1Piece, f1ToDrop, f1Principal]
        have hH0 : f1IsHomog d U (f1Piece (f1ToDrop d Δ) 0) := by
          simpa only [Nat.cast_zero, sub_zero] using (hΔ_d.2.2.2.1 0).2
        have hEuler := h5.2.2.2.1 d U hUc (f1Principal d Δ)
          (hPrEq ▸ (hΔ_d.2.2.2.1 0).1)
          (hPrEq ▸ hH0) q hq
        simp only [hDP0, mul_zero, Finset.sum_const_zero] at hEuler
        have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
        exact (mul_eq_zero.mp hEuler.symm).resolve_left hd0
      · exact hFil_d e (by omega) q hq
  simpa only [show M - (((M - 1).toNat : ℕ) : ℤ) = 1 by omega] using hDown (M - 1).toNat (by omega)

/-- Existence of a skew finite Magnus logarithm `X_N ∈ ε F_1 ⊗ A_N` with `f1JetExp N X_N = f4FiniteFundUnit N b`. -/
private theorem s7FundUnit_magnus_log (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1)
    {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {b : ℕ → F1ZSym} (hb : ∀ k, f1ZIsAnalytic 1 U (b k))
    (hbskew : ∀ k, f1ZEqOn U (f1ZAdjoint 1 (b k)) (f1ZSmul (-1) (b k))) :
    ∀ N : ℕ, ∃ X_N : F1JetSym N,
      (∀ r ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N r X_N)) ∧
      f1JetInIdeal N U X_N ∧
      f1JetEqOn N U (f1JetAdjoint N 1 X_N) (f1JetNeg N X_N) ∧
      f1JetEqOn N U (f1JetExp N X_N) (f4FiniteFundUnit N b) := by
  have h1b := hF1.2.1
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hZP := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hcA := s7FundCoeff_analytic hF1 hU hUc hb
  intro N
  induction N with
  | zero =>
    refine ⟨fun _ _ _ => 0, fun r hr => ?_, fun d q _ => by unfold f1JetCoeff; simp,
      fun d q _ => ?_, ?_⟩
    · have h0 : f1JetCoeff 0 r (fun _ _ _ => 0) = f1ZZero := by ext e y p; unfold f1JetCoeff f1ZZero; simp
      rw [h0]; exact hZA.1 U hU hUc 1
    · rw [show f1JetNeg 0 (fun _ _ _ => 0) d q.1 q.2 = 0 by simp [f1JetNeg], s7JetCoeff_zero_iff]
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      change f1JetCoeff 0 0 (f1JetAdjoint 0 1 (fun _ _ _ => 0)) d q.1 q.2 = 0
      unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs 0 0 le_rfl]
      unfold f1ZAdjoint f1OfDrop
      by_cases hd : d ≤ 1
      · rw [ite_eq_left hd]; unfold f1DropAdjoint f1MultiSum
        refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
        dsimp only
        have hz : f1NegMom (f1Piece (f1ToDrop 1 (f1JetCoeff 0 0 (fun _ _ _ => 0))) r) = fun _ => 0 := by
          ext w; unfold f1NegMom f1Piece f1ToDrop f1JetCoeff; simp
        rw [hz, show f1IterY ![a0, a1, (1 - d).toNat - r - a0 - a1] (fun _ => (0 : ℂ)) = fun _ => 0 from
            funext fun w => s7IterY_zero _ isOpen_univ w trivial,
          s7IterP_zero _ isOpen_univ (q.1, q.2) trivial, mul_zero]
      · rw [ite_eq_right hd]
    · rw [s7JetEqOn_iff_coeff]; intro k hk d q hq
      have hk0 : k = 0 := by omega
      subst hk0
      unfold f1JetExp f4FiniteFundUnit f4FiniteFundUnitAt
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
        f1JetPow, f1JetOne]
      rw [s7JetCoeff_ofCoeffs 0 0 le_rfl, s7JetCoeff_ofCoeffs 0 0 le_rfl]
      simp [f1ZSmul, f4FiniteFundCoeff]
  | succ N ih =>
    obtain ⟨X_N, hXA, hXid, hXskew, hXexp⟩ := ih
    -- Lift `X_N` to `X_lift` in `A_{N+1}` with `0` at `ε^{N+1}`:
    let X_lift : F1JetSym (N + 1) :=
      f1JetOfCoeffs (N + 1) fun k => if k ≤ N then f1JetCoeff N k X_N else f1ZZero
    have hXl_A : ∀ r ≤ N + 1, f1ZIsAnalytic 1 U (f1JetCoeff (N + 1) r X_lift) := fun r hr => by
      have hEq : f1JetCoeff (N + 1) r X_lift = if r ≤ N then f1JetCoeff N r X_N else f1ZZero := by
        ext e y p; unfold X_lift; rw [s7JetCoeff_ofCoeffs (N + 1) r hr]
      rw [hEq]; split_ifs with h
      · exact hXA r h
      · exact hZA.1 U hU hUc 1
    have hXl_id : f1JetInIdeal (N + 1) U X_lift := fun d q hq => by
      unfold X_lift; rw [s7JetCoeff_ofCoeffs (N + 1) 0 (Nat.zero_le _), ite_eq_left (Nat.zero_le N)]
      exact hXid d q hq
    have hXl_neg_A : ∀ r ≤ N + 1, f1ZIsAnalytic 1 U (f1JetCoeff (N + 1) r (f1JetNeg (N + 1) X_lift)) := fun r hr => by
      have hEq : f1JetCoeff (N + 1) r (f1JetNeg (N + 1) X_lift) = f1ZSmul (-1) (f1JetCoeff (N + 1) r X_lift) := by
        ext e y p; rw [s7JetCoeff_neg]; unfold f1ZSmul; ring
      rw [hEq]; exact hZA.2.2.2.2.1 U 1 (-1) _ (hXl_A r hr)
    have hXl_neg_id : f1JetInIdeal (N + 1) U (f1JetNeg (N + 1) X_lift) := fun d q hq => by
      rw [s7JetCoeff_neg, hXl_id d q hq, neg_zero]
    have hXl_skew : f1JetEqOn (N + 1) U (f1JetAdjoint (N + 1) 1 X_lift) (f1JetNeg (N + 1) X_lift) := by
      rw [s7JetEqOn_iff_coeff]; intro k hk d q hq
      unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs (N + 1) k hk, s7JetCoeff_neg]
      have hEq : f1JetCoeff (N + 1) k X_lift = if k ≤ N then f1JetCoeff N k X_N else f1ZZero := by
        ext e y p; unfold X_lift; rw [s7JetCoeff_ofCoeffs (N + 1) k hk]
      rw [hEq]; split_ifs with h
      · have h1 := (s7JetEqOn_iff_coeff N U _ _).mp hXskew k h d q hq
        unfold f1JetAdjoint at h1; rw [s7JetCoeff_ofCoeffs N k h, s7JetCoeff_neg] at h1; exact h1
      · unfold f1ZAdjoint f1OfDrop f1ZZero; simp only [neg_zero]
        by_cases hd : d ≤ 1
        · rw [ite_eq_left hd]; unfold f1DropAdjoint f1MultiSum
          refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
          dsimp only; have hz : f1NegMom (f1Piece (f1ToDrop 1 (fun _ _ _ => 0)) r) = fun _ => 0 := rfl
          rw [hz, show f1IterY ![a0, a1, (1 - d).toNat - r - a0 - a1] (fun _ => (0 : ℂ)) = fun _ => 0 from
              funext fun w => s7IterY_zero _ isOpen_univ w trivial,
            s7IterP_zero _ isOpen_univ (q.1, q.2) trivial, mul_zero]
        · rw [ite_eq_right hd]
    have hXl_trunc : f1JetEqOn N U (f1JetTrunc N X_lift) X_N := by
      rw [s7JetEqOn_iff_coeff]; intro k hk d q _
      rw [s7JetCoeff_trunc N k hk]; unfold X_lift
      rw [s7JetCoeff_ofCoeffs (N + 1) k (by omega), ite_eq_left hk]
    let U_N1 : F1JetSym (N + 1) := f4FiniteFundUnit (N + 1) b
    have hU_c : ∀ r ≤ N + 1, f1ZEqOn U (f1JetCoeff (N + 1) r U_N1) (f4FiniteFundCoeff b r) := fun r hr d q _ => by
      unfold U_N1 f4FiniteFundUnit f4FiniteFundUnitAt; rw [s7JetCoeff_ofCoeffs (N + 1) r hr]
      unfold f1ZSmul; rw [one_pow, one_mul]
    have hU_A : ∀ r ≤ N + 1, f1ZIsAnalytic ((N + 1 : ℕ) : ℤ) U (f1JetCoeff (N + 1) r U_N1) := fun r hr =>
      hZA.2.2.2.2.2.2.2.2.2.1 U ((N + 1 : ℕ) : ℤ) _ _
        (hZA.2.2.1 U (r : ℤ) ((N + 1 : ℕ) : ℤ) (by omega) _ (hcA r)) (fun d q hq => (hU_c r hr d q hq).symm)
    have hU_trunc : f1JetEqOn N U (f1JetTrunc N U_N1) (f4FiniteFundUnit N b) := by
      rw [s7JetEqOn_iff_coeff]; intro k hk d q hq
      rw [s7JetCoeff_trunc N k hk, hU_c k (by omega) d q hq]
      unfold f4FiniteFundUnit f4FiniteFundUnitAt; rw [s7JetCoeff_ofCoeffs N k hk]; unfold f1ZSmul; rw [one_pow, one_mul]
    -- Form `Q := U_{N+1} ∘ exp(-X_lift)`:
    let Eneg : F1JetSym (N + 1) := f1JetExp (N + 1) (f1JetNeg (N + 1) X_lift)
    let Epos : F1JetSym (N + 1) := f1JetExp (N + 1) X_lift
    have hEpos_A := hBCH.2.1.2.2.1 (N + 1) U hU hUc X_lift hXl_A hXl_id
    have hEneg_A := hBCH.2.1.2.2.1 (N + 1) U hU hUc (f1JetNeg (N + 1) X_lift) hXl_neg_A hXl_neg_id
    let Q : F1JetSym (N + 1) := f1JetProd (N + 1) ((N + 1 : ℕ) : ℤ) ((N + 1 : ℕ) : ℤ) U_N1 Eneg
    have hQ_A : ∀ r ≤ N + 1, f1ZIsAnalytic (((N + 1 : ℕ) : ℤ) + ((N + 1 : ℕ) : ℤ)) U (f1JetCoeff (N + 1) r Q) :=
      hBCH.1.2.2.2.2.2.2.2.1 (N + 1) _ _ U hU hUc U_N1 Eneg hU_A hEneg_A
    -- Truncation of `Q` to `A_N` equals `1`:
    have hQ_trunc : f1JetEqOn N U (f1JetTrunc N Q) (f1JetOne N) := by
      have h1 : f1JetTrunc N Q = f1JetProd N ((N + 1 : ℕ) : ℤ) ((N + 1 : ℕ) : ℤ) (f1JetTrunc N U_N1) (f1JetTrunc N Eneg) :=
        hBCH.2.2.2.2.2.2.1 N _ _ U_N1 Eneg
      have h2 : f1JetEqOn N U (f1JetTrunc N Eneg) (f1JetExp N (f1JetNeg N X_N)) := by
        intro d q hq
        rw [hBCH.2.2.2.2.2.2.2 N U hU hUc _ hXl_neg_A hXl_neg_id d q hq,
          hBCH.2.2.2.2.1 N X_lift]
        have hneg_eq : f1JetEqOn N U (f1JetNeg N (f1JetTrunc N X_lift)) (f1JetNeg N X_N) := fun e z hz => by
          unfold f1JetNeg; rw [hXl_trunc e z hz]
        -- `f1JetExp` congruence on `U`:
        have hPow_eq : ∀ j : ℕ, f1JetEqOn N U (f1JetPow N 1 (f1JetNeg N (f1JetTrunc N X_lift)) j)
            (f1JetPow N 1 (f1JetNeg N X_N) j) := by
          intro j; induction j with
          | zero => intro _ _ _; rfl
          | succ j ihj => exact hBCH.1.1 N U hU 1 (j * 1) _ _ _ _ hneg_eq ihj
        unfold f1JetExp
        refine Finset.sum_congr rfl fun j _ => ?_; rw [hPow_eq j d q hq]
      have hXN_neg_A : ∀ r ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N r (f1JetNeg N X_N)) := fun r hr => by
        have hEq : f1JetCoeff N r (f1JetNeg N X_N) = f1ZSmul (-1) (f1JetCoeff N r X_N) := by
          ext e y p; rw [s7JetCoeff_neg]; unfold f1ZSmul; ring
        rw [hEq]; exact hZA.2.2.2.2.1 U 1 (-1) _ (hXA r hr)
      have hXN_neg_id : f1JetInIdeal N U (f1JetNeg N X_N) := fun d q hq => by rw [s7JetCoeff_neg, hXid d q hq, neg_zero]
      intro d q hq
      rw [h1, hBCH.1.1 N U hU _ _ _ (f1JetExp N X_N) _ (f1JetExp N (f1JetNeg N X_N))
          (fun e z hz => (hU_trunc e z hz).trans (hXexp e z hz).symm) h2 d q hq,
        hBCH.1.2.1 N U hU (N : ℤ) ((N + 1 : ℕ) : ℤ) (N : ℤ) ((N + 1 : ℕ) : ℤ) (by omega) (by omega)
          (f1JetExp N X_N) (f1JetExp N (f1JetNeg N X_N))
          (hBCH.2.1.2.2.1 N U hU hUc X_N hXA hXid) (hBCH.2.1.2.2.1 N U hU hUc _ hXN_neg_A hXN_neg_id) d q hq,
        hBCH.2.1.2.2.2.1 N U hU hUc X_N hXA hXid d q hq]
    -- So `Q_0 = 1`, `Q_k = 0` for `1 ≤ k ≤ N`, and `Δ := Q_{N+1}`!
    let Δ : F1ZSym := f1JetCoeff (N + 1) (N + 1) Q
    have hQ_coeff : ∀ k ≤ N, f1ZEqOn U (f1JetCoeff (N + 1) k Q) (if k = 0 then f1ZOne else f1ZZero) := fun k hk d q hq => by
      rw [← s7JetCoeff_trunc N k hk Q, (s7JetEqOn_iff_coeff N U _ _).mp hQ_trunc k hk d q hq, s7JetCoeff_one N k hk]
      split_ifs <;> rfl
    -- Unitarity of `U_N1` and `Eneg` gives `Q^* ∘ Q = 1` and `Q ∘ Q^* = 1`, and `Ad(Q)(y_s) ∈ F_0 ⊗ A_{N+1}`!
    have hU_LU : f1JetEqOn (N + 1) U (f1JetProd (N + 1) ((N + 1 : ℕ) : ℤ) ((N + 1 : ℕ) : ℤ) (f1JetAdjoint (N + 1) ((N + 1 : ℕ) : ℤ) U_N1) U_N1) (f1JetOne (N + 1)) := by
      rw [s7JetEqOn_iff_coeff]; intro k hk d q hq
      unfold f1JetProd; rw [s7JetCoeff_ofCoeffs (N + 1) k hk]
      have hsum : (∑ a ∈ Finset.range (k + 1), f1ZProd ((N + 1 : ℕ) : ℤ) ((N + 1 : ℕ) : ℤ)
          (f1JetCoeff (N + 1) a (f1JetAdjoint (N + 1) ((N + 1 : ℕ) : ℤ) U_N1)) (f1JetCoeff (N + 1) (k - a) U_N1) d q.1 q.2) =
          ∑ a ∈ Finset.range (k + 1), f1ZProd ((N + 1 : ℕ) : ℤ) ((N + 1 : ℕ) : ℤ)
            (f1ZAdjoint ((N + 1 : ℕ) : ℤ) (f4FiniteFundCoeff b a)) (f4FiniteFundCoeff b (k - a)) d q.1 q.2 := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hAeq : f1ZEqOn U (f1JetCoeff (N + 1) a (f1JetAdjoint (N + 1) ((N + 1 : ℕ) : ℤ) U_N1))
            (f1ZAdjoint ((N + 1 : ℕ) : ℤ) (f4FiniteFundCoeff b a)) := fun e z hz => by
          unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs (N + 1) a (by omega)]
          exact hZP.2.1 U hU hUc _ _ _ (hU_c a (by omega)) e z hz
        exact hZP.1 U hU _ _ _ _ _ _ hAeq (hU_c (k - a) (by omega)) d q hq
      have hLU_pt := s7FundCoeff_left_unitary hF1 hU hUc hb hbskew (N + 1) k hk d q hq
      dsimp only at hLU_pt
      rw [hsum, hLU_pt, s7JetCoeff_one (N + 1) k hk]
      split_ifs <;> rfl
    have hU_RU := s7Jet_right_inv_of_left_inv hF1 hBCH hU hUc
      (hBCH.1.2.2.2.2.2.2.2.2.1 (N + 1) _ U U_N1 hU_A) hU_A (by simpa only [s7FundCoeff_zero] using hU_c 0 (Nat.zero_le _)) hU_LU
    have hEpos_adj : f1JetEqOn (N + 1) U (f1JetAdjoint (N + 1) ((N + 1 : ℕ) : ℤ) Epos) Eneg := by
      intro d q hq
      rw [hBCH.2.1.2.2.2.2.2 (N + 1) U hU hUc X_lift hXl_A hXl_id d q hq]
      have hPow_eq : ∀ j : ℕ, f1JetEqOn (N + 1) U (f1JetPow (N + 1) 1 (f1JetAdjoint (N + 1) 1 X_lift) j)
          (f1JetPow (N + 1) 1 (f1JetNeg (N + 1) X_lift) j) := by
        intro j; induction j with
        | zero => intro _ _ _; rfl
        | succ j ihj => exact hBCH.1.1 (N + 1) U hU 1 (j * 1) _ _ _ _ hXl_skew ihj
      unfold Eneg f1JetExp; refine Finset.sum_congr rfl fun j _ => ?_; rw [hPow_eq j d q hq]
    have hEneg_adj : f1JetEqOn (N + 1) U (f1JetAdjoint (N + 1) ((N + 1 : ℕ) : ℤ) Eneg) Epos := by
      intro d q hq
      rw [hBCH.2.1.2.2.2.2.2 (N + 1) U hU hUc (f1JetNeg (N + 1) X_lift) hXl_neg_A hXl_neg_id d q hq]
      have hSkewNeg : f1JetEqOn (N + 1) U (f1JetAdjoint (N + 1) 1 (f1JetNeg (N + 1) X_lift)) X_lift := by
        rw [s7JetEqOn_iff_coeff]; intro k hk e z hz
        unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs (N + 1) k hk]
        have hEq1 : f1ZEqOn U (f1JetCoeff (N + 1) k (f1JetNeg (N + 1) X_lift)) (f1ZSmul (-1) (f1JetCoeff (N + 1) k X_lift)) :=
          fun e' z' _ => by rw [s7JetCoeff_neg]; unfold f1ZSmul; ring
        rw [hZP.2.1 U hU hUc 1 _ _ hEq1 e z hz,
          hZP.2.2.2.2.2.2.2.2.2.2.2.2.2 1 U hU hUc (-1) _ (fun l => ((hXl_A k hk).2.2.2.1 l).1) e z hz]
        have hsk := (s7JetEqOn_iff_coeff (N + 1) U _ _).mp hXl_skew k hk e z hz
        unfold f1JetAdjoint at hsk; rw [s7JetCoeff_ofCoeffs (N + 1) k hk, s7JetCoeff_neg] at hsk
        unfold f1ZSmul; rw [hsk]; ring
      have hPow_eq : ∀ j : ℕ, f1JetEqOn (N + 1) U (f1JetPow (N + 1) 1 (f1JetAdjoint (N + 1) 1 (f1JetNeg (N + 1) X_lift)) j)
          (f1JetPow (N + 1) 1 X_lift j) := by
        intro j; induction j with
        | zero => intro _ _ _; rfl
        | succ j ihj => exact hBCH.1.1 (N + 1) U hU 1 (j * 1) _ _ _ _ hSkewNeg ihj
      unfold Epos f1JetExp; refine Finset.sum_congr rfl fun j _ => ?_; rw [hPow_eq j d q hq]
    -- Show `Δ^* = -Δ` (at order `M := 2*(N+1)`) from `Q^* ∘ Q = 1` at `ε^{N+1}`!
    set M : ℤ := ((N + 1 : ℕ) : ℤ) + ((N + 1 : ℕ) : ℤ)
    have hQ_adj_eq : f1JetEqOn (N + 1) U (f1JetAdjoint (N + 1) M Q)
        (f1JetProd (N + 1) ((N + 1 : ℕ) : ℤ) ((N + 1 : ℕ) : ℤ) Epos (f1JetAdjoint (N + 1) ((N + 1 : ℕ) : ℤ) U_N1)) := by
      intro d q hq
      rw [hBCH.1.2.2.2.2.2.2.1 (N + 1) U hU hUc _ _ U_N1 Eneg hU_A hEneg_A d q hq,
        hBCH.1.1 (N + 1) U hU _ _ _ Epos _ _ hEneg_adj (fun _ _ _ => rfl) d q hq]
    have hQQ_star : f1JetEqOn (N + 1) U (f1JetProd (N + 1) M M Q (f1JetAdjoint (N + 1) M Q)) (f1JetOne (N + 1)) := by
      have hUadjA := hBCH.1.2.2.2.2.2.2.2.2.1 (N + 1) ((N + 1 : ℕ) : ℤ) U U_N1 hU_A
      intro d q hq
      rw [hBCH.1.1 (N + 1) U hU M M Q Q _ _ (fun _ _ _ => rfl) hQ_adj_eq d q hq,
        hBCH.1.2.2.1 (N + 1) U hU hUc _ _ M U_N1 Eneg _ hU_A hEneg_A
          (hBCH.1.2.2.2.2.2.2.2.1 (N + 1) _ _ U hU hUc Epos _ hEpos_A hUadjA) d q hq]
      dsimp only [M]
      rw [hBCH.1.1 (N + 1) U hU ((N + 1 : ℕ) : ℤ) (((N + 1 : ℕ) : ℤ) + (((N + 1 : ℕ) : ℤ) + ((N + 1 : ℕ) : ℤ)))
            U_N1 U_N1 _ _ (fun _ _ _ => rfl)
            (fun e z hz => (hBCH.1.2.2.1 (N + 1) U hU hUc _ _ _ Eneg Epos _ hEneg_A hEpos_A hUadjA e z hz).symm) d q hq,
        hBCH.1.1 (N + 1) U hU ((N + 1 : ℕ) : ℤ) _ U_N1 U_N1 _
          (f1JetProd (N + 1) M ((N + 1 : ℕ) : ℤ) (f1JetOne (N + 1)) (f1JetAdjoint (N + 1) ((N + 1 : ℕ) : ℤ) U_N1))
          (fun _ _ _ => rfl)
          (hBCH.1.1 (N + 1) U hU M ((N + 1 : ℕ) : ℤ) _ (f1JetOne (N + 1)) _ _
            (hBCH.2.1.2.2.2.2.1 (N + 1) U hU hUc X_lift hXl_A hXl_id) (fun _ _ _ => rfl)) d q hq]
      have h1U : f1JetEqOn (N + 1) U
          (f1JetProd (N + 1) M ((N + 1 : ℕ) : ℤ) (f1JetOne (N + 1)) (f1JetAdjoint (N + 1) ((N + 1 : ℕ) : ℤ) U_N1))
          (f1JetAdjoint (N + 1) ((N + 1 : ℕ) : ℤ) U_N1) := fun e z hz => by
        rw [hBCH.1.2.1 (N + 1) U hU 0 M _ _ (by omega) le_rfl (f1JetOne (N + 1)) _
            (hBCH.1.2.2.2.2.2.2.2.2.2.1 (N + 1) U hU hUc) hUadjA e z hz,
          hBCH.1.2.2.2.1 (N + 1) U hU hUc _ _ hUadjA e z hz]
      rw [hBCH.1.1 (N + 1) U hU _ _ U_N1 U_N1 _ _ (fun _ _ _ => rfl) h1U d q hq,
        hBCH.1.2.1 (N + 1) U hU _ _ ((N + 1 : ℕ) : ℤ) (((N + 1 : ℕ) : ℤ) + M) le_rfl (by omega) U_N1 _ hU_A hUadjA d q hq,
        hU_RU d q hq]
    have hΔ_skew : f1ZEqOn U (f1ZAdjoint M Δ) (f1ZSmul (-1) Δ) := by
      have hcoeff := (s7JetEqOn_iff_coeff (N + 1) U _ _).mp hQQ_star (N + 1) le_rfl
      intro d q hq
      have hc := hcoeff d q hq
      unfold f1JetProd at hc
      rw [s7JetCoeff_ofCoeffs (N + 1) (N + 1) le_rfl, s7JetCoeff_one (N + 1) (N + 1) le_rfl,
        ite_eq_right (Nat.succ_ne_zero N)] at hc
      rw [Finset.sum_range_succ, Finset.sum_range_succ'] at hc
      have hmid : (∑ a ∈ Finset.range N, f1ZProd M M (f1JetCoeff (N + 1) (a + 1) Q)
          (f1JetCoeff (N + 1) (N + 1 - (a + 1)) (f1JetAdjoint (N + 1) M Q)) d q.1 q.2) = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        have haN : a + 1 ≤ N := by have := Finset.mem_range.mp ha; omega
        have h0 : f1ZEqOn U (f1JetCoeff (N + 1) (a + 1) Q) f1ZZero := fun e z hz => by
          rw [hQ_coeff (a + 1) haN e z hz, ite_eq_right (Nat.succ_ne_zero a)]
        rw [hZP.1 U hU M M _ f1ZZero _ _ h0 (fun _ _ _ => rfl) d q hq]
        unfold f1ZProd f1OfDrop
        by_cases hle : d ≤ M + M
        · rw [ite_eq_left hle]; unfold f1DropProd f1MultiSum
          refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
            Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
          dsimp only; have hz : f1Piece (f1ToDrop M f1ZZero) r = fun _ => 0 := rfl
          rw [hz, s7IterP_zero _ isOpen_univ (q.1, q.2) trivial, mul_zero, zero_mul]
        · rw [ite_eq_right hle]
      have h0term : f1ZProd M M (f1JetCoeff (N + 1) 0 Q) (f1JetCoeff (N + 1) (N + 1 - 0) (f1JetAdjoint (N + 1) M Q)) d q.1 q.2 =
          f1ZAdjoint M Δ d q.1 q.2 := by
        rw [Nat.sub_zero, hZP.1 U hU M M _ f1ZOne _ (f1ZAdjoint M Δ)
            (fun e z hz => by rw [hQ_coeff 0 (Nat.zero_le N) e z hz, ite_eq_left rfl])
            (fun e z _ => by unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs (N + 1) (N + 1) le_rfl]) d q hq,
          (h1b U 0 M M M f1ZOne _ (by omega) le_rfl (hZA.2.1 U hU hUc) (hZA.2.2.2.2.2.2.2.2.1 U M Δ (hQ_A (N + 1) le_rfl))).1 d q hq,
          hZP.2.2.2.1 U M _ (hZA.2.2.2.2.2.2.2.2.1 U M Δ (hQ_A (N + 1) le_rfl)) d q hq]
      have hN1term : f1ZProd M M (f1JetCoeff (N + 1) (N + 1) Q) (f1JetCoeff (N + 1) (N + 1 - (N + 1)) (f1JetAdjoint (N + 1) M Q)) d q.1 q.2 =
          Δ d q.1 q.2 := by
        have hAdj0 : f1ZEqOn U (f1JetCoeff (N + 1) 0 (f1JetAdjoint (N + 1) M Q)) f1ZOne := fun e z hz => by
          unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs (N + 1) 0 (Nat.zero_le _),
            hZP.2.1 U hU hUc M _ f1ZOne (fun e' z' hz' => by rw [hQ_coeff 0 (Nat.zero_le N) e' z' hz', ite_eq_left rfl]) e z hz,
            (h1b U 0 M 0 0 f1ZOne f1ZOne (by omega) le_rfl (hZA.2.1 U hU hUc) (hZA.2.1 U hU hUc)).2.1 e z hz]
          exact s7ZAdjoint_one hF1 hU hUc e z hz
        rw [Nat.sub_self, hZP.1 U hU M M _ Δ _ f1ZOne (fun _ _ _ => rfl) hAdj0 d q hq,
          (h1b U M M 0 M Δ f1ZOne le_rfl (by omega) (hQ_A (N + 1) le_rfl) (hZA.2.1 U hU hUc)).1 d q hq,
          hZP.2.2.2.2.1 U M Δ (hQ_A (N + 1) le_rfl) d q hq]
      rw [hmid, zero_add, h0term, hN1term] at hc
      unfold f1ZSmul; linear_combination hc
    -- Show `[Δ, y_s] ∈ F_0(U)` from `Ad(Q)(y_s) = Ad(U_{N+1})(Ad(Eneg)(y_s)) ∈ F_0 ⊗ A_{N+1}`!
    have hΔ_comm : ∀ s : Fin 3, f1InFiltration 0 U (f1ZComm M 0 Δ (f1ZCoordY s)) := by
      intro s
      have hYs_A : f1ZIsAnalytic 0 U (f1ZCoordY s) := by
        refine ⟨fun d hd q _ => by unfold f1ZCoordY f1OfDrop; rw [ite_eq_right (by omega)],
          hU, hUc, fun r => ⟨fun q _ => by
            unfold f1Piece f1ToDrop f1ZCoordY f1OfDrop f1DropQ0
            have hEq : (fun z : F1PhasePt => if 0 - (r : ℤ) ≤ 0 then if (0 - (0 - (r : ℤ))).toNat = 0 then z.1 s else 0 else 0) =
                fun z => if r = 0 then z.1 s else 0 := by
              ext z; rw [ite_eq_left (by omega : 0 - (r : ℤ) ≤ 0), show (0 - (0 - (r : ℤ))).toNat = r by omega]
            rw [hEq]; by_cases hr : r = 0
            · simp only [hr, ↓reduceIte]
              exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) s).comp
                (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
            · simp only [hr, ↓reduceIte]; exact analyticAt_const,
          fun q _ c _ => by
            unfold f1Piece f1ToDrop f1ZCoordY f1OfDrop f1DropQ0
            rw [ite_eq_left (by omega : 0 - (r : ℤ) ≤ 0), show (0 - (0 - (r : ℤ))).toNat = r by omega]
            cases r <;> simp⟩,
          fun K hK _ => by
            by_cases hne : K.Nonempty
            · have hc : ContinuousOn (fun q : F1PhasePt => ‖q.1 s‖) K :=
                (((continuous_apply s).comp continuous_fst).norm).continuousOn
              obtain ⟨q0, _, hq0⟩ := hK.exists_isMaxOn hne hc
              refine ⟨‖q0.1 s‖, 1, norm_nonneg _, one_pos, fun r q hq => ?_⟩
              unfold f1ToDrop f1ZCoordY f1OfDrop f1DropQ0
              rw [ite_eq_left (by omega : 0 - (r : ℤ) ≤ 0), show (0 - (0 - (r : ℤ))).toNat = r by omega]
              cases r with
              | zero => simpa using isMaxOn_iff.mp hq0 q hq
              | succ r => simp only [Nat.succ_ne_zero, ↓reduceIte, norm_zero]; positivity
            · refine ⟨0, 1, le_rfl, one_pos, fun r q hq => absurd ⟨q, hq⟩ hne⟩⟩
      let Ys : F1JetSym (N + 1) := f1JetOfCoeffs (N + 1) fun k => if k = 0 then f1ZCoordY s else f1ZZero
      have hYs_jA : ∀ r ≤ N + 1, f1ZIsAnalytic 0 U (f1JetCoeff (N + 1) r Ys) := fun r hr => by
        have hEq : f1JetCoeff (N + 1) r Ys = if r = 0 then f1ZCoordY s else f1ZZero := by
          ext e y p; unfold Ys; rw [s7JetCoeff_ofCoeffs (N + 1) r hr]
        rw [hEq]; split_ifs
        · exact hYs_A
        · exact hZA.1 U hU hUc 0
      -- `Ad(Eneg)(Ys) ∈ F_0 ⊗ A_{N+1}` by `hBCH.2.2.1`!
      let Z1 : F1JetSym (N + 1) := f1JetAd (N + 1) ((N + 1 : ℕ) : ℤ) 0 Eneg Epos Ys
      have hZ1_0 : ∀ r ≤ N + 1, f1ZIsAnalytic 0 U (f1JetCoeff (N + 1) r Z1) := by
        have had := hBCH.2.2.1.1 (N + 1) 0 U hU hUc (f1JetNeg (N + 1) X_lift) Ys hXl_neg_A hXl_neg_id hYs_jA
        have hNegNeg : f1JetEqOn (N + 1) U (f1JetExp (N + 1) (f1JetNeg (N + 1) (f1JetNeg (N + 1) X_lift))) Epos := by
          have hEq : f1JetNeg (N + 1) (f1JetNeg (N + 1) X_lift) = X_lift := by ext e y p; unfold f1JetNeg; simp
          rw [hEq]; intro _ _ _; rfl
        have hZ1_sum : f1JetEqOn (N + 1) U Z1
            (fun d y p => ∑ k ∈ Finset.range (N + 2), ((k.factorial : ℂ))⁻¹ •
              (fun X => f1JetSub (N + 1) (f1JetProd (N + 1) 1 0 (f1JetNeg (N + 1) X_lift) X)
                (f1JetProd (N + 1) 0 1 X (f1JetNeg (N + 1) X_lift)))^[k] Ys d y p) := fun e z hz => by
          unfold Z1 f1JetAd
          rw [hBCH.1.1 (N + 1) U hU _ _ _ _ Epos _ (fun _ _ _ => rfl) (fun e' z' hz' => (hNegNeg e' z' hz').symm) e z hz]
          exact had.2 e z hz
        have hSumA : ∀ r ≤ N + 1, f1ZIsAnalytic 0 U (f1JetCoeff (N + 1) r
            (fun d y p => ∑ k ∈ Finset.range (N + 2), ((k.factorial : ℂ))⁻¹ •
              (fun X => f1JetSub (N + 1) (f1JetProd (N + 1) 1 0 (f1JetNeg (N + 1) X_lift) X)
                (f1JetProd (N + 1) 0 1 X (f1JetNeg (N + 1) X_lift)))^[k] Ys d y p)) :=
          hBCH.1.2.2.2.2.2.2.2.2.2.2 ℕ (Finset.range (N + 2)) (N + 1) 0 U hU hUc _ fun k _ r hr => by
            have hEq : f1JetCoeff (N + 1) r (fun d y p => ((k.factorial : ℂ))⁻¹ •
                (fun X => f1JetSub (N + 1) (f1JetProd (N + 1) 1 0 (f1JetNeg (N + 1) X_lift) X)
                  (f1JetProd (N + 1) 0 1 X (f1JetNeg (N + 1) X_lift)))^[k] Ys d y p) =
                f1ZSmul ((k.factorial : ℂ))⁻¹ (f1JetCoeff (N + 1) r
                  ((fun X => f1JetSub (N + 1) (f1JetProd (N + 1) 1 0 (f1JetNeg (N + 1) X_lift) X)
                    (f1JetProd (N + 1) 0 1 X (f1JetNeg (N + 1) X_lift)))^[k] Ys)) := by
              ext e y p; exact s7JetCoeff_smul (N + 1) r _ _ e y p
            rw [hEq]; exact hZA.2.2.2.2.1 U 0 _ _ ((had.1 k).1 r hr)
        exact fun r hr => hZA.2.2.2.2.2.2.2.2.2.1 U 0 _ _ (hSumA r hr)
          (fun e z hz => ((s7JetEqOn_iff_coeff (N + 1) U _ _).mp hZ1_sum r hr e z hz).symm)
      -- `Ad(Q)(Ys) = Ad(U_{N+1})(Z1)` and each `Ad(U_{N+1})(Z1_a)` is in `F_0` by `s7FundUnit_ad_eq_coeffs`!
      have hAdQ_eq_AdU : f1JetEqOn (N + 1) U
          (f1JetAd (N + 1) M 0 Q (f1JetAdjoint (N + 1) M Q) Ys)
          (f1JetAd (N + 1) ((N + 1 : ℕ) : ℤ) 0 U_N1 (f1JetAdjoint (N + 1) ((N + 1 : ℕ) : ℤ) U_N1) Z1) := by
        have hUadjA := hBCH.1.2.2.2.2.2.2.2.2.1 (N + 1) ((N + 1 : ℕ) : ℤ) U U_N1 hU_A
        have hEnegY_A := hBCH.1.2.2.2.2.2.2.2.1 (N + 1) _ 0 U hU hUc Eneg Ys hEneg_A hYs_jA
        have hZ1_NA : ∀ r ≤ N + 1, f1ZIsAnalytic (((N + 1 : ℕ) : ℤ) + 0 + ((N + 1 : ℕ) : ℤ)) U (f1JetCoeff (N + 1) r Z1) :=
          hBCH.1.2.2.2.2.2.2.2.1 (N + 1) _ _ U hU hUc _ Epos hEnegY_A hEpos_A
        intro d q hq
        unfold f1JetAd
        rw [hBCH.1.1 (N + 1) U hU (M + 0) M _ _ _ _ (fun _ _ _ => rfl) hQ_adj_eq d q hq]
        dsimp only [Q, M]
        rw [hBCH.1.1 (N + 1) U hU (((N + 1 : ℕ) : ℤ) + ((N + 1 : ℕ) : ℤ) + 0) (((N + 1 : ℕ) : ℤ) + ((N + 1 : ℕ) : ℤ))
            _ _ _ _ (hBCH.1.2.2.1 (N + 1) U hU hUc _ _ 0 U_N1 Eneg Ys hU_A hEneg_A hYs_jA) (fun _ _ _ => rfl) d q hq,
          show ((N + 1 : ℕ) : ℤ) + ((N + 1 : ℕ) : ℤ) + 0 = ((N + 1 : ℕ) : ℤ) + (((N + 1 : ℕ) : ℤ) + 0) by ring,
          hBCH.1.2.2.1 (N + 1) U hU hUc _ _ (((N + 1 : ℕ) : ℤ) + ((N + 1 : ℕ) : ℤ)) U_N1 _ _ hU_A hEnegY_A
            (hBCH.1.2.2.2.2.2.2.2.1 (N + 1) _ _ U hU hUc Epos _ hEpos_A hUadjA) d q hq,
          hBCH.1.1 (N + 1) U hU ((N + 1 : ℕ) : ℤ) _ U_N1 U_N1 _ _ (fun _ _ _ => rfl)
            (fun e z hz => (hBCH.1.2.2.1 (N + 1) U hU hUc _ _ _ (f1JetProd (N + 1) _ 0 Eneg Ys) Epos _ hEnegY_A hEpos_A hUadjA e z hz).symm) d q hq,
          show ((N + 1 : ℕ) : ℤ) + 0 + (((N + 1 : ℕ) : ℤ) + ((N + 1 : ℕ) : ℤ)) =
            (((N + 1 : ℕ) : ℤ) + 0 + ((N + 1 : ℕ) : ℤ)) + ((N + 1 : ℕ) : ℤ) by ring]
        change f1JetProd (N + 1) ((N + 1 : ℕ) : ℤ) ((((N + 1 : ℕ) : ℤ) + 0 + ((N + 1 : ℕ) : ℤ)) + ((N + 1 : ℕ) : ℤ)) U_N1
          (f1JetProd (N + 1) (((N + 1 : ℕ) : ℤ) + 0 + ((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) Z1 (f1JetAdjoint (N + 1) ((N + 1 : ℕ) : ℤ) U_N1)) d q.1 q.2 = _
        rw [← hBCH.1.2.2.1 (N + 1) U hU hUc _ _ _ U_N1 Z1 _ hU_A hZ1_NA hUadjA d q hq]
        have hL1 := hBCH.1.2.1 (N + 1) U hU ((N + 1 : ℕ) : ℤ) ((N + 1 : ℕ) : ℤ) 0 (((N + 1 : ℕ) : ℤ) + 0 + ((N + 1 : ℕ) : ℤ))
          le_rfl (by omega) U_N1 Z1 hU_A hZ1_0
        have hL2 := hBCH.1.1 (N + 1) U hU (((N + 1 : ℕ) : ℤ) + (((N + 1 : ℕ) : ℤ) + 0 + ((N + 1 : ℕ) : ℤ))) ((N + 1 : ℕ) : ℤ)
          _ (f1JetProd (N + 1) ((N + 1 : ℕ) : ℤ) 0 U_N1 Z1)
          (f1JetAdjoint (N + 1) ((N + 1 : ℕ) : ℤ) U_N1) (f1JetAdjoint (N + 1) ((N + 1 : ℕ) : ℤ) U_N1)
          hL1 (fun _ _ _ => rfl) d q hq
        rw [hL2]
        exact hBCH.1.2.1 (N + 1) U hU (((N + 1 : ℕ) : ℤ) + 0) _ _ _ (by omega) le_rfl
          (f1JetProd (N + 1) ((N + 1 : ℕ) : ℤ) 0 U_N1 Z1) _
          (hBCH.1.2.2.2.2.2.2.2.1 (N + 1) _ 0 U hU hUc U_N1 Z1 hU_A hZ1_0) hUadjA d q hq
      -- `Ad(U_{N+1})(Z1)` lies in `F_0 ⊗ A_{N+1}` because `Z1 = ∑_a ε^a (Z1_a)_const` and each `Ad(U_{N+1})((Z1_a)_const) ∈ F_0 ⊗ A_{N+1}`!
      have hAdU_Z1_fil : ∀ k ≤ N + 1, f1InFiltration 0 U
          (f1JetCoeff (N + 1) k (f1JetAd (N + 1) ((N + 1 : ℕ) : ℤ) 0 U_N1 (f1JetAdjoint (N + 1) ((N + 1 : ℕ) : ℤ) U_N1) Z1)) := by
        intro k hk d hd q hq
        have hExpand : ∀ (W : F1JetSym (N + 1)), (∀ r ≤ N + 1, f1ZIsAnalytic 0 U (f1JetCoeff (N + 1) r W)) →
            ∀ r ≤ N + 1,
              f1JetCoeff (N + 1) r (f1JetAd (N + 1) ((N + 1 : ℕ) : ℤ) 0 U_N1 (f1JetAdjoint (N + 1) ((N + 1 : ℕ) : ℤ) U_N1) W) d q.1 q.2 =
              ∑ b ∈ Finset.range (r + 1), ∑ c ∈ Finset.range (b + 1),
                f1ZProd (((N + 1 : ℕ) : ℤ) + 0) ((N + 1 : ℕ) : ℤ)
                  (f1ZProd ((N + 1 : ℕ) : ℤ) 0 (f1JetCoeff (N + 1) c U_N1) (f1JetCoeff (N + 1) (b - c) W))
                  (f1JetCoeff (N + 1) (r - b) (f1JetAdjoint (N + 1) ((N + 1 : ℕ) : ℤ) U_N1)) d q.1 q.2 := by
          intro W hW r hr
          unfold f1JetAd f1JetProd
          rw [s7JetCoeff_ofCoeffs (N + 1) r hr]
          refine Finset.sum_congr rfl fun b hb => ?_
          have hbr : b ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
          have hEqb : f1ZEqOn U (f1JetCoeff (N + 1) b (f1JetOfCoeffs (N + 1) fun j d y p =>
              ∑ c ∈ Finset.range (j + 1), f1ZProd ((N + 1 : ℕ) : ℤ) 0 (f1JetCoeff (N + 1) c U_N1) (f1JetCoeff (N + 1) (j - c) W) d y p))
              (fun d y p => ∑ c ∈ Finset.range (b + 1),
                f1ZProd ((N + 1 : ℕ) : ℤ) 0 (f1JetCoeff (N + 1) c U_N1) (f1JetCoeff (N + 1) (b - c) W) d y p) :=
            fun e z _ => by rw [s7JetCoeff_ofCoeffs (N + 1) b (by omega)]
          have hFA : ∀ c ∈ Finset.range (b + 1), f1ZIsAnalytic (((N + 1 : ℕ) : ℤ) + 0) U
              (f1ZProd ((N + 1 : ℕ) : ℤ) 0 (f1JetCoeff (N + 1) c U_N1) (f1JetCoeff (N + 1) (b - c) W)) := fun c hc => by
            have hcb : c ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
            exact hZA.2.2.2.2.2.2.2.1 U ((N + 1 : ℕ) : ℤ) 0 _ _ (hU_A c (by omega)) (hW (b - c) (by omega))
          rw [hZP.1 U hU _ _ _ _ _ _ hEqb (fun _ _ _ => rfl) d q hq]
          exact hZP.2.2.2.2.2.2.2.2.2.1 ℕ (Finset.range (b + 1)) _ _ U hU hUc _ _ hFA d q hq
        have hEq_sum : f1JetCoeff (N + 1) k (f1JetAd (N + 1) ((N + 1 : ℕ) : ℤ) 0 U_N1 (f1JetAdjoint (N + 1) ((N + 1 : ℕ) : ℤ) U_N1) Z1) d q.1 q.2 =
            ∑ a ∈ Finset.range (k + 1),
              f1JetCoeff (N + 1) (k - a)
                (f1JetAd (N + 1) ((N + 1 : ℕ) : ℤ) 0 U_N1 (f1JetAdjoint (N + 1) ((N + 1 : ℕ) : ℤ) U_N1)
                  (f1JetOfCoeffs (N + 1) fun j => if j = 0 then f1JetCoeff (N + 1) a Z1 else f1ZZero)) d q.1 q.2 := by
          rw [hExpand Z1 hZ1_0 k hk]
          -- Evaluate each term on the RHS via `hExpand`:
          have hRHS : ∀ a ∈ Finset.range (k + 1),
              f1JetCoeff (N + 1) (k - a)
                (f1JetAd (N + 1) ((N + 1 : ℕ) : ℤ) 0 U_N1 (f1JetAdjoint (N + 1) ((N + 1 : ℕ) : ℤ) U_N1)
                  (f1JetOfCoeffs (N + 1) fun j => if j = 0 then f1JetCoeff (N + 1) a Z1 else f1ZZero)) d q.1 q.2 =
              ∑ b' ∈ Finset.range (k - a + 1),
                f1ZProd (((N + 1 : ℕ) : ℤ) + 0) ((N + 1 : ℕ) : ℤ)
                  (f1ZProd ((N + 1 : ℕ) : ℤ) 0 (f1JetCoeff (N + 1) b' U_N1) (f1JetCoeff (N + 1) a Z1))
                  (f1JetCoeff (N + 1) (k - a - b') (f1JetAdjoint (N + 1) ((N + 1 : ℕ) : ℤ) U_N1)) d q.1 q.2 := by
            intro a ha
            have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            let Wa : F1JetSym (N + 1) := f1JetOfCoeffs (N + 1) fun j => if j = 0 then f1JetCoeff (N + 1) a Z1 else f1ZZero
            have hWa_A : ∀ r ≤ N + 1, f1ZIsAnalytic 0 U (f1JetCoeff (N + 1) r Wa) := fun r hr => by
              have hEq : f1JetCoeff (N + 1) r Wa = if r = 0 then f1JetCoeff (N + 1) a Z1 else f1ZZero := by
                ext e y p; unfold Wa; rw [s7JetCoeff_ofCoeffs (N + 1) r hr]
              rw [hEq]; split_ifs
              · exact hZ1_0 a (by omega)
              · exact hZA.1 U hU hUc 0
            rw [hExpand Wa hWa_A (k - a) (by omega)]
            refine Finset.sum_congr rfl fun b' hb' => ?_
            have hb'le : b' ≤ k - a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb')
            rw [Finset.sum_eq_single b']
            · rw [Nat.sub_self]
              have h0 : f1ZEqOn U (f1JetCoeff (N + 1) 0 Wa) (f1JetCoeff (N + 1) a Z1) := fun e z _ => by
                unfold Wa; rw [s7JetCoeff_ofCoeffs (N + 1) 0 (Nat.zero_le _), ite_eq_left rfl]
              exact hZP.1 U hU _ _ _ _ _ _ (hZP.1 U hU _ _ _ _ _ _ (fun _ _ _ => rfl) h0) (fun _ _ _ => rfl) d q hq
            · intro c hc hcb'
              have hne0 : b' - c ≠ 0 := by have := Finset.mem_range.mp hc; omega
              have h0 : f1ZEqOn U (f1JetCoeff (N + 1) (b' - c) Wa) f1ZZero := fun e z _ => by
                unfold Wa; rw [s7JetCoeff_ofCoeffs (N + 1) (b' - c) (by omega), ite_eq_right hne0]
              have hL0 : f1ZEqOn U (f1ZProd ((N + 1 : ℕ) : ℤ) 0 (f1JetCoeff (N + 1) c U_N1) (f1JetCoeff (N + 1) (b' - c) Wa)) f1ZZero := by
                intro e z hz
                rw [hZP.1 U hU _ 0 _ _ _ f1ZZero (fun _ _ _ => rfl) h0 e z hz]
                unfold f1ZProd f1OfDrop
                by_cases he : e ≤ ((N + 1 : ℕ) : ℤ) + 0
                · rw [ite_eq_left he]; unfold f1DropProd f1MultiSum
                  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
                    Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
                  dsimp only; have hzz : f1Piece (f1ToDrop 0 f1ZZero) s = fun _ => 0 := rfl
                  rw [hzz, s7IterY_zero _ isOpen_univ (z.1, z.2) trivial, mul_zero]
                · rw [ite_eq_right he]; rfl
              rw [hZP.1 U hU _ _ _ f1ZZero _ _ hL0 (fun _ _ _ => rfl) d q hq]
              unfold f1ZProd f1OfDrop
              by_cases hle : d ≤ (((N + 1 : ℕ) : ℤ) + 0) + ((N + 1 : ℕ) : ℤ)
              · rw [ite_eq_left hle]; unfold f1DropProd f1MultiSum
                refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
                  Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
                dsimp only; have hzz : f1Piece (f1ToDrop (((N + 1 : ℕ) : ℤ) + 0) f1ZZero) r = fun _ => 0 := rfl
                rw [hzz, s7IterP_zero _ isOpen_univ (q.1, q.2) trivial, mul_zero, zero_mul]
              · rw [ite_eq_right hle]
            · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self b')) hnot
          rw [Finset.sum_congr rfl hRHS]
          let F : ℕ → ℕ → ℂ := fun a b' =>
            f1ZProd (((N + 1 : ℕ) : ℤ) + 0) ((N + 1 : ℕ) : ℤ)
              (f1ZProd ((N + 1 : ℕ) : ℤ) 0 (f1JetCoeff (N + 1) b' U_N1) (f1JetCoeff (N + 1) a Z1))
              (f1JetCoeff (N + 1) (k - a - b') (f1JetAdjoint (N + 1) ((N + 1 : ℕ) : ℤ) U_N1)) d q.1 q.2
          have hL : (∑ b ∈ Finset.range (k + 1), ∑ c ∈ Finset.range (b + 1),
              f1ZProd (((N + 1 : ℕ) : ℤ) + 0) ((N + 1 : ℕ) : ℤ)
                (f1ZProd ((N + 1 : ℕ) : ℤ) 0 (f1JetCoeff (N + 1) c U_N1) (f1JetCoeff (N + 1) (b - c) Z1))
                (f1JetCoeff (N + 1) (k - b) (f1JetAdjoint (N + 1) ((N + 1 : ℕ) : ℤ) U_N1)) d q.1 q.2) =
              ∑ p ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun p => p.1 + p.2 ≤ k), F p.1 p.2 := by
            rw [Finset.sum_sigma']
            refine Finset.sum_bij (fun x _ => (x.1 - x.2, x.2)) ?_ ?_ ?_ ?_
            · intro ⟨b, c⟩ h; simp only [Finset.mem_sigma, Finset.mem_range] at h
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
            · intro ⟨b1, c1⟩ h1 ⟨b2, c2⟩ h2 heq
              simp only [Finset.mem_sigma, Finset.mem_range] at h1 h2
              have h1' : b1 < k + 1 ∧ c1 < b1 + 1 := h1
              have h2' : b2 < k + 1 ∧ c2 < b2 + 1 := h2
              have heq' : b1 - c1 = b2 - c2 ∧ c1 = c2 := Prod.mk.injEq .. |>.mp heq
              exact Sigma.ext (show b1 = b2 by omega) (heq_of_eq heq'.2)
            · intro ⟨a, b'⟩ h; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
              exact ⟨⟨a + b', b'⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, by simp only [Nat.add_sub_cancel]⟩
            · intro ⟨b, c⟩ h; simp only [Finset.mem_sigma, Finset.mem_range] at h
              simp only [F, show k - (b - c) - c = k - b by omega]
          have hR : (∑ a ∈ Finset.range (k + 1), ∑ b' ∈ Finset.range (k - a + 1), F a b') =
              ∑ p ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun p => p.1 + p.2 ≤ k), F p.1 p.2 := by
            rw [Finset.sum_sigma']
            refine Finset.sum_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
            · intro ⟨a, b'⟩ h; simp only [Finset.mem_sigma, Finset.mem_range] at h
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
            · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ heq; simp only [Prod.mk.injEq] at heq; exact Sigma.ext heq.1 (heq_of_eq heq.2)
            · intro ⟨a, b'⟩ h; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
              exact ⟨⟨a, b'⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, rfl⟩
            · intro _ _; rfl
          exact hL.trans hR.symm
        rw [hEq_sum]
        refine Finset.sum_eq_zero fun a ha => ?_
        have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hAd := s7FundUnit_ad_eq_coeffs hF1 hBCH hU hUc hb hbskew (N := N + 1) (hZ1_0 a (by omega))
        rw [(s7JetEqOn_iff_coeff (N + 1) U _ _).mp hAd (k - a) (by omega) d q hq,
          s7JetCoeff_ofCoeffs (N + 1) (k - a) (by omega)]
        exact (s7FundAdCoeff_analytic hF1 hU hUc hb (hZ1_0 a (by omega)) (k - a)).1 d hd q hq
      -- Extract the `ε^{N+1}`-coefficient of `Ad(Q)(Ys)`: equals `[Δ, y_s]`!
      intro d hd q hq
      have h1 := (s7JetEqOn_iff_coeff (N + 1) U _ _).mp hAdQ_eq_AdU (N + 1) le_rfl d q hq
      have h0 := hAdU_Z1_fil (N + 1) le_rfl d hd q hq
      rw [h0] at h1
      -- Compute `(Q ∘ Ys ∘ Q^*)_{N+1} = Δ ∘ y_s + y_s ∘ Δ^* = [Δ, y_s]`:
      have hAdQ_N1 : f1JetCoeff (N + 1) (N + 1) (f1JetAd (N + 1) M 0 Q (f1JetAdjoint (N + 1) M Q) Ys) d q.1 q.2 =
          f1ZComm M 0 Δ (f1ZCoordY s) d q.1 q.2 := by
        have hQY_coeff : ∀ b ≤ N + 1, f1ZEqOn U (f1JetCoeff (N + 1) b (f1JetProd (N + 1) M 0 Q Ys))
            (if b = 0 then f1ZCoordY s else if b = N + 1 then f1ZProd M 0 Δ (f1ZCoordY s) else f1ZZero) := by
          intro b hb e z hz
          unfold f1JetProd; rw [s7JetCoeff_ofCoeffs (N + 1) b hb]
          rw [Finset.sum_eq_single b]
          · rw [Nat.sub_self]
            have hYs0 : f1ZEqOn U (f1JetCoeff (N + 1) 0 Ys) (f1ZCoordY s) := fun e' z' _ => by
              unfold Ys; rw [s7JetCoeff_ofCoeffs (N + 1) 0 (Nat.zero_le _), ite_eq_left rfl]
            by_cases hb0 : b = 0
            · subst hb0; rw [ite_eq_left rfl,
                hZP.1 U hU M 0 _ f1ZOne _ (f1ZCoordY s)
                  (fun e' z' hz' => by rw [hQ_coeff 0 (Nat.zero_le N) e' z' hz', ite_eq_left rfl]) hYs0 e z hz,
                (h1b U 0 M 0 0 f1ZOne (f1ZCoordY s) (by omega) le_rfl (hZA.2.1 U hU hUc) hYs_A).1 e z hz,
                hZP.2.2.2.1 U 0 _ hYs_A e z hz]
            · rw [ite_eq_right hb0]
              by_cases hbN1 : b = N + 1
              · subst hbN1; rw [ite_eq_left rfl]
                exact hZP.1 U hU M 0 _ Δ _ (f1ZCoordY s) (fun _ _ _ => rfl) hYs0 e z hz
              · rw [ite_eq_right hbN1]
                have hQ0 : f1ZEqOn U (f1JetCoeff (N + 1) b Q) f1ZZero := fun e' z' hz' => by
                  rw [hQ_coeff b (by omega) e' z' hz', ite_eq_right hb0]
                rw [hZP.1 U hU M 0 _ f1ZZero _ _ hQ0 (fun _ _ _ => rfl) e z hz]
                unfold f1ZProd f1OfDrop
                by_cases hle : e ≤ M + 0
                · rw [ite_eq_left hle]; unfold f1DropProd f1MultiSum
                  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s' _ =>
                    Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
                  dsimp only; have hzz : f1Piece (f1ToDrop M f1ZZero) r = fun _ => 0 := rfl
                  rw [hzz, s7IterP_zero _ isOpen_univ (z.1, z.2) trivial, mul_zero, zero_mul]
                · rw [ite_eq_right hle]; rfl
          · intro a ha hab
            have hba0 : b - a ≠ 0 := by have := Finset.mem_range.mp ha; omega
            have h0 : f1ZEqOn U (f1JetCoeff (N + 1) (b - a) Ys) f1ZZero := fun e' z' _ => by
              unfold Ys; rw [s7JetCoeff_ofCoeffs (N + 1) (b - a) (by omega), ite_eq_right hba0]
            rw [hZP.1 U hU M 0 _ _ _ f1ZZero (fun _ _ _ => rfl) h0 e z hz]
            unfold f1ZProd f1OfDrop
            by_cases hle : e ≤ M + 0
            · rw [ite_eq_left hle]; unfold f1DropProd f1MultiSum
              refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s' _ =>
                Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
              dsimp only; have hzz : f1Piece (f1ToDrop 0 f1ZZero) s' = fun _ => 0 := rfl
              rw [hzz, s7IterY_zero _ isOpen_univ (z.1, z.2) trivial, mul_zero]
            · rw [ite_eq_right hle]
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self b)) hnot
        have hAdj0 : f1ZEqOn U (f1JetCoeff (N + 1) 0 (f1JetAdjoint (N + 1) M Q)) f1ZOne := fun e z hz => by
          unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs (N + 1) 0 (Nat.zero_le _),
            hZP.2.1 U hU hUc M _ f1ZOne (fun e' z' hz' => by rw [hQ_coeff 0 (Nat.zero_le N) e' z' hz', ite_eq_left rfl]) e z hz,
            (h1b U 0 M 0 0 f1ZOne f1ZOne (by omega) le_rfl (hZA.2.1 U hU hUc) (hZA.2.1 U hU hUc)).2.1 e z hz]
          exact s7ZAdjoint_one hF1 hU hUc e z hz
        change f1JetCoeff (N + 1) (N + 1) (f1JetOfCoeffs (N + 1) fun k d y p =>
          ∑ a ∈ Finset.range (k + 1),
            f1ZProd (M + 0) M (f1JetCoeff (N + 1) a (f1JetProd (N + 1) M 0 Q Ys))
              (f1JetCoeff (N + 1) (k - a) (f1JetAdjoint (N + 1) M Q)) d y p) d q.1 q.2 = _
        rw [s7JetCoeff_ofCoeffs (N + 1) (N + 1) le_rfl, Finset.sum_range_succ, Finset.sum_range_succ']
        have hmid : (∑ a ∈ Finset.range N,
            f1ZProd (M + 0) M (f1JetCoeff (N + 1) (a + 1) (f1JetProd (N + 1) M 0 Q Ys))
              (f1JetCoeff (N + 1) (N + 1 - (a + 1)) (f1JetAdjoint (N + 1) M Q)) d q.1 q.2) = 0 := by
          refine Finset.sum_eq_zero fun a ha => ?_
          have haN : a + 1 ≤ N := by have := Finset.mem_range.mp ha; omega
          have h0 : f1ZEqOn U (f1JetCoeff (N + 1) (a + 1) (f1JetProd (N + 1) M 0 Q Ys)) f1ZZero := fun e z hz => by
            rw [hQY_coeff (a + 1) (by omega) e z hz, ite_eq_right (Nat.succ_ne_zero a), ite_eq_right (by omega)]
          rw [hZP.1 U hU (M + 0) M _ f1ZZero _ _ h0 (fun _ _ _ => rfl) d q hq]
          unfold f1ZProd f1OfDrop
          by_cases hle : d ≤ (M + 0) + M
          · rw [ite_eq_left hle]; unfold f1DropProd f1MultiSum
            refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s' _ =>
              Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
            dsimp only; have hzz : f1Piece (f1ToDrop (M + 0) f1ZZero) r = fun _ => 0 := rfl
            rw [hzz, s7IterP_zero _ isOpen_univ (q.1, q.2) trivial, mul_zero, zero_mul]
          · rw [ite_eq_right hle]
        have h0term : f1ZProd (M + 0) M (f1JetCoeff (N + 1) 0 (f1JetProd (N + 1) M 0 Q Ys))
            (f1JetCoeff (N + 1) (N + 1 - 0) (f1JetAdjoint (N + 1) M Q)) d q.1 q.2 =
            -(f1ZProd 0 M (f1ZCoordY s) Δ d q.1 q.2) := by
          rw [Nat.sub_zero, hZP.1 U hU (M + 0) M _ (f1ZCoordY s) _ (f1ZSmul (-1) Δ)
              (fun e z hz => by rw [hQY_coeff 0 (Nat.zero_le _) e z hz, ite_eq_left rfl])
              (fun e z hz => by unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs (N + 1) (N + 1) le_rfl]; exact hΔ_skew e z hz) d q hq,
            (h1b U 0 (M + 0) M M (f1ZCoordY s) (f1ZSmul (-1) Δ) (by omega) le_rfl hYs_A
              (hZA.2.2.2.2.1 U M (-1) Δ (hQ_A (N + 1) le_rfl))).1 d q hq,
            hZP.2.2.2.2.2.2.2.2.1 0 M U hU (-1) (f1ZCoordY s) Δ (fun l => ((hQ_A (N + 1) le_rfl).2.2.2.1 l).1) d q hq]
          unfold f1ZSmul; ring
        have hN1term : f1ZProd (M + 0) M (f1JetCoeff (N + 1) (N + 1) (f1JetProd (N + 1) M 0 Q Ys))
            (f1JetCoeff (N + 1) (N + 1 - (N + 1)) (f1JetAdjoint (N + 1) M Q)) d q.1 q.2 =
            f1ZProd M 0 Δ (f1ZCoordY s) d q.1 q.2 := by
          rw [Nat.sub_self, hZP.1 U hU (M + 0) M _ (f1ZProd M 0 Δ (f1ZCoordY s)) _ f1ZOne
              (fun e z hz => by rw [hQY_coeff (N + 1) le_rfl e z hz, ite_eq_right (Nat.succ_ne_zero N), ite_eq_left rfl])
              hAdj0 d q hq,
            (h1b U (M + 0) (M + 0) 0 M _ f1ZOne le_rfl (by omega)
              (hZA.2.2.2.2.2.2.2.1 U M 0 Δ (f1ZCoordY s) (hQ_A (N + 1) le_rfl) hYs_A) (hZA.2.1 U hU hUc)).1 d q hq,
            hZP.2.2.2.2.1 U (M + 0) _ (hZA.2.2.2.2.2.2.2.1 U M 0 Δ (f1ZCoordY s) (hQ_A (N + 1) le_rfl) hYs_A) d q hq]
        rw [hmid, zero_add, h0term, hN1term]
        unfold f1ZComm f1ZSub; ring
      rwa [hAdQ_N1] at h1
    -- Lower `Δ` from order `M` to order `1`:
    have hΔ_fil1 := s7Order_le_one_of_comm_y hF1 (by omega : 1 ≤ M) (hQ_A (N + 1) le_rfl) hΔ_comm
    have hΔ_A1 : f1ZIsAnalytic 1 U Δ := s7ZIsAnalytic_of_filtration (by omega : 1 ≤ M) (hQ_A (N + 1) le_rfl) hΔ_fil1
    -- Define `Y := ε^{N+1} Δ ∈ ε F_1 ⊗ A_{N+1}`, show `exp Y = Q`, and apply BCH to `Y` and `X_lift`!
    let Y : F1JetSym (N + 1) := f1JetOfCoeffs (N + 1) fun k => if k = N + 1 then Δ else f1ZZero
    have hY_A : ∀ r ≤ N + 1, f1ZIsAnalytic 1 U (f1JetCoeff (N + 1) r Y) := fun r hr => by
      have hEq : f1JetCoeff (N + 1) r Y = if r = N + 1 then Δ else f1ZZero := by
        ext e y p; unfold Y; rw [s7JetCoeff_ofCoeffs (N + 1) r hr]
      rw [hEq]; split_ifs
      · exact hΔ_A1
      · exact hZA.1 U hU hUc 1
    have hY_id : f1JetInIdeal (N + 1) U Y := fun d q _ => by
      unfold Y; rw [s7JetCoeff_ofCoeffs (N + 1) 0 (Nat.zero_le _), ite_eq_right (Nat.succ_ne_zero N).symm]; rfl
    have hExpY_Q : f1JetEqOn (N + 1) U (f1JetExp (N + 1) Y) Q := by
      -- For `j ≥ 2`, `Y^j = 0` because every coefficient of `Y` with index `< N + 1` vanishes!
      have hY_pow0 : ∀ j : ℕ, 2 ≤ j → f1JetEqOn (N + 1) U (f1JetPow (N + 1) 1 Y j) (fun _ _ _ => 0) := by
        intro j hj
        obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hj
        rw [show 2 + j' = (j' + 1) + 1 by omega]
        -- `Y^2 = 0`, and `Y^{2+j'} = Y^2 ∘ Y^{j'} = 0`!
        have hY2 : f1JetEqOn (N + 1) U (f1JetPow (N + 1) 1 Y 2) (fun _ _ _ => 0) := by
          rw [s7JetEqOn_iff_coeff]; intro k hk d q hq
          have h0c : f1JetCoeff (N + 1) k (fun _ _ _ => 0) d q.1 q.2 = 0 := by unfold f1JetCoeff; simp
          rw [h0c]
          -- `f1JetPow (N+1) 1 Y 2 = Y ∘ (Y ∘ 1)`:
          have hY1 : f1JetEqOn (N + 1) U (f1JetPow (N + 1) 1 Y 1) Y :=
            hBCH.1.2.2.2.2.1 (N + 1) U hU hUc 1 Y hY_A
          have h2eq : f1JetEqOn (N + 1) U (f1JetPow (N + 1) 1 Y 2) (f1JetProd (N + 1) 1 1 Y Y) :=
            hBCH.1.1 (N + 1) U hU 1 1 Y Y _ Y (fun _ _ _ => rfl) hY1
          rw [(s7JetEqOn_iff_coeff (N + 1) U _ _).mp h2eq k hk d q hq]
          unfold f1JetProd; rw [s7JetCoeff_ofCoeffs (N + 1) k hk]
          refine Finset.sum_eq_zero fun a ha => ?_
          have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          by_cases haN : a = N + 1
          · have hk_a0 : k - a = 0 := by omega
            have h0 : f1ZEqOn U (f1JetCoeff (N + 1) (k - a) Y) f1ZZero := fun e z hz => by
              rw [hk_a0]; exact hY_id e z hz
            rw [hZP.1 U hU 1 1 _ _ _ f1ZZero (fun _ _ _ => rfl) h0 d q hq]
            unfold f1ZProd f1OfDrop
            by_cases hd : d ≤ 1 + 1
            · rw [ite_eq_left hd]; unfold f1DropProd f1MultiSum
              refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
                Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
              dsimp only; have hz : f1Piece (f1ToDrop 1 f1ZZero) s = fun _ => 0 := rfl
              rw [hz, s7IterY_zero _ isOpen_univ (q.1, q.2) trivial, mul_zero]
            · rw [ite_eq_right hd]
          · have h0 : f1ZEqOn U (f1JetCoeff (N + 1) a Y) f1ZZero := fun e z _ => by
              unfold Y; rw [s7JetCoeff_ofCoeffs (N + 1) a (by omega), ite_eq_right haN]
            rw [hZP.1 U hU 1 1 _ f1ZZero _ _ h0 (fun _ _ _ => rfl) d q hq]
            unfold f1ZProd f1OfDrop
            by_cases hd : d ≤ 1 + 1
            · rw [ite_eq_left hd]; unfold f1DropProd f1MultiSum
              refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
                Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
              dsimp only; have hz : f1Piece (f1ToDrop 1 f1ZZero) r = fun _ => 0 := rfl
              rw [hz, s7IterP_zero _ isOpen_univ (q.1, q.2) trivial, mul_zero, zero_mul]
            · rw [ite_eq_right hd]
        induction j' with
        | zero => exact hY2
        | succ j' ihj' =>
          intro d q hq
          have hstep : f1JetEqOn (N + 1) U (f1JetPow (N + 1) 1 Y (j' + 1 + 1 + 1))
              (f1JetProd (N + 1) (2 * 1) ((j' + 1 : ℕ) * 1) (f1JetPow (N + 1) 1 Y 2) (f1JetPow (N + 1) 1 Y (j' + 1))) := fun e z hz => by
            rw [show j' + 1 + 1 + 1 = 2 + (j' + 1) by omega]
            exact (hBCH.2.1.2.1 (N + 1) 1 zero_le_one U hU hUc Y hY_A hY_id 2 (j' + 1) e z hz).symm
          rw [hstep d q hq, hBCH.1.1 (N + 1) U hU _ _ _ (fun _ _ _ => 0) _ _ hY2 (fun _ _ _ => rfl) d q hq,
            hBCH.1.2.2.2.2.2.1 (N + 1) U hU hUc _ _ _ d q hq]
      rw [s7JetEqOn_iff_coeff]; intro k hk d q hq
      unfold f1JetExp
      rw [s7JetCoeff_finset_sum]
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hhi : (∑ j ∈ Finset.range N, f1JetCoeff (N + 1) k
          (fun d y p => (((j + 1 + 1 : ℕ).factorial : ℂ))⁻¹ • f1JetPow (N + 1) 1 Y (j + 1 + 1) d y p) d q.1 q.2) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        change f1JetCoeff (N + 1) k (f1JetSmul (N + 1) _ _) d q.1 q.2 = 0
        rw [s7JetCoeff_smul, (s7JetEqOn_iff_coeff (N + 1) U _ _).mp (hY_pow0 (j + 1 + 1) (by omega)) k hk d q hq]
        unfold f1JetCoeff; simp
      rw [hhi, zero_add]
      have h0t : f1JetCoeff (N + 1) k (fun d y p => (((0 : ℕ).factorial : ℂ))⁻¹ • f1JetPow (N + 1) 1 Y 0 d y p) d q.1 q.2 =
          if k = 0 then f1ZOne d q.1 q.2 else 0 := by
        change f1JetCoeff (N + 1) k (f1JetSmul (N + 1) _ _) d q.1 q.2 = _
        rw [s7JetCoeff_smul]; simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, f1JetPow]
        rw [s7JetCoeff_one (N + 1) k hk]
      have h1t : f1JetCoeff (N + 1) k (fun d y p => (((1 : ℕ).factorial : ℂ))⁻¹ • f1JetPow (N + 1) 1 Y 1 d y p) d q.1 q.2 =
          if k = N + 1 then Δ d q.1 q.2 else 0 := by
        change f1JetCoeff (N + 1) k (f1JetSmul (N + 1) _ _) d q.1 q.2 = _
        rw [s7JetCoeff_smul]; simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, f1JetPow, Nat.cast_zero, zero_mul]
        rw [(s7JetEqOn_iff_coeff (N + 1) U _ _).mp (hBCH.1.2.2.2.2.1 (N + 1) U hU hUc 1 Y hY_A) k hk d q hq]
        unfold Y; rw [s7JetCoeff_ofCoeffs (N + 1) k hk]; split_ifs <;> rfl
      rw [h0t, h1t]
      by_cases hkN1 : k = N + 1
      · subst hkN1; simp [Δ]
      · rw [ite_eq_right hkN1, zero_add, hQ_coeff k (by omega) d q hq]; split_ifs <;> rfl
    -- Apply BCH (`hBCH.2.2.2.1`) to `Y` and `X_lift` to get `X_{N+1}` with `exp(X_{N+1}) = exp(Y) ∘ exp(X_lift) = Q ∘ Epos = U_{N+1}`!
    obtain ⟨X_N1, hXN1_A, hXN1_id, hXN1_exp⟩ := hBCH.2.2.1.2.1 (N + 1) U hU hUc Y X_lift hY_A hY_id hXl_A hXl_id
    have hExp_eq_U : f1JetEqOn (N + 1) U (f1JetExp (N + 1) X_N1) U_N1 := by
      have hQ_NA : ∀ r ≤ N + 1, f1ZIsAnalytic ((N + 1 : ℕ) : ℤ) U (f1JetCoeff (N + 1) r Q) := fun r hr => by
        by_cases hrN1 : r = N + 1
        · subst hrN1; exact hZA.2.2.1 U 1 ((N + 1 : ℕ) : ℤ) (by omega) Δ hΔ_A1
        · refine hZA.2.2.2.2.2.2.2.2.2.1 U ((N + 1 : ℕ) : ℤ) (if r = 0 then f1ZOne else f1ZZero) _ ?_
            (fun e z hz => (hQ_coeff r (by omega) e z hz).symm)
          split_ifs
          · exact hZA.2.2.1 U 0 ((N + 1 : ℕ) : ℤ) (by omega) _ (hZA.2.1 U hU hUc)
          · exact hZA.1 U hU hUc ((N + 1 : ℕ) : ℤ)
      intro d q hq
      rw [hXN1_exp d q hq,
        hBCH.1.1 (N + 1) U hU _ _ _ Q Epos Epos hExpY_Q (fun _ _ _ => rfl) d q hq,
        ← hBCH.1.2.1 (N + 1) U hU ((N + 1 : ℕ) : ℤ) M ((N + 1 : ℕ) : ℤ) ((N + 1 : ℕ) : ℤ) (by omega) le_rfl Q Epos hQ_NA hEpos_A d q hq,
        hBCH.1.2.2.1 (N + 1) U hU hUc _ _ _ U_N1 Eneg Epos hU_A hEneg_A hEpos_A d q hq,
        hBCH.1.1 (N + 1) U hU _ _ U_N1 U_N1 _ (f1JetOne (N + 1)) (fun _ _ _ => rfl)
          (hBCH.2.1.2.2.2.2.1 (N + 1) U hU hUc X_lift hXl_A hXl_id) d q hq,
        hBCH.1.2.1 (N + 1) U hU _ _ 0 M le_rfl (by omega) U_N1 (f1JetOne (N + 1)) hU_A
          (hBCH.1.2.2.2.2.2.2.2.2.2.1 (N + 1) U hU hUc) d q hq,
        hBCH.1.2.2.2.2.1 (N + 1) U hU hUc _ U_N1 hU_A d q hq]
    -- Skew-adjointness `X_{N+1}^* = -X_{N+1}` by exponential injectivity (`hBCH.2.2.2.2`)!
    have hXN1_skew : f1JetEqOn (N + 1) U (f1JetAdjoint (N + 1) 1 X_N1) (f1JetNeg (N + 1) X_N1) := by
      have hAdj_A := hBCH.1.2.2.2.2.2.2.2.2.1 (N + 1) 1 U X_N1 hXN1_A
      have hAdj_id : f1JetInIdeal (N + 1) U (f1JetAdjoint (N + 1) 1 X_N1) := fun d q hq => by
        unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs (N + 1) 0 (Nat.zero_le _)]
        have h0 : f1ZEqOn U (f1JetCoeff (N + 1) 0 X_N1) f1ZZero := fun e z hz => hXN1_id e z hz
        rw [hZP.2.1 U hU hUc 1 _ f1ZZero h0 d q hq]
        unfold f1ZAdjoint f1OfDrop f1ZZero
        by_cases hd : d ≤ 1
        · rw [ite_eq_left hd]; unfold f1DropAdjoint f1MultiSum
          refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
          dsimp only; have hz : f1NegMom (f1Piece (f1ToDrop 1 (fun _ _ _ => 0)) r) = fun _ => 0 := rfl
          rw [hz, show f1IterY ![a0, a1, (1 - d).toNat - r - a0 - a1] (fun _ => (0 : ℂ)) = fun _ => 0 from
              funext fun w => s7IterY_zero _ isOpen_univ w trivial,
            s7IterP_zero _ isOpen_univ (q.1, q.2) trivial, mul_zero]
        · rw [ite_eq_right hd]
      have hNeg_A : ∀ r ≤ N + 1, f1ZIsAnalytic 1 U (f1JetCoeff (N + 1) r (f1JetNeg (N + 1) X_N1)) := fun r hr => by
        have hEq : f1JetCoeff (N + 1) r (f1JetNeg (N + 1) X_N1) = f1ZSmul (-1) (f1JetCoeff (N + 1) r X_N1) := by
          ext e y p; rw [s7JetCoeff_neg]; unfold f1ZSmul; ring
        rw [hEq]; exact hZA.2.2.2.2.1 U 1 (-1) _ (hXN1_A r hr)
      have hNeg_id : f1JetInIdeal (N + 1) U (f1JetNeg (N + 1) X_N1) := fun d q hq => by
        rw [s7JetCoeff_neg, hXN1_id d q hq, neg_zero]
      have hExp_eq : f1JetEqOn (N + 1) U (f1JetExp (N + 1) (f1JetAdjoint (N + 1) 1 X_N1))
          (f1JetExp (N + 1) (f1JetNeg (N + 1) X_N1)) := by
        have hUadjA := hBCH.1.2.2.2.2.2.2.2.2.1 (N + 1) ((N + 1 : ℕ) : ℤ) U U_N1 hU_A
        have hExpA := hBCH.2.1.2.2.1 (N + 1) U hU hUc X_N1 hXN1_A hXN1_id
        have hExpNegA := hBCH.2.1.2.2.1 (N + 1) U hU hUc (f1JetNeg (N + 1) X_N1) hNeg_A hNeg_id
        -- `exp(X^*) = exp(X)^* = U^* = U^* ∘ 1 = U^* ∘ (exp(X) ∘ exp(-X)) = (U^* ∘ U) ∘ exp(-X) = exp(-X)`!
        intro d q hq
        rw [← hBCH.2.1.2.2.2.2.2 (N + 1) U hU hUc X_N1 hXN1_A hXN1_id d q hq]
        have hAdj_eq : f1JetEqOn (N + 1) U (f1JetAdjoint (N + 1) ((N + 1 : ℕ) : ℤ) (f1JetExp (N + 1) X_N1))
            (f1JetAdjoint (N + 1) ((N + 1 : ℕ) : ℤ) U_N1) := by
          rw [s7JetEqOn_iff_coeff]; intro k hk e z hz
          unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs (N + 1) k hk, s7JetCoeff_ofCoeffs (N + 1) k hk]
          exact hZP.2.1 U hU hUc _ _ _ ((s7JetEqOn_iff_coeff (N + 1) U _ _).mp hExp_eq_U k hk) e z hz
        rw [hAdj_eq d q hq,
          ← hBCH.1.2.2.2.2.1 (N + 1) U hU hUc _ _ hUadjA d q hq,
          ← hBCH.1.2.1 (N + 1) U hU _ _ 0 M le_rfl (by omega) _ (f1JetOne (N + 1)) hUadjA
            (hBCH.1.2.2.2.2.2.2.2.2.2.1 (N + 1) U hU hUc) d q hq,
          hBCH.1.1 (N + 1) U hU _ M _ _ (f1JetOne (N + 1)) _ (fun _ _ _ => rfl)
            (fun e z hz => (hBCH.2.1.2.2.2.1 (N + 1) U hU hUc X_N1 hXN1_A hXN1_id e z hz).symm) d q hq,
          ← hBCH.1.2.2.1 (N + 1) U hU hUc _ _ _ _ (f1JetExp (N + 1) X_N1) (f1JetExp (N + 1) (f1JetNeg (N + 1) X_N1))
            hUadjA hExpA hExpNegA d q hq,
          hBCH.1.1 (N + 1) U hU M _ _ (f1JetOne (N + 1)) _ _
            (fun e z hz => (hBCH.1.1 (N + 1) U hU _ _ _ _ _ U_N1 (fun _ _ _ => rfl) hExp_eq_U e z hz).trans (hU_LU e z hz))
            (fun _ _ _ => rfl) d q hq,
          hBCH.1.2.1 (N + 1) U hU 0 M _ _ (by omega) le_rfl (f1JetOne (N + 1)) _
            (hBCH.1.2.2.2.2.2.2.2.2.2.1 (N + 1) U hU hUc) hExpNegA d q hq,
          hBCH.1.2.2.2.1 (N + 1) U hU hUc _ _ hExpNegA d q hq]
      exact hBCH.2.2.1.2.2 (N + 1) U hU hUc _ _ hAdj_A hAdj_id hNeg_A hNeg_id hExp_eq
    exact ⟨X_N1, hXN1_A, hXN1_id, hXN1_skew, hExp_eq_U⟩


/-- Clause (3) of Proposition F.7: finite fundamental unit `U_N(t, ε)` over `A_N`, ODE, unitarity,
skew Magnus logarithm `X_N ∈ ε F_1 ⊗ A_N`, and exact amplitude-jet agreement for `∂_a A = [B(a), A(a)]`. -/
private theorem s7Clause3 (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1) :
    ∀ (N : ℕ) (R_a : ℝ) (U : Set F1PhasePt) (B : ℂ → F1ZSym),
      0 < R_a → U ⊆ f1ConicSector →
      f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_a) U B →
      (∀ a ∈ Metric.ball (0 : ℂ) R_a, f1ZEqOn U (f1ZAdjoint 1 (B a)) (f1ZSmul (-1) (B a))) →
      let b : ℕ → F1ZSym := fun k d y p =>
        ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => B a d y p) 0
      let B_N : ℂ → F1JetSym N := f4FinitePathGen N b
      let U_N : ℂ → F1JetSym N := f4FiniteFundUnitAt N b
      let U1 : F1JetSym N := f4FiniteFundUnit N b
      (∀ k : ℕ, f1ZIsAnalytic 1 U (b k) ∧ f1ZEqOn U (f1ZAdjoint 1 (b k)) (f1ZSmul (-1) (b k))) ∧
      (∀ t : ℂ, ∀ r ≤ N, f1ZIsAnalytic N U (f1JetCoeff N r (U_N t))) ∧
      f1JetEqOn N U (U_N 0) (f1JetOne N) ∧
      (∀ (t : ℂ) (k : ℕ), k ≤ N → ∀ (d : ℤ), ∀ q ∈ U,
        HasDerivAt (fun τ => f1JetCoeff N k (U_N τ) d q.1 q.2)
          (f1JetCoeff N k (f1JetProd N 1 N (B_N t) (U_N t)) d q.1 q.2) t) ∧
      (∀ t : ℂ, f1JetIsUnitary N N U (U_N t)) ∧
      (∃ X_N : F1JetSym N,
        (∀ r ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N r X_N)) ∧
        f1JetInIdeal N U X_N ∧
        f1JetEqOn N U (f1JetAdjoint N 1 X_N) (f1JetNeg N X_N) ∧
        f1JetEqOn N U (f1JetExp N X_N) U1) ∧
      (∀ (m : ℤ) (P0 : F1ZSym) (A : ℂ → F1ZSym),
        f1ZIsAnalytic m U P0 →
        f4FamilyIsFormalAnalytic m (Metric.ball (0 : ℂ) R_a) U A →
        f1ZEqOn U (A 0) P0 →
        (∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ d : ℤ, d ≤ m → ∀ q ∈ U,
          HasDerivAt (fun τ => A τ d q.1 q.2) (f1ZComm 1 m (B a) (A a) d q.1 q.2) a) →
        f1JetEqOn N U (f4ParamJet N 0 A)
          (f1JetAd N N m U1 (f1JetAdjoint N N U1)
            (f1JetOfCoeffs N fun k => if k = 0 then P0 else f1ZZero))) := by
  intro N R_a U B hRa _ hB hBskew b B_N U_N U1
  have hU : IsOpen U := hB.1.2.1
  have hUc : f1IsConic U := hB.1.2.2.1
  have h1b := hF1.2.1
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hZP := hF1.2.2.2.2.2.2.2.2.2.2.2
  -- (3a) Analyticity and skewness of Taylor coefficients `b k`:
  have hb_ana : ∀ k : ℕ, f1ZIsAnalytic 1 U (b k) := fun k => s7TaylorCoeff_isAnalytic hRa hB k
  have hb_skew : ∀ k : ℕ, f1ZEqOn U (f1ZAdjoint 1 (b k)) (f1ZSmul (-1) (b k)) := by
    intro k d q hq
    have h1 := (s7JetEqOn_iff_coeff k U _ _).mp (s7ParamJet_ZAdjoint hRa hU hUc k 1 B hB.1) k le_rfl d q hq
    have h2 := (s7JetEqOn_iff_coeff k U _ _).mp (s7ParamJet_congr hRa k hBskew) k le_rfl d q hq
    have hL : f1JetCoeff k k (f1JetAdjoint k 1 (f4ParamJet k 0 B)) d q.1 q.2 = f1ZAdjoint 1 (b k) d q.1 q.2 := by
      unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs k k le_rfl]
      exact hZP.2.1 U hU hUc 1 _ (b k) (fun e z _ => by unfold f4ParamJet; rw [s7JetCoeff_ofCoeffs k k le_rfl]) d q hq
    have hR : f1JetCoeff k k (f4ParamJet k 0 (fun a => f1ZSmul (-1) (B a))) d q.1 q.2 = f1ZSmul (-1) (b k) d q.1 q.2 := by
      unfold f4ParamJet; rw [s7JetCoeff_ofCoeffs k k le_rfl]
      unfold f1ZSmul b; rw [iteratedDeriv_const_mul_field]; ring
    rw [← hL, ← h1, h2, hR]
  have hcA := s7FundCoeff_analytic hF1 hU hUc hb_ana
  -- (3b) Order-`N` analyticity of `U_N t`:
  have hUN_A : ∀ t : ℂ, ∀ r ≤ N, f1ZIsAnalytic (N : ℤ) U (f1JetCoeff N r (U_N t)) := by
    intro t r hr
    have hEq : f1JetCoeff N r (U_N t) = f1ZSmul (t ^ r) (f4FiniteFundCoeff b r) := by
      ext e y p; unfold U_N f4FiniteFundUnitAt; rw [s7JetCoeff_ofCoeffs N r hr]
    rw [hEq]
    exact hZA.2.2.2.2.1 U (N : ℤ) (t ^ r) _ (hZA.2.2.1 U (r : ℤ) (N : ℤ) (by omega) _ (hcA r))
  -- (3c) Initial value `U_N 0 = 1`:
  have hUN_0 : f1JetEqOn N U (U_N 0) (f1JetOne N) := by
    rw [s7JetEqOn_iff_coeff]; intro k hk d q _
    unfold U_N f4FiniteFundUnitAt; rw [s7JetCoeff_ofCoeffs N k hk, s7JetCoeff_one N k hk]
    cases k with
    | zero => simp [f1ZSmul, f4FiniteFundCoeff]
    | succ k => simp [f1ZSmul]
  -- (3d) ODE `∂_t U_N(t) = B_N(t) ∘ U_N(t)`:
  have hUN_ode : ∀ (t : ℂ) (k : ℕ), k ≤ N → ∀ (d : ℤ), ∀ q ∈ U,
      HasDerivAt (fun τ => f1JetCoeff N k (U_N τ) d q.1 q.2)
        (f1JetCoeff N k (f1JetProd N 1 (N : ℤ) (B_N t) (U_N t)) d q.1 q.2) t := by
    intro t k hk d q hq
    have hfn : (fun τ => f1JetCoeff N k (U_N τ) d q.1 q.2) = fun τ => τ ^ k * f4FiniteFundCoeff b k d q.1 q.2 := by
      ext τ; unfold U_N f4FiniteFundUnitAt; rw [s7JetCoeff_ofCoeffs N k hk]; rfl
    rw [hfn]
    have hd := (hasDerivAt_pow k t).mul_const (f4FiniteFundCoeff b k d q.1 q.2)
    have hRHS : ((k : ℕ) : ℂ) * t ^ (k - 1) * f4FiniteFundCoeff b k d q.1 q.2 =
        f1JetCoeff N k (f1JetProd N 1 (N : ℤ) (B_N t) (U_N t)) d q.1 q.2 := by
      unfold f1JetProd; rw [s7JetCoeff_ofCoeffs N k hk]
      cases k with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
        have hB0 : f1ZEqOn U (f1JetCoeff N 0 (B_N t)) f1ZZero := fun e z _ => by
          unfold B_N f4FinitePathGen; rw [s7JetCoeff_ofCoeffs N 0 (Nat.zero_le N), ite_eq_left rfl]
        rw [hZP.1 U hU 1 (N : ℤ) _ f1ZZero _ _ hB0 (fun _ _ _ => rfl) d q hq]
        unfold f1ZProd f1OfDrop
        by_cases hle : d ≤ 1 + (N : ℤ)
        · rw [ite_eq_left hle]; unfold f1DropProd f1MultiSum
          symm; refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
            Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
          dsimp only; have hz : f1Piece (f1ToDrop 1 f1ZZero) r = fun _ => 0 := rfl
          rw [hz, s7IterP_zero _ isOpen_univ (q.1, q.2) trivial, mul_zero, zero_mul]
        · rw [ite_eq_right hle]
      | succ r =>
        rw [Nat.add_sub_cancel, Finset.sum_range_succ']
        have h0 : f1ZProd 1 (N : ℤ) (f1JetCoeff N 0 (B_N t)) (f1JetCoeff N (r + 1 - 0) (U_N t)) d q.1 q.2 = 0 := by
          have hB0 : f1ZEqOn U (f1JetCoeff N 0 (B_N t)) f1ZZero := fun e z _ => by
            unfold B_N f4FinitePathGen; rw [s7JetCoeff_ofCoeffs N 0 (Nat.zero_le N), ite_eq_left rfl]
          rw [hZP.1 U hU 1 (N : ℤ) _ f1ZZero _ _ hB0 (fun _ _ _ => rfl) d q hq]
          unfold f1ZProd f1OfDrop
          by_cases hle : d ≤ 1 + (N : ℤ)
          · rw [ite_eq_left hle]; unfold f1DropProd f1MultiSum
            refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun s _ =>
              Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
            dsimp only; have hz : f1Piece (f1ToDrop 1 f1ZZero) a = fun _ => 0 := rfl
            rw [hz, s7IterP_zero _ isOpen_univ (q.1, q.2) trivial, mul_zero, zero_mul]
          · rw [ite_eq_right hle]
        rw [h0, add_zero]
        have hr0 : (((r + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        rw [s7FundCoeff_succ]; unfold f1ZSmul; dsimp only
        rw [mul_assoc, mul_left_comm (t ^ r), ← mul_assoc (((r + 1 : ℕ) : ℂ)), mul_inv_cancel₀ hr0, one_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hBj : f1ZEqOn U (f1JetCoeff N (j + 1) (B_N t)) (f1ZSmul (t ^ j) (b j)) := fun e z _ => by
          unfold B_N f4FinitePathGen
          rw [s7JetCoeff_ofCoeffs N (j + 1) (by omega), ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel]
        have hUj : f1ZEqOn U (f1JetCoeff N (r + 1 - (j + 1)) (U_N t)) (f1ZSmul (t ^ (r - j)) (f4FiniteFundCoeff b (r - j))) := fun e z _ => by
          unfold U_N f4FiniteFundUnitAt
          rw [Nat.add_sub_add_right, s7JetCoeff_ofCoeffs N (r - j) (by omega)]
        rw [hZP.1 U hU 1 (N : ℤ) _ _ _ _ hBj hUj d q hq,
          hZP.2.2.2.2.2.2.2.1 1 (N : ℤ) U hU (t ^ j) (b j) _ (fun l => ((hb_ana j).2.2.2.1 l).1) d q hq]
        change t ^ r * _ = t ^ j * f1ZProd 1 (N : ℤ) (b j) (f1ZSmul (t ^ (r - j)) (f4FiniteFundCoeff b (r - j))) d q.1 q.2
        rw [hZP.2.2.2.2.2.2.2.2.1 1 (N : ℤ) U hU (t ^ (r - j)) (b j) _
            (fun l => ((hZA.2.2.1 U ((r - j : ℕ) : ℤ) (N : ℤ) (by omega) _ (hcA (r - j))).2.2.2.1 l).1) d q hq]
        unfold f1ZSmul
        rw [(h1b U 1 1 ((r - j : ℕ) : ℤ) (N : ℤ) (b j) (f4FiniteFundCoeff b (r - j)) le_rfl (by omega) (hb_ana j) (hcA (r - j))).1 d q hq,
          ← mul_assoc, ← pow_add, show j + (r - j) = r by omega]
    rwa [hRHS] at hd
  -- (3e) Unitarity of `U_N t`:
  have hUN_unit : ∀ t : ℂ, f1JetIsUnitary N (N : ℤ) U (U_N t) := by
    intro t
    have hLU : f1JetEqOn N U (f1JetProd N (N : ℤ) (N : ℤ) (f1JetAdjoint N (N : ℤ) (U_N t)) (U_N t)) (f1JetOne N) := by
      rw [s7JetEqOn_iff_coeff]; intro k hk d q hq
      unfold f1JetProd; rw [s7JetCoeff_ofCoeffs N k hk, s7JetCoeff_one N k hk]
      have hsum : (∑ a ∈ Finset.range (k + 1),
            f1ZProd (N : ℤ) (N : ℤ) (f1JetCoeff N a (f1JetAdjoint N (N : ℤ) (U_N t)))
              (f1JetCoeff N (k - a) (U_N t)) d q.1 q.2) =
          t ^ k * ∑ a ∈ Finset.range (k + 1),
            f1ZProd (N : ℤ) (N : ℤ) (f1ZAdjoint (N : ℤ) (f4FiniteFundCoeff b a))
              (f4FiniteFundCoeff b (k - a)) d q.1 q.2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hCaN := hZA.2.2.1 U (a : ℤ) (N : ℤ) (by omega) _ (hcA a)
        have hCkaN := hZA.2.2.1 U ((k - a : ℕ) : ℤ) (N : ℤ) (by omega) _ (hcA (k - a))
        have hAdj_a : f1ZEqOn U (f1JetCoeff N a (f1JetAdjoint N (N : ℤ) (U_N t)))
            (f1ZSmul (t ^ a) (f1ZAdjoint (N : ℤ) (f4FiniteFundCoeff b a))) := fun e z hz => by
          unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs N a (by omega)]
          have hEq : f1ZEqOn U (f1JetCoeff N a (U_N t)) (f1ZSmul (t ^ a) (f4FiniteFundCoeff b a)) := fun e' z' _ => by
            unfold U_N f4FiniteFundUnitAt; rw [s7JetCoeff_ofCoeffs N a (by omega)]
          rw [hZP.2.1 U hU hUc (N : ℤ) _ _ hEq e z hz]
          exact hZP.2.2.2.2.2.2.2.2.2.2.2.2.2 (N : ℤ) U hU hUc (t ^ a) _ (fun l => (hCaN.2.2.2.1 l).1) e z hz
        have hU_ka : f1ZEqOn U (f1JetCoeff N (k - a) (U_N t)) (f1ZSmul (t ^ (k - a)) (f4FiniteFundCoeff b (k - a))) := fun e z _ => by
          unfold U_N f4FiniteFundUnitAt; rw [s7JetCoeff_ofCoeffs N (k - a) (by omega)]
        rw [hZP.1 U hU (N : ℤ) (N : ℤ) _ _ _ _ hAdj_a hU_ka d q hq,
          hZP.2.2.2.2.2.2.2.1 (N : ℤ) (N : ℤ) U hU (t ^ a) _ _
            (fun l => ((hZA.2.2.2.2.2.2.2.2.1 U (N : ℤ) _ hCaN).2.2.2.1 l).1) d q hq]
        change t ^ a * f1ZProd (N : ℤ) (N : ℤ) (f1ZAdjoint (N : ℤ) (f4FiniteFundCoeff b a)) (f1ZSmul (t ^ (k - a)) (f4FiniteFundCoeff b (k - a))) d q.1 q.2 = _
        rw [hZP.2.2.2.2.2.2.2.2.1 (N : ℤ) (N : ℤ) U hU (t ^ (k - a)) _ _ (fun l => (hCkaN.2.2.2.1 l).1) d q hq]
        unfold f1ZSmul; rw [← mul_assoc, ← pow_add, show a + (k - a) = k by omega]
      have hLU_pt := s7FundCoeff_left_unitary hF1 hU hUc hb_ana hb_skew N k hk d q hq
      dsimp only at hLU_pt
      rw [hsum, hLU_pt]
      split_ifs with hk0
      · subst hk0; simp
      · simp [f1ZZero]
    have hU0 : f1ZEqOn U (f1JetCoeff N 0 (U_N t)) f1ZOne := fun e z _ => by
      unfold U_N f4FiniteFundUnitAt; rw [s7JetCoeff_ofCoeffs N 0 (Nat.zero_le N)]
      simp [f1ZSmul, f4FiniteFundCoeff]
    exact ⟨hLU, s7Jet_right_inv_of_left_inv hF1 hBCH hU hUc
      (hBCH.1.2.2.2.2.2.2.2.2.1 N (N : ℤ) U (U_N t) (hUN_A t)) (hUN_A t) hU0 hLU⟩
  -- (3f) Finite Magnus logarithm:
  have hMag := s7FundUnit_magnus_log hF1 hBCH hU hUc hb_ana hb_skew N
  -- (3g) Exact amplitude-jet agreement `f4ParamJet N 0 A = Ad(U1)(P_const)`:
  have hJetAgree : ∀ (m : ℤ) (P0 : F1ZSym) (A : ℂ → F1ZSym),
      f1ZIsAnalytic m U P0 →
      f4FamilyIsFormalAnalytic m (Metric.ball (0 : ℂ) R_a) U A →
      f1ZEqOn U (A 0) P0 →
      (∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ d : ℤ, d ≤ m → ∀ q ∈ U,
        HasDerivAt (fun τ => A τ d q.1 q.2) (f1ZComm 1 m (B a) (A a) d q.1 q.2) a) →
      f1JetEqOn N U (f4ParamJet N 0 A)
        (f1JetAd N (N : ℤ) m U1 (f1JetAdjoint N (N : ℤ) U1)
          (f1JetOfCoeffs N fun k => if k = 0 then P0 else f1ZZero)) := by
    intro m P0 A hP0 hA hA0 hAode
    have hAdEq := s7FundUnit_ad_eq_coeffs hF1 hBCH hU hUc hb_ana hb_skew (N := N) hP0
    have hCoeff : ∀ k ≤ N, f1ZEqOn U (f1JetCoeff N k (f4ParamJet N 0 A)) (s7FundAdCoeff b m P0 k) := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk
        cases k with
        | zero =>
          intro d q hq
          unfold f4ParamJet; rw [s7JetCoeff_ofCoeffs N 0 hk]
          simp [s7FundAdCoeff, hA0 d q hq]
        | succ r =>
          intro d q hq
          by_cases hdm : d ≤ m
          · have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R_a := Metric.mem_ball_self hRa
            have hev_der : deriv (fun τ => A τ d q.1 q.2) =ᶠ[𝓝 (0 : ℂ)]
                fun a => f1ZComm 1 m (B a) (A a) d q.1 q.2 :=
              Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds h0mem) fun a ha =>
                (hAode a ha d hdm q hq).deriv
            -- Analyticity of `a ↦ f1ZProd m1 m2 (F a) (G a) d q` at `0`:
            have hProd_anaAt : ∀ (m1 m2 : ℤ) (F G : ℂ → F1ZSym),
                f4FamilyIsFormalAnalytic m1 (Metric.ball (0 : ℂ) R_a) U F →
                f4FamilyIsFormalAnalytic m2 (Metric.ball (0 : ℂ) R_a) U G →
                AnalyticAt ℂ (fun a => f1ZProd m1 m2 (F a) (G a) d q.1 q.2) 0 := by
              intro m1 m2 F G hF hG
              by_cases hdle : d ≤ m1 + m2
              · have hfun : (fun a => f1ZProd m1 m2 (F a) (G a) d q.1 q.2) =
                    fun a => ∑ l' ∈ Finset.range ((m1 + m2 - d).toNat + 1),
                      ∑ s ∈ Finset.range ((m1 + m2 - d).toNat + 1 - l'),
                        f1MultiSum ((m1 + m2 - d).toNat - l' - s) fun α =>
                          ((f1MultiFact α : ℂ))⁻¹ *
                            f1IterP α (fun z => F a (m1 - (l' : ℤ)) z.1 z.2) q *
                            f1IterY α (fun z => G a (m2 - (s : ℤ)) z.1 z.2) q := by
                  ext a; unfold f1ZProd f1OfDrop; rw [ite_eq_left hdle]; rfl
                rw [hfun]
                have hsec : AnalyticAt ℂ (fun a : ℂ => (a, q)) 0 := analyticAt_id.prod analyticAt_const
                refine Finset.analyticAt_fun_sum _ fun l' _ => Finset.analyticAt_fun_sum _ fun s _ =>
                  Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ => ?_
                exact (analyticAt_const.mul ((s7JointIterP_analyticOnNhd _ Metric.isOpen_ball hU (hF.2.2.2.2 l').1
                  (0, q) ⟨h0mem, hq⟩).comp (f := fun a : ℂ => (a, q)) hsec)).mul
                  ((s7JointIterY_analyticOnNhd _ Metric.isOpen_ball hU (hG.2.2.2.2 s).1
                    (0, q) ⟨h0mem, hq⟩).comp (f := fun a : ℂ => (a, q)) hsec)
              · have hfun : (fun a => f1ZProd m1 m2 (F a) (G a) d q.1 q.2) = fun _ => 0 := by
                  ext a; unfold f1ZProd f1OfDrop; rw [ite_eq_right hdle]
                rw [hfun]; exact analyticAt_const
            have h1a := hProd_anaAt 1 m B A hB.1 hA
            have h2a := hProd_anaAt m 1 A B hA hB.1
            unfold f4ParamJet; rw [s7JetCoeff_ofCoeffs N (r + 1) hk]
            rw [iteratedDeriv_succ', hev_der.iteratedDeriv_eq r]
            unfold f1ZComm f1ZSub
            rw [iteratedDeriv_fun_sub (h1a.contDiffAt.of_le le_top) (h2a.contDiffAt.of_le le_top)]
            have hP1 := (s7JetEqOn_iff_coeff r U _ _).mp (s7ParamJet_ZProd hRa hU r 1 m B A hB.1 hA) r le_rfl d q hq
            have hP2 := (s7JetEqOn_iff_coeff r U _ _).mp (s7ParamJet_ZProd hRa hU r m 1 A B hA hB.1) r le_rfl d q hq
            conv at hP1 => lhs; unfold f4ParamJet
            conv at hP1 => rhs; unfold f1JetProd
            conv at hP2 => lhs; unfold f4ParamJet
            conv at hP2 => rhs; unfold f1JetProd
            rw [s7JetCoeff_ofCoeffs r r le_rfl, s7JetCoeff_ofCoeffs r r le_rfl] at hP1 hP2
            rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_assoc, mul_sub, hP1, hP2]
            rw [s7FundAdCoeff_succ]; unfold f1ZSmul; dsimp only
            apply congrArg (fun x => (((r + 1 : ℕ) : ℂ))⁻¹ * x)
            -- Reindex the second sum `j ↦ r - j` to combine into `∑_{j=0}^r [b_j, g_{r-j}]`!
            have hS1 : (∑ j ∈ Finset.range (r + 1),
                  f1ZProd 1 m (f1JetCoeff r j (f4ParamJet r 0 B)) (f1JetCoeff r (r - j) (f4ParamJet r 0 A)) d q.1 q.2) =
                ∑ j ∈ Finset.range (r + 1), f1ZProd 1 m (b j) (s7FundAdCoeff b m P0 (r - j)) d q.1 q.2 := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hBj : f1ZEqOn U (f1JetCoeff r j (f4ParamJet r 0 B)) (b j) := fun e z _ => by
                unfold f4ParamJet; rw [s7JetCoeff_ofCoeffs r j hjr]
              have hAj : f1ZEqOn U (f1JetCoeff r (r - j) (f4ParamJet r 0 A)) (s7FundAdCoeff b m P0 (r - j)) := fun e z hz => by
                have h1 := ih (r - j) (by omega) (by omega) e z hz
                unfold f4ParamJet at h1 ⊢; rw [s7JetCoeff_ofCoeffs r (r - j) (by omega)]; rw [s7JetCoeff_ofCoeffs N (r - j) (by omega)] at h1
                exact h1
              exact hZP.1 U hU 1 m _ _ _ _ hBj hAj d q hq
            have hS2 : (∑ j ∈ Finset.range (r + 1),
                  f1ZProd m 1 (f1JetCoeff r j (f4ParamJet r 0 A)) (f1JetCoeff r (r - j) (f4ParamJet r 0 B)) d q.1 q.2) =
                ∑ j ∈ Finset.range (r + 1), f1ZProd m 1 (s7FundAdCoeff b m P0 (r - j)) (b j) d q.1 q.2 := by
              rw [← Finset.sum_range_reflect]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              rw [Nat.add_sub_cancel, show r - (r - j) = j by omega]
              have hBj : f1ZEqOn U (f1JetCoeff r j (f4ParamJet r 0 B)) (b j) := fun e z _ => by
                unfold f4ParamJet; rw [s7JetCoeff_ofCoeffs r j hjr]
              have hAj : f1ZEqOn U (f1JetCoeff r (r - j) (f4ParamJet r 0 A)) (s7FundAdCoeff b m P0 (r - j)) := fun e z hz => by
                have h1 := ih (r - j) (by omega) (by omega) e z hz
                unfold f4ParamJet at h1 ⊢; rw [s7JetCoeff_ofCoeffs r (r - j) (by omega)]; rw [s7JetCoeff_ofCoeffs N (r - j) (by omega)] at h1
                exact h1
              exact hZP.1 U hU m 1 _ _ _ _ hAj hBj d q hq
            rw [hS1, hS2, ← Finset.sum_sub_distrib]
            rfl
          · have hL0 := (s7ParamJet_formalAnalytic hRa N hA (r + 1) hk).2.2.1 d (by omega) q hq
            have hR0 := (s7FundAdCoeff_analytic hF1 hU hUc hb_ana hP0 (r + 1)).1 d (by omega) q hq
            rw [hL0, hR0]
    rw [s7JetEqOn_iff_coeff]
    intro k hk d q hq
    rw [hCoeff k hk d q hq, (s7JetEqOn_iff_coeff N U _ _).mp hAdEq k hk d q hq, s7JetCoeff_ofCoeffs N k hk]
  exact ⟨fun k => ⟨hb_ana k, hb_skew k⟩, hUN_A, hUN_0, hUN_ode, hUN_unit, hMag, hJetAgree⟩



/-- Main theorem: `T_f_7_fund_unit_v1`. -/
theorem S_f_7_fund_unit_v1_v1
    (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1) :
    T_f_7_fund_unit_v1 :=
  ⟨s7Clause3 hF1 hBCH,
   fun _ _ _ N m n F G hr hU hF hG => s7ParamJet_ZProd hr hU N m n F G hF hG,
   fun _ _ _ N m F hr hU hUc hF => s7ParamJet_ZAdjoint hr hU hUc N m F hF,
   fun _ _ _ N _ _ hr hF => s7ParamJet_formalAnalytic hr N hF,
   fun _ _ _ _ hRa hB k => s7TaylorCoeff_isAnalytic hRa hB k,
   fun _ _ _ _ hU hUc hL hR hR0 hLR => s7Jet_right_inv_of_left_inv hF1 hBCH hU hUc hL hR hR0 hLR,
   fun _ _ m b P hU hUc hb hbskew hP =>
     ⟨s7FundAdCoeff b m P, by rw [s7FundAdCoeff], fun r => s7FundAdCoeff_succ b m P r,
      s7FundAdCoeff_analytic hF1 hU hUc hb hP,
      s7FundUnit_ad_eq_coeffs hF1 hBCH hU hUc hb hbskew hP⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards
