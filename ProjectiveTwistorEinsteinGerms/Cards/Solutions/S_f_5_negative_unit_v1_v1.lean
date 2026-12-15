module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_star_primitive
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_5_negative_unit_v1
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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

/-!
# Proof of Lemma F.5 Negative-Order Analytic Unit Evolution (`S_f_5_negative_unit_v1_v1`)
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators Topology
open Complex


/-! ### Part A: Phase-Space Directional Derivatives, Schwarz Symmetry, 6D Cauchy, Combinatorics -/

private def s4DirY (i : Fin 3) : F1PhasePt := (Pi.single i 1, 0)
private def s4DirP (i : Fin 3) : F1PhasePt := (0, Pi.single i 1)
private def s4DirD (v : F1PhasePt) (f : F1PhasePt → ℂ) (q : F1PhasePt) : ℂ := fderiv ℂ f q v

private theorem s4DY_eq (i : Fin 3) : f1DY i = s4DirD (s4DirY i) := rfl
private theorem s4DP_eq (i : Fin 3) : f1DP i = s4DirD (s4DirP i) := rfl

private theorem s4Mul_le_one {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_right ha hb0).trans (by linarith)

private theorem s4Integral_pow (n : ℕ) : (∫ s in (0 : ℝ)..1, s ^ n) = 1 / ((n + 1 : ℕ) : ℝ) := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => t ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (x ^ n) x := by
    intro x _
    convert (hasDerivAt_pow (n + 1) x).div_const ((n + 1 : ℕ) : ℝ) using 1
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel]
    exact (mul_div_cancel_left₀ _ hne).symm
  have hint : IntervalIntegrable (fun t : ℝ => t ^ n) MeasureTheory.volume 0 1 :=
    (continuous_pow n).continuousOn.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    one_pow, zero_pow (Nat.succ_ne_zero n), zero_div, sub_zero]

private theorem s4DirD_analyticAt (v : F1PhasePt) {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : AnalyticAt ℂ f q) : AnalyticAt ℂ (s4DirD v f) q :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hf.fderiv

private theorem s4DirD_analyticOnNhd (v : F1PhasePt) {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (s4DirD v f) U :=
  fun q hq => s4DirD_analyticAt v (hf q hq)

private theorem s4DirD_iter_analyticOnNhd (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt}
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ ((s4DirD v)^[n] f) U := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (s4DirD_analyticOnNhd v hf)

private theorem s4IterY_analyticOnNhd (α : Fin 3 → ℕ) {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (f1IterY α f) U :=
  s4DirD_iter_analyticOnNhd (s4DirY 2) (α 2)
    (s4DirD_iter_analyticOnNhd (s4DirY 1) (α 1)
      (s4DirD_iter_analyticOnNhd (s4DirY 0) (α 0) hf))

private theorem s4IterP_analyticOnNhd (β : Fin 3 → ℕ) {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (f1IterP β f) U :=
  s4DirD_iter_analyticOnNhd (s4DirP 2) (β 2)
    (s4DirD_iter_analyticOnNhd (s4DirP 1) (β 1)
      (s4DirD_iter_analyticOnNhd (s4DirP 0) (β 0) hf))

private theorem s4IterYP_analyticOnNhd (α β : Fin 3 → ℕ) {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (f4IterYP α β f) U :=
  s4IterP_analyticOnNhd β (s4IterY_analyticOnNhd α hf)

private theorem s4DirD_congr (v : F1PhasePt) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn (s4DirD v f) (s4DirD v g) U := by
  intro q hq
  have hev : f =ᶠ[𝓝 q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) hev.fderiv_eq

private theorem s4DirD_iter_congr (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn ((s4DirD v)^[n] f) ((s4DirD v)^[n] g) U := by
  induction n generalizing f g with
  | zero => exact hfg
  | succ n ih =>
    intro q hq
    simp only [Function.iterate_succ_apply]
    exact ih (s4DirD_congr v hU hfg) hq

private theorem s4IterY_congr (α : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn (f1IterY α f) (f1IterY α g) U :=
  s4DirD_iter_congr (s4DirY 2) (α 2) hU
    (s4DirD_iter_congr (s4DirY 1) (α 1) hU (s4DirD_iter_congr (s4DirY 0) (α 0) hU hfg))

private theorem s4IterP_congr (β : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn (f1IterP β f) (f1IterP β g) U :=
  s4DirD_iter_congr (s4DirP 2) (β 2) hU
    (s4DirD_iter_congr (s4DirP 1) (β 1) hU (s4DirD_iter_congr (s4DirP 0) (β 0) hU hfg))

private theorem s4IterYP_congr (α β : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn (f4IterYP α β f) (f4IterYP α β g) U :=
  s4IterP_congr β hU (s4IterY_congr α hU hfg)

private theorem s4DirD_add (v : F1PhasePt) {f g : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : AnalyticAt ℂ f q) (hg : AnalyticAt ℂ g q) :
    s4DirD v (fun z => f z + g z) q = s4DirD v f q + s4DirD v g q := by
  unfold s4DirD
  rw [fderiv_fun_add hf.differentiableAt hg.differentiableAt, FunLike.coe_add, Pi.add_apply]

private theorem s4DirD_smul (v : F1PhasePt) (c : ℂ) {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : AnalyticAt ℂ f q) :
    s4DirD v (fun z => c * f z) q = c * s4DirD v f q := by
  unfold s4DirD
  rw [fderiv_const_mul hf.differentiableAt]; simp

private theorem s4DirD_const (v : F1PhasePt) (c : ℂ) (q : F1PhasePt) :
    s4DirD v (fun _ => c) q = 0 := by
  unfold s4DirD; rw [fderiv_const_apply]; rfl

private theorem s4DirD_mul (v : F1PhasePt) {f g : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : AnalyticAt ℂ f q) (hg : AnalyticAt ℂ g q) :
    s4DirD v (fun z => f z * g z) q = s4DirD v f q * g q + f q * s4DirD v g q := by
  have h := (hf.differentiableAt.hasFDerivAt.mul hg.differentiableAt.hasFDerivAt).fderiv
  unfold s4DirD
  change (fderiv ℂ (f * g) q) v = _
  rw [h]; simp [add_comm, mul_comm]

private theorem s4DirD_iter_add (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    ∀ q ∈ U, (s4DirD v)^[n] (fun z => f z + g z) q = (s4DirD v)^[n] f q + (s4DirD v)^[n] g q := by
  induction n generalizing f g with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro q hq
    simp only [Function.iterate_succ_apply]
    have hEq : Set.EqOn (s4DirD v (fun z => f z + g z)) (fun z => s4DirD v f z + s4DirD v g z) U :=
      fun z hz => s4DirD_add v (hf z hz) (hg z hz)
    rw [s4DirD_iter_congr v n hU hEq hq]
    exact ih (s4DirD_analyticOnNhd v hf) (s4DirD_analyticOnNhd v hg) q hq

private theorem s4DirD_iter_smul (v : F1PhasePt) (n : ℕ) (c : ℂ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ q ∈ U, (s4DirD v)^[n] (fun z => c * f z) q = c * (s4DirD v)^[n] f q := by
  induction n generalizing f with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro q hq
    simp only [Function.iterate_succ_apply]
    have hEq : Set.EqOn (s4DirD v (fun z => c * f z)) (fun z => c * s4DirD v f z) U :=
      fun z hz => s4DirD_smul v c (hf z hz)
    rw [s4DirD_iter_congr v n hU hEq hq]
    exact ih (s4DirD_analyticOnNhd v hf) q hq

private theorem s4DirD_iter_zero (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) :
    ∀ q ∈ U, (s4DirD v)^[n] (fun _ => (0 : ℂ)) q = 0 := by
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro q hq
    simp only [Function.iterate_succ_apply]
    have hEq : Set.EqOn (s4DirD v (fun _ => (0 : ℂ))) (fun _ => (0 : ℂ)) U :=
      fun z _ => s4DirD_const v 0 z
    rw [s4DirD_iter_congr v n hU hEq hq]
    exact ih q hq

private theorem s4IterY_add (α : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    ∀ q ∈ U, f1IterY α (fun z => f z + g z) q = f1IterY α f q + f1IterY α g q := by
  intro q hq; unfold f1IterY; simp only [s4DY_eq]
  have h0 : Set.EqOn ((s4DirD (s4DirY 0))^[α 0] (fun z => f z + g z))
      (fun z => (s4DirD (s4DirY 0))^[α 0] f z + (s4DirD (s4DirY 0))^[α 0] g z) U :=
    fun z hz => s4DirD_iter_add (s4DirY 0) (α 0) hU hf hg z hz
  have hf0 := s4DirD_iter_analyticOnNhd (s4DirY 0) (α 0) hf
  have hg0 := s4DirD_iter_analyticOnNhd (s4DirY 0) (α 0) hg
  have h1 : Set.EqOn ((s4DirD (s4DirY 1))^[α 1] ((s4DirD (s4DirY 0))^[α 0] (fun z => f z + g z)))
      (fun z => (s4DirD (s4DirY 1))^[α 1] ((s4DirD (s4DirY 0))^[α 0] f) z +
        (s4DirD (s4DirY 1))^[α 1] ((s4DirD (s4DirY 0))^[α 0] g) z) U := fun z hz => by
    rw [s4DirD_iter_congr (s4DirY 1) (α 1) hU h0 hz]
    exact s4DirD_iter_add (s4DirY 1) (α 1) hU hf0 hg0 z hz
  rw [s4DirD_iter_congr (s4DirY 2) (α 2) hU h1 hq]
  exact s4DirD_iter_add (s4DirY 2) (α 2) hU
    (s4DirD_iter_analyticOnNhd (s4DirY 1) (α 1) hf0)
    (s4DirD_iter_analyticOnNhd (s4DirY 1) (α 1) hg0) q hq

private theorem s4IterY_smul (α : Fin 3 → ℕ) (c : ℂ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ q ∈ U, f1IterY α (fun z => c * f z) q = c * f1IterY α f q := by
  intro q hq; unfold f1IterY; simp only [s4DY_eq]
  have h0 : Set.EqOn ((s4DirD (s4DirY 0))^[α 0] (fun z => c * f z))
      (fun z => c * (s4DirD (s4DirY 0))^[α 0] f z) U :=
    fun z hz => s4DirD_iter_smul (s4DirY 0) (α 0) c hU hf z hz
  have hf0 := s4DirD_iter_analyticOnNhd (s4DirY 0) (α 0) hf
  have h1 : Set.EqOn ((s4DirD (s4DirY 1))^[α 1] ((s4DirD (s4DirY 0))^[α 0] (fun z => c * f z)))
      (fun z => c * (s4DirD (s4DirY 1))^[α 1] ((s4DirD (s4DirY 0))^[α 0] f) z) U := fun z hz => by
    rw [s4DirD_iter_congr (s4DirY 1) (α 1) hU h0 hz]
    exact s4DirD_iter_smul (s4DirY 1) (α 1) c hU hf0 z hz
  rw [s4DirD_iter_congr (s4DirY 2) (α 2) hU h1 hq]
  exact s4DirD_iter_smul (s4DirY 2) (α 2) c hU (s4DirD_iter_analyticOnNhd (s4DirY 1) (α 1) hf0) q hq

private theorem s4IterY_zero (α : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U) :
    ∀ q ∈ U, f1IterY α (fun _ => (0 : ℂ)) q = 0 := by
  intro q hq; unfold f1IterY; simp only [s4DY_eq]
  have h0 : Set.EqOn ((s4DirD (s4DirY 0))^[α 0] (fun _ => (0 : ℂ))) (fun _ => (0 : ℂ)) U :=
    fun z hz => s4DirD_iter_zero (s4DirY 0) (α 0) hU z hz
  have h1 : Set.EqOn ((s4DirD (s4DirY 1))^[α 1] ((s4DirD (s4DirY 0))^[α 0] (fun _ => (0 : ℂ)))) (fun _ => (0 : ℂ)) U :=
    fun z hz => by rw [s4DirD_iter_congr (s4DirY 1) (α 1) hU h0 hz]; exact s4DirD_iter_zero (s4DirY 1) (α 1) hU z hz
  rw [s4DirD_iter_congr (s4DirY 2) (α 2) hU h1 hq]
  exact s4DirD_iter_zero (s4DirY 2) (α 2) hU q hq

private theorem s4IterP_add (β : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    ∀ q ∈ U, f1IterP β (fun z => f z + g z) q = f1IterP β f q + f1IterP β g q := by
  intro q hq; unfold f1IterP; simp only [s4DP_eq]
  have h0 : Set.EqOn ((s4DirD (s4DirP 0))^[β 0] (fun z => f z + g z))
      (fun z => (s4DirD (s4DirP 0))^[β 0] f z + (s4DirD (s4DirP 0))^[β 0] g z) U :=
    fun z hz => s4DirD_iter_add (s4DirP 0) (β 0) hU hf hg z hz
  have hf0 := s4DirD_iter_analyticOnNhd (s4DirP 0) (β 0) hf
  have hg0 := s4DirD_iter_analyticOnNhd (s4DirP 0) (β 0) hg
  have h1 : Set.EqOn ((s4DirD (s4DirP 1))^[β 1] ((s4DirD (s4DirP 0))^[β 0] (fun z => f z + g z)))
      (fun z => (s4DirD (s4DirP 1))^[β 1] ((s4DirD (s4DirP 0))^[β 0] f) z +
        (s4DirD (s4DirP 1))^[β 1] ((s4DirD (s4DirP 0))^[β 0] g) z) U := fun z hz => by
    rw [s4DirD_iter_congr (s4DirP 1) (β 1) hU h0 hz]
    exact s4DirD_iter_add (s4DirP 1) (β 1) hU hf0 hg0 z hz
  rw [s4DirD_iter_congr (s4DirP 2) (β 2) hU h1 hq]
  exact s4DirD_iter_add (s4DirP 2) (β 2) hU
    (s4DirD_iter_analyticOnNhd (s4DirP 1) (β 1) hf0)
    (s4DirD_iter_analyticOnNhd (s4DirP 1) (β 1) hg0) q hq

private theorem s4IterP_smul (β : Fin 3 → ℕ) (c : ℂ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ q ∈ U, f1IterP β (fun z => c * f z) q = c * f1IterP β f q := by
  intro q hq; unfold f1IterP; simp only [s4DP_eq]
  have h0 : Set.EqOn ((s4DirD (s4DirP 0))^[β 0] (fun z => c * f z))
      (fun z => c * (s4DirD (s4DirP 0))^[β 0] f z) U :=
    fun z hz => s4DirD_iter_smul (s4DirP 0) (β 0) c hU hf z hz
  have hf0 := s4DirD_iter_analyticOnNhd (s4DirP 0) (β 0) hf
  have h1 : Set.EqOn ((s4DirD (s4DirP 1))^[β 1] ((s4DirD (s4DirP 0))^[β 0] (fun z => c * f z)))
      (fun z => c * (s4DirD (s4DirP 1))^[β 1] ((s4DirD (s4DirP 0))^[β 0] f) z) U := fun z hz => by
    rw [s4DirD_iter_congr (s4DirP 1) (β 1) hU h0 hz]
    exact s4DirD_iter_smul (s4DirP 1) (β 1) c hU hf0 z hz
  rw [s4DirD_iter_congr (s4DirP 2) (β 2) hU h1 hq]
  exact s4DirD_iter_smul (s4DirP 2) (β 2) c hU (s4DirD_iter_analyticOnNhd (s4DirP 1) (β 1) hf0) q hq

private theorem s4IterP_zero (β : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U) :
    ∀ q ∈ U, f1IterP β (fun _ => (0 : ℂ)) q = 0 := by
  intro q hq; unfold f1IterP; simp only [s4DP_eq]
  have h0 : Set.EqOn ((s4DirD (s4DirP 0))^[β 0] (fun _ => (0 : ℂ))) (fun _ => (0 : ℂ)) U :=
    fun z hz => s4DirD_iter_zero (s4DirP 0) (β 0) hU z hz
  have h1 : Set.EqOn ((s4DirD (s4DirP 1))^[β 1] ((s4DirD (s4DirP 0))^[β 0] (fun _ => (0 : ℂ)))) (fun _ => (0 : ℂ)) U :=
    fun z hz => by rw [s4DirD_iter_congr (s4DirP 1) (β 1) hU h0 hz]; exact s4DirD_iter_zero (s4DirP 1) (β 1) hU z hz
  rw [s4DirD_iter_congr (s4DirP 2) (β 2) hU h1 hq]
  exact s4DirD_iter_zero (s4DirP 2) (β 2) hU q hq

private theorem s4IterYP_add (α β : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    ∀ q ∈ U, f4IterYP α β (fun z => f z + g z) q = f4IterYP α β f q + f4IterYP α β g q := by
  intro q hq; unfold f4IterYP
  have hY : Set.EqOn (f1IterY α (fun z => f z + g z)) (fun z => f1IterY α f z + f1IterY α g z) U :=
    fun z hz => s4IterY_add α hU hf hg z hz
  rw [s4IterP_congr β hU hY hq]
  exact s4IterP_add β hU (s4IterY_analyticOnNhd α hf) (s4IterY_analyticOnNhd α hg) q hq

private theorem s4IterYP_smul (α β : Fin 3 → ℕ) (c : ℂ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ q ∈ U, f4IterYP α β (fun z => c * f z) q = c * f4IterYP α β f q := by
  intro q hq; unfold f4IterYP
  have hY : Set.EqOn (f1IterY α (fun z => c * f z)) (fun z => c * f1IterY α f z) U :=
    fun z hz => s4IterY_smul α c hU hf z hz
  rw [s4IterP_congr β hU hY hq]
  exact s4IterP_smul β c hU (s4IterY_analyticOnNhd α hf) q hq

private theorem s4IterYP_zero (α β : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U) :
    ∀ q ∈ U, f4IterYP α β (fun _ => (0 : ℂ)) q = 0 := by
  intro q hq; unfold f4IterYP
  have hY : Set.EqOn (f1IterY α (fun _ => (0 : ℂ))) (fun _ => (0 : ℂ)) U :=
    fun z hz => s4IterY_zero α hU z hz
  rw [s4IterP_congr β hU hY hq]
  exact s4IterP_zero β hU q hq

/-- Schwarz symmetry: directional derivatives in any finite-dimensional complex normed space commute on analytic functions. -/
private theorem s4FDeriv_dir_comm {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (u v : V) {U : Set V} {f : V → ℂ} (hf : AnalyticOnNhd ℂ f U) {q : V} (hq : q ∈ U) :
    fderiv ℂ (fun z => fderiv ℂ f z v) q u = fderiv ℂ (fun z => fderiv ℂ f z u) q v := by
  have hreg : ∀ᶠ y in 𝓝 q, HasFDerivAt f (fderiv ℂ f y) y :=
    (hf q hq).eventually_analyticAt.mono fun _ hy => hy.differentiableAt.hasFDerivAt
  have h2 := (hf q hq).fderiv.differentiableAt.hasFDerivAt
  have hL : fderiv ℂ (fun z => fderiv ℂ f z v) q u = fderiv ℂ (fderiv ℂ f) q u v := by
    have hcomp := (ContinuousLinearMap.apply ℂ ℂ v).hasFDerivAt.comp q h2
    exact congrArg (fun L : V →L[ℂ] ℂ => L u) hcomp.fderiv
  have hR : fderiv ℂ (fun z => fderiv ℂ f z u) q v = fderiv ℂ (fderiv ℂ f) q v u := by
    have hcomp := (ContinuousLinearMap.apply ℂ ℂ u).hasFDerivAt.comp q h2
    exact congrArg (fun L : V →L[ℂ] ℂ => L v) hcomp.fderiv
  rw [hL, hR]
  exact second_derivative_symmetric_of_eventually hreg h2 u v

/-- Joint directional derivative along `(0, v)` equals the fixed-parameter directional derivative. -/
private theorem s4JointDirD_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : F1PhasePt) {Ω : Set E} {U : Set F1PhasePt} {F : E × F1PhasePt → ℂ}
    (hF : AnalyticOnNhd ℂ F (Ω ×ˢ U)) {μ : E} {q : F1PhasePt} (hμ : μ ∈ Ω) (hq : q ∈ U) :
    s4DirD v (fun z => F (μ, z)) q = fderiv ℂ F (μ, q) (0, v) := by
  have hdiff : HasFDerivAt F (fderiv ℂ F (μ, q)) (μ, q) := (hF (μ, q) ⟨hμ, hq⟩).differentiableAt.hasFDerivAt
  have hι : HasFDerivAt (fun z : F1PhasePt => (μ, z)) (ContinuousLinearMap.inr ℂ E F1PhasePt) q :=
    (hasFDerivAt_const μ q).prodMk (hasFDerivAt_id q)
  exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) (hdiff.comp q hι).fderiv

private theorem s4JointDirD_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : F1PhasePt) {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {F : E × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (Ω ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => s4DirD v (fun z => F (x.1, z)) x.2) (Ω ×ˢ U) := by
  have hG : AnalyticOnNhd ℂ (fun x : E × F1PhasePt => fderiv ℂ F x (0, v)) (Ω ×ˢ U) :=
    fun x hx => ((ContinuousLinearMap.apply ℂ ℂ ((0 : E), v)).analyticAt _).comp (hF x hx).fderiv
  intro x hx
  have heq : (fun y : E × F1PhasePt => s4DirD v (fun z => F (y.1, z)) y.2) =ᶠ[𝓝 x]
      fun y : E × F1PhasePt => fderiv ℂ F y (0, v) := by
    filter_upwards [(hΩ.prod hU).mem_nhds hx] with y hy
    exact s4JointDirD_eq v hF hy.1 hy.2
  exact (hG x hx).congr heq.symm

private theorem s4JointDirD_iter_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : F1PhasePt) (n : ℕ) {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {F : E × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (Ω ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => (s4DirD v)^[n] (fun z => F (x.1, z)) x.2) (Ω ×ˢ U) := by
  induction n generalizing F with
  | zero => exact hF
  | succ n ih =>
    have h1 := s4JointDirD_analyticOnNhd v hΩ hU hF
    simpa only [Function.iterate_succ_apply] using ih h1

private theorem s4JointIterY_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α : Fin 3 → ℕ) {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {F : E × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (Ω ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => f1IterY α (fun z => F (x.1, z)) x.2) (Ω ×ˢ U) :=
  s4JointDirD_iter_analyticOnNhd (s4DirY 2) (α 2) hΩ hU
    (s4JointDirD_iter_analyticOnNhd (s4DirY 1) (α 1) hΩ hU
      (s4JointDirD_iter_analyticOnNhd (s4DirY 0) (α 0) hΩ hU hF))

private theorem s4JointIterP_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (β : Fin 3 → ℕ) {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {F : E × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (Ω ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => f1IterP β (fun z => F (x.1, z)) x.2) (Ω ×ˢ U) :=
  s4JointDirD_iter_analyticOnNhd (s4DirP 2) (β 2) hΩ hU
    (s4JointDirD_iter_analyticOnNhd (s4DirP 1) (β 1) hΩ hU
      (s4JointDirD_iter_analyticOnNhd (s4DirP 0) (β 0) hΩ hU hF))

private theorem s4JointIterYP_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α β : Fin 3 → ℕ) {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {F : E × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (Ω ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => f4IterYP α β (fun z => F (x.1, z)) x.2) (Ω ×ˢ U) :=
  s4JointIterP_analyticOnNhd β hΩ hU (s4JointIterY_analyticOnNhd α hΩ hU hF)

/-! #### 1D and 6D Cauchy Inequalities -/

private theorem s4DirD_iter_eq_iteratedDeriv (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt}
    (hU : IsOpen U) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ q ∈ U, (s4DirD v)^[n] f q = iteratedDeriv n (fun t : ℂ => f (q + t • v)) 0 := by
  induction n generalizing f with
  | zero => intro q _; simp
  | succ n ih =>
    intro q hq
    rw [Function.iterate_succ_apply, ih (s4DirD_analyticOnNhd v hf) q hq, iteratedDeriv_succ']
    have hlin : ∀ z : F1PhasePt, HasDerivAt (fun t : ℂ => z + t • v) v 0 := fun z => by
      let L : ℂ →L[ℂ] F1PhasePt := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v
      have hL := ((L.hasFDerivAt (x := (0 : ℂ))).const_add z).hasDerivAt
      have h1 : (fun t : ℂ => z + L t) = fun t => z + t • v := funext fun t => by simp [L]
      have h2 : L 1 = v := by simp [L]
      rwa [h1, h2] at hL
    have hev : (fun t : ℂ => s4DirD v f (q + t • v)) =ᶠ[𝓝 (0 : ℂ)]
        fun t : ℂ => deriv (fun τ : ℂ => f (q + τ • v)) t := by
      have hopen : IsOpen {t : ℂ | q + t • v ∈ U} :=
        hU.preimage (continuous_const.add (continuous_id.smul continuous_const))
      filter_upwards [hopen.mem_nhds (by simpa using hq)] with t ht
      have h1 : HasDerivAt (fun τ : ℂ => q + τ • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add q
      exact ((hf (q + t • v) ht).differentiableAt.hasFDerivAt.comp_hasDerivAt t h1).deriv.symm
    exact hev.iteratedDeriv_eq n

private theorem s4Cauchy_1D_dir (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) {q : F1PhasePt} {r M : ℝ}
    (hr : 0 < r) (hsub : ∀ t ∈ Metric.closedBall (0 : ℂ) r, q + t • v ∈ U)
    (hbound : ∀ t ∈ Metric.closedBall (0 : ℂ) r, ‖f (q + t • v)‖ ≤ M) :
    ‖(s4DirD v)^[n] f q‖ ≤ M * (n.factorial : ℝ) / r ^ n := by
  have hq : q ∈ U := by simpa using hsub 0 (Metric.mem_closedBall_self hr.le)
  rw [s4DirD_iter_eq_iteratedDeriv v n hU hf q hq]
  have hdiff : DiffContOnCl ℂ (fun t : ℂ => f (q + t • v)) (Metric.ball 0 r) := by
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have hmem : q + t • v ∈ U := hsub t (Metric.ball_subset_closedBall ht)
      exact ((hf (q + t • v) hmem).differentiableAt.comp t
        ((differentiableAt_const q).add ((differentiableAt_id).smul_const v))).differentiableWithinAt
    · have hcl : closure (Metric.ball (0 : ℂ) r) = Metric.closedBall 0 r := closure_ball 0 hr.ne'
      rw [hcl] at ht
      have hmap : Continuous (fun τ : ℂ => q + τ • v) := continuous_const.add (continuous_id.smul continuous_const)
      exact (ContinuousAt.comp (g := f) (f := fun τ : ℂ => q + τ • v)
        (hf (q + t • v) (hsub t ht)).continuousAt hmap.continuousAt).continuousWithinAt
  have hnorm := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hdiff
    (fun t ht => hbound t (Metric.sphere_subset_closedBall ht))
  exact hnorm.trans_eq (by ring)

private theorem s4Mem_closedBall_fin3 {x c : F1Coord} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i : Fin 3, dist (x i) (c i) ≤ r) : x ∈ Metric.closedBall c r := by
  rw [Metric.mem_closedBall, dist_pi_le_iff hr]; exact h

private theorem s4Cauchy_Y {U : Set F1PhasePt} (hU : IsOpen U) {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) {q : F1PhasePt} {rY M : ℝ} (hrY : 0 < rY)
    (hsub : ∀ y ∈ Metric.closedBall q.1 rY, (y, q.2) ∈ U)
    (hbound : ∀ y ∈ Metric.closedBall q.1 rY, ‖f (y, q.2)‖ ≤ M) (α : Fin 3 → ℕ) :
    ‖f1IterY α f q‖ ≤ M * (f1MultiFact α : ℝ) / rY ^ (f4MultiLen α) := by
  have hstep : ∀ (i : Fin 3) (n : ℕ) (g : F1PhasePt → ℂ) (B : ℝ),
      AnalyticOnNhd ℂ g U →
      (∀ y ∈ Metric.closedBall q.1 rY, (∀ j : Fin 3, j ≠ i → y j = q.1 j) →
        ‖g (y, q.2)‖ ≤ B) →
      ∀ y ∈ Metric.closedBall q.1 rY, (∀ j : Fin 3, j ≠ i → y j = q.1 j) →
        y i = q.1 i → ‖(s4DirD (s4DirY i))^[n] g (y, q.2)‖ ≤ B * (n.factorial : ℝ) / rY ^ n := by
    intro i n g B hg hBg y _ hyj hyi
    refine s4Cauchy_1D_dir (s4DirY i) n hU hg hrY ?_ ?_
    · intro t ht
      have hmem : y + t • (Pi.single i 1 : F1Coord) ∈ Metric.closedBall q.1 rY := by
        refine s4Mem_closedBall_fin3 hrY.le fun j => ?_
        by_cases hji : j = i
        · subst hji; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, hyi]
          simpa [dist_eq_norm] using Metric.mem_closedBall.mp ht
        · simp [Pi.single_eq_of_ne hji, hyj j hji, hrY.le]
      simpa [s4DirY, Prod.mk_add_mk, Prod.smul_mk] using hsub _ hmem
    · intro t ht
      have hmem : y + t • (Pi.single i 1 : F1Coord) ∈ Metric.closedBall q.1 rY := by
        refine s4Mem_closedBall_fin3 hrY.le fun j => ?_
        by_cases hji : j = i
        · subst hji; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, hyi]
          simpa [dist_eq_norm] using Metric.mem_closedBall.mp ht
        · simp [Pi.single_eq_of_ne hji, hyj j hji, hrY.le]
      have hother : ∀ j : Fin 3, j ≠ i → (y + t • (Pi.single i 1 : F1Coord)) j = q.1 j := fun j hj => by
        simp [Pi.single_eq_of_ne hj, hyj j hj]
      simpa [s4DirY, Prod.mk_add_mk, Prod.smul_mk] using hBg _ hmem hother
  have h0 : ∀ y ∈ Metric.closedBall q.1 rY, y 0 = q.1 0 →
      ‖(s4DirD (s4DirY 0))^[α 0] f (y, q.2)‖ ≤ M * ((α 0).factorial : ℝ) / rY ^ (α 0) := by
    intro y hy hy0
    refine s4Cauchy_1D_dir (s4DirY 0) (α 0) hU hf hrY ?_ ?_
    · intro t ht
      have hmem : y + t • (Pi.single 0 1 : F1Coord) ∈ Metric.closedBall q.1 rY := by
        refine s4Mem_closedBall_fin3 hrY.le fun j => ?_
        by_cases hj : j = 0
        · subst hj; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, hy0]
          simpa [dist_eq_norm] using Metric.mem_closedBall.mp ht
        · simpa [Pi.single_eq_of_ne hj] using (dist_pi_le_iff hrY.le).mp (Metric.mem_closedBall.mp hy) j
      simpa [s4DirY, Prod.mk_add_mk, Prod.smul_mk] using hsub _ hmem
    · intro t ht
      have hmem : y + t • (Pi.single 0 1 : F1Coord) ∈ Metric.closedBall q.1 rY := by
        refine s4Mem_closedBall_fin3 hrY.le fun j => ?_
        by_cases hj : j = 0
        · subst hj; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, hy0]
          simpa [dist_eq_norm] using Metric.mem_closedBall.mp ht
        · simpa [Pi.single_eq_of_ne hj] using (dist_pi_le_iff hrY.le).mp (Metric.mem_closedBall.mp hy) j
      simpa [s4DirY, Prod.mk_add_mk, Prod.smul_mk] using hbound _ hmem
  have h1 : ∀ y ∈ Metric.closedBall q.1 rY, y 0 = q.1 0 → y 1 = q.1 1 →
      ‖(s4DirD (s4DirY 1))^[α 1] ((s4DirD (s4DirY 0))^[α 0] f) (y, q.2)‖ ≤
        (M * ((α 0).factorial : ℝ) / rY ^ (α 0)) * ((α 1).factorial : ℝ) / rY ^ (α 1) := by
    intro y hy hy0 hy1
    refine s4Cauchy_1D_dir (s4DirY 1) (α 1) hU (s4DirD_iter_analyticOnNhd (s4DirY 0) (α 0) hf) hrY ?_ ?_
    · intro t ht
      have hmem : y + t • (Pi.single 1 1 : F1Coord) ∈ Metric.closedBall q.1 rY := by
        refine s4Mem_closedBall_fin3 hrY.le fun j => ?_
        by_cases hj : j = 1
        · subst hj; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, hy1]
          simpa [dist_eq_norm] using Metric.mem_closedBall.mp ht
        · simpa [Pi.single_eq_of_ne hj] using (dist_pi_le_iff hrY.le).mp (Metric.mem_closedBall.mp hy) j
      simpa [s4DirY, Prod.mk_add_mk, Prod.smul_mk] using hsub _ hmem
    · intro t ht
      have hmem : y + t • (Pi.single 1 1 : F1Coord) ∈ Metric.closedBall q.1 rY := by
        refine s4Mem_closedBall_fin3 hrY.le fun j => ?_
        by_cases hj : j = 1
        · subst hj; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, hy1]
          simpa [dist_eq_norm] using Metric.mem_closedBall.mp ht
        · simpa [Pi.single_eq_of_ne hj] using (dist_pi_le_iff hrY.le).mp (Metric.mem_closedBall.mp hy) j
      have hy0' : (y + t • (Pi.single 1 1 : F1Coord)) 0 = q.1 0 := by simp [hy0]
      simpa [s4DirY, Prod.mk_add_mk, Prod.smul_mk] using h0 _ hmem hy0'
  have h2 := hstep 2 (α 2) ((s4DirD (s4DirY 1))^[α 1] ((s4DirD (s4DirY 0))^[α 0] f))
    ((M * ((α 0).factorial : ℝ) / rY ^ (α 0)) * ((α 1).factorial : ℝ) / rY ^ (α 1))
    (s4DirD_iter_analyticOnNhd (s4DirY 1) (α 1) (s4DirD_iter_analyticOnNhd (s4DirY 0) (α 0) hf))
    (fun y hy hyj => h1 y hy (hyj 0 (by decide)) (hyj 1 (by decide)))
    q.1 (Metric.mem_closedBall_self hrY.le) (fun _ _ => rfl) rfl
  calc
    ‖f1IterY α f q‖ ≤ ((M * ((α 0).factorial : ℝ) / rY ^ (α 0)) * ((α 1).factorial : ℝ) / rY ^ (α 1)) *
        ((α 2).factorial : ℝ) / rY ^ (α 2) := h2
    _ = M * (f1MultiFact α : ℝ) / rY ^ (f4MultiLen α) := by
      unfold f1MultiFact f4MultiLen; push_cast
      rw [pow_add, pow_add]; field_simp [pow_ne_zero _ hrY.ne']

private theorem s4Cauchy_P {U : Set F1PhasePt} (hU : IsOpen U) {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) {q : F1PhasePt} {rP M : ℝ} (hrP : 0 < rP)
    (hsub : ∀ p ∈ Metric.closedBall q.2 rP, (q.1, p) ∈ U)
    (hbound : ∀ p ∈ Metric.closedBall q.2 rP, ‖f (q.1, p)‖ ≤ M) (β : Fin 3 → ℕ) :
    ‖f1IterP β f q‖ ≤ M * (f1MultiFact β : ℝ) / rP ^ (f4MultiLen β) := by
  have h0 : ∀ p ∈ Metric.closedBall q.2 rP, p 0 = q.2 0 →
      ‖(s4DirD (s4DirP 0))^[β 0] f (q.1, p)‖ ≤ M * ((β 0).factorial : ℝ) / rP ^ (β 0) := by
    intro p hp hp0
    refine s4Cauchy_1D_dir (s4DirP 0) (β 0) hU hf hrP ?_ ?_
    · intro t ht
      have hmem : p + t • Pi.single 0 1 ∈ Metric.closedBall q.2 rP := by
        refine s4Mem_closedBall_fin3 hrP.le fun j => ?_
        by_cases hj : j = 0
        · subst hj; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, hp0]
          simpa [dist_eq_norm] using Metric.mem_closedBall.mp ht
        · simpa [Pi.single_eq_of_ne hj] using (dist_pi_le_iff hrP.le).mp (Metric.mem_closedBall.mp hp) j
      simpa [s4DirP, Prod.mk_add_mk, Prod.smul_mk] using hsub _ hmem
    · intro t ht
      have hmem : p + t • Pi.single 0 1 ∈ Metric.closedBall q.2 rP := by
        refine s4Mem_closedBall_fin3 hrP.le fun j => ?_
        by_cases hj : j = 0
        · subst hj; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, hp0]
          simpa [dist_eq_norm] using Metric.mem_closedBall.mp ht
        · simpa [Pi.single_eq_of_ne hj] using (dist_pi_le_iff hrP.le).mp (Metric.mem_closedBall.mp hp) j
      simpa [s4DirP, Prod.mk_add_mk, Prod.smul_mk] using hbound _ hmem
  have h1 : ∀ p ∈ Metric.closedBall q.2 rP, p 0 = q.2 0 → p 1 = q.2 1 →
      ‖(s4DirD (s4DirP 1))^[β 1] ((s4DirD (s4DirP 0))^[β 0] f) (q.1, p)‖ ≤
        (M * ((β 0).factorial : ℝ) / rP ^ (β 0)) * ((β 1).factorial : ℝ) / rP ^ (β 1) := by
    intro p hp hp0 hp1
    refine s4Cauchy_1D_dir (s4DirP 1) (β 1) hU (s4DirD_iter_analyticOnNhd (s4DirP 0) (β 0) hf) hrP ?_ ?_
    · intro t ht
      have hmem : p + t • Pi.single 1 1 ∈ Metric.closedBall q.2 rP := by
        refine s4Mem_closedBall_fin3 hrP.le fun j => ?_
        by_cases hj : j = 1
        · subst hj; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, hp1]
          simpa [dist_eq_norm] using Metric.mem_closedBall.mp ht
        · simpa [Pi.single_eq_of_ne hj] using (dist_pi_le_iff hrP.le).mp (Metric.mem_closedBall.mp hp) j
      simpa [s4DirP, Prod.mk_add_mk, Prod.smul_mk] using hsub _ hmem
    · intro t ht
      have hmem : p + t • (Pi.single 1 1 : F1Coord) ∈ Metric.closedBall q.2 rP := by
        refine s4Mem_closedBall_fin3 hrP.le fun j => ?_
        by_cases hj : j = 1
        · subst hj; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, hp1]
          simpa [dist_eq_norm] using Metric.mem_closedBall.mp ht
        · simpa [Pi.single_eq_of_ne hj] using (dist_pi_le_iff hrP.le).mp (Metric.mem_closedBall.mp hp) j
      have hp0' : (p + t • (Pi.single 1 1 : F1Coord)) 0 = q.2 0 := by simp [hp0]
      simpa [s4DirP, Prod.mk_add_mk, Prod.smul_mk] using h0 _ hmem hp0'
  have h2 : ‖(s4DirD (s4DirP 2))^[β 2] ((s4DirD (s4DirP 1))^[β 1] ((s4DirD (s4DirP 0))^[β 0] f)) q‖ ≤
      ((M * ((β 0).factorial : ℝ) / rP ^ (β 0)) * ((β 1).factorial : ℝ) / rP ^ (β 1)) *
        ((β 2).factorial : ℝ) / rP ^ (β 2) := by
    refine s4Cauchy_1D_dir (s4DirP 2) (β 2) hU
      (s4DirD_iter_analyticOnNhd (s4DirP 1) (β 1) (s4DirD_iter_analyticOnNhd (s4DirP 0) (β 0) hf)) hrP ?_ ?_
    · intro t ht
      have hmem : q.2 + t • (Pi.single 2 1 : F1Coord) ∈ Metric.closedBall q.2 rP := by
        refine s4Mem_closedBall_fin3 hrP.le fun j => ?_
        by_cases hj : j = 2
        · subst hj; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
          simpa [dist_eq_norm] using Metric.mem_closedBall.mp ht
        · simp [Pi.single_eq_of_ne hj, hrP.le]
      have hqeq : q + t • s4DirP 2 = (q.1, q.2 + t • (Pi.single 2 1 : F1Coord)) := by
        ext <;> simp [s4DirP]
      rw [hqeq]; exact hsub _ hmem
    · intro t ht
      have hmem : q.2 + t • (Pi.single 2 1 : F1Coord) ∈ Metric.closedBall q.2 rP := by
        refine s4Mem_closedBall_fin3 hrP.le fun j => ?_
        by_cases hj : j = 2
        · subst hj; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
          simpa [dist_eq_norm] using Metric.mem_closedBall.mp ht
        · simp [Pi.single_eq_of_ne hj, hrP.le]
      have hqeq : q + t • s4DirP 2 = (q.1, q.2 + t • (Pi.single 2 1 : F1Coord)) := by
        ext <;> simp [s4DirP]
      rw [hqeq]; exact h1 _ hmem (by simp) (by simp)
  calc
    ‖f1IterP β f q‖ ≤ ((M * ((β 0).factorial : ℝ) / rP ^ (β 0)) * ((β 1).factorial : ℝ) / rP ^ (β 1)) *
        ((β 2).factorial : ℝ) / rP ^ (β 2) := h2
    _ = M * (f1MultiFact β : ℝ) / rP ^ (f4MultiLen β) := by
      unfold f1MultiFact f4MultiLen; push_cast
      rw [pow_add, pow_add]; field_simp [pow_ne_zero _ hrP.ne']

private theorem s4Cauchy_6D {U : Set F1PhasePt} (hU : IsOpen U) {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) {q : F1PhasePt} {rY rP M : ℝ} (hrY : 0 < rY) (hrP : 0 < rP)
    (hsub : f4PolyBall q rY rP ⊆ U) (hbound : ∀ z ∈ f4PolyBall q rY rP, ‖f z‖ ≤ M)
    (α β : Fin 3 → ℕ) :
    ‖f4IterYP α β f q‖ ≤
      M * (f1MultiFact α : ℝ) * (f1MultiFact β : ℝ) / (rY ^ (f4MultiLen α) * rP ^ (f4MultiLen β)) := by
  have hY : ∀ p ∈ Metric.closedBall q.2 rP,
      ‖f1IterY α f (q.1, p)‖ ≤ M * (f1MultiFact α : ℝ) / rY ^ (f4MultiLen α) := fun p hp =>
    s4Cauchy_Y (q := (q.1, p)) hU hf hrY (fun y hy => hsub ⟨hy, hp⟩) (fun y hy => hbound (y, p) ⟨hy, hp⟩) α
  have hP := s4Cauchy_P hU (s4IterY_analyticOnNhd α hf) hrP
    (fun p hp => hsub ⟨Metric.mem_closedBall_self hrY.le, hp⟩) hY β
  calc
    ‖f4IterYP α β f q‖
      ≤ (M * (f1MultiFact α : ℝ) / rY ^ (f4MultiLen α)) * (f1MultiFact β : ℝ) / rP ^ (f4MultiLen β) := hP
    _ = M * (f1MultiFact α : ℝ) * (f1MultiFact β : ℝ) / (rY ^ (f4MultiLen α) * rP ^ (f4MultiLen β)) := by ring

/-! #### Elementary Combinatorics & Star-Shaped Integral Wrappers -/

private theorem s4Fact_mul_le (a b : ℕ) : a.factorial * b.factorial ≤ (a + b).factorial :=
  Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add a b)

private theorem s4Prod_fact_le {n : ℕ} (f : Fin n → ℕ) :
    (∏ i : Fin n, (f i).factorial) ≤ (∑ i : Fin n, f i).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    exact (Nat.mul_le_mul_left _ (ih (fun i => f i.succ))).trans (s4Fact_mul_le _ _)

private theorem s4Choose_le_two_pow (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases h : k ≤ n
  · have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le h)
    calc n.choose k ≤ ∑ j ∈ Finset.range (n + 1), n.choose j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      _ = 2 ^ n := Nat.sum_range_choose n
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]; exact Nat.zero_le _

private theorem s4MultiFact_le_len_fact (α : Fin 3 → ℕ) :
    f1MultiFact α ≤ (f4MultiLen α).factorial := by
  unfold f1MultiFact f4MultiLen
  exact (Nat.mul_le_mul_right _ (s4Fact_mul_le (α 0) (α 1))).trans (s4Fact_mul_le (α 0 + α 1) (α 2))

private theorem s4Len_fact_le_three_pow_mul_multiFact_nat (α : Fin 3 → ℕ) :
    (f4MultiLen α).factorial ≤ 3 ^ (f4MultiLen α) * f1MultiFact α := by
  have h1 : (α 0 + α 1).choose (α 0) * (α 0).factorial * (α 1).factorial = (α 0 + α 1).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (α 0) (α 1))
    rwa [Nat.add_sub_cancel_left] at this
  have h2 : (α 0 + α 1 + α 2).choose (α 0 + α 1) * (α 0 + α 1).factorial * (α 2).factorial =
      (α 0 + α 1 + α 2).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (α 0 + α 1) (α 2))
    rwa [Nat.add_sub_cancel_left] at this
  have hbin : ∀ a b : ℕ, (a + b).choose a ≤ 2 ^ (a + b) := fun a b => s4Choose_le_two_pow _ _
  have htri : ∀ a b c : ℕ, (a + b + c).choose (a + b) * (a + b).choose a ≤ 3 ^ (a + b + c) := by
    intro a b c
    have h3 : (1 + 2 : ℕ) ^ (a + b + c) = ∑ j ∈ Finset.range (a + b + c + 1),
        (a + b + c).choose j * 1 ^ j * 2 ^ (a + b + c - j) := by
      rw [add_pow]; refine Finset.sum_congr rfl fun j _ => by simp only [Nat.cast_id]; ring
    have hmem : c ∈ Finset.range (a + b + c + 1) := Finset.mem_range.mpr (by omega)
    have hterm := Finset.single_le_sum (f := fun j => (a + b + c).choose j * 1 ^ j * 2 ^ (a + b + c - j))
      (fun _ _ => Nat.zero_le _) hmem
    rw [one_pow, mul_one, show a + b + c - c = a + b by omega, ← h3,
      show (1 + 2 : ℕ) = 3 by norm_num] at hterm
    have hsym : (a + b + c).choose (a + b) = (a + b + c).choose c := by
      rw [← Nat.choose_symm (Nat.le_add_right (a + b) c), Nat.add_sub_cancel_left]
    rw [hsym]
    exact (Nat.mul_le_mul_left _ (hbin a b)).trans hterm
  unfold f4MultiLen f1MultiFact
  calc
    (α 0 + α 1 + α 2).factorial
      = (α 0 + α 1 + α 2).choose (α 0 + α 1) * (α 0 + α 1).factorial * (α 2).factorial := h2.symm
    _ = (α 0 + α 1 + α 2).choose (α 0 + α 1) *
          ((α 0 + α 1).choose (α 0) * (α 0).factorial * (α 1).factorial) * (α 2).factorial := by rw [h1]
    _ = ((α 0 + α 1 + α 2).choose (α 0 + α 1) * (α 0 + α 1).choose (α 0)) *
          ((α 0).factorial * (α 1).factorial * (α 2).factorial) := by ring
    _ ≤ 3 ^ (α 0 + α 1 + α 2) * ((α 0).factorial * (α 1).factorial * (α 2).factorial) :=
        Nat.mul_le_mul_right _ (htri (α 0) (α 1) (α 2))

private theorem s4Len_fact_le_three_pow_mul_multiFact (α : Fin 3 → ℕ) :
    ((f4MultiLen α).factorial : ℝ) ≤ (3 : ℝ) ^ (f4MultiLen α) * (f1MultiFact α : ℝ) := by
  exact_mod_cast s4Len_fact_le_three_pow_mul_multiFact_nat α

private theorem s4MultiCount_le_three_pow (k : ℕ) :
    (∑ a0 ∈ Finset.range (k + 1), ∑ _a1 ∈ Finset.range (k + 1 - a0), (1 : ℝ)) ≤ (3 : ℝ) ^ k := by
  have h1 : (∑ a0 ∈ Finset.range (k + 1), ∑ _a1 ∈ Finset.range (k + 1 - a0), (1 : ℕ)) ≤ 3 ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : (∑ a0 ∈ Finset.range (k + 2), ∑ _a1 ∈ Finset.range (k + 2 - a0), (1 : ℕ)) =
          (∑ a0 ∈ Finset.range (k + 1), ∑ _a1 ∈ Finset.range (k + 1 - a0), (1 : ℕ)) + (k + 2) := by
        rw [Finset.sum_range_succ']
        have hstep : ∀ a0 ∈ Finset.range (k + 1), k + 2 - (a0 + 1) = k + 1 - a0 := fun a0 _ => by omega
        simp only [Nat.sub_zero, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        rw [Finset.sum_congr rfl fun a0 ha0 => by rw [hstep a0 ha0]]
      have hk2_all : ∀ m : ℕ, m + 2 ≤ 2 * 3 ^ m := by
        intro m
        induction m with
        | zero => omega
        | succ m ihm =>
          have h3pos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by omega)
          calc m + 1 + 2 = (m + 2) + 1 := by omega
            _ ≤ 2 * 3 ^ m + 1 := Nat.add_le_add_right ihm 1
            _ ≤ 2 * 3 ^ (m + 1) := by rw [pow_succ]; omega
      calc
        (∑ a0 ∈ Finset.range (k + 2), ∑ _a1 ∈ Finset.range (k + 2 - a0), (1 : ℕ))
          = (∑ a0 ∈ Finset.range (k + 1), ∑ _a1 ∈ Finset.range (k + 1 - a0), (1 : ℕ)) + (k + 2) := hsplit
        _ ≤ 3 ^ k + 2 * 3 ^ k := Nat.add_le_add ih (hk2_all k)
        _ = 3 ^ (k + 1) := by rw [pow_succ]; ring
  exact_mod_cast h1

private theorem s4MultiCount6_le_six_pow (k : ℕ) :
    (∑ a ∈ Finset.range (k + 1),
      ∑ a0 ∈ Finset.range (a + 1), ∑ _a1 ∈ Finset.range (a + 1 - a0),
        ∑ b0 ∈ Finset.range (k - a + 1), ∑ _b1 ∈ Finset.range (k - a + 1 - b0), (1 : ℝ)) ≤
      (6 : ℝ) ^ k := by
  have hle : ∀ a ∈ Finset.range (k + 1),
      (∑ a0 ∈ Finset.range (a + 1), ∑ _a1 ∈ Finset.range (a + 1 - a0),
        ∑ b0 ∈ Finset.range (k - a + 1), ∑ _b1 ∈ Finset.range (k - a + 1 - b0), (1 : ℝ)) ≤
      (3 : ℝ) ^ k := by
    intro a ha
    have hak : a ≤ k := by have := Finset.mem_range.mp ha; omega
    have hfac : (∑ a0 ∈ Finset.range (a + 1), ∑ _a1 ∈ Finset.range (a + 1 - a0),
        ∑ b0 ∈ Finset.range (k - a + 1), ∑ _b1 ∈ Finset.range (k - a + 1 - b0), (1 : ℝ)) =
        (∑ a0 ∈ Finset.range (a + 1), ∑ _a1 ∈ Finset.range (a + 1 - a0), (1 : ℝ)) *
        (∑ b0 ∈ Finset.range (k - a + 1), ∑ _b1 ∈ Finset.range (k - a + 1 - b0), (1 : ℝ)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by simp
    rw [hfac]
    calc
      (∑ a0 ∈ Finset.range (a + 1), ∑ _a1 ∈ Finset.range (a + 1 - a0), (1 : ℝ)) *
          (∑ b0 ∈ Finset.range (k - a + 1), ∑ _b1 ∈ Finset.range (k - a + 1 - b0), (1 : ℝ))
        ≤ (3 : ℝ) ^ a * (3 : ℝ) ^ (k - a) :=
          mul_le_mul (s4MultiCount_le_three_pow a) (s4MultiCount_le_three_pow (k - a))
            (by positivity) (by positivity)
      _ = (3 : ℝ) ^ k := by rw [← pow_add, Nat.add_sub_of_le hak]
  have hk2 : (k + 1 : ℝ) ≤ (2 : ℝ) ^ k := by
    have hnat : ∀ m : ℕ, m + 1 ≤ 2 ^ m := fun m => by
      induction m with
      | zero => omega
      | succ m ih =>
        have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
        rw [pow_succ]; linarith
    exact_mod_cast hnat k
  calc
    (∑ a ∈ Finset.range (k + 1),
        ∑ a0 ∈ Finset.range (a + 1), ∑ _a1 ∈ Finset.range (a + 1 - a0),
          ∑ b0 ∈ Finset.range (k - a + 1), ∑ _b1 ∈ Finset.range (k - a + 1 - b0), (1 : ℝ))
      ≤ ∑ _a ∈ Finset.range (k + 1), (3 : ℝ) ^ k := Finset.sum_le_sum hle
    _ = ((k + 1 : ℕ) : ℝ) * (3 : ℝ) ^ k := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ k * (3 : ℝ) ^ k := by
        push_cast; exact mul_le_mul_of_nonneg_right hk2 (by positivity)
    _ = (6 : ℝ) ^ k := by rw [← mul_pow]; norm_num

private theorem s4Fact_le_self_pow (n : ℕ) : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ]; push_cast
    have hpow : (n : ℝ) ^ n ≤ ((n : ℝ) + 1) ^ n :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) n
    calc ((n : ℝ) + 1) * (n.factorial : ℝ)
        ≤ ((n : ℝ) + 1) * (n : ℝ) ^ n := mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ n := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ((n : ℝ) + 1) ^ (n + 1) := by rw [pow_succ']

private theorem s4Self_pow_le_exp_fact (J : ℕ) :
    (J : ℝ) ^ J ≤ (Real.exp 1) ^ J * (J.factorial : ℝ) := by
  have h1 : (J : ℝ) ^ J / (J.factorial : ℝ) ≤ Real.exp (J : ℝ) :=
    Real.pow_div_factorial_le_exp (J : ℝ) (Nat.cast_nonneg J) J
  have h2 : Real.exp (J : ℝ) = (Real.exp 1) ^ J := by
    rw [show (J : ℝ) = (J : ℕ) * 1 by ring, Real.exp_nat_mul]
  rw [h2] at h1
  have hf : (0 : ℝ) < (J.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos J
  exact (div_le_iff₀ hf).mp h1

private theorem s4Sum_pow_le_add_pow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    (∑ r ∈ Finset.range (k + 1), x ^ r * y ^ (k - r)) ≤ (x + y) ^ k := by
  rw [add_pow]
  refine Finset.sum_le_sum fun r hr => ?_
  have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hch : (1 : ℝ) ≤ (k.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrk
  calc x ^ r * y ^ (k - r) = x ^ r * y ^ (k - r) * 1 := (mul_one _).symm
    _ ≤ x ^ r * y ^ (k - r) * (k.choose r : ℝ) := mul_le_mul_of_nonneg_left hch (by positivity)

/-- Star-shaped radial primitive wrapper returning joint analyticity and complex time derivative. -/
private theorem s4StarPrimitive_analytic
    (hStar : T_holo_star_primitive) (hOsg : T_holo_osgood)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {D_t : Set ℂ} {Ω_μ : Set E} {U : Set F1PhasePt}
    (hDt : f4IsStarTimeDom D_t) (hΩ : IsOpen Ω_μ) (hU : IsOpen U)
    {F : ℂ × E × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (D_t ×ˢ Ω_μ ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt =>
      ∫ s in (0 : ℝ)..1, x.1 * F ((s : ℂ) * x.1, x.2.1, x.2.2)) (D_t ×ˢ Ω_μ ×ˢ U) ∧
    ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U,
      HasDerivAt (fun τ : ℂ => ∫ s in (0 : ℝ)..1, τ * F ((s : ℂ) * τ, μ, q)) (F (t, μ, q)) t := by
  let swap1 : (E × F1PhasePt) × ℂ →L[ℂ] ℂ × E × F1PhasePt :=
    (ContinuousLinearMap.snd ℂ (E × F1PhasePt) ℂ).prod (ContinuousLinearMap.fst ℂ (E × F1PhasePt) ℂ)
  let swap2 : ℂ × E × F1PhasePt →L[ℂ] (E × F1PhasePt) × ℂ :=
    (ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt)).prod (ContinuousLinearMap.fst ℂ ℂ (E × F1PhasePt))
  let Ω' : Set ((E × F1PhasePt) × ℂ) := (Ω_μ ×ˢ U) ×ˢ D_t
  have hΩ' : IsOpen Ω' := (hΩ.prod hU).prod hDt.1
  have hstar' : ∀ p ∈ Ω', ∀ σ : ℝ, σ ∈ Set.Icc (0 : ℝ) 1 → (p.1, (σ : ℂ) * p.2) ∈ Ω' :=
    fun p hp σ hσ => ⟨hp.1, hDt.2.2 p.2 hp.2 σ hσ⟩
  have hf' : DifferentiableOn ℂ (fun p : (E × F1PhasePt) × ℂ => F (swap1 p)) Ω' := fun p hp =>
    ((hF (swap1 p) ⟨hp.2, hp.1⟩).comp (swap1.analyticAt p)).differentiableAt.differentiableWithinAt
  have ⟨hdiff', hderiv'⟩ := hStar (E × F1PhasePt) Ω' (fun p => F (swap1 p)) hΩ' hstar' hf'
  have hdiff : DifferentiableOn ℂ
      (fun x : ℂ × E × F1PhasePt => ∫ s in (0 : ℝ)..1, x.1 * F ((s : ℂ) * x.1, x.2.1, x.2.2))
      (D_t ×ˢ Ω_μ ×ˢ U) := fun x hx =>
    (hdiff' (swap2 x) ⟨hx.2, hx.1⟩).comp x swap2.differentiableAt.differentiableWithinAt
      (fun y hy => ⟨hy.2, hy.1⟩)
  refine ⟨hOsg (ℂ × E × F1PhasePt) (D_t ×ˢ Ω_μ ×ˢ U) _ (hDt.1.prod (hΩ.prod hU)) hdiff,
    fun t ht μ hμ q hq => hderiv' ((μ, q), t) ⟨⟨hμ, hq⟩, ht⟩⟩


private theorem s4List_sum_flatMap_nat {α β : Type} (L : List α) (f : α → List β) (g : β → ℕ) :
    ((L.flatMap f).map g).sum = (L.map fun a => ((f a).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem s4List_sum_flatMap_complex {α β : Type} (L : List α) (f : α → List β) (g : β → ℂ) :
    ((L.flatMap f).map g).sum = (L.map fun a => ((f a).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem s4List_length_flatMap {α β : Type} (L : List α) (f : α → List β) :
    (L.flatMap f).length = (L.map fun a => (f a).length).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]

private theorem s4List_sum_map_const_nat {α : Type} (L : List α) (c : ℕ) :
    (L.map fun _ => c).sum = L.length * c := by
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

private theorem s4List_sum_range_nat (m : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).sum = ∑ k ∈ Finset.range m, f k := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]

private theorem s4List_sum_range_complex (m : ℕ) (f : ℕ → ℂ) :
    ((List.range m).map f).sum = ∑ k ∈ Finset.range m, f k := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]

private theorem s4List_sum_le_of_le {α : Type} (L : List α) (f g : α → ℕ)
    (h : ∀ a ∈ L, f a ≤ g a) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

private theorem s4List_norm_sum_le {α : Type} (L : List α) (f : α → ℂ) :
    ‖(L.map f).sum‖ ≤ (L.map fun a => ‖f a‖).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

private theorem s4List_sum_le_length_mul {α : Type} (L : List α) (f : α → ℝ) (B : ℝ)
    (h : ∀ a ∈ L, f a ≤ B) : (L.map f).sum ≤ (L.length : ℝ) * B := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    linarith

private theorem s4List_prod_natCast_nonneg {α : Type} (L : List α) (f : α → ℕ) :
    (0 : ℝ) ≤ (L.map fun x => (f x : ℝ)).prod :=
  List.prod_nonneg fun y hy => by
    rcases List.mem_map.mp hy with ⟨x, _, rfl⟩
    exact Nat.cast_nonneg (f x)

private theorem s4List_prod_natCast_eq {α : Type} (L : List α) (f : α → ℕ) :
    (L.map fun x => (f x : ℝ)).prod = (((L.map f).prod : ℕ) : ℝ) := by
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.prod_cons, Nat.cast_mul, ih]

private theorem s4List_prod_fact_le (L : List ℕ) :
    (L.map Nat.factorial).prod ≤ L.sum.factorial := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (Nat.mul_le_mul_left _ ih).trans (s4Fact_mul_le a t.sum)


/-- For any compact `K` inside an open `U ⊆ F1PhasePt`, there exists `r > 0` with `f4Thicken K r r`
compact and contained in `U`. -/
private theorem s4Compact_thicken_exists {K U : Set F1PhasePt} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ r : ℝ, 0 < r ∧ IsCompact (f4Thicken K r r) ∧ f4Thicken K r r ⊆ U := by
  have hThicken_compact : ∀ r : ℝ, 0 ≤ r → IsCompact (f4Thicken K r r) := by
    intro r hr
    have hEq : f4Thicken K r r = (fun p : F1PhasePt × F1PhasePt => p.1 + p.2) '' (K ×ˢ Metric.closedBall (0 : F1PhasePt) r) := by
      ext w
      constructor
      · rintro ⟨q, hq, hw1, hw2⟩
        refine ⟨(q, w - q), ⟨hq, ?_⟩, add_sub_cancel q w⟩
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
        exact max_le (by simpa [dist_eq_norm] using hw1) (by simpa [dist_eq_norm] using hw2)
      · rintro ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hv
        refine ⟨q, hq, ?_, ?_⟩
        · rw [Metric.mem_closedBall, Prod.fst_add, dist_eq_norm, add_sub_cancel_left]
          exact le_trans (le_max_left _ _) hv
        · rw [Metric.mem_closedBall, Prod.snd_add, dist_eq_norm, add_sub_cancel_left]
          exact le_trans (le_max_right _ _) hv
    rw [hEq]
    exact (hK.prod (isCompact_closedBall (0 : F1PhasePt) r)).image continuous_add
  by_cases hne : K.Nonempty
  · have hrad : ∀ q ∈ K, ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall q ρ ⊆ U := by
      intro q hq
      obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hU q (hKU hq)
      exact ⟨ρ / 2, half_pos hρ, (Metric.closedBall_subset_ball (half_lt_self hρ)).trans hsub⟩
    choose ρ hρpos hρsub using hrad
    have hcov : K ⊆ ⋃ q : K, Metric.ball q.1 (ρ q.1 q.2 / 2) := fun q hq =>
      Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (half_pos (hρpos q hq))⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun q : K => Metric.ball q.1 (ρ q.1 q.2 / 2))
      (fun _ => Metric.isOpen_ball) hcov
    have ht_ne : t.Nonempty := by
      rcases hne with ⟨q0, hq0⟩
      have := ht hq0
      simp only [Set.mem_iUnion, exists_prop] at this
      rcases this with ⟨x, hx, _⟩
      exact ⟨x, hx⟩
    let r : ℝ := (t.image fun x : K => ρ x.1 x.2 / 2).min' (ht_ne.image _)
    have hrpos : 0 < r := by
      have hmem := Finset.min'_mem (t.image fun x : K => ρ x.1 x.2 / 2) (ht_ne.image _)
      rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
      dsimp only [r]; rw [← hx]; exact half_pos (hρpos x.1 x.2)
    refine ⟨r, hrpos, hThicken_compact r hrpos.le, ?_⟩
    rintro w ⟨q, hq, hw1, hw2⟩
    have hqt := ht hq
    simp only [Set.mem_iUnion, exists_prop] at hqt
    rcases hqt with ⟨x, hxt, hqx⟩
    have hr_le : r ≤ ρ x.1 x.2 / 2 :=
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨x, hxt, rfl⟩)
    have hdwq : dist w q ≤ r := by
      rw [Prod.dist_eq]; exact max_le hw1 hw2
    have hdw : w ∈ Metric.closedBall x.1 (ρ x.1 x.2) := by
      rw [Metric.mem_closedBall]
      rw [Metric.mem_ball] at hqx
      linarith [dist_triangle w q x.1]
    exact hρsub x.1 x.2 hdw
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    refine ⟨1, one_pos, hThicken_compact 1 zero_le_one, ?_⟩
    rintro w ⟨_, hq, _⟩; exact hq.elim

/-- Star-shaped compact hull of a compact subset `S_t` of a star-shaped open time domain `D_t`. -/
private theorem s4StarHull_compact {D_t S_t : Set ℂ} (hDt : f4IsStarTimeDom D_t)
    (hSt : IsCompact S_t) (hsub : S_t ⊆ D_t) :
    ∃ (S_t' : Set ℂ) (T : ℝ), IsCompact S_t' ∧ 0 ≤ T ∧ S_t ⊆ S_t' ∧ S_t' ⊆ D_t ∧
      (∀ t ∈ S_t', ‖t‖ ≤ T) ∧
      (∀ t ∈ S_t', ∀ σ : ℝ, σ ∈ Set.Icc (0 : ℝ) 1 → (σ : ℂ) * t ∈ S_t') := by
  let S_t' : Set ℂ := (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ S_t)
  have hcomp : IsCompact S_t' :=
    (isCompact_Icc.prod hSt).image
      ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd)
  have hS_sub : S_t ⊆ S_t' := fun t ht => ⟨(1, t), ⟨⟨zero_le_one, le_rfl⟩, ht⟩, by simp⟩
  have hD_sub : S_t' ⊆ D_t := by
    rintro _ ⟨⟨σ, t⟩, ⟨hσ, ht⟩, rfl⟩
    exact hDt.2.2 t (hsub ht) σ hσ
  have hstar : ∀ t ∈ S_t', ∀ σ : ℝ, σ ∈ Set.Icc (0 : ℝ) 1 → (σ : ℂ) * t ∈ S_t' := by
    rintro _ ⟨⟨σ1, t⟩, ⟨hσ1, ht⟩, rfl⟩ σ2 hσ2
    refine ⟨(σ2 * σ1, t), ⟨⟨mul_nonneg hσ2.1 hσ1.1, s4Mul_le_one hσ2.2 hσ1.1 hσ1.2⟩, ht⟩, ?_⟩
    push_cast; ring
  by_cases hne : S_t'.Nonempty
  · obtain ⟨t0, _, ht0⟩ := hcomp.exists_isMaxOn hne continuousOn_id.norm
    exact ⟨S_t', ‖t0‖, hcomp, norm_nonneg t0, hS_sub, hD_sub, fun t ht => ht0 ht, hstar⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨S_t', 0, hcomp, le_rfl, hS_sub, hD_sub, fun t ht => by rw [hne] at ht; exact ht.elim, hstar⟩

/-- Momentum scaling preserves homogeneity under `f1DY i` (degree unchanged) and `f1DP i` (degree - 1). -/
private theorem s4DirY_homog (i : Fin 3) {d : ℤ} {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hh : f1IsHomog d U f) :
    f1IsHomog d U (f1DY i f) := by
  intro q hq c hc
  let L : F1PhasePt →L[ℂ] F1PhasePt :=
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod
      (c • ContinuousLinearMap.snd ℂ F1Coord F1Coord)
  have hL : ∀ z : F1PhasePt, L z = (z.1, c • z.2) := fun _ => rfl
  have hEq : (fun z => f (L z)) =ᶠ[nhds q] fun z => c ^ d * f z :=
    Filter.eventually_of_mem (hU.mem_nhds hq) fun z hz => hh z hz c hc
  have hd1 : HasFDerivAt (fun z => f (L z)) ((fderiv ℂ f (L q)).comp L) q :=
    (hf (L q) (hUc q hq c hc)).differentiableAt.hasFDerivAt.comp q L.hasFDerivAt
  have hd2 : HasFDerivAt (fun z => c ^ d * f z) ((c ^ d) • fderiv ℂ f q) q :=
    (hf q hq).differentiableAt.hasFDerivAt.const_mul (c ^ d)
  have hfd := (hd1.congr_of_eventuallyEq hEq.symm).unique hd2
  have happ := congrArg (fun T : F1PhasePt →L[ℂ] ℂ => T (Pi.single i 1, 0)) hfd
  simpa [f1DY, L, hL, ContinuousLinearMap.comp_apply, smul_eq_mul] using happ

private theorem s4DirP_homog (i : Fin 3) {d : ℤ} {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hh : f1IsHomog d U f) :
    f1IsHomog (d - 1) U (f1DP i f) := by
  intro q hq c hc
  let L : F1PhasePt →L[ℂ] F1PhasePt :=
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod
      (c • ContinuousLinearMap.snd ℂ F1Coord F1Coord)
  have hL : ∀ z : F1PhasePt, L z = (z.1, c • z.2) := fun _ => rfl
  have hEq : (fun z => f (L z)) =ᶠ[nhds q] fun z => c ^ d * f z :=
    Filter.eventually_of_mem (hU.mem_nhds hq) fun z hz => hh z hz c hc
  have hd1 : HasFDerivAt (fun z => f (L z)) ((fderiv ℂ f (L q)).comp L) q :=
    (hf (L q) (hUc q hq c hc)).differentiableAt.hasFDerivAt.comp q L.hasFDerivAt
  have hd2 : HasFDerivAt (fun z => c ^ d * f z) ((c ^ d) • fderiv ℂ f q) q :=
    (hf q hq).differentiableAt.hasFDerivAt.const_mul (c ^ d)
  have hfd := (hd1.congr_of_eventuallyEq hEq.symm).unique hd2
  have happ := congrArg (fun T : F1PhasePt →L[ℂ] ℂ => T (0, Pi.single i 1)) hfd
  have hLdir : L (0, Pi.single i 1) = c • ((0, Pi.single i 1) : F1PhasePt) := by
    ext j <;> simp [L, smul_zero]
  simp only [ContinuousLinearMap.comp_apply, hLdir, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at happ
  have hmul : c * f1DP i f (q.1, c • q.2) = c ^ d * f1DP i f q := happ
  have hsub : c ^ (d - 1) = c ^ d * c⁻¹ := by rw [zpow_sub₀ hc, zpow_one, div_eq_mul_inv]
  rw [hsub]
  calc f1DP i f (q.1, c • q.2) = (c * f1DP i f (q.1, c • q.2)) * c⁻¹ := by field_simp [hc]
    _ = (c ^ d * f1DP i f q) * c⁻¹ := by rw [hmul]
    _ = c ^ d * c⁻¹ * f1DP i f q := by ring

private theorem s4IterY_homog (α : Fin 3 → ℕ) {d : ℤ} {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hh : f1IsHomog d U f) :
    f1IsHomog d U (f1IterY α f) := by
  have hiter : ∀ (i : Fin 3) (n : ℕ) (g : F1PhasePt → ℂ),
      AnalyticOnNhd ℂ g U → f1IsHomog d U g → f1IsHomog d U ((f1DY i)^[n] g) := by
    intro i n
    induction n with
    | zero => intro g _ hg; exact hg
    | succ n ih =>
      intro g hg hgh
      simp only [Function.iterate_succ_apply]
      exact ih _ (s4DirD_analyticOnNhd (s4DirY i) hg) (s4DirY_homog i hU hUc hg hgh)
  unfold f1IterY
  have h0 := hiter 0 (α 0) f hf hh
  have ha0 : AnalyticOnNhd ℂ ((f1DY 0)^[α 0] f) U := s4DirD_iter_analyticOnNhd (s4DirY 0) (α 0) hf
  have h1 := hiter 1 (α 1) _ ha0 h0
  have ha1 : AnalyticOnNhd ℂ ((f1DY 1)^[α 1] ((f1DY 0)^[α 0] f)) U := s4DirD_iter_analyticOnNhd (s4DirY 1) (α 1) ha0
  exact hiter 2 (α 2) _ ha1 h1

private theorem s4IterP_homog (β : Fin 3 → ℕ) {d : ℤ} {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hh : f1IsHomog d U f) :
    f1IsHomog (d - (f4MultiLen β : ℤ)) U (f1IterP β f) := by
  have hiter : ∀ (i : Fin 3) (n : ℕ) (d' : ℤ) (g : F1PhasePt → ℂ),
      AnalyticOnNhd ℂ g U → f1IsHomog d' U g → f1IsHomog (d' - (n : ℤ)) U ((f1DP i)^[n] g) := by
    intro i n
    induction n with
    | zero => intro d' g _ hg; simpa using hg
    | succ n ih =>
      intro d' g hg hgh
      simp only [Function.iterate_succ_apply]
      have h1 := ih (d' - 1) _ (s4DirD_analyticOnNhd (s4DirP i) hg) (s4DirP_homog i hU hUc hg hgh)
      rw [show d' - 1 - (n : ℤ) = d' - ((n + 1 : ℕ) : ℤ) by push_cast; ring] at h1
      exact h1
  unfold f1IterP f4MultiLen
  have h0 := hiter 0 (β 0) d f hf hh
  have ha0 : AnalyticOnNhd ℂ ((f1DP 0)^[β 0] f) U := s4DirD_iter_analyticOnNhd (s4DirP 0) (β 0) hf
  have h1 := hiter 1 (β 1) (d - (β 0 : ℤ)) _ ha0 h0
  have ha1 : AnalyticOnNhd ℂ ((f1DP 1)^[β 1] ((f1DP 0)^[β 0] f)) U := s4DirD_iter_analyticOnNhd (s4DirP 1) (β 1) ha0
  have h2 := hiter 2 (β 2) (d - (β 0 : ℤ) - (β 1 : ℤ)) _ ha1 h1
  rw [show d - (β 0 : ℤ) - (β 1 : ℤ) - (β 2 : ℤ) = d - ((β 0 + β 1 + β 2 : ℕ) : ℤ) by push_cast; ring] at h2
  exact h2


/-- On a star-shaped open time domain `D_t`, a function with zero complex derivative everywhere is constant. -/
private theorem s4Star_const_of_hasDerivAt_zero {D_t : Set ℂ} (hDt : f4IsStarTimeDom D_t)
    {g : ℂ → ℂ} (hg : ∀ t ∈ D_t, HasDerivAt g 0 t) :
    ∀ t ∈ D_t, g t = g 0 := by
  intro t ht
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun σ : ℝ => g ((σ : ℂ) * t)) 0 s := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hst : (s : ℂ) * t ∈ D_t := hDt.2.2 t ht s hs
    have hL : HasDerivAt (fun σ : ℝ => (σ : ℂ) * t) t s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const t
    have h1 := ((hg ((s : ℂ) * t) hst).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hL
    simpa [Function.comp_def, ContinuousLinearMap.smulRight_apply] using h1
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd IntervalIntegrable.zero
  rw [intervalIntegral.integral_zero] at hint
  have hsub : g ((1 : ℝ) * t) - g ((0 : ℝ) * t) = 0 := hint.symm
  simpa using sub_eq_zero.mp hsub

/-- Local injectivity near `q0` of an analytic map `Φ : F1PhasePt → F1PhasePt` having a local right inverse `Ψ`. -/

private theorem s4DirD_hasDerivAt_param (v : F1PhasePt) {Ω : Set (ℂ × F1PhasePt)} (hΩ : IsOpen Ω)
    {F : ℂ × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F Ω)
    {t : ℂ} {V : Set F1PhasePt} (hV : IsOpen V) (hsub : ∀ w ∈ V, (t, w) ∈ Ω)
    {g : F1PhasePt → ℂ} (hder : ∀ w ∈ V, HasDerivAt (fun τ => F (τ, w)) (g w) t)
    {q : F1PhasePt} (hq : q ∈ V) :
    HasDerivAt (fun τ => s4DirD v (fun w => F (τ, w)) q) (s4DirD v g q) t := by
  have hL1 : ∀ w ∈ V, fderiv ℂ F (t, w) ((1 : ℂ), (0 : F1PhasePt)) = g w := by
    intro w hw
    have hL : HasDerivAt (fun τ : ℂ => (τ, w)) ((1 : ℂ), (0 : F1PhasePt)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t w)
    exact ((hF (t, w) (hsub w hw)).differentiableAt.hasFDerivAt.comp_hasDerivAt t hL).unique (hder w hw)
  have hcomm := s4FDeriv_dir_comm ((1 : ℂ), (0 : F1PhasePt)) ((0 : ℂ), v) hF (hsub q hq)
  -- LHS of `hcomm`: `fderiv ℂ (fun x => fderiv ℂ F x (0, v)) (t, q) (1, 0)` = derivative in `τ` of `s4DirD v (F τ) q`:
  have hDv_ana : AnalyticAt ℂ (fun x : ℂ × F1PhasePt => fderiv ℂ F x ((0 : ℂ), v)) (t, q) :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), v)).analyticAt _).comp ((hF (t, q) (hsub q hq)).fderiv)
  have hLt : HasDerivAt (fun τ : ℂ => (τ, q)) ((1 : ℂ), (0 : F1PhasePt)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t q)
  have hdt := hDv_ana.differentiableAt.hasFDerivAt.comp_hasDerivAt t hLt
  -- Show `(fun τ => fderiv ℂ F (τ, q) (0, v)) =ᶠ[nhds t] (fun τ => s4DirD v (fun w => F (τ, w)) q)`:
  have hopen_t : IsOpen {τ : ℂ | (τ, q) ∈ Ω} := hΩ.preimage (continuous_id.prodMk continuous_const)
  have hev_t : (fun τ => fderiv ℂ F (τ, q) ((0 : ℂ), v)) =ᶠ[nhds t] fun τ => s4DirD v (fun w => F (τ, w)) q := by
    refine Filter.eventually_of_mem (hopen_t.mem_nhds (hsub q hq)) fun τ hτ => ?_
    have hfd := (hF (τ, q) hτ).differentiableAt.hasFDerivAt.comp q ((hasFDerivAt_const τ q).prodMk (hasFDerivAt_id q))
    simpa [s4DirD, Function.comp_def] using (congrArg (fun T : F1PhasePt →L[ℂ] ℂ => T v) hfd.fderiv).symm
  -- RHS of `hcomm`: `fderiv ℂ (fun x => fderiv ℂ F x (1, 0)) (t, q) (0, v)` = `s4DirD v g q`:
  have hDt_ana : AnalyticAt ℂ (fun x : ℂ × F1PhasePt => fderiv ℂ F x ((1 : ℂ), (0 : F1PhasePt))) (t, q) :=
    ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : F1PhasePt))).analyticAt _).comp ((hF (t, q) (hsub q hq)).fderiv)
  have hfd_x := hDt_ana.differentiableAt.hasFDerivAt.comp q ((hasFDerivAt_const t q).prodMk (hasFDerivAt_id q))
  have hrhs : fderiv ℂ (fun x => fderiv ℂ F x ((1 : ℂ), (0 : F1PhasePt))) (t, q) ((0 : ℂ), v) = s4DirD v g q := by
    have h1 : fderiv ℂ (fun x => fderiv ℂ F x ((1 : ℂ), (0 : F1PhasePt))) (t, q) ((0 : ℂ), v) =
        s4DirD v (fun w => fderiv ℂ F (t, w) ((1 : ℂ), (0 : F1PhasePt))) q :=
      by simpa [s4DirD, Function.comp_def] using (congrArg (fun T : F1PhasePt →L[ℂ] ℂ => T v) hfd_x.fderiv).symm
    rw [h1]
    exact s4DirD_congr v hV hL1 hq
  rw [hcomm, hrhs] at hdt
  exact hdt.congr_of_eventuallyEq hev_t.symm

private theorem s4DirD_iter_hasDerivAt_param (v : F1PhasePt) (n : ℕ) {Ω : Set (ℂ × F1PhasePt)} (hΩ : IsOpen Ω)
    {F : ℂ × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F Ω)
    {t : ℂ} {V : Set F1PhasePt} (hV : IsOpen V) (hsub : ∀ w ∈ V, (t, w) ∈ Ω)
    {g : F1PhasePt → ℂ} (hder : ∀ w ∈ V, HasDerivAt (fun τ => F (τ, w)) (g w) t) :
    ∀ q ∈ V, HasDerivAt (fun τ => (s4DirD v)^[n] (fun w => F (τ, w)) q) ((s4DirD v)^[n] g q) t := by
  induction n generalizing F g with
  | zero => exact hder
  | succ n ih =>
    intro q hq
    simp only [Function.iterate_succ_apply]
    have hF' : AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => fderiv ℂ F x ((0 : ℂ), v)) Ω := fun x hx =>
      ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), v)).analyticAt _).comp ((hF x hx).fderiv)
    have hEq_slice : ∀ τ w, (τ, w) ∈ Ω → fderiv ℂ F (τ, w) ((0 : ℂ), v) = s4DirD v (fun u => F (τ, u)) w := by
      intro τ w hτw
      have hfd := (hF (τ, w) hτw).differentiableAt.hasFDerivAt.comp w ((hasFDerivAt_const τ w).prodMk (hasFDerivAt_id w))
      simpa [s4DirD, Function.comp_def] using (congrArg (fun T : F1PhasePt →L[ℂ] ℂ => T v) hfd.fderiv).symm
    have hder' : ∀ w ∈ V, HasDerivAt (fun τ => fderiv ℂ F (τ, w) ((0 : ℂ), v)) (s4DirD v g w) t := by
      intro w hw
      have h1 := s4DirD_hasDerivAt_param v hΩ hF hV hsub hder hw
      have hopen_t : IsOpen {τ : ℂ | (τ, w) ∈ Ω} := hΩ.preimage (continuous_id.prodMk continuous_const)
      exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem (hopen_t.mem_nhds (hsub w hw)) fun τ hτ => hEq_slice τ w hτ)
    have hIH := ih hF' hder' q hq
    -- Show `(fun τ => (s4DirD v)^[n] (fun w => fderiv ℂ F (τ, w) (0, v)) q) =ᶠ[nhds t] (fun τ => (s4DirD v)^[n] (s4DirD v (fun w => F (τ, w))) q)`:
    obtain ⟨U1, U2, hU1open, hU2open, hU1t, hU2q, hprod_sub⟩ := isOpen_prod_iff.mp hΩ t q (hsub q hq)
    refine hIH.congr_of_eventuallyEq (Filter.eventually_of_mem (hU1open.mem_nhds hU1t) fun τ hτ => ?_)
    exact s4DirD_iter_congr v n hU2open (fun w hw => (hEq_slice τ w (hprod_sub ⟨hτ, hw⟩)).symm) hU2q

private theorem s4IterYP_hasDerivAt_param (α β : Fin 3 → ℕ) {Ω : Set (ℂ × F1PhasePt)} (hΩ : IsOpen Ω)
    {F : ℂ × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F Ω)
    {t : ℂ} {V : Set F1PhasePt} (hV : IsOpen V) (hsub : ∀ w ∈ V, (t, w) ∈ Ω)
    {g : F1PhasePt → ℂ} (hder : ∀ w ∈ V, HasDerivAt (fun τ => F (τ, w)) (g w) t)
    {q : F1PhasePt} (hq : q ∈ V) :
    HasDerivAt (fun τ => f4IterYP α β (fun w => F (τ, w)) q) (f4IterYP α β g q) t := by
  have hstep : ∀ (v : F1PhasePt) (n : ℕ) (F0 : ℂ × F1PhasePt → ℂ) (g0 : F1PhasePt → ℂ),
      AnalyticOnNhd ℂ F0 Ω → (∀ w ∈ V, HasDerivAt (fun τ => F0 (τ, w)) (g0 w) t) →
      AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => (s4DirD v)^[n] (fun w => F0 (x.1, w)) x.2) Ω ∧
      ∀ w ∈ V, HasDerivAt (fun τ => (s4DirD v)^[n] (fun u => F0 (τ, u)) w) ((s4DirD v)^[n] g0 w) t := by
    intro v n F0 g0 hF0 hder0
    refine ⟨?_, s4DirD_iter_hasDerivAt_param v n hΩ hF0 hV hsub hder0⟩
    intro x hx
    obtain ⟨U1, U2, hU1, hU2, hx1, hx2, hprod⟩ := isOpen_prod_iff.mp hΩ x.1 x.2 hx
    have hF0' : AnalyticOnNhd ℂ F0 (U1 ×ˢ U2) := fun y hy => hF0 y (hprod hy)
    exact s4JointDirD_iter_analyticOnNhd v n hU1 hU2 hF0' x ⟨hx1, hx2⟩
  unfold f4IterYP f1IterP f1IterY; simp only [s4DY_eq, s4DP_eq]
  obtain ⟨h1a, h1d⟩ := hstep (s4DirY 0) (α 0) F g hF hder
  obtain ⟨h2a, h2d⟩ := hstep (s4DirY 1) (α 1) _ _ h1a h1d
  obtain ⟨h3a, h3d⟩ := hstep (s4DirY 2) (α 2) _ _ h2a h2d
  obtain ⟨h4a, h4d⟩ := hstep (s4DirP 0) (β 0) _ _ h3a h3d
  obtain ⟨h5a, h5d⟩ := hstep (s4DirP 1) (β 1) _ _ h4a h4d
  exact (hstep (s4DirP 2) (β 2) _ _ h5a h5d).2 q hq


private theorem s4DropProd_hasDerivAt {Ω : Set (ℂ × F1PhasePt)} (hΩ : IsOpen Ω)
    {A B : ℂ → F1DropSym}
    (hA : ∀ r : ℕ, AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => A x.1 r x.2.1 x.2.2) Ω)
    (hB : ∀ s : ℕ, AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => B x.1 s x.2.1 x.2.2) Ω)
    {t : ℂ} {V : Set F1PhasePt} (hV : IsOpen V) (hsub : ∀ w ∈ V, (t, w) ∈ Ω)
    {A' B' : F1DropSym}
    (hAd : ∀ r : ℕ, ∀ w ∈ V, HasDerivAt (fun τ => A τ r w.1 w.2) (A' r w.1 w.2) t)
    (hBd : ∀ s : ℕ, ∀ w ∈ V, HasDerivAt (fun τ => B τ s w.1 w.2) (B' s w.1 w.2) t)
    (k : ℕ) {q : F1PhasePt} (hq : q ∈ V) :
    HasDerivAt (fun τ => f1DropProd (A τ) (B τ) k q.1 q.2)
      (f1DropProd A' (B t) k q.1 q.2 + f1DropProd (A t) B' k q.1 q.2) t := by
  unfold f1DropProd f1MultiSum
  rw [← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun r _ => ?_
  rw [← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun s _ => ?_
  rw [← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun a0 _ => ?_
  rw [← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun a1 _ => ?_
  set α : Fin 3 → ℕ := ![a0, a1, k - r - s - a0 - a1]
  have hd1 := s4IterYP_hasDerivAt_param 0 α hΩ (hA r) hV hsub (hAd r) hq
  have hd2 := s4IterYP_hasDerivAt_param α 0 hΩ (hB s) hV hsub (hBd s) hq
  have hd1' : HasDerivAt (fun τ => f1IterP α (f1Piece (A τ) r) q) (f1IterP α (f1Piece A' r) q) t := hd1
  have hd2' : HasDerivAt (fun τ => f1IterY α (f1Piece (B τ) s) q) (f1IterY α (f1Piece B' s) q) t := hd2
  exact (hd1'.const_mul (((f1MultiFact α : ℂ))⁻¹)).mul hd2'


/-! ### Part G: Clause (7) (Lemma F.5 Negative-Order Analytic Unit Evolution) -/

private def s4NegSeqs : ℕ → ℕ → List (List (ℕ × ℕ))
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | _ + 1, 0 => []
  | n + 1, r + 1 =>
      (List.range (r + 1)).flatMap fun l =>
        (List.range (r + 1 - l)).flatMap fun a =>
          (s4NegSeqs n (r - l - a)).map fun L => (l, a) :: L

private def s4NegStep (R : F1DropSym) (l a : ℕ) (f : F1PhasePt → ℂ) (q : F1PhasePt) : ℂ :=
  f1MultiSum a fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece R l) q * f1IterY α f q

private def s4NegInvStep (R : F1DropSym) (l a : ℕ) (f : F1PhasePt → ℂ) (q : F1PhasePt) : ℂ :=
  -(f1MultiSum a fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α f q * f1IterY α (f1Piece R l) q)

private def s4ApplyNegSeq (R : ℂ → F1DropSym) : List (ℕ × ℕ) → ℂ → F1PhasePt → ℂ
  | [], _, _ => 1
  | (l, a) :: tl, t, z =>
      ∫ s in (0 : ℝ)..1, t * s4NegStep (R ((s : ℂ) * t)) l a (s4ApplyNegSeq R tl ((s : ℂ) * t)) z

private def s4ApplyNegInvSeq (R : ℂ → F1DropSym) : List (ℕ × ℕ) → ℂ → F1PhasePt → ℂ
  | [], _, _ => 1
  | (l, a) :: tl, t, z =>
      ∫ s in (0 : ℝ)..1, t * s4NegInvStep (R ((s : ℂ) * t)) l a (s4ApplyNegInvSeq R tl ((s : ℂ) * t)) z

private def s4NegIterSum (R : ℂ → F1DropSym) (n r : ℕ) (t : ℂ) (z : F1PhasePt) : ℂ :=
  ((s4NegSeqs n r).map fun L => s4ApplyNegSeq R L t z).sum

private def s4NegInvIterSum (R : ℂ → F1DropSym) (n r : ℕ) (t : ℂ) (z : F1PhasePt) : ℂ :=
  ((s4NegSeqs n r).map fun L => s4ApplyNegInvSeq R L t z).sum

private theorem s4NegSeqs_props (n r : ℕ) :
    ∀ L ∈ s4NegSeqs n r, L.length = n ∧ (L.map fun p => p.1 + p.2 + 1).sum = r := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => intro L hL; simp [s4NegSeqs] at hL; subst hL; simp
    | succ r => intro L hL; simp [s4NegSeqs] at hL
  | succ n ih =>
    cases r with
    | zero => intro L hL; simp [s4NegSeqs] at hL
    | succ r =>
      intro L hL
      simp only [s4NegSeqs, List.mem_flatMap, List.mem_range, List.mem_map] at hL
      rcases hL with ⟨l, hl, a, ha, tl, htl, rfl⟩
      obtain ⟨hlen, hsum⟩ := ih (r - l - a) tl htl
      exact ⟨by simp [hlen], by simp [hsum]; omega⟩

private theorem s4NegSeqs_zero_of_lt {n r : ℕ} (h : r < n) : s4NegSeqs n r = [] := by
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
    cases r with
    | zero => rfl
    | succ r =>
      simp only [s4NegSeqs]
      refine List.flatMap_eq_nil_iff.mpr fun l hl => ?_
      refine List.flatMap_eq_nil_iff.mpr fun a ha => ?_
      have := List.mem_range.mp hl; have := List.mem_range.mp ha
      rw [ih (by omega), List.map_nil]

private theorem s4Sum_neg_pow2 (r : ℕ) :
    (∑ j ∈ Finset.range (r + 1), (j + 1) * 2 ^ (r - j)) + (r + 3) = 2 ^ (r + 2) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have hpull : (∑ j ∈ Finset.range (r + 1), (j + 1) * 2 ^ (r + 1 - j)) =
        2 * ∑ j ∈ Finset.range (r + 1), (j + 1) * 2 ^ (r - j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show r + 1 - j = (r - j) + 1 by omega, pow_succ]; ring
    rw [hpull, show 2 ^ (r + 1 + 2) = 2 * 2 ^ (r + 2) by rw [pow_succ]; ring]; omega

private theorem s4NegSeqs_length_le (n r : ℕ) : (s4NegSeqs n r).length ≤ 2 ^ r * 2 ^ n := by
  induction n generalizing r with
  | zero => cases r <;> simp [s4NegSeqs]
  | succ n ih =>
    cases r with
    | zero => simp [s4NegSeqs]
    | succ r =>
      simp only [s4NegSeqs]
      rw [s4List_length_flatMap, s4List_sum_range_nat]
      have hinner : ∀ l ∈ Finset.range (r + 1),
          ((List.range (r + 1 - l)).flatMap fun a => (s4NegSeqs n (r - l - a)).map fun L => (l, a) :: L).length =
            ∑ a ∈ Finset.range (r + 1 - l), (s4NegSeqs n (r - l - a)).length := fun l _ => by
        rw [s4List_length_flatMap, s4List_sum_range_nat]
        refine Finset.sum_congr rfl fun a _ => List.length_map _
      rw [Finset.sum_congr rfl hinner]
      have hstep : ∑ l ∈ Finset.range (r + 1), ∑ a ∈ Finset.range (r + 1 - l), (s4NegSeqs n (r - l - a)).length ≤
          ∑ l ∈ Finset.range (r + 1), ∑ a ∈ Finset.range (r + 1 - l), 2 ^ (r - l - a) * 2 ^ n :=
        Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun a _ => ih (r - l - a)
      -- Reindex `(l, a)` by `j = l + a ∈ range (r + 1)` (each `j` has `j + 1` pairs `(l, a)`):
      have hreidx : (∑ l ∈ Finset.range (r + 1), ∑ a ∈ Finset.range (r + 1 - l), 2 ^ (r - l - a) * 2 ^ n) =
          (∑ j ∈ Finset.range (r + 1), (j + 1) * 2 ^ (r - j)) * 2 ^ n := by
        have h1 : (∑ l ∈ Finset.range (r + 1), ∑ a ∈ Finset.range (r + 1 - l), 2 ^ (r - l - a) * 2 ^ n) =
            (∑ j ∈ Finset.range (r + 1), ∑ _l ∈ Finset.range (j + 1), 2 ^ (r - j)) * 2 ^ n := by
          rw [Finset.sum_mul]; simp_rw [Finset.sum_mul]
          rw [Finset.sum_sigma', Finset.sum_sigma']
          refine Finset.sum_bij (fun u _ => ⟨u.1 + u.2, u.1⟩)
            (fun u hu => by simp only [Finset.mem_sigma, Finset.mem_range] at hu ⊢; omega)
            (fun u1 hu1 u2 hu2 h => by
              rcases u1 with ⟨l1, a1⟩; rcases u2 with ⟨l2, a2⟩
              simp only [Finset.mem_sigma, Finset.mem_range] at hu1 hu2
              simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
              rcases h with ⟨hs, rfl⟩
              have ha : a1 = a2 := by omega
              subst ha; rfl)
            (fun v hv => by
              rcases v with ⟨j, l⟩
              simp only [Finset.mem_sigma, Finset.mem_range] at hv
              exact ⟨⟨l, j - l⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega,
                by simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]; omega⟩)
            (fun u hu => by simp only [Finset.mem_sigma, Finset.mem_range] at hu; rw [show r - (u.1 + u.2) = r - u.1 - u.2 by omega])
        rw [h1]; congr 1
        refine Finset.sum_congr rfl fun j _ => by simp [Finset.sum_const]
      have hpow : ∑ j ∈ Finset.range (r + 1), (j + 1) * 2 ^ (r - j) ≤ 2 ^ (r + 1) * 2 := by
        have := s4Sum_neg_pow2 r
        rw [show 2 ^ (r + 2) = 2 ^ (r + 1) * 2 by rw [pow_succ]] at this; omega
      calc ∑ l ∈ Finset.range (r + 1), ∑ a ∈ Finset.range (r + 1 - l), (s4NegSeqs n (r - l - a)).length
          ≤ (∑ j ∈ Finset.range (r + 1), (j + 1) * 2 ^ (r - j)) * 2 ^ n := hstep.trans hreidx.le
        _ ≤ (2 ^ (r + 1) * 2) * 2 ^ n := Nat.mul_le_mul_right _ hpow
        _ = 2 ^ (r + 1) * 2 ^ (n + 1) := by rw [pow_succ]; ring

private theorem s4NegUnitPrefix_stab (R : ℂ → F1DropSym) (r k : ℕ) (hk : k ≤ r) (t : ℂ) (y p : F1Coord) :
    f4NegUnitPrefix R r t k y p = f4NegUnitDrop R t k y p := by
  induction r with
  | zero => obtain rfl : k = 0 := Nat.le_zero.mp hk; rfl
  | succ r ih =>
    by_cases hkr : k ≤ r
    · unfold f4NegUnitPrefix; dsimp only; rw [ite_eq_left hkr]; exact ih hkr
    · have hkeq : k = r + 1 := by omega
      subst hkeq; rfl

private theorem s4NegUnitInvPrefix_stab (R : ℂ → F1DropSym) (r k : ℕ) (hk : k ≤ r) (t : ℂ) (y p : F1Coord) :
    f4NegUnitInvPrefix R r t k y p = f4NegUnitInvDrop R t k y p := by
  induction r with
  | zero => obtain rfl : k = 0 := Nat.le_zero.mp hk; rfl
  | succ r ih =>
    by_cases hkr : k ≤ r
    · unfold f4NegUnitInvPrefix; dsimp only; rw [ite_eq_left hkr]; exact ih hkr
    · have hkeq : k = r + 1 := by omega
      subst hkeq; rfl

private theorem s4ApplyNegSeq_joint_analytic
    (hStar : T_holo_star_primitive) (hOsg : T_holo_osgood)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {D_t : Set ℂ} {Ω_μ : Set E} {U : Set F1PhasePt}
    (hDt : f4IsStarTimeDom D_t) (hΩ : IsOpen Ω_μ) (hU : IsOpen U)
    {R : ℂ → E → F1DropSym}
    (hR : ∀ l : ℕ, AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt => R x.1 x.2.1 l x.2.2.1 x.2.2.2) (D_t ×ˢ Ω_μ ×ˢ U))
    (L : List (ℕ × ℕ)) :
    AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt => s4ApplyNegSeq (fun τ => R τ x.2.1) L x.1 x.2.2) (D_t ×ˢ Ω_μ ×ˢ U) ∧
    AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt => s4ApplyNegInvSeq (fun τ => R τ x.2.1) L x.1 x.2.2) (D_t ×ˢ Ω_μ ×ˢ U) := by
  let sw : (ℂ × E) × F1PhasePt →L[ℂ] ℂ × E × F1PhasePt :=
    ((ContinuousLinearMap.fst ℂ ℂ E).comp (ContinuousLinearMap.fst ℂ (ℂ × E) F1PhasePt)).prod
      (((ContinuousLinearMap.snd ℂ ℂ E).comp (ContinuousLinearMap.fst ℂ (ℂ × E) F1PhasePt)).prod
        (ContinuousLinearMap.snd ℂ (ℂ × E) F1PhasePt))
  let sw' : ℂ × E × F1PhasePt →L[ℂ] (ℂ × E) × F1PhasePt :=
    ((ContinuousLinearMap.fst ℂ ℂ (E × F1PhasePt)).prod
      ((ContinuousLinearMap.fst ℂ E F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt)))).prod
      ((ContinuousLinearMap.snd ℂ E F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt)))
  induction L with
  | nil => exact ⟨fun _ _ => analyticAt_const, fun _ _ => analyticAt_const⟩
  | cons p tl ih =>
    rcases p with ⟨l, a⟩
    have hR' : AnalyticOnNhd ℂ (fun y : (ℂ × E) × F1PhasePt => R y.1.1 y.1.2 l y.2.1 y.2.2) ((D_t ×ˢ Ω_μ) ×ˢ U) :=
      fun y hy => (hR l (sw y) ⟨hy.1.1, hy.1.2, hy.2⟩).comp (sw.analyticAt y)
    have hF1 : AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt =>
        s4NegStep (R x.1 x.2.1) l a (s4ApplyNegSeq (fun τ => R τ x.2.1) tl x.1) x.2.2) (D_t ×ˢ Ω_μ ×ˢ U) := by
      intro x hx; unfold s4NegStep f1MultiSum
      refine Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ => ?_
      have htl' : AnalyticOnNhd ℂ (fun y : (ℂ × E) × F1PhasePt =>
          s4ApplyNegSeq (fun τ => R τ y.1.2) tl y.1.1 y.2) ((D_t ×ˢ Ω_μ) ×ˢ U) :=
        fun y hy => (ih.1 (sw y) ⟨hy.1.1, hy.1.2, hy.2⟩).comp (sw.analyticAt y)
      exact (analyticAt_const.mul ((s4JointIterP_analyticOnNhd _ (hDt.1.prod hΩ) hU hR' (sw' x) ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩).comp (sw'.analyticAt x))).mul
        ((s4JointIterY_analyticOnNhd _ (hDt.1.prod hΩ) hU htl' (sw' x) ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩).comp (sw'.analyticAt x))
    have hF2 : AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt =>
        s4NegInvStep (R x.1 x.2.1) l a (s4ApplyNegInvSeq (fun τ => R τ x.2.1) tl x.1) x.2.2) (D_t ×ˢ Ω_μ ×ˢ U) := by
      intro x hx; unfold s4NegInvStep f1MultiSum
      refine (Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ => ?_).neg
      have htl' : AnalyticOnNhd ℂ (fun y : (ℂ × E) × F1PhasePt =>
          s4ApplyNegInvSeq (fun τ => R τ y.1.2) tl y.1.1 y.2) ((D_t ×ˢ Ω_μ) ×ˢ U) :=
        fun y hy => (ih.2 (sw y) ⟨hy.1.1, hy.1.2, hy.2⟩).comp (sw.analyticAt y)
      exact (analyticAt_const.mul ((s4JointIterP_analyticOnNhd _ (hDt.1.prod hΩ) hU htl' (sw' x) ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩).comp (sw'.analyticAt x))).mul
        ((s4JointIterY_analyticOnNhd _ (hDt.1.prod hΩ) hU hR' (sw' x) ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩).comp (sw'.analyticAt x))
    exact ⟨(s4StarPrimitive_analytic hStar hOsg hDt hΩ hU hF1).1,
      (s4StarPrimitive_analytic hStar hOsg hDt hΩ hU hF2).1⟩

private theorem s4NegUnit_eq_iterSum
    (hStar : T_holo_star_primitive) (hOsg : T_holo_osgood)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {D_t : Set ℂ} {Ω_μ : Set E} {U : Set F1PhasePt}
    (hDt : f4IsStarTimeDom D_t) (hΩ : IsOpen Ω_μ) (hU : IsOpen U)
    {R : ℂ → E → F1DropSym}
    (hR : ∀ l : ℕ, AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt => R x.1 x.2.1 l x.2.2.1 x.2.2.2) (D_t ×ˢ Ω_μ ×ˢ U))
    {μ : E} (hμ : μ ∈ Ω_μ) :
    (∀ (r : ℕ), ∀ t ∈ D_t, ∀ z ∈ U,
      f4NegUnitDrop (fun τ => R τ μ) t r z.1 z.2 = ∑ n ∈ Finset.range (r + 1), s4NegIterSum (fun τ => R τ μ) n r t z) ∧
    (∀ (r : ℕ), ∀ t ∈ D_t, ∀ z ∈ U,
      f4NegUnitInvDrop (fun τ => R τ μ) t r z.1 z.2 = ∑ n ∈ Finset.range (r + 1), s4NegInvIterSum (fun τ => R τ μ) n r t z) := by
  let Rμ := fun τ => R τ μ
  let sw : (ℂ × E) × F1PhasePt →L[ℂ] ℂ × E × F1PhasePt :=
    ((ContinuousLinearMap.fst ℂ ℂ E).comp (ContinuousLinearMap.fst ℂ (ℂ × E) F1PhasePt)).prod
      (((ContinuousLinearMap.snd ℂ ℂ E).comp (ContinuousLinearMap.fst ℂ (ℂ × E) F1PhasePt)).prod
        (ContinuousLinearMap.snd ℂ (ℂ × E) F1PhasePt))
  let sw' : ℂ × E × F1PhasePt →L[ℂ] (ℂ × E) × F1PhasePt :=
    ((ContinuousLinearMap.fst ℂ ℂ (E × F1PhasePt)).prod
      ((ContinuousLinearMap.fst ℂ E F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt)))).prod
      ((ContinuousLinearMap.snd ℂ E F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt)))
  have hSeqAna : ∀ (L : List (ℕ × ℕ)) (t : ℂ), t ∈ D_t →
      AnalyticOnNhd ℂ (s4ApplyNegSeq Rμ L t) U ∧ AnalyticOnNhd ℂ (s4ApplyNegInvSeq Rμ L t) U := fun L t ht =>
    ⟨fun z hz => ((s4ApplyNegSeq_joint_analytic hStar hOsg hDt hΩ hU hR L).1 (t, μ, z) ⟨ht, hμ, hz⟩).comp
        (f := fun u : F1PhasePt => (t, μ, u)) (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)),
     fun z hz => ((s4ApplyNegSeq_joint_analytic hStar hOsg hDt hΩ hU hR L).2 (t, μ, z) ⟨ht, hμ, hz⟩).comp
        (f := fun u : F1PhasePt => (t, μ, u)) (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))⟩
  have hInt_list : ∀ {β : Type} (Ms : List β) (F : β → ℝ → ℂ),
      (∀ b ∈ Ms, IntervalIntegrable (F b) MeasureTheory.volume 0 1) →
      (∫ s in (0 : ℝ)..1, (Ms.map fun b => F b s).sum) = (Ms.map fun b => ∫ s in (0 : ℝ)..1, F b s).sum := by
    intro β Ms F hF; induction Ms with
    | nil => simp
    | cons a tl ihM =>
      have hEq : (fun s => ((a :: tl).map fun b => F b s).sum) = fun s => F a s + (tl.map fun b => F b s).sum :=
        funext fun _ => by simp
      have htl_int : IntervalIntegrable (fun s => (tl.map fun b => F b s).sum) MeasureTheory.volume 0 1 := by
        have haux : ∀ (Ns : List β), (∀ b ∈ Ns, IntervalIntegrable (F b) MeasureTheory.volume 0 1) →
            IntervalIntegrable (fun s => (Ns.map fun b => F b s).sum) MeasureTheory.volume 0 1 := by
          intro Ns hNs; induction Ns with
          | nil => exact IntervalIntegrable.zero
          | cons c cs ihc =>
            have heq : (fun s => ((c :: cs).map fun b => F b s).sum) = fun s => F c s + (cs.map fun b => F b s).sum := funext fun _ => by simp
            rw [heq]; exact (hNs c (by simp)).add (ihc fun b hb => hNs b (by simp [hb]))
        exact haux tl (fun b hb => hF b (by simp [hb]))
      rw [hEq, intervalIntegral.integral_add (hF a (by simp)) htl_int, ihM (fun b hb => hF b (by simp [hb]))]; simp
  have hCont_step : ∀ (L : List (ℕ × ℕ)) (l a : ℕ) (t : ℂ) (z : F1PhasePt), t ∈ D_t → z ∈ U →
      ContinuousOn (fun s : ℝ => t * s4NegStep (Rμ ((s : ℂ) * t)) l a (s4ApplyNegSeq Rμ L ((s : ℂ) * t)) z) (Set.uIcc (0 : ℝ) 1) ∧
      ContinuousOn (fun s : ℝ => t * s4NegInvStep (Rμ ((s : ℂ) * t)) l a (s4ApplyNegInvSeq Rμ L ((s : ℂ) * t)) z) (Set.uIcc (0 : ℝ) 1) := by
    intro L l a t z ht hz
    have hR' : AnalyticOnNhd ℂ (fun y : (ℂ × E) × F1PhasePt => R y.1.1 y.1.2 l y.2.1 y.2.2) ((D_t ×ˢ Ω_μ) ×ˢ U) :=
      fun y hy => (hR l (sw y) ⟨hy.1.1, hy.1.2, hy.2⟩).comp (sw.analyticAt y)
    have hL1' : AnalyticOnNhd ℂ (fun y : (ℂ × E) × F1PhasePt => s4ApplyNegSeq (fun τ => R τ y.1.2) L y.1.1 y.2) ((D_t ×ˢ Ω_μ) ×ˢ U) :=
      fun y hy => ((s4ApplyNegSeq_joint_analytic hStar hOsg hDt hΩ hU hR L).1 (sw y) ⟨hy.1.1, hy.1.2, hy.2⟩).comp (sw.analyticAt y)
    have hL2' : AnalyticOnNhd ℂ (fun y : (ℂ × E) × F1PhasePt => s4ApplyNegInvSeq (fun τ => R τ y.1.2) L y.1.1 y.2) ((D_t ×ˢ Ω_μ) ×ˢ U) :=
      fun y hy => ((s4ApplyNegSeq_joint_analytic hStar hOsg hDt hΩ hU hR L).2 (sw y) ⟨hy.1.1, hy.1.2, hy.2⟩).comp (sw.analyticAt y)
    constructor
    · intro s hs; rw [Set.uIcc_of_le zero_le_one] at hs; have hst := hDt.2.2 t ht s hs
      have hana : AnalyticAt ℂ (fun x : ℂ × E × F1PhasePt => s4NegStep (R x.1 x.2.1) l a (s4ApplyNegSeq (fun τ => R τ x.2.1) L x.1) x.2.2) ((s : ℂ) * t, μ, z) := by
        unfold s4NegStep f1MultiSum; refine Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ => ?_
        exact (analyticAt_const.mul ((s4JointIterP_analyticOnNhd _ (hDt.1.prod hΩ) hU hR' (sw' ((s : ℂ) * t, μ, z)) ⟨⟨hst, hμ⟩, hz⟩).comp (sw'.analyticAt ((s : ℂ) * t, μ, z)))).mul
          ((s4JointIterY_analyticOnNhd _ (hDt.1.prod hΩ) hU hL1' (sw' ((s : ℂ) * t, μ, z)) ⟨⟨hst, hμ⟩, hz⟩).comp (sw'.analyticAt ((s : ℂ) * t, μ, z)))
      have hmap : ContinuousAt (fun σ : ℝ => ((σ : ℂ) * t, μ, z)) s :=
        ((Complex.continuous_ofReal.continuousAt.mul continuousAt_const).prodMk continuousAt_const)
      exact (continuousAt_const.mul (ContinuousAt.comp (g := fun x : ℂ × E × F1PhasePt => s4NegStep (R x.1 x.2.1) l a (s4ApplyNegSeq (fun τ => R τ x.2.1) L x.1) x.2.2) (f := fun σ : ℝ => ((σ : ℂ) * t, μ, z)) hana.continuousAt hmap)).continuousWithinAt
    · intro s hs; rw [Set.uIcc_of_le zero_le_one] at hs; have hst := hDt.2.2 t ht s hs
      have hana : AnalyticAt ℂ (fun x : ℂ × E × F1PhasePt => s4NegInvStep (R x.1 x.2.1) l a (s4ApplyNegInvSeq (fun τ => R τ x.2.1) L x.1) x.2.2) ((s : ℂ) * t, μ, z) := by
        unfold s4NegInvStep f1MultiSum; refine (Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ => ?_).neg
        exact (analyticAt_const.mul ((s4JointIterP_analyticOnNhd _ (hDt.1.prod hΩ) hU hL2' (sw' ((s : ℂ) * t, μ, z)) ⟨⟨hst, hμ⟩, hz⟩).comp (sw'.analyticAt ((s : ℂ) * t, μ, z)))).mul
          ((s4JointIterY_analyticOnNhd _ (hDt.1.prod hΩ) hU hR' (sw' ((s : ℂ) * t, μ, z)) ⟨⟨hst, hμ⟩, hz⟩).comp (sw'.analyticAt ((s : ℂ) * t, μ, z)))
      have hmap : ContinuousAt (fun σ : ℝ => ((σ : ℂ) * t, μ, z)) s :=
        ((Complex.continuous_ofReal.continuousAt.mul continuousAt_const).prodMk continuousAt_const)
      exact (continuousAt_const.mul (ContinuousAt.comp (g := fun x : ℂ × E × F1PhasePt => s4NegInvStep (R x.1 x.2.1) l a (s4ApplyNegInvSeq (fun τ => R τ x.2.1) L x.1) x.2.2) (f := fun σ : ℝ => ((σ : ℂ) * t, μ, z)) hana.continuousAt hmap)).continuousWithinAt
  have hStep_list_sum : ∀ {β : Type} (Ms : List β) (τ : ℂ) (l a : ℕ) (F : β → F1PhasePt → ℂ),
      (∀ b ∈ Ms, AnalyticOnNhd ℂ (F b) U) → ∀ z ∈ U,
      s4NegStep (Rμ τ) l a (fun w => (Ms.map fun b => F b w).sum) z = (Ms.map fun b => s4NegStep (Rμ τ) l a (F b) z).sum ∧
      s4NegInvStep (Rμ τ) l a (fun w => (Ms.map fun b => F b w).sum) z = (Ms.map fun b => s4NegInvStep (Rμ τ) l a (F b) z).sum := by
    intro β Ms τ l a F hF z hz
    induction Ms with
    | nil =>
      constructor
      · simp only [List.map_nil, List.sum_nil]; unfold s4NegStep f1MultiSum
        refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
        dsimp only; have h0 : f1IterY ![a0, a1, a - a0 - a1] (fun _ => 0) z = 0 := s4IterYP_zero _ 0 hU z hz; rw [h0, mul_zero]
      · simp only [List.map_nil, List.sum_nil]; unfold s4NegInvStep f1MultiSum
        rw [neg_eq_zero]; refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
        dsimp only; have h0 : f1IterP ![a0, a1, a - a0 - a1] (fun _ => 0) z = 0 := s4IterYP_zero 0 _ hU z hz; rw [h0, mul_zero, zero_mul]
    | cons c tl ihM =>
      have hFc : AnalyticOnNhd ℂ (F c) U := hF c (by simp)
      have hFtl : AnalyticOnNhd ℂ (fun w => (tl.map fun b => F b w).sum) U := by
        intro w hw; have haux : ∀ (Ns : List β), (∀ b ∈ Ns, AnalyticOnNhd ℂ (F b) U) →
            AnalyticAt ℂ (fun u => (Ns.map fun b => F b u).sum) w := by
          intro Ns hNs; induction Ns with
          | nil => exact (show AnalyticAt ℂ (fun _ => (0 : ℂ)) w from analyticAt_const)
          | cons d ds ihd =>
            have heq : (fun u => ((d :: ds).map fun b => F b u).sum) = fun u => F d u + (ds.map fun b => F b u).sum := funext fun _ => by simp
            rw [heq]; exact (hNs d (by simp) w hw).add (ihd fun b hb => hNs b (by simp [hb]))
        exact haux tl (fun b hb => hF b (by simp [hb]))
      have hEq : (fun w => ((c :: tl).map fun b => F b w).sum) = fun w => F c w + (tl.map fun b => F b w).sum := funext fun _ => by simp
      have ih' := ihM (fun b hb => hF b (by simp [hb]))
      constructor
      · rw [hEq]; simp only [List.map_cons, List.sum_cons, ← ih'.1]
        unfold s4NegStep f1MultiSum
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
        dsimp only; rw [s4IterY_add _ hU hFc hFtl z hz, mul_add]
      · rw [hEq]; simp only [List.map_cons, List.sum_cons, ← ih'.2]
        unfold s4NegInvStep f1MultiSum; rw [← neg_add]; apply congrArg Neg.neg
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
        dsimp only; rw [s4IterP_add _ hU hFc hFtl z hz]; ring
  have hStep_finset : ∀ {β : Type} (s : Finset β) (τ : ℂ) (l a : ℕ) (F : β → F1PhasePt → ℂ),
      (∀ b ∈ s, AnalyticOnNhd ℂ (F b) U) → ∀ z ∈ U,
      s4NegStep (Rμ τ) l a (fun w => ∑ b ∈ s, F b w) z = ∑ b ∈ s, s4NegStep (Rμ τ) l a (F b) z ∧
      s4NegInvStep (Rμ τ) l a (fun w => ∑ b ∈ s, F b w) z = ∑ b ∈ s, s4NegInvStep (Rμ τ) l a (F b) z := by
    intro β s τ l a F hF z hz
    classical
    induction s using Finset.induction_on with
    | empty =>
      constructor
      · simp only [Finset.sum_empty]; unfold s4NegStep f1MultiSum
        refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
        dsimp only; have h0 : f1IterY ![a0, a1, a - a0 - a1] (fun _ => 0) z = 0 := s4IterYP_zero _ 0 hU z hz; rw [h0, mul_zero]
      · simp only [Finset.sum_empty]; unfold s4NegInvStep f1MultiSum; rw [neg_eq_zero]
        refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
        dsimp only; have h0 : f1IterP ![a0, a1, a - a0 - a1] (fun _ => 0) z = 0 := s4IterYP_zero 0 _ hU z hz; rw [h0, mul_zero, zero_mul]
    | insert b T hb ihT =>
      have hFb := hF b (Finset.mem_insert_self b T)
      have hFT : AnalyticOnNhd ℂ (fun w => ∑ c ∈ T, F c w) U := fun w hw =>
        Finset.analyticAt_fun_sum T fun c hc => hF c (Finset.mem_insert_of_mem hc) w hw
      have hEq : (fun w => ∑ c ∈ insert b T, F c w) = fun w => F b w + ∑ c ∈ T, F c w := funext fun _ => Finset.sum_insert hb
      have ih' := ihT (fun c hc => hF c (Finset.mem_insert_of_mem hc))
      constructor
      · rw [hEq, Finset.sum_insert hb, ← ih'.1]; unfold s4NegStep f1MultiSum
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
        dsimp only; rw [s4IterY_add _ hU hFb hFT z hz, mul_add]
      · rw [hEq, Finset.sum_insert hb, ← ih'.2]; unfold s4NegInvStep f1MultiSum
        rw [← neg_add]; apply congrArg Neg.neg
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
        dsimp only; rw [s4IterP_add _ hU hFb hFT z hz]; ring
  have hAnaIter : ∀ (n k : ℕ) (τ : ℂ), τ ∈ D_t →
      AnalyticOnNhd ℂ (s4NegIterSum Rμ n k τ) U ∧ AnalyticOnNhd ℂ (s4NegInvIterSum Rμ n k τ) U := by
    intro n k τ hτ
    have haux1 : ∀ (Ms : List (List (ℕ × ℕ))), AnalyticOnNhd ℂ (fun w => (Ms.map fun L => s4ApplyNegSeq Rμ L τ w).sum) U := by
      intro Ms; induction Ms with
      | nil => exact fun _ _ => (show AnalyticAt ℂ (fun _ => (0 : ℂ)) _ from analyticAt_const)
      | cons a tl iht =>
        have heq : (fun w => ((a :: tl).map fun L => s4ApplyNegSeq Rμ L τ w).sum) =
            fun w => s4ApplyNegSeq Rμ a τ w + (tl.map fun L => s4ApplyNegSeq Rμ L τ w).sum := funext fun _ => by simp
        rw [heq]; exact fun w hw => ((hSeqAna a τ hτ).1 w hw).add (iht w hw)
    have haux2 : ∀ (Ms : List (List (ℕ × ℕ))), AnalyticOnNhd ℂ (fun w => (Ms.map fun L => s4ApplyNegInvSeq Rμ L τ w).sum) U := by
      intro Ms; induction Ms with
      | nil => exact fun _ _ => (show AnalyticAt ℂ (fun _ => (0 : ℂ)) _ from analyticAt_const)
      | cons a tl iht =>
        have heq : (fun w => ((a :: tl).map fun L => s4ApplyNegInvSeq Rμ L τ w).sum) =
            fun w => s4ApplyNegInvSeq Rμ a τ w + (tl.map fun L => s4ApplyNegInvSeq Rμ L τ w).sum := funext fun _ => by simp
        rw [heq]; exact fun w hw => ((hSeqAna a τ hτ).2 w hw).add (iht w hw)
    exact ⟨haux1 (s4NegSeqs n k), haux2 (s4NegSeqs n k)⟩
  have hBoth : ∀ (r : ℕ), ∀ t ∈ D_t, ∀ z ∈ U,
      f4NegUnitDrop Rμ t r z.1 z.2 = ∑ n ∈ Finset.range (r + 1), s4NegIterSum Rμ n r t z ∧
      f4NegUnitInvDrop Rμ t r z.1 z.2 = ∑ n ∈ Finset.range (r + 1), s4NegInvIterSum Rμ n r t z := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      cases r with
      | zero => intro _ _ _ _; simp [f4NegUnitDrop, f4NegUnitPrefix, f4NegUnitInvDrop, f4NegUnitInvPrefix,
          f1DropOne, s4NegIterSum, s4NegInvIterSum, s4NegSeqs, s4ApplyNegSeq, s4ApplyNegInvSeq]
      | succ r =>
        intro t ht z hz
        have hIterInt : ∀ (n l a : ℕ),
            IntervalIntegrable (fun s : ℝ => t * s4NegStep (Rμ ((s : ℂ) * t)) l a (s4NegIterSum Rμ n (r - l - a) ((s : ℂ) * t)) z) MeasureTheory.volume 0 1 ∧
            IntervalIntegrable (fun s : ℝ => t * s4NegInvStep (Rμ ((s : ℂ) * t)) l a (s4NegInvIterSum Rμ n (r - l - a) ((s : ℂ) * t)) z) MeasureTheory.volume 0 1 := by
          intro n l a
          have hCL1 : ∀ (Ms : List (List (ℕ × ℕ))), ContinuousOn (fun s : ℝ =>
              (Ms.map fun L => t * s4NegStep (Rμ ((s : ℂ) * t)) l a (s4ApplyNegSeq Rμ L ((s : ℂ) * t)) z).sum) (Set.uIcc (0 : ℝ) 1) := by
            intro Ms; induction Ms with
            | nil => simp; exact continuousOn_const
            | cons c tl iht =>
              have heq : (fun s : ℝ => ((c :: tl).map fun L => t * s4NegStep (Rμ ((s : ℂ) * t)) l a (s4ApplyNegSeq Rμ L ((s : ℂ) * t)) z).sum) =
                  fun s : ℝ => t * s4NegStep (Rμ ((s : ℂ) * t)) l a (s4ApplyNegSeq Rμ c ((s : ℂ) * t)) z +
                    (tl.map fun L => t * s4NegStep (Rμ ((s : ℂ) * t)) l a (s4ApplyNegSeq Rμ L ((s : ℂ) * t)) z).sum := funext fun _ => by simp only [List.map_cons, List.sum_cons]
              rw [heq]; exact (hCont_step c l a t z ht hz).1.add iht
          have hCL2 : ∀ (Ms : List (List (ℕ × ℕ))), ContinuousOn (fun s : ℝ =>
              (Ms.map fun L => t * s4NegInvStep (Rμ ((s : ℂ) * t)) l a (s4ApplyNegInvSeq Rμ L ((s : ℂ) * t)) z).sum) (Set.uIcc (0 : ℝ) 1) := by
            intro Ms; induction Ms with
            | nil => simp; exact continuousOn_const
            | cons c tl iht =>
              have heq : (fun s : ℝ => ((c :: tl).map fun L => t * s4NegInvStep (Rμ ((s : ℂ) * t)) l a (s4ApplyNegInvSeq Rμ L ((s : ℂ) * t)) z).sum) =
                  fun s : ℝ => t * s4NegInvStep (Rμ ((s : ℂ) * t)) l a (s4ApplyNegInvSeq Rμ c ((s : ℂ) * t)) z +
                    (tl.map fun L => t * s4NegInvStep (Rμ ((s : ℂ) * t)) l a (s4ApplyNegInvSeq Rμ L ((s : ℂ) * t)) z).sum := funext fun _ => by simp only [List.map_cons, List.sum_cons]
              rw [heq]; exact (hCont_step c l a t z ht hz).2.add iht
          have hmul_list : ∀ (Ms : List (List (ℕ × ℕ))) (g : List (ℕ × ℕ) → ℂ), (Ms.map fun L => t * g L).sum = t * (Ms.map g).sum := by
            intro Ms g; induction Ms with
            | nil => simp
            | cons c tl iht => simp [iht, mul_add]
          constructor
          · refine ((hCL1 (s4NegSeqs n (r - l - a))).congr fun s hs => ?_).intervalIntegrable
            rw [Set.uIcc_of_le zero_le_one] at hs
            rw [hmul_list]; congr 1
            exact (hStep_list_sum (s4NegSeqs n (r - l - a)) ((s : ℂ) * t) l a _ (fun L _ => (hSeqAna L _ (hDt.2.2 t ht s hs)).1) z hz).1
          · refine ((hCL2 (s4NegSeqs n (r - l - a))).congr fun s hs => ?_).intervalIntegrable
            rw [Set.uIcc_of_le zero_le_one] at hs
            rw [hmul_list]; congr 1
            exact (hStep_list_sum (s4NegSeqs n (r - l - a)) ((s : ℂ) * t) l a _ (fun L _ => (hSeqAna L _ (hDt.2.2 t ht s hs)).2) z hz).2
        have hmul_list : ∀ (Ms : List (List (ℕ × ℕ))) (g : List (ℕ × ℕ) → ℂ), (Ms.map fun L => t * g L).sum = t * (Ms.map g).sum := by
          intro Ms g; induction Ms with
          | nil => simp
          | cons c tl iht => simp [iht, mul_add]
        have hIntFin : ∀ {β : Type} (S : Finset β) (F : β → ℝ → ℂ),
            (∀ b ∈ S, IntervalIntegrable (F b) MeasureTheory.volume 0 1) →
            IntervalIntegrable (fun s => ∑ b ∈ S, F b s) MeasureTheory.volume 0 1 := by
          classical
          intro β S F hF
          induction S using Finset.induction_on with
          | empty => simp
          | insert b T hb ihT =>
            have heq : (fun s => ∑ c ∈ insert b T, F c s) = fun s => F b s + ∑ c ∈ T, F c s :=
              funext fun _ => Finset.sum_insert hb
            rw [heq]
            exact (hF b (Finset.mem_insert_self b T)).add (ihT fun c hc => hF c (Finset.mem_insert_of_mem hc))
        constructor
        · -- `f4NegUnitDrop`:
          unfold f4NegUnitDrop; conv_lhs => unfold f4NegUnitPrefix
          dsimp only; rw [ite_eq_right (by omega : ¬ (r + 1 ≤ r)), ite_eq_left rfl]
          rw [Finset.sum_range_succ', show s4NegIterSum Rμ 0 (r + 1) t z = 0 by simp [s4NegIterSum, s4NegSeqs], add_zero]
          have hstep : ∀ n ∈ Finset.range (r + 1), s4NegIterSum Rμ (n + 1) (r + 1) t z =
              ∑ l ∈ Finset.range (r + 1), ∑ a ∈ Finset.range (r + 1 - l),
                ∫ s in (0 : ℝ)..1, t * s4NegStep (Rμ ((s : ℂ) * t)) l a (s4NegIterSum Rμ n (r - l - a) ((s : ℂ) * t)) z := by
            intro n _; unfold s4NegIterSum; simp only [s4NegSeqs]
            rw [s4List_sum_flatMap_complex, s4List_sum_range_complex]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [s4List_sum_flatMap_complex, s4List_sum_range_complex]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [List.map_map]; simp only [Function.comp_def, s4ApplyNegSeq]
            rw [← hInt_list _ _ (fun L _ => (hCont_step L l a t z ht hz).1.intervalIntegrable)]
            refine intervalIntegral.integral_congr fun s hs => ?_
            rw [Set.uIcc_of_le zero_le_one] at hs; rw [hmul_list]; congr 1
            exact ((hStep_list_sum _ ((s : ℂ) * t) l a _ (fun L _ => (hSeqAna L _ (hDt.2.2 t ht s hs)).1) z hz).1).symm
          rw [Finset.sum_congr rfl hstep]
          have hpull_a : ∀ n l, (∑ a ∈ Finset.range (r + 1 - l),
                ∫ s in (0 : ℝ)..1, t * s4NegStep (Rμ ((s : ℂ) * t)) l a (s4NegIterSum Rμ n (r - l - a) ((s : ℂ) * t)) z) =
              ∫ s in (0 : ℝ)..1, ∑ a ∈ Finset.range (r + 1 - l),
                t * s4NegStep (Rμ ((s : ℂ) * t)) l a (s4NegIterSum Rμ n (r - l - a) ((s : ℂ) * t)) z := fun n l =>
            (intervalIntegral.integral_finsetSum fun a _ => (hIterInt n l a).1).symm
          have hpull_l : ∀ n, (∑ l ∈ Finset.range (r + 1), ∑ a ∈ Finset.range (r + 1 - l),
                ∫ s in (0 : ℝ)..1, t * s4NegStep (Rμ ((s : ℂ) * t)) l a (s4NegIterSum Rμ n (r - l - a) ((s : ℂ) * t)) z) =
              ∫ s in (0 : ℝ)..1, ∑ l ∈ Finset.range (r + 1), ∑ a ∈ Finset.range (r + 1 - l),
                t * s4NegStep (Rμ ((s : ℂ) * t)) l a (s4NegIterSum Rμ n (r - l - a) ((s : ℂ) * t)) z := fun n => by
            simp_rw [hpull_a]
            exact (intervalIntegral.integral_finsetSum fun l _ => hIntFin _ _ fun a _ => (hIterInt n l a).1).symm
          simp_rw [hpull_l]
          rw [← intervalIntegral.integral_finsetSum (fun n _ =>
            hIntFin _ _ fun l _ => hIntFin _ _ fun a _ => (hIterInt n l a).1)]
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [Set.uIcc_of_le zero_le_one] at hs; have hst := hDt.2.2 t ht s hs
          rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]; apply congrArg (fun w => t * w)
          unfold f1DropProd
          refine Finset.sum_congr rfl fun l hl => ?_
          have hlr : l ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          rw [Finset.sum_comm]
          -- Reindex `a = r - l - k` (`k ∈ range (r + 1 - l)`) and shrink `n ∈ range (r + 1)` to `range (k + 1)`:
          symm
          refine Finset.sum_bij (fun a _ => r - l - a)
            (fun a ha => Finset.mem_range.mpr (by have := Finset.mem_range.mp ha; omega))
            (fun a1 ha1 a2 ha2 h => by have := Finset.mem_range.mp ha1; have := Finset.mem_range.mp ha2; omega)
            (fun k hk => ⟨r - l - k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega),
              by have := Finset.mem_range.mp hk; omega⟩)
            (fun a ha => ?_)
          have hal : a ≤ r - l := by have := Finset.mem_range.mp ha; omega
          have hsub_eq : r - l - (r - l - a) = a := by omega
          rw [hsub_eq, ← (hStep_finset (Finset.range (r + 1)) ((s : ℂ) * t) l a _
            (fun n _ => (hAnaIter n (r - l - a) _ hst).1) z hz).1]
          have hshrink : Set.EqOn (fun w => ∑ n ∈ Finset.range (r + 1), s4NegIterSum Rμ n (r - l - a) ((s : ℂ) * t) w)
              (f1Piece (f4NegUnitPrefix Rμ r ((s : ℂ) * t)) (r - l - a)) U := by
            intro w hw
            rw [show f1Piece _ (r - l - a) w = f4NegUnitDrop Rμ ((s : ℂ) * t) (r - l - a) w.1 w.2 from
              s4NegUnitPrefix_stab Rμ r (r - l - a) (by omega) _ w.1 w.2,
              (ih (r - l - a) (by omega) ((s : ℂ) * t) hst w hw).1]
            symm
            refine Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hnot => ?_
            have hlt : r - l - a < n := by simp only [Finset.mem_range] at hnot; omega
            unfold s4NegIterSum; rw [s4NegSeqs_zero_of_lt hlt]; rfl
          unfold s4NegStep f1MultiSum
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          dsimp only; rw [s4IterY_congr _ hU hshrink hz]
        · -- `f4NegUnitInvDrop`:
          unfold f4NegUnitInvDrop; conv_lhs => unfold f4NegUnitInvPrefix
          dsimp only; rw [ite_eq_right (by omega : ¬ (r + 1 ≤ r)), ite_eq_left rfl]
          rw [Finset.sum_range_succ', show s4NegInvIterSum Rμ 0 (r + 1) t z = 0 by simp [s4NegInvIterSum, s4NegSeqs], add_zero]
          have hstep : ∀ n ∈ Finset.range (r + 1), s4NegInvIterSum Rμ (n + 1) (r + 1) t z =
              ∑ l ∈ Finset.range (r + 1), ∑ a ∈ Finset.range (r + 1 - l),
                ∫ s in (0 : ℝ)..1, t * s4NegInvStep (Rμ ((s : ℂ) * t)) l a (s4NegInvIterSum Rμ n (r - l - a) ((s : ℂ) * t)) z := by
            intro n _; unfold s4NegInvIterSum; simp only [s4NegSeqs]
            rw [s4List_sum_flatMap_complex, s4List_sum_range_complex]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [s4List_sum_flatMap_complex, s4List_sum_range_complex]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [List.map_map]; simp only [Function.comp_def, s4ApplyNegInvSeq]
            rw [← hInt_list _ _ (fun L _ => (hCont_step L l a t z ht hz).2.intervalIntegrable)]
            refine intervalIntegral.integral_congr fun s hs => ?_
            rw [Set.uIcc_of_le zero_le_one] at hs; rw [hmul_list]; congr 1
            exact ((hStep_list_sum _ ((s : ℂ) * t) l a _ (fun L _ => (hSeqAna L _ (hDt.2.2 t ht s hs)).2) z hz).2).symm
          rw [Finset.sum_congr rfl hstep]
          have hpull_a : ∀ n l, (∑ a ∈ Finset.range (r + 1 - l),
                ∫ s in (0 : ℝ)..1, t * s4NegInvStep (Rμ ((s : ℂ) * t)) l a (s4NegInvIterSum Rμ n (r - l - a) ((s : ℂ) * t)) z) =
              ∫ s in (0 : ℝ)..1, ∑ a ∈ Finset.range (r + 1 - l),
                t * s4NegInvStep (Rμ ((s : ℂ) * t)) l a (s4NegInvIterSum Rμ n (r - l - a) ((s : ℂ) * t)) z := fun n l =>
            (intervalIntegral.integral_finsetSum fun a _ => (hIterInt n l a).2).symm
          have hpull_l : ∀ n, (∑ l ∈ Finset.range (r + 1), ∑ a ∈ Finset.range (r + 1 - l),
                ∫ s in (0 : ℝ)..1, t * s4NegInvStep (Rμ ((s : ℂ) * t)) l a (s4NegInvIterSum Rμ n (r - l - a) ((s : ℂ) * t)) z) =
              ∫ s in (0 : ℝ)..1, ∑ l ∈ Finset.range (r + 1), ∑ a ∈ Finset.range (r + 1 - l),
                t * s4NegInvStep (Rμ ((s : ℂ) * t)) l a (s4NegInvIterSum Rμ n (r - l - a) ((s : ℂ) * t)) z := fun n => by
            simp_rw [hpull_a]
            exact (intervalIntegral.integral_finsetSum fun l _ => hIntFin _ _ fun a _ => (hIterInt n l a).2).symm
          simp_rw [hpull_l]
          rw [← intervalIntegral.integral_finsetSum (fun n _ =>
            hIntFin _ _ fun l _ => hIntFin _ _ fun a _ => (hIterInt n l a).2),
            ← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [Set.uIcc_of_le zero_le_one] at hs; have hst := hDt.2.2 t ht s hs
          rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]; rw [← mul_neg]
          apply congrArg (fun w => t * w)
          unfold f1DropProd
          -- Reindex `(k, l)` in `f1DropProd prev R r` to `(l, a = r - l - k)`:
          have hswap_kl : (∑ k ∈ Finset.range (r + 1), ∑ l ∈ Finset.range (r + 1 - k),
                f1MultiSum (r - k - l) fun α => ((f1MultiFact α : ℂ))⁻¹ *
                  f1IterP α (f1Piece (f4NegUnitInvPrefix Rμ r ((s : ℂ) * t)) k) z * f1IterY α (f1Piece (Rμ ((s : ℂ) * t)) l) z) =
              ∑ l ∈ Finset.range (r + 1), ∑ a ∈ Finset.range (r + 1 - l),
                f1MultiSum a fun α => ((f1MultiFact α : ℂ))⁻¹ *
                  f1IterP α (f1Piece (f4NegUnitInvPrefix Rμ r ((s : ℂ) * t)) (r - l - a)) z *
                  f1IterY α (f1Piece (Rμ ((s : ℂ) * t)) l) z := by
            rw [Finset.sum_sigma', Finset.sum_sigma']
            refine Finset.sum_bij (fun u _ => ⟨u.2, r - u.1 - u.2⟩)
              (fun u hu => by simp only [Finset.mem_sigma, Finset.mem_range] at hu ⊢; omega)
              (fun u1 hu1 u2 hu2 h => by
                rcases u1 with ⟨k1, l1⟩; rcases u2 with ⟨k2, l2⟩
                simp only [Finset.mem_sigma, Finset.mem_range] at hu1 hu2
                simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
                rcases h with ⟨rfl, ha⟩
                have hk : k1 = k2 := by omega
                subst hk; rfl)
              (fun v hv => by
                rcases v with ⟨l, a⟩
                simp only [Finset.mem_sigma, Finset.mem_range] at hv
                exact ⟨⟨r - l - a, l⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega,
                  by simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]; omega⟩)
              (fun u hu => by simp only [Finset.mem_sigma, Finset.mem_range] at hu; rw [show r - u.2 - (r - u.1 - u.2) = u.1 by omega])
          rw [hswap_kl, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun l hl => ?_
          rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a ha => ?_
          have hal : a ≤ r - l := by have := Finset.mem_range.mp ha; omega
          rw [← (hStep_finset (Finset.range (r + 1)) ((s : ℂ) * t) l a _
            (fun n _ => (hAnaIter n (r - l - a) _ hst).2) z hz).2]
          have hshrink : Set.EqOn (fun w => ∑ n ∈ Finset.range (r + 1), s4NegInvIterSum Rμ n (r - l - a) ((s : ℂ) * t) w)
              (f1Piece (f4NegUnitInvPrefix Rμ r ((s : ℂ) * t)) (r - l - a)) U := by
            intro w hw
            rw [show f1Piece _ (r - l - a) w = f4NegUnitInvDrop Rμ ((s : ℂ) * t) (r - l - a) w.1 w.2 from
              s4NegUnitInvPrefix_stab Rμ r (r - l - a) (by omega) _ w.1 w.2,
              (ih (r - l - a) (by omega) ((s : ℂ) * t) hst w hw).2]
            symm
            refine Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hnot => ?_
            have hlt : r - l - a < n := by simp only [Finset.mem_range] at hnot; omega
            unfold s4NegInvIterSum; rw [s4NegSeqs_zero_of_lt hlt]; rfl
          unfold s4NegInvStep f1MultiSum; apply congrArg Neg.neg
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          dsimp only; rw [s4IterP_congr _ hU hshrink hz]
  exact ⟨fun r t ht z hz => (hBoth r t ht z hz).1, fun r t ht z hz => (hBoth r t ht z hz).2⟩

/-- Clause (7a): Lemma F.5 Gevrey-1 factorial bound `‖C_{-r}(t)‖ ≤ e^{2 M_R T} (2 D_R)^r r!`. -/
private theorem s4Clause7a
    (hStar : T_holo_star_primitive) (hOsg : T_holo_osgood)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (D_t S_t : Set ℂ) (T : ℝ) (Ω_μ S : Set E) (U K : Set F1PhasePt)
    (R : ℂ → E → F1DropSym) (δ rP M_R A_R D_R : ℝ)
    (hDt : f4IsStarTimeDom D_t) (hT0 : 0 ≤ T) (hStD : S_t ⊆ D_t) (hStT : ∀ t ∈ S_t, ‖t‖ ≤ T)
    (hSt_star : ∀ t ∈ S_t, ∀ σ : ℝ, σ ∈ Set.Icc (0 : ℝ) 1 → (σ : ℂ) * t ∈ S_t)
    (hΩ : IsOpen Ω_μ) (hSΩ : S ⊆ Ω_μ) (hU : IsOpen U) (hδ : 0 < δ) (hrP : 0 < rP)
    (hMR0 : 0 ≤ M_R) (hAR0 : 0 < A_R) (hDR_ge : max 1 (max A_R (Real.exp 1 * (3 / rP) / δ)) ≤ D_R)
    (hUsub : f4Thicken (f4Thicken K δ 0) 0 rP ⊆ U)
    (hR : ∀ l : ℕ, AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt => R x.1 x.2.1 l x.2.2.1 x.2.2.2) (D_t ×ˢ Ω_μ ×ˢ U))
    (hRbd : ∀ t ∈ S_t, ∀ μ ∈ S, ∀ l : ℕ, ∀ z ∈ f4Thicken (f4Thicken K δ 0) 0 rP,
      ‖R t μ l z.1 z.2‖ ≤ M_R * A_R ^ (l + 1) * ((l + 1).factorial : ℝ)) :
    ∀ t ∈ S_t, ∀ μ ∈ S, ∀ q ∈ K, ∀ r : ℕ,
      ‖f4NegUnitDrop (fun τ => R τ μ) t r q.1 q.2‖ ≤ f4NegUnitBound M_R D_R T r := by
  have hDR_ge1 : (1 : ℝ) ≤ D_R := le_trans (le_max_left _ _) hDR_ge
  have hAR_le : A_R ≤ D_R := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hDR_ge
  have hE_le : Real.exp 1 * (3 / rP) / δ ≤ D_R := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hDR_ge
  have hDR0 : 0 ≤ D_R := le_trans zero_le_one hDR_ge1
  have hTh_mono : ∀ {a b : ℝ}, a ≤ b → f4Thicken K a 0 ⊆ f4Thicken K b 0 := fun hab w ⟨q, hq, hw1, hw2⟩ =>
    ⟨q, hq, Metric.closedBall_subset_closedBall hab hw1, hw2⟩
  intro t ht μ hμ q hq r
  have hμΩ : μ ∈ Ω_μ := hSΩ hμ
  have hqU : q ∈ U := hUsub ⟨q, ⟨q, hq, Metric.mem_closedBall_self hδ.le, Metric.mem_closedBall_self le_rfl⟩,
    Metric.mem_closedBall_self le_rfl, Metric.mem_closedBall_self hrP.le⟩
  have hNested : ∀ (c : ℝ), 0 < c → ∀ (L : List (ℕ × ℕ)) (ρ1 : ℝ), 0 ≤ ρ1 →
      ρ1 + c * ((L.map Prod.snd).sum : ℝ) ≤ δ → ∀ τ ∈ S_t, ∀ z ∈ f4Thicken K ρ1 0,
      ‖s4ApplyNegSeq (fun σ => R σ μ) L τ z‖ ≤
        M_R ^ L.length * A_R ^ (L.map fun p => p.1 + 1).sum *
          (((L.map fun p => (p.1 + 1).factorial).prod : ℕ) : ℝ) *
          (3 / rP) ^ (L.map Prod.snd).sum * (1 / c) ^ (L.map Prod.snd).sum *
          (‖τ‖ ^ L.length / (L.length.factorial : ℝ)) := by
    intro c hc L
    induction L with
    | nil =>
      intro _ _ _ _ _ _ _; simp [s4ApplyNegSeq]
    | cons p tl ih =>
      rcases p with ⟨l, a⟩
      intro ρ1 hρ1_0 hρ1_le τ hτ z hz
      have hρ_mid_0 : 0 ≤ ρ1 + c * (a : ℝ) := by positivity
      have hρ_mid_le : (ρ1 + c * (a : ℝ)) + c * ((tl.map Prod.snd).sum : ℝ) ≤ δ := by
        simp only [List.map_cons, List.sum_cons, Nat.cast_add] at hρ1_le; linarith
      have hρ1_le_δ : ρ1 ≤ δ := by
        have : (0 : ℝ) ≤ c * (((((l, a) :: tl).map Prod.snd).sum : ℕ) : ℝ) := by positivity
        linarith
      have hρ_mid_le_δ : ρ1 + c * (a : ℝ) ≤ δ := by
        have : (0 : ℝ) ≤ c * ((tl.map Prod.snd).sum : ℝ) := by positivity
        linarith
      set M_tl : ℝ := M_R ^ tl.length * A_R ^ (tl.map fun p => p.1 + 1).sum *
        (((tl.map fun p => (p.1 + 1).factorial).prod : ℕ) : ℝ) *
        (3 / rP) ^ (tl.map Prod.snd).sum * (1 / c) ^ (tl.map Prod.snd).sum
      have hM_tl0 : 0 ≤ M_tl := by positivity
      have hStep_bd : ∀ σ ∈ S_t,
          ‖s4NegStep (R σ μ) l a (s4ApplyNegSeq (fun u => R u μ) tl σ) z‖ ≤
            (M_R * A_R ^ (l + 1) * ((l + 1).factorial : ℝ) * (3 / rP) ^ a * (1 / c) ^ a) *
              (M_tl * (‖σ‖ ^ tl.length / (tl.length.factorial : ℝ))) := by
        intro σ hσ
        have hRana : AnalyticOnNhd ℂ (f1Piece (R σ μ) l) U := fun w hw =>
          (hR l (σ, μ, w) ⟨hStD hσ, hμΩ, hw⟩).comp (f := fun u : F1PhasePt => (σ, μ, u))
            (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
        have hLana : AnalyticOnNhd ℂ (s4ApplyNegSeq (fun u => R u μ) tl σ) U := fun w hw =>
          ((s4ApplyNegSeq_joint_analytic hStar hOsg hDt hΩ hU hR tl).1 (σ, μ, w) ⟨hStD hσ, hμΩ, hw⟩).comp
            (f := fun u : F1PhasePt => (σ, μ, u)) (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
        have hzδ : z ∈ f4Thicken K δ 0 := hTh_mono hρ1_le_δ hz
        have hR_pball : ∀ p' ∈ Metric.closedBall z.2 rP, (z.1, p') ∈ f4Thicken (f4Thicken K δ 0) 0 rP :=
          fun p' hp' => ⟨z, hzδ, Metric.mem_closedBall_self le_rfl, hp'⟩
        have hIterY_bd : ∀ α : Fin 3 → ℕ, f4MultiLen α = a →
            ‖f1IterY α (s4ApplyNegSeq (fun u => R u μ) tl σ) z‖ ≤
              M_tl * (‖σ‖ ^ tl.length / (tl.length.factorial : ℝ)) * (1 / c) ^ a := by
          intro α hα
          by_cases ha0 : a = 0
          · subst ha0
            have hα0 : α = 0 := by
              ext i; unfold f4MultiLen at hα
              have h0 : α 0 = 0 := by omega
              have h1 : α 1 = 0 := by omega
              have h2 : α 2 = 0 := by omega
              fin_cases i <;> assumption
            subst hα0; simp only [pow_zero, mul_one]
            exact ih (ρ1 + c * (0 : ℕ)) hρ_mid_0 hρ_mid_le σ hσ z (by simpa using hz)
          · have hapos : 0 < (a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha0
            set r_step := c * (a : ℝ)
            have hrpos : 0 < r_step := mul_pos hc hapos
            have hysub : ∀ y' ∈ Metric.closedBall z.1 r_step, (y', z.2) ∈ f4Thicken K (ρ1 + r_step) 0 := by
              rcases hz with ⟨q0, hq0, hz1, hz2⟩
              intro y' hy'; refine ⟨q0, hq0, ?_, hz2⟩
              rw [Metric.mem_closedBall] at hy' hz1 ⊢; linarith [dist_triangle y' z.1 q0.1]
            have hyU : ∀ y' ∈ Metric.closedBall z.1 r_step, (y', z.2) ∈ U := fun y' hy' =>
              hUsub ⟨(y', z.2), hTh_mono hρ_mid_le_δ (hysub y' hy'),
                Metric.mem_closedBall_self le_rfl, Metric.mem_closedBall_self hrP.le⟩
            have hCY := s4Cauchy_Y hU hLana hrpos hyU
              (fun y' hy' => ih (ρ1 + r_step) hρ_mid_0 hρ_mid_le σ hσ (y', z.2) (hysub y' hy')) α
            rw [hα] at hCY
            have hmf : (f1MultiFact α : ℝ) ≤ (a : ℝ) ^ a :=
              le_trans (by exact_mod_cast (show f1MultiFact α ≤ a.factorial by rw [← hα]; exact s4MultiFact_le_len_fact α))
                (s4Fact_le_self_pow a)
            have haa : (0 : ℝ) < (a : ℝ) ^ a := pow_pos hapos a
            have hca : (0 : ℝ) < c ^ a := pow_pos hc a
            calc ‖f1IterY α (s4ApplyNegSeq (fun u => R u μ) tl σ) z‖
                ≤ M_tl * (‖σ‖ ^ tl.length / (tl.length.factorial : ℝ)) * (f1MultiFact α : ℝ) / (c * (a : ℝ)) ^ a := hCY
              _ ≤ M_tl * (‖σ‖ ^ tl.length / (tl.length.factorial : ℝ)) * (a : ℝ) ^ a / (c ^ a * (a : ℝ) ^ a) := by
                  rw [mul_pow]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmf (by positivity)) (by positivity)
              _ = M_tl * (‖σ‖ ^ tl.length / (tl.length.factorial : ℝ)) * (1 / c) ^ a := by
                  rw [one_div, inv_pow]; field_simp [haa.ne', hca.ne']
        unfold s4NegStep f1MultiSum
        have hterm : ∀ a0 ∈ Finset.range (a + 1), ∀ a1 ∈ Finset.range (a + 1 - a0),
            ‖((f1MultiFact ![a0, a1, a - a0 - a1] : ℂ))⁻¹ *
              f1IterP ![a0, a1, a - a0 - a1] (f1Piece (R σ μ) l) z *
              f1IterY ![a0, a1, a - a0 - a1] (s4ApplyNegSeq (fun u => R u μ) tl σ) z‖ ≤
              (M_R * A_R ^ (l + 1) * ((l + 1).factorial : ℝ) / rP ^ a) *
                (M_tl * (‖σ‖ ^ tl.length / (tl.length.factorial : ℝ)) * (1 / c) ^ a) := by
          intro a0 ha0 a1 ha1
          set α := ![a0, a1, a - a0 - a1]
          have hlen : f4MultiLen α = a := by
            have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1
            simp only [f4MultiLen, α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
          have hCP := s4Cauchy_P hU hRana hrP (fun p' hp' => hUsub (hR_pball p' hp'))
            (fun p' hp' => hRbd σ hσ μ hμ l (z.1, p') (hR_pball p' hp')) α
          rw [hlen] at hCP
          have hmf_pos : (0 : ℝ) < (f1MultiFact α : ℝ) := by
            unfold f1MultiFact; positivity
          have hinv_P : ‖((f1MultiFact α : ℂ))⁻¹‖ * ‖f1IterP α (f1Piece (R σ μ) l) z‖ ≤
              M_R * A_R ^ (l + 1) * ((l + 1).factorial : ℝ) / rP ^ a := by
            rw [norm_inv, Complex.norm_natCast]
            calc ((f1MultiFact α : ℝ))⁻¹ * ‖f1IterP α (f1Piece (R σ μ) l) z‖
                ≤ ((f1MultiFact α : ℝ))⁻¹ * (M_R * A_R ^ (l + 1) * ((l + 1).factorial : ℝ) * (f1MultiFact α : ℝ) / rP ^ a) :=
                  mul_le_mul_of_nonneg_left hCP (by positivity)
              _ = M_R * A_R ^ (l + 1) * ((l + 1).factorial : ℝ) / rP ^ a := by field_simp [hmf_pos.ne']
          rw [norm_mul, norm_mul]
          exact mul_le_mul hinv_P (hIterY_bd α hlen) (norm_nonneg _) (by positivity)
        have hsum_le : ‖∑ a0 ∈ Finset.range (a + 1), ∑ a1 ∈ Finset.range (a + 1 - a0),
              ((f1MultiFact ![a0, a1, a - a0 - a1] : ℂ))⁻¹ *
                f1IterP ![a0, a1, a - a0 - a1] (f1Piece (R σ μ) l) z *
                f1IterY ![a0, a1, a - a0 - a1] (s4ApplyNegSeq (fun u => R u μ) tl σ) z‖ ≤
            (∑ a0 ∈ Finset.range (a + 1), ∑ _a1 ∈ Finset.range (a + 1 - a0), (1 : ℝ)) *
              ((M_R * A_R ^ (l + 1) * ((l + 1).factorial : ℝ) / rP ^ a) *
                (M_tl * (‖σ‖ ^ tl.length / (tl.length.factorial : ℝ)) * (1 / c) ^ a)) := by
          rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a0 ha0 => ?_)
          rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a1 ha1 => ?_)
          rw [one_mul]; exact hterm a0 ha0 a1 ha1
        calc _ ≤ (3 : ℝ) ^ a * ((M_R * A_R ^ (l + 1) * ((l + 1).factorial : ℝ) / rP ^ a) *
                (M_tl * (‖σ‖ ^ tl.length / (tl.length.factorial : ℝ)) * (1 / c) ^ a)) :=
              hsum_le.trans (mul_le_mul_of_nonneg_right (s4MultiCount_le_three_pow a) (by positivity))
          _ = (M_R * A_R ^ (l + 1) * ((l + 1).factorial : ℝ) * (3 / rP) ^ a * (1 / c) ^ a) *
                (M_tl * (‖σ‖ ^ tl.length / (tl.length.factorial : ℝ))) := by rw [div_pow]; ring
      -- Integrate over `s ∈ [0, 1]`:
      set K_c : ℝ := (M_R * A_R ^ (l + 1) * ((l + 1).factorial : ℝ) * (3 / rP) ^ a * (1 / c) ^ a) * M_tl *
        (‖τ‖ ^ (tl.length + 1) / (tl.length.factorial : ℝ))
      have hInt_bd : ‖s4ApplyNegSeq (fun u => R u μ) ((l, a) :: tl) τ z‖ ≤ ∫ s in (0 : ℝ)..1, K_c * s ^ tl.length := by
        refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
          ((continuousOn_const.mul (continuousOn_id.pow tl.length)).intervalIntegrable)
        refine Filter.Eventually.of_forall fun s hs => ?_
        have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
        have hst : (s : ℂ) * τ ∈ S_t := hSt_star τ hτ s hs01
        have hnorm_st : ‖(s : ℂ) * τ‖ = s * ‖τ‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs01.1]
        rw [norm_mul]
        calc ‖τ‖ * ‖s4NegStep (R ((s : ℂ) * τ) μ) l a (s4ApplyNegSeq (fun u => R u μ) tl ((s : ℂ) * τ)) z‖
            ≤ ‖τ‖ * ((M_R * A_R ^ (l + 1) * ((l + 1).factorial : ℝ) * (3 / rP) ^ a * (1 / c) ^ a) *
                (M_tl * (‖(s : ℂ) * τ‖ ^ tl.length / (tl.length.factorial : ℝ)))) :=
              mul_le_mul_of_nonneg_left (hStep_bd _ hst) (norm_nonneg _)
          _ = K_c * s ^ tl.length := by rw [hnorm_st, mul_pow, pow_succ]; simp only [K_c]; ring
      have hEval : (∫ s in (0 : ℝ)..1, K_c * s ^ tl.length) = K_c / ((tl.length + 1 : ℕ) : ℝ) := by
        rw [intervalIntegral.integral_const_mul, s4Integral_pow, mul_one_div]
      refine hInt_bd.trans (hEval.le.trans (le_of_eq ?_))
      simp only [List.length_cons, List.map_cons, List.sum_cons, List.prod_cons, Nat.factorial_succ, Nat.cast_mul, K_c, M_tl]
      have hf_ne : (tl.length.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero tl.length
      have hs_ne : ((tl.length + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero tl.length
      rw [pow_succ M_R, pow_add A_R (l + 1), pow_add (3 / rP) a, pow_add (1 / c) a]
      field_simp [hf_ne, hs_ne]
  -- Now sum over `L ∈ s4NegSeqs n r` and `n ∈ Finset.range (r + 1)`:
  rw [(s4NegUnit_eq_iterSum hStar hOsg hDt hΩ hU hR hμΩ).1 r t (hStD ht) q hqU]
  have hSingle : ∀ n ∈ Finset.range (r + 1), ∀ L ∈ s4NegSeqs n r,
      ‖s4ApplyNegSeq (fun σ => R σ μ) L t q‖ ≤ (M_R * T) ^ n / (n.factorial : ℝ) * D_R ^ r * (r.factorial : ℝ) := by
    intro n _ L hL
    obtain ⟨hLlen, hLsum⟩ := s4NegSeqs_props n r L hL
    set J := (L.map Prod.snd).sum
    set Lsum := (L.map fun p => p.1 + 1).sum
    have hLJ : Lsum + J = r := by
      have h1 : Lsum + J = (L.map fun p => p.1 + p.2 + 1).sum := by
        clear hLlen hLsum hL
        induction L with
        | nil => simp [Lsum, J]
        | cons a tl iht => simp only [Lsum, J, List.map_cons, List.sum_cons] at iht ⊢; omega
      omega
    have hq_th : q ∈ f4Thicken K 0 0 := ⟨q, hq, Metric.mem_closedBall_self le_rfl, Metric.mem_closedBall_self le_rfl⟩
    have hMain : ‖s4ApplyNegSeq (fun σ => R σ μ) L t q‖ ≤
        M_R ^ n * A_R ^ Lsum * (((L.map fun p => (p.1 + 1).factorial).prod : ℕ) : ℝ) *
          (Real.exp 1 * (3 / rP) / δ) ^ J * (J.factorial : ℝ) * (T ^ n / (n.factorial : ℝ)) := by
      by_cases hJ0 : J = 0
      · have hbd := hNested 1 one_pos L 0 le_rfl
          (by change 0 + 1 * (J : ℝ) ≤ δ; rw [hJ0]; simp [hδ.le]) t ht q hq_th
        change ‖s4ApplyNegSeq (fun σ => R σ μ) L t q‖ ≤
          M_R ^ L.length * A_R ^ Lsum * (((L.map fun p => (p.1 + 1).factorial).prod : ℕ) : ℝ) *
            (3 / rP) ^ J * (1 / 1) ^ J * (‖t‖ ^ L.length / (L.length.factorial : ℝ)) at hbd
        rw [hLlen, hJ0] at hbd; simp only [pow_zero, mul_one] at hbd
        simp only [hJ0, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
        have htn : ‖t‖ ^ n / (n.factorial : ℝ) ≤ T ^ n / (n.factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hStT t ht) n) (by positivity)
        have hfac0 : 0 ≤ M_R ^ n * A_R ^ Lsum * (((L.map fun p => (p.1 + 1).factorial).prod : ℕ) : ℝ) := by positivity
        exact hbd.trans (mul_le_mul_of_nonneg_left htn hfac0)
      · have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hJ0
        have hbd := hNested (δ / (J : ℝ)) (div_pos hδ hJpos) L 0 le_rfl
          (by rw [zero_add, div_mul_cancel₀ _ hJpos.ne']) t ht q hq_th
        rw [hLlen] at hbd
        have hinv : (1 / (δ / (J : ℝ))) ^ J ≤ (Real.exp 1 / δ) ^ J * (J.factorial : ℝ) := by
          rw [one_div_div, div_pow, div_pow, div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (s4Self_pow_le_exp_fact J) (pow_nonneg hδ.le J)
        have htn : ‖t‖ ^ n / (n.factorial : ℝ) ≤ T ^ n / (n.factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hStT t ht) n) (by positivity)
        calc ‖s4ApplyNegSeq (fun σ => R σ μ) L t q‖
            ≤ M_R ^ n * A_R ^ Lsum * (((L.map fun p => (p.1 + 1).factorial).prod : ℕ) : ℝ) *
                (3 / rP) ^ J * ((Real.exp 1 / δ) ^ J * (J.factorial : ℝ)) * (T ^ n / (n.factorial : ℝ)) :=
              hbd.trans (mul_le_mul (mul_le_mul_of_nonneg_left hinv (by positivity)) htn (by positivity) (by positivity))
          _ = M_R ^ n * A_R ^ Lsum * (((L.map fun p => (p.1 + 1).factorial).prod : ℕ) : ℝ) *
                (Real.exp 1 * (3 / rP) / δ) ^ J * (J.factorial : ℝ) * (T ^ n / (n.factorial : ℝ)) := by
              rw [show Real.exp 1 * (3 / rP) / δ = (3 / rP) * (Real.exp 1 / δ) by ring, mul_pow]; ring
    have hDpow : A_R ^ Lsum * (Real.exp 1 * (3 / rP) / δ) ^ J ≤ D_R ^ r := by
      calc A_R ^ Lsum * (Real.exp 1 * (3 / rP) / δ) ^ J
          ≤ D_R ^ Lsum * D_R ^ J :=
            mul_le_mul (pow_le_pow_left₀ hAR0.le hAR_le Lsum) (pow_le_pow_left₀ (by positivity) hE_le J) (by positivity) (by positivity)
        _ = D_R ^ r := by rw [← pow_add, hLJ]
    have hFact : (((L.map fun p => (p.1 + 1).factorial).prod : ℕ) : ℝ) * (J.factorial : ℝ) ≤ (r.factorial : ℝ) := by
      have hnat : (L.map fun p => (p.1 + 1).factorial).prod * J.factorial ≤ r.factorial := by
        have h1 : (L.map fun p => (p.1 + 1).factorial).prod ≤ Lsum.factorial := by
          have := s4List_prod_fact_le (L.map fun p => p.1 + 1); simpa [List.map_map, Function.comp_def, Lsum] using this
        calc (L.map fun p => (p.1 + 1).factorial).prod * J.factorial
            ≤ Lsum.factorial * J.factorial := Nat.mul_le_mul_right _ h1
          _ ≤ (Lsum + J).factorial := s4Fact_mul_le _ _
          _ = r.factorial := by rw [hLJ]
      exact_mod_cast hnat
    calc ‖s4ApplyNegSeq (fun σ => R σ μ) L t q‖
        ≤ (M_R * T) ^ n / (n.factorial : ℝ) * (A_R ^ Lsum * (Real.exp 1 * (3 / rP) / δ) ^ J) *
            ((((L.map fun p => (p.1 + 1).factorial).prod : ℕ) : ℝ) * (J.factorial : ℝ)) := by
          refine hMain.trans (le_of_eq ?_); rw [mul_pow]; ring
      _ ≤ (M_R * T) ^ n / (n.factorial : ℝ) * D_R ^ r * (r.factorial : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hDpow (by positivity)) hFact (by positivity) (by positivity)
  have hSum_n : ∀ n ∈ Finset.range (r + 1),
      ‖s4NegIterSum (fun σ => R σ μ) n r t q‖ ≤
        ((2 * M_R * T) ^ n / (n.factorial : ℝ)) * ((2 * D_R) ^ r * (r.factorial : ℝ)) := by
    intro n hn
    unfold s4NegIterSum
    have hlen : ((s4NegSeqs n r).length : ℝ) ≤ (2 : ℝ) ^ r * (2 : ℝ) ^ n := by exact_mod_cast s4NegSeqs_length_le n r
    have h1 := (s4List_norm_sum_le (s4NegSeqs n r) _).trans
      (s4List_sum_le_length_mul (s4NegSeqs n r) _ _ (fun L hL => hSingle n hn L hL))
    calc ‖((s4NegSeqs n r).map fun L => s4ApplyNegSeq (fun σ => R σ μ) L t q).sum‖
        ≤ ((2 : ℝ) ^ r * (2 : ℝ) ^ n) * ((M_R * T) ^ n / (n.factorial : ℝ) * D_R ^ r * (r.factorial : ℝ)) :=
          h1.trans (mul_le_mul_of_nonneg_right hlen (by positivity))
      _ = ((2 * M_R * T) ^ n / (n.factorial : ℝ)) * ((2 * D_R) ^ r * (r.factorial : ℝ)) := by
          rw [mul_pow (2 : ℝ) D_R r, show (2 * M_R * T) ^ n = (2 : ℝ) ^ n * (M_R * T) ^ n by rw [← mul_pow]; ring]; ring
  calc ‖∑ n ∈ Finset.range (r + 1), s4NegIterSum (fun σ => R σ μ) n r t q‖
      ≤ ∑ n ∈ Finset.range (r + 1), ((2 * M_R * T) ^ n / (n.factorial : ℝ)) * ((2 * D_R) ^ r * (r.factorial : ℝ)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hSum_n)
    _ = (∑ n ∈ Finset.range (r + 1), (2 * M_R * T) ^ n / (n.factorial : ℝ)) * ((2 * D_R) ^ r * (r.factorial : ℝ)) := by
        rw [← Finset.sum_mul]
    _ ≤ Real.exp (2 * M_R * T) * ((2 * D_R) ^ r * (r.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg (by positivity) (r + 1)) (by positivity)
    _ = f4NegUnitBound M_R D_R T r := by unfold f4NegUnitBound; ring

/-- Symmetric Gevrey-1 factorial bound for the inverse negative-order unit `f4NegUnitInvDrop`. -/
private theorem s4NegUnitInv_bound
    (hStar : T_holo_star_primitive) (hOsg : T_holo_osgood)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {D_t S_t : Set ℂ} {T : ℝ} {Ω_μ S : Set E} {U K : Set F1PhasePt}
    {R : ℂ → E → F1DropSym} {δ rY M_R A_R D_R : ℝ}
    (hDt : f4IsStarTimeDom D_t) (hT0 : 0 ≤ T) (hStD : S_t ⊆ D_t) (hStT : ∀ t ∈ S_t, ‖t‖ ≤ T)
    (hSt_star : ∀ t ∈ S_t, ∀ σ : ℝ, σ ∈ Set.Icc (0 : ℝ) 1 → (σ : ℂ) * t ∈ S_t)
    (hΩ : IsOpen Ω_μ) (hSΩ : S ⊆ Ω_μ) (hU : IsOpen U) (hδ : 0 < δ) (hrY : 0 < rY)
    (hMR0 : 0 ≤ M_R) (hAR0 : 0 < A_R) (hDR_ge : max 1 (max A_R (Real.exp 1 * (3 / rY) / δ)) ≤ D_R)
    (hUsub : f4Thicken (f4Thicken K 0 δ) rY 0 ⊆ U)
    (hR : ∀ l : ℕ, AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt => R x.1 x.2.1 l x.2.2.1 x.2.2.2) (D_t ×ˢ Ω_μ ×ˢ U))
    (hRbd : ∀ t ∈ S_t, ∀ μ ∈ S, ∀ l : ℕ, ∀ z ∈ f4Thicken (f4Thicken K 0 δ) rY 0,
      ‖R t μ l z.1 z.2‖ ≤ M_R * A_R ^ (l + 1) * ((l + 1).factorial : ℝ)) :
    ∀ t ∈ S_t, ∀ μ ∈ S, ∀ q ∈ K, ∀ r : ℕ,
      ‖f4NegUnitInvDrop (fun τ => R τ μ) t r q.1 q.2‖ ≤ f4NegUnitBound M_R D_R T r := by
  have hDR_ge1 : (1 : ℝ) ≤ D_R := le_trans (le_max_left _ _) hDR_ge
  have hAR_le : A_R ≤ D_R := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hDR_ge
  have hE_le : Real.exp 1 * (3 / rY) / δ ≤ D_R := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hDR_ge
  have hTh_mono : ∀ {a b : ℝ}, a ≤ b → f4Thicken K 0 a ⊆ f4Thicken K 0 b := fun hab w ⟨q, hq, hw1, hw2⟩ =>
    ⟨q, hq, hw1, Metric.closedBall_subset_closedBall hab hw2⟩
  intro t ht μ hμ q hq r
  have hμΩ : μ ∈ Ω_μ := hSΩ hμ
  have hqU : q ∈ U := hUsub ⟨q, ⟨q, hq, Metric.mem_closedBall_self le_rfl, Metric.mem_closedBall_self hδ.le⟩,
    Metric.mem_closedBall_self hrY.le, Metric.mem_closedBall_self le_rfl⟩
  have hNested : ∀ (c : ℝ), 0 < c → ∀ (L : List (ℕ × ℕ)) (ρ1 : ℝ), 0 ≤ ρ1 →
      ρ1 + c * ((L.map Prod.snd).sum : ℝ) ≤ δ → ∀ τ ∈ S_t, ∀ z ∈ f4Thicken K 0 ρ1,
      ‖s4ApplyNegInvSeq (fun σ => R σ μ) L τ z‖ ≤
        M_R ^ L.length * A_R ^ (L.map fun p => p.1 + 1).sum *
          (((L.map fun p => (p.1 + 1).factorial).prod : ℕ) : ℝ) *
          (3 / rY) ^ (L.map Prod.snd).sum * (1 / c) ^ (L.map Prod.snd).sum *
          (‖τ‖ ^ L.length / (L.length.factorial : ℝ)) := by
    intro c hc L
    induction L with
    | nil => intro _ _ _ _ _ _ _; simp [s4ApplyNegInvSeq]
    | cons p tl ih =>
      rcases p with ⟨l, a⟩
      intro ρ1 hρ1_0 hρ1_le τ hτ z hz
      have hρ_mid_0 : 0 ≤ ρ1 + c * (a : ℝ) := by positivity
      have hρ_mid_le : (ρ1 + c * (a : ℝ)) + c * ((tl.map Prod.snd).sum : ℝ) ≤ δ := by
        simp only [List.map_cons, List.sum_cons, Nat.cast_add] at hρ1_le; linarith
      have hρ1_le_δ : ρ1 ≤ δ := by
        have : (0 : ℝ) ≤ c * (((((l, a) :: tl).map Prod.snd).sum : ℕ) : ℝ) := by positivity
        linarith
      have hρ_mid_le_δ : ρ1 + c * (a : ℝ) ≤ δ := by
        have : (0 : ℝ) ≤ c * ((tl.map Prod.snd).sum : ℝ) := by positivity
        linarith
      set M_tl : ℝ := M_R ^ tl.length * A_R ^ (tl.map fun p => p.1 + 1).sum *
        (((tl.map fun p => (p.1 + 1).factorial).prod : ℕ) : ℝ) *
        (3 / rY) ^ (tl.map Prod.snd).sum * (1 / c) ^ (tl.map Prod.snd).sum
      have hStep_bd : ∀ σ ∈ S_t,
          ‖s4NegInvStep (R σ μ) l a (s4ApplyNegInvSeq (fun u => R u μ) tl σ) z‖ ≤
            (M_R * A_R ^ (l + 1) * ((l + 1).factorial : ℝ) * (3 / rY) ^ a * (1 / c) ^ a) *
              (M_tl * (‖σ‖ ^ tl.length / (tl.length.factorial : ℝ))) := by
        intro σ hσ
        have hRana : AnalyticOnNhd ℂ (f1Piece (R σ μ) l) U := fun w hw =>
          (hR l (σ, μ, w) ⟨hStD hσ, hμΩ, hw⟩).comp (f := fun u : F1PhasePt => (σ, μ, u))
            (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
        have hLana : AnalyticOnNhd ℂ (s4ApplyNegInvSeq (fun u => R u μ) tl σ) U := fun w hw =>
          ((s4ApplyNegSeq_joint_analytic hStar hOsg hDt hΩ hU hR tl).2 (σ, μ, w) ⟨hStD hσ, hμΩ, hw⟩).comp
            (f := fun u : F1PhasePt => (σ, μ, u)) (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
        have hzδ : z ∈ f4Thicken K 0 δ := hTh_mono hρ1_le_δ hz
        have hR_yball : ∀ y' ∈ Metric.closedBall z.1 rY, (y', z.2) ∈ f4Thicken (f4Thicken K 0 δ) rY 0 :=
          fun y' hy' => ⟨z, hzδ, hy', Metric.mem_closedBall_self le_rfl⟩
        have hIterP_bd : ∀ α : Fin 3 → ℕ, f4MultiLen α = a →
            ‖f1IterP α (s4ApplyNegInvSeq (fun u => R u μ) tl σ) z‖ ≤
              M_tl * (‖σ‖ ^ tl.length / (tl.length.factorial : ℝ)) * (1 / c) ^ a := by
          intro α hα
          by_cases ha0 : a = 0
          · subst ha0
            have hα0 : α = 0 := by
              ext i; unfold f4MultiLen at hα
              have h0 : α 0 = 0 := by omega
              have h1 : α 1 = 0 := by omega
              have h2 : α 2 = 0 := by omega
              fin_cases i <;> assumption
            subst hα0; simp only [pow_zero, mul_one]
            exact ih (ρ1 + c * (0 : ℕ)) hρ_mid_0 hρ_mid_le σ hσ z (by simpa using hz)
          · have hapos : 0 < (a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha0
            set r_step := c * (a : ℝ)
            have hrpos : 0 < r_step := mul_pos hc hapos
            have hpsub : ∀ p' ∈ Metric.closedBall z.2 r_step, (z.1, p') ∈ f4Thicken K 0 (ρ1 + r_step) := by
              rcases hz with ⟨q0, hq0, hz1, hz2⟩
              intro p' hp'; refine ⟨q0, hq0, hz1, ?_⟩
              rw [Metric.mem_closedBall] at hp' hz2 ⊢; linarith [dist_triangle p' z.2 q0.2]
            have hpU : ∀ p' ∈ Metric.closedBall z.2 r_step, (z.1, p') ∈ U := fun p' hp' =>
              hUsub ⟨(z.1, p'), hTh_mono hρ_mid_le_δ (hpsub p' hp'),
                Metric.mem_closedBall_self hrY.le, Metric.mem_closedBall_self le_rfl⟩
            have hCP := s4Cauchy_P hU hLana hrpos hpU
              (fun p' hp' => ih (ρ1 + r_step) hρ_mid_0 hρ_mid_le σ hσ (z.1, p') (hpsub p' hp')) α
            rw [hα] at hCP
            have hmf : (f1MultiFact α : ℝ) ≤ (a : ℝ) ^ a :=
              le_trans (by exact_mod_cast (show f1MultiFact α ≤ a.factorial by rw [← hα]; exact s4MultiFact_le_len_fact α))
                (s4Fact_le_self_pow a)
            have haa : (0 : ℝ) < (a : ℝ) ^ a := pow_pos hapos a
            have hca : (0 : ℝ) < c ^ a := pow_pos hc a
            calc ‖f1IterP α (s4ApplyNegInvSeq (fun u => R u μ) tl σ) z‖
                ≤ M_tl * (‖σ‖ ^ tl.length / (tl.length.factorial : ℝ)) * (f1MultiFact α : ℝ) / (c * (a : ℝ)) ^ a := hCP
              _ ≤ M_tl * (‖σ‖ ^ tl.length / (tl.length.factorial : ℝ)) * (a : ℝ) ^ a / (c ^ a * (a : ℝ) ^ a) := by
                  rw [mul_pow]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmf (by positivity)) (by positivity)
              _ = M_tl * (‖σ‖ ^ tl.length / (tl.length.factorial : ℝ)) * (1 / c) ^ a := by
                  rw [one_div, inv_pow]; field_simp [haa.ne', hca.ne']
        unfold s4NegInvStep f1MultiSum; rw [norm_neg]
        have hterm : ∀ a0 ∈ Finset.range (a + 1), ∀ a1 ∈ Finset.range (a + 1 - a0),
            ‖((f1MultiFact ![a0, a1, a - a0 - a1] : ℂ))⁻¹ *
              f1IterP ![a0, a1, a - a0 - a1] (s4ApplyNegInvSeq (fun u => R u μ) tl σ) z *
              f1IterY ![a0, a1, a - a0 - a1] (f1Piece (R σ μ) l) z‖ ≤
              (M_R * A_R ^ (l + 1) * ((l + 1).factorial : ℝ) / rY ^ a) *
                (M_tl * (‖σ‖ ^ tl.length / (tl.length.factorial : ℝ)) * (1 / c) ^ a) := by
          intro a0 ha0 a1 ha1
          set α := ![a0, a1, a - a0 - a1]
          have hlen : f4MultiLen α = a := by
            have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1
            simp only [f4MultiLen, α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
          have hCY := s4Cauchy_Y hU hRana hrY (fun y' hy' => hUsub (hR_yball y' hy'))
            (fun y' hy' => hRbd σ hσ μ hμ l (y', z.2) (hR_yball y' hy')) α
          rw [hlen] at hCY
          have hmf_pos : (0 : ℝ) < (f1MultiFact α : ℝ) := by unfold f1MultiFact; positivity
          have hinv_Y : ‖((f1MultiFact α : ℂ))⁻¹‖ * ‖f1IterY α (f1Piece (R σ μ) l) z‖ ≤
              M_R * A_R ^ (l + 1) * ((l + 1).factorial : ℝ) / rY ^ a := by
            rw [norm_inv, Complex.norm_natCast]
            calc ((f1MultiFact α : ℝ))⁻¹ * ‖f1IterY α (f1Piece (R σ μ) l) z‖
                ≤ ((f1MultiFact α : ℝ))⁻¹ * (M_R * A_R ^ (l + 1) * ((l + 1).factorial : ℝ) * (f1MultiFact α : ℝ) / rY ^ a) :=
                  mul_le_mul_of_nonneg_left hCY (by positivity)
              _ = M_R * A_R ^ (l + 1) * ((l + 1).factorial : ℝ) / rY ^ a := by field_simp [hmf_pos.ne']
          rw [norm_mul, norm_mul, mul_right_comm]
          have hmul_le := mul_le_mul hinv_Y (hIterP_bd α hlen) (norm_nonneg _) (by positivity)
          simpa [mul_comm, mul_left_comm, mul_assoc] using hmul_le
        have hsum_le : ‖∑ a0 ∈ Finset.range (a + 1), ∑ a1 ∈ Finset.range (a + 1 - a0),
              ((f1MultiFact ![a0, a1, a - a0 - a1] : ℂ))⁻¹ *
                f1IterP ![a0, a1, a - a0 - a1] (s4ApplyNegInvSeq (fun u => R u μ) tl σ) z *
                f1IterY ![a0, a1, a - a0 - a1] (f1Piece (R σ μ) l) z‖ ≤
            (∑ a0 ∈ Finset.range (a + 1), ∑ _a1 ∈ Finset.range (a + 1 - a0), (1 : ℝ)) *
              ((M_R * A_R ^ (l + 1) * ((l + 1).factorial : ℝ) / rY ^ a) *
                (M_tl * (‖σ‖ ^ tl.length / (tl.length.factorial : ℝ)) * (1 / c) ^ a)) := by
          rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a0 ha0 => ?_)
          rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a1 ha1 => ?_)
          rw [one_mul]; exact hterm a0 ha0 a1 ha1
        calc _ ≤ (3 : ℝ) ^ a * ((M_R * A_R ^ (l + 1) * ((l + 1).factorial : ℝ) / rY ^ a) *
                (M_tl * (‖σ‖ ^ tl.length / (tl.length.factorial : ℝ)) * (1 / c) ^ a)) :=
              hsum_le.trans (mul_le_mul_of_nonneg_right (s4MultiCount_le_three_pow a) (by positivity))
          _ = (M_R * A_R ^ (l + 1) * ((l + 1).factorial : ℝ) * (3 / rY) ^ a * (1 / c) ^ a) *
                (M_tl * (‖σ‖ ^ tl.length / (tl.length.factorial : ℝ))) := by rw [div_pow]; ring
      set K_c : ℝ := (M_R * A_R ^ (l + 1) * ((l + 1).factorial : ℝ) * (3 / rY) ^ a * (1 / c) ^ a) * M_tl *
        (‖τ‖ ^ (tl.length + 1) / (tl.length.factorial : ℝ))
      have hInt_bd : ‖s4ApplyNegInvSeq (fun u => R u μ) ((l, a) :: tl) τ z‖ ≤ ∫ s in (0 : ℝ)..1, K_c * s ^ tl.length := by
        refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
          ((continuousOn_const.mul (continuousOn_id.pow tl.length)).intervalIntegrable)
        refine Filter.Eventually.of_forall fun s hs => ?_
        have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
        have hst : (s : ℂ) * τ ∈ S_t := hSt_star τ hτ s hs01
        have hnorm_st : ‖(s : ℂ) * τ‖ = s * ‖τ‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs01.1]
        rw [norm_mul]
        calc ‖τ‖ * ‖s4NegInvStep (R ((s : ℂ) * τ) μ) l a (s4ApplyNegInvSeq (fun u => R u μ) tl ((s : ℂ) * τ)) z‖
            ≤ ‖τ‖ * ((M_R * A_R ^ (l + 1) * ((l + 1).factorial : ℝ) * (3 / rY) ^ a * (1 / c) ^ a) *
                (M_tl * (‖(s : ℂ) * τ‖ ^ tl.length / (tl.length.factorial : ℝ)))) :=
              mul_le_mul_of_nonneg_left (hStep_bd _ hst) (norm_nonneg _)
          _ = K_c * s ^ tl.length := by rw [hnorm_st, mul_pow, pow_succ]; simp only [K_c]; ring
      have hEval : (∫ s in (0 : ℝ)..1, K_c * s ^ tl.length) = K_c / ((tl.length + 1 : ℕ) : ℝ) := by
        rw [intervalIntegral.integral_const_mul, s4Integral_pow, mul_one_div]
      refine hInt_bd.trans (hEval.le.trans (le_of_eq ?_))
      simp only [List.length_cons, List.map_cons, List.sum_cons, List.prod_cons, Nat.factorial_succ, Nat.cast_mul, K_c, M_tl]
      have hf_ne : (tl.length.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero tl.length
      have hs_ne : ((tl.length + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero tl.length
      rw [pow_succ M_R, pow_add A_R (l + 1), pow_add (3 / rY) a, pow_add (1 / c) a]
      field_simp [hf_ne, hs_ne]
  rw [(s4NegUnit_eq_iterSum hStar hOsg hDt hΩ hU hR hμΩ).2 r t (hStD ht) q hqU]
  have hSingle : ∀ n ∈ Finset.range (r + 1), ∀ L ∈ s4NegSeqs n r,
      ‖s4ApplyNegInvSeq (fun σ => R σ μ) L t q‖ ≤ (M_R * T) ^ n / (n.factorial : ℝ) * D_R ^ r * (r.factorial : ℝ) := by
    intro n _ L hL
    obtain ⟨hLlen, hLsum⟩ := s4NegSeqs_props n r L hL
    set J := (L.map Prod.snd).sum
    set Lsum := (L.map fun p => p.1 + 1).sum
    have hLJ : Lsum + J = r := by
      have h1 : Lsum + J = (L.map fun p => p.1 + p.2 + 1).sum := by
        clear hLlen hLsum hL; induction L with
        | nil => simp [Lsum, J]
        | cons a tl iht => simp only [Lsum, J, List.map_cons, List.sum_cons] at iht ⊢; omega
      omega
    have hq_th : q ∈ f4Thicken K 0 0 := ⟨q, hq, Metric.mem_closedBall_self le_rfl, Metric.mem_closedBall_self le_rfl⟩
    have hMain : ‖s4ApplyNegInvSeq (fun σ => R σ μ) L t q‖ ≤
        M_R ^ n * A_R ^ Lsum * (((L.map fun p => (p.1 + 1).factorial).prod : ℕ) : ℝ) *
          (Real.exp 1 * (3 / rY) / δ) ^ J * (J.factorial : ℝ) * (T ^ n / (n.factorial : ℝ)) := by
      by_cases hJ0 : J = 0
      · have hbd := hNested 1 one_pos L 0 le_rfl
          (by change 0 + 1 * (J : ℝ) ≤ δ; rw [hJ0]; simp [hδ.le]) t ht q hq_th
        change ‖s4ApplyNegInvSeq (fun σ => R σ μ) L t q‖ ≤
          M_R ^ L.length * A_R ^ Lsum * (((L.map fun p => (p.1 + 1).factorial).prod : ℕ) : ℝ) *
            (3 / rY) ^ J * (1 / 1) ^ J * (‖t‖ ^ L.length / (L.length.factorial : ℝ)) at hbd
        rw [hLlen, hJ0] at hbd; simp only [pow_zero, mul_one] at hbd
        simp only [hJ0, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
        have htn : ‖t‖ ^ n / (n.factorial : ℝ) ≤ T ^ n / (n.factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hStT t ht) n) (by positivity)
        have hfac0 : 0 ≤ M_R ^ n * A_R ^ Lsum * (((L.map fun p => (p.1 + 1).factorial).prod : ℕ) : ℝ) := by positivity
        exact hbd.trans (mul_le_mul_of_nonneg_left htn hfac0)
      · have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hJ0
        have hbd := hNested (δ / (J : ℝ)) (div_pos hδ hJpos) L 0 le_rfl
          (by rw [zero_add, div_mul_cancel₀ _ hJpos.ne']) t ht q hq_th
        rw [hLlen] at hbd
        have hinv : (1 / (δ / (J : ℝ))) ^ J ≤ (Real.exp 1 / δ) ^ J * (J.factorial : ℝ) := by
          rw [one_div_div, div_pow, div_pow, div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (s4Self_pow_le_exp_fact J) (pow_nonneg hδ.le J)
        have htn : ‖t‖ ^ n / (n.factorial : ℝ) ≤ T ^ n / (n.factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hStT t ht) n) (by positivity)
        calc ‖s4ApplyNegInvSeq (fun σ => R σ μ) L t q‖
            ≤ M_R ^ n * A_R ^ Lsum * (((L.map fun p => (p.1 + 1).factorial).prod : ℕ) : ℝ) *
                (3 / rY) ^ J * ((Real.exp 1 / δ) ^ J * (J.factorial : ℝ)) * (T ^ n / (n.factorial : ℝ)) :=
              hbd.trans (mul_le_mul (mul_le_mul_of_nonneg_left hinv (by positivity)) htn (by positivity) (by positivity))
          _ = M_R ^ n * A_R ^ Lsum * (((L.map fun p => (p.1 + 1).factorial).prod : ℕ) : ℝ) *
                (Real.exp 1 * (3 / rY) / δ) ^ J * (J.factorial : ℝ) * (T ^ n / (n.factorial : ℝ)) := by
              rw [show Real.exp 1 * (3 / rY) / δ = (3 / rY) * (Real.exp 1 / δ) by ring, mul_pow]; ring
    have hDpow : A_R ^ Lsum * (Real.exp 1 * (3 / rY) / δ) ^ J ≤ D_R ^ r := by
      calc A_R ^ Lsum * (Real.exp 1 * (3 / rY) / δ) ^ J
          ≤ D_R ^ Lsum * D_R ^ J :=
            mul_le_mul (pow_le_pow_left₀ hAR0.le hAR_le Lsum) (pow_le_pow_left₀ (by positivity) hE_le J) (by positivity) (by positivity)
        _ = D_R ^ r := by rw [← pow_add, hLJ]
    have hFact : (((L.map fun p => (p.1 + 1).factorial).prod : ℕ) : ℝ) * (J.factorial : ℝ) ≤ (r.factorial : ℝ) := by
      have hnat : (L.map fun p => (p.1 + 1).factorial).prod * J.factorial ≤ r.factorial := by
        have h1 : (L.map fun p => (p.1 + 1).factorial).prod ≤ Lsum.factorial := by
          have := s4List_prod_fact_le (L.map fun p => p.1 + 1); simpa [List.map_map, Function.comp_def, Lsum] using this
        calc (L.map fun p => (p.1 + 1).factorial).prod * J.factorial
            ≤ Lsum.factorial * J.factorial := Nat.mul_le_mul_right _ h1
          _ ≤ (Lsum + J).factorial := s4Fact_mul_le _ _
          _ = r.factorial := by rw [hLJ]
      exact_mod_cast hnat
    calc ‖s4ApplyNegInvSeq (fun σ => R σ μ) L t q‖
        ≤ (M_R * T) ^ n / (n.factorial : ℝ) * (A_R ^ Lsum * (Real.exp 1 * (3 / rY) / δ) ^ J) *
            ((((L.map fun p => (p.1 + 1).factorial).prod : ℕ) : ℝ) * (J.factorial : ℝ)) := by
          refine hMain.trans (le_of_eq ?_); rw [mul_pow]; ring
      _ ≤ (M_R * T) ^ n / (n.factorial : ℝ) * D_R ^ r * (r.factorial : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hDpow (by positivity)) hFact (by positivity) (by positivity)
  have hSum_n : ∀ n ∈ Finset.range (r + 1),
      ‖s4NegInvIterSum (fun σ => R σ μ) n r t q‖ ≤
        ((2 * M_R * T) ^ n / (n.factorial : ℝ)) * ((2 * D_R) ^ r * (r.factorial : ℝ)) := by
    intro n hn; unfold s4NegInvIterSum
    have hlen : ((s4NegSeqs n r).length : ℝ) ≤ (2 : ℝ) ^ r * (2 : ℝ) ^ n := by exact_mod_cast s4NegSeqs_length_le n r
    have h1 := (s4List_norm_sum_le (s4NegSeqs n r) _).trans
      (s4List_sum_le_length_mul (s4NegSeqs n r) _ _ (fun L hL => hSingle n hn L hL))
    calc ‖((s4NegSeqs n r).map fun L => s4ApplyNegInvSeq (fun σ => R σ μ) L t q).sum‖
        ≤ ((2 : ℝ) ^ r * (2 : ℝ) ^ n) * ((M_R * T) ^ n / (n.factorial : ℝ) * D_R ^ r * (r.factorial : ℝ)) :=
          h1.trans (mul_le_mul_of_nonneg_right hlen (by positivity))
      _ = ((2 * M_R * T) ^ n / (n.factorial : ℝ)) * ((2 * D_R) ^ r * (r.factorial : ℝ)) := by
          rw [mul_pow (2 : ℝ) D_R r, show (2 * M_R * T) ^ n = (2 : ℝ) ^ n * (M_R * T) ^ n by rw [← mul_pow]; ring]; ring
  calc ‖∑ n ∈ Finset.range (r + 1), s4NegInvIterSum (fun σ => R σ μ) n r t q‖
      ≤ ∑ n ∈ Finset.range (r + 1), ((2 * M_R * T) ^ n / (n.factorial : ℝ)) * ((2 * D_R) ^ r * (r.factorial : ℝ)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hSum_n)
    _ = (∑ n ∈ Finset.range (r + 1), (2 * M_R * T) ^ n / (n.factorial : ℝ)) * ((2 * D_R) ^ r * (r.factorial : ℝ)) := by
        rw [← Finset.sum_mul]
    _ ≤ Real.exp (2 * M_R * T) * ((2 * D_R) ^ r * (r.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg (by positivity) (r + 1)) (by positivity)
    _ = f4NegUnitBound M_R D_R T r := by unfold f4NegUnitBound; ring

private lemma s4DropProd_zero_eq (A B : F1DropSym) (y p : F1Coord) :
    f1DropProd A B 0 y p = A 0 y p * B 0 y p := by
  unfold f1DropProd f1MultiSum
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
    f1MultiFact, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Nat.factorial_zero, mul_one, Nat.cast_one, inv_one, one_mul,
    f1IterP, f1IterY, Function.iterate_zero_apply, f1Piece]

private theorem s4Clause7b_inv
    (hF1 : T_f_1_local_model_v1)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D_t : Set ℂ) (Ω_μ : Set E) (U : Set F1PhasePt) (R : ℂ → E → F1ZSym)
    (hDt : f4IsStarTimeDom D_t) (hU : IsOpen U) (hUc : f1IsConic U)
    (hC_ana : f4FamilyIsAnalytic 0 (D_t ×ˢ Ω_μ) U (fun x : ℂ × E => f4NegUnitZ (fun τ => R τ x.2) x.1))
    (hB_ana : f4FamilyIsAnalytic 0 (D_t ×ˢ Ω_μ) U (fun x : ℂ × E => f4NegUnitInvZ (fun τ => R τ x.2) x.1))
    (hInit : ∀ μ ∈ Ω_μ, f1ZEqOn U (f4NegUnitZ (fun τ => R τ μ) 0) f1ZOne ∧
      f1ZEqOn U (f4NegUnitInvZ (fun τ => R τ μ) 0) f1ZOne)
    (hODE : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ d : ℤ, d ≤ 0 → ∀ q ∈ U,
      HasDerivAt (fun τ => f4NegUnitZ (fun s => R s μ) τ d q.1 q.2)
        (f1ZProd (-1) 0 (R t μ) (f4NegUnitZ (fun s => R s μ) t) d q.1 q.2) t ∧
      HasDerivAt (fun τ => f4NegUnitInvZ (fun s => R s μ) τ d q.1 q.2)
        (-(f1ZProd 0 (-1) (f4NegUnitInvZ (fun s => R s μ) t) (R t μ) d q.1 q.2)) t)
    (hDropAna_pt : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ,
      f1DropIsAnalytic (-1) U (f1ToDrop (-1) (R t μ)) ∧
      f1DropIsAnalytic 0 U (f1ToDrop 0 (f4NegUnitZ (fun s => R s μ) t)) ∧
      f1DropIsAnalytic 0 U (f1ToDrop 0 (f4NegUnitInvZ (fun s => R s μ) t))) :
    ∀ t ∈ D_t, ∀ μ ∈ Ω_μ,
      f1FirstUnitClass U (f4NegUnitZ (fun s => R s μ) t) ∧
      f1FirstUnitClass U (f4NegUnitInvZ (fun s => R s μ) t) ∧
      f1ZEqOn U (f1ZProd 0 0 (f4NegUnitInvZ (fun s => R s μ) t) (f4NegUnitZ (fun s => R s μ) t)) f1ZOne ∧
      f1ZEqOn U (f1ZProd 0 0 (f4NegUnitZ (fun s => R s μ) t) (f4NegUnitInvZ (fun s => R s μ) t)) f1ZOne := by
  let C : ℂ → E → F1ZSym := fun t μ => f4NegUnitZ (fun τ => R τ μ) t
  let B : ℂ → E → F1ZSym := fun t μ => f4NegUnitInvZ (fun τ => R τ μ) t
  let Rd : ℂ → E → F1DropSym := fun t μ => f1ToDrop (-1) (R t μ)
  have hF1_1a := hF1.1
  intro t ht μ hμ
  have hC1 : f1FirstUnitClass U (C t μ) := ⟨hC_ana.1.2.2.2.1 (t, μ) ⟨ht, hμ⟩, fun q _ => by
    simp [C, f4NegUnitZ, f1OfDrop, f4NegUnitDrop, f4NegUnitPrefix, f1DropOne]⟩
  have hB1 : f1FirstUnitClass U (B t μ) := ⟨hB_ana.1.2.2.2.1 (t, μ) ⟨ht, hμ⟩, fun q _ => by
    simp [B, f4NegUnitInvZ, f1OfDrop, f4NegUnitInvDrop, f4NegUnitInvPrefix, f1DropOne]⟩
  have hC_slice : ∀ r, AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => f1ToDrop 0 (C x.1 μ) r x.2.1 x.2.2) (D_t ×ˢ U) :=
    fun r x hx => ((hC_ana.1.2.2.2.2 r).1 ((x.1, μ), x.2) ⟨⟨hx.1, hμ⟩, hx.2⟩).comp
      (f := fun y : ℂ × F1PhasePt => ((y.1, μ), y.2))
      (((ContinuousLinearMap.fst ℂ ℂ F1PhasePt).analyticAt x |>.prod analyticAt_const).prod
        ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).analyticAt x))
  have hB_slice : ∀ r, AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => f1ToDrop 0 (B x.1 μ) r x.2.1 x.2.2) (D_t ×ˢ U) :=
    fun r x hx => ((hB_ana.1.2.2.2.2 r).1 ((x.1, μ), x.2) ⟨⟨hx.1, hμ⟩, hx.2⟩).comp
      (f := fun y : ℂ × F1PhasePt => ((y.1, μ), y.2))
      (((ContinuousLinearMap.fst ℂ ℂ F1PhasePt).analyticAt x |>.prod analyticAt_const).prod
        ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).analyticAt x))
  -- `(B C)' = -(B R) C + B (R C) = 0`, so `B C = 1`:
  have hBC : f1ZEqOn U (f1ZProd 0 0 (B t μ) (C t μ)) f1ZOne := by
    intro d q hq
    unfold f1ZProd f1OfDrop
    by_cases hd : d ≤ 0 + 0
    · rw [ite_eq_left hd]
      set k := (0 + 0 - d).toNat
      have hBC_d0 : ∀ τ ∈ D_t, HasDerivAt (fun σ => f1DropProd (f1ToDrop 0 (B σ μ)) (f1ToDrop 0 (C σ μ)) k q.1 q.2) 0 τ := by
        intro τ hτ
        have hBd : ∀ r, ∀ w ∈ U, HasDerivAt (fun σ => f1ToDrop 0 (B σ μ) r w.1 w.2)
            (if r = 0 then 0 else -(f1DropProd (f1ToDrop 0 (B τ μ)) (Rd τ μ) (r - 1) w.1 w.2)) τ := by
          intro r w hw
          have h1 := (hODE τ hτ μ hμ (0 - (r : ℤ)) (by omega) w hw).2
          cases r with
          | zero =>
            unfold f1ZProd f1OfDrop at h1; rw [ite_eq_right (by omega), neg_zero] at h1
            rw [ite_eq_left rfl]; exact h1
          | succ r =>
            unfold f1ZProd f1OfDrop at h1
            rw [ite_eq_left (by omega : 0 - ((r + 1 : ℕ) : ℤ) ≤ 0 + -1),
              show (0 + -1 - (0 - ((r + 1 : ℕ) : ℤ))).toNat = r by omega] at h1
            rw [ite_eq_right (Nat.succ_ne_zero r), Nat.add_sub_cancel]; exact h1
        have hCd : ∀ r, ∀ w ∈ U, HasDerivAt (fun σ => f1ToDrop 0 (C σ μ) r w.1 w.2)
            (if r = 0 then 0 else f1DropProd (Rd τ μ) (f1ToDrop 0 (C τ μ)) (r - 1) w.1 w.2) τ := by
          intro r w hw
          have h1 := (hODE τ hτ μ hμ (0 - (r : ℤ)) (by omega) w hw).1
          cases r with
          | zero =>
            unfold f1ZProd f1OfDrop at h1; rw [ite_eq_right (by omega)] at h1
            rw [ite_eq_left rfl]; exact h1
          | succ r =>
            unfold f1ZProd f1OfDrop at h1
            rw [ite_eq_left (by omega : 0 - ((r + 1 : ℕ) : ℤ) ≤ -1 + 0),
              show (-1 + 0 - (0 - ((r + 1 : ℕ) : ℤ))).toNat = r by omega] at h1
            rw [ite_eq_right (Nat.succ_ne_zero r), Nat.add_sub_cancel]; exact h1
        have hd_p := s4DropProd_hasDerivAt (hDt.1.prod hU) hB_slice hC_slice hU (fun w hw => ⟨hτ, hw⟩)
          (A' := fun r y p => if r = 0 then 0 else -(f1DropProd (f1ToDrop 0 (B τ μ)) (Rd τ μ) (r - 1) y p))
          (B' := fun r y p => if r = 0 then 0 else f1DropProd (Rd τ μ) (f1ToDrop 0 (C τ μ)) (r - 1) y p) hBd hCd k hq
        have hzero : f1DropProd (fun r y p => if r = 0 then 0 else -(f1DropProd (f1ToDrop 0 (B τ μ)) (Rd τ μ) (r - 1) y p))
              (f1ToDrop 0 (C τ μ)) k q.1 q.2 +
            f1DropProd (f1ToDrop 0 (B τ μ))
              (fun r y p => if r = 0 then 0 else f1DropProd (Rd τ μ) (f1ToDrop 0 (C τ μ)) (r - 1) y p) k q.1 q.2 = 0 := by
          cases k with
          | zero =>
            simp only [s4DropProd_zero_eq, ↓reduceIte, zero_mul, mul_zero, add_zero]
          | succ k =>
            have hL : f1DropProd (fun r y p => if r = 0 then 0 else -(f1DropProd (f1ToDrop 0 (B τ μ)) (Rd τ μ) (r - 1) y p))
                  (f1ToDrop 0 (C τ μ)) (k + 1) q.1 q.2 =
                -(f1DropProd (f1DropProd (f1ToDrop 0 (B τ μ)) (Rd τ μ)) (f1ToDrop 0 (C τ μ)) k q.1 q.2) := by
              set F1 : F1DropSym := fun r y p => if r = 0 then 0 else -(f1DropProd (f1ToDrop 0 (B τ μ)) (Rd τ μ) (r - 1) y p)
              set F2 : F1DropSym := f1DropProd (f1ToDrop 0 (B τ μ)) (Rd τ μ)
              unfold f1DropProd; rw [Finset.sum_range_succ']
              have h0 : ∑ s ∈ Finset.range (k + 1 + 1 - 0), f1MultiSum (k + 1 - 0 - s) (fun α =>
                  ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece F1 0) (q.1, q.2) *
                  f1IterY α (f1Piece (f1ToDrop 0 (C τ μ)) s) (q.1, q.2)) = 0 := by
                refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
                dsimp only
                have hz : f1Piece F1 0 = fun _ => 0 := rfl
                have h0' : f1IterP ![a0, a1, k + 1 - 0 - s - a0 - a1] (fun _ => 0) q = 0 := s4IterYP_zero 0 _ hU q hq
                rw [show (q.1, q.2) = q from rfl, hz, h0', mul_zero, zero_mul]
              rw [h0, add_zero, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [show k + 1 + 1 - (a + 1) = k + 1 - a by omega, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [show k + 1 - (a + 1) - b = k - a - b by omega]
              unfold f1MultiSum; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a0 _ => ?_
              rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a1 _ => ?_
              have hAna := ((hF1_1a U 0 (-1) 0 _ _ _ (hDropAna_pt τ hτ μ hμ).2.2 (hDropAna_pt τ hτ μ hμ).1 (hDropAna_pt τ hτ μ hμ).2.1).2.2.2.2.2.1 a).1
              have hneg : f1Piece F1 (a + 1) =
                  fun w => (-1 : ℂ) * f1Piece F2 a w := by
                ext w; simp [F1, F2, f1Piece]
              dsimp only; rw [show (q.1, q.2) = q from rfl, hneg, s4IterP_smul _ (-1) hU hAna q hq]; ring
            have hR' : f1DropProd (f1ToDrop 0 (B τ μ))
                  (fun r y p => if r = 0 then 0 else f1DropProd (Rd τ μ) (f1ToDrop 0 (C τ μ)) (r - 1) y p) (k + 1) q.1 q.2 =
                f1DropProd (f1ToDrop 0 (B τ μ)) (f1DropProd (Rd τ μ) (f1ToDrop 0 (C τ μ))) k q.1 q.2 := by
              set G1 : F1DropSym := fun r y p => if r = 0 then 0 else f1DropProd (Rd τ μ) (f1ToDrop 0 (C τ μ)) (r - 1) y p
              set G2 : F1DropSym := f1DropProd (Rd τ μ) (f1ToDrop 0 (C τ μ))
              unfold f1DropProd; rw [Finset.sum_range_succ]
              have hlast : ∑ s ∈ Finset.range (k + 1 + 1 - (k + 1)), f1MultiSum (k + 1 - (k + 1) - s) (fun α =>
                  ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop 0 (B τ μ)) (k + 1)) (q.1, q.2) *
                  f1IterY α (f1Piece G1 s) (q.1, q.2)) = 0 := by
                rw [show k + 1 + 1 - (k + 1) = 1 by omega, Finset.sum_range_one]
                unfold f1MultiSum; refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
                dsimp only
                have hz : f1Piece G1 0 = fun _ => 0 := rfl
                have h0' : f1IterY ![a0, a1, k + 1 - (k + 1) - 0 - a0 - a1] (fun _ => 0) q = 0 := s4IterYP_zero _ 0 hU q hq
                rw [show (q.1, q.2) = q from rfl, hz, h0', mul_zero]
              rw [hlast, add_zero]; refine Finset.sum_congr rfl fun a ha => ?_
              have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
              rw [show k + 1 + 1 - a = (k + 1 - a) + 1 by omega, Finset.sum_range_succ']
              have h0 : f1MultiSum (k + 1 - a - 0) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
                  f1IterP α (f1Piece (f1ToDrop 0 (B τ μ)) a) (q.1, q.2) *
                  f1IterY α (f1Piece G1 0) (q.1, q.2)) = 0 := by
                unfold f1MultiSum; refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
                dsimp only
                have hz : f1Piece G1 0 = fun _ => 0 := rfl
                have h0' : f1IterY ![a0, a1, k + 1 - a - 0 - a0 - a1] (fun _ => 0) q = 0 := s4IterYP_zero _ 0 hU q hq
                rw [show (q.1, q.2) = q from rfl, hz, h0', mul_zero]
              rw [h0, add_zero]; refine Finset.sum_congr rfl fun b _ => ?_
              rw [show k + 1 - a - (b + 1) = k - a - b by omega]
              unfold f1MultiSum; refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
              dsimp only
              have hY : f1IterY ![a0, a1, k - a - b - a0 - a1] (f1Piece G1 (b + 1)) q =
                  f1IterY ![a0, a1, k - a - b - a0 - a1] (f1Piece G2 b) q :=
                s4IterY_congr _ hU (fun w _ => by simp [G1, G2, f1Piece]) hq
              rw [show (q.1, q.2) = q from rfl, hY]
            have hAssoc := (hF1_1a U 0 (-1) 0 (f1ToDrop 0 (B τ μ)) (Rd τ μ) (f1ToDrop 0 (C τ μ))
              (hDropAna_pt τ hτ μ hμ).2.2 (hDropAna_pt τ hτ μ hμ).1 (hDropAna_pt τ hτ μ hμ).2.1).2.2.1 k q hq
            rw [hL, hR', hAssoc, neg_add_cancel]
        rwa [hzero] at hd_p
      have hc := s4Star_const_of_hasDerivAt_zero hDt hBC_d0 t ht
      rw [hc]
      have hEq0 : f1DropProd (f1ToDrop 0 (B 0 μ)) (f1ToDrop 0 (C 0 μ)) k q.1 q.2 = f1DropOne k q.1 q.2 := by
        have hB0 : ∀ a, Set.EqOn (f1Piece (f1ToDrop 0 (B 0 μ)) a) (f1Piece f1DropOne a) U := fun a w hw => by
          unfold f1Piece f1ToDrop; dsimp only [B]; rw [(hInit μ hμ).2 (0 - (a : ℤ)) w hw]
          unfold f1ZOne f1OfDrop; rw [ite_eq_left (by omega : 0 - (a : ℤ) ≤ 0), show (0 - (0 - (a : ℤ))).toNat = a by omega]
        have hC0 : ∀ b, Set.EqOn (f1Piece (f1ToDrop 0 (C 0 μ)) b) (f1Piece f1DropOne b) U := fun b w hw => by
          unfold f1Piece f1ToDrop; dsimp only [C]; rw [(hInit μ hμ).1 (0 - (b : ℤ)) w hw]
          unfold f1ZOne f1OfDrop; rw [ite_eq_left (by omega : 0 - (b : ℤ) ≤ 0), show (0 - (0 - (b : ℤ))).toNat = b by omega]
        have h1 : f1DropProd (f1ToDrop 0 (B 0 μ)) (f1ToDrop 0 (C 0 μ)) k q.1 q.2 = f1DropProd f1DropOne f1DropOne k q.1 q.2 := by
          unfold f1DropProd f1MultiSum
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by dsimp only; rw [s4IterP_congr _ hU (hB0 a) hq, s4IterY_congr _ hU (hC0 b) hq]
        rw [h1]
        have hOneAna : f1DropIsAnalytic 0 U f1DropOne :=
          ⟨hU, hUc, fun a => ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by cases a <;> simp [f1Piece, f1DropOne]⟩,
            fun K _ _ => ⟨1, 1, zero_le_one, one_pos, fun a _ _ => by cases a <;> simp [f1DropOne]⟩⟩
        exact (hF1_1a U 0 0 0 f1DropOne f1DropOne f1DropOne hOneAna hOneAna hOneAna).1 k q hq
      rw [hEq0]; unfold f1ZOne f1OfDrop; rw [ite_eq_left (by omega : d ≤ 0)]; rfl
    · rw [ite_eq_right hd]; unfold f1ZOne f1OfDrop; rw [ite_eq_right (by omega : ¬ d ≤ 0)]
  -- `C B = 1` by strong induction on drop `k` using `(C B)' = R (C B) - (C B) R`:
  have hCB : f1ZEqOn U (f1ZProd 0 0 (C t μ) (B t μ)) f1ZOne := by
    have hdrop : ∀ k : ℕ, ∀ τ ∈ D_t, ∀ w ∈ U,
        f1DropProd (f1ToDrop 0 (C τ μ)) (f1ToDrop 0 (B τ μ)) k w.1 w.2 = f1DropOne k w.1 w.2 := by
      intro k; induction k using Nat.strong_induction_on with
      | h k ih =>
        intro τ hτ w hw
        have hd0 : ∀ σ ∈ D_t, HasDerivAt (fun s => f1DropProd (f1ToDrop 0 (C s μ)) (f1ToDrop 0 (B s μ)) k w.1 w.2) 0 σ := by
          intro σ hσ
          have hCd : ∀ r, ∀ u ∈ U, HasDerivAt (fun s => f1ToDrop 0 (C s μ) r u.1 u.2)
              (if r = 0 then 0 else f1DropProd (Rd σ μ) (f1ToDrop 0 (C σ μ)) (r - 1) u.1 u.2) σ := by
            intro r u hu
            have h1 := (hODE σ hσ μ hμ (0 - (r : ℤ)) (by omega) u hu).1
            cases r with
            | zero =>
              unfold f1ZProd f1OfDrop at h1; rw [ite_eq_right (by omega)] at h1
              rw [ite_eq_left rfl]; exact h1
            | succ r =>
              unfold f1ZProd f1OfDrop at h1
              rw [ite_eq_left (by omega : 0 - ((r + 1 : ℕ) : ℤ) ≤ -1 + 0),
                show (-1 + 0 - (0 - ((r + 1 : ℕ) : ℤ))).toNat = r by omega] at h1
              rw [ite_eq_right (Nat.succ_ne_zero r), Nat.add_sub_cancel]; exact h1
          have hBd : ∀ r, ∀ u ∈ U, HasDerivAt (fun s => f1ToDrop 0 (B s μ) r u.1 u.2)
              (if r = 0 then 0 else -(f1DropProd (f1ToDrop 0 (B σ μ)) (Rd σ μ) (r - 1) u.1 u.2)) σ := by
            intro r u hu
            have h1 := (hODE σ hσ μ hμ (0 - (r : ℤ)) (by omega) u hu).2
            cases r with
            | zero =>
              unfold f1ZProd f1OfDrop at h1; rw [ite_eq_right (by omega), neg_zero] at h1
              rw [ite_eq_left rfl]; exact h1
            | succ r =>
              unfold f1ZProd f1OfDrop at h1
              rw [ite_eq_left (by omega : 0 - ((r + 1 : ℕ) : ℤ) ≤ 0 + -1),
                show (0 + -1 - (0 - ((r + 1 : ℕ) : ℤ))).toNat = r by omega] at h1
              rw [ite_eq_right (Nat.succ_ne_zero r), Nat.add_sub_cancel]; exact h1
          have hd_p := s4DropProd_hasDerivAt (hDt.1.prod hU) hC_slice hB_slice hU (fun u hu => ⟨hσ, hu⟩)
            (A' := fun r y p => if r = 0 then 0 else f1DropProd (Rd σ μ) (f1ToDrop 0 (C σ μ)) (r - 1) y p)
            (B' := fun r y p => if r = 0 then 0 else -(f1DropProd (f1ToDrop 0 (B σ μ)) (Rd σ μ) (r - 1) y p)) hCd hBd k hw
          have hzero : f1DropProd (fun r y p => if r = 0 then 0 else f1DropProd (Rd σ μ) (f1ToDrop 0 (C σ μ)) (r - 1) y p)
                (f1ToDrop 0 (B σ μ)) k w.1 w.2 +
              f1DropProd (f1ToDrop 0 (C σ μ))
                (fun r y p => if r = 0 then 0 else -(f1DropProd (f1ToDrop 0 (B σ μ)) (Rd σ μ) (r - 1) y p)) k w.1 w.2 = 0 := by
            cases k with
            | zero => simp only [s4DropProd_zero_eq, ↓reduceIte, zero_mul, mul_zero, add_zero]
            | succ k =>
              have hL : f1DropProd (fun r y p => if r = 0 then 0 else f1DropProd (Rd σ μ) (f1ToDrop 0 (C σ μ)) (r - 1) y p)
                    (f1ToDrop 0 (B σ μ)) (k + 1) w.1 w.2 =
                  f1DropProd (f1DropProd (Rd σ μ) (f1ToDrop 0 (C σ μ))) (f1ToDrop 0 (B σ μ)) k w.1 w.2 := by
                set H1 : F1DropSym := fun r y p => if r = 0 then 0 else f1DropProd (Rd σ μ) (f1ToDrop 0 (C σ μ)) (r - 1) y p
                set H2 : F1DropSym := f1DropProd (Rd σ μ) (f1ToDrop 0 (C σ μ))
                unfold f1DropProd; rw [Finset.sum_range_succ']
                have h0 : ∑ s ∈ Finset.range (k + 1 + 1 - 0), f1MultiSum (k + 1 - 0 - s) (fun α =>
                    ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece H1 0) (w.1, w.2) *
                    f1IterY α (f1Piece (f1ToDrop 0 (B σ μ)) s) (w.1, w.2)) = 0 := by
                  refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
                  dsimp only
                  have hz : f1Piece H1 0 = fun _ => 0 := rfl
                  have h0' : f1IterP ![a0, a1, k + 1 - 0 - s - a0 - a1] (fun _ => 0) w = 0 := s4IterYP_zero 0 _ hU w hw
                  rw [show (w.1, w.2) = w from rfl, hz, h0', mul_zero, zero_mul]
                rw [h0, add_zero]; refine Finset.sum_congr rfl fun a _ => ?_
                rw [show k + 1 + 1 - (a + 1) = k + 1 - a by omega]
                refine Finset.sum_congr rfl fun b _ => by
                  rw [show k + 1 - (a + 1) - b = k - a - b by omega]
                  unfold f1MultiSum; refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
                  dsimp only
                  have hp : f1IterP ![a0, a1, k - a - b - a0 - a1] (f1Piece H1 (a + 1)) w =
                      f1IterP ![a0, a1, k - a - b - a0 - a1] (f1Piece H2 a) w :=
                    s4IterP_congr _ hU (fun _ _ => by simp [H1, H2, f1Piece]) hw
                  rw [show (w.1, w.2) = w from rfl, hp]
              have hR' : f1DropProd (f1ToDrop 0 (C σ μ))
                    (fun r y p => if r = 0 then 0 else -(f1DropProd (f1ToDrop 0 (B σ μ)) (Rd σ μ) (r - 1) y p)) (k + 1) w.1 w.2 =
                  -(f1DropProd (f1ToDrop 0 (C σ μ)) (f1DropProd (f1ToDrop 0 (B σ μ)) (Rd σ μ)) k w.1 w.2) := by
                set K1 : F1DropSym := fun r y p => if r = 0 then 0 else -(f1DropProd (f1ToDrop 0 (B σ μ)) (Rd σ μ) (r - 1) y p)
                set K2 : F1DropSym := f1DropProd (f1ToDrop 0 (B σ μ)) (Rd σ μ)
                unfold f1DropProd; rw [Finset.sum_range_succ]
                have hlast : ∑ s ∈ Finset.range (k + 1 + 1 - (k + 1)), f1MultiSum (k + 1 - (k + 1) - s) (fun α =>
                    ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop 0 (C σ μ)) (k + 1)) (w.1, w.2) *
                    f1IterY α (f1Piece K1 s) (w.1, w.2)) = 0 := by
                  rw [show k + 1 + 1 - (k + 1) = 1 by omega, Finset.sum_range_one]
                  unfold f1MultiSum; refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
                  dsimp only
                  have hz : f1Piece K1 0 = fun _ => 0 := rfl
                  have h0' : f1IterY ![a0, a1, k + 1 - (k + 1) - 0 - a0 - a1] (fun _ => 0) w = 0 := s4IterYP_zero _ 0 hU w hw
                  rw [show (w.1, w.2) = w from rfl, hz, h0', mul_zero]
                rw [hlast, add_zero, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a ha => ?_
                have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
                rw [show k + 1 + 1 - a = (k + 1 - a) + 1 by omega, Finset.sum_range_succ']
                have h0 : f1MultiSum (k + 1 - a - 0) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
                    f1IterP α (f1Piece (f1ToDrop 0 (C σ μ)) a) (w.1, w.2) *
                    f1IterY α (f1Piece K1 0) (w.1, w.2)) = 0 := by
                  unfold f1MultiSum; refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
                  dsimp only
                  have hz : f1Piece K1 0 = fun _ => 0 := rfl
                  have h0' : f1IterY ![a0, a1, k + 1 - a - 0 - a0 - a1] (fun _ => 0) w = 0 := s4IterYP_zero _ 0 hU w hw
                  rw [show (w.1, w.2) = w from rfl, hz, h0', mul_zero]
                rw [h0, add_zero, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
                rw [show k + 1 - a - (b + 1) = k - a - b by omega]
                unfold f1MultiSum; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a0 _ => ?_
                rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a1 _ => ?_
                have hAna := ((hF1_1a U 0 (-1) 0 _ _ _ (hDropAna_pt σ hσ μ hμ).2.2 (hDropAna_pt σ hσ μ hμ).1 (hDropAna_pt σ hσ μ hμ).2.1).2.2.2.2.2.1 b).1
                have hneg : f1Piece K1 (b + 1) =
                    fun u => (-1 : ℂ) * f1Piece K2 b u := by ext u; simp [K1, K2, f1Piece]
                dsimp only; rw [show (w.1, w.2) = w from rfl, hneg, s4IterY_smul _ (-1) hU hAna w hw]; ring
              have hA1 := (hF1_1a U (-1) 0 0 (Rd σ μ) (f1ToDrop 0 (C σ μ)) (f1ToDrop 0 (B σ μ))
                (hDropAna_pt σ hσ μ hμ).1 (hDropAna_pt σ hσ μ hμ).2.1 (hDropAna_pt σ hσ μ hμ).2.2).2.2.1 k w hw
              have hA2 := (hF1_1a U 0 0 (-1) (f1ToDrop 0 (C σ μ)) (f1ToDrop 0 (B σ μ)) (Rd σ μ)
                (hDropAna_pt σ hσ μ hμ).2.1 (hDropAna_pt σ hσ μ hμ).2.2 (hDropAna_pt σ hσ μ hμ).1).2.2.1 k w hw
              have hOneAna : f1DropIsAnalytic 0 U f1DropOne :=
                ⟨hU, hUc, fun a => ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by cases a <;> simp [f1Piece, f1DropOne]⟩,
                  fun K _ _ => ⟨1, 1, zero_le_one, one_pos, fun a _ _ => by cases a <;> simp [f1DropOne]⟩⟩
              have hR1 := (hF1_1a U (-1) 0 0 (Rd σ μ) f1DropOne f1DropOne (hDropAna_pt σ hσ μ hμ).1 hOneAna hOneAna).2.1 k w hw
              have h1R := (hF1_1a U (-1) 0 0 (Rd σ μ) f1DropOne f1DropOne (hDropAna_pt σ hσ μ hμ).1 hOneAna hOneAna).1 k w hw
              have hEqL : f1DropProd (Rd σ μ) (f1DropProd (f1ToDrop 0 (C σ μ)) (f1ToDrop 0 (B σ μ))) k w.1 w.2 =
                  f1DropProd (Rd σ μ) f1DropOne k w.1 w.2 := by
                set CB : F1DropSym := f1DropProd (f1ToDrop 0 (C σ μ)) (f1ToDrop 0 (B σ μ))
                unfold f1DropProd f1MultiSum
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb =>
                  Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
                dsimp only
                have hblt : b < k + 1 := by have := Finset.mem_range.mp hb; omega
                have hYc : f1IterY ![a0, a1, k - a - b - a0 - a1] (f1Piece CB b) w =
                    f1IterY ![a0, a1, k - a - b - a0 - a1] (f1Piece f1DropOne b) w :=
                  s4IterY_congr _ hU (fun u hu => ih b hblt σ hσ u hu) hw
                rw [show (w.1, w.2) = w from rfl, hYc]
              have hEqR : f1DropProd (f1DropProd (f1ToDrop 0 (C σ μ)) (f1ToDrop 0 (B σ μ))) (Rd σ μ) k w.1 w.2 =
                  f1DropProd f1DropOne (Rd σ μ) k w.1 w.2 := by
                set CB : F1DropSym := f1DropProd (f1ToDrop 0 (C σ μ)) (f1ToDrop 0 (B σ μ))
                unfold f1DropProd f1MultiSum
                refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b _ =>
                  Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
                dsimp only
                have halt : a < k + 1 := by have := Finset.mem_range.mp ha; omega
                have hPc : f1IterP ![a0, a1, k - a - b - a0 - a1] (f1Piece CB a) w =
                    f1IterP ![a0, a1, k - a - b - a0 - a1] (f1Piece f1DropOne a) w :=
                  s4IterP_congr _ hU (fun u hu => ih a halt σ hσ u hu) hw
                rw [show (w.1, w.2) = w from rfl, hPc]
              rw [hL, hR', hA1, ← hA2, hEqL, hEqR, hR1, h1R, add_neg_cancel]
          rwa [hzero] at hd_p
        rw [s4Star_const_of_hasDerivAt_zero hDt hd0 τ hτ]
        have hC0 : ∀ a, Set.EqOn (f1Piece (f1ToDrop 0 (C 0 μ)) a) (f1Piece f1DropOne a) U := fun a u hu => by
          unfold f1Piece f1ToDrop; dsimp only [C]; rw [(hInit μ hμ).1 (0 - (a : ℤ)) u hu]
          unfold f1ZOne f1OfDrop; rw [ite_eq_left (by omega : 0 - (a : ℤ) ≤ 0), show (0 - (0 - (a : ℤ))).toNat = a by omega]
        have hB0 : ∀ b, Set.EqOn (f1Piece (f1ToDrop 0 (B 0 μ)) b) (f1Piece f1DropOne b) U := fun b u hu => by
          unfold f1Piece f1ToDrop; dsimp only [B]; rw [(hInit μ hμ).2 (0 - (b : ℤ)) u hu]
          unfold f1ZOne f1OfDrop; rw [ite_eq_left (by omega : 0 - (b : ℤ) ≤ 0), show (0 - (0 - (b : ℤ))).toNat = b by omega]
        have h1 : f1DropProd (f1ToDrop 0 (C 0 μ)) (f1ToDrop 0 (B 0 μ)) k w.1 w.2 = f1DropProd f1DropOne f1DropOne k w.1 w.2 := by
          unfold f1DropProd f1MultiSum
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by dsimp only; rw [s4IterP_congr _ hU (hC0 a) hw, s4IterY_congr _ hU (hB0 b) hw]
        rw [h1]
        have hOneAna : f1DropIsAnalytic 0 U f1DropOne :=
          ⟨hU, hUc, fun a => ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by cases a <;> simp [f1Piece, f1DropOne]⟩,
            fun K _ _ => ⟨1, 1, zero_le_one, one_pos, fun a _ _ => by cases a <;> simp [f1DropOne]⟩⟩
        exact (hF1_1a U 0 0 0 f1DropOne f1DropOne f1DropOne hOneAna hOneAna hOneAna).1 k w hw
    intro d q hq
    unfold f1ZProd f1OfDrop
    by_cases hd : d ≤ 0 + 0
    · rw [ite_eq_left hd, hdrop (0 + 0 - d).toNat t ht q hq]; unfold f1ZOne f1OfDrop; rw [ite_eq_left (by omega : d ≤ 0)]; rfl
    · rw [ite_eq_right hd]; unfold f1ZOne f1OfDrop; rw [ite_eq_right (by omega : ¬ d ≤ 0)]
  exact ⟨hC1, hB1, hBC, hCB⟩

/-- Clause (7b): Full Lemma F.5 analytic negative-order unit `C`, inverse `B`, ODEs, uniqueness, and unitarity. -/
private theorem s4Clause7b
    (hF1 : T_f_1_local_model_v1)
    (hStar : T_holo_star_primitive) (hOsg : T_holo_osgood)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (D_t : Set ℂ) (Ω_μ : Set E) (U : Set F1PhasePt) (R : ℂ → E → F1ZSym)
    (hDt : f4IsStarTimeDom D_t)
    (hR : f4FamilyIsAnalytic (-1) (D_t ×ˢ Ω_μ) U (fun x : ℂ × E => R x.1 x.2)) :
    let C : ℂ → E → F1ZSym := fun t μ => f4NegUnitZ (fun τ => R τ μ) t
    let B : ℂ → E → F1ZSym := fun t μ => f4NegUnitInvZ (fun τ => R τ μ) t
    f4FamilyIsAnalytic 0 (D_t ×ˢ Ω_μ) U (fun x : ℂ × E => C x.1 x.2) ∧
    f4FamilyIsAnalytic 0 (D_t ×ˢ Ω_μ) U (fun x : ℂ × E => B x.1 x.2) ∧
    (∀ t ∈ D_t, ∀ μ ∈ Ω_μ,
      f1FirstUnitClass U (C t μ) ∧ f1FirstUnitClass U (B t μ) ∧
      f1ZEqOn U (f1ZProd 0 0 (B t μ) (C t μ)) f1ZOne ∧
      f1ZEqOn U (f1ZProd 0 0 (C t μ) (B t μ)) f1ZOne) ∧
    (∀ μ ∈ Ω_μ, f1ZEqOn U (C 0 μ) f1ZOne ∧ f1ZEqOn U (B 0 μ) f1ZOne) ∧
    (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ d : ℤ, d ≤ 0 → ∀ q ∈ U,
      HasDerivAt (fun τ => C τ μ d q.1 q.2) (f1ZProd (-1) 0 (R t μ) (C t μ) d q.1 q.2) t ∧
      HasDerivAt (fun τ => B τ μ d q.1 q.2) (-(f1ZProd 0 (-1) (B t μ) (R t μ) d q.1 q.2)) t) ∧
    (∀ μ ∈ Ω_μ, ∀ C' : ℂ → F1ZSym,
      f4FamilyIsFormalAnalytic 0 D_t U C' → f1ZEqOn U (C' 0) f1ZOne →
      (∀ t ∈ D_t, ∀ d : ℤ, d ≤ 0 → ∀ q ∈ U,
        HasDerivAt (fun τ => C' τ d q.1 q.2) (f1ZProd (-1) 0 (R t μ) (C' t) d q.1 q.2) t) →
      ∀ t ∈ D_t, f1ZEqOn U (C' t) (C t μ)) ∧
    (∀ μ ∈ Ω_μ,
      (∀ t ∈ D_t, f1ZEqOn U (f1ZAdjoint (-1) (R t μ)) (f1ZSmul (-1) (R t μ))) →
      ∀ t ∈ D_t,
        f1ZEqOn U (f1ZAdjoint 0 (C t μ)) (B t μ) ∧
        f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 (C t μ)) (C t μ)) f1ZOne ∧
        f1ZEqOn U (f1ZProd 0 0 (C t μ) (f1ZAdjoint 0 (C t μ))) f1ZOne) := by
  intro C B
  have hF1_1a := hF1.1
  have hF1_2 := hF1.2.2.1
  have hΩ : IsOpen Ω_μ := by
    have hprod := hR.1.1
    rw [isOpen_iff_mem_nhds]
    intro μ hμ
    have h0 : ((0 : ℂ), μ) ∈ D_t ×ˢ Ω_μ := ⟨hDt.2.1, hμ⟩
    obtain ⟨U1, U2, _, hU2, h0U1, hμU2, hsub⟩ := isOpen_prod_iff.mp hprod 0 μ h0
    exact Filter.mem_of_superset (hU2.mem_nhds hμU2) fun ν hν => (hsub (show ((0 : ℂ), ν) ∈ U1 ×ˢ U2 from ⟨h0U1, hν⟩)).2
  have hU : IsOpen U := hR.1.2.1
  have hUc : f1IsConic U := hR.1.2.2.1
  let Rd : ℂ → E → F1DropSym := fun t μ => f1ToDrop (-1) (R t μ)
  let sw : (ℂ × E) × F1PhasePt →L[ℂ] ℂ × E × F1PhasePt :=
    ((ContinuousLinearMap.fst ℂ ℂ E).comp (ContinuousLinearMap.fst ℂ (ℂ × E) F1PhasePt)).prod
      (((ContinuousLinearMap.snd ℂ ℂ E).comp (ContinuousLinearMap.fst ℂ (ℂ × E) F1PhasePt)).prod
        (ContinuousLinearMap.snd ℂ (ℂ × E) F1PhasePt))
  let sw' : ℂ × E × F1PhasePt →L[ℂ] (ℂ × E) × F1PhasePt :=
    ((ContinuousLinearMap.fst ℂ ℂ (E × F1PhasePt)).prod
      ((ContinuousLinearMap.fst ℂ E F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt)))).prod
      ((ContinuousLinearMap.snd ℂ E F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt)))
  have hRd_ana : ∀ l : ℕ, AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt => Rd x.1 x.2.1 l x.2.2.1 x.2.2.2) (D_t ×ˢ Ω_μ ×ˢ U) :=
    fun l x hx => ((hR.1.2.2.2.2 l).1 (sw' x) ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩).comp (sw'.analyticAt x)
  have hRd_hom : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ l : ℕ,
      AnalyticOnNhd ℂ (f1Piece (Rd t μ) l) U ∧ f1IsHomog (-1 - (l : ℤ)) U (f1Piece (Rd t μ) l) := fun t ht μ hμ l =>
    ⟨fun w hw => (hRd_ana l (t, μ, w) ⟨ht, hμ, hw⟩).comp (f := fun u : F1PhasePt => (t, μ, u))
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)),
     (hR.1.2.2.2.2 l).2 (t, μ) ⟨ht, hμ⟩⟩
  -- Step 1: Joint analyticity, homogeneity, and time derivatives of `f4NegUnitDrop` and `f4NegUnitInvDrop`:
  have hDrop_ana_der : ∀ (r : ℕ),
      AnalyticOnNhd ℂ (fun x : (ℂ × E) × F1PhasePt => f4NegUnitDrop (fun τ => Rd τ x.1.2) x.1.1 r x.2.1 x.2.2) ((D_t ×ˢ Ω_μ) ×ˢ U) ∧
      AnalyticOnNhd ℂ (fun x : (ℂ × E) × F1PhasePt => f4NegUnitInvDrop (fun τ => Rd τ x.1.2) x.1.1 r x.2.1 x.2.2) ((D_t ×ˢ Ω_μ) ×ˢ U) ∧
      (∀ t ∈ D_t, ∀ μ ∈ Ω_μ,
        f1IsHomog (0 - (r : ℤ)) U (f1Piece (f4NegUnitDrop (fun τ => Rd τ μ) t) r) ∧
        f1IsHomog (0 - (r : ℤ)) U (f1Piece (f4NegUnitInvDrop (fun τ => Rd τ μ) t) r)) ∧
      (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U,
        HasDerivAt (fun τ => f4NegUnitDrop (fun σ => Rd σ μ) τ r q.1 q.2)
          (if r = 0 then 0 else f1DropProd (Rd t μ) (f4NegUnitDrop (fun σ => Rd σ μ) t) (r - 1) q.1 q.2) t ∧
        HasDerivAt (fun τ => f4NegUnitInvDrop (fun σ => Rd σ μ) τ r q.1 q.2)
          (if r = 0 then 0 else -(f1DropProd (f4NegUnitInvDrop (fun σ => Rd σ μ) t) (Rd t μ) (r - 1) q.1 q.2)) t) := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      cases r with
      | zero =>
        refine ⟨fun _ _ => analyticAt_const, fun _ _ => analyticAt_const, ?_, ?_⟩
        · intro _ _ _ _; exact ⟨fun _ _ _ _ => by simp [f1Piece, f4NegUnitDrop, f4NegUnitPrefix, f1DropOne],
            fun _ _ _ _ => by simp [f1Piece, f4NegUnitInvDrop, f4NegUnitInvPrefix, f1DropOne]⟩
        · intro t _ _ _ _ _
          exact ⟨by simpa [f4NegUnitDrop, f4NegUnitPrefix, f1DropOne] using hasDerivAt_const t (1 : ℂ),
            by simpa [f4NegUnitInvDrop, f4NegUnitInvPrefix, f1DropOne] using hasDerivAt_const t (1 : ℂ)⟩
      | succ r =>
        let F1 : ℂ × E × F1PhasePt → ℂ := fun x =>
          f1DropProd (Rd x.1 x.2.1) (f4NegUnitDrop (fun σ => Rd σ x.2.1) x.1) r x.2.2.1 x.2.2.2
        let F2 : ℂ × E × F1PhasePt → ℂ := fun x =>
          f1DropProd (f4NegUnitInvDrop (fun σ => Rd σ x.2.1) x.1) (Rd x.1 x.2.1) r x.2.2.1 x.2.2.2
        have hF1_ana : AnalyticOnNhd ℂ F1 (D_t ×ˢ Ω_μ ×ˢ U) := by
          intro x hx; unfold F1 f1DropProd f1MultiSum
          refine Finset.analyticAt_fun_sum _ fun a _ => Finset.analyticAt_fun_sum _ fun b hb =>
            Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ => ?_
          have hblt : b < r + 1 := by have := Finset.mem_range.mp hb; omega
          have hRa := (s4JointIterP_analyticOnNhd ![a0, a1, r - a - b - a0 - a1] (hDt.1.prod hΩ) hU (fun y hy => (hR.1.2.2.2.2 a).1 y hy) (sw' x) ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩).comp (sw'.analyticAt x)
          have hCb := (s4JointIterY_analyticOnNhd ![a0, a1, r - a - b - a0 - a1] (hDt.1.prod hΩ) hU (ih b hblt).1 (sw' x) ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩).comp (sw'.analyticAt x)
          exact (analyticAt_const.mul hRa).mul hCb
        have hF2_ana : AnalyticOnNhd ℂ F2 (D_t ×ˢ Ω_μ ×ˢ U) := by
          intro x hx; unfold F2 f1DropProd f1MultiSum
          refine Finset.analyticAt_fun_sum _ fun a ha => Finset.analyticAt_fun_sum _ fun b _ =>
            Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ => ?_
          have halt : a < r + 1 := by have := Finset.mem_range.mp ha; omega
          have hBa := (s4JointIterP_analyticOnNhd ![a0, a1, r - a - b - a0 - a1] (hDt.1.prod hΩ) hU (ih a halt).2.1 (sw' x) ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩).comp (sw'.analyticAt x)
          have hRb := (s4JointIterY_analyticOnNhd ![a0, a1, r - a - b - a0 - a1] (hDt.1.prod hΩ) hU (fun y hy => (hR.1.2.2.2.2 b).1 y hy) (sw' x) ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩).comp (sw'.analyticAt x)
          exact (analyticAt_const.mul hBa).mul hRb
        have hP1 := s4StarPrimitive_analytic hStar hOsg hDt hΩ hU hF1_ana
        have hP2 := s4StarPrimitive_analytic hStar hOsg hDt hΩ hU hF2_ana
        have hEq1 : ∀ τ ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U,
            f4NegUnitDrop (fun σ => Rd σ μ) τ (r + 1) q.1 q.2 = ∫ s in (0 : ℝ)..1, τ * F1 ((s : ℂ) * τ, μ, q) := by
          intro τ hτ μ hμ q hq
          unfold f4NegUnitDrop; conv_lhs => unfold f4NegUnitPrefix
          dsimp only; rw [ite_eq_right (by omega : ¬ (r + 1 ≤ r)), ite_eq_left rfl]
          refine intervalIntegral.integral_congr fun s hs => ?_
          apply congrArg (fun w => τ * w); unfold F1 f1DropProd f1MultiSum
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb =>
            Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
          have hbr : b ≤ r := by have := Finset.mem_range.mp hb; omega
          dsimp only
          have hY : f1IterY ![a0, a1, r - a - b - a0 - a1] (f1Piece (f4NegUnitPrefix (fun σ => Rd σ μ) r ((s : ℂ) * τ)) b) q =
              f1IterY ![a0, a1, r - a - b - a0 - a1] (f1Piece (f4NegUnitDrop (fun σ => Rd σ μ) ((s : ℂ) * τ)) b) q :=
            s4IterY_congr _ hU (fun w _ => s4NegUnitPrefix_stab _ r b hbr _ w.1 w.2) hq
          rw [hY]
        have hEq2 : ∀ τ ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U,
            f4NegUnitInvDrop (fun σ => Rd σ μ) τ (r + 1) q.1 q.2 = -(∫ s in (0 : ℝ)..1, τ * F2 ((s : ℂ) * τ, μ, q)) := by
          intro τ hτ μ hμ q hq
          unfold f4NegUnitInvDrop; conv_lhs => unfold f4NegUnitInvPrefix
          dsimp only; rw [ite_eq_right (by omega : ¬ (r + 1 ≤ r)), ite_eq_left rfl]
          apply congrArg Neg.neg; refine intervalIntegral.integral_congr fun s hs => ?_
          apply congrArg (fun w => τ * w); unfold F2 f1DropProd f1MultiSum
          refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
          have har : a ≤ r := by have := Finset.mem_range.mp ha; omega
          dsimp only
          have hP : f1IterP ![a0, a1, r - a - b - a0 - a1] (f1Piece (f4NegUnitInvPrefix (fun σ => Rd σ μ) r ((s : ℂ) * τ)) a) q =
              f1IterP ![a0, a1, r - a - b - a0 - a1] (f1Piece (f4NegUnitInvDrop (fun σ => Rd σ μ) ((s : ℂ) * τ)) a) q :=
            s4IterP_congr _ hU (fun w _ => s4NegUnitInvPrefix_stab _ r a har _ w.1 w.2) hq
          rw [hP]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro x hx
          exact ((hP1.1 (sw x) ⟨hx.1.1, hx.1.2, hx.2⟩).comp (sw.analyticAt x)).congr
            (Filter.eventually_of_mem (((hDt.1.prod hΩ).prod hU).mem_nhds hx) fun y hy => (hEq1 y.1.1 hy.1.1 y.1.2 hy.1.2 y.2 hy.2).symm)
        · intro x hx
          exact ((hP2.1 (sw x) ⟨hx.1.1, hx.1.2, hx.2⟩).comp (sw.analyticAt x)).neg.congr
            (Filter.eventually_of_mem (((hDt.1.prod hΩ).prod hU).mem_nhds hx) fun y hy => (hEq2 y.1.1 hy.1.1 y.1.2 hy.1.2 y.2 hy.2).symm)
        · intro t ht μ hμ
          have hProd_hom : ∀ (m1 m2 : ℤ) (X Y : F1DropSym),
              (∀ k ≤ r, AnalyticOnNhd ℂ (f1Piece X k) U ∧ f1IsHomog (m1 - (k : ℤ)) U (f1Piece X k)) →
              (∀ k ≤ r, AnalyticOnNhd ℂ (f1Piece Y k) U ∧ f1IsHomog (m2 - (k : ℤ)) U (f1Piece Y k)) →
              f1IsHomog (m1 + m2 - (r : ℤ)) U (f1Piece (f1DropProd X Y) r) := by
            intro m1 m2 X Y hX hY q hq c hc
            unfold f1Piece f1DropProd f1MultiSum
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha => ?_
            have har : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b hb => ?_
            have hbr : b ≤ r - a := by have := Finset.mem_range.mp hb; omega
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a0 ha0 => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a1 ha1 => ?_
            set α := ![a0, a1, r - a - b - a0 - a1]
            have hlen : f4MultiLen α = r - a - b := by
              have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1
              simp only [f4MultiLen, α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
            dsimp only
            rw [s4IterP_homog α hU hUc (hX a har).1 (hX a har).2 q hq c hc,
                s4IterY_homog α hU hUc (hY b (by omega)).1 (hY b (by omega)).2 q hq c hc, hlen]
            have hexp : c ^ (m1 - (a : ℤ) - ((r - a - b : ℕ) : ℤ)) * c ^ (m2 - (b : ℤ)) = c ^ (m1 + m2 - (r : ℤ)) := by
              rw [← zpow_add₀ hc]; congr 1; omega
            calc ((f1MultiFact α : ℂ))⁻¹ * (c ^ (m1 - (a : ℤ) - ((r - a - b : ℕ) : ℤ)) * f1IterP α (f1Piece X a) q) *
                  (c ^ (m2 - (b : ℤ)) * f1IterY α (f1Piece Y b) q)
                = (c ^ (m1 - (a : ℤ) - ((r - a - b : ℕ) : ℤ)) * c ^ (m2 - (b : ℤ))) *
                    (((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece X a) q * f1IterY α (f1Piece Y b) q) := by ring
              _ = c ^ (m1 + m2 - (r : ℤ)) * (((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece X a) q * f1IterY α (f1Piece Y b) q) := by rw [hexp]
          constructor
          · intro q hq c hc
            unfold f1Piece
            rw [hEq1 t ht μ hμ (q.1, c • q.2) (hUc q hq c hc), hEq1 t ht μ hμ q hq, ← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun s hs => ?_
            rw [Set.uIcc_of_le zero_le_one] at hs; have hst := hDt.2.2 t ht s hs
            have hhom := hProd_hom (-1) 0 (Rd ((s : ℂ) * t) μ) (f4NegUnitDrop (fun σ => Rd σ μ) ((s : ℂ) * t))
              (fun k _ => hRd_hom _ hst μ hμ k)
              (fun k hk => ⟨fun w hw => ((ih k (by omega)).1 (((s : ℂ) * t, μ), w) ⟨⟨hst, hμ⟩, hw⟩).comp
                  (f := fun u : F1PhasePt => (((s : ℂ) * t, μ), u)) (analyticAt_const.prod analyticAt_id),
                ((ih k (by omega)).2.2.1 _ hst μ hμ).1⟩) q hq c hc
            rw [show (-1 : ℤ) + 0 - (r : ℤ) = 0 - ((r + 1 : ℕ) : ℤ) by omega] at hhom
            change t * f1Piece (f1DropProd (Rd ((s : ℂ) * t) μ) (f4NegUnitDrop (fun σ => Rd σ μ) ((s : ℂ) * t))) r (q.1, c • q.2) =
              c ^ (0 - ((r + 1 : ℕ) : ℤ)) * (t * f1Piece (f1DropProd (Rd ((s : ℂ) * t) μ) (f4NegUnitDrop (fun σ => Rd σ μ) ((s : ℂ) * t))) r q)
            rw [hhom]; ring
          · intro q hq c hc
            unfold f1Piece
            rw [hEq2 t ht μ hμ (q.1, c • q.2) (hUc q hq c hc), hEq2 t ht μ hμ q hq, mul_neg, ← intervalIntegral.integral_const_mul]
            apply congrArg Neg.neg; refine intervalIntegral.integral_congr fun s hs => ?_
            rw [Set.uIcc_of_le zero_le_one] at hs; have hst := hDt.2.2 t ht s hs
            have hhom := hProd_hom 0 (-1) (f4NegUnitInvDrop (fun σ => Rd σ μ) ((s : ℂ) * t)) (Rd ((s : ℂ) * t) μ)
              (fun k hk => ⟨fun w hw => ((ih k (by omega)).2.1 (((s : ℂ) * t, μ), w) ⟨⟨hst, hμ⟩, hw⟩).comp
                  (f := fun u : F1PhasePt => (((s : ℂ) * t, μ), u)) (analyticAt_const.prod analyticAt_id),
                ((ih k (by omega)).2.2.1 _ hst μ hμ).2⟩)
              (fun k _ => hRd_hom _ hst μ hμ k) q hq c hc
            rw [show (0 : ℤ) + -1 - (r : ℤ) = 0 - ((r + 1 : ℕ) : ℤ) by omega] at hhom
            change t * f1Piece (f1DropProd (f4NegUnitInvDrop (fun σ => Rd σ μ) ((s : ℂ) * t)) (Rd ((s : ℂ) * t) μ)) r (q.1, c • q.2) =
              c ^ (0 - ((r + 1 : ℕ) : ℤ)) * (t * f1Piece (f1DropProd (f4NegUnitInvDrop (fun σ => Rd σ μ) ((s : ℂ) * t)) (Rd ((s : ℂ) * t) μ)) r q)
            rw [hhom]; ring
        · intro t ht μ hμ q hq
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          exact ⟨(hP1.2 t ht μ hμ q hq).congr_of_eventuallyEq
              (Filter.eventually_of_mem (hDt.1.mem_nhds ht) fun τ hτ => hEq1 τ hτ μ hμ q hq),
            (hP2.2 t ht μ hμ q hq).neg.congr_of_eventuallyEq
              (Filter.eventually_of_mem (hDt.1.mem_nhds ht) fun τ hτ => hEq2 τ hτ μ hμ q hq)⟩
  -- Step 2: `C` and `B` are `f4FamilyIsAnalytic 0 (D_t ×ˢ Ω_μ) U`:
  have hC_ana : f4FamilyIsAnalytic 0 (D_t ×ˢ Ω_μ) U (fun x : ℂ × E => C x.1 x.2) := by
    refine ⟨⟨hDt.1.prod hΩ, hU, hUc, fun x _ d hd _ _ => by dsimp only; unfold C f4NegUnitZ f1OfDrop; rw [ite_eq_right (by omega)],
      fun r => ?_⟩, fun S_prod K hSp hSpSub hK hKU => ?_⟩
    · have hEq : (fun x : (ℂ × E) × F1PhasePt => C x.1.1 x.1.2 (0 - (r : ℤ)) x.2.1 x.2.2) =
          fun x => f4NegUnitDrop (fun τ => Rd τ x.1.2) x.1.1 r x.2.1 x.2.2 := by
        ext x; unfold C f4NegUnitZ f1OfDrop
        rw [ite_eq_left (by omega : 0 - (r : ℤ) ≤ 0), show (0 - (0 - (r : ℤ))).toNat = r by omega]
      rw [hEq]; refine ⟨(hDrop_ana_der r).1, fun x hx q hq c hc => ?_⟩
      change C x.1 x.2 (0 - (r : ℤ)) q.1 (c • q.2) = c ^ (0 - (r : ℤ)) * C x.1 x.2 (0 - (r : ℤ)) q.1 q.2
      unfold C f4NegUnitZ f1OfDrop
      simp only [show (0 : ℤ) - (r : ℤ) ≤ 0 by omega, ↓reduceIte, show (0 - (0 - (r : ℤ))).toNat = r by omega]
      exact ((hDrop_ana_der r).2.2.1 x.1 hx.1 x.2 hx.2).1 q hq c hc
    · have hS1 : IsCompact (Prod.fst '' S_prod) := hSp.image continuous_fst
      have hS2 : IsCompact (Prod.snd '' S_prod) := hSp.image continuous_snd
      have hS1sub : Prod.fst '' S_prod ⊆ D_t := by rintro _ ⟨x, hx, rfl⟩; exact (hSpSub hx).1
      have hS2sub : Prod.snd '' S_prod ⊆ Ω_μ := by rintro _ ⟨x, hx, rfl⟩; exact (hSpSub hx).2
      obtain ⟨S_t', T, hSt'c, hT0, hSt_sub, hSt'D, hSt'T, hSt'star⟩ := s4StarHull_compact hDt hS1 hS1sub
      obtain ⟨r0, hr0, hK1c, hK1u⟩ := s4Compact_thicken_exists hK hU hKU
      obtain ⟨M0, A0, hRgev⟩ := hR.2 (S_t' ×ˢ (Prod.snd '' S_prod)) (f4Thicken K r0 r0) (hSt'c.prod hS2)
        (Set.prod_mono hSt'D hS2sub) hK1c hK1u
      set δ := r0 / 2
      have hδpos : 0 < δ := half_pos hr0
      have hsub2 : f4Thicken (f4Thicken K δ 0) 0 δ ⊆ f4Thicken K r0 r0 := by
        rintro w ⟨z, ⟨q, hq, hz1, hz2⟩, hw1, hw2⟩
        refine ⟨q, hq, ?_, ?_⟩
        · rw [Metric.mem_closedBall] at hz1 hw1 ⊢; dsimp only [δ] at hz1 hw1; linarith [dist_triangle w.1 z.1 q.1]
        · rw [Metric.mem_closedBall] at hz2 hw2 ⊢; dsimp only [δ] at hz2 hw2; linarith [dist_triangle w.2 z.2 q.2]
      set D_R := max 1 (max A0 (Real.exp 1 * (3 / δ) / δ))
      have hRbd : ∀ t ∈ S_t', ∀ μ ∈ Prod.snd '' S_prod, ∀ l : ℕ, ∀ z ∈ f4Thicken (f4Thicken K δ 0) 0 δ,
          ‖Rd t μ l z.1 z.2‖ ≤ (M0 / A0) * A0 ^ (l + 1) * ((l + 1).factorial : ℝ) := by
        intro t ht μ hμ l z hz
        have h1 := (hRgev.2.2 (t, μ) ⟨ht, hμ⟩).2.2 l z (hsub2 hz)
        have hf : (l.factorial : ℝ) ≤ ((l + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_le (Nat.le_succ l)
        calc ‖Rd t μ l z.1 z.2‖ ≤ M0 * A0 ^ l * (l.factorial : ℝ) := h1
          _ = (M0 / A0) * A0 ^ (l + 1) * (l.factorial : ℝ) := by rw [pow_succ]; field_simp [hRgev.2.1.ne']
          _ ≤ (M0 / A0) * A0 ^ (l + 1) * ((l + 1).factorial : ℝ) := mul_le_mul_of_nonneg_left hf (by have := hRgev.1; have := hRgev.2.1; positivity)
      have h7a := s4Clause7a hStar hOsg E D_t S_t' T Ω_μ (Prod.snd '' S_prod) U K Rd δ δ (M0 / A0) A0 D_R
        hDt hT0 hSt'D hSt'T hSt'star hΩ hS2sub hU hδpos hδpos (div_nonneg hRgev.1 hRgev.2.1.le) hRgev.2.1 le_rfl
        (hsub2.trans hK1u) hRd_ana hRbd
      have hDRpos : 0 < D_R := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
      refine ⟨Real.exp (2 * (M0 / A0) * T), 2 * D_R, (Real.exp_pos _).le, by positivity,
        fun x hx => ⟨(Real.exp_pos _).le, by positivity, fun r q hq => ?_⟩⟩
      have heq : f1ToDrop 0 (C x.1 x.2) r q.1 q.2 = f4NegUnitDrop (fun τ => Rd τ x.2) x.1 r q.1 q.2 := by
        unfold f1ToDrop C f4NegUnitZ f1OfDrop
        rw [ite_eq_left (by omega : 0 - (r : ℤ) ≤ 0), show (0 - (0 - (r : ℤ))).toNat = r by omega]
      dsimp only; rw [heq]
      exact h7a x.1 (hSt_sub ⟨x, hx, rfl⟩) x.2 ⟨x, hx, rfl⟩ q hq r
  have hB_ana : f4FamilyIsAnalytic 0 (D_t ×ˢ Ω_μ) U (fun x : ℂ × E => B x.1 x.2) := by
    refine ⟨⟨hDt.1.prod hΩ, hU, hUc, fun x _ d hd _ _ => by dsimp only; unfold B f4NegUnitInvZ f1OfDrop; rw [ite_eq_right (by omega)],
      fun r => ?_⟩, fun S_prod K hSp hSpSub hK hKU => ?_⟩
    · have hEq : (fun x : (ℂ × E) × F1PhasePt => B x.1.1 x.1.2 (0 - (r : ℤ)) x.2.1 x.2.2) =
          fun x => f4NegUnitInvDrop (fun τ => Rd τ x.1.2) x.1.1 r x.2.1 x.2.2 := by
        ext x; unfold B f4NegUnitInvZ f1OfDrop
        rw [ite_eq_left (by omega : 0 - (r : ℤ) ≤ 0), show (0 - (0 - (r : ℤ))).toNat = r by omega]
      rw [hEq]; refine ⟨(hDrop_ana_der r).2.1, fun x hx q hq c hc => ?_⟩
      change B x.1 x.2 (0 - (r : ℤ)) q.1 (c • q.2) = c ^ (0 - (r : ℤ)) * B x.1 x.2 (0 - (r : ℤ)) q.1 q.2
      unfold B f4NegUnitInvZ f1OfDrop
      simp only [show (0 : ℤ) - (r : ℤ) ≤ 0 by omega, ↓reduceIte, show (0 - (0 - (r : ℤ))).toNat = r by omega]
      exact ((hDrop_ana_der r).2.2.1 x.1 hx.1 x.2 hx.2).2 q hq c hc
    · have hS1 : IsCompact (Prod.fst '' S_prod) := hSp.image continuous_fst
      have hS2 : IsCompact (Prod.snd '' S_prod) := hSp.image continuous_snd
      have hS1sub : Prod.fst '' S_prod ⊆ D_t := by rintro _ ⟨x, hx, rfl⟩; exact (hSpSub hx).1
      have hS2sub : Prod.snd '' S_prod ⊆ Ω_μ := by rintro _ ⟨x, hx, rfl⟩; exact (hSpSub hx).2
      obtain ⟨S_t', T, hSt'c, hT0, hSt_sub, hSt'D, hSt'T, hSt'star⟩ := s4StarHull_compact hDt hS1 hS1sub
      obtain ⟨r0, hr0, hK1c, hK1u⟩ := s4Compact_thicken_exists hK hU hKU
      obtain ⟨M0, A0, hRgev⟩ := hR.2 (S_t' ×ˢ (Prod.snd '' S_prod)) (f4Thicken K r0 r0) (hSt'c.prod hS2)
        (Set.prod_mono hSt'D hS2sub) hK1c hK1u
      set δ := r0 / 2
      have hδpos : 0 < δ := half_pos hr0
      have hsub2 : f4Thicken (f4Thicken K 0 δ) δ 0 ⊆ f4Thicken K r0 r0 := by
        rintro w ⟨z, ⟨q, hq, hz1, hz2⟩, hw1, hw2⟩
        refine ⟨q, hq, ?_, ?_⟩
        · rw [Metric.mem_closedBall] at hz1 hw1 ⊢; dsimp only [δ] at hz1 hw1; linarith [dist_triangle w.1 z.1 q.1]
        · rw [Metric.mem_closedBall] at hz2 hw2 ⊢; dsimp only [δ] at hz2 hw2; linarith [dist_triangle w.2 z.2 q.2]
      set D_R := max 1 (max A0 (Real.exp 1 * (3 / δ) / δ))
      have hRbd : ∀ t ∈ S_t', ∀ μ ∈ Prod.snd '' S_prod, ∀ l : ℕ, ∀ z ∈ f4Thicken (f4Thicken K 0 δ) δ 0,
          ‖Rd t μ l z.1 z.2‖ ≤ (M0 / A0) * A0 ^ (l + 1) * ((l + 1).factorial : ℝ) := by
        intro t ht μ hμ l z hz
        have h1 := (hRgev.2.2 (t, μ) ⟨ht, hμ⟩).2.2 l z (hsub2 hz)
        have hf : (l.factorial : ℝ) ≤ ((l + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_le (Nat.le_succ l)
        calc ‖Rd t μ l z.1 z.2‖ ≤ M0 * A0 ^ l * (l.factorial : ℝ) := h1
          _ = (M0 / A0) * A0 ^ (l + 1) * (l.factorial : ℝ) := by rw [pow_succ]; field_simp [hRgev.2.1.ne']
          _ ≤ (M0 / A0) * A0 ^ (l + 1) * ((l + 1).factorial : ℝ) := mul_le_mul_of_nonneg_left hf (by have := hRgev.1; have := hRgev.2.1; positivity)
      have h7b := s4NegUnitInv_bound hStar hOsg hDt hT0 hSt'D hSt'T hSt'star hΩ hS2sub hU hδpos hδpos
        (div_nonneg hRgev.1 hRgev.2.1.le) hRgev.2.1 le_rfl (hsub2.trans hK1u) hRd_ana hRbd
      have hDRpos : 0 < D_R := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
      refine ⟨Real.exp (2 * (M0 / A0) * T), 2 * D_R, (Real.exp_pos _).le, by positivity,
        fun x hx => ⟨(Real.exp_pos _).le, by positivity, fun r q hq => ?_⟩⟩
      have heq : f1ToDrop 0 (B x.1 x.2) r q.1 q.2 = f4NegUnitInvDrop (fun τ => Rd τ x.2) x.1 r q.1 q.2 := by
        unfold f1ToDrop B f4NegUnitInvZ f1OfDrop
        rw [ite_eq_left (by omega : 0 - (r : ℤ) ≤ 0), show (0 - (0 - (r : ℤ))).toNat = r by omega]
      dsimp only; rw [heq]
      exact h7b x.1 (hSt_sub ⟨x, hx, rfl⟩) x.2 ⟨x, hx, rfl⟩ q hq r
  -- Step 3: Initial values and ODEs:
  have hInit : ∀ μ ∈ Ω_μ, f1ZEqOn U (C 0 μ) f1ZOne ∧ f1ZEqOn U (B 0 μ) f1ZOne := by
    intro μ _
    constructor <;> intro d q _
    · unfold C f4NegUnitZ f1ZOne f1OfDrop
      by_cases hd : d ≤ 0
      · rw [ite_eq_left hd, ite_eq_left hd]
        cases hr : (0 - d).toNat with
        | zero => simp [f4NegUnitDrop, f4NegUnitPrefix, f1DropOne]
        | succ r =>
          unfold f4NegUnitDrop; conv_lhs => unfold f4NegUnitPrefix
          dsimp only; rw [ite_eq_right (by omega : ¬ (r + 1 ≤ r)), ite_eq_left rfl]; simp [f1DropOne]
      · rw [ite_eq_right hd, ite_eq_right hd]
    · unfold B f4NegUnitInvZ f1ZOne f1OfDrop
      by_cases hd : d ≤ 0
      · rw [ite_eq_left hd, ite_eq_left hd]
        cases hr : (0 - d).toNat with
        | zero => simp [f4NegUnitInvDrop, f4NegUnitInvPrefix, f1DropOne]
        | succ r =>
          unfold f4NegUnitInvDrop; conv_lhs => unfold f4NegUnitInvPrefix
          dsimp only; rw [ite_eq_right (by omega : ¬ (r + 1 ≤ r)), ite_eq_left rfl]; simp [f1DropOne]
      · rw [ite_eq_right hd, ite_eq_right hd]
  have hODE : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ d : ℤ, d ≤ 0 → ∀ q ∈ U,
      HasDerivAt (fun τ => C τ μ d q.1 q.2) (f1ZProd (-1) 0 (R t μ) (C t μ) d q.1 q.2) t ∧
      HasDerivAt (fun τ => B τ μ d q.1 q.2) (-(f1ZProd 0 (-1) (B t μ) (R t μ) d q.1 q.2)) t := by
    intro t ht μ hμ d hd q hq
    set r := (0 - d).toNat
    have hEqC : (fun τ => C τ μ d q.1 q.2) = fun τ => f4NegUnitDrop (fun σ => Rd σ μ) τ r q.1 q.2 := by
      ext τ; unfold C f4NegUnitZ f1OfDrop; rw [ite_eq_left hd]
    have hEqB : (fun τ => B τ μ d q.1 q.2) = fun τ => f4NegUnitInvDrop (fun σ => Rd σ μ) τ r q.1 q.2 := by
      ext τ; unfold B f4NegUnitInvZ f1OfDrop; rw [ite_eq_left hd]
    rw [hEqC, hEqB]
    have hd_both := (hDrop_ana_der r).2.2.2 t ht μ hμ q hq
    have hC_rhs : (if r = 0 then 0 else f1DropProd (Rd t μ) (f4NegUnitDrop (fun σ => Rd σ μ) t) (r - 1) q.1 q.2) =
        f1ZProd (-1) 0 (R t μ) (C t μ) d q.1 q.2 := by
      unfold f1ZProd f1OfDrop
      cases hr : r with
      | zero => rw [ite_eq_left rfl, ite_eq_right (by omega : ¬ (d ≤ -1 + 0))]
      | succ r' =>
        rw [ite_eq_right (Nat.succ_ne_zero r'), ite_eq_left (by omega : d ≤ -1 + 0),
          Nat.add_sub_cancel, show (-1 + 0 - d).toNat = r' by omega]
        unfold f1DropProd f1MultiSum
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
        dsimp only
        have hY : f1IterY ![a0, a1, r' - a - b - a0 - a1] (f1Piece (f4NegUnitDrop (fun σ => Rd σ μ) t) b) q =
            f1IterY ![a0, a1, r' - a - b - a0 - a1] (f1Piece (f1ToDrop 0 (C t μ)) b) q :=
          s4IterY_congr _ hU (fun w _ => by
            unfold f1Piece f1ToDrop C f4NegUnitZ f1OfDrop
            rw [ite_eq_left (by omega : 0 - (b : ℤ) ≤ 0), show (0 - (0 - (b : ℤ))).toNat = b by omega]) hq
        rw [hY]
    have hB_rhs : (if r = 0 then 0 else -(f1DropProd (f4NegUnitInvDrop (fun σ => Rd σ μ) t) (Rd t μ) (r - 1) q.1 q.2)) =
        -(f1ZProd 0 (-1) (B t μ) (R t μ) d q.1 q.2) := by
      unfold f1ZProd f1OfDrop
      cases hr : r with
      | zero => rw [ite_eq_left rfl, ite_eq_right (by omega : ¬ (d ≤ 0 + -1)), neg_zero]
      | succ r' =>
        rw [ite_eq_right (Nat.succ_ne_zero r'), ite_eq_left (by omega : d ≤ 0 + -1),
          Nat.add_sub_cancel, show (0 + -1 - d).toNat = r' by omega]
        apply congrArg Neg.neg; unfold f1DropProd f1MultiSum
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
        dsimp only
        have hP : f1IterP ![a0, a1, r' - a - b - a0 - a1] (f1Piece (f4NegUnitInvDrop (fun σ => Rd σ μ) t) a) q =
            f1IterP ![a0, a1, r' - a - b - a0 - a1] (f1Piece (f1ToDrop 0 (B t μ)) a) q :=
          s4IterP_congr _ hU (fun w _ => by
            unfold f1Piece f1ToDrop B f4NegUnitInvZ f1OfDrop
            rw [ite_eq_left (by omega : 0 - (a : ℤ) ≤ 0), show (0 - (0 - (a : ℤ))).toNat = a by omega]) hq
        rw [hP]
    rw [hC_rhs] at hd_both; rw [hB_rhs] at hd_both; exact hd_both
  -- Step 4: Drop-recursive uniqueness for `C' = R C'` and symmetrically for `B' = -B' R`:
  have hUniqC : ∀ μ ∈ Ω_μ, ∀ C' : ℂ → F1ZSym,
      f4FamilyIsFormalAnalytic 0 D_t U C' → f1ZEqOn U (C' 0) f1ZOne →
      (∀ t ∈ D_t, ∀ d : ℤ, d ≤ 0 → ∀ q ∈ U,
        HasDerivAt (fun τ => C' τ d q.1 q.2) (f1ZProd (-1) 0 (R t μ) (C' t) d q.1 q.2) t) →
      ∀ t ∈ D_t, f1ZEqOn U (C' t) (C t μ) := by
    intro μ hμ C' hC'f hC'0 hC'ode
    have hdrop : ∀ r : ℕ, ∀ t ∈ D_t, ∀ q ∈ U, C' t (0 - (r : ℤ)) q.1 q.2 = C t μ (0 - (r : ℤ)) q.1 q.2 := by
      intro r; induction r using Nat.strong_induction_on with
      | h r ih =>
        intro t ht q hq
        have hd0 : ∀ τ ∈ D_t, HasDerivAt (fun σ => C' σ (0 - (r : ℤ)) q.1 q.2 - C σ μ (0 - (r : ℤ)) q.1 q.2) 0 τ := by
          intro τ hτ
          have h1 := hC'ode τ hτ (0 - (r : ℤ)) (by omega) q hq
          have h2 := (hODE τ hτ μ hμ (0 - (r : ℤ)) (by omega) q hq).1
          have heq : f1ZProd (-1) 0 (R τ μ) (C' τ) (0 - (r : ℤ)) q.1 q.2 =
              f1ZProd (-1) 0 (R τ μ) (C τ μ) (0 - (r : ℤ)) q.1 q.2 := by
            unfold f1ZProd f1OfDrop
            cases r with
            | zero => rw [ite_eq_right (by omega), ite_eq_right (by omega)]
            | succ r =>
              simp only [show 0 - ((r + 1 : ℕ) : ℤ) ≤ -1 + 0 by omega, ↓reduceIte,
                show (-1 + 0 - (0 - ((r + 1 : ℕ) : ℤ))).toNat = r by omega]
              unfold f1DropProd f1MultiSum
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb =>
                Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
              dsimp only
              have hblt : b < r + 1 := by have := Finset.mem_range.mp hb; omega
              have hY : f1IterY ![a0, a1, r - a - b - a0 - a1] (f1Piece (f1ToDrop 0 (C' τ)) b) q =
                  f1IterY ![a0, a1, r - a - b - a0 - a1] (f1Piece (f1ToDrop 0 (C τ μ)) b) q :=
                s4IterY_congr _ hU (fun w hw => ih b hblt τ hτ w hw) hq
              rw [hY]
          have hsub := h1.sub h2; rwa [heq, sub_self] at hsub
        have hc := s4Star_const_of_hasDerivAt_zero hDt hd0 t ht
        have h0 : C' 0 (0 - (r : ℤ)) q.1 q.2 - C 0 μ (0 - (r : ℤ)) q.1 q.2 = 0 := by
          rw [hC'0 (0 - (r : ℤ)) q hq, (hInit μ hμ).1 (0 - (r : ℤ)) q hq, sub_self]
        exact sub_eq_zero.mp (hc.trans h0)
    intro t ht d q hq
    by_cases hd : d ≤ 0
    · rw [show d = 0 - ((0 - d).toNat : ℤ) by omega]; exact hdrop (0 - d).toNat t ht q hq
    · have hC0 : C t μ d q.1 q.2 = 0 := hC_ana.1.2.2.2.1 (t, μ) ⟨ht, hμ⟩ d (by omega) q hq
      rw [hC'f.2.2.2.1 t ht d (by omega) q hq, hC0]
  have hUniqB : ∀ μ ∈ Ω_μ, ∀ B' : ℂ → F1ZSym,
      f4FamilyIsFormalAnalytic 0 D_t U B' → f1ZEqOn U (B' 0) f1ZOne →
      (∀ t ∈ D_t, ∀ d : ℤ, d ≤ 0 → ∀ q ∈ U,
        HasDerivAt (fun τ => B' τ d q.1 q.2) (-(f1ZProd 0 (-1) (B' t) (R t μ) d q.1 q.2)) t) →
      ∀ t ∈ D_t, f1ZEqOn U (B' t) (B t μ) := by
    intro μ hμ B' hB'f hB'0 hB'ode
    have hdrop : ∀ r : ℕ, ∀ t ∈ D_t, ∀ q ∈ U, B' t (0 - (r : ℤ)) q.1 q.2 = B t μ (0 - (r : ℤ)) q.1 q.2 := by
      intro r; induction r using Nat.strong_induction_on with
      | h r ih =>
        intro t ht q hq
        have hd0 : ∀ τ ∈ D_t, HasDerivAt (fun σ => B' σ (0 - (r : ℤ)) q.1 q.2 - B σ μ (0 - (r : ℤ)) q.1 q.2) 0 τ := by
          intro τ hτ
          have h1 := hB'ode τ hτ (0 - (r : ℤ)) (by omega) q hq
          have h2 := (hODE τ hτ μ hμ (0 - (r : ℤ)) (by omega) q hq).2
          have heq : -(f1ZProd 0 (-1) (B' τ) (R τ μ) (0 - (r : ℤ)) q.1 q.2) =
              -(f1ZProd 0 (-1) (B τ μ) (R τ μ) (0 - (r : ℤ)) q.1 q.2) := by
            apply congrArg Neg.neg; unfold f1ZProd f1OfDrop
            cases r with
            | zero => rw [ite_eq_right (by omega), ite_eq_right (by omega)]
            | succ r =>
              simp only [show 0 - ((r + 1 : ℕ) : ℤ) ≤ 0 + -1 by omega, ↓reduceIte,
                show (0 + -1 - (0 - ((r + 1 : ℕ) : ℤ))).toNat = r by omega]
              unfold f1DropProd f1MultiSum
              refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b _ =>
                Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
              dsimp only
              have halt : a < r + 1 := by have := Finset.mem_range.mp ha; omega
              have hP : f1IterP ![a0, a1, r - a - b - a0 - a1] (f1Piece (f1ToDrop 0 (B' τ)) a) q =
                  f1IterP ![a0, a1, r - a - b - a0 - a1] (f1Piece (f1ToDrop 0 (B τ μ)) a) q :=
                s4IterP_congr _ hU (fun w hw => ih a halt τ hτ w hw) hq
              rw [hP]
          have hsub := h1.sub h2; rwa [heq, sub_self] at hsub
        have hc := s4Star_const_of_hasDerivAt_zero hDt hd0 t ht
        have h0 : B' 0 (0 - (r : ℤ)) q.1 q.2 - B 0 μ (0 - (r : ℤ)) q.1 q.2 = 0 := by
          rw [hB'0 (0 - (r : ℤ)) q hq, (hInit μ hμ).2 (0 - (r : ℤ)) q hq, sub_self]
        exact sub_eq_zero.mp (hc.trans h0)
    intro t ht d q hq
    by_cases hd : d ≤ 0
    · rw [show d = 0 - ((0 - d).toNat : ℤ) by omega]; exact hdrop (0 - d).toNat t ht q hq
    · have hB0 : B t μ d q.1 q.2 = 0 := hB_ana.1.2.2.2.1 (t, μ) ⟨ht, hμ⟩ d (by omega) q hq
      rw [hB'f.2.2.2.1 t ht d (by omega) q hq, hB0]
  -- Helper: pointwise `f1DropIsAnalytic` for `R t μ`, `C t μ`, `B t μ`:
  have hDropAna_pt : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ,
      f1DropIsAnalytic (-1) U (f1ToDrop (-1) (R t μ)) ∧
      f1DropIsAnalytic 0 U (f1ToDrop 0 (C t μ)) ∧
      f1DropIsAnalytic 0 U (f1ToDrop 0 (B t μ)) := by
    intro t ht μ hμ
    have hpt : ∀ (m0 : ℤ) (F : ℂ × E → F1ZSym), f4FamilyIsAnalytic m0 (D_t ×ˢ Ω_μ) U F →
        f1DropIsAnalytic m0 U (f1ToDrop m0 (F (t, μ))) := by
      intro m0 F hF
      refine ⟨hU, hUc, fun r => ⟨fun w hw => ((hF.1.2.2.2.2 r).1 ((t, μ), w) ⟨⟨ht, hμ⟩, hw⟩).comp
          (f := fun u : F1PhasePt => ((t, μ), u)) (analyticAt_const.prod analyticAt_id),
        (hF.1.2.2.2.2 r).2 (t, μ) ⟨ht, hμ⟩⟩, fun K hK hKU => ?_⟩
      obtain ⟨M0, A0, hG⟩ := hF.2 {(t, μ)} K isCompact_singleton (Set.singleton_subset_iff.mpr ⟨ht, hμ⟩) hK hKU
      exact ⟨M0, A0, hG.2.2 (t, μ) rfl⟩
    exact ⟨hpt (-1) (fun x => R x.1 x.2) hR, hpt 0 (fun x => C x.1 x.2) hC_ana, hpt 0 (fun x => B x.1 x.2) hB_ana⟩
  have hInv := s4Clause7b_inv hF1 E D_t Ω_μ U R hDt hU hUc hC_ana hB_ana hInit hODE hDropAna_pt
  -- Step 6: Unitarity under `R^* = -R`: `C^*` solves `B' = -B R`, `B(0) = 1`, hence `C^* = B`:
  have hUnit : ∀ μ ∈ Ω_μ,
      (∀ t ∈ D_t, f1ZEqOn U (f1ZAdjoint (-1) (R t μ)) (f1ZSmul (-1) (R t μ))) →
      ∀ t ∈ D_t,
        f1ZEqOn U (f1ZAdjoint 0 (C t μ)) (B t μ) ∧
        f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 (C t μ)) (C t μ)) f1ZOne ∧
        f1ZEqOn U (f1ZProd 0 0 (C t μ) (f1ZAdjoint 0 (C t μ))) f1ZOne := by
    intro μ hμ hRskew
    have hC_slice : ∀ r, AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => f1ToDrop 0 (C x.1 μ) r x.2.1 x.2.2) (D_t ×ˢ U) :=
      fun r x hx => ((hC_ana.1.2.2.2.2 r).1 ((x.1, μ), x.2) ⟨⟨hx.1, hμ⟩, hx.2⟩).comp
        (f := fun y : ℂ × F1PhasePt => ((y.1, μ), y.2))
        (((ContinuousLinearMap.fst ℂ ℂ F1PhasePt).analyticAt x |>.prod analyticAt_const).prod
          ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).analyticAt x))
    let Lneg : ℂ × F1PhasePt →L[ℂ] ℂ × F1PhasePt :=
      (ContinuousLinearMap.fst ℂ ℂ F1PhasePt).prod
        (((ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod (-(ContinuousLinearMap.snd ℂ F1Coord F1Coord))).comp
          (ContinuousLinearMap.snd ℂ ℂ F1PhasePt))
    have hCneg_slice : ∀ r, AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => f1NegMom (f1Piece (f1ToDrop 0 (C x.1 μ)) r) x.2) (D_t ×ˢ U) :=
      fun r x hx => (hC_slice r (Lneg x) ⟨hx.1, by simpa [Lneg] using hUc x.2 hx.2 (-1) (by norm_num)⟩).comp (Lneg.analyticAt x)
    have hCadj_formal : f4FamilyIsFormalAnalytic 0 D_t U (fun t => f1ZAdjoint 0 (C t μ)) := by
      refine ⟨hDt.1, hU, hUc, fun _ _ d hd _ _ => by dsimp only; unfold f1ZAdjoint f1OfDrop; rw [ite_eq_right (by omega)], fun r => ?_⟩
      have hEq : (fun x : ℂ × F1PhasePt => f1ZAdjoint 0 (C x.1 μ) (0 - (r : ℤ)) x.2.1 x.2.2) =
          fun x => f1DropAdjoint (f1ToDrop 0 (C x.1 μ)) r x.2.1 x.2.2 := by
        ext x; unfold f1ZAdjoint f1OfDrop
        rw [ite_eq_left (by omega : 0 - (r : ℤ) ≤ 0), show (0 - (0 - (r : ℤ))).toNat = r by omega]
      rw [hEq]; refine ⟨?_, fun t ht q hq c hc => ?_⟩
      · intro x hx; unfold f1DropAdjoint f1MultiSum
        refine Finset.analyticAt_fun_sum _ fun a _ => Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ => ?_
        exact analyticAt_const.mul (s4JointIterYP_analyticOnNhd _ _ hDt.1 hU (hCneg_slice a) x hx)
      · change f1ZAdjoint 0 (C t μ) (0 - (r : ℤ)) q.1 (c • q.2) = c ^ (0 - (r : ℤ)) * f1ZAdjoint 0 (C t μ) (0 - (r : ℤ)) q.1 q.2
        unfold f1ZAdjoint f1OfDrop
        simp only [show (0 : ℤ) - (r : ℤ) ≤ 0 by omega, ↓reduceIte, show (0 - (0 - (r : ℤ))).toNat = r by omega]
        exact ((hF1_2 U 0 0 (f1ToDrop 0 (C t μ)) (f1ToDrop 0 (C t μ))
          (hDropAna_pt t ht μ hμ).2.1 (hDropAna_pt t ht μ hμ).2.1).1.2.2.1 r).2 q hq c hc
    have hCadj0 : f1ZEqOn U (f1ZAdjoint 0 (C 0 μ)) f1ZOne := by
      have hC0eq : f1ZEqOn U (C 0 μ) f1ZOne := (hInit μ hμ).1
      have hAdjC := hF1.2.2.2.2.2.2.2.2.2.2.2.2.1 U hU hUc 0 (C 0 μ) f1ZOne hC0eq
      have hOneAdj := hF1.2.2.2.2.2.2.2.2.2.1.2.2.2.2
      intro d q hq
      rw [hAdjC d q hq]
      unfold f1ZAdjoint f1OfDrop
      by_cases hd : d ≤ 0
      · rw [ite_eq_left hd]
        have hEq1 : ∀ a, Set.EqOn (f1Piece (f1ToDrop 0 f1ZOne) a) (f1Piece f1DropOne a) U := fun a w _ => by
          unfold f1Piece f1ToDrop f1ZOne f1OfDrop
          rw [ite_eq_left (by omega : 0 - (a : ℤ) ≤ 0), show (0 - (0 - (a : ℤ))).toNat = a by omega]
        have hEqA : f1DropAdjoint (f1ToDrop 0 f1ZOne) (0 - d).toNat q.1 q.2 = f1DropAdjoint f1DropOne (0 - d).toNat q.1 q.2 := by
          unfold f1DropAdjoint f1MultiSum
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
          dsimp only
          have hYP : f1IterP ![a0, a1, (0 - d).toNat - a - a0 - a1] (f1IterY ![a0, a1, (0 - d).toNat - a - a0 - a1] (f1NegMom (f1Piece (f1ToDrop 0 f1ZOne) a))) q =
              f1IterP ![a0, a1, (0 - d).toNat - a - a0 - a1] (f1IterY ![a0, a1, (0 - d).toNat - a - a0 - a1] (f1NegMom (f1Piece f1DropOne a))) q :=
            s4IterYP_congr _ _ hU (fun u hu => hEq1 a (by simpa using hUc u hu (-1) (by norm_num))) hq
          rw [hYP]
        rw [hEqA, hOneAdj (0 - d).toNat q]
        unfold f1ZOne f1OfDrop; rw [ite_eq_left hd]
      · rw [ite_eq_right hd]; unfold f1ZOne f1OfDrop; rw [ite_eq_right hd]
    have hCadj_ode : ∀ t ∈ D_t, ∀ d : ℤ, d ≤ 0 → ∀ q ∈ U,
        HasDerivAt (fun τ => f1ZAdjoint 0 (C τ μ) d q.1 q.2) (-(f1ZProd 0 (-1) (f1ZAdjoint 0 (C t μ)) (R t μ) d q.1 q.2)) t := by
      intro t ht d hd q hq
      set k := (0 - d).toNat
      have hEq : (fun τ => f1ZAdjoint 0 (C τ μ) d q.1 q.2) = fun τ => f1DropAdjoint (f1ToDrop 0 (C τ μ)) k q.1 q.2 := by
        ext τ; unfold f1ZAdjoint f1OfDrop; rw [ite_eq_left hd]
      rw [hEq]
      have hder_neg : ∀ a, ∀ w ∈ U, HasDerivAt (fun τ => f1NegMom (f1Piece (f1ToDrop 0 (C τ μ)) a) w)
          (if a = 0 then 0 else f1NegMom (f1Piece (f1DropProd (Rd t μ) (f1ToDrop 0 (C t μ))) (a - 1)) w) t := by
        intro a w hw
        have hwn : (w.1, -w.2) ∈ U := by simpa using hUc w hw (-1) (by norm_num)
        have h1 := (hODE t ht μ hμ (0 - (a : ℤ)) (by omega) (w.1, -w.2) hwn).1
        cases a with
        | zero => unfold f1ZProd f1OfDrop at h1; rw [ite_eq_right (by omega)] at h1; simpa [f1NegMom, f1Piece, f1ToDrop] using h1
        | succ a =>
          unfold f1ZProd f1OfDrop at h1
          rw [ite_eq_left (by omega : 0 - ((a + 1 : ℕ) : ℤ) ≤ -1 + 0),
            show (-1 + 0 - (0 - ((a + 1 : ℕ) : ℤ))).toNat = a by omega] at h1
          simpa [f1NegMom, f1Piece, f1ToDrop, Nat.succ_ne_zero] using h1
      have hd_adj : HasDerivAt (fun τ => f1DropAdjoint (f1ToDrop 0 (C τ μ)) k q.1 q.2)
          (∑ a ∈ Finset.range (k + 1), f1MultiSum (k - a) fun α => ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (f1IterY α (fun w => if a = 0 then 0 else f1NegMom (f1Piece (f1DropProd (Rd t μ) (f1ToDrop 0 (C t μ))) (a - 1)) w)) q) t := by
        unfold f1DropAdjoint f1MultiSum
        refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun a0 _ => HasDerivAt.fun_sum fun a1 _ => ?_
        exact (s4IterYP_hasDerivAt_param _ _ (hDt.1.prod hU) (hCneg_slice a) hU (fun w hw => ⟨ht, hw⟩) (hder_neg a) hq).const_mul _
      have hRHS_eq : (∑ a ∈ Finset.range (k + 1), f1MultiSum (k - a) fun α => ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (f1IterY α (fun w => if a = 0 then 0 else f1NegMom (f1Piece (f1DropProd (Rd t μ) (f1ToDrop 0 (C t μ))) (a - 1)) w)) q) =
          -(f1ZProd 0 (-1) (f1ZAdjoint 0 (C t μ)) (R t μ) d q.1 q.2) := by
        unfold f1ZProd f1OfDrop
        cases hk : k with
        | zero =>
          rw [ite_eq_right (by omega : ¬ (d ≤ 0 + -1)), neg_zero]
          simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY]
        | succ k' =>
          rw [ite_eq_left (by omega : d ≤ 0 + -1), show (0 + -1 - d).toNat = k' by omega, Finset.sum_range_succ']
          have h0 : f1MultiSum (k' + 1 - 0) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
              f1IterP α (f1IterY α fun w => if (0 : ℕ) = 0 then 0 else f1NegMom (f1Piece (f1DropProd (Rd t μ) (f1ToDrop 0 (C t μ))) (0 - 1)) w) q) = 0 := by
            simp only [↓reduceIte]; unfold f1MultiSum; refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
            dsimp only
            have hz : f1IterP ![a0, a1, k' + 1 - 0 - a0 - a1] (f1IterY ![a0, a1, k' + 1 - 0 - a0 - a1] (fun _ => (0 : ℂ))) q = 0 :=
              s4IterYP_zero _ _ hU q hq
            rw [hz, mul_zero]
          rw [h0, add_zero]
          have hAdj_prod : (∑ a ∈ Finset.range (k' + 1), f1MultiSum (k' + 1 - (a + 1)) fun α => ((f1MultiFact α : ℂ))⁻¹ *
                f1IterP α (f1IterY α (fun w => if a + 1 = 0 then 0 else f1NegMom (f1Piece (f1DropProd (Rd t μ) (f1ToDrop 0 (C t μ))) (a + 1 - 1)) w)) q) =
              f1DropAdjoint (f1DropProd (Rd t μ) (f1ToDrop 0 (C t μ))) k' q.1 q.2 := by
            unfold f1DropAdjoint; refine Finset.sum_congr rfl fun a _ => ?_
            rw [show k' + 1 - (a + 1) = k' - a by omega]
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [hAdj_prod, (hF1_2 U (-1) 0 (Rd t μ) (f1ToDrop 0 (C t μ)) (hDropAna_pt t ht μ hμ).1 (hDropAna_pt t ht μ hμ).2.1).2.2.2.1 k' q hq]
          have hEqR : ∀ b, Set.EqOn (f1Piece (f1DropAdjoint (Rd t μ)) b) (fun w => (-1 : ℂ) * f1Piece (Rd t μ) b w) U := by
            intro b w hw
            have hsk := hRskew t ht (-1 - (b : ℤ)) w hw
            unfold f1ZAdjoint f1OfDrop f1ZSmul at hsk
            rw [ite_eq_left (by omega : -1 - (b : ℤ) ≤ -1), show (-1 - (-1 - (b : ℤ))).toNat = b by omega] at hsk
            simpa [f1Piece, Rd, f1ToDrop] using hsk
          have hEqC : ∀ a, Set.EqOn (f1Piece (f1DropAdjoint (f1ToDrop 0 (C t μ))) a) (f1Piece (f1ToDrop 0 (f1ZAdjoint 0 (C t μ))) a) U :=
            fun a w _ => by
              unfold f1Piece f1ToDrop f1ZAdjoint f1OfDrop
              rw [ite_eq_left (by omega : 0 - (a : ℤ) ≤ 0), show (0 - (0 - (a : ℤ))).toNat = a by omega]; rfl
          unfold f1DropProd f1MultiSum
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a0 _ => ?_
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a1 _ => ?_
          dsimp only
          rw [s4IterP_congr _ hU (hEqC a) hq, s4IterY_congr _ hU (hEqR b) hq,
              s4IterY_smul _ (-1) hU (hRd_hom t ht μ hμ b).1 q hq]; ring
      rwa [hRHS_eq] at hd_adj
    have hEqB := hUniqB μ hμ (fun t => f1ZAdjoint 0 (C t μ)) hCadj_formal hCadj0 hCadj_ode
    intro t ht
    have hCongr := hF1.2.2.2.2.2.2.2.2.2.2.2.1
    refine ⟨hEqB t ht, ?_, ?_⟩
    · intro d q hq
      rw [hCongr U hU 0 0 _ _ _ _ (hEqB t ht) (fun _ _ _ => rfl) d q hq]
      exact (hInv t ht μ hμ).2.2.1 d q hq
    · intro d q hq
      rw [hCongr U hU 0 0 _ _ _ _ (fun _ _ _ => rfl) (hEqB t ht) d q hq]
      exact (hInv t ht μ hμ).2.2.2 d q hq
  exact ⟨hC_ana, hB_ana, hInv, hInit, hODE, hUniqC, hUnit⟩

/-- Clause (7c): Concrete nontrivial witness for Lemma F.5. -/
private theorem s4Clause7c :
    ∃ (D_t : Set ℂ) (Ω_μ : Set ℂ) (U : Set F1PhasePt) (R : ℂ → ℂ → F1ZSym),
      f4IsStarTimeDom D_t ∧
      f4FamilyIsAnalytic (-1) (D_t ×ˢ Ω_μ) U (fun x : ℂ × ℂ => R x.1 x.2) ∧
      (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, f1ZEqOn U (f1ZAdjoint (-1) (R t μ)) (f1ZSmul (-1) (R t μ))) ∧
      (1 : ℂ) ∈ D_t ∧ (1 : ℂ) ∈ Ω_μ ∧
      ∃ q ∈ U, f4NegUnitZ (fun τ => R τ 1) 1 (-1) q.1 q.2 ≠ 0 := by
  let D_t : Set ℂ := Metric.ball (0 : ℂ) 2
  let Ω_μ : Set ℂ := Metric.ball (0 : ℂ) 2
  let U : Set F1PhasePt := f1ConicSector
  let R : ℂ → ℂ → F1ZSym := fun _ μ => f1OfDrop (-1) (f1DropQ0 fun q => μ / q.2 0)
  have hUopen : IsOpen U := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hUconic : f1IsConic U := fun q hq c hc => by
    simp only [U, f1ConicSector, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul]; exact mul_ne_zero hc hq
  have hDt_star : f4IsStarTimeDom D_t := by
    refine ⟨Metric.isOpen_ball, Metric.mem_ball_self (by norm_num), fun t ht σ hσ => ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at ht ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.1]
    calc σ * ‖t‖ ≤ 1 * ‖t‖ := mul_le_mul_of_nonneg_right hσ.2 (norm_nonneg _)
      _ = ‖t‖ := one_mul _
      _ < 2 := ht
  have h1mem : (1 : ℂ) ∈ D_t := by simp [D_t]
  have hR_ana : f4FamilyIsAnalytic (-1) (D_t ×ˢ Ω_μ) U (fun x : ℂ × ℂ => R x.1 x.2) := by
    refine ⟨⟨Metric.isOpen_ball.prod Metric.isOpen_ball, hUopen, hUconic,
      fun _ _ d hd _ _ => by dsimp only; unfold R f1OfDrop; rw [ite_eq_right (by omega)], fun r => ?_⟩,
      fun S K hS _ hK hKU => ?_⟩
    · have hEq : (fun x : (ℂ × ℂ) × F1PhasePt => R x.1.1 x.1.2 (-1 - (r : ℤ)) x.2.1 x.2.2) =
          fun x => if r = 0 then x.1.2 / x.2.2 0 else 0 := by
        ext x; unfold R f1OfDrop f1DropQ0
        rw [ite_eq_left (by omega : -1 - (r : ℤ) ≤ -1), show (-1 - (-1 - (r : ℤ))).toNat = r by omega]
      rw [hEq]; refine ⟨?_, ?_⟩
      · cases r with
        | zero =>
          intro x hx; simp only [↓reduceIte]
          exact (((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) F1PhasePt)).analyticAt x).div
            ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).comp
              (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).comp (ContinuousLinearMap.snd ℂ (ℂ × ℂ) F1PhasePt)).analyticAt x) hx.2
        | succ r => intro _ _; simp only [Nat.succ_ne_zero, ↓reduceIte]; exact analyticAt_const
      · intro x _ q hq c hc
        change R x.1 x.2 (-1 - (r : ℤ)) q.1 (c • q.2) = c ^ (-1 - (r : ℤ)) * R x.1 x.2 (-1 - (r : ℤ)) q.1 q.2
        unfold R f1OfDrop f1DropQ0
        simp only [show (-1 : ℤ) - (r : ℤ) ≤ -1 by omega, ↓reduceIte, show (-1 - (-1 - (r : ℤ))).toNat = r by omega]
        cases r with
        | zero => simp [Pi.smul_apply, smul_eq_mul]; ring
        | succ r => simp
    · by_cases hne : (S ×ˢ K).Nonempty
      · have hcont : ContinuousOn (fun x : (ℂ × ℂ) × F1PhasePt => ‖x.1.2 / x.2.2 0‖) (S ×ˢ K) :=
          ((continuous_snd.comp continuous_fst).continuousOn.div
            (((continuous_apply 0).comp continuous_snd).comp continuous_snd).continuousOn fun x hx => hKU hx.2).norm
        obtain ⟨x0, _, hx0⟩ := (hS.prod hK).exists_isMaxOn hne hcont
        refine ⟨‖x0.1.2 / x0.2.2 0‖, 1, norm_nonneg _, one_pos,
          fun x hx => ⟨norm_nonneg _, one_pos, fun r q hq => ?_⟩⟩
        dsimp only; unfold f1ToDrop R f1OfDrop f1DropQ0
        rw [ite_eq_left (by omega : -1 - (r : ℤ) ≤ -1), show (-1 - (-1 - (r : ℤ))).toNat = r by omega]
        cases r with
        | zero => simp only [↓reduceIte, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one]; exact hx0 (Set.mk_mem_prod hx hq)
        | succ r => simp only [Nat.succ_ne_zero, ↓reduceIte, norm_zero]; positivity
      · refine ⟨0, 1, le_rfl, one_pos, fun x hx => ⟨le_rfl, one_pos, fun _ q hq => absurd ⟨(x, q), hx, hq⟩ hne⟩⟩
  have hRskew : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, f1ZEqOn U (f1ZAdjoint (-1) (R t μ)) (f1ZSmul (-1) (R t μ)) := by
    intro t _ μ _ d q hq
    have hY0 : ∀ (f : F1Coord → ℂ) (α : Fin 3 → ℕ), 1 ≤ f4MultiLen α →
        Set.EqOn (f1IterY α (fun z : F1PhasePt => f z.2)) (fun _ => 0) U := by
      intro f α hpos w _
      have hDY0 : ∀ (i : Fin 3) (g : F1Coord → ℂ) (z : F1PhasePt), f1DY i (fun u => g u.2) z = 0 := by
        intro i g z
        by_cases hd : DifferentiableAt ℂ (fun u : F1PhasePt => g u.2) z
        · have hL : HasDerivAt (fun τ : ℂ => z + τ • s4DirY i) (s4DirY i) 0 := by
            simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (s4DirY i)).const_add z
          have hz0 : z + (0 : ℂ) • s4DirY i = z := by simp
          have hc := (hz0.symm ▸ hd.hasFDerivAt).comp_hasDerivAt 0 hL
          rw [hz0] at hc
          have hconst : (fun τ : ℂ => g (z + τ • s4DirY i).2) = fun _ => g z.2 := by ext τ; simp [s4DirY]
          change HasDerivAt (fun τ : ℂ => g (z + τ • s4DirY i).2) (f1DY i (fun u => g u.2) z) 0 at hc
          rw [hconst] at hc; exact hc.unique (hasDerivAt_const 0 (g z.2))
        · unfold f1DY; rw [fderiv_zero_of_not_differentiableAt hd]; rfl
      have hiter : ∀ (i : Fin 3) (n : ℕ) (g : F1Coord → ℂ), 1 ≤ n → (f1DY i)^[n] (fun u : F1PhasePt => g u.2) = fun _ => 0 := by
        intro i n g hn; obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        ext z; rw [Function.iterate_succ_apply]
        have h1 : f1DY i (fun v : F1PhasePt => g v.2) = fun _ => 0 := funext fun v => hDY0 i g v
        rw [h1]; exact s4DirD_iter_zero _ u isOpen_univ z trivial
      unfold f1IterY
      by_cases h0 : 1 ≤ α 0
      · rw [hiter 0 (α 0) f h0]
        have h1 : (f1DY 1)^[α 1] (fun _ => (0 : ℂ)) = fun _ => 0 := funext fun z => s4DirD_iter_zero _ _ isOpen_univ z trivial
        rw [h1]; exact s4DirD_iter_zero _ _ isOpen_univ w trivial
      · rw [show α 0 = 0 by omega, Function.iterate_zero_apply]
        by_cases h1 : 1 ≤ α 1
        · rw [hiter 1 (α 1) f h1]; exact s4DirD_iter_zero _ _ isOpen_univ w trivial
        · rw [show α 1 = 0 by omega, Function.iterate_zero_apply]
          have h2 : 1 ≤ α 2 := by unfold f4MultiLen at hpos; omega
          rw [hiter 2 (α 2) f h2]
    unfold f1ZAdjoint f1ZSmul R f1OfDrop
    by_cases hd : d ≤ -1
    · rw [ite_eq_left hd, ite_eq_left hd]
      set k := (-1 - d).toNat
      unfold f1DropAdjoint
      rw [Finset.sum_eq_single k]
      · simp only [Nat.sub_self, f1MultiSum, zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
          f1MultiFact, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.factorial_zero,
          mul_one, Nat.cast_one, inv_one, one_mul, f1IterP, f1IterY, Function.iterate_zero_apply,
          f1NegMom, f1Piece, f1ToDrop, f1DropQ0]
        rw [ite_eq_left (by omega : -1 - (k : ℤ) ≤ -1), show (-1 - (-1 - (k : ℤ))).toNat = k by omega]
        cases k with
        | zero => simp [div_neg]
        | succ k => simp
      · intro r hr hne
        have hpos : 1 ≤ k - r := by have := Finset.mem_range.mp hr; omega
        unfold f1MultiSum; refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
        set α := ![a0, a1, k - r - a0 - a1]
        have hlen : 1 ≤ f4MultiLen α := by
          have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1
          simp only [f4MultiLen, α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
        have hEqf : f1NegMom (f1Piece (f1ToDrop (-1) (fun d y p => if d ≤ -1 then f1DropQ0 (fun q => μ / q.2 0) (-1 - d).toNat y p else 0)) r) =
            fun z : F1PhasePt => (if r = 0 then μ / (-z.2) 0 else 0) := by
          ext z; unfold f1NegMom f1Piece f1ToDrop f1DropQ0; dsimp only
          rw [ite_eq_left (by omega : -1 - (r : ℤ) ≤ -1), show (-1 - (-1 - (r : ℤ))).toNat = r by omega]
        have hYzero : Set.EqOn (f1IterY α (fun z : F1PhasePt => if r = 0 then μ / (-z.2) 0 else 0)) (fun _ => 0) U :=
          hY0 (fun p => if r = 0 then μ / (-p) 0 else 0) α hlen
        dsimp only
        rw [hEqf, show (q.1, q.2) = q from rfl, s4IterP_congr α hUopen hYzero hq,
            show f1IterP α (fun _ => 0) q = 0 from s4IterYP_zero 0 α hUopen q hq, mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h
    · rw [ite_eq_right hd, ite_eq_right hd, mul_zero]
  let q0 : F1PhasePt := (0, ![1, 0, 0])
  have hq0 : q0 ∈ U := by simp [U, f1ConicSector, q0]
  refine ⟨D_t, Ω_μ, U, R, hDt_star, hR_ana, hRskew, h1mem, h1mem, q0, hq0, ?_⟩
  have hval : f4NegUnitZ (fun τ => R τ 1) 1 (-1) q0.1 q0.2 = 1 := by
    unfold f4NegUnitZ f1OfDrop f4NegUnitDrop
    rw [ite_eq_left (by omega : (-1 : ℤ) ≤ 0), show (0 - (-1 : ℤ)).toNat = 1 by omega]
    conv_lhs => unfold f4NegUnitPrefix
    dsimp only; rw [ite_eq_right (by omega : ¬ (1 ≤ 0)), ite_eq_left rfl]
    have hint : (∫ s in (0 : ℝ)..1, (1 : ℂ) * f1DropProd (f1ToDrop (-1) (R ((s : ℂ) * 1) 1))
        (f4NegUnitPrefix (fun τ => f1ToDrop (-1) (R τ 1)) 0 ((s : ℂ) * 1)) 0 q0.1 q0.2) =
        ∫ _s in (0 : ℝ)..1, (1 : ℂ) := by
      refine intervalIntegral.integral_congr fun _ _ => ?_
      simp [f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop, R, f1OfDrop,
        f1DropQ0, f4NegUnitPrefix, f1DropOne, q0]
    rw [hint, intervalIntegral.integral_const]; simp
  rw [hval]; norm_num



/-- Main proof of Lemma F.5 (`T_f_5_negative_unit_v1`). -/
theorem S_f_5_negative_unit_v1_v1
    (hF1 : T_f_1_local_model_v1)
    (hStar : T_holo_star_primitive)
    (hOsg : T_holo_osgood) :
    T_f_5_negative_unit_v1 :=
  ⟨s4Clause7a hStar hOsg, s4Clause7b hF1 hStar hOsg, s4Clause7c⟩

end ProjectiveTwistorEinsteinGerms.Cards
