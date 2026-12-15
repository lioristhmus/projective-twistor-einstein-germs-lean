module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_star_primitive
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_4_weyl_gevrey_bounds_v1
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
public import Mathlib.Analysis.Calculus.Deriv.Pow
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
# Proof of Theorem F.4 Quantitative Weyl–Gevrey Bounds (`S_f_4_weyl_gevrey_bounds_v1_v1`)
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

/-! ### Part B: Clause (1) (Weyl↔Normal Gevrey-1) and Clause (4) (Elementary Budgets) -/

private theorem s4WeylConv_gevrey (c : ℂ) (hc : ‖c‖ ≤ 1 / 2)
    (ι : Type) (S : Set ι) (U K : Set F1PhasePt) (P : ι → F1DropSym) (rY rP M A : ℝ)
    (hU : IsOpen U) (hrY : 0 < rY) (hrP : 0 < rP)
    (hsub : f4Thicken K rY rP ⊆ U)
    (hAna : ∀ μ ∈ S, ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece (P μ) r) U)
    (hGev : f1DropHasUniformGevrey S (f4Thicken K rY rP) P M A) :
    f1DropHasUniformGevrey S K (fun μ => f1DropWeylConv c (P μ)) M (A + 3 / (2 * rY * rP)) := by
  rcases hGev with ⟨hM, hA, hGevμ⟩
  refine ⟨hM, by positivity, fun μ hμ => ⟨hM, by positivity, fun k q hq => ?_⟩⟩
  have hPsub : f4PolyBall q rY rP ⊆ U := fun z hz => hsub ⟨q, hq, hz⟩
  have hterm : ∀ r ∈ Finset.range (k + 1),
      ‖f1MultiSum (k - r) (fun α => (c ^ (k - r) * ((f1MultiFact α : ℂ))⁻¹) *
        f1IterP α (f1IterY α (f1Piece (P μ) r)) q)‖ ≤
      M * A ^ r * (3 / (2 * rY * rP)) ^ (k - r) * (k.factorial : ℝ) := by
    intro r hr
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    unfold f1MultiSum
    calc
      ‖∑ a0 ∈ Finset.range (k - r + 1), ∑ a1 ∈ Finset.range (k - r + 1 - a0),
          (c ^ (k - r) * ((f1MultiFact ![a0, a1, k - r - a0 - a1] : ℂ))⁻¹) *
            f1IterP ![a0, a1, k - r - a0 - a1]
              (f1IterY ![a0, a1, k - r - a0 - a1] (f1Piece (P μ) r)) q‖
        ≤ ∑ a0 ∈ Finset.range (k - r + 1), ∑ a1 ∈ Finset.range (k - r + 1 - a0),
            M * A ^ r * (k.factorial : ℝ) / (2 * rY * rP) ^ (k - r) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a0 ha0 =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun a1 ha1 => ?_))
          set α : Fin 3 → ℕ := ![a0, a1, k - r - a0 - a1]
          have hlen : f4MultiLen α = k - r := by
            have ha0' : a0 ≤ k - r := by have := Finset.mem_range.mp ha0; omega
            have ha1' : a1 ≤ k - r - a0 := by have := Finset.mem_range.mp ha1; omega
            unfold f4MultiLen; simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
          have hCau := s4Cauchy_6D hU (hAna μ hμ r) hrY hrP hPsub
            (fun z hz => (hGevμ μ hμ).2.2 r z ⟨q, hq, hz⟩) α α
          rw [hlen, ← mul_pow] at hCau
          have hmf_pos : (0 : ℝ) < (f1MultiFact α : ℝ) := by unfold f1MultiFact; positivity
          have hc_pow : ‖c‖ ^ (k - r) ≤ (1 / 2 : ℝ) ^ (k - r) := pow_le_pow_left₀ (norm_nonneg c) hc (k - r)
          have hfact_le : (r.factorial : ℝ) * (f1MultiFact α : ℝ) ≤ (k.factorial : ℝ) := by
            have hnat : r.factorial * f1MultiFact α ≤ k.factorial := by
              calc r.factorial * f1MultiFact α
                  ≤ r.factorial * (k - r).factorial := Nat.mul_le_mul_left _ (by rw [← hlen]; exact s4MultiFact_le_len_fact α)
                _ ≤ (r + (k - r)).factorial := s4Fact_mul_le r (k - r)
                _ = k.factorial := by rw [Nat.add_sub_of_le hrk]
            exact_mod_cast hnat
          rw [norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
          calc
            ‖c‖ ^ (k - r) * ((f1MultiFact α : ℝ))⁻¹ * ‖f4IterYP α α (f1Piece (P μ) r) q‖
              ≤ (1 / 2 : ℝ) ^ (k - r) * ((f1MultiFact α : ℝ))⁻¹ *
                  (M * A ^ r * (r.factorial : ℝ) * (f1MultiFact α : ℝ) * (f1MultiFact α : ℝ) /
                    (rY * rP) ^ (k - r)) := by
                have h1 := mul_le_mul_of_nonneg_left hCau (by positivity : 0 ≤ ‖c‖ ^ (k - r) * ((f1MultiFact α : ℝ))⁻¹)
                have h2 : 0 ≤ M * A ^ r * (r.factorial : ℝ) * (f1MultiFact α : ℝ) * (f1MultiFact α : ℝ) /
                    (rY * rP) ^ (k - r) :=
                  div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hM (pow_nonneg hA.le r))
                    (Nat.cast_nonneg _)) hmf_pos.le) hmf_pos.le) (pow_nonneg (mul_pos hrY hrP).le _)
                exact h1.trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hc_pow (inv_nonneg.mpr hmf_pos.le)) h2)
            _ = M * A ^ r * ((r.factorial : ℝ) * (f1MultiFact α : ℝ)) / (2 * rY * rP) ^ (k - r) := by
                rw [one_div, inv_pow, show (2 * rY * rP) = 2 * (rY * rP) by ring, mul_pow]
                field_simp [hmf_pos.ne', pow_ne_zero (k - r) (by positivity : (rY * rP) ≠ 0)]
                ring
            _ ≤ M * A ^ r * (k.factorial : ℝ) / (2 * rY * rP) ^ (k - r) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hfact_le (by positivity)) (by positivity)
      _ = (∑ a0 ∈ Finset.range (k - r + 1), ∑ _a1 ∈ Finset.range (k - r + 1 - a0), (1 : ℝ)) *
            (M * A ^ r * (k.factorial : ℝ) / (2 * rY * rP) ^ (k - r)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_mul]; simp
      _ ≤ (3 : ℝ) ^ (k - r) * (M * A ^ r * (k.factorial : ℝ) / (2 * rY * rP) ^ (k - r)) :=
          mul_le_mul_of_nonneg_right (s4MultiCount_le_three_pow (k - r)) (by positivity)
      _ = M * A ^ r * (3 / (2 * rY * rP)) ^ (k - r) * (k.factorial : ℝ) := by rw [div_pow]; ring
  calc
    ‖f1DropWeylConv c (P μ) k q.1 q.2‖
      ≤ ∑ r ∈ Finset.range (k + 1),
          ‖f1MultiSum (k - r) (fun α => (c ^ (k - r) * ((f1MultiFact α : ℂ))⁻¹) *
            f1IterP α (f1IterY α (f1Piece (P μ) r)) q)‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ Finset.range (k + 1), M * A ^ r * (3 / (2 * rY * rP)) ^ (k - r) * (k.factorial : ℝ) :=
        Finset.sum_le_sum hterm
    _ = M * (∑ r ∈ Finset.range (k + 1), A ^ r * (3 / (2 * rY * rP)) ^ (k - r)) * (k.factorial : ℝ) := by
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ M * (A + 3 / (2 * rY * rP)) ^ k * (k.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (s4Sum_pow_le_add_pow hA.le (by positivity) k) hM)
          (Nat.cast_nonneg _)

private theorem s4Clause1 :
    (∀ r0 k : ℕ, r0.factorial * k.factorial ≤ (r0 + k).factorial) ∧
    (∀ (ι : Type) (S : Set ι) (U K : Set F1PhasePt) (P : ι → F1DropSym) (rY rP M A : ℝ),
      IsOpen U → 0 < rY → 0 < rP → f4Thicken K rY rP ⊆ U →
      (∀ μ ∈ S, ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece (P μ) r) U) →
      f1DropHasUniformGevrey S (f4Thicken K rY rP) P M A →
      f1DropHasUniformGevrey S K (fun μ => f1WeylToNormal (P μ)) M (A + 3 / (2 * rY * rP)) ∧
      f1DropHasUniformGevrey S K (fun μ => f1NormalToWeyl (P μ)) M (A + 3 / (2 * rY * rP))) := by
  refine ⟨s4Fact_mul_le, fun ι S U K P rY rP M A hU hrY hrP hsub hAna hGev => ?_⟩
  have h1 : ‖(1 / 2 : ℂ)‖ ≤ 1 / 2 := by norm_num
  have h2 : ‖(-(1 / 2 : ℂ))‖ ≤ 1 / 2 := by norm_num
  exact ⟨s4WeylConv_gevrey (1 / 2) h1 ι S U K P rY rP M A hU hrY hrP hsub hAna hGev,
         s4WeylConv_gevrey (-(1 / 2)) h2 ι S U K P rY rP M A hU hrY hrP hsub hAna hGev⟩

private theorem s4Clause4 :
    (∀ (r0 r n J : ℕ) (s : Fin n → ℕ),
      r0 + (∑ i : Fin n, s i) + J = r + n →
      (r0.factorial : ℝ) * (∏ i : Fin n, ((s i).factorial : ℝ)) * (J.factorial : ℝ) ≤
        ((r + n).factorial : ℝ)) ∧
    (∀ r n : ℕ,
      (((r + n).factorial : ℝ) / (n.factorial : ℝ)) =
        (r.factorial : ℝ) * ((r + n).choose r : ℝ) ∧
      (((r + n).factorial : ℝ) / (n.factorial : ℝ)) ≤
        (r.factorial : ℝ) * (2 : ℝ) ^ (r + n)) := by
  refine ⟨?_, ?_⟩
  · intro r0 r n J s hsum
    have hnat : r0.factorial * (∏ i : Fin n, (s i).factorial) * J.factorial ≤ (r + n).factorial := by
      calc r0.factorial * (∏ i : Fin n, (s i).factorial) * J.factorial
          ≤ r0.factorial * (∑ i : Fin n, s i).factorial * J.factorial :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (s4Prod_fact_le s))
        _ ≤ (r0 + ∑ i : Fin n, s i).factorial * J.factorial :=
            Nat.mul_le_mul_right _ (s4Fact_mul_le _ _)
        _ ≤ (r0 + (∑ i : Fin n, s i) + J).factorial := s4Fact_mul_le _ _
        _ = (r + n).factorial := by rw [hsum]
    have hcast : (r0.factorial : ℝ) * (∏ i : Fin n, ((s i).factorial : ℝ)) * (J.factorial : ℝ) =
        ((r0.factorial * (∏ i : Fin n, (s i).factorial) * J.factorial : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast]; exact Nat.cast_le.mpr hnat
  · intro r n
    have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right r n)
    rw [Nat.add_sub_cancel_left] at hch
    have hn_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hchR : ((r + n).choose r : ℝ) * (r.factorial : ℝ) * (n.factorial : ℝ) = ((r + n).factorial : ℝ) := by
      exact_mod_cast hch
    have heq : ((r + n).factorial : ℝ) / (n.factorial : ℝ) = (r.factorial : ℝ) * ((r + n).choose r : ℝ) := by
      field_simp [hn_pos.ne']; linarith
    refine ⟨heq, ?_⟩
    rw [heq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast s4Choose_le_two_pow (r + n) r) (Nat.cast_nonneg _)

/-! ### Part C: Clause (2) Exact All-Drop Moyal Commutator Expansion and Coefficient Bound -/

private abbrev S4PairPt := F1PhasePt × F1PhasePt

private def s4PairD (v : S4PairPt) (H : S4PairPt → ℂ) (x : S4PairPt) : ℂ := fderiv ℂ H x v

private def s4L1 (i : Fin 3) (H : S4PairPt → ℂ) : S4PairPt → ℂ :=
  s4PairD ((s4DirP i), 0) (s4PairD ((s4DirY i), 0) H)

private def s4L2 (i : Fin 3) (H : S4PairPt → ℂ) : S4PairPt → ℂ :=
  s4PairD (0, (s4DirP i)) (s4PairD (0, (s4DirY i)) H)

private def s4L12 (i : Fin 3) (H : S4PairPt → ℂ) : S4PairPt → ℂ :=
  s4PairD ((s4DirP i), 0) (s4PairD (0, (s4DirY i)) H)

private def s4L21 (i : Fin 3) (H : S4PairPt → ℂ) : S4PairPt → ℂ :=
  s4PairD ((s4DirY i), 0) (s4PairD (0, (s4DirP i)) H)

private def s4LinComb (c1 c2 c12 c21 : ℂ) (i : Fin 3) (H : S4PairPt → ℂ) : S4PairPt → ℂ :=
  fun x => c1 * s4L1 i H x + c2 * s4L2 i H x + c12 * s4L12 i H x + c21 * s4L21 i H x

private def s4ExpOp (c1 c2 c12 c21 : ℂ) (k : ℕ) (H : S4PairPt → ℂ) : S4PairPt → ℂ :=
  fun x =>
    f1MultiSum k fun α =>
      ((f1MultiFact α : ℂ))⁻¹ *
        ((s4LinComb c1 c2 c12 c21 2)^[α 2]
          ((s4LinComb c1 c2 c12 c21 1)^[α 1]
            ((s4LinComb c1 c2 c12 c21 0)^[α 0] H))) x

private theorem s4PairD_analyticOnNhd (v : S4PairPt) {W : Set S4PairPt} {H : S4PairPt → ℂ}
    (hH : AnalyticOnNhd ℂ H W) : AnalyticOnNhd ℂ (s4PairD v H) W :=
  fun x hx => ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (hH x hx).fderiv

private theorem s4PairD_congr (v : S4PairPt) {W : Set S4PairPt} (hW : IsOpen W)
    {H1 H2 : S4PairPt → ℂ} (hEq : Set.EqOn H1 H2 W) :
    Set.EqOn (s4PairD v H1) (s4PairD v H2) W := fun x hx => by
  have hev : H1 =ᶠ[𝓝 x] H2 := Filter.eventually_of_mem (hW.mem_nhds hx) hEq
  exact congrArg (fun L : S4PairPt →L[ℂ] ℂ => L v) hev.fderiv_eq

private theorem s4PairD_add (v : S4PairPt) {H1 H2 : S4PairPt → ℂ} {x : S4PairPt}
    (h1 : AnalyticAt ℂ H1 x) (h2 : AnalyticAt ℂ H2 x) :
    s4PairD v (fun z => H1 z + H2 z) x = s4PairD v H1 x + s4PairD v H2 x := by
  unfold s4PairD; rw [fderiv_fun_add h1.differentiableAt h2.differentiableAt, FunLike.coe_add, Pi.add_apply]

private theorem s4PairD_smul (v : S4PairPt) (c : ℂ) {H : S4PairPt → ℂ} {x : S4PairPt}
    (hH : AnalyticAt ℂ H x) :
    s4PairD v (fun z => c * H z) x = c * s4PairD v H x := by
  unfold s4PairD; rw [fderiv_const_mul hH.differentiableAt]; simp

private theorem s4LinComb_analyticOnNhd (c1 c2 c12 c21 : ℂ) (i : Fin 3) {W : Set S4PairPt}
    {H : S4PairPt → ℂ} (hH : AnalyticOnNhd ℂ H W) :
    AnalyticOnNhd ℂ (s4LinComb c1 c2 c12 c21 i H) W := fun x hx =>
  (((analyticAt_const.mul (s4PairD_analyticOnNhd _ (s4PairD_analyticOnNhd _ hH) x hx)).add
    (analyticAt_const.mul (s4PairD_analyticOnNhd _ (s4PairD_analyticOnNhd _ hH) x hx))).add
    (analyticAt_const.mul (s4PairD_analyticOnNhd _ (s4PairD_analyticOnNhd _ hH) x hx))).add
    (analyticAt_const.mul (s4PairD_analyticOnNhd _ (s4PairD_analyticOnNhd _ hH) x hx))

private theorem s4LinComb_iter_analyticOnNhd (c1 c2 c12 c21 : ℂ) (i : Fin 3) (n : ℕ)
    {W : Set S4PairPt} {H : S4PairPt → ℂ} (hH : AnalyticOnNhd ℂ H W) :
    AnalyticOnNhd ℂ ((s4LinComb c1 c2 c12 c21 i)^[n] H) W := by
  induction n generalizing H with
  | zero => exact hH
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (s4LinComb_analyticOnNhd c1 c2 c12 c21 i hH)

private theorem s4LinComb_congr (c1 c2 c12 c21 : ℂ) (i : Fin 3) {W : Set S4PairPt} (hW : IsOpen W)
    {H1 H2 : S4PairPt → ℂ} (hEq : Set.EqOn H1 H2 W) :
    Set.EqOn (s4LinComb c1 c2 c12 c21 i H1) (s4LinComb c1 c2 c12 c21 i H2) W := fun x hx => by
  unfold s4LinComb s4L1 s4L2 s4L12 s4L21
  rw [s4PairD_congr _ hW (s4PairD_congr _ hW hEq) hx,
      s4PairD_congr _ hW (s4PairD_congr _ hW hEq) hx,
      s4PairD_congr _ hW (s4PairD_congr _ hW hEq) hx,
      s4PairD_congr _ hW (s4PairD_congr _ hW hEq) hx]

private theorem s4LinComb_iter_congr (c1 c2 c12 c21 : ℂ) (i : Fin 3) (n : ℕ)
    {W : Set S4PairPt} (hW : IsOpen W) {H1 H2 : S4PairPt → ℂ} (hEq : Set.EqOn H1 H2 W) :
    Set.EqOn ((s4LinComb c1 c2 c12 c21 i)^[n] H1) ((s4LinComb c1 c2 c12 c21 i)^[n] H2) W := by
  induction n generalizing H1 H2 with
  | zero => exact hEq
  | succ n ih => intro x hx; simp only [Function.iterate_succ_apply]; exact ih (s4LinComb_congr _ _ _ _ i hW hEq) hx

private theorem s4LinComb_add (c1 c2 c12 c21 : ℂ) (i : Fin 3) {W : Set S4PairPt} (hW : IsOpen W)
    {H1 H2 : S4PairPt → ℂ} (h1 : AnalyticOnNhd ℂ H1 W) (h2 : AnalyticOnNhd ℂ H2 W) :
    Set.EqOn (s4LinComb c1 c2 c12 c21 i (fun z => H1 z + H2 z))
      (fun z => s4LinComb c1 c2 c12 c21 i H1 z + s4LinComb c1 c2 c12 c21 i H2 z) W := by
  have hq : ∀ u v : S4PairPt, Set.EqOn (s4PairD u (s4PairD v (fun z => H1 z + H2 z)))
      (fun z => s4PairD u (s4PairD v H1) z + s4PairD u (s4PairD v H2) z) W := fun u v x hx => by
    have hv : Set.EqOn (s4PairD v (fun z => H1 z + H2 z)) (fun z => s4PairD v H1 z + s4PairD v H2 z) W :=
      fun z hz => s4PairD_add v (h1 z hz) (h2 z hz)
    rw [s4PairD_congr u hW hv hx]
    exact s4PairD_add u (s4PairD_analyticOnNhd v h1 x hx) (s4PairD_analyticOnNhd v h2 x hx)
  intro x hx; unfold s4LinComb s4L1 s4L2 s4L12 s4L21
  rw [hq _ _ hx, hq _ _ hx, hq _ _ hx, hq _ _ hx]; ring

private theorem s4LinComb_smul (c1 c2 c12 c21 : ℂ) (i : Fin 3) (a : ℂ) {W : Set S4PairPt} (hW : IsOpen W)
    {H : S4PairPt → ℂ} (hH : AnalyticOnNhd ℂ H W) :
    Set.EqOn (s4LinComb c1 c2 c12 c21 i (fun z => a * H z))
      (fun z => a * s4LinComb c1 c2 c12 c21 i H z) W := by
  have hq : ∀ u v : S4PairPt, Set.EqOn (s4PairD u (s4PairD v (fun z => a * H z)))
      (fun z => a * s4PairD u (s4PairD v H) z) W := fun u v x hx => by
    have hv : Set.EqOn (s4PairD v (fun z => a * H z)) (fun z => a * s4PairD v H z) W :=
      fun z hz => s4PairD_smul v a (hH z hz)
    rw [s4PairD_congr u hW hv hx]
    exact s4PairD_smul u a (s4PairD_analyticOnNhd v hH x hx)
  intro x hx; unfold s4LinComb s4L1 s4L2 s4L12 s4L21
  rw [hq _ _ hx, hq _ _ hx, hq _ _ hx, hq _ _ hx]; ring

private theorem s4LinComb_iter_add (c1 c2 c12 c21 : ℂ) (i : Fin 3) (n : ℕ)
    {W : Set S4PairPt} (hW : IsOpen W) {H1 H2 : S4PairPt → ℂ}
    (h1 : AnalyticOnNhd ℂ H1 W) (h2 : AnalyticOnNhd ℂ H2 W) :
    Set.EqOn ((s4LinComb c1 c2 c12 c21 i)^[n] (fun z => H1 z + H2 z))
      (fun z => (s4LinComb c1 c2 c12 c21 i)^[n] H1 z + (s4LinComb c1 c2 c12 c21 i)^[n] H2 z) W := by
  induction n generalizing H1 H2 with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro x hx; simp only [Function.iterate_succ_apply]
    rw [s4LinComb_iter_congr _ _ _ _ i n hW (s4LinComb_add _ _ _ _ i hW h1 h2) hx]
    exact ih (s4LinComb_analyticOnNhd _ _ _ _ i h1) (s4LinComb_analyticOnNhd _ _ _ _ i h2) hx

private theorem s4LinComb_iter_smul (c1 c2 c12 c21 : ℂ) (i : Fin 3) (n : ℕ) (a : ℂ)
    {W : Set S4PairPt} (hW : IsOpen W) {H : S4PairPt → ℂ} (hH : AnalyticOnNhd ℂ H W) :
    Set.EqOn ((s4LinComb c1 c2 c12 c21 i)^[n] (fun z => a * H z))
      (fun z => a * (s4LinComb c1 c2 c12 c21 i)^[n] H z) W := by
  induction n generalizing H with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro x hx; simp only [Function.iterate_succ_apply]
    rw [s4LinComb_iter_congr _ _ _ _ i n hW (s4LinComb_smul _ _ _ _ i a hW hH) hx]
    exact ih (s4LinComb_analyticOnNhd _ _ _ _ i hH) hx

private theorem s4LinComb_comm (c1 c2 c12 c21 d1 d2 d12 d21 : ℂ) (i j : Fin 3)
    {W : Set S4PairPt} (hW : IsOpen W) {H : S4PairPt → ℂ} (hH : AnalyticOnNhd ℂ H W) :
    Set.EqOn (s4LinComb c1 c2 c12 c21 i (s4LinComb d1 d2 d12 d21 j H))
      (s4LinComb d1 d2 d12 d21 j (s4LinComb c1 c2 c12 c21 i H)) W := by
  have hquad : ∀ u1 u2 v1 v2 : S4PairPt,
      Set.EqOn (s4PairD u1 (s4PairD u2 (s4PairD v1 (s4PairD v2 H))))
        (s4PairD v1 (s4PairD v2 (s4PairD u1 (s4PairD u2 H)))) W := by
    intro u1 u2 v1 v2 x hx
    have h2 : Set.EqOn (s4PairD u2 (s4PairD v1 (s4PairD v2 H))) (s4PairD v1 (s4PairD u2 (s4PairD v2 H))) W :=
      fun z hz => s4FDeriv_dir_comm u2 v1 (s4PairD_analyticOnNhd v2 hH) hz
    have h3 : Set.EqOn (s4PairD u2 (s4PairD v2 H)) (s4PairD v2 (s4PairD u2 H)) W :=
      fun z hz => s4FDeriv_dir_comm u2 v2 hH hz
    have h4 : Set.EqOn (s4PairD u1 (s4PairD v1 (s4PairD v2 (s4PairD u2 H))))
        (s4PairD v1 (s4PairD u1 (s4PairD v2 (s4PairD u2 H)))) W :=
      fun z hz => s4FDeriv_dir_comm u1 v1 (s4PairD_analyticOnNhd v2 (s4PairD_analyticOnNhd u2 hH)) hz
    have h5 : Set.EqOn (s4PairD u1 (s4PairD v2 (s4PairD u2 H))) (s4PairD v2 (s4PairD u1 (s4PairD u2 H))) W :=
      fun z hz => s4FDeriv_dir_comm u1 v2 (s4PairD_analyticOnNhd u2 hH) hz
    calc
      s4PairD u1 (s4PairD u2 (s4PairD v1 (s4PairD v2 H))) x
        = s4PairD u1 (s4PairD v1 (s4PairD u2 (s4PairD v2 H))) x := s4PairD_congr u1 hW h2 hx
      _ = s4PairD u1 (s4PairD v1 (s4PairD v2 (s4PairD u2 H))) x :=
          s4PairD_congr u1 hW (s4PairD_congr v1 hW h3) hx
      _ = s4PairD v1 (s4PairD u1 (s4PairD v2 (s4PairD u2 H))) x := h4 hx
      _ = s4PairD v1 (s4PairD v2 (s4PairD u1 (s4PairD u2 H))) x := s4PairD_congr v1 hW h5 hx
  -- Expand both sides by linearity into the 16 pairwise commuting terms:
  have hexp : ∀ (a1 a2 a12 a21 b1 b2 b12 b21 : ℂ) (p q : Fin 3),
      Set.EqOn (s4LinComb a1 a2 a12 a21 p (s4LinComb b1 b2 b12 b21 q H))
        (fun x =>
          a1 * (b1 * s4L1 p (s4L1 q H) x + b2 * s4L1 p (s4L2 q H) x + b12 * s4L1 p (s4L12 q H) x + b21 * s4L1 p (s4L21 q H) x) +
          a2 * (b1 * s4L2 p (s4L1 q H) x + b2 * s4L2 p (s4L2 q H) x + b12 * s4L2 p (s4L12 q H) x + b21 * s4L2 p (s4L21 q H) x) +
          a12 * (b1 * s4L12 p (s4L1 q H) x + b2 * s4L12 p (s4L2 q H) x + b12 * s4L12 p (s4L12 q H) x + b21 * s4L12 p (s4L21 q H) x) +
          a21 * (b1 * s4L21 p (s4L1 q H) x + b2 * s4L21 p (s4L2 q H) x + b12 * s4L21 p (s4L12 q H) x + b21 * s4L21 p (s4L21 q H) x)) W := by
    intro a1 a2 a12 a21 b1 b2 b12 b21 p q
    have hL_lin : ∀ (u v : S4PairPt) {F1 F2 F3 F4 : S4PairPt → ℂ},
        AnalyticOnNhd ℂ F1 W → AnalyticOnNhd ℂ F2 W → AnalyticOnNhd ℂ F3 W → AnalyticOnNhd ℂ F4 W →
        ∀ x ∈ W, s4PairD u (s4PairD v (fun z => b1 * F1 z + b2 * F2 z + b12 * F3 z + b21 * F4 z)) x =
          b1 * s4PairD u (s4PairD v F1) x + b2 * s4PairD u (s4PairD v F2) x +
          b12 * s4PairD u (s4PairD v F3) x + b21 * s4PairD u (s4PairD v F4) x := by
      intro u v F1 F2 F3 F4 h1 h2 h3 h4 x hx
      have hf1 : AnalyticOnNhd ℂ (fun z => b1 * F1 z) W := fun z hz => analyticAt_const.mul (h1 z hz)
      have hf2 : AnalyticOnNhd ℂ (fun z => b2 * F2 z) W := fun z hz => analyticAt_const.mul (h2 z hz)
      have hf3 : AnalyticOnNhd ℂ (fun z => b12 * F3 z) W := fun z hz => analyticAt_const.mul (h3 z hz)
      have hf4 : AnalyticOnNhd ℂ (fun z => b21 * F4 z) W := fun z hz => analyticAt_const.mul (h4 z hz)
      have hv : Set.EqOn (s4PairD v (fun z => b1 * F1 z + b2 * F2 z + b12 * F3 z + b21 * F4 z))
          (fun z => b1 * s4PairD v F1 z + b2 * s4PairD v F2 z + b12 * s4PairD v F3 z + b21 * s4PairD v F4 z) W := fun z hz => by
        have h12 : AnalyticAt ℂ (fun w => b1 * F1 w + b2 * F2 w) z := (hf1 z hz).add (hf2 z hz)
        have h123 : AnalyticAt ℂ (fun w => b1 * F1 w + b2 * F2 w + b12 * F3 w) z := h12.add (hf3 z hz)
        rw [s4PairD_add v h123 (hf4 z hz),
            s4PairD_add v h12 (hf3 z hz),
            s4PairD_add v (hf1 z hz) (hf2 z hz),
            s4PairD_smul v b1 (h1 z hz), s4PairD_smul v b2 (h2 z hz),
            s4PairD_smul v b12 (h3 z hz), s4PairD_smul v b21 (h4 z hz)]
      rw [s4PairD_congr u hW hv hx]
      have g1 : AnalyticAt ℂ (fun z => b1 * s4PairD v F1 z) x := analyticAt_const.mul (s4PairD_analyticOnNhd v h1 x hx)
      have g2 : AnalyticAt ℂ (fun z => b2 * s4PairD v F2 z) x := analyticAt_const.mul (s4PairD_analyticOnNhd v h2 x hx)
      have g3 : AnalyticAt ℂ (fun z => b12 * s4PairD v F3 z) x := analyticAt_const.mul (s4PairD_analyticOnNhd v h3 x hx)
      have g4 : AnalyticAt ℂ (fun z => b21 * s4PairD v F4 z) x := analyticAt_const.mul (s4PairD_analyticOnNhd v h4 x hx)
      have g12 : AnalyticAt ℂ (fun z => b1 * s4PairD v F1 z + b2 * s4PairD v F2 z) x := g1.add g2
      have g123 : AnalyticAt ℂ (fun z => b1 * s4PairD v F1 z + b2 * s4PairD v F2 z + b12 * s4PairD v F3 z) x := g12.add g3
      rw [s4PairD_add u g123 g4, s4PairD_add u g12 g3, s4PairD_add u g1 g2,
          s4PairD_smul u b1 (s4PairD_analyticOnNhd v h1 x hx),
          s4PairD_smul u b2 (s4PairD_analyticOnNhd v h2 x hx),
          s4PairD_smul u b12 (s4PairD_analyticOnNhd v h3 x hx),
          s4PairD_smul u b21 (s4PairD_analyticOnNhd v h4 x hx)]
    intro x hx
    have hq1 := s4PairD_analyticOnNhd ((s4DirP q), 0) (s4PairD_analyticOnNhd ((s4DirY q), 0) hH)
    have hq2 := s4PairD_analyticOnNhd (0, (s4DirP q)) (s4PairD_analyticOnNhd (0, (s4DirY q)) hH)
    have hq12 := s4PairD_analyticOnNhd ((s4DirP q), 0) (s4PairD_analyticOnNhd (0, (s4DirY q)) hH)
    have hq21 := s4PairD_analyticOnNhd ((s4DirY q), 0) (s4PairD_analyticOnNhd (0, (s4DirP q)) hH)
    unfold s4LinComb s4L1 s4L2 s4L12 s4L21
    rw [hL_lin _ _ hq1 hq2 hq12 hq21 x hx, hL_lin _ _ hq1 hq2 hq12 hq21 x hx,
        hL_lin _ _ hq1 hq2 hq12 hq21 x hx, hL_lin _ _ hq1 hq2 hq12 hq21 x hx]
  intro x hx
  rw [hexp c1 c2 c12 c21 d1 d2 d12 d21 i j hx, hexp d1 d2 d12 d21 c1 c2 c12 c21 j i hx]
  dsimp only
  unfold s4L1 s4L2 s4L12 s4L21
  rw [hquad ((s4DirP i), 0) ((s4DirY i), 0) ((s4DirP j), 0) ((s4DirY j), 0) hx,
      hquad ((s4DirP i), 0) ((s4DirY i), 0) (0, (s4DirP j)) (0, (s4DirY j)) hx,
      hquad ((s4DirP i), 0) ((s4DirY i), 0) ((s4DirP j), 0) (0, (s4DirY j)) hx,
      hquad ((s4DirP i), 0) ((s4DirY i), 0) ((s4DirY j), 0) (0, (s4DirP j)) hx,
      hquad (0, (s4DirP i)) (0, (s4DirY i)) ((s4DirP j), 0) ((s4DirY j), 0) hx,
      hquad (0, (s4DirP i)) (0, (s4DirY i)) (0, (s4DirP j)) (0, (s4DirY j)) hx,
      hquad (0, (s4DirP i)) (0, (s4DirY i)) ((s4DirP j), 0) (0, (s4DirY j)) hx,
      hquad (0, (s4DirP i)) (0, (s4DirY i)) ((s4DirY j), 0) (0, (s4DirP j)) hx,
      hquad ((s4DirP i), 0) (0, (s4DirY i)) ((s4DirP j), 0) ((s4DirY j), 0) hx,
      hquad ((s4DirP i), 0) (0, (s4DirY i)) (0, (s4DirP j)) (0, (s4DirY j)) hx,
      hquad ((s4DirP i), 0) (0, (s4DirY i)) ((s4DirP j), 0) (0, (s4DirY j)) hx,
      hquad ((s4DirP i), 0) (0, (s4DirY i)) ((s4DirY j), 0) (0, (s4DirP j)) hx,
      hquad ((s4DirY i), 0) (0, (s4DirP i)) ((s4DirP j), 0) ((s4DirY j), 0) hx,
      hquad ((s4DirY i), 0) (0, (s4DirP i)) (0, (s4DirP j)) (0, (s4DirY j)) hx,
      hquad ((s4DirY i), 0) (0, (s4DirP i)) ((s4DirP j), 0) (0, (s4DirY j)) hx,
      hquad ((s4DirY i), 0) (0, (s4DirP i)) ((s4DirY j), 0) (0, (s4DirP j)) hx]
  ring

private theorem s4LinComb_iter_comm (c1 c2 c12 c21 d1 d2 d12 d21 : ℂ) (i j : Fin 3) (m n : ℕ)
    {W : Set S4PairPt} (hW : IsOpen W) {H : S4PairPt → ℂ} (hH : AnalyticOnNhd ℂ H W) :
    Set.EqOn ((s4LinComb c1 c2 c12 c21 i)^[m] ((s4LinComb d1 d2 d12 d21 j)^[n] H))
      ((s4LinComb d1 d2 d12 d21 j)^[n] ((s4LinComb c1 c2 c12 c21 i)^[m] H)) W := by
  have h1 : ∀ (k : ℕ) {G : S4PairPt → ℂ}, AnalyticOnNhd ℂ G W →
      Set.EqOn (s4LinComb c1 c2 c12 c21 i ((s4LinComb d1 d2 d12 d21 j)^[k] G))
        ((s4LinComb d1 d2 d12 d21 j)^[k] (s4LinComb c1 c2 c12 c21 i G)) W := by
    intro k; induction k with
    | zero => intro _ _ _ _; rfl
    | succ k ihk =>
      intro G hG x hx; simp only [Function.iterate_succ_apply]
      exact (ihk (s4LinComb_analyticOnNhd _ _ _ _ j hG) hx).trans
        (s4LinComb_iter_congr _ _ _ _ j k hW (s4LinComb_comm c1 c2 c12 c21 d1 d2 d12 d21 i j hW hG) hx)
  induction m generalizing H with
  | zero => intro _ _; rfl
  | succ m ihm =>
    intro x hx; simp only [Function.iterate_succ_apply]
    exact (s4LinComb_iter_congr _ _ _ _ i m hW (h1 n hH) hx).trans
      (ihm (s4LinComb_analyticOnNhd _ _ _ _ i hH) hx)

/-- 1D binomial theorem for commuting `s4LinComb` operators on analytic functions. -/
private theorem s4LinComb_binomial (c1 c2 c12 c21 d1 d2 d12 d21 : ℂ) (i : Fin 3) (n : ℕ)
    {W : Set S4PairPt} (hW : IsOpen W) {H : S4PairPt → ℂ} (hH : AnalyticOnNhd ℂ H W) :
    ∀ x ∈ W,
      ((n.factorial : ℂ))⁻¹ * (s4LinComb (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) i)^[n] H x =
        ∑ a ∈ Finset.range (n + 1),
          ((a.factorial : ℂ))⁻¹ * (((n - a).factorial : ℂ))⁻¹ *
            ((s4LinComb c1 c2 c12 c21 i)^[a] ((s4LinComb d1 d2 d12 d21 i)^[n - a] H)) x := by
  have hstep : ∀ {G : S4PairPt → ℂ}, AnalyticOnNhd ℂ G W →
      Set.EqOn (s4LinComb (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) i G)
        (fun z => s4LinComb c1 c2 c12 c21 i G z + s4LinComb d1 d2 d12 d21 i G z) W := fun _ z _ => by
    unfold s4LinComb; ring
  have hbinom : ∀ m : ℕ, ∀ {G : S4PairPt → ℂ}, AnalyticOnNhd ℂ G W → ∀ x ∈ W,
      (s4LinComb (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) i)^[m] G x =
        ∑ a ∈ Finset.range (m + 1), (m.choose a : ℂ) *
          ((s4LinComb c1 c2 c12 c21 i)^[a] ((s4LinComb d1 d2 d12 d21 i)^[m - a] G)) x := by
    intro m; induction m with
    | zero => intro G _ x _; simp
    | succ m ihm =>
      intro G hG x hx
      rw [Function.iterate_succ_apply,
        s4LinComb_iter_congr _ _ _ _ i m hW (hstep hG) hx,
        s4LinComb_iter_add _ _ _ _ i m hW
          (s4LinComb_analyticOnNhd _ _ _ _ i hG) (s4LinComb_analyticOnNhd _ _ _ _ i hG) hx]
      dsimp only
      rw [ihm (s4LinComb_analyticOnNhd _ _ _ _ i hG) x hx,
          ihm (s4LinComb_analyticOnNhd _ _ _ _ i hG) x hx]
      have hA : ∀ a ∈ Finset.range (m + 1),
          (m.choose a : ℂ) * ((s4LinComb c1 c2 c12 c21 i)^[a]
            ((s4LinComb d1 d2 d12 d21 i)^[m - a] (s4LinComb c1 c2 c12 c21 i G))) x =
          (m.choose a : ℂ) * ((s4LinComb c1 c2 c12 c21 i)^[a + 1]
            ((s4LinComb d1 d2 d12 d21 i)^[m - a] G)) x := fun a _ => by
        congr 1
        have h1step : Set.EqOn ((s4LinComb d1 d2 d12 d21 i)^[m - a] (s4LinComb c1 c2 c12 c21 i G))
            (s4LinComb c1 c2 c12 c21 i ((s4LinComb d1 d2 d12 d21 i)^[m - a] G)) W :=
          s4LinComb_iter_comm d1 d2 d12 d21 c1 c2 c12 c21 i i (m - a) 1 hW hG
        rw [s4LinComb_iter_congr _ _ _ _ i a hW h1step hx]
        rw [← Function.iterate_succ_apply]
      have hB : ∀ a ∈ Finset.range (m + 1),
          (m.choose a : ℂ) * ((s4LinComb c1 c2 c12 c21 i)^[a]
            ((s4LinComb d1 d2 d12 d21 i)^[m - a] (s4LinComb d1 d2 d12 d21 i G))) x =
          (m.choose a : ℂ) * ((s4LinComb c1 c2 c12 c21 i)^[a]
            ((s4LinComb d1 d2 d12 d21 i)^[m + 1 - a] G)) x := fun a ha => by
        have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hsub : m + 1 - a = (m - a) + 1 := by omega
        rw [hsub, Function.iterate_succ_apply]
      rw [Finset.sum_congr rfl hA, Finset.sum_congr rfl hB]
      rw [Finset.sum_range_succ' (f := fun a => ((m + 1).choose a : ℂ) *
        ((s4LinComb c1 c2 c12 c21 i)^[a] ((s4LinComb d1 d2 d12 d21 i)^[m + 1 - a] G)) x)]
      rw [Finset.sum_range_succ' (f := fun a => (m.choose a : ℂ) *
        ((s4LinComb c1 c2 c12 c21 i)^[a] ((s4LinComb d1 d2 d12 d21 i)^[m + 1 - a] G)) x)]
      rw [Finset.sum_range_succ (f := fun a => (m.choose a : ℂ) *
        ((s4LinComb c1 c2 c12 c21 i)^[a + 1] ((s4LinComb d1 d2 d12 d21 i)^[m - a] G)) x)]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_self, Nat.sub_zero,
        Nat.cast_one, one_mul, Function.iterate_zero_apply]
      have hmid : (∑ a ∈ Finset.range m, (m.choose a : ℂ) *
            ((s4LinComb c1 c2 c12 c21 i)^[a + 1] ((s4LinComb d1 d2 d12 d21 i)^[m - a] G)) x) +
          (∑ a ∈ Finset.range m, (m.choose (a + 1) : ℂ) *
            ((s4LinComb c1 c2 c12 c21 i)^[a + 1] ((s4LinComb d1 d2 d12 d21 i)^[m + 1 - (a + 1)] G)) x) =
          ∑ a ∈ Finset.range m, (((m + 1).choose (a + 1) : ℂ)) *
            ((s4LinComb c1 c2 c12 c21 i)^[a + 1] ((s4LinComb d1 d2 d12 d21 i)^[m + 1 - (a + 1)] G)) x := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [show m + 1 - (a + 1) = m - a by omega, Nat.choose_succ_succ, Nat.cast_add]; ring
      rw [Finset.sum_range_succ (f := fun a => ((m + 1).choose (a + 1) : ℂ) *
        ((s4LinComb c1 c2 c12 c21 i)^[a + 1] ((s4LinComb d1 d2 d12 d21 i)^[m + 1 - (a + 1)] G)) x)]
      simp only [Nat.choose_self, Nat.sub_self, Nat.cast_one, one_mul, Function.iterate_zero_apply]
      linear_combination hmid
  intro x hx
  rw [hbinom n hH x hx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hch : (n.choose a : ℂ) * (a.factorial : ℂ) * ((n - a).factorial : ℂ) = (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial han
  have ha0 : (a.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
  have hna0 : ((n - a).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - a)
  have hc0 : (n.choose a : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.choose_pos han)
  have hrat : ((n.factorial : ℂ))⁻¹ * (n.choose a : ℂ) = ((a.factorial : ℂ))⁻¹ * (((n - a).factorial : ℂ))⁻¹ := by
    rw [← hch]; field_simp [hc0, ha0, hna0]
  rw [← mul_assoc, hrat]

/-- 3-variable Cauchy product of commuting exponential operators `s4ExpOp`. -/
private theorem s4ExpOp_comp (c1 c2 c12 c21 d1 d2 d12 d21 : ℂ) (k : ℕ)
    {W : Set S4PairPt} (hW : IsOpen W) {H : S4PairPt → ℂ} (hH : AnalyticOnNhd ℂ H W) :
    ∀ x ∈ W,
      (∑ m ∈ Finset.range (k + 1), s4ExpOp c1 c2 c12 c21 m (s4ExpOp d1 d2 d12 d21 (k - m) H) x) =
        s4ExpOp (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) k H x := by
  -- Expand RHS using `s4LinComb_binomial` three times (for `i = 0, 1, 2`), then commute & regroup!
  have hLinFin : ∀ (e1 e2 e12 e21 : ℂ) (i : Fin 3) (n : ℕ) {ι : Type} (S : Finset ι)
      (F : ι → S4PairPt → ℂ), (∀ a ∈ S, AnalyticOnNhd ℂ (F a) W) →
      ∀ x ∈ W, (s4LinComb e1 e2 e12 e21 i)^[n] (fun z => ∑ a ∈ S, F a z) x =
        ∑ a ∈ S, (s4LinComb e1 e2 e12 e21 i)^[n] (F a) x := by
    intro e1 e2 e12 e21 i n ι S F hFS
    classical
    induction S using Finset.induction_on with
    | empty =>
      intro x hx
      have h0 : ∀ m : ℕ, ∀ z ∈ W, (s4LinComb e1 e2 e12 e21 i)^[m] (fun _ => (0 : ℂ)) z = 0 := by
        intro m; induction m with
        | zero => intro _ _; rfl
        | succ m ihm =>
          intro z hz; simp only [Function.iterate_succ_apply]
          have hz0 : Set.EqOn (s4LinComb e1 e2 e12 e21 i (fun _ => (0 : ℂ))) (fun _ => (0 : ℂ)) W := by
            intro w _; unfold s4LinComb s4L1 s4L2 s4L12 s4L21 s4PairD
            have hc0 : ∀ v : S4PairPt, (fun z : S4PairPt => fderiv ℂ (fun _ : S4PairPt => (0 : ℂ)) z v) = fun _ => 0 :=
              fun v => funext fun _ => by rw [fderiv_const_apply]; rfl
            simp only [hc0]; simp
          rw [s4LinComb_iter_congr _ _ _ _ i m hW hz0 hz]; exact ihm z hz
      simpa using h0 n x hx
    | insert a T ha ihT =>
      intro x hx
      have hEq : (fun z => ∑ b ∈ insert a T, F b z) = fun z => F a z + ∑ b ∈ T, F b z :=
        funext fun _ => Finset.sum_insert ha
      have hFT : AnalyticOnNhd ℂ (fun z => ∑ b ∈ T, F b z) W := fun z hz =>
        Finset.analyticAt_fun_sum T fun b hb => hFS b (Finset.mem_insert_of_mem hb) z hz
      rw [hEq, s4LinComb_iter_add _ _ _ _ i n hW (hFS a (Finset.mem_insert_self a T)) hFT hx]
      dsimp only
      rw [ihT (fun b hb => hFS b (Finset.mem_insert_of_mem hb)) x hx, Finset.sum_insert ha]
  -- Standard double-sum regrouping on 3-tuples `(a0, a1, a2) + (b0, b1, b2) = (n0, n1, n2)` of total length `k`:
  let G (a0 a1 a2 b0 b1 b2 : ℕ) (x : S4PairPt) : ℂ :=
    ((a0.factorial : ℂ))⁻¹ * ((a1.factorial : ℂ))⁻¹ * ((a2.factorial : ℂ))⁻¹ *
    ((b0.factorial : ℂ))⁻¹ * ((b1.factorial : ℂ))⁻¹ * ((b2.factorial : ℂ))⁻¹ *
    ((s4LinComb c1 c2 c12 c21 2)^[a2] ((s4LinComb c1 c2 c12 c21 1)^[a1] ((s4LinComb c1 c2 c12 c21 0)^[a0]
      ((s4LinComb d1 d2 d12 d21 2)^[b2] ((s4LinComb d1 d2 d12 d21 1)^[b1] ((s4LinComb d1 d2 d12 d21 0)^[b0] H)))))) x
  have hLHS : ∀ x ∈ W,
      (∑ m ∈ Finset.range (k + 1), s4ExpOp c1 c2 c12 c21 m (s4ExpOp d1 d2 d12 d21 (k - m) H) x) =
        ∑ m ∈ Finset.range (k + 1),
          ∑ a0 ∈ Finset.range (m + 1), ∑ a1 ∈ Finset.range (m + 1 - a0),
            ∑ b0 ∈ Finset.range (k - m + 1), ∑ b1 ∈ Finset.range (k - m + 1 - b0),
              G a0 a1 (m - a0 - a1) b0 b1 (k - m - b0 - b1) x := by
    intro x hx
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold s4ExpOp f1MultiSum
    refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    dsimp only
    set a2 := m - a0 - a1
    let D0 : ℕ → ℕ → S4PairPt → ℂ := fun b0 b1 z =>
      ((f1MultiFact ![b0, b1, k - m - b0 - b1] : ℂ))⁻¹ *
        ((s4LinComb d1 d2 d12 d21 2)^[k - m - b0 - b1]
          ((s4LinComb d1 d2 d12 d21 1)^[b1] ((s4LinComb d1 d2 d12 d21 0)^[b0] H))) z
    have hD_ana : ∀ b0 b1 : ℕ, AnalyticOnNhd ℂ (D0 b0 b1) W :=
      fun b0 b1 z hz => analyticAt_const.mul
        (s4LinComb_iter_analyticOnNhd _ _ _ _ 2 _
          (s4LinComb_iter_analyticOnNhd _ _ _ _ 1 _
            (s4LinComb_iter_analyticOnNhd _ _ _ _ 0 _ hH)) z hz)
    have hpull : ∀ (e1 e2 e12 e21 : ℂ) (i : Fin 3) (n : ℕ) (f : ℕ → ℕ → S4PairPt → ℂ),
        (∀ b0 b1, AnalyticOnNhd ℂ (f b0 b1) W) →
        Set.EqOn ((s4LinComb e1 e2 e12 e21 i)^[n]
          (fun z => ∑ b0 ∈ Finset.range (k - m + 1), ∑ b1 ∈ Finset.range (k - m + 1 - b0), f b0 b1 z))
          (fun z => ∑ b0 ∈ Finset.range (k - m + 1), ∑ b1 ∈ Finset.range (k - m + 1 - b0),
            (s4LinComb e1 e2 e12 e21 i)^[n] (f b0 b1) z) W := fun e1 e2 e12 e21 i n f hf z hz => by
      rw [hLinFin e1 e2 e12 e21 i n _ _ (fun b0 _ w hw => Finset.analyticAt_fun_sum _ fun b1 _ => hf b0 b1 w hw) z hz]
      exact Finset.sum_congr rfl fun b0 _ => hLinFin e1 e2 e12 e21 i n _ _ (fun b1 _ => hf b0 b1) z hz
    have h0 := hpull c1 c2 c12 c21 0 a0 D0 hD_ana
    have h1 : Set.EqOn ((s4LinComb c1 c2 c12 c21 1)^[a1] ((s4LinComb c1 c2 c12 c21 0)^[a0]
          (fun z => ∑ b0 ∈ Finset.range (k - m + 1), ∑ b1 ∈ Finset.range (k - m + 1 - b0), D0 b0 b1 z)))
        (fun z => ∑ b0 ∈ Finset.range (k - m + 1), ∑ b1 ∈ Finset.range (k - m + 1 - b0),
          (s4LinComb c1 c2 c12 c21 1)^[a1] ((s4LinComb c1 c2 c12 c21 0)^[a0] (D0 b0 b1)) z) W := fun z hz =>
      (s4LinComb_iter_congr _ _ _ _ 1 a1 hW h0 hz).trans
        (hpull c1 c2 c12 c21 1 a1 (fun b0 b1 => (s4LinComb c1 c2 c12 c21 0)^[a0] (D0 b0 b1))
          (fun b0 b1 => s4LinComb_iter_analyticOnNhd _ _ _ _ 0 a0 (hD_ana b0 b1)) hz)
    have h2 := (s4LinComb_iter_congr _ _ _ _ 2 a2 hW h1 hx).trans
      (hpull c1 c2 c12 c21 2 a2 (fun b0 b1 => (s4LinComb c1 c2 c12 c21 1)^[a1] ((s4LinComb c1 c2 c12 c21 0)^[a0] (D0 b0 b1)))
        (fun b0 b1 => s4LinComb_iter_analyticOnNhd _ _ _ _ 1 a1
          (s4LinComb_iter_analyticOnNhd _ _ _ _ 0 a0 (hD_ana b0 b1))) hx)
    change ((f1MultiFact ![a0, a1, a2] : ℂ))⁻¹ *
        ((s4LinComb c1 c2 c12 c21 2)^[a2] ((s4LinComb c1 c2 c12 c21 1)^[a1] ((s4LinComb c1 c2 c12 c21 0)^[a0]
          (fun z => ∑ b0 ∈ Finset.range (k - m + 1), ∑ b1 ∈ Finset.range (k - m + 1 - b0), D0 b0 b1 z)))) x = _
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b0 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    set b2 := k - m - b0 - b1
    have hsm : ((s4LinComb c1 c2 c12 c21 2)^[a2] ((s4LinComb c1 c2 c12 c21 1)^[a1] ((s4LinComb c1 c2 c12 c21 0)^[a0]
        (fun z => ((f1MultiFact ![b0, b1, b2] : ℂ))⁻¹ *
          ((s4LinComb d1 d2 d12 d21 2)^[b2] ((s4LinComb d1 d2 d12 d21 1)^[b1] ((s4LinComb d1 d2 d12 d21 0)^[b0] H))) z)))) x =
        ((f1MultiFact ![b0, b1, b2] : ℂ))⁻¹ *
        ((s4LinComb c1 c2 c12 c21 2)^[a2] ((s4LinComb c1 c2 c12 c21 1)^[a1] ((s4LinComb c1 c2 c12 c21 0)^[a0]
          ((s4LinComb d1 d2 d12 d21 2)^[b2] ((s4LinComb d1 d2 d12 d21 1)^[b1] ((s4LinComb d1 d2 d12 d21 0)^[b0] H)))))) x := by
      have hdb := s4LinComb_iter_analyticOnNhd d1 d2 d12 d21 2 b2
        (s4LinComb_iter_analyticOnNhd d1 d2 d12 d21 1 b1 (s4LinComb_iter_analyticOnNhd d1 d2 d12 d21 0 b0 hH))
      have s0 := s4LinComb_iter_smul c1 c2 c12 c21 0 a0 ((f1MultiFact ![b0, b1, b2] : ℂ))⁻¹ hW hdb
      have s1 : Set.EqOn ((s4LinComb c1 c2 c12 c21 1)^[a1] ((s4LinComb c1 c2 c12 c21 0)^[a0] _))
          (fun z => ((f1MultiFact ![b0, b1, b2] : ℂ))⁻¹ *
            ((s4LinComb c1 c2 c12 c21 1)^[a1] ((s4LinComb c1 c2 c12 c21 0)^[a0] _)) z) W := fun z hz =>
        (s4LinComb_iter_congr _ _ _ _ 1 a1 hW s0 hz).trans
          (s4LinComb_iter_smul c1 c2 c12 c21 1 a1 _ hW (s4LinComb_iter_analyticOnNhd _ _ _ _ 0 a0 hdb) hz)
      exact (s4LinComb_iter_congr _ _ _ _ 2 a2 hW s1 hx).trans
        (s4LinComb_iter_smul c1 c2 c12 c21 2 a2 _ hW
          (s4LinComb_iter_analyticOnNhd _ _ _ _ 1 a1 (s4LinComb_iter_analyticOnNhd _ _ _ _ 0 a0 hdb)) hx)
    rw [hsm]
    simp only [G, f1MultiFact, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_mul, mul_inv]
    ring
  have hRHS : ∀ x ∈ W,
      s4ExpOp (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) k H x =
        ∑ n0 ∈ Finset.range (k + 1), ∑ n1 ∈ Finset.range (k + 1 - n0),
          ∑ a0 ∈ Finset.range (n0 + 1), ∑ a1 ∈ Finset.range (n1 + 1), ∑ a2 ∈ Finset.range (k - n0 - n1 + 1),
            G a0 a1 a2 (n0 - a0) (n1 - a1) (k - n0 - n1 - a2) x := by
    intro x hx
    unfold s4ExpOp f1MultiSum
    refine Finset.sum_congr rfl fun n0 _ => Finset.sum_congr rfl fun n1 _ => ?_
    dsimp only
    set n2 := k - n0 - n1
    have hA0 := s4LinComb_iter_analyticOnNhd (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) 0 n0 hH
    have hA1 := s4LinComb_iter_analyticOnNhd (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) 1 n1 hA0
    have hfac : ((f1MultiFact ![n0, n1, n2] : ℂ))⁻¹ =
        ((n0.factorial : ℂ))⁻¹ * (((n1.factorial : ℂ))⁻¹ * ((n2.factorial : ℂ))⁻¹) := by
      simp [f1MultiFact]; ring
    change ((f1MultiFact ![n0, n1, n2] : ℂ))⁻¹ *
        ((s4LinComb (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) 2)^[n2]
          ((s4LinComb (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) 1)^[n1]
            ((s4LinComb (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) 0)^[n0] H))) x = _
    rw [hfac, mul_assoc, mul_assoc, s4LinComb_binomial c1 c2 c12 c21 d1 d2 d12 d21 2 n2 hW hA1 x hx,
      Finset.mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    -- Expand `n1` then `n0` inside each `a2`, then commute all `c`'s left of `d`'s!
    have hstep2 : ∀ a2 ∈ Finset.range (n2 + 1),
        ((n0.factorial : ℂ))⁻¹ * (((n1.factorial : ℂ))⁻¹ *
          (((a2.factorial : ℂ))⁻¹ * (((n2 - a2).factorial : ℂ))⁻¹ *
            ((s4LinComb c1 c2 c12 c21 2)^[a2] ((s4LinComb d1 d2 d12 d21 2)^[n2 - a2]
              ((s4LinComb (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) 1)^[n1]
                ((s4LinComb (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) 0)^[n0] H)))) x)) =
        ∑ a0 ∈ Finset.range (n0 + 1), ∑ a1 ∈ Finset.range (n1 + 1),
          G a0 a1 a2 (n0 - a0) (n1 - a1) (n2 - a2) x := by
      intro a2 _
      have hcomm2 : ((s4LinComb c1 c2 c12 c21 2)^[a2] ((s4LinComb d1 d2 d12 d21 2)^[n2 - a2]
          ((s4LinComb (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) 1)^[n1]
            ((s4LinComb (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) 0)^[n0] H)))) x =
          ((s4LinComb (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) 1)^[n1]
            ((s4LinComb (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) 0)^[n0]
              ((s4LinComb c1 c2 c12 c21 2)^[a2] ((s4LinComb d1 d2 d12 d21 2)^[n2 - a2] H)))) x := by
        have cA := s4LinComb_iter_comm c1 c2 c12 c21 (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) 2 1 a2 n1 hW hA0
        have cB := s4LinComb_iter_comm d1 d2 d12 d21 (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) 2 1 (n2 - a2) n1 hW hA0
        have cC := s4LinComb_iter_comm c1 c2 c12 c21 (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) 2 0 a2 n0 hW
          (s4LinComb_iter_analyticOnNhd d1 d2 d12 d21 2 (n2 - a2) hH)
        have cD := s4LinComb_iter_comm d1 d2 d12 d21 (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) 2 0 (n2 - a2) n0 hW hH
        calc
          _ = ((s4LinComb c1 c2 c12 c21 2)^[a2] ((s4LinComb (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) 1)^[n1]
                ((s4LinComb d1 d2 d12 d21 2)^[n2 - a2]
                  ((s4LinComb (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) 0)^[n0] H)))) x :=
              s4LinComb_iter_congr _ _ _ _ 2 a2 hW cB hx
          _ = ((s4LinComb (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) 1)^[n1]
                ((s4LinComb c1 c2 c12 c21 2)^[a2] ((s4LinComb d1 d2 d12 d21 2)^[n2 - a2]
                  ((s4LinComb (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) 0)^[n0] H)))) x :=
              s4LinComb_iter_comm c1 c2 c12 c21 (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) 2 1 a2 n1 hW
                (s4LinComb_iter_analyticOnNhd _ _ _ _ 2 (n2 - a2) hA0) hx
          _ = ((s4LinComb (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) 1)^[n1]
                ((s4LinComb c1 c2 c12 c21 2)^[a2]
                  ((s4LinComb (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) 0)^[n0]
                    ((s4LinComb d1 d2 d12 d21 2)^[n2 - a2] H)))) x :=
              s4LinComb_iter_congr _ _ _ _ 1 n1 hW (s4LinComb_iter_congr _ _ _ _ 2 a2 hW cD) hx
          _ = _ := s4LinComb_iter_congr _ _ _ _ 1 n1 hW cC hx
      rw [hcomm2]
      set H2 := (s4LinComb c1 c2 c12 c21 2)^[a2] ((s4LinComb d1 d2 d12 d21 2)^[n2 - a2] H)
      have hH2 : AnalyticOnNhd ℂ H2 W :=
        s4LinComb_iter_analyticOnNhd _ _ _ _ 2 a2 (s4LinComb_iter_analyticOnNhd _ _ _ _ 2 (n2 - a2) hH)
      have hB1 := s4LinComb_binomial c1 c2 c12 c21 d1 d2 d12 d21 1 n1 hW
        (s4LinComb_iter_analyticOnNhd (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) 0 n0 hH2) x hx
      have hrear1 : ((n0.factorial : ℂ))⁻¹ * (((n1.factorial : ℂ))⁻¹ *
          (((a2.factorial : ℂ))⁻¹ * (((n2 - a2).factorial : ℂ))⁻¹ *
            ((s4LinComb (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) 1)^[n1]
              ((s4LinComb (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) 0)^[n0] H2)) x)) =
          ((a2.factorial : ℂ))⁻¹ * (((n2 - a2).factorial : ℂ))⁻¹ *
          (((n0.factorial : ℂ))⁻¹ * (((n1.factorial : ℂ))⁻¹ *
            ((s4LinComb (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) 1)^[n1]
              ((s4LinComb (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) 0)^[n0] H2)) x)) := by ring
      rw [hrear1, hB1, Finset.mul_sum, Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      -- Commute `1` past `0`, then expand `n0` by binomial:
      have hcomm1 : ((s4LinComb c1 c2 c12 c21 1)^[a1] ((s4LinComb d1 d2 d12 d21 1)^[n1 - a1]
          ((s4LinComb (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) 0)^[n0] H2))) x =
          ((s4LinComb (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) 0)^[n0]
            ((s4LinComb c1 c2 c12 c21 1)^[a1] ((s4LinComb d1 d2 d12 d21 1)^[n1 - a1] H2))) x :=
        (s4LinComb_iter_congr _ _ _ _ 1 a1 hW
          (s4LinComb_iter_comm d1 d2 d12 d21 (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) 1 0 (n1 - a1) n0 hW hH2) hx).trans
          (s4LinComb_iter_comm c1 c2 c12 c21 (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) 1 0 a1 n0 hW
            (s4LinComb_iter_analyticOnNhd _ _ _ _ 1 (n1 - a1) hH2) hx)
      rw [hcomm1]
      set H1 := (s4LinComb c1 c2 c12 c21 1)^[a1] ((s4LinComb d1 d2 d12 d21 1)^[n1 - a1] H2)
      have hH1 : AnalyticOnNhd ℂ H1 W :=
        s4LinComb_iter_analyticOnNhd _ _ _ _ 1 a1 (s4LinComb_iter_analyticOnNhd _ _ _ _ 1 (n1 - a1) hH2)
      have hB0 := s4LinComb_binomial c1 c2 c12 c21 d1 d2 d12 d21 0 n0 hW hH1 x hx
      have hrear0 : ((a2.factorial : ℂ))⁻¹ * (((n2 - a2).factorial : ℂ))⁻¹ *
          (((n0.factorial : ℂ))⁻¹ * (((a1.factorial : ℂ))⁻¹ * (((n1 - a1).factorial : ℂ))⁻¹ *
            ((s4LinComb (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) 0)^[n0] H1) x)) =
          ((a2.factorial : ℂ))⁻¹ * (((n2 - a2).factorial : ℂ))⁻¹ *
          (((a1.factorial : ℂ))⁻¹ * (((n1 - a1).factorial : ℂ))⁻¹) *
          (((n0.factorial : ℂ))⁻¹ * ((s4LinComb (c1 + d1) (c2 + d2) (c12 + d12) (c21 + d21) 0)^[n0] H1) x) := by ring
      rw [hrear0, hB0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a0 _ => ?_
      -- Finally sort `(c0, d0, c1, d1, c2, d2)` into `(c2, c1, c0, d2, d1, d0)` via `s4LinComb_iter_comm`:
      have hsort : ((s4LinComb c1 c2 c12 c21 0)^[a0] ((s4LinComb d1 d2 d12 d21 0)^[n0 - a0] H1)) x =
          ((s4LinComb c1 c2 c12 c21 2)^[a2] ((s4LinComb c1 c2 c12 c21 1)^[a1] ((s4LinComb c1 c2 c12 c21 0)^[a0]
            ((s4LinComb d1 d2 d12 d21 2)^[n2 - a2] ((s4LinComb d1 d2 d12 d21 1)^[n1 - a1]
              ((s4LinComb d1 d2 d12 d21 0)^[n0 - a0] H)))))) x := by
        have hD2 := s4LinComb_iter_analyticOnNhd d1 d2 d12 d21 2 (n2 - a2) hH
        have hD12 := s4LinComb_iter_analyticOnNhd d1 d2 d12 d21 1 (n1 - a1) hD2
        have hD012 := s4LinComb_iter_analyticOnNhd d1 d2 d12 d21 0 (n0 - a0) hD12
        have hH1_eq : Set.EqOn H1 ((s4LinComb c1 c2 c12 c21 2)^[a2] ((s4LinComb c1 c2 c12 c21 1)^[a1]
            ((s4LinComb d1 d2 d12 d21 2)^[n2 - a2] ((s4LinComb d1 d2 d12 d21 1)^[n1 - a1] H)))) W := fun z hz => by
          have s1 := s4LinComb_iter_comm d1 d2 d12 d21 c1 c2 c12 c21 1 2 (n1 - a1) a2 hW hD2
          have s2 := s4LinComb_iter_comm c1 c2 c12 c21 c1 c2 c12 c21 1 2 a1 a2 hW hD12
          have s3 := s4LinComb_iter_comm d1 d2 d12 d21 d1 d2 d12 d21 1 2 (n1 - a1) (n2 - a2) hW hH
          calc H1 z
              = ((s4LinComb c1 c2 c12 c21 1)^[a1] ((s4LinComb c1 c2 c12 c21 2)^[a2]
                  ((s4LinComb d1 d2 d12 d21 1)^[n1 - a1] ((s4LinComb d1 d2 d12 d21 2)^[n2 - a2] H)))) z :=
                s4LinComb_iter_congr _ _ _ _ 1 a1 hW s1 hz
            _ = ((s4LinComb c1 c2 c12 c21 2)^[a2] ((s4LinComb c1 c2 c12 c21 1)^[a1]
                  ((s4LinComb d1 d2 d12 d21 1)^[n1 - a1] ((s4LinComb d1 d2 d12 d21 2)^[n2 - a2] H)))) z := s2 hz
            _ = _ := s4LinComb_iter_congr _ _ _ _ 2 a2 hW (s4LinComb_iter_congr _ _ _ _ 1 a1 hW s3) hz
        have hD0_push : Set.EqOn ((s4LinComb d1 d2 d12 d21 0)^[n0 - a0] H1)
            ((s4LinComb c1 c2 c12 c21 2)^[a2] ((s4LinComb c1 c2 c12 c21 1)^[a1]
              ((s4LinComb d1 d2 d12 d21 2)^[n2 - a2] ((s4LinComb d1 d2 d12 d21 1)^[n1 - a1]
                ((s4LinComb d1 d2 d12 d21 0)^[n0 - a0] H))))) W := fun z hz => by
          have c1' := s4LinComb_iter_comm d1 d2 d12 d21 c1 c2 c12 c21 0 2 (n0 - a0) a2 hW
            (s4LinComb_iter_analyticOnNhd c1 c2 c12 c21 1 a1
              (s4LinComb_iter_analyticOnNhd d1 d2 d12 d21 2 (n2 - a2)
                (s4LinComb_iter_analyticOnNhd d1 d2 d12 d21 1 (n1 - a1) hH)))
          have c2' := s4LinComb_iter_comm d1 d2 d12 d21 c1 c2 c12 c21 0 1 (n0 - a0) a1 hW
            (s4LinComb_iter_analyticOnNhd d1 d2 d12 d21 2 (n2 - a2)
              (s4LinComb_iter_analyticOnNhd d1 d2 d12 d21 1 (n1 - a1) hH))
          have c3' := s4LinComb_iter_comm d1 d2 d12 d21 d1 d2 d12 d21 0 2 (n0 - a0) (n2 - a2) hW
            (s4LinComb_iter_analyticOnNhd d1 d2 d12 d21 1 (n1 - a1) hH)
          have c4' := s4LinComb_iter_comm d1 d2 d12 d21 d1 d2 d12 d21 0 1 (n0 - a0) (n1 - a1) hW hH
          calc ((s4LinComb d1 d2 d12 d21 0)^[n0 - a0] H1) z
              = ((s4LinComb d1 d2 d12 d21 0)^[n0 - a0]
                  ((s4LinComb c1 c2 c12 c21 2)^[a2] ((s4LinComb c1 c2 c12 c21 1)^[a1]
                    ((s4LinComb d1 d2 d12 d21 2)^[n2 - a2] ((s4LinComb d1 d2 d12 d21 1)^[n1 - a1] H))))) z :=
                s4LinComb_iter_congr _ _ _ _ 0 (n0 - a0) hW hH1_eq hz
            _ = ((s4LinComb c1 c2 c12 c21 2)^[a2] ((s4LinComb d1 d2 d12 d21 0)^[n0 - a0]
                  ((s4LinComb c1 c2 c12 c21 1)^[a1]
                    ((s4LinComb d1 d2 d12 d21 2)^[n2 - a2] ((s4LinComb d1 d2 d12 d21 1)^[n1 - a1] H))))) z := c1' hz
            _ = ((s4LinComb c1 c2 c12 c21 2)^[a2] ((s4LinComb c1 c2 c12 c21 1)^[a1]
                  ((s4LinComb d1 d2 d12 d21 0)^[n0 - a0]
                    ((s4LinComb d1 d2 d12 d21 2)^[n2 - a2] ((s4LinComb d1 d2 d12 d21 1)^[n1 - a1] H))))) z :=
                s4LinComb_iter_congr _ _ _ _ 2 a2 hW c2' hz
            _ = ((s4LinComb c1 c2 c12 c21 2)^[a2] ((s4LinComb c1 c2 c12 c21 1)^[a1]
                  ((s4LinComb d1 d2 d12 d21 2)^[n2 - a2] ((s4LinComb d1 d2 d12 d21 0)^[n0 - a0]
                    ((s4LinComb d1 d2 d12 d21 1)^[n1 - a1] H))))) z :=
                s4LinComb_iter_congr _ _ _ _ 2 a2 hW (s4LinComb_iter_congr _ _ _ _ 1 a1 hW c3') hz
            _ = _ :=
                s4LinComb_iter_congr _ _ _ _ 2 a2 hW
                  (s4LinComb_iter_congr _ _ _ _ 1 a1 hW (s4LinComb_iter_congr _ _ _ _ 2 (n2 - a2) hW c4')) hz
        have hD_fin := s4LinComb_iter_analyticOnNhd d1 d2 d12 d21 2 (n2 - a2)
          (s4LinComb_iter_analyticOnNhd d1 d2 d12 d21 1 (n1 - a1)
            (s4LinComb_iter_analyticOnNhd d1 d2 d12 d21 0 (n0 - a0) hH))
        calc ((s4LinComb c1 c2 c12 c21 0)^[a0] ((s4LinComb d1 d2 d12 d21 0)^[n0 - a0] H1)) x
            = ((s4LinComb c1 c2 c12 c21 0)^[a0]
                ((s4LinComb c1 c2 c12 c21 2)^[a2] ((s4LinComb c1 c2 c12 c21 1)^[a1] _))) x :=
              s4LinComb_iter_congr _ _ _ _ 0 a0 hW hD0_push hx
          _ = ((s4LinComb c1 c2 c12 c21 2)^[a2] ((s4LinComb c1 c2 c12 c21 0)^[a0]
                ((s4LinComb c1 c2 c12 c21 1)^[a1] _))) x :=
              s4LinComb_iter_comm c1 c2 c12 c21 c1 c2 c12 c21 0 2 a0 a2 hW
                (s4LinComb_iter_analyticOnNhd c1 c2 c12 c21 1 a1 hD_fin) hx
          _ = _ := s4LinComb_iter_congr _ _ _ _ 2 a2 hW
              (s4LinComb_iter_comm c1 c2 c12 c21 c1 c2 c12 c21 0 1 a0 a1 hW hD_fin) hx
      rw [hsort]; simp only [G]; ring
    rw [Finset.sum_congr rfl hstep2]
    rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a0 _ => ?_
    rw [Finset.sum_comm]
  -- Bijection between the two finite index sets of 6-tuples `(a0, a1, a2, b0, b1, b2)` with sum `k`:
  intro x hx
  rw [hLHS x hx, hRHS x hx]
  let S_all : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
    (Finset.range (k + 1) ×ˢ (Finset.range (k + 1) ×ˢ (Finset.range (k + 1) ×ˢ
      (Finset.range (k + 1) ×ˢ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)))))).filter
      fun t => t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2.1 + t.2.2.2.2.2 = k
  have h1 : (∑ m ∈ Finset.range (k + 1),
      ∑ a0 ∈ Finset.range (m + 1), ∑ a1 ∈ Finset.range (m + 1 - a0),
        ∑ b0 ∈ Finset.range (k - m + 1), ∑ b1 ∈ Finset.range (k - m + 1 - b0),
          G a0 a1 (m - a0 - a1) b0 b1 (k - m - b0 - b1) x) =
      ∑ t ∈ S_all, G t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2 x := by
    rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij
      (fun u _ => (u.1.1.1.2, u.1.1.2, u.1.1.1.1 - u.1.1.1.2 - u.1.1.2,
                   u.1.2, u.2, k - u.1.1.1.1 - u.1.2 - u.2)) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_sigma, Finset.mem_range] at hu
      simp only [S_all, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · intro u1 hu1 u2 hu2 heq
      simp only [Finset.mem_sigma, Finset.mem_range] at hu1 hu2
      simp only [Prod.mk.injEq] at heq
      rcases u1 with ⟨⟨⟨⟨m1, a01⟩, a11⟩, b01⟩, b11⟩
      rcases u2 with ⟨⟨⟨⟨m2, a02⟩, a12⟩, b02⟩, b12⟩
      simp only at hu1 hu2 heq
      have hm : m1 = m2 := by omega
      subst hm; rcases heq with ⟨rfl, rfl, _, rfl, rfl, _⟩; rfl
    · intro t ht
      simp only [S_all, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
      refine ⟨⟨⟨⟨⟨t.1 + t.2.1 + t.2.2.1, t.1⟩, t.2.1⟩, t.2.2.2.1⟩, t.2.2.2.2.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · ext <;> dsimp <;> omega
    · intro _ _; rfl
  have h2 : (∑ n0 ∈ Finset.range (k + 1), ∑ n1 ∈ Finset.range (k + 1 - n0),
      ∑ a0 ∈ Finset.range (n0 + 1), ∑ a1 ∈ Finset.range (n1 + 1), ∑ a2 ∈ Finset.range (k - n0 - n1 + 1),
        G a0 a1 a2 (n0 - a0) (n1 - a1) (k - n0 - n1 - a2) x) =
      ∑ t ∈ S_all, G t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2 x := by
    rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij
      (fun u _ => (u.1.1.2, u.1.2, u.2,
                   u.1.1.1.1 - u.1.1.2, u.1.1.1.2 - u.1.2, k - u.1.1.1.1 - u.1.1.1.2 - u.2)) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_sigma, Finset.mem_range] at hu
      simp only [S_all, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · intro u1 hu1 u2 hu2 heq
      simp only [Finset.mem_sigma, Finset.mem_range] at hu1 hu2
      simp only [Prod.mk.injEq] at heq
      rcases u1 with ⟨⟨⟨⟨n01, n11⟩, a01⟩, a11⟩, a21⟩
      rcases u2 with ⟨⟨⟨⟨n02, n12⟩, a02⟩, a12⟩, a22⟩
      simp only at hu1 hu2 heq
      have hn0 : n01 = n02 := by omega
      have hn1 : n11 = n12 := by omega
      subst hn0; subst hn1; rcases heq with ⟨rfl, rfl, rfl, _, _, _⟩; rfl
    · intro t ht
      simp only [S_all, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
      refine ⟨⟨⟨⟨⟨t.1 + t.2.2.2.1, t.2.1 + t.2.2.2.2.1⟩, t.1⟩, t.2.1⟩, t.2.2.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · ext <;> dsimp <;> omega
    · intro _ _; rfl
  rw [h1, h2]


private def s4Tensor (f g : F1PhasePt → ℂ) : S4PairPt → ℂ :=
  fun x => f x.1 * g x.2

private theorem s4Tensor_analyticOnNhd {U : Set F1PhasePt} {f g : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    AnalyticOnNhd ℂ (s4Tensor f g) (U ×ˢ U) := fun x hx =>
  ((hf x.1 hx.1).comp ((ContinuousLinearMap.fst ℂ F1PhasePt F1PhasePt).analyticAt x)).mul
    ((hg x.2 hx.2).comp ((ContinuousLinearMap.snd ℂ F1PhasePt F1PhasePt).analyticAt x))

private theorem s4PairD_fst_tensor (v : F1PhasePt) {U : Set F1PhasePt} {f g : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    Set.EqOn (s4PairD (v, 0) (s4Tensor f g)) (s4Tensor (s4DirD v f) g) (U ×ˢ U) := by
  intro x hx
  have hf' : HasFDerivAt (fun z : S4PairPt => f z.1)
      ((fderiv ℂ f x.1).comp (ContinuousLinearMap.fst ℂ F1PhasePt F1PhasePt)) x :=
    (hf x.1 hx.1).differentiableAt.hasFDerivAt.comp x
      (ContinuousLinearMap.fst ℂ F1PhasePt F1PhasePt).hasFDerivAt
  have hg' : HasFDerivAt (fun z : S4PairPt => g z.2)
      ((fderiv ℂ g x.2).comp (ContinuousLinearMap.snd ℂ F1PhasePt F1PhasePt)) x :=
    (hg x.2 hx.2).differentiableAt.hasFDerivAt.comp x
      (ContinuousLinearMap.snd ℂ F1PhasePt F1PhasePt).hasFDerivAt
  have hmul := hf'.mul hg'
  unfold s4PairD s4Tensor s4DirD
  change (fderiv ℂ ((fun z : S4PairPt => f z.1) * (fun z : S4PairPt => g z.2)) x) (v, 0) = _
  rw [hmul.fderiv]
  simp [mul_comm]

private theorem s4PairD_snd_tensor (v : F1PhasePt) {U : Set F1PhasePt} {f g : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    Set.EqOn (s4PairD (0, v) (s4Tensor f g)) (s4Tensor f (s4DirD v g)) (U ×ˢ U) := by
  intro x hx
  have hf' : HasFDerivAt (fun z : S4PairPt => f z.1)
      ((fderiv ℂ f x.1).comp (ContinuousLinearMap.fst ℂ F1PhasePt F1PhasePt)) x :=
    (hf x.1 hx.1).differentiableAt.hasFDerivAt.comp x
      (ContinuousLinearMap.fst ℂ F1PhasePt F1PhasePt).hasFDerivAt
  have hg' : HasFDerivAt (fun z : S4PairPt => g z.2)
      ((fderiv ℂ g x.2).comp (ContinuousLinearMap.snd ℂ F1PhasePt F1PhasePt)) x :=
    (hg x.2 hx.2).differentiableAt.hasFDerivAt.comp x
      (ContinuousLinearMap.snd ℂ F1PhasePt F1PhasePt).hasFDerivAt
  have hmul := hf'.mul hg'
  unfold s4PairD s4Tensor s4DirD
  change (fderiv ℂ ((fun z : S4PairPt => f z.1) * (fun z : S4PairPt => g z.2)) x) (0, v) = _
  rw [hmul.fderiv]
  simp

private theorem s4DirD_comm_iter (u v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    Set.EqOn (s4DirD u ((s4DirD v)^[n] f)) ((s4DirD v)^[n] (s4DirD u f)) U := by
  induction n generalizing f with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro q hq
    simp only [Function.iterate_succ_apply]
    have h1 := ih (s4DirD_analyticOnNhd v hf) hq
    have h2 : Set.EqOn (s4DirD u (s4DirD v f)) (s4DirD v (s4DirD u f)) U :=
      fun z hz => s4FDeriv_dir_comm u v hf hz
    exact h1.trans (s4DirD_iter_congr v n hU h2 hq)

private theorem s4DirD_iter_comm (u v : F1PhasePt) (m n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    Set.EqOn ((s4DirD u)^[m] ((s4DirD v)^[n] f)) ((s4DirD v)^[n] ((s4DirD u)^[m] f)) U := by
  induction m generalizing f with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro q hq
    simp only [Function.iterate_succ_apply]
    have h1 := s4DirD_iter_congr u m hU (s4DirD_comm_iter u v n hU hf) hq
    exact h1.trans (ih (s4DirD_analyticOnNhd u hf) hq)

private theorem s4IterP_iterY_comm (α β : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    Set.EqOn (f1IterY α (f1IterP β f)) (f1IterP β (f1IterY α f)) U := by
  have h1 : ∀ (v : F1PhasePt) (n : ℕ) (γ : Fin 3 → ℕ) (g : F1PhasePt → ℂ),
      AnalyticOnNhd ℂ g U →
      Set.EqOn ((s4DirD v)^[n] (f1IterP γ g)) (f1IterP γ ((s4DirD v)^[n] g)) U := by
    intro v n γ g hg q hq
    unfold f1IterP; simp only [s4DP_eq]
    have hg0 := s4DirD_iter_analyticOnNhd (s4DirP 0) (γ 0) hg
    have hg1 := s4DirD_iter_analyticOnNhd (s4DirP 1) (γ 1) hg0
    calc ((s4DirD v)^[n] ((s4DirD (s4DirP 2))^[γ 2] ((s4DirD (s4DirP 1))^[γ 1] ((s4DirD (s4DirP 0))^[γ 0] g)))) q
        = ((s4DirD (s4DirP 2))^[γ 2] ((s4DirD v)^[n] ((s4DirD (s4DirP 1))^[γ 1] ((s4DirD (s4DirP 0))^[γ 0] g)))) q :=
          s4DirD_iter_comm v (s4DirP 2) n (γ 2) hU hg1 hq
      _ = ((s4DirD (s4DirP 2))^[γ 2] ((s4DirD (s4DirP 1))^[γ 1] ((s4DirD v)^[n] ((s4DirD (s4DirP 0))^[γ 0] g)))) q :=
          s4DirD_iter_congr (s4DirP 2) (γ 2) hU (s4DirD_iter_comm v (s4DirP 1) n (γ 1) hU hg0) hq
      _ = ((s4DirD (s4DirP 2))^[γ 2] ((s4DirD (s4DirP 1))^[γ 1] ((s4DirD (s4DirP 0))^[γ 0] ((s4DirD v)^[n] g)))) q :=
          s4DirD_iter_congr (s4DirP 2) (γ 2) hU (s4DirD_iter_congr (s4DirP 1) (γ 1) hU
            (s4DirD_iter_comm v (s4DirP 0) n (γ 0) hU hg)) hq
  intro q hq
  unfold f1IterY; simp only [s4DY_eq]
  have hf0 := s4DirD_iter_analyticOnNhd (s4DirY 0) (α 0) hf
  have hf1 := s4DirD_iter_analyticOnNhd (s4DirY 1) (α 1) hf0
  calc ((s4DirD (s4DirY 2))^[α 2] ((s4DirD (s4DirY 1))^[α 1] ((s4DirD (s4DirY 0))^[α 0] (f1IterP β f)))) q
      = ((s4DirD (s4DirY 2))^[α 2] ((s4DirD (s4DirY 1))^[α 1] (f1IterP β ((s4DirD (s4DirY 0))^[α 0] f)))) q :=
        s4DirD_iter_congr (s4DirY 2) (α 2) hU (s4DirD_iter_congr (s4DirY 1) (α 1) hU
          (h1 (s4DirY 0) (α 0) β f hf)) hq
    _ = ((s4DirD (s4DirY 2))^[α 2] (f1IterP β ((s4DirD (s4DirY 1))^[α 1] ((s4DirD (s4DirY 0))^[α 0] f)))) q :=
        s4DirD_iter_congr (s4DirY 2) (α 2) hU (h1 (s4DirY 1) (α 1) β _ hf0) hq
    _ = f1IterP β ((s4DirD (s4DirY 2))^[α 2] ((s4DirD (s4DirY 1))^[α 1] ((s4DirD (s4DirY 0))^[α 0] f))) q :=
        h1 (s4DirY 2) (α 2) β _ hf1 hq

private theorem s4LinComb_c000_iter (c : ℂ) (i : Fin 3) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    Set.EqOn ((s4LinComb c 0 0 0 i)^[n] (s4Tensor f g))
      (fun x => c ^ n * ((s4DirD (s4DirP i))^[n] ((s4DirD (s4DirY i))^[n] f)) x.1 * g x.2) (U ×ˢ U) := by
  have hW : IsOpen (U ×ˢ U) := hU.prod hU
  induction n generalizing f with
  | zero => intro x _; simp [s4Tensor]
  | succ n ih =>
    intro x hx
    simp only [Function.iterate_succ_apply]
    have h1 : Set.EqOn (s4LinComb c 0 0 0 i (s4Tensor f g))
        (fun z => c * s4Tensor (s4DirD (s4DirP i) (s4DirD (s4DirY i) f)) g z) (U ×ˢ U) := by
      intro z hz
      unfold s4LinComb s4L1
      simp only [zero_mul, add_zero]
      rw [s4PairD_congr _ hW (s4PairD_fst_tensor (s4DirY i) hf hg) hz,
          s4PairD_fst_tensor (s4DirP i) (s4DirD_analyticOnNhd (s4DirY i) hf) hg hz]
    rw [s4LinComb_iter_congr _ _ _ _ i n hW h1 hx,
        s4LinComb_iter_smul _ _ _ _ i n c hW
          (s4Tensor_analyticOnNhd (s4DirD_analyticOnNhd _ (s4DirD_analyticOnNhd _ hf)) hg) hx]
    dsimp only
    rw [ih (s4DirD_analyticOnNhd _ (s4DirD_analyticOnNhd _ hf)) hx]
    dsimp only
    have hcomm : ((s4DirD (s4DirP i))^[n] ((s4DirD (s4DirY i))^[n] (s4DirD (s4DirP i) (s4DirD (s4DirY i) f)))) x.1 =
        ((s4DirD (s4DirP i))^[n + 1] ((s4DirD (s4DirY i))^[n + 1] f)) x.1 := by
      have hA := s4DirD_iter_congr (s4DirP i) n hU
        (s4DirD_comm_iter (s4DirP i) (s4DirY i) n hU (s4DirD_analyticOnNhd (s4DirY i) hf)).symm hx.1
      rw [hA]
      simp only [Function.iterate_succ_apply]
    rw [hcomm]; simp only [Function.iterate_succ_apply, pow_succ]; ring

private theorem s4LinComb_0c00_iter (c : ℂ) (i : Fin 3) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    Set.EqOn ((s4LinComb 0 c 0 0 i)^[n] (s4Tensor f g))
      (fun x => c ^ n * f x.1 * ((s4DirD (s4DirP i))^[n] ((s4DirD (s4DirY i))^[n] g)) x.2) (U ×ˢ U) := by
  have hW : IsOpen (U ×ˢ U) := hU.prod hU
  induction n generalizing g with
  | zero => intro x _; simp [s4Tensor]
  | succ n ih =>
    intro x hx
    simp only [Function.iterate_succ_apply]
    have h1 : Set.EqOn (s4LinComb 0 c 0 0 i (s4Tensor f g))
        (fun z => c * s4Tensor f (s4DirD (s4DirP i) (s4DirD (s4DirY i) g)) z) (U ×ˢ U) := by
      intro z hz
      unfold s4LinComb s4L2
      simp only [zero_mul, zero_add, add_zero]
      rw [s4PairD_congr _ hW (s4PairD_snd_tensor (s4DirY i) hf hg) hz,
          s4PairD_snd_tensor (s4DirP i) hf (s4DirD_analyticOnNhd (s4DirY i) hg) hz]
    rw [s4LinComb_iter_congr _ _ _ _ i n hW h1 hx,
        s4LinComb_iter_smul _ _ _ _ i n c hW
          (s4Tensor_analyticOnNhd hf (s4DirD_analyticOnNhd _ (s4DirD_analyticOnNhd _ hg))) hx]
    dsimp only
    rw [ih (s4DirD_analyticOnNhd _ (s4DirD_analyticOnNhd _ hg)) hx]
    dsimp only
    have hcomm : ((s4DirD (s4DirP i))^[n] ((s4DirD (s4DirY i))^[n] (s4DirD (s4DirP i) (s4DirD (s4DirY i) g)))) x.2 =
        ((s4DirD (s4DirP i))^[n + 1] ((s4DirD (s4DirY i))^[n + 1] g)) x.2 := by
      have hA := s4DirD_iter_congr (s4DirP i) n hU
        (s4DirD_comm_iter (s4DirP i) (s4DirY i) n hU (s4DirD_analyticOnNhd (s4DirY i) hg)).symm hx.2
      rw [hA]
      simp only [Function.iterate_succ_apply]
    rw [hcomm]; simp only [Function.iterate_succ_apply, pow_succ]; ring

private theorem s4LinComb_00c0_iter (c : ℂ) (i : Fin 3) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    Set.EqOn ((s4LinComb 0 0 c 0 i)^[n] (s4Tensor f g))
      (fun x => c ^ n * ((s4DirD (s4DirP i))^[n] f) x.1 * ((s4DirD (s4DirY i))^[n] g) x.2) (U ×ˢ U) := by
  have hW : IsOpen (U ×ˢ U) := hU.prod hU
  induction n generalizing f g with
  | zero => intro x _; simp [s4Tensor]
  | succ n ih =>
    intro x hx
    simp only [Function.iterate_succ_apply]
    have h1 : Set.EqOn (s4LinComb 0 0 c 0 i (s4Tensor f g))
        (fun z => c * s4Tensor (s4DirD (s4DirP i) f) (s4DirD (s4DirY i) g) z) (U ×ˢ U) := by
      intro z hz
      unfold s4LinComb s4L12
      simp only [zero_mul, zero_add, add_zero]
      rw [s4PairD_congr _ hW (s4PairD_snd_tensor (s4DirY i) hf hg) hz,
          s4PairD_fst_tensor (s4DirP i) hf (s4DirD_analyticOnNhd (s4DirY i) hg) hz]
    rw [s4LinComb_iter_congr _ _ _ _ i n hW h1 hx,
        s4LinComb_iter_smul _ _ _ _ i n c hW
          (s4Tensor_analyticOnNhd (s4DirD_analyticOnNhd _ hf) (s4DirD_analyticOnNhd _ hg)) hx]
    dsimp only
    rw [ih (s4DirD_analyticOnNhd _ hf) (s4DirD_analyticOnNhd _ hg) hx]
    rw [pow_succ]; ring

private theorem s4LinComb_000c_iter (c : ℂ) (i : Fin 3) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    Set.EqOn ((s4LinComb 0 0 0 c i)^[n] (s4Tensor f g))
      (fun x => c ^ n * ((s4DirD (s4DirY i))^[n] f) x.1 * ((s4DirD (s4DirP i))^[n] g) x.2) (U ×ˢ U) := by
  have hW : IsOpen (U ×ˢ U) := hU.prod hU
  induction n generalizing f g with
  | zero => intro x _; simp [s4Tensor]
  | succ n ih =>
    intro x hx
    simp only [Function.iterate_succ_apply]
    have h1 : Set.EqOn (s4LinComb 0 0 0 c i (s4Tensor f g))
        (fun z => c * s4Tensor (s4DirD (s4DirY i) f) (s4DirD (s4DirP i) g) z) (U ×ˢ U) := by
      intro z hz
      unfold s4LinComb s4L21
      simp only [zero_mul, zero_add, add_zero]
      rw [s4PairD_congr _ hW (s4PairD_snd_tensor (s4DirP i) hf hg) hz,
          s4PairD_fst_tensor (s4DirY i) hf (s4DirD_analyticOnNhd (s4DirP i) hg) hz]
    rw [s4LinComb_iter_congr _ _ _ _ i n hW h1 hx,
        s4LinComb_iter_smul _ _ _ _ i n c hW
          (s4Tensor_analyticOnNhd (s4DirD_analyticOnNhd _ hf) (s4DirD_analyticOnNhd _ hg)) hx]
    dsimp only
    rw [ih (s4DirD_analyticOnNhd _ hf) (s4DirD_analyticOnNhd _ hg) hx]
    rw [pow_succ]; ring

private theorem s4ExpOp_c000_tensor (c : ℂ) (k : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    Set.EqOn (s4ExpOp c 0 0 0 k (s4Tensor f g))
      (fun x => (f1MultiSum k fun α => (c ^ k * ((f1MultiFact α : ℂ))⁻¹) * f1IterP α (f1IterY α f) x.1) * g x.2)
      (U ×ˢ U) := by
  have hW : IsOpen (U ×ˢ U) := hU.prod hU
  intro x hx
  dsimp only
  unfold s4ExpOp f1MultiSum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a0 ha0 => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a1 ha1 => ?_
  dsimp only
  set α : Fin 3 → ℕ := ![a0, a1, k - a0 - a1]
  have hlen : α 0 + α 1 + α 2 = k := by
    have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
  set f0 := (s4DirD (s4DirP 0))^[α 0] ((s4DirD (s4DirY 0))^[α 0] f)
  set f1 := (s4DirD (s4DirP 1))^[α 1] ((s4DirD (s4DirY 1))^[α 1] f0)
  have hf0 : AnalyticOnNhd ℂ f0 U := s4DirD_iter_analyticOnNhd _ _ (s4DirD_iter_analyticOnNhd _ _ hf)
  have hf1 : AnalyticOnNhd ℂ f1 U := s4DirD_iter_analyticOnNhd _ _ (s4DirD_iter_analyticOnNhd _ _ hf0)
  have e0 : Set.EqOn ((s4LinComb c 0 0 0 0)^[α 0] (s4Tensor f g))
      (fun z => c ^ α 0 * s4Tensor f0 g z) (U ×ˢ U) := fun z hz => by
    rw [s4LinComb_c000_iter c 0 (α 0) hU hf hg hz]; simp [s4Tensor, f0, mul_assoc]
  have e1 : Set.EqOn ((s4LinComb c 0 0 0 1)^[α 1] ((s4LinComb c 0 0 0 0)^[α 0] (s4Tensor f g)))
      (fun z => (c ^ α 0 * c ^ α 1) * s4Tensor f1 g z) (U ×ˢ U) := fun z hz => by
    rw [s4LinComb_iter_congr _ _ _ _ 1 (α 1) hW e0 hz,
        s4LinComb_iter_smul _ _ _ _ 1 (α 1) (c ^ α 0) hW (s4Tensor_analyticOnNhd hf0 hg) hz]
    dsimp only
    rw [s4LinComb_c000_iter c 1 (α 1) hU hf0 hg hz]
    simp [s4Tensor, f1]; ring
  rw [s4LinComb_iter_congr _ _ _ _ 2 (α 2) hW e1 hx,
      s4LinComb_iter_smul _ _ _ _ 2 (α 2) (c ^ α 0 * c ^ α 1) hW (s4Tensor_analyticOnNhd hf1 hg) hx]
  dsimp only
  rw [s4LinComb_c000_iter c 2 (α 2) hU hf1 hg hx]
  dsimp only
  have hsort : ((s4DirD (s4DirP 2))^[α 2] ((s4DirD (s4DirY 2))^[α 2] f1)) x.1 = f1IterP α (f1IterY α f) x.1 := by
    unfold f1IterP f1IterY; simp only [s4DY_eq, s4DP_eq]
    have hY0 := s4DirD_iter_analyticOnNhd (s4DirY 0) (α 0) hf
    have hY1 := s4DirD_iter_analyticOnNhd (s4DirY 1) (α 1) hY0
    have hY2 := s4DirD_iter_analyticOnNhd (s4DirY 2) (α 2) hY1
    have hP0 := s4DirD_iter_analyticOnNhd (s4DirP 0) (α 0) hY2
    have s1 : Set.EqOn f1 ((s4DirD (s4DirP 1))^[α 1] ((s4DirD (s4DirP 0))^[α 0]
        ((s4DirD (s4DirY 1))^[α 1] ((s4DirD (s4DirY 0))^[α 0] f)))) U := fun z hz => by
      dsimp only [f1, f0]
      exact s4DirD_iter_congr (s4DirP 1) (α 1) hU (s4DirD_iter_comm (s4DirY 1) (s4DirP 0) (α 1) (α 0) hU hY0) hz
    have s2 : Set.EqOn ((s4DirD (s4DirY 2))^[α 2] f1)
        ((s4DirD (s4DirP 1))^[α 1] ((s4DirD (s4DirP 0))^[α 0]
          ((s4DirD (s4DirY 2))^[α 2] ((s4DirD (s4DirY 1))^[α 1] ((s4DirD (s4DirY 0))^[α 0] f))))) U := fun z hz => by
      rw [s4DirD_iter_congr (s4DirY 2) (α 2) hU s1 hz]
      have c1 := s4DirD_iter_comm (s4DirY 2) (s4DirP 1) (α 2) (α 1) hU
        (s4DirD_iter_analyticOnNhd (s4DirP 0) (α 0) hY1) hz
      rw [c1]
      exact s4DirD_iter_congr (s4DirP 1) (α 1) hU (s4DirD_iter_comm (s4DirY 2) (s4DirP 0) (α 2) (α 0) hU hY1) hz
    exact s4DirD_iter_congr (s4DirP 2) (α 2) hU s2 hx.1
  rw [hsort]
  have hcpow : c ^ α 0 * c ^ α 1 * c ^ α 2 = c ^ k := by rw [← pow_add, ← pow_add, hlen]
  calc ((f1MultiFact α : ℂ))⁻¹ * (c ^ α 0 * c ^ α 1 * (c ^ α 2 * f1IterP α (f1IterY α f) x.1 * g x.2))
      = ((c ^ α 0 * c ^ α 1 * c ^ α 2) * ((f1MultiFact α : ℂ))⁻¹) * f1IterP α (f1IterY α f) x.1 * g x.2 := by ring
    _ = _ := by rw [hcpow]

private theorem s4ExpOp_0c00_tensor (c : ℂ) (k : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    Set.EqOn (s4ExpOp 0 c 0 0 k (s4Tensor f g))
      (fun x => f x.1 * (f1MultiSum k fun α => (c ^ k * ((f1MultiFact α : ℂ))⁻¹) * f1IterP α (f1IterY α g) x.2))
      (U ×ˢ U) := by
  have hW : IsOpen (U ×ˢ U) := hU.prod hU
  intro x hx
  dsimp only
  unfold s4ExpOp f1MultiSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a0 ha0 => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a1 ha1 => ?_
  dsimp only
  set α : Fin 3 → ℕ := ![a0, a1, k - a0 - a1]
  have hlen : α 0 + α 1 + α 2 = k := by
    have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
  set g0 := (s4DirD (s4DirP 0))^[α 0] ((s4DirD (s4DirY 0))^[α 0] g)
  set g1 := (s4DirD (s4DirP 1))^[α 1] ((s4DirD (s4DirY 1))^[α 1] g0)
  have hg0 : AnalyticOnNhd ℂ g0 U := s4DirD_iter_analyticOnNhd _ _ (s4DirD_iter_analyticOnNhd _ _ hg)
  have hg1 : AnalyticOnNhd ℂ g1 U := s4DirD_iter_analyticOnNhd _ _ (s4DirD_iter_analyticOnNhd _ _ hg0)
  have e0 : Set.EqOn ((s4LinComb 0 c 0 0 0)^[α 0] (s4Tensor f g))
      (fun z => c ^ α 0 * s4Tensor f g0 z) (U ×ˢ U) := fun z hz => by
    rw [s4LinComb_0c00_iter c 0 (α 0) hU hf hg hz]; simp [s4Tensor, g0, mul_assoc]
  have e1 : Set.EqOn ((s4LinComb 0 c 0 0 1)^[α 1] ((s4LinComb 0 c 0 0 0)^[α 0] (s4Tensor f g)))
      (fun z => (c ^ α 0 * c ^ α 1) * s4Tensor f g1 z) (U ×ˢ U) := fun z hz => by
    rw [s4LinComb_iter_congr _ _ _ _ 1 (α 1) hW e0 hz,
        s4LinComb_iter_smul _ _ _ _ 1 (α 1) (c ^ α 0) hW (s4Tensor_analyticOnNhd hf hg0) hz]
    dsimp only
    rw [s4LinComb_0c00_iter c 1 (α 1) hU hf hg0 hz]
    simp [s4Tensor, g1]; ring
  rw [s4LinComb_iter_congr _ _ _ _ 2 (α 2) hW e1 hx,
      s4LinComb_iter_smul _ _ _ _ 2 (α 2) (c ^ α 0 * c ^ α 1) hW (s4Tensor_analyticOnNhd hf hg1) hx]
  dsimp only
  rw [s4LinComb_0c00_iter c 2 (α 2) hU hf hg1 hx]
  dsimp only
  have hsort : ((s4DirD (s4DirP 2))^[α 2] ((s4DirD (s4DirY 2))^[α 2] g1)) x.2 = f1IterP α (f1IterY α g) x.2 := by
    unfold f1IterP f1IterY; simp only [s4DY_eq, s4DP_eq]
    have hY0 := s4DirD_iter_analyticOnNhd (s4DirY 0) (α 0) hg
    have hY1 := s4DirD_iter_analyticOnNhd (s4DirY 1) (α 1) hY0
    have s1 : Set.EqOn g1 ((s4DirD (s4DirP 1))^[α 1] ((s4DirD (s4DirP 0))^[α 0]
        ((s4DirD (s4DirY 1))^[α 1] ((s4DirD (s4DirY 0))^[α 0] g)))) U := fun z hz => by
      dsimp only [g1, g0]
      exact s4DirD_iter_congr (s4DirP 1) (α 1) hU (s4DirD_iter_comm (s4DirY 1) (s4DirP 0) (α 1) (α 0) hU hY0) hz
    have s2 : Set.EqOn ((s4DirD (s4DirY 2))^[α 2] g1)
        ((s4DirD (s4DirP 1))^[α 1] ((s4DirD (s4DirP 0))^[α 0]
          ((s4DirD (s4DirY 2))^[α 2] ((s4DirD (s4DirY 1))^[α 1] ((s4DirD (s4DirY 0))^[α 0] g))))) U := fun z hz => by
      rw [s4DirD_iter_congr (s4DirY 2) (α 2) hU s1 hz]
      have c1 := s4DirD_iter_comm (s4DirY 2) (s4DirP 1) (α 2) (α 1) hU
        (s4DirD_iter_analyticOnNhd (s4DirP 0) (α 0) hY1) hz
      rw [c1]
      exact s4DirD_iter_congr (s4DirP 1) (α 1) hU (s4DirD_iter_comm (s4DirY 2) (s4DirP 0) (α 2) (α 0) hU hY1) hz
    exact s4DirD_iter_congr (s4DirP 2) (α 2) hU s2 hx.2
  rw [hsort]
  have hcpow : c ^ α 0 * c ^ α 1 * c ^ α 2 = c ^ k := by rw [← pow_add, ← pow_add, hlen]
  calc ((f1MultiFact α : ℂ))⁻¹ * (c ^ α 0 * c ^ α 1 * (c ^ α 2 * f x.1 * f1IterP α (f1IterY α g) x.2))
      = f x.1 * (((c ^ α 0 * c ^ α 1 * c ^ α 2) * ((f1MultiFact α : ℂ))⁻¹) * f1IterP α (f1IterY α g) x.2) := by ring
    _ = _ := by rw [hcpow]

private theorem s4ExpOp_00c0_tensor (c : ℂ) (k : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    Set.EqOn (s4ExpOp 0 0 c 0 k (s4Tensor f g))
      (fun x => f1MultiSum k fun α => (c ^ k * ((f1MultiFact α : ℂ))⁻¹) * f1IterP α f x.1 * f1IterY α g x.2)
      (U ×ˢ U) := by
  have hW : IsOpen (U ×ˢ U) := hU.prod hU
  intro x hx
  unfold s4ExpOp f1MultiSum
  refine Finset.sum_congr rfl fun a0 ha0 => Finset.sum_congr rfl fun a1 ha1 => ?_
  dsimp only
  set α : Fin 3 → ℕ := ![a0, a1, k - a0 - a1]
  have hlen : α 0 + α 1 + α 2 = k := by
    have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
  set f0 := (s4DirD (s4DirP 0))^[α 0] f
  set g0 := (s4DirD (s4DirY 0))^[α 0] g
  set f1 := (s4DirD (s4DirP 1))^[α 1] f0
  set g1 := (s4DirD (s4DirY 1))^[α 1] g0
  have hf0 : AnalyticOnNhd ℂ f0 U := s4DirD_iter_analyticOnNhd _ _ hf
  have hg0 : AnalyticOnNhd ℂ g0 U := s4DirD_iter_analyticOnNhd _ _ hg
  have hf1 : AnalyticOnNhd ℂ f1 U := s4DirD_iter_analyticOnNhd _ _ hf0
  have hg1 : AnalyticOnNhd ℂ g1 U := s4DirD_iter_analyticOnNhd _ _ hg0
  have e0 : Set.EqOn ((s4LinComb 0 0 c 0 0)^[α 0] (s4Tensor f g))
      (fun z => c ^ α 0 * s4Tensor f0 g0 z) (U ×ˢ U) := fun z hz => by
    rw [s4LinComb_00c0_iter c 0 (α 0) hU hf hg hz]; simp [s4Tensor, f0, g0, mul_assoc]
  have e1 : Set.EqOn ((s4LinComb 0 0 c 0 1)^[α 1] ((s4LinComb 0 0 c 0 0)^[α 0] (s4Tensor f g)))
      (fun z => (c ^ α 0 * c ^ α 1) * s4Tensor f1 g1 z) (U ×ˢ U) := fun z hz => by
    rw [s4LinComb_iter_congr _ _ _ _ 1 (α 1) hW e0 hz,
        s4LinComb_iter_smul _ _ _ _ 1 (α 1) (c ^ α 0) hW (s4Tensor_analyticOnNhd hf0 hg0) hz]
    dsimp only
    rw [s4LinComb_00c0_iter c 1 (α 1) hU hf0 hg0 hz]
    simp [s4Tensor, f1, g1]; ring
  rw [s4LinComb_iter_congr _ _ _ _ 2 (α 2) hW e1 hx,
      s4LinComb_iter_smul _ _ _ _ 2 (α 2) (c ^ α 0 * c ^ α 1) hW (s4Tensor_analyticOnNhd hf1 hg1) hx]
  dsimp only
  rw [s4LinComb_00c0_iter c 2 (α 2) hU hf1 hg1 hx]
  dsimp only
  have hcpow : c ^ α 0 * c ^ α 1 * c ^ α 2 = c ^ k := by rw [← pow_add, ← pow_add, hlen]
  have hP : ((s4DirD (s4DirP 2))^[α 2] f1) x.1 = f1IterP α f x.1 := rfl
  have hY : ((s4DirD (s4DirY 2))^[α 2] g1) x.2 = f1IterY α g x.2 := rfl
  rw [hP, hY]
  calc ((f1MultiFact α : ℂ))⁻¹ * (c ^ α 0 * c ^ α 1 * (c ^ α 2 * f1IterP α f x.1 * f1IterY α g x.2))
      = ((c ^ α 0 * c ^ α 1 * c ^ α 2) * ((f1MultiFact α : ℂ))⁻¹) * f1IterP α f x.1 * f1IterY α g x.2 := by ring
    _ = _ := by rw [hcpow]

private theorem s4ExpOp_000c_tensor (c : ℂ) (k : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    Set.EqOn (s4ExpOp 0 0 0 c k (s4Tensor f g))
      (fun x => f1MultiSum k fun α => (c ^ k * ((f1MultiFact α : ℂ))⁻¹) * f1IterY α f x.1 * f1IterP α g x.2)
      (U ×ˢ U) := by
  have hW : IsOpen (U ×ˢ U) := hU.prod hU
  intro x hx
  unfold s4ExpOp f1MultiSum
  refine Finset.sum_congr rfl fun a0 ha0 => Finset.sum_congr rfl fun a1 ha1 => ?_
  dsimp only
  set α : Fin 3 → ℕ := ![a0, a1, k - a0 - a1]
  have hlen : α 0 + α 1 + α 2 = k := by
    have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
  set f0 := (s4DirD (s4DirY 0))^[α 0] f
  set g0 := (s4DirD (s4DirP 0))^[α 0] g
  set f1 := (s4DirD (s4DirY 1))^[α 1] f0
  set g1 := (s4DirD (s4DirP 1))^[α 1] g0
  have hf0 : AnalyticOnNhd ℂ f0 U := s4DirD_iter_analyticOnNhd _ _ hf
  have hg0 : AnalyticOnNhd ℂ g0 U := s4DirD_iter_analyticOnNhd _ _ hg
  have hf1 : AnalyticOnNhd ℂ f1 U := s4DirD_iter_analyticOnNhd _ _ hf0
  have hg1 : AnalyticOnNhd ℂ g1 U := s4DirD_iter_analyticOnNhd _ _ hg0
  have e0 : Set.EqOn ((s4LinComb 0 0 0 c 0)^[α 0] (s4Tensor f g))
      (fun z => c ^ α 0 * s4Tensor f0 g0 z) (U ×ˢ U) := fun z hz => by
    rw [s4LinComb_000c_iter c 0 (α 0) hU hf hg hz]; simp [s4Tensor, f0, g0, mul_assoc]
  have e1 : Set.EqOn ((s4LinComb 0 0 0 c 1)^[α 1] ((s4LinComb 0 0 0 c 0)^[α 0] (s4Tensor f g)))
      (fun z => (c ^ α 0 * c ^ α 1) * s4Tensor f1 g1 z) (U ×ˢ U) := fun z hz => by
    rw [s4LinComb_iter_congr _ _ _ _ 1 (α 1) hW e0 hz,
        s4LinComb_iter_smul _ _ _ _ 1 (α 1) (c ^ α 0) hW (s4Tensor_analyticOnNhd hf0 hg0) hz]
    dsimp only
    rw [s4LinComb_000c_iter c 1 (α 1) hU hf0 hg0 hz]
    simp [s4Tensor, f1, g1]; ring
  rw [s4LinComb_iter_congr _ _ _ _ 2 (α 2) hW e1 hx,
      s4LinComb_iter_smul _ _ _ _ 2 (α 2) (c ^ α 0 * c ^ α 1) hW (s4Tensor_analyticOnNhd hf1 hg1) hx]
  dsimp only
  rw [s4LinComb_000c_iter c 2 (α 2) hU hf1 hg1 hx]
  dsimp only
  have hcpow : c ^ α 0 * c ^ α 1 * c ^ α 2 = c ^ k := by rw [← pow_add, ← pow_add, hlen]
  have hY : ((s4DirD (s4DirY 2))^[α 2] f1) x.1 = f1IterY α f x.1 := rfl
  have hP : ((s4DirD (s4DirP 2))^[α 2] g1) x.2 = f1IterP α g x.2 := rfl
  rw [hY, hP]
  calc ((f1MultiFact α : ℂ))⁻¹ * (c ^ α 0 * c ^ α 1 * (c ^ α 2 * f1IterY α f x.1 * f1IterP α g x.2))
      = ((c ^ α 0 * c ^ α 1 * c ^ α 2) * ((f1MultiFact α : ℂ))⁻¹) * f1IterY α f x.1 * f1IterP α g x.2 := by ring
    _ = _ := by rw [hcpow]

private theorem s4Diag_dirD (v : F1PhasePt) {U : Set F1PhasePt} {H : S4PairPt → ℂ}
    (hH : AnalyticOnNhd ℂ H (U ×ˢ U)) :
    ∀ q ∈ U, s4DirD v (fun z => H (z, z)) q = s4PairD (v, 0) H (q, q) + s4PairD (0, v) H (q, q) := by
  intro q hq
  let diag : F1PhasePt →L[ℂ] S4PairPt :=
    (ContinuousLinearMap.id ℂ F1PhasePt).prod (ContinuousLinearMap.id ℂ F1PhasePt)
  have hcomp := (hH (q, q) ⟨hq, hq⟩).differentiableAt.hasFDerivAt.comp (f := diag) q diag.hasFDerivAt
  unfold s4DirD s4PairD
  change fderiv ℂ (H ∘ diag) q v = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hv : diag v = (v, 0) + (0, v) := by ext <;> simp [diag]
  rw [hv, map_add]

private theorem s4Diag_linComb (c : ℂ) (i : Fin 3) {U : Set F1PhasePt} (hU : IsOpen U)
    {H : S4PairPt → ℂ} (hH : AnalyticOnNhd ℂ H (U ×ˢ U)) :
    ∀ q ∈ U, c * s4DirD (s4DirP i) (s4DirD (s4DirY i) (fun z => H (z, z))) q =
      s4LinComb c c c c i H (q, q) := by
  intro q hq
  have hEq : Set.EqOn (s4DirD (s4DirY i) (fun z => H (z, z)))
      (fun z => s4PairD (s4DirY i, 0) H (z, z) + s4PairD (0, s4DirY i) H (z, z)) U :=
    s4Diag_dirD (s4DirY i) hH
  rw [s4DirD_congr (s4DirP i) hU hEq hq]
  have hH1 := s4PairD_analyticOnNhd (s4DirY i, 0) hH
  have hH2 := s4PairD_analyticOnNhd (0, s4DirY i) hH
  let diag : F1PhasePt →L[ℂ] S4PairPt :=
    (ContinuousLinearMap.id ℂ F1PhasePt).prod (ContinuousLinearMap.id ℂ F1PhasePt)
  have ha1 : AnalyticAt ℂ (fun z => s4PairD (s4DirY i, 0) H (z, z)) q := (hH1 (q, q) ⟨hq, hq⟩).comp (f := diag) (diag.analyticAt q)
  have ha2 : AnalyticAt ℂ (fun z => s4PairD (0, s4DirY i) H (z, z)) q := (hH2 (q, q) ⟨hq, hq⟩).comp (f := diag) (diag.analyticAt q)
  rw [s4DirD_add (s4DirP i) ha1 ha2, s4Diag_dirD (s4DirP i) hH1 q hq, s4Diag_dirD (s4DirP i) hH2 q hq]
  have hcomm : s4PairD (0, s4DirP i) (s4PairD (s4DirY i, 0) H) (q, q) =
      s4PairD (s4DirY i, 0) (s4PairD (0, s4DirP i) H) (q, q) :=
    s4FDeriv_dir_comm (0, s4DirP i) (s4DirY i, 0) hH ⟨hq, hq⟩
  rw [hcomm]
  unfold s4LinComb s4L1 s4L2 s4L12 s4L21
  ring

private theorem s4Diag_linComb_iter (c : ℂ) (i : Fin 3) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {H : S4PairPt → ℂ} (hH : AnalyticOnNhd ℂ H (U ×ˢ U)) :
    ∀ q ∈ U, c ^ n * ((s4DirD (s4DirP i))^[n] ((s4DirD (s4DirY i))^[n] (fun z => H (z, z)))) q =
      ((s4LinComb c c c c i)^[n] H) (q, q) := by
  induction n generalizing H with
  | zero => intro q _; simp
  | succ n ih =>
    intro q hq
    simp only [Function.iterate_succ_apply]
    have hH1 := s4LinComb_analyticOnNhd c c c c i hH
    rw [← ih hH1 q hq]
    have hEq : Set.EqOn (fun z => s4LinComb c c c c i H (z, z))
        (fun z => c * s4DirD (s4DirP i) (s4DirD (s4DirY i) (fun w => H (w, w))) z) U :=
      fun z hz => (s4Diag_linComb c i hU hH z hz).symm
    let diag : F1PhasePt →L[ℂ] S4PairPt :=
      (ContinuousLinearMap.id ℂ F1PhasePt).prod (ContinuousLinearMap.id ℂ F1PhasePt)
    have hdiag : AnalyticOnNhd ℂ (fun w => H (w, w)) U := fun z hz => (hH (z, z) ⟨hz, hz⟩).comp (f := diag) (diag.analyticAt z)
    have hDPY : AnalyticOnNhd ℂ (s4DirD (s4DirP i) (s4DirD (s4DirY i) (fun w => H (w, w)))) U :=
      s4DirD_analyticOnNhd _ (s4DirD_analyticOnNhd _ hdiag)
    have hY_smul : Set.EqOn ((s4DirD (s4DirY i))^[n] (fun z => s4LinComb c c c c i H (z, z)))
        (fun z => c * (s4DirD (s4DirY i))^[n] (s4DirD (s4DirP i) (s4DirD (s4DirY i) (fun w => H (w, w)))) z) U :=
      fun z hz => (s4DirD_iter_congr (s4DirY i) n hU hEq hz).trans (s4DirD_iter_smul (s4DirY i) n c hU hDPY z hz)
    rw [s4DirD_iter_congr (s4DirP i) n hU hY_smul hq,
        s4DirD_iter_smul (s4DirP i) n c hU (s4DirD_iter_analyticOnNhd (s4DirY i) n hDPY) q hq]
    have hcomm : ((s4DirD (s4DirP i))^[n] ((s4DirD (s4DirY i))^[n] (s4DirD (s4DirP i) (s4DirD (s4DirY i) (fun w => H (w, w)))))) q =
        ((s4DirD (s4DirP i))^[n + 1] ((s4DirD (s4DirY i))^[n + 1] (fun w => H (w, w)))) q := by
      have hA := s4DirD_iter_congr (s4DirP i) n hU
        (s4DirD_comm_iter (s4DirP i) (s4DirY i) n hU (s4DirD_analyticOnNhd (s4DirY i) hdiag)).symm hq
      rw [hA]; simp only [Function.iterate_succ_apply]
    rw [hcomm]; simp only [Function.iterate_succ_apply, pow_succ]; ring

private theorem s4Diag_expOp (c : ℂ) (k : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {H : S4PairPt → ℂ} (hH : AnalyticOnNhd ℂ H (U ×ˢ U)) :
    ∀ q ∈ U,
      (f1MultiSum k fun α => (c ^ k * ((f1MultiFact α : ℂ))⁻¹) * f1IterP α (f1IterY α (fun z => H (z, z))) q) =
      s4ExpOp c c c c k H (q, q) := by
  intro q hq
  unfold s4ExpOp f1MultiSum
  refine Finset.sum_congr rfl fun a0 ha0 => Finset.sum_congr rfl fun a1 ha1 => ?_
  dsimp only
  set α : Fin 3 → ℕ := ![a0, a1, k - a0 - a1]
  have hlen : α 0 + α 1 + α 2 = k := by
    have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
  let diag : F1PhasePt →L[ℂ] S4PairPt :=
    (ContinuousLinearMap.id ℂ F1PhasePt).prod (ContinuousLinearMap.id ℂ F1PhasePt)
  have hdiag : AnalyticOnNhd ℂ (fun w => H (w, w)) U := fun z hz => (hH (z, z) ⟨hz, hz⟩).comp (f := diag) (diag.analyticAt z)
  set H0 := (s4LinComb c c c c 0)^[α 0] H
  set H1 := (s4LinComb c c c c 1)^[α 1] H0
  have hH0 : AnalyticOnNhd ℂ H0 (U ×ˢ U) := s4LinComb_iter_analyticOnNhd _ _ _ _ 0 (α 0) hH
  have hH1 : AnalyticOnNhd ℂ H1 (U ×ˢ U) := s4LinComb_iter_analyticOnNhd _ _ _ _ 1 (α 1) hH0
  rw [← s4Diag_linComb_iter c 2 (α 2) hU hH1 q hq]
  have h0_eq : Set.EqOn (fun z => H0 (z, z))
      (fun z => c ^ α 0 * ((s4DirD (s4DirP 0))^[α 0] ((s4DirD (s4DirY 0))^[α 0] (fun w => H (w, w)))) z) U :=
    fun z hz => (s4Diag_linComb_iter c 0 (α 0) hU hH z hz).symm
  have hF0 := s4DirD_iter_analyticOnNhd (s4DirP 0) (α 0) (s4DirD_iter_analyticOnNhd (s4DirY 0) (α 0) hdiag)
  have h1_eq : Set.EqOn (fun z => H1 (z, z))
      (fun z => (c ^ α 1 * c ^ α 0) * ((s4DirD (s4DirP 1))^[α 1] ((s4DirD (s4DirY 1))^[α 1]
        ((s4DirD (s4DirP 0))^[α 0] ((s4DirD (s4DirY 0))^[α 0] (fun w => H (w, w)))))) z) U := by
    intro z hz
    dsimp only [H1]
    rw [← s4Diag_linComb_iter c 1 (α 1) hU hH0 z hz]
    have hY1 : Set.EqOn ((s4DirD (s4DirY 1))^[α 1] (fun w => H0 (w, w)))
        (fun w => c ^ α 0 * (s4DirD (s4DirY 1))^[α 1] ((s4DirD (s4DirP 0))^[α 0] ((s4DirD (s4DirY 0))^[α 0] (fun u => H (u, u)))) w) U :=
      fun w hw => (s4DirD_iter_congr (s4DirY 1) (α 1) hU h0_eq hw).trans (s4DirD_iter_smul (s4DirY 1) (α 1) (c ^ α 0) hU hF0 w hw)
    rw [s4DirD_iter_congr (s4DirP 1) (α 1) hU hY1 hz,
        s4DirD_iter_smul (s4DirP 1) (α 1) (c ^ α 0) hU (s4DirD_iter_analyticOnNhd (s4DirY 1) (α 1) hF0) z hz]
    ring
  have hF1 := s4DirD_iter_analyticOnNhd (s4DirP 1) (α 1) (s4DirD_iter_analyticOnNhd (s4DirY 1) (α 1) hF0)
  have hY2 : Set.EqOn ((s4DirD (s4DirY 2))^[α 2] (fun w => H1 (w, w)))
      (fun w => (c ^ α 1 * c ^ α 0) * (s4DirD (s4DirY 2))^[α 2] ((s4DirD (s4DirP 1))^[α 1] ((s4DirD (s4DirY 1))^[α 1]
        ((s4DirD (s4DirP 0))^[α 0] ((s4DirD (s4DirY 0))^[α 0] (fun u => H (u, u)))))) w) U :=
    fun w hw => (s4DirD_iter_congr (s4DirY 2) (α 2) hU h1_eq hw).trans
      (s4DirD_iter_smul (s4DirY 2) (α 2) (c ^ α 1 * c ^ α 0) hU hF1 w hw)
  rw [s4DirD_iter_congr (s4DirP 2) (α 2) hU hY2 hq,
      s4DirD_iter_smul (s4DirP 2) (α 2) (c ^ α 1 * c ^ α 0) hU (s4DirD_iter_analyticOnNhd (s4DirY 2) (α 2) hF1) q hq]
  have hsort : ((s4DirD (s4DirP 2))^[α 2] ((s4DirD (s4DirY 2))^[α 2]
      ((s4DirD (s4DirP 1))^[α 1] ((s4DirD (s4DirY 1))^[α 1]
        ((s4DirD (s4DirP 0))^[α 0] ((s4DirD (s4DirY 0))^[α 0] (fun u => H (u, u)))))))) q =
      f1IterP α (f1IterY α (fun z => H (z, z))) q := by
    unfold f1IterP f1IterY; simp only [s4DY_eq, s4DP_eq]
    have hY0 := s4DirD_iter_analyticOnNhd (s4DirY 0) (α 0) hdiag
    have hY1' := s4DirD_iter_analyticOnNhd (s4DirY 1) (α 1) hY0
    have s1 : Set.EqOn ((s4DirD (s4DirP 1))^[α 1] ((s4DirD (s4DirY 1))^[α 1]
        ((s4DirD (s4DirP 0))^[α 0] ((s4DirD (s4DirY 0))^[α 0] (fun u => H (u, u))))))
        ((s4DirD (s4DirP 1))^[α 1] ((s4DirD (s4DirP 0))^[α 0]
          ((s4DirD (s4DirY 1))^[α 1] ((s4DirD (s4DirY 0))^[α 0] (fun u => H (u, u)))))) U := fun z hz =>
      s4DirD_iter_congr (s4DirP 1) (α 1) hU (s4DirD_iter_comm (s4DirY 1) (s4DirP 0) (α 1) (α 0) hU hY0) hz
    have s2 : Set.EqOn ((s4DirD (s4DirY 2))^[α 2] ((s4DirD (s4DirP 1))^[α 1] ((s4DirD (s4DirY 1))^[α 1]
        ((s4DirD (s4DirP 0))^[α 0] ((s4DirD (s4DirY 0))^[α 0] (fun u => H (u, u)))))))
        ((s4DirD (s4DirP 1))^[α 1] ((s4DirD (s4DirP 0))^[α 0]
          ((s4DirD (s4DirY 2))^[α 2] ((s4DirD (s4DirY 1))^[α 1] ((s4DirD (s4DirY 0))^[α 0] (fun u => H (u, u))))))) U := fun z hz => by
      rw [s4DirD_iter_congr (s4DirY 2) (α 2) hU s1 hz]
      have c1 := s4DirD_iter_comm (s4DirY 2) (s4DirP 1) (α 2) (α 1) hU
        (s4DirD_iter_analyticOnNhd (s4DirP 0) (α 0) hY1') hz
      rw [c1]
      exact s4DirD_iter_congr (s4DirP 1) (α 1) hU (s4DirD_iter_comm (s4DirY 2) (s4DirP 0) (α 2) (α 0) hU hY1') hz
    exact s4DirD_iter_congr (s4DirP 2) (α 2) hU s2 hq
  rw [hsort]
  have hcpow : c ^ α 0 * c ^ α 1 * c ^ α 2 = c ^ k := by rw [← pow_add, ← pow_add, hlen]
  calc (c ^ k * ((f1MultiFact α : ℂ))⁻¹) * f1IterP α (f1IterY α (fun z => H (z, z))) q
      = ((c ^ α 0 * c ^ α 1 * c ^ α 2) * ((f1MultiFact α : ℂ))⁻¹) * f1IterP α (f1IterY α (fun z => H (z, z))) q := by rw [hcpow]
    _ = _ := by ring

private theorem s4ExpOp_congr (c1 c2 c12 c21 : ℂ) (k : ℕ) {W : Set S4PairPt} (hW : IsOpen W)
    {H1 H2 : S4PairPt → ℂ} (hEq : Set.EqOn H1 H2 W) :
    Set.EqOn (s4ExpOp c1 c2 c12 c21 k H1) (s4ExpOp c1 c2 c12 c21 k H2) W := by
  intro x hx; unfold s4ExpOp f1MultiSum
  refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
  dsimp only
  congr 1
  exact s4LinComb_iter_congr _ _ _ _ 2 _ hW
    (s4LinComb_iter_congr _ _ _ _ 1 _ hW (s4LinComb_iter_congr _ _ _ _ 0 _ hW hEq)) hx

private theorem s4ExpOp_finset_sum {ι : Type} (s : Finset ι) (c1 c2 c12 c21 : ℂ) (k : ℕ)
    {W : Set S4PairPt} (hW : IsOpen W) (F : ι → S4PairPt → ℂ)
    (hF : ∀ a ∈ s, AnalyticOnNhd ℂ (F a) W) :
    Set.EqOn (s4ExpOp c1 c2 c12 c21 k (fun z => ∑ a ∈ s, F a z))
      (fun z => ∑ a ∈ s, s4ExpOp c1 c2 c12 c21 k (F a) z) W := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x hx; simp only [Finset.sum_empty]
    have hzero : ∀ (i : Fin 3) (n : ℕ), Set.EqOn ((s4LinComb c1 c2 c12 c21 i)^[n] (fun _ => (0 : ℂ))) (fun _ => 0) W := by
      intro i n; induction n with
      | zero => intro _ _; rfl
      | succ n ihn =>
        intro z hz; simp only [Function.iterate_succ_apply]
        have h1 : Set.EqOn (s4LinComb c1 c2 c12 c21 i (fun _ => (0 : ℂ))) (fun _ => 0) W := fun w _ => by
          have hz0 : ∀ v : S4PairPt, s4PairD v (fun _ => (0 : ℂ)) = fun _ => 0 := fun v => funext fun u => by
            unfold s4PairD; rw [fderiv_const_apply]; simp
          unfold s4LinComb s4L1 s4L2 s4L12 s4L21; simp [hz0]
        exact (s4LinComb_iter_congr _ _ _ _ i n hW h1 hz).trans (ihn hz)
    unfold s4ExpOp f1MultiSum
    refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
    dsimp only
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have e0 := hzero 0 a0
    have e1 : Set.EqOn ((s4LinComb c1 c2 c12 c21 1)^[a1] ((s4LinComb c1 c2 c12 c21 0)^[a0] (fun _ => (0 : ℂ))))
        (fun _ => 0) W := fun z hz => (s4LinComb_iter_congr _ _ _ _ 1 a1 hW e0 hz).trans (hzero 1 a1 hz)
    rw [s4LinComb_iter_congr c1 c2 c12 c21 2 (k - a0 - a1) hW e1 hx, hzero 2 (k - a0 - a1) hx, mul_zero]
  | insert a t ha ih =>
    intro x hx
    have hFt : AnalyticOnNhd ℂ (fun z => ∑ b ∈ t, F b z) W := fun z hz =>
      Finset.analyticAt_fun_sum t fun b hb => hF b (Finset.mem_insert_of_mem hb) z hz
    have hFa : AnalyticOnNhd ℂ (F a) W := hF a (Finset.mem_insert_self a t)
    have hEq : (fun z => ∑ b ∈ insert a t, F b z) = fun z => F a z + ∑ b ∈ t, F b z :=
      funext fun z => Finset.sum_insert ha
    rw [hEq]
    have hadd : s4ExpOp c1 c2 c12 c21 k (fun z => F a z + ∑ b ∈ t, F b z) x =
        s4ExpOp c1 c2 c12 c21 k (F a) x + s4ExpOp c1 c2 c12 c21 k (fun z => ∑ b ∈ t, F b z) x := by
      unfold s4ExpOp f1MultiSum
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a0 _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      dsimp only
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have e0 := s4LinComb_iter_add c1 c2 c12 c21 0 a0 hW hFa hFt
      have hFa0 := s4LinComb_iter_analyticOnNhd c1 c2 c12 c21 0 a0 hFa
      have hFt0 := s4LinComb_iter_analyticOnNhd c1 c2 c12 c21 0 a0 hFt
      have e1 : Set.EqOn ((s4LinComb c1 c2 c12 c21 1)^[a1] ((s4LinComb c1 c2 c12 c21 0)^[a0] (fun z => F a z + ∑ b ∈ t, F b z)))
          (fun z => ((s4LinComb c1 c2 c12 c21 1)^[a1] ((s4LinComb c1 c2 c12 c21 0)^[a0] (F a))) z +
            ((s4LinComb c1 c2 c12 c21 1)^[a1] ((s4LinComb c1 c2 c12 c21 0)^[a0] (fun w => ∑ b ∈ t, F b w))) z) W :=
        fun z hz => (s4LinComb_iter_congr _ _ _ _ 1 a1 hW e0 hz).trans
          (s4LinComb_iter_add c1 c2 c12 c21 1 a1 hW hFa0 hFt0 hz)
      have hFa1 := s4LinComb_iter_analyticOnNhd c1 c2 c12 c21 1 a1 hFa0
      have hFt1 := s4LinComb_iter_analyticOnNhd c1 c2 c12 c21 1 a1 hFt0
      rw [s4LinComb_iter_congr c1 c2 c12 c21 2 (k - a0 - a1) hW e1 hx,
          s4LinComb_iter_add c1 c2 c12 c21 2 (k - a0 - a1) hW hFa1 hFt1 hx]
      dsimp only; ring
    dsimp only
    rw [hadd, ih (fun b hb => hF b (Finset.mem_insert_of_mem hb)) hx]
    dsimp only
    rw [Finset.sum_insert ha]

private theorem s4ExpOp_analyticOnNhd (c1 c2 c12 c21 : ℂ) (k : ℕ) {W : Set S4PairPt}
    {H : S4PairPt → ℂ} (hH : AnalyticOnNhd ℂ H W) :
    AnalyticOnNhd ℂ (s4ExpOp c1 c2 c12 c21 k H) W := fun x hx => by
  unfold s4ExpOp f1MultiSum
  refine Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ => ?_
  exact analyticAt_const.mul
    (s4LinComb_iter_analyticOnNhd _ _ _ _ 2 _
      (s4LinComb_iter_analyticOnNhd _ _ _ _ 1 _
        (s4LinComb_iter_analyticOnNhd _ _ _ _ 0 _ hH)) x hx)

/-- Exact all-drop Moyal product formula on any open `U ⊆ F1PhasePt`. -/
private theorem s4DropWeylProd_eq {U : Set F1PhasePt} (hU : IsOpen U) {B P : F1DropSym}
    (hB : ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece B r) U) (hP : ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece P r) U) :
    ∀ (m : ℕ), ∀ q ∈ U,
      f1DropWeylProd B P m q.1 q.2 =
        ∑ l ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (m + 1 - l),
          f4MultiSum6 (m - l - s) fun α β =>
            (1 / 2 : ℂ) ^ (f4MultiLen α) * (-(1 / 2 : ℂ)) ^ (f4MultiLen β) *
              ((f1MultiFact α : ℂ) * (f1MultiFact β : ℂ))⁻¹ *
              f1IterP α (f1IterY β (f1Piece B l)) q * f4IterYP α β (f1Piece P s) q := by
  have hW : IsOpen (U ×ˢ U) := hU.prod hU
  -- First express `f1DropProd (f1WeylToNormal B) (f1WeylToNormal P) c` as diagonal of `s4ExpOp (1/2) (1/2) 1 0`:
  have hMid : ∀ (c : ℕ), Set.EqOn (f1Piece (f1DropProd (f1WeylToNormal B) (f1WeylToNormal P)) c)
      (fun z => ∑ l ∈ Finset.range (c + 1), ∑ s ∈ Finset.range (c + 1 - l),
        s4ExpOp (1 / 2) (1 / 2) 1 0 (c - l - s) (s4Tensor (f1Piece B l) (f1Piece P s)) (z, z)) U := by
    intro c z hz
    unfold f1Piece f1DropProd
    -- Rewrite each `(a, b)` term as `s4ExpOp 0 0 1 0 (c - a - b)` of `s4Tensor (W2N B a) (W2N P b)`:
    have hAB : ∀ a ∈ Finset.range (c + 1), ∀ b ∈ Finset.range (c + 1 - a),
        f1MultiSum (c - a - b) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (f1Piece (f1WeylToNormal B) a) z * f1IterY α (f1Piece (f1WeylToNormal P) b) z) =
        ∑ l ∈ Finset.range (a + 1), ∑ s ∈ Finset.range (b + 1),
          s4ExpOp 0 0 1 0 (c - a - b)
            (s4ExpOp (1 / 2) 0 0 0 (a - l)
              (s4ExpOp 0 (1 / 2) 0 0 (b - s) (s4Tensor (f1Piece B l) (f1Piece P s)))) (z, z) := by
      intro a _ b _
      have hBa : AnalyticOnNhd ℂ (f1Piece (f1WeylToNormal B) a) U := fun w hw => by
        unfold f1Piece f1WeylToNormal f1DropWeylConv f1MultiSum
        exact Finset.analyticAt_fun_sum _ fun r _ => Finset.analyticAt_fun_sum _ fun a0 _ =>
          Finset.analyticAt_fun_sum _ fun a1 _ =>
            analyticAt_const.mul (s4IterP_analyticOnNhd _ (s4IterY_analyticOnNhd _ (hB r)) w hw)
      have hPb : AnalyticOnNhd ℂ (f1Piece (f1WeylToNormal P) b) U := fun w hw => by
        unfold f1Piece f1WeylToNormal f1DropWeylConv f1MultiSum
        exact Finset.analyticAt_fun_sum _ fun r _ => Finset.analyticAt_fun_sum _ fun a0 _ =>
          Finset.analyticAt_fun_sum _ fun a1 _ =>
            analyticAt_const.mul (s4IterP_analyticOnNhd _ (s4IterY_analyticOnNhd _ (hP r)) w hw)
      have hstep1 : f1MultiSum (c - a - b) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (f1Piece (f1WeylToNormal B) a) z * f1IterY α (f1Piece (f1WeylToNormal P) b) z) =
          s4ExpOp 0 0 1 0 (c - a - b)
            (s4Tensor (f1Piece (f1WeylToNormal B) a) (f1Piece (f1WeylToNormal P) b)) (z, z) := by
        rw [s4ExpOp_00c0_tensor 1 (c - a - b) hU hBa hPb ⟨hz, hz⟩]
        simp only [one_pow, one_mul]
      rw [hstep1]
      have hTen : Set.EqOn (s4Tensor (f1Piece (f1WeylToNormal B) a) (f1Piece (f1WeylToNormal P) b))
          (fun x => ∑ l ∈ Finset.range (a + 1), ∑ s ∈ Finset.range (b + 1),
            s4ExpOp (1 / 2) 0 0 0 (a - l)
              (s4ExpOp 0 (1 / 2) 0 0 (b - s) (s4Tensor (f1Piece B l) (f1Piece P s))) x) (U ×ˢ U) := by
        intro x hx
        unfold s4Tensor f1Piece f1WeylToNormal f1DropWeylConv
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hgs : AnalyticOnNhd ℂ (fun w => f1MultiSum (b - s) fun α =>
            ((1 / 2 : ℂ) ^ (b - s) * ((f1MultiFact α : ℂ))⁻¹) * f1IterP α (f1IterY α (f1Piece P s)) w) U :=
          fun w hw => by
            unfold f1MultiSum
            exact Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ =>
              analyticAt_const.mul (s4IterP_analyticOnNhd _ (s4IterY_analyticOnNhd _ (hP s)) w hw)
        have hStepC := (s4ExpOp_c000_tensor (1 / 2) (a - l) hU (hB l) hgs hx).symm
        dsimp only at hStepC
        rw [hStepC]
        exact s4ExpOp_congr (1 / 2) 0 0 0 (a - l) hW
          (fun w hw => (s4ExpOp_0c00_tensor (1 / 2) (b - s) hU (hB l) (hP s) hw).symm) hx
      rw [s4ExpOp_congr 0 0 1 0 (c - a - b) hW hTen ⟨hz, hz⟩]
      rw [s4ExpOp_finset_sum _ 0 0 1 0 (c - a - b) hW _
        (fun l _ => fun w hw => Finset.analyticAt_fun_sum _ fun s _ =>
          s4ExpOp_analyticOnNhd _ _ _ _ _ (s4ExpOp_analyticOnNhd _ _ _ _ _
            (s4Tensor_analyticOnNhd (hB l) (hP s))) w hw) ⟨hz, hz⟩]
      refine Finset.sum_congr rfl fun l _ => ?_
      exact s4ExpOp_finset_sum _ 0 0 1 0 (c - a - b) hW _
        (fun s _ => s4ExpOp_analyticOnNhd _ _ _ _ _ (s4ExpOp_analyticOnNhd _ _ _ _ _
          (s4Tensor_analyticOnNhd (hB l) (hP s)))) ⟨hz, hz⟩
    rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hAB a ha b hb]
    -- Reindex `(a, b, l, s)` with `l ≤ a`, `s ≤ b`, `a + b ≤ c` into `(l, s, d1, d2)` with `l + s ≤ c`, `d1 + d2 ≤ c - l - s`:
    have hreidx : (∑ a ∈ Finset.range (c + 1), ∑ b ∈ Finset.range (c + 1 - a),
          ∑ l ∈ Finset.range (a + 1), ∑ s ∈ Finset.range (b + 1),
            s4ExpOp 0 0 1 0 (c - a - b) (s4ExpOp (1 / 2) 0 0 0 (a - l)
              (s4ExpOp 0 (1 / 2) 0 0 (b - s) (s4Tensor (f1Piece B l) (f1Piece P s)))) (z, z)) =
        ∑ l ∈ Finset.range (c + 1), ∑ s ∈ Finset.range (c + 1 - l),
          ∑ p ∈ Finset.range (c - l - s + 1), ∑ d1 ∈ Finset.range (p + 1),
            s4ExpOp 0 0 1 0 (c - l - s - p) (s4ExpOp (1 / 2) 0 0 0 d1
              (s4ExpOp 0 (1 / 2) 0 0 (p - d1) (s4Tensor (f1Piece B l) (f1Piece P s)))) (z, z) := by
      rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma',
          Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun u _ => ⟨⟨⟨u.1.2, u.2⟩, (u.1.1.1 - u.1.2) + (u.1.1.2 - u.2)⟩, u.1.1.1 - u.1.2⟩)
        ?_ ?_ ?_ ?_
      · intro u hu; simp only [Finset.mem_sigma, Finset.mem_range] at hu ⊢; omega
      · intro u1 hu1 u2 hu2 heq
        rcases u1 with ⟨⟨⟨a1, b1⟩, l1⟩, s1⟩; rcases u2 with ⟨⟨⟨a2, b2⟩, l2⟩, s2⟩
        simp only [Finset.mem_sigma, Finset.mem_range] at hu1 hu2
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        rcases heq with ⟨⟨⟨rfl, rfl⟩, hp⟩, hd1⟩
        have ha : a1 = a2 := by omega
        have hb : b1 = b2 := by omega
        subst ha; subst hb; rfl
      · intro v hv
        rcases v with ⟨⟨⟨l, s⟩, p⟩, d1⟩
        simp only [Finset.mem_sigma, Finset.mem_range] at hv
        refine ⟨⟨⟨⟨l + d1, s + (p - d1)⟩, l⟩, s⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range]; omega
        · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]; exact ⟨by omega, by omega⟩
      · intro u hu
        simp only [Finset.mem_sigma, Finset.mem_range] at hu
        have h1 : c - u.1.1.1 - u.1.1.2 = c - u.1.2 - u.2 - ((u.1.1.1 - u.1.2) + (u.1.1.2 - u.2)) := by omega
        have h2 : u.1.1.2 - u.2 = (u.1.1.1 - u.1.2) + (u.1.1.2 - u.2) - (u.1.1.1 - u.1.2) := by omega
        rw [h1, ← h2]
    rw [hreidx]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s _ => ?_
    have hcomp1 : ∀ p ∈ Finset.range (c - l - s + 1),
        (∑ d1 ∈ Finset.range (p + 1),
          s4ExpOp 0 0 1 0 (c - l - s - p) (s4ExpOp (1 / 2) 0 0 0 d1
            (s4ExpOp 0 (1 / 2) 0 0 (p - d1) (s4Tensor (f1Piece B l) (f1Piece P s)))) (z, z)) =
        s4ExpOp 0 0 1 0 (c - l - s - p)
          (s4ExpOp (1 / 2) (1 / 2) 0 0 p (s4Tensor (f1Piece B l) (f1Piece P s))) (z, z) := by
      intro p _
      have hfs := s4ExpOp_finset_sum (Finset.range (p + 1)) 0 0 1 0 (c - l - s - p) hW
        (fun d1 => s4ExpOp (1 / 2) 0 0 0 d1 (s4ExpOp 0 (1 / 2) 0 0 (p - d1) (s4Tensor (f1Piece B l) (f1Piece P s))))
        (fun d1 _ => s4ExpOp_analyticOnNhd _ _ _ _ _ (s4ExpOp_analyticOnNhd _ _ _ _ _
          (s4Tensor_analyticOnNhd (hB l) (hP s)))) (show (z, z) ∈ U ×ˢ U from ⟨hz, hz⟩)
      dsimp only at hfs
      rw [← hfs]
      exact s4ExpOp_congr 0 0 1 0 (c - l - s - p) hW
        (fun x hx => by
          have hc1 := s4ExpOp_comp (1 / 2) 0 0 0 0 (1 / 2) 0 0 p hW (s4Tensor_analyticOnNhd (hB l) (hP s)) x hx
          simp only [add_zero, zero_add] at hc1
          exact hc1)
        ⟨hz, hz⟩
    rw [Finset.sum_congr rfl hcomp1]
    -- Reverse `p` to `m = c - l - s - p` so `s4ExpOp_comp` applies directly:
    have hrev : (∑ p ∈ Finset.range (c - l - s + 1),
        s4ExpOp 0 0 1 0 (c - l - s - p) (s4ExpOp (1 / 2) (1 / 2) 0 0 p (s4Tensor (f1Piece B l) (f1Piece P s))) (z, z)) =
        ∑ m' ∈ Finset.range (c - l - s + 1),
          s4ExpOp 0 0 1 0 m' (s4ExpOp (1 / 2) (1 / 2) 0 0 (c - l - s - m') (s4Tensor (f1Piece B l) (f1Piece P s))) (z, z) := by
      refine Finset.sum_bij (fun p _ => c - l - s - p)
        (fun p hp => Finset.mem_range.mpr (by have := Finset.mem_range.mp hp; omega))
        (fun p1 hp1 p2 hp2 h => by have := Finset.mem_range.mp hp1; have := Finset.mem_range.mp hp2; omega)
        (fun m' hm' => ⟨c - l - s - m', Finset.mem_range.mpr (by have := Finset.mem_range.mp hm'; omega),
          by have := Finset.mem_range.mp hm'; omega⟩)
        (fun p hp => by have := Finset.mem_range.mp hp; rw [show c - l - s - (c - l - s - p) = p by omega])
    rw [hrev]
    have hc := s4ExpOp_comp 0 0 1 0 (1 / 2) (1 / 2) 0 0 (c - l - s) hW
      (s4Tensor_analyticOnNhd (hB l) (hP s)) (z, z) ⟨hz, hz⟩
    simp only [zero_add, add_zero] at hc
    exact hc
  -- Now apply `f1NormalToWeyl` on the outside and compose with `s4ExpOp (-1/2) (-1/2) (-1/2) (-1/2)`:
  intro m q hq
  unfold f1DropWeylProd f1NormalToWeyl f1DropWeylConv
  have hOut : ∀ c ∈ Finset.range (m + 1),
      f1MultiSum (m - c) (fun α => ((-(1 / 2 : ℂ)) ^ (m - c) * ((f1MultiFact α : ℂ))⁻¹) *
        f1IterP α (f1IterY α (f1Piece (f1DropProd (f1WeylToNormal B) (f1WeylToNormal P)) c)) q) =
      ∑ l ∈ Finset.range (c + 1), ∑ s ∈ Finset.range (c + 1 - l),
        s4ExpOp (-(1 / 2)) (-(1 / 2)) (-(1 / 2)) (-(1 / 2)) (m - c)
          (s4ExpOp (1 / 2) (1 / 2) 1 0 (c - l - s) (s4Tensor (f1Piece B l) (f1Piece P s))) (q, q) := by
    intro c _
    have hEqC : f1MultiSum (m - c) (fun α => ((-(1 / 2 : ℂ)) ^ (m - c) * ((f1MultiFact α : ℂ))⁻¹) *
          f1IterP α (f1IterY α (f1Piece (f1DropProd (f1WeylToNormal B) (f1WeylToNormal P)) c)) q) =
        f1MultiSum (m - c) (fun α => ((-(1 / 2 : ℂ)) ^ (m - c) * ((f1MultiFact α : ℂ))⁻¹) *
          f1IterP α (f1IterY α (fun z => ∑ l ∈ Finset.range (c + 1), ∑ s ∈ Finset.range (c + 1 - l),
            s4ExpOp (1 / 2) (1 / 2) 1 0 (c - l - s) (s4Tensor (f1Piece B l) (f1Piece P s)) (z, z))) q) := by
      unfold f1MultiSum
      refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
      dsimp only; rw [s4IterP_congr _ hU (s4IterY_congr _ hU (hMid c)) hq]
    rw [hEqC]
    have hSumAna : AnalyticOnNhd ℂ (fun x : S4PairPt =>
        ∑ l ∈ Finset.range (c + 1), ∑ s ∈ Finset.range (c + 1 - l),
          s4ExpOp (1 / 2) (1 / 2) 1 0 (c - l - s) (s4Tensor (f1Piece B l) (f1Piece P s)) x) (U ×ˢ U) :=
      fun x hx => Finset.analyticAt_fun_sum _ fun l _ => Finset.analyticAt_fun_sum _ fun s _ =>
        s4ExpOp_analyticOnNhd _ _ _ _ _ (s4Tensor_analyticOnNhd (hB l) (hP s)) x hx
    rw [s4Diag_expOp (-(1 / 2)) (m - c) hU hSumAna q hq]
    rw [s4ExpOp_finset_sum _ _ _ _ _ (m - c) hW _ (fun l _ => fun x hx =>
      Finset.analyticAt_fun_sum _ fun s _ => s4ExpOp_analyticOnNhd _ _ _ _ _
        (s4Tensor_analyticOnNhd (hB l) (hP s)) x hx) ⟨hq, hq⟩]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact s4ExpOp_finset_sum _ _ _ _ _ (m - c) hW _ (fun s _ =>
      s4ExpOp_analyticOnNhd _ _ _ _ _ (s4Tensor_analyticOnNhd (hB l) (hP s))) ⟨hq, hq⟩
  rw [Finset.sum_congr rfl hOut]
  have hreidx2 : (∑ c ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (c + 1), ∑ s ∈ Finset.range (c + 1 - l),
        s4ExpOp (-(1 / 2)) (-(1 / 2)) (-(1 / 2)) (-(1 / 2)) (m - c)
          (s4ExpOp (1 / 2) (1 / 2) 1 0 (c - l - s) (s4Tensor (f1Piece B l) (f1Piece P s))) (q, q)) =
      ∑ l ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (m + 1 - l),
        ∑ p ∈ Finset.range (m - l - s + 1),
          s4ExpOp (-(1 / 2)) (-(1 / 2)) (-(1 / 2)) (-(1 / 2)) p
            (s4ExpOp (1 / 2) (1 / 2) 1 0 (m - l - s - p) (s4Tensor (f1Piece B l) (f1Piece P s))) (q, q) := by
    rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun u _ => ⟨⟨u.1.2, u.2⟩, m - u.1.1⟩) ?_ ?_ ?_ ?_
    · intro u hu; simp only [Finset.mem_sigma, Finset.mem_range] at hu ⊢; omega
    · intro u1 hu1 u2 hu2 heq
      rcases u1 with ⟨⟨c1, l1⟩, s1⟩; rcases u2 with ⟨⟨c2, l2⟩, s2⟩
      simp only [Finset.mem_sigma, Finset.mem_range] at hu1 hu2
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, hc⟩
      have : c1 = c2 := by omega
      subst this; rfl
    · intro v hv
      rcases v with ⟨⟨l, s⟩, p⟩
      simp only [Finset.mem_sigma, Finset.mem_range] at hv
      refine ⟨⟨⟨m - p, l⟩, s⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]; omega
    · intro u hu
      simp only [Finset.mem_sigma, Finset.mem_range] at hu
      rw [show m - u.1.2 - u.2 - (m - u.1.1) = u.1.1 - u.1.2 - u.2 by omega]
  rw [hreidx2]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s _ => ?_
  have hcomp2 := s4ExpOp_comp (-(1 / 2)) (-(1 / 2)) (-(1 / 2)) (-(1 / 2)) (1 / 2) (1 / 2) 1 0
    (m - l - s) hW (s4Tensor_analyticOnNhd (hB l) (hP s)) (q, q) ⟨hq, hq⟩
  rw [hcomp2]
  have hcoeffs : (-(1 / 2 : ℂ) + 1 / 2 = 0) ∧ (-(1 / 2 : ℂ) + 1 = 1 / 2) ∧ (-(1 / 2 : ℂ) + 0 = -(1 / 2)) := by
    constructor <;> [ring; constructor <;> ring]
  rw [hcoeffs.1, hcoeffs.2.1, hcoeffs.2.2]
  have hsplit := s4ExpOp_comp 0 0 (1 / 2) 0 0 0 0 (-(1 / 2)) (m - l - s) hW
    (s4Tensor_analyticOnNhd (hB l) (hP s)) (q, q) ⟨hq, hq⟩
  have hzero_add : (0 : ℂ) + 0 = 0 := zero_add 0
  have h12 : (1 / 2 : ℂ) + 0 = 1 / 2 := add_zero _
  have hm12 : (0 : ℂ) + -(1 / 2) = -(1 / 2) := zero_add _
  rw [hzero_add, h12, hm12] at hsplit
  rw [← hsplit]
  unfold f4MultiSum6
  refine Finset.sum_congr rfl fun a ha => ?_
  have hEqB : Set.EqOn (s4ExpOp 0 0 0 (-(1 / 2)) (m - l - s - a) (s4Tensor (f1Piece B l) (f1Piece P s)))
      (fun x => ∑ b0 ∈ Finset.range (m - l - s - a + 1), ∑ b1 ∈ Finset.range (m - l - s - a + 1 - b0),
        ((-(1 / 2 : ℂ)) ^ (m - l - s - a) * ((f1MultiFact ![b0, b1, m - l - s - a - b0 - b1] : ℂ))⁻¹) *
          s4Tensor (f1IterY ![b0, b1, m - l - s - a - b0 - b1] (f1Piece B l))
            (f1IterP ![b0, b1, m - l - s - a - b0 - b1] (f1Piece P s)) x) (U ×ˢ U) := by
    intro x hx
    rw [s4ExpOp_000c_tensor (-(1 / 2)) (m - l - s - a) hU (hB l) (hP s) hx]
    unfold f1MultiSum s4Tensor
    refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ => by ring
  rw [s4ExpOp_congr 0 0 (1 / 2) 0 a hW hEqB ⟨hq, hq⟩]
  let F0 : ℕ → S4PairPt → ℂ := fun b0 x =>
    ∑ b1 ∈ Finset.range (m - l - s - a + 1 - b0),
      ((-(1 / 2 : ℂ)) ^ (m - l - s - a) * ((f1MultiFact ![b0, b1, m - l - s - a - b0 - b1] : ℂ))⁻¹) *
        s4Tensor (f1IterY ![b0, b1, m - l - s - a - b0 - b1] (f1Piece B l))
          (f1IterP ![b0, b1, m - l - s - a - b0 - b1] (f1Piece P s)) x
  have hF0 : ∀ b0 ∈ Finset.range (m - l - s - a + 1), AnalyticOnNhd ℂ (F0 b0) (U ×ˢ U) := fun b0 _ x hx =>
    Finset.analyticAt_fun_sum _ fun b1 _ => analyticAt_const.mul
      (s4Tensor_analyticOnNhd (s4IterY_analyticOnNhd _ (hB l)) (s4IterP_analyticOnNhd _ (hP s)) x hx)
  rw [s4ExpOp_finset_sum (Finset.range (m - l - s - a + 1)) 0 0 (1 / 2) 0 a hW F0 hF0 ⟨hq, hq⟩]
  have hSwap : (∑ b0 ∈ Finset.range (m - l - s - a + 1),
      s4ExpOp 0 0 (1 / 2) 0 a (F0 b0) (q, q)) =
      ∑ b0 ∈ Finset.range (m - l - s - a + 1), ∑ b1 ∈ Finset.range (m - l - s - a + 1 - b0),
        f1MultiSum a fun α =>
          ((1 / 2 : ℂ) ^ a * (-(1 / 2 : ℂ)) ^ (m - l - s - a) *
            (((f1MultiFact α : ℂ) * (f1MultiFact ![b0, b1, m - l - s - a - b0 - b1] : ℂ))⁻¹)) *
            f1IterP α (f1IterY ![b0, b1, m - l - s - a - b0 - b1] (f1Piece B l)) q *
            f4IterYP α ![b0, b1, m - l - s - a - b0 - b1] (f1Piece P s) q := by
    refine Finset.sum_congr rfl fun b0 _ => ?_
    let F1 : ℕ → S4PairPt → ℂ := fun b1 x =>
      ((-(1 / 2 : ℂ)) ^ (m - l - s - a) * ((f1MultiFact ![b0, b1, m - l - s - a - b0 - b1] : ℂ))⁻¹) *
        s4Tensor (f1IterY ![b0, b1, m - l - s - a - b0 - b1] (f1Piece B l))
          (f1IterP ![b0, b1, m - l - s - a - b0 - b1] (f1Piece P s)) x
    have hF1 : ∀ b1 ∈ Finset.range (m - l - s - a + 1 - b0), AnalyticOnNhd ℂ (F1 b1) (U ×ˢ U) := fun b1 _ x hx =>
      analyticAt_const.mul (s4Tensor_analyticOnNhd (s4IterY_analyticOnNhd _ (hB l))
        (s4IterP_analyticOnNhd _ (hP s)) x hx)
    rw [s4ExpOp_finset_sum (Finset.range (m - l - s - a + 1 - b0)) 0 0 (1 / 2) 0 a hW F1 hF1 ⟨hq, hq⟩]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    dsimp only [F1]
    set β : Fin 3 → ℕ := ![b0, b1, m - l - s - a - b0 - b1]
    have hsmul : s4ExpOp 0 0 (1 / 2) 0 a (fun x => ((-(1 / 2 : ℂ)) ^ (m - l - s - a) * ((f1MultiFact β : ℂ))⁻¹) *
          s4Tensor (f1IterY β (f1Piece B l)) (f1IterP β (f1Piece P s)) x) (q, q) =
        ((-(1 / 2 : ℂ)) ^ (m - l - s - a) * ((f1MultiFact β : ℂ))⁻¹) *
          s4ExpOp 0 0 (1 / 2) 0 a (s4Tensor (f1IterY β (f1Piece B l)) (f1IterP β (f1Piece P s))) (q, q) := by
      unfold s4ExpOp f1MultiSum
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a0 _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a1 _ => ?_
      dsimp only
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hT := s4Tensor_analyticOnNhd (s4IterY_analyticOnNhd β (hB l)) (s4IterP_analyticOnNhd β (hP s))
      have e0 := s4LinComb_iter_smul 0 0 (1 / 2) 0 0 a0 ((-(1 / 2 : ℂ)) ^ (m - l - s - a) * ((f1MultiFact β : ℂ))⁻¹) hW hT
      have hT0 := s4LinComb_iter_analyticOnNhd 0 0 (1 / 2) 0 0 a0 hT
      have e1 : Set.EqOn ((s4LinComb 0 0 (1 / 2) 0 1)^[a1] ((s4LinComb 0 0 (1 / 2) 0 0)^[a0]
            (fun x => ((-(1 / 2 : ℂ)) ^ (m - l - s - a) * ((f1MultiFact β : ℂ))⁻¹) *
              s4Tensor (f1IterY β (f1Piece B l)) (f1IterP β (f1Piece P s)) x)))
          (fun x => ((-(1 / 2 : ℂ)) ^ (m - l - s - a) * ((f1MultiFact β : ℂ))⁻¹) *
            ((s4LinComb 0 0 (1 / 2) 0 1)^[a1] ((s4LinComb 0 0 (1 / 2) 0 0)^[a0]
              (s4Tensor (f1IterY β (f1Piece B l)) (f1IterP β (f1Piece P s))))) x) (U ×ˢ U) := fun z hz =>
        (s4LinComb_iter_congr 0 0 (1 / 2) 0 1 a1 hW e0 hz).trans
          (s4LinComb_iter_smul 0 0 (1 / 2) 0 1 a1 _ hW hT0 hz)
      have hT1 := s4LinComb_iter_analyticOnNhd 0 0 (1 / 2) 0 1 a1 hT0
      rw [s4LinComb_iter_congr 0 0 (1 / 2) 0 2 (a - a0 - a1) hW e1 ⟨hq, hq⟩,
          s4LinComb_iter_smul 0 0 (1 / 2) 0 2 (a - a0 - a1) _ hW hT1 ⟨hq, hq⟩]
      ring
    rw [hsmul, s4ExpOp_00c0_tensor (1 / 2) a hU (s4IterY_analyticOnNhd β (hB l)) (s4IterP_analyticOnNhd β (hP s)) ⟨hq, hq⟩]
    unfold f1MultiSum
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a0 _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a1 _ => ?_
    dsimp only
    rw [s4IterP_iterY_comm ![a0, a1, a - a0 - a1] β hU (hP s) hq]
    unfold f4IterYP
    rw [mul_inv]; ring
  dsimp only
  rw [hSwap]
  -- Swap `(b0, b1)` and `(a0, a1)` and replace `a` / `m - l - s - a` by `f4MultiLen`:
  unfold f1MultiSum
  rw [Finset.sum_congr rfl fun b0 _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a0 ha0 => ?_
  have h1 : (∑ b0 ∈ Finset.range (m - l - s - a + 1), ∑ b1 ∈ Finset.range (m - l - s - a + 1 - b0),
        ∑ a1 ∈ Finset.range (a + 1 - a0),
          ((1 / 2 : ℂ) ^ a * (-(1 / 2 : ℂ)) ^ (m - l - s - a) *
            (((f1MultiFact ![a0, a1, a - a0 - a1] : ℂ) * (f1MultiFact ![b0, b1, m - l - s - a - b0 - b1] : ℂ))⁻¹)) *
            f1IterP ![a0, a1, a - a0 - a1] (f1IterY ![b0, b1, m - l - s - a - b0 - b1] (f1Piece B l)) q *
            f4IterYP ![a0, a1, a - a0 - a1] ![b0, b1, m - l - s - a - b0 - b1] (f1Piece P s) q) =
      ∑ a1 ∈ Finset.range (a + 1 - a0), ∑ b0 ∈ Finset.range (m - l - s - a + 1),
        ∑ b1 ∈ Finset.range (m - l - s - a + 1 - b0),
          ((1 / 2 : ℂ) ^ a * (-(1 / 2 : ℂ)) ^ (m - l - s - a) *
            (((f1MultiFact ![a0, a1, a - a0 - a1] : ℂ) * (f1MultiFact ![b0, b1, m - l - s - a - b0 - b1] : ℂ))⁻¹)) *
            f1IterP ![a0, a1, a - a0 - a1] (f1IterY ![b0, b1, m - l - s - a - b0 - b1] (f1Piece B l)) q *
            f4IterYP ![a0, a1, a - a0 - a1] ![b0, b1, m - l - s - a - b0 - b1] (f1Piece P s) q := by
    rw [Finset.sum_congr rfl fun b0 _ => Finset.sum_comm, Finset.sum_comm]
  rw [h1]
  refine Finset.sum_congr rfl fun a1 ha1 => Finset.sum_congr rfl fun b0 hb0 => Finset.sum_congr rfl fun b1 hb1 => ?_
  dsimp only
  have ha_len : f4MultiLen ![a0, a1, a - a0 - a1] = a := by
    have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1
    unfold f4MultiLen; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
  have hb_len : f4MultiLen ![b0, b1, m - l - s - a - b0 - b1] = m - l - s - a := by
    have := Finset.mem_range.mp hb0; have := Finset.mem_range.mp hb1
    unfold f4MultiLen; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
  rw [ha_len, hb_len]

/-- Exact all-drop Moyal commutator expansion (`T_f_4` Clause 2a). -/
private theorem s4Clause2a (U : Set F1PhasePt) (B P : F1DropSym) (hU : IsOpen U)
    (hB : ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece B r) U) (hP : ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece P r) U) :
    (∀ q ∈ U, f1DropWeylComm B P 0 q.1 q.2 = 0) ∧
    (∀ f : F1PhasePt → ℂ, AnalyticOnNhd ℂ f U → ∀ q ∈ U,
      f4WeylDropOp B 0 f q = f1Poisson (f1Piece B 0) f q) ∧
    (∀ (r : ℕ), ∀ q ∈ U,
      f1DropWeylComm B P (r + 1) q.1 q.2 =
        ∑ Δ ∈ Finset.range (r + 1), f4WeylDropOp B Δ (f1Piece P (r - Δ)) q) := by
  have hComm : ∀ (m : ℕ), ∀ q ∈ U,
      f1DropWeylComm B P m q.1 q.2 =
        ∑ l ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (m + 1 - l),
          f4WeylDiffOp B l (m - l - s) (f1Piece P s) q := by
    intro m q hq
    unfold f1DropWeylComm
    rw [s4DropWeylProd_eq hU hB hP m q hq, s4DropWeylProd_eq hU hP hB m q hq]
    -- Swap `(l, s)` in the second sum and swap `(α, β)` inside `f4MultiSum6`:
    have hSwapLS : (∑ s ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m + 1 - s),
          f4MultiSum6 (m - s - l) fun β α =>
            (1 / 2 : ℂ) ^ (f4MultiLen β) * (-(1 / 2 : ℂ)) ^ (f4MultiLen α) *
              ((f1MultiFact β : ℂ) * (f1MultiFact α : ℂ))⁻¹ *
              f1IterP β (f1IterY α (f1Piece P s)) q * f4IterYP β α (f1Piece B l) q) =
        ∑ l ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (m + 1 - l),
          f4MultiSum6 (m - l - s) fun α β =>
            (1 / 2 : ℂ) ^ (f4MultiLen β) * (-(1 / 2 : ℂ)) ^ (f4MultiLen α) *
              ((f1MultiFact α : ℂ) * (f1MultiFact β : ℂ))⁻¹ *
              f1IterP α (f1IterY β (f1Piece B l)) q * f4IterYP α β (f1Piece P s) q := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun u _ => ⟨u.2, u.1⟩)
        (fun u hu => by simp only [Finset.mem_sigma, Finset.mem_range] at hu ⊢; omega)
        (fun u1 _ u2 _ h => by rcases u1 with ⟨s1, l1⟩; rcases u2 with ⟨s2, l2⟩; simp at h; rcases h with ⟨rfl, rfl⟩; rfl)
        (fun v hv => ⟨⟨v.2, v.1⟩, by simp only [Finset.mem_sigma, Finset.mem_range] at hv ⊢; omega, rfl⟩)
        (fun u hu => ?_)
      simp only [Finset.mem_sigma, Finset.mem_range] at hu
      set k := m - u.2 - u.1
      have hk : m - u.1 - u.2 = k := by omega
      rw [hk]
      unfold f4MultiSum6
      refine Finset.sum_bij (fun b _ => k - b)
        (fun b hb => Finset.mem_range.mpr (by have := Finset.mem_range.mp hb; omega))
        (fun b1 hb1 b2 hb2 h => by have := Finset.mem_range.mp hb1; have := Finset.mem_range.mp hb2; omega)
        (fun a ha => ⟨k - a, Finset.mem_range.mpr (by have := Finset.mem_range.mp ha; omega),
          by have := Finset.mem_range.mp ha; omega⟩)
        (fun b hb => ?_)
      have hbk : b ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      rw [show k - (k - b) = b by omega]
      unfold f1MultiSum
      dsimp only
      rw [Finset.sum_congr rfl fun b0 _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a0 _ => ?_
      have hcomm1 : (∑ b0 ∈ Finset.range (b + 1), ∑ b1 ∈ Finset.range (b + 1 - b0),
            ∑ a1 ∈ Finset.range (k - b + 1 - a0),
              (1 / 2 : ℂ) ^ (f4MultiLen ![b0, b1, b - b0 - b1]) *
                (-(1 / 2 : ℂ)) ^ (f4MultiLen ![a0, a1, k - b - a0 - a1]) *
                ((f1MultiFact ![b0, b1, b - b0 - b1] : ℂ) * (f1MultiFact ![a0, a1, k - b - a0 - a1] : ℂ))⁻¹ *
                f1IterP ![b0, b1, b - b0 - b1] (f1IterY ![a0, a1, k - b - a0 - a1] (f1Piece P u.1)) q *
                f4IterYP ![b0, b1, b - b0 - b1] ![a0, a1, k - b - a0 - a1] (f1Piece B u.2) q) =
          ∑ a1 ∈ Finset.range (k - b + 1 - a0), ∑ b0 ∈ Finset.range (b + 1), ∑ b1 ∈ Finset.range (b + 1 - b0),
            (1 / 2 : ℂ) ^ (f4MultiLen ![b0, b1, b - b0 - b1]) *
              (-(1 / 2 : ℂ)) ^ (f4MultiLen ![a0, a1, k - b - a0 - a1]) *
              ((f1MultiFact ![b0, b1, b - b0 - b1] : ℂ) * (f1MultiFact ![a0, a1, k - b - a0 - a1] : ℂ))⁻¹ *
              f1IterP ![b0, b1, b - b0 - b1] (f1IterY ![a0, a1, k - b - a0 - a1] (f1Piece P u.1)) q *
              f4IterYP ![b0, b1, b - b0 - b1] ![a0, a1, k - b - a0 - a1] (f1Piece B u.2) q := by
        rw [Finset.sum_congr rfl fun b0 _ => Finset.sum_comm, Finset.sum_comm]
      rw [hcomm1]
      refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ => ?_
      unfold f4IterYP
      ring
    rw [hSwapLS, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold f4WeylDiffOp f4MultiSum6 f1MultiSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a0 _ => ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun b0 _ => ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun b1 _ => ?_
    dsimp only
    set α : Fin 3 → ℕ := ![a0, a1, a - a0 - a1]
    set β : Fin 3 → ℕ := ![b0, b1, m - l - s - a - b0 - b1]
    unfold f4WeylCommCoeff
    have hneg_pow : ∀ n : ℕ, (-(1 / 2 : ℂ)) ^ n = (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ n := fun n => by
      rw [← mul_pow]; congr 1; ring
    have hdiff_pow : (1 / 2 : ℂ) ^ (f4MultiLen α) * (-(1 / 2 : ℂ)) ^ (f4MultiLen β) -
        (1 / 2 : ℂ) ^ (f4MultiLen β) * (-(1 / 2 : ℂ)) ^ (f4MultiLen α) =
        if (f4MultiLen α + f4MultiLen β) % 2 = 1 then
          2 * ((1 / 2 : ℂ) ^ (f4MultiLen α) * (-(1 / 2 : ℂ)) ^ (f4MultiLen β))
        else 0 := by
      rw [hneg_pow (f4MultiLen β), hneg_pow (f4MultiLen α)]
      have hpar : ((-1 : ℂ) ^ (f4MultiLen β) - (-1 : ℂ) ^ (f4MultiLen α)) =
          if (f4MultiLen α + f4MultiLen β) % 2 = 1 then 2 * (-1 : ℂ) ^ (f4MultiLen β) else 0 := by
        have hcases : (f4MultiLen α) % 2 = 0 ∨ (f4MultiLen α) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
        have hcases2 : (f4MultiLen β) % 2 = 0 ∨ (f4MultiLen β) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
        rcases hcases with ha0' | ha1' <;> rcases hcases2 with hb0' | hb1'
        · have hA : (-1 : ℂ) ^ (f4MultiLen α) = 1 := Even.neg_one_pow (Nat.even_iff.mpr ha0')
          have hB : (-1 : ℂ) ^ (f4MultiLen β) = 1 := Even.neg_one_pow (Nat.even_iff.mpr hb0')
          rw [hA, hB, ite_eq_right (by omega)]; ring
        · have hA : (-1 : ℂ) ^ (f4MultiLen α) = 1 := Even.neg_one_pow (Nat.even_iff.mpr ha0')
          have hB : (-1 : ℂ) ^ (f4MultiLen β) = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hb1')
          rw [hA, hB, ite_eq_left (by omega)]; ring
        · have hA : (-1 : ℂ) ^ (f4MultiLen α) = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr ha1')
          have hB : (-1 : ℂ) ^ (f4MultiLen β) = 1 := Even.neg_one_pow (Nat.even_iff.mpr hb0')
          rw [hA, hB, ite_eq_left (by omega)]; ring
        · have hA : (-1 : ℂ) ^ (f4MultiLen α) = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr ha1')
          have hB : (-1 : ℂ) ^ (f4MultiLen β) = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hb1')
          rw [hA, hB, ite_eq_right (by omega)]; ring
      split_ifs with hodd
      · rw [ite_eq_left hodd] at hpar
        calc (1 / 2 : ℂ) ^ f4MultiLen α * ((-1 : ℂ) ^ f4MultiLen β * (1 / 2 : ℂ) ^ f4MultiLen β) -
              (1 / 2 : ℂ) ^ f4MultiLen β * ((-1 : ℂ) ^ f4MultiLen α * (1 / 2 : ℂ) ^ f4MultiLen α)
            = ((-1 : ℂ) ^ f4MultiLen β - (-1 : ℂ) ^ f4MultiLen α) *
                ((1 / 2 : ℂ) ^ f4MultiLen α * (1 / 2 : ℂ) ^ f4MultiLen β) := by ring
          _ = 2 * (-1 : ℂ) ^ f4MultiLen β * ((1 / 2 : ℂ) ^ f4MultiLen α * (1 / 2 : ℂ) ^ f4MultiLen β) := by rw [hpar]
          _ = _ := by ring
      · rw [ite_eq_right hodd] at hpar
        calc (1 / 2 : ℂ) ^ f4MultiLen α * ((-1 : ℂ) ^ f4MultiLen β * (1 / 2 : ℂ) ^ f4MultiLen β) -
              (1 / 2 : ℂ) ^ f4MultiLen β * ((-1 : ℂ) ^ f4MultiLen α * (1 / 2 : ℂ) ^ f4MultiLen α)
            = ((-1 : ℂ) ^ f4MultiLen β - (-1 : ℂ) ^ f4MultiLen α) *
                ((1 / 2 : ℂ) ^ f4MultiLen α * (1 / 2 : ℂ) ^ f4MultiLen β) := by ring
          _ = 0 := by rw [hpar, zero_mul]
    split_ifs with hodd
    · rw [ite_eq_left hodd] at hdiff_pow
      calc (1 / 2 : ℂ) ^ f4MultiLen α * (-(1 / 2 : ℂ)) ^ f4MultiLen β * ((f1MultiFact α : ℂ) * (f1MultiFact β : ℂ))⁻¹ *
            f1IterP α (f1IterY β (f1Piece B l)) q * f4IterYP α β (f1Piece P s) q -
            (1 / 2 : ℂ) ^ f4MultiLen β * (-(1 / 2 : ℂ)) ^ f4MultiLen α * ((f1MultiFact α : ℂ) * (f1MultiFact β : ℂ))⁻¹ *
            f1IterP α (f1IterY β (f1Piece B l)) q * f4IterYP α β (f1Piece P s) q
          = ((1 / 2 : ℂ) ^ f4MultiLen α * (-(1 / 2 : ℂ)) ^ f4MultiLen β -
              (1 / 2 : ℂ) ^ f4MultiLen β * (-(1 / 2 : ℂ)) ^ f4MultiLen α) *
            (((f1MultiFact α : ℂ) * (f1MultiFact β : ℂ))⁻¹ *
              f1IterP α (f1IterY β (f1Piece B l)) q * f4IterYP α β (f1Piece P s) q) := by ring
        _ = _ := by rw [hdiff_pow]; ring
    · rw [ite_eq_right hodd] at hdiff_pow
      calc (1 / 2 : ℂ) ^ f4MultiLen α * (-(1 / 2 : ℂ)) ^ f4MultiLen β * ((f1MultiFact α : ℂ) * (f1MultiFact β : ℂ))⁻¹ *
            f1IterP α (f1IterY β (f1Piece B l)) q * f4IterYP α β (f1Piece P s) q -
            (1 / 2 : ℂ) ^ f4MultiLen β * (-(1 / 2 : ℂ)) ^ f4MultiLen α * ((f1MultiFact α : ℂ) * (f1MultiFact β : ℂ))⁻¹ *
            f1IterP α (f1IterY β (f1Piece B l)) q * f4IterYP α β (f1Piece P s) q
          = ((1 / 2 : ℂ) ^ f4MultiLen α * (-(1 / 2 : ℂ)) ^ f4MultiLen β -
              (1 / 2 : ℂ) ^ f4MultiLen β * (-(1 / 2 : ℂ)) ^ f4MultiLen α) *
            (((f1MultiFact α : ℂ) * (f1MultiFact β : ℂ))⁻¹ *
              f1IterP α (f1IterY β (f1Piece B l)) q * f4IterYP α β (f1Piece P s) q) := by ring
        _ = 0 * f4IterYP α β (f1Piece P s) q := by rw [hdiff_pow]; ring
  have hDiff0 : ∀ (l : ℕ) (f : F1PhasePt → ℂ) (q : F1PhasePt), f4WeylDiffOp B l 0 f q = 0 := by
    intro l f q
    simp [f4WeylDiffOp, f4MultiSum6, f1MultiSum, f4WeylCommCoeff, f4MultiLen]
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    rw [hComm 0 q hq]
    simp [hDiff0]
  · intro f _ q _
    unfold f4WeylDropOp f4WeylDiffOp f4MultiSum6 f1MultiSum
    simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, Nat.sub_self, Nat.add_sub_cancel_left]
    simp only [f4WeylCommCoeff, f4MultiLen, f1MultiFact, f4IterYP, f1IterP, f1IterY,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.factorial_zero, Nat.factorial_one,
      Function.iterate_zero_apply, Function.iterate_one, f1Poisson, Fin.sum_univ_three]
    norm_num
    ring
  · intro r q hq
    rw [hComm (r + 1) q hq]
    -- Drop the `l + s = r + 1` terms (`m - l - s = 0`), then reindex `Δ = r - s`:
    have hdrop0 : (∑ l ∈ Finset.range (r + 2), ∑ s ∈ Finset.range (r + 2 - l),
          f4WeylDiffOp B l (r + 1 - l - s) (f1Piece P s) q) =
        ∑ l ∈ Finset.range (r + 1), ∑ s ∈ Finset.range (r + 1 - l),
          f4WeylDiffOp B l (r + 1 - l - s) (f1Piece P s) q := by
      rw [Finset.sum_range_succ]
      have hlast : (∑ s ∈ Finset.range (r + 2 - (r + 1)),
          f4WeylDiffOp B (r + 1) (r + 1 - (r + 1) - s) (f1Piece P s) q) = 0 := by
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [show r + 1 - (r + 1) - s = 0 by omega, hDiff0]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hlr : l ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [show r + 2 - l = (r + 1 - l) + 1 by omega, Finset.sum_range_succ]
      have hlast2 : f4WeylDiffOp B l (r + 1 - l - (r + 1 - l)) (f1Piece P (r + 1 - l)) q = 0 := by
        rw [Nat.sub_self, hDiff0]
      rw [hlast2, add_zero]
    rw [hdrop0]
    unfold f4WeylDropOp
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun u _ => ⟨r - u.2, u.1⟩)
      (fun u hu => by simp only [Finset.mem_sigma, Finset.mem_range] at hu ⊢; omega)
      (fun u1 hu1 u2 hu2 h => by
        rcases u1 with ⟨l1, s1⟩; rcases u2 with ⟨l2, s2⟩
        simp only [Finset.mem_sigma, Finset.mem_range] at hu1 hu2
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        have hs : s1 = s2 := by omega
        subst hs; rcases h with ⟨_, rfl⟩; rfl)
      (fun v hv => by
        rcases v with ⟨Δ, l⟩
        simp only [Finset.mem_sigma, Finset.mem_range] at hv
        refine ⟨⟨l, r - Δ⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, ?_⟩
        simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]; omega)
      (fun u hu => by
        simp only [Finset.mem_sigma, Finset.mem_range] at hu
        rw [show r + 1 - u.1 - u.2 = r - u.2 + 1 - u.1 by omega, show r - (r - u.2) = u.2 by omega])

/-- Uniform Weyl commutator differential coefficient bound (`T_f_4` Clause 2b, `eq:gg-op-flow-differential-bound`). -/
private theorem s4Clause2b (U K : Set F1PhasePt) (B : F1DropSym) (rB M_B A_B : ℝ)
    (hU : IsOpen U) (hrB : 0 < rB) (hsub : f4Thicken K rB rB ⊆ U)
    (hB : ∀ l : ℕ, AnalyticOnNhd ℂ (f1Piece B l) U)
    (hGev : f1DropHasGevrey (f4Thicken K rB rB) B M_B A_B)
    (l k : ℕ) (hk : 1 ≤ k) (q : F1PhasePt) (hq : q ∈ K) :
    (∑ a ∈ Finset.range (k + 1),
      ∑ a0 ∈ Finset.range (a + 1), ∑ a1 ∈ Finset.range (a + 1 - a0),
        ∑ b0 ∈ Finset.range (k - a + 1), ∑ b1 ∈ Finset.range (k - a + 1 - b0),
          ‖f4WeylCommCoeff B l ![a0, a1, a - a0 - a1] ![b0, b1, (k - a) - b0 - b1] q‖) ≤
      M_B * A_B ^ l * (l.factorial : ℝ) * (6 / rB) ^ k := by
  rcases hGev with ⟨hM, hA, hB_bd⟩
  have hPsub : f4PolyBall q rB rB ⊆ U := fun z hz => hsub ⟨q, hq, hz⟩
  have hterm : ∀ a ∈ Finset.range (k + 1),
      ∀ a0 ∈ Finset.range (a + 1), ∀ a1 ∈ Finset.range (a + 1 - a0),
        ∀ b0 ∈ Finset.range (k - a + 1), ∀ b1 ∈ Finset.range (k - a + 1 - b0),
          ‖f4WeylCommCoeff B l ![a0, a1, a - a0 - a1] ![b0, b1, (k - a) - b0 - b1] q‖ ≤
            M_B * A_B ^ l * (l.factorial : ℝ) / rB ^ k := by
    intro a ha a0 ha0 a1 ha1 b0 hb0 b1 hb1
    set α : Fin 3 → ℕ := ![a0, a1, a - a0 - a1]
    set β : Fin 3 → ℕ := ![b0, b1, (k - a) - b0 - b1]
    have ha_le : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hlenα : f4MultiLen α = a := by
      have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1
      unfold f4MultiLen; simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
    have hlenβ : f4MultiLen β = k - a := by
      have := Finset.mem_range.mp hb0; have := Finset.mem_range.mp hb1
      unfold f4MultiLen; simp only [β, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
    have hlen_sum : f4MultiLen α + f4MultiLen β = k := by omega
    unfold f4WeylCommCoeff
    split_ifs
    · have hCau := s4Cauchy_6D hU (hB l) hrB hrB hPsub (fun z hz => hB_bd l z ⟨q, hq, hz⟩) β α
      unfold f4IterYP at hCau
      rw [← pow_add, show f4MultiLen β + f4MultiLen α = k by omega] at hCau
      have hmfα_pos : (0 : ℝ) < (f1MultiFact α : ℝ) := by unfold f1MultiFact; positivity
      have hmfβ_pos : (0 : ℝ) < (f1MultiFact β : ℝ) := by unfold f1MultiFact; positivity
      have h2half : (2 : ℝ) * (1 / 2 : ℝ) ^ k ≤ 1 := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [pow_succ']
        have hle1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        linarith
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, norm_mul,
          Complex.norm_natCast, Complex.norm_natCast]
      have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      have hn12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      have hnm12 : ‖(-(1 / 2 : ℂ))‖ = 1 / 2 := by norm_num
      rw [hn2, hn12, hnm12]
      calc 2 * ((1 / 2 : ℝ) ^ f4MultiLen α * (1 / 2 : ℝ) ^ f4MultiLen β *
              ((f1MultiFact α : ℝ) * (f1MultiFact β : ℝ))⁻¹) *
            ‖f1IterP α (f1IterY β (f1Piece B l)) q‖
          ≤ 2 * ((1 / 2 : ℝ) ^ f4MultiLen α * (1 / 2 : ℝ) ^ f4MultiLen β *
              ((f1MultiFact α : ℝ) * (f1MultiFact β : ℝ))⁻¹) *
            (M_B * A_B ^ l * (l.factorial : ℝ) * (f1MultiFact β : ℝ) * (f1MultiFact α : ℝ) / rB ^ k) :=
            mul_le_mul_of_nonneg_left hCau (by positivity)
        _ = (2 * (1 / 2 : ℝ) ^ k) * (M_B * A_B ^ l * (l.factorial : ℝ) / rB ^ k) := by
            rw [← pow_add, hlen_sum]
            field_simp [hmfα_pos.ne', hmfβ_pos.ne', (pow_pos hrB k).ne']
        _ ≤ 1 * (M_B * A_B ^ l * (l.factorial : ℝ) / rB ^ k) :=
            mul_le_mul_of_nonneg_right h2half (by positivity)
        _ = M_B * A_B ^ l * (l.factorial : ℝ) / rB ^ k := one_mul _
    · rw [norm_zero]; positivity
  calc (∑ a ∈ Finset.range (k + 1),
        ∑ a0 ∈ Finset.range (a + 1), ∑ a1 ∈ Finset.range (a + 1 - a0),
          ∑ b0 ∈ Finset.range (k - a + 1), ∑ b1 ∈ Finset.range (k - a + 1 - b0),
            ‖f4WeylCommCoeff B l ![a0, a1, a - a0 - a1] ![b0, b1, (k - a) - b0 - b1] q‖)
      ≤ ∑ a ∈ Finset.range (k + 1),
          ∑ _a0 ∈ Finset.range (a + 1), ∑ _a1 ∈ Finset.range (a + 1 - _a0),
            ∑ _b0 ∈ Finset.range (k - a + 1), ∑ _b1 ∈ Finset.range (k - a + 1 - _b0),
              (M_B * A_B ^ l * (l.factorial : ℝ) / rB ^ k) :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun a0 ha0 => Finset.sum_le_sum fun a1 ha1 =>
          Finset.sum_le_sum fun b0 hb0 => Finset.sum_le_sum fun b1 hb1 => hterm a ha a0 ha0 a1 ha1 b0 hb0 b1 hb1
    _ = (∑ a ∈ Finset.range (k + 1),
          ∑ _a0 ∈ Finset.range (a + 1), ∑ _a1 ∈ Finset.range (a + 1 - _a0),
            ∑ _b0 ∈ Finset.range (k - a + 1), ∑ _b1 ∈ Finset.range (k - a + 1 - _b0), (1 : ℝ)) *
          (M_B * A_B ^ l * (l.factorial : ℝ) / rB ^ k) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_mul]; simp
    _ ≤ (6 : ℝ) ^ k * (M_B * A_B ^ l * (l.factorial : ℝ) / rB ^ k) :=
        mul_le_mul_of_nonneg_right (s4MultiCount6_le_six_pow k) (by positivity)
    _ = M_B * A_B ^ l * (l.factorial : ℝ) * (6 / rB) ^ k := by rw [div_pow]; ring


/-! ### Part D: Clause (3) Classical Change-of-Variables Composition and Conjugated Operator Bound -/

private theorem s4Clause3a (j k : ℕ) (hjk : j ≤ k) :
    ((k.factorial : ℝ) / (j.factorial : ℝ)) ≤ (2 : ℝ) ^ k * ((k - j).factorial : ℝ) := by
  have hch := Nat.choose_mul_factorial_mul_factorial hjk
  have hj_pos : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hchR : (k.choose j : ℝ) * (j.factorial : ℝ) * ((k - j).factorial : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast hch
  have heq : (k.factorial : ℝ) / (j.factorial : ℝ) = (k.choose j : ℝ) * ((k - j).factorial : ℝ) := by
    field_simp [hj_pos.ne']; linarith
  rw [heq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast s4Choose_le_two_pow k j) (Nat.cast_nonneg _)

private theorem s4IterYP_sub (α β : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    ∀ q ∈ U, f4IterYP α β (fun z => f z - g z) q = f4IterYP α β f q - f4IterYP α β g q := by
  intro q hq
  have heq : (fun z => f z - g z) = fun z => f z + (-1 : ℂ) * g z := funext fun z => by ring
  have hg' : AnalyticOnNhd ℂ (fun z => (-1 : ℂ) * g z) U := fun z hz => analyticAt_const.mul (hg z hz)
  rw [heq, s4IterYP_add α β hU hf hg' q hq,
      s4IterYP_smul α β (-1) hU hg q hq]
  ring

private theorem s4IterYP_finset_sum {ι : Type} (s : Finset ι) (α β : Fin 3 → ℕ)
    {U : Set F1PhasePt} (hU : IsOpen U) (F : ι → F1PhasePt → ℂ)
    (hF : ∀ a ∈ s, AnalyticOnNhd ℂ (F a) U) :
    ∀ q ∈ U, f4IterYP α β (fun z => ∑ a ∈ s, F a z) q = ∑ a ∈ s, f4IterYP α β (F a) q := by
  classical
  induction s using Finset.induction_on with
  | empty => intro q hq; simp only [Finset.sum_empty]; exact s4IterYP_zero α β hU q hq
  | insert a t ha ih =>
    intro q hq
    have hEq : (fun z => ∑ b ∈ insert a t, F b z) = fun z => F a z + ∑ b ∈ t, F b z :=
      funext fun z => Finset.sum_insert ha
    have hFt : AnalyticOnNhd ℂ (fun z => ∑ b ∈ t, F b z) U := fun z hz =>
      Finset.analyticAt_fun_sum t fun b hb => hF b (Finset.mem_insert_of_mem hb) z hz
    rw [hEq, s4IterYP_add α β hU (hF a (Finset.mem_insert_self a t)) hFt q hq,
        ih (fun b hb => hF b (Finset.mem_insert_of_mem hb)) q hq, Finset.sum_insert ha]

private def s4IncCoord (γ : Fin 3 → ℕ) (i : Fin 3) : Fin 3 → ℕ :=
  fun j => if j = i then γ j + 1 else γ j

private theorem s4MultiLen_inc (γ : Fin 3 → ℕ) (i : Fin 3) :
    f4MultiLen (s4IncCoord γ i) = f4MultiLen γ + 1 := by
  unfold f4MultiLen s4IncCoord; fin_cases i <;> simp <;> omega

private theorem s4IterYP_incY (α β : Fin 3 → ℕ) (i : Fin 3) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    Set.EqOn (f4IterYP (s4IncCoord α i) β f) (f4IterYP α β (s4DirD (s4DirY i) f)) U := by
  intro q hq
  unfold f4IterYP
  refine s4IterP_congr β hU (fun z hz => ?_) hq
  unfold f1IterY; simp only [s4DY_eq, s4IncCoord]
  fin_cases i
  · have h0 : ∀ h, (⟨0, h⟩ : Fin 3) = 0 := fun _ => rfl
    simp only [h0, Fin.reduceEq, ↓reduceIte]
    rw [Function.iterate_succ_apply]
  · have h1 : ∀ h, (⟨1, h⟩ : Fin 3) = 1 := fun _ => rfl
    simp only [h1, Fin.reduceEq, ↓reduceIte]
    rw [Function.iterate_succ_apply]
    exact s4DirD_iter_congr (s4DirY 2) (α 2) hU
      (s4DirD_iter_congr (s4DirY 1) (α 1) hU (s4DirD_comm_iter (s4DirY 1) (s4DirY 0) (α 0) hU hf)) hz
  · have h2 : ∀ h, (⟨2, h⟩ : Fin 3) = 2 := fun _ => rfl
    simp only [h2, Fin.reduceEq, ↓reduceIte]
    rw [Function.iterate_succ_apply]
    have h0 := s4DirD_iter_analyticOnNhd (s4DirY 0) (α 0) hf
    have c1 := s4DirD_comm_iter (s4DirY 2) (s4DirY 1) (α 1) hU h0
    have c0 := s4DirD_comm_iter (s4DirY 2) (s4DirY 0) (α 0) hU hf
    exact s4DirD_iter_congr (s4DirY 2) (α 2) hU
      (fun w hw => (c1 hw).trans (s4DirD_iter_congr (s4DirY 1) (α 1) hU c0 hw)) hz

private theorem s4IterYP_incP (α β : Fin 3 → ℕ) (i : Fin 3) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    Set.EqOn (f4IterYP α (s4IncCoord β i) f) (f4IterYP α β (s4DirD (s4DirP i) f)) U := by
  intro q hq
  have hPstep : Set.EqOn (f1IterP (s4IncCoord β i) (f1IterY α f))
      (f1IterP β (s4DirD (s4DirP i) (f1IterY α f))) U := by
    intro z hz
    have hYf := s4IterY_analyticOnNhd α hf
    unfold f1IterP; simp only [s4DP_eq, s4IncCoord]
    fin_cases i
    · have h0 : ∀ h, (⟨0, h⟩ : Fin 3) = 0 := fun _ => rfl
      simp only [h0, Fin.reduceEq, ↓reduceIte]
      rw [Function.iterate_succ_apply]
    · have h1 : ∀ h, (⟨1, h⟩ : Fin 3) = 1 := fun _ => rfl
      simp only [h1, Fin.reduceEq, ↓reduceIte]
      rw [Function.iterate_succ_apply]
      exact s4DirD_iter_congr (s4DirP 2) (β 2) hU
        (s4DirD_iter_congr (s4DirP 1) (β 1) hU (s4DirD_comm_iter (s4DirP 1) (s4DirP 0) (β 0) hU hYf)) hz
    · have h2 : ∀ h, (⟨2, h⟩ : Fin 3) = 2 := fun _ => rfl
      simp only [h2, Fin.reduceEq, ↓reduceIte]
      rw [Function.iterate_succ_apply]
      have h0 := s4DirD_iter_analyticOnNhd (s4DirP 0) (β 0) hYf
      have c1 := s4DirD_comm_iter (s4DirP 2) (s4DirP 1) (β 1) hU h0
      have c0 := s4DirD_comm_iter (s4DirP 2) (s4DirP 0) (β 0) hU hYf
      exact s4DirD_iter_congr (s4DirP 2) (β 2) hU
        (fun w hw => (c1 hw).trans (s4DirD_iter_congr (s4DirP 1) (β 1) hU c0 hw)) hz
  have hYcomm : Set.EqOn (s4DirD (s4DirP i) (f1IterY α f)) (f1IterY α (s4DirD (s4DirP i) f)) U := by
    intro z hz
    have h0 := s4DirD_iter_analyticOnNhd (s4DirY 0) (α 0) hf
    have h1 := s4DirD_iter_analyticOnNhd (s4DirY 1) (α 1) h0
    unfold f1IterY; simp only [s4DY_eq]
    calc s4DirD (s4DirP i) ((s4DirD (s4DirY 2))^[α 2] ((s4DirD (s4DirY 1))^[α 1] ((s4DirD (s4DirY 0))^[α 0] f))) z
        = ((s4DirD (s4DirY 2))^[α 2] (s4DirD (s4DirP i) ((s4DirD (s4DirY 1))^[α 1] ((s4DirD (s4DirY 0))^[α 0] f)))) z :=
          s4DirD_comm_iter (s4DirP i) (s4DirY 2) (α 2) hU h1 hz
      _ = ((s4DirD (s4DirY 2))^[α 2] ((s4DirD (s4DirY 1))^[α 1] (s4DirD (s4DirP i) ((s4DirD (s4DirY 0))^[α 0] f)))) z :=
          s4DirD_iter_congr (s4DirY 2) (α 2) hU (s4DirD_comm_iter (s4DirP i) (s4DirY 1) (α 1) hU h0) hz
      _ = ((s4DirD (s4DirY 2))^[α 2] ((s4DirD (s4DirY 1))^[α 1] ((s4DirD (s4DirY 0))^[α 0] (s4DirD (s4DirP i) f)))) z :=
          s4DirD_iter_congr (s4DirY 2) (α 2) hU
            (s4DirD_iter_congr (s4DirY 1) (α 1) hU (s4DirD_comm_iter (s4DirP i) (s4DirY 0) (α 0) hU hf)) hz
  unfold f4IterYP
  exact (hPstep hq).trans (s4IterP_congr β hU hYcomm hq)

private theorem s4Decomp_pos (α β : Fin 3 → ℕ) (hpos : 1 ≤ f4MultiLen α + f4MultiLen β) :
    (∃ (i : Fin 3) (α' : Fin 3 → ℕ), α = s4IncCoord α' i ∧ f4MultiLen α' + f4MultiLen β + 1 = f4MultiLen α + f4MultiLen β) ∨
    (∃ (i : Fin 3) (β' : Fin 3 → ℕ), β = s4IncCoord β' i ∧ f4MultiLen α + f4MultiLen β' + 1 = f4MultiLen α + f4MultiLen β) := by
  have hex : (∃ i : Fin 3, 1 ≤ α i) ∨ (∃ i : Fin 3, 1 ≤ β i) := by
    by_contra h
    have h1 : α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 := ⟨by by_contra h0; exact h (Or.inl ⟨0, by omega⟩),
      by by_contra h0; exact h (Or.inl ⟨1, by omega⟩), by by_contra h0; exact h (Or.inl ⟨2, by omega⟩)⟩
    have h2 : β 0 = 0 ∧ β 1 = 0 ∧ β 2 = 0 := ⟨by by_contra h0; exact h (Or.inr ⟨0, by omega⟩),
      by by_contra h0; exact h (Or.inr ⟨1, by omega⟩), by by_contra h0; exact h (Or.inr ⟨2, by omega⟩)⟩
    unfold f4MultiLen at hpos; omega
  rcases hex with ⟨i, hi⟩ | ⟨i, hi⟩
  · left
    refine ⟨i, fun j => if j = i then α j - 1 else α j, ?_, ?_⟩
    · ext j; unfold s4IncCoord; by_cases hji : j = i
      · subst hji; simp; omega
      · simp [hji]
    · have := s4MultiLen_inc (fun j => if j = i then α j - 1 else α j) i
      have heq : s4IncCoord (fun j => if j = i then α j - 1 else α j) i = α := by
        ext j; unfold s4IncCoord; by_cases hji : j = i
        · subst hji; simp; omega
        · simp [hji]
      rw [heq] at this; omega
  · right
    refine ⟨i, fun j => if j = i then β j - 1 else β j, ?_, ?_⟩
    · ext j; unfold s4IncCoord; by_cases hji : j = i
      · subst hji; simp; omega
      · simp [hji]
    · have := s4MultiLen_inc (fun j => if j = i then β j - 1 else β j) i
      have heq : s4IncCoord (fun j => if j = i then β j - 1 else β j) i = β := by
        ext j; unfold s4IncCoord; by_cases hji : j = i
        · subst hji; simp; omega
        · simp [hji]
      rw [heq] at this; omega

private theorem s4IterYP_mul_zero {U : Set F1PhasePt} (hU : IsOpen U) {q : F1PhasePt} (hq : q ∈ U)
    (n : ℕ) :
    ∀ {g h : F1PhasePt → ℂ}, AnalyticOnNhd ℂ g U → AnalyticOnNhd ℂ h U →
      (∀ μ ν : Fin 3 → ℕ, f4MultiLen μ + f4MultiLen ν ≤ n → f4IterYP μ ν g q = 0) →
      ∀ α β : Fin 3 → ℕ, f4MultiLen α + f4MultiLen β ≤ n →
        f4IterYP α β (fun z => g z * h z) q = 0 := by
  induction n with
  | zero =>
    intro g h _ _ hg0 α β hle
    have hα : α = 0 := by ext i; fin_cases i <;> (unfold f4MultiLen at hle; simp; omega)
    have hβ : β = 0 := by ext i; fin_cases i <;> (unfold f4MultiLen at hle; simp; omega)
    subst hα; subst hβ
    have h0 := hg0 0 0 (by simp [f4MultiLen])
    simp only [f4IterYP, f1IterP, f1IterY, Pi.zero_apply, Function.iterate_zero_apply] at h0 ⊢
    rw [h0, zero_mul]
  | succ n ih =>
    intro g h hg hh hg0 α β hle
    by_cases h0 : f4MultiLen α + f4MultiLen β = 0
    · have hα : α = 0 := by ext i; fin_cases i <;> (unfold f4MultiLen at h0; simp; omega)
      have hβ : β = 0 := by ext i; fin_cases i <;> (unfold f4MultiLen at h0; simp; omega)
      subst hα; subst hβ
      have hz := hg0 0 0 (by simp [f4MultiLen])
      simp only [f4IterYP, f1IterP, f1IterY, Pi.zero_apply, Function.iterate_zero_apply] at hz ⊢
      rw [hz, zero_mul]
    · have hgh : AnalyticOnNhd ℂ (fun z => g z * h z) U := fun z hz => (hg z hz).mul (hh z hz)
      rcases s4Decomp_pos α β (by omega) with ⟨i, α', rfl, hlen'⟩ | ⟨i, β', rfl, hlen'⟩
      · rw [s4IterYP_incY α' β i hU hgh hq]
        have hEq : Set.EqOn (s4DirD (s4DirY i) (fun z => g z * h z))
            (fun z => s4DirD (s4DirY i) g z * h z + g z * s4DirD (s4DirY i) h z) U :=
          fun z hz => s4DirD_mul (s4DirY i) (hg z hz) (hh z hz)
        have ha1 : AnalyticOnNhd ℂ (fun z => s4DirD (s4DirY i) g z * h z) U :=
          fun z hz => (s4DirD_analyticOnNhd _ hg z hz).mul (hh z hz)
        have ha2 : AnalyticOnNhd ℂ (fun z => g z * s4DirD (s4DirY i) h z) U :=
          fun z hz => (hg z hz).mul (s4DirD_analyticOnNhd _ hh z hz)
        rw [s4IterYP_congr α' β hU hEq hq, s4IterYP_add α' β hU ha1 ha2 q hq]
        have ht1 := ih (s4DirD_analyticOnNhd (s4DirY i) hg) hh (fun μ ν hμν => by
          rw [← s4IterYP_incY μ ν i hU hg hq]
          exact hg0 _ _ (by rw [s4MultiLen_inc]; omega)) α' β (by omega)
        have ht2 := ih hg (s4DirD_analyticOnNhd (s4DirY i) hh) (fun μ ν hμν => hg0 μ ν (by omega)) α' β (by omega)
        rw [ht1, ht2, add_zero]
      · rw [s4IterYP_incP α β' i hU hgh hq]
        have hEq : Set.EqOn (s4DirD (s4DirP i) (fun z => g z * h z))
            (fun z => s4DirD (s4DirP i) g z * h z + g z * s4DirD (s4DirP i) h z) U :=
          fun z hz => s4DirD_mul (s4DirP i) (hg z hz) (hh z hz)
        have ha1 : AnalyticOnNhd ℂ (fun z => s4DirD (s4DirP i) g z * h z) U :=
          fun z hz => (s4DirD_analyticOnNhd _ hg z hz).mul (hh z hz)
        have ha2 : AnalyticOnNhd ℂ (fun z => g z * s4DirD (s4DirP i) h z) U :=
          fun z hz => (hg z hz).mul (s4DirD_analyticOnNhd _ hh z hz)
        rw [s4IterYP_congr α β' hU hEq hq, s4IterYP_add α β' hU ha1 ha2 q hq]
        have ht1 := ih (s4DirD_analyticOnNhd (s4DirP i) hg) hh (fun μ ν hμν => by
          rw [← s4IterYP_incP μ ν i hU hg hq]
          exact hg0 _ _ (by rw [s4MultiLen_inc]; omega)) α β' (by omega)
        have ht2 := ih hg (s4DirD_analyticOnNhd (s4DirP i) hh) (fun μ ν hμν => hg0 μ ν (by omega)) α β' (by omega)
        rw [ht1, ht2, add_zero]

private theorem s4PhasePt_decomp (v : F1PhasePt) :
    v = ∑ k : Fin 3, (v.1 k • s4DirY k + v.2 k • s4DirP k) := by
  ext i <;>
    simp [s4DirY, s4DirP, Fin.sum_univ_three] <;>
    fin_cases i <;> simp

private theorem s4DirD_comp_chain (v : F1PhasePt) {U_src U_big : Set F1PhasePt}
    {Φ : F1PhasePt → F1PhasePt} {R : F1PhasePt → ℂ}
    (hΦ : AnalyticOnNhd ℂ Φ U_big) (hR : AnalyticOnNhd ℂ R U_src)
    {w : F1PhasePt} (hw : w ∈ U_big) (hΦw : Φ w ∈ U_src) :
    s4DirD v (fun z => R (Φ z)) w =
      ∑ k : Fin 3,
        (s4DirD (s4DirY k) R (Φ w) * s4DirD v (fun z => (Φ z).1 k) w +
         s4DirD (s4DirP k) R (Φ w) * s4DirD v (fun z => (Φ z).2 k) w) := by
  have hcomp := (hR (Φ w) hΦw).differentiableAt.hasFDerivAt.comp w (hΦ w hw).differentiableAt.hasFDerivAt
  unfold s4DirD
  change fderiv ℂ (R ∘ Φ) w v = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  set u : F1PhasePt := fderiv ℂ Φ w v
  have hu : u = ∑ k : Fin 3, (u.1 k • s4DirY k + u.2 k • s4DirP k) := s4PhasePt_decomp u
  conv_lhs => rw [hu]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hu1 : u.1 k = fderiv ℂ (fun z => (Φ z).1 k) w v := by
    let proj1 : F1PhasePt →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) k).comp
        (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
    have hp := proj1.hasFDerivAt.comp w (hΦ w hw).differentiableAt.hasFDerivAt
    change proj1 (fderiv ℂ Φ w v) = fderiv ℂ (proj1 ∘ Φ) w v
    rw [hp.fderiv]; rfl
  have hu2 : u.2 k = fderiv ℂ (fun z => (Φ z).2 k) w v := by
    let proj2 : F1PhasePt →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) k).comp
        (ContinuousLinearMap.snd ℂ F1Coord F1Coord)
    have hp := proj2.hasFDerivAt.comp w (hΦ w hw).differentiableAt.hasFDerivAt
    change proj2 (fderiv ℂ Φ w v) = fderiv ℂ (proj2 ∘ Φ) w v
    rw [hp.fderiv]; rfl
  rw [hu1, hu2]; ring

private theorem s4IterYP_zero_comp {U_src U_big : Set F1PhasePt} (hUsrc : IsOpen U_src) (hUbig : IsOpen U_big)
    {Φ : F1PhasePt → F1PhasePt} (hΦ : AnalyticOnNhd ℂ Φ U_big)
    {q : F1PhasePt} (hq : q ∈ U_big) (hΦq : Φ q ∈ U_src) (n : ℕ) :
    ∀ {R : F1PhasePt → ℂ}, AnalyticOnNhd ℂ R U_src →
      (∀ μ ν : Fin 3 → ℕ, f4MultiLen μ + f4MultiLen ν ≤ n → f4IterYP μ ν R (Φ q) = 0) →
      ∀ α β : Fin 3 → ℕ, f4MultiLen α + f4MultiLen β ≤ n →
        f4IterYP α β (fun w => R (Φ w)) q = 0 := by
  let W : Set F1PhasePt := U_big ∩ Φ ⁻¹' U_src
  have hW : IsOpen W := hΦ.continuousOn.isOpen_inter_preimage hUbig hUsrc
  have hqW : q ∈ W := ⟨hq, hΦq⟩
  have hΦW : AnalyticOnNhd ℂ Φ W := hΦ.mono Set.inter_subset_left
  have hΦ_coord1 : ∀ k : Fin 3, AnalyticOnNhd ℂ (fun z => (Φ z).1 k) W := fun k z hz =>
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) k).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt (Φ z)).comp (hΦW z hz)
  have hΦ_coord2 : ∀ k : Fin 3, AnalyticOnNhd ℂ (fun z => (Φ z).2 k) W := fun k z hz =>
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) k).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt (Φ z)).comp (hΦW z hz)
  have hMain : ∀ m : ℕ, ∀ {R : F1PhasePt → ℂ}, AnalyticOnNhd ℂ R U_src →
      (∀ μ ν : Fin 3 → ℕ, f4MultiLen μ + f4MultiLen ν ≤ m → f4IterYP μ ν R (Φ q) = 0) →
      ∀ α β : Fin 3 → ℕ, f4MultiLen α + f4MultiLen β ≤ m →
        f4IterYP α β (fun w => R (Φ w)) q = 0 := by
    intro m
    induction m with
    | zero =>
      intro R _ hR0 α β hle
      have hα : α = 0 := by ext i; fin_cases i <;> (unfold f4MultiLen at hle; simp; omega)
      have hβ : β = 0 := by ext i; fin_cases i <;> (unfold f4MultiLen at hle; simp; omega)
      subst hα; subst hβ
      exact hR0 0 0 (by simp [f4MultiLen])
    | succ m ih =>
      intro R hR hR0 α β hle
      have hRW : AnalyticOnNhd ℂ (fun w => R (Φ w)) W := fun z hz => (hR (Φ z) hz.2).comp (hΦW z hz)
      by_cases h0 : f4MultiLen α + f4MultiLen β = 0
      · have hα : α = 0 := by ext i; fin_cases i <;> (unfold f4MultiLen at h0; simp; omega)
        have hβ : β = 0 := by ext i; fin_cases i <;> (unfold f4MultiLen at h0; simp; omega)
        subst hα; subst hβ
        exact hR0 0 0 (by simp [f4MultiLen])
      · have hstep : ∀ (v : F1PhasePt) (α' β' : Fin 3 → ℕ), f4MultiLen α' + f4MultiLen β' ≤ m →
            f4IterYP α' β' (s4DirD v (fun w => R (Φ w))) q = 0 := by
          intro v α' β' hle'
          have hEq : Set.EqOn (s4DirD v (fun w => R (Φ w)))
              (fun w => ∑ k : Fin 3,
                (s4DirD (s4DirY k) R (Φ w) * s4DirD v (fun z => (Φ z).1 k) w +
                 s4DirD (s4DirP k) R (Φ w) * s4DirD v (fun z => (Φ z).2 k) w)) W :=
            fun w hw => s4DirD_comp_chain v hΦ hR hw.1 hw.2
          rw [s4IterYP_congr α' β' hW hEq hqW]
          have hTermAna : ∀ k : Fin 3, AnalyticOnNhd ℂ
              (fun w => s4DirD (s4DirY k) R (Φ w) * s4DirD v (fun z => (Φ z).1 k) w +
                s4DirD (s4DirP k) R (Φ w) * s4DirD v (fun z => (Φ z).2 k) w) W := fun k z hz =>
            (((s4DirD_analyticOnNhd (s4DirY k) hR (Φ z) hz.2).comp (hΦW z hz)).mul
              (s4DirD_analyticOnNhd v (hΦ_coord1 k) z hz)).add
            (((s4DirD_analyticOnNhd (s4DirP k) hR (Φ z) hz.2).comp (hΦW z hz)).mul
              (s4DirD_analyticOnNhd v (hΦ_coord2 k) z hz))
          rw [s4IterYP_finset_sum Finset.univ α' β' hW _ (fun k _ => hTermAna k) q hqW]
          refine Finset.sum_eq_zero fun k _ => ?_
          have hRY : AnalyticOnNhd ℂ (s4DirD (s4DirY k) R) U_src := s4DirD_analyticOnNhd (s4DirY k) hR
          have hRP : AnalyticOnNhd ℂ (s4DirD (s4DirP k) R) U_src := s4DirD_analyticOnNhd (s4DirP k) hR
          have ha1 : AnalyticOnNhd ℂ (fun w => s4DirD (s4DirY k) R (Φ w) * s4DirD v (fun z => (Φ z).1 k) w) W :=
            fun z hz => ((hRY (Φ z) hz.2).comp (hΦW z hz)).mul (s4DirD_analyticOnNhd v (hΦ_coord1 k) z hz)
          have ha2 : AnalyticOnNhd ℂ (fun w => s4DirD (s4DirP k) R (Φ w) * s4DirD v (fun z => (Φ z).2 k) w) W :=
            fun z hz => ((hRP (Φ z) hz.2).comp (hΦW z hz)).mul (s4DirD_analyticOnNhd v (hΦ_coord2 k) z hz)
          rw [s4IterYP_add α' β' hW ha1 ha2 q hqW]
          have hz1 : f4IterYP α' β' (fun w => s4DirD (s4DirY k) R (Φ w) * s4DirD v (fun z => (Φ z).1 k) w) q = 0 :=
            s4IterYP_mul_zero hW hqW m
              (fun z hz => (hRY (Φ z) hz.2).comp (hΦW z hz)) (s4DirD_analyticOnNhd v (hΦ_coord1 k))
              (fun μ ν hμν => ih hRY (fun μ' ν' hμ' => by
                rw [← s4IterYP_incY μ' ν' k hUsrc hR hΦq]; exact hR0 _ _ (by rw [s4MultiLen_inc]; omega)) μ ν hμν)
              α' β' hle'
          have hz2 : f4IterYP α' β' (fun w => s4DirD (s4DirP k) R (Φ w) * s4DirD v (fun z => (Φ z).2 k) w) q = 0 :=
            s4IterYP_mul_zero hW hqW m
              (fun z hz => (hRP (Φ z) hz.2).comp (hΦW z hz)) (s4DirD_analyticOnNhd v (hΦ_coord2 k))
              (fun μ ν hμν => ih hRP (fun μ' ν' hμ' => by
                rw [← s4IterYP_incP μ' ν' k hUsrc hR hΦq]; exact hR0 _ _ (by rw [s4MultiLen_inc]; omega)) μ ν hμν)
              α' β' hle'
          rw [hz1, hz2, add_zero]
        rcases s4Decomp_pos α β (by omega) with ⟨i, α', rfl, hlen'⟩ | ⟨i, β', rfl, hlen'⟩
        · rw [s4IterYP_incY α' β i hW hRW hqW]; exact hstep (s4DirY i) α' β (by omega)
        · rw [s4IterYP_incP α β' i hW hRW hqW]; exact hstep (s4DirP i) α β' (by omega)
  intro R hR hR0 α β hle
  exact hMain n hR hR0 α β hle

private theorem s4DirD_iter_mul_indep (v : F1PhasePt) (n : ℕ) {f g : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f Set.univ) (hg : AnalyticOnNhd ℂ g Set.univ)
    (hg0 : ∀ z : F1PhasePt, s4DirD v g z = 0) :
    (s4DirD v)^[n] (fun z => f z * g z) = fun z => ((s4DirD v)^[n] f z) * g z := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply]
    have h1 : s4DirD v (fun z => f z * g z) = fun z => s4DirD v f z * g z := by
      ext z; rw [s4DirD_mul v (hf z trivial) (hg z trivial), hg0 z, mul_zero, add_zero]
    rw [h1]
    exact ih (s4DirD_analyticOnNhd v hf)

private theorem s4DirD_iter_linear_pow (v : F1PhasePt) (L : F1PhasePt →L[ℂ] ℂ) (c : ℂ)
    (hLv : L v = 1) (m n : ℕ) :
    (s4DirD v)^[n] (fun z => (L z - c) ^ m) =
      fun z => (Nat.descFactorial m n : ℂ) * (L z - c) ^ (m - n) := by
  induction n generalizing m with
  | zero => ext z; simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply]
    have h1 : s4DirD v (fun z => (L z - c) ^ m) = fun z => (m : ℂ) * (L z - c) ^ (m - 1) := by
      ext z
      have hsub : HasFDerivAt (fun w : F1PhasePt => L w - c) L z := L.hasFDerivAt.sub_const c
      have hpow := hsub.pow m
      unfold s4DirD
      rw [hpow.fderiv]
      simp [smul_eq_mul, hLv]
    rw [h1]
    have hana : AnalyticOnNhd ℂ (fun z => (L z - c) ^ (m - 1)) Set.univ := fun z _ =>
      ((L.analyticAt z).sub analyticAt_const).pow (m - 1)
    have hsm : (s4DirD v)^[n] (fun z => (m : ℂ) * (L z - c) ^ (m - 1)) =
        fun z => (m : ℂ) * (s4DirD v)^[n] (fun w => (L w - c) ^ (m - 1)) z :=
      funext fun z => s4DirD_iter_smul v n (m : ℂ) isOpen_univ hana z trivial
    rw [hsm, ih (m - 1)]
    ext z
    cases m with
    | zero => simp [Nat.descFactorial]
    | succ m =>
      have hdesc : ∀ k : ℕ, (m + 1).descFactorial (k + 1) = (m + 1) * m.descFactorial k := by
        intro k
        induction k with
        | zero => simp [Nat.descFactorial]
        | succ k ihk =>
          rw [Nat.descFactorial_succ, ihk, Nat.descFactorial_succ]
          have : m + 1 - (k + 1) = m - k := by omega
          rw [this]; ring
      rw [Nat.add_sub_cancel, hdesc n]
      push_cast; ring

private theorem s4DescFact_zero_pow (m n : ℕ) :
    (Nat.descFactorial m n : ℂ) * (0 : ℂ) ^ (m - n) = if n = m then (m.factorial : ℂ) else 0 := by
  by_cases hnm : n = m
  · subst hnm; simp [Nat.descFactorial_self]
  · rw [ite_eq_right hnm]
    by_cases hlt : n < m
    · rw [zero_pow (by omega), mul_zero]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_mul]

private theorem s4IterYP_phaseMonomial (α β γY γP : Fin 3 → ℕ) (p0 : F1PhasePt) :
    f4IterYP α β (fun z => f4PhaseMonomial γY γP (f4PhaseSub z p0)) p0 =
      if α = γY ∧ β = γP then (f1MultiFact γY : ℂ) * (f1MultiFact γP : ℂ) else 0 := by
  let LY : Fin 3 → (F1PhasePt →L[ℂ] ℂ) := fun i =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
  let LP : Fin 3 → (F1PhasePt →L[ℂ] ℂ) := fun i =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)
  have hY_indep : ∀ (i j : Fin 3) (m : ℕ), i ≠ j →
      ∀ z : F1PhasePt, s4DirD (s4DirY i) (fun w => (LY j w - p0.1 j) ^ m) z = 0 := fun i j m hij z => by
    unfold s4DirD
    rw [((LY j).hasFDerivAt.sub_const (p0.1 j)).pow m |>.fderiv]
    have h0 : LY j (s4DirY i) = 0 := by
      change Pi.single (M := fun _ : Fin 3 => ℂ) i (1 : ℂ) j = 0
      exact Pi.single_eq_of_ne (Ne.symm hij) _
    simp [h0]
  have hYP_indep : ∀ (i j : Fin 3) (m : ℕ),
      ∀ z : F1PhasePt, s4DirD (s4DirY i) (fun w => (LP j w - p0.2 j) ^ m) z = 0 := fun i j m z => by
    unfold s4DirD
    rw [((LP j).hasFDerivAt.sub_const (p0.2 j)).pow m |>.fderiv]
    have h0 : LP j (s4DirY i) = 0 := rfl
    simp [h0]
  have hPY_indep : ∀ (i j : Fin 3) (m : ℕ),
      ∀ z : F1PhasePt, s4DirD (s4DirP i) (fun w => (LY j w - p0.1 j) ^ m) z = 0 := fun i j m z => by
    unfold s4DirD
    rw [((LY j).hasFDerivAt.sub_const (p0.1 j)).pow m |>.fderiv]
    have h0 : LY j (s4DirP i) = 0 := rfl
    simp [h0]
  have hP_indep : ∀ (i j : Fin 3) (m : ℕ), i ≠ j →
      ∀ z : F1PhasePt, s4DirD (s4DirP i) (fun w => (LP j w - p0.2 j) ^ m) z = 0 := fun i j m hij z => by
    unfold s4DirD
    rw [((LP j).hasFDerivAt.sub_const (p0.2 j)).pow m |>.fderiv]
    have h0 : LP j (s4DirP i) = 0 := by
      change Pi.single (M := fun _ : Fin 3 => ℂ) i (1 : ℂ) j = 0
      exact Pi.single_eq_of_ne (Ne.symm hij) _
    simp [h0]
  have hLY_one : ∀ i : Fin 3, LY i (s4DirY i) = 1 := fun i => by
    change Pi.single (M := fun _ : Fin 3 => ℂ) i (1 : ℂ) i = 1; simp
  have hLP_one : ∀ i : Fin 3, LP i (s4DirP i) = 1 := fun i => by
    change Pi.single (M := fun _ : Fin 3 => ℂ) i (1 : ℂ) i = 1; simp
  have hanaY : ∀ (i : Fin 3) (m : ℕ), AnalyticOnNhd ℂ (fun w => (LY i w - p0.1 i) ^ m) Set.univ :=
    fun i m z _ => (((LY i).analyticAt z).sub analyticAt_const).pow m
  have hanaP : ∀ (i : Fin 3) (m : ℕ), AnalyticOnNhd ℂ (fun w => (LP i w - p0.2 i) ^ m) Set.univ :=
    fun i m z _ => (((LP i).analyticAt z).sub analyticAt_const).pow m
  have hindep_mul : ∀ (v : F1PhasePt) {f g : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ f Set.univ → AnalyticOnNhd ℂ g Set.univ →
      (∀ z, s4DirD v f z = 0) → (∀ z, s4DirD v g z = 0) →
      ∀ z, s4DirD v (fun w => f w * g w) z = 0 := fun v f g hf hg hf0 hg0 z => by
    rw [s4DirD_mul v (hf z trivial) (hg z trivial), hf0 z, hg0 z]; ring
  let pY (i : Fin 3) (m : ℕ) : F1PhasePt → ℂ := fun z => (LY i z - p0.1 i) ^ m
  let pP (i : Fin 3) (m : ℕ) : F1PhasePt → ℂ := fun z => (LP i z - p0.2 i) ^ m
  have hana_mul : ∀ {f g : F1PhasePt → ℂ}, AnalyticOnNhd ℂ f Set.univ → AnalyticOnNhd ℂ g Set.univ →
      AnalyticOnNhd ℂ (fun z => f z * g z) Set.univ := fun hf hg z hz => (hf z hz).mul (hg z hz)
  have hprod_step : ∀ (v : F1PhasePt) (n : ℕ) (f g : F1PhasePt → ℂ) (c : ℂ),
      AnalyticOnNhd ℂ f Set.univ → AnalyticOnNhd ℂ g Set.univ →
      (∀ z, s4DirD v g z = 0) →
      (s4DirD v)^[n] (fun z => c * (f z * g z)) = fun z => c * (((s4DirD v)^[n] f z) * g z) := by
    intro v n f g c hf hg hg0
    ext z
    rw [s4DirD_iter_smul v n c isOpen_univ (hana_mul hf hg) z trivial,
        s4DirD_iter_mul_indep v n hf hg hg0]
  have hLY_app : ∀ (i : Fin 3) (z : F1PhasePt), LY i z = z.1 i := fun _ _ => rfl
  have hLP_app : ∀ (i : Fin 3) (z : F1PhasePt), LP i z = z.2 i := fun _ _ => rfl
  have hMono : (fun z => f4PhaseMonomial γY γP (f4PhaseSub z p0)) =
      fun z => (1 : ℂ) * (pY 0 (γY 0) z * (pY 1 (γY 1) z * (pY 2 (γY 2) z *
        (pP 0 (γP 0) z * (pP 1 (γP 1) z * pP 2 (γP 2) z))))) := by
    ext z; unfold f4PhaseMonomial f4PhaseSub
    simp only [pY, pP, hLY_app, hLP_app, Pi.sub_apply]
    ring
  unfold f4IterYP f1IterP f1IterY; simp only [s4DY_eq, s4DP_eq]
  rw [hMono]
  -- Step 1: `(s4DirD (s4DirY 0))^[α 0]`
  have h1 : (s4DirD (s4DirY 0))^[α 0] (fun z => (1 : ℂ) * (pY 0 (γY 0) z * (pY 1 (γY 1) z *
        (pY 2 (γY 2) z * (pP 0 (γP 0) z * (pP 1 (γP 1) z * pP 2 (γP 2) z)))))) =
      fun z => (Nat.descFactorial (γY 0) (α 0) : ℂ) * (pY 1 (γY 1) z * (pY 0 (γY 0 - α 0) z *
        (pY 2 (γY 2) z * (pP 0 (γP 0) z * (pP 1 (γP 1) z * pP 2 (γP 2) z))))) := by
    rw [hprod_step (s4DirY 0) (α 0) (pY 0 (γY 0))
      (fun z => pY 1 (γY 1) z * (pY 2 (γY 2) z * (pP 0 (γP 0) z * (pP 1 (γP 1) z * pP 2 (γP 2) z)))) 1
      (hanaY 0 _)
      (hana_mul (hanaY 1 _) (hana_mul (hanaY 2 _) (hana_mul (hanaP 0 _) (hana_mul (hanaP 1 _) (hanaP 2 _)))))
      (hindep_mul _ (hanaY 1 _) (hana_mul (hanaY 2 _) (hana_mul (hanaP 0 _) (hana_mul (hanaP 1 _) (hanaP 2 _))))
        (hY_indep 0 1 _ (by decide))
        (hindep_mul _ (hanaY 2 _) (hana_mul (hanaP 0 _) (hana_mul (hanaP 1 _) (hanaP 2 _)))
          (hY_indep 0 2 _ (by decide))
          (hindep_mul _ (hanaP 0 _) (hana_mul (hanaP 1 _) (hanaP 2 _))
            (hYP_indep 0 0 _) (hindep_mul _ (hanaP 1 _) (hanaP 2 _) (hYP_indep 0 1 _) (hYP_indep 0 2 _)))))]
    rw [s4DirD_iter_linear_pow (s4DirY 0) (LY 0) (p0.1 0) (hLY_one 0) (γY 0) (α 0)]
    ext z; simp only [pY]; ring
  rw [h1]
  -- Step 2: `(s4DirD (s4DirY 1))^[α 1]`
  have h2 : (s4DirD (s4DirY 1))^[α 1] (fun z => (Nat.descFactorial (γY 0) (α 0) : ℂ) * (pY 1 (γY 1) z *
        (pY 0 (γY 0 - α 0) z * (pY 2 (γY 2) z * (pP 0 (γP 0) z * (pP 1 (γP 1) z * pP 2 (γP 2) z)))))) =
      fun z => ((Nat.descFactorial (γY 0) (α 0) : ℂ) * (Nat.descFactorial (γY 1) (α 1) : ℂ)) *
        (pY 2 (γY 2) z * (pY 0 (γY 0 - α 0) z * (pY 1 (γY 1 - α 1) z *
          (pP 0 (γP 0) z * (pP 1 (γP 1) z * pP 2 (γP 2) z))))) := by
    rw [hprod_step (s4DirY 1) (α 1) (pY 1 (γY 1))
      (fun z => pY 0 (γY 0 - α 0) z * (pY 2 (γY 2) z * (pP 0 (γP 0) z * (pP 1 (γP 1) z * pP 2 (γP 2) z)))) _
      (hanaY 1 _)
      (hana_mul (hanaY 0 _) (hana_mul (hanaY 2 _) (hana_mul (hanaP 0 _) (hana_mul (hanaP 1 _) (hanaP 2 _)))))
      (hindep_mul _ (hanaY 0 _) (hana_mul (hanaY 2 _) (hana_mul (hanaP 0 _) (hana_mul (hanaP 1 _) (hanaP 2 _))))
        (hY_indep 1 0 _ (by decide))
        (hindep_mul _ (hanaY 2 _) (hana_mul (hanaP 0 _) (hana_mul (hanaP 1 _) (hanaP 2 _)))
          (hY_indep 1 2 _ (by decide))
          (hindep_mul _ (hanaP 0 _) (hana_mul (hanaP 1 _) (hanaP 2 _))
            (hYP_indep 1 0 _) (hindep_mul _ (hanaP 1 _) (hanaP 2 _) (hYP_indep 1 1 _) (hYP_indep 1 2 _)))))]
    rw [s4DirD_iter_linear_pow (s4DirY 1) (LY 1) (p0.1 1) (hLY_one 1) (γY 1) (α 1)]
    ext z; simp only [pY]; ring
  rw [h2]
  -- Step 3: `(s4DirD (s4DirY 2))^[α 2]`
  have h3 : (s4DirD (s4DirY 2))^[α 2] (fun z => ((Nat.descFactorial (γY 0) (α 0) : ℂ) * (Nat.descFactorial (γY 1) (α 1) : ℂ)) *
        (pY 2 (γY 2) z * (pY 0 (γY 0 - α 0) z * (pY 1 (γY 1 - α 1) z *
          (pP 0 (γP 0) z * (pP 1 (γP 1) z * pP 2 (γP 2) z)))))) =
      fun z => ((Nat.descFactorial (γY 0) (α 0) : ℂ) * (Nat.descFactorial (γY 1) (α 1) : ℂ) *
        (Nat.descFactorial (γY 2) (α 2) : ℂ)) *
        (pP 0 (γP 0) z * (pY 0 (γY 0 - α 0) z * (pY 1 (γY 1 - α 1) z *
          (pY 2 (γY 2 - α 2) z * (pP 1 (γP 1) z * pP 2 (γP 2) z))))) := by
    rw [hprod_step (s4DirY 2) (α 2) (pY 2 (γY 2))
      (fun z => pY 0 (γY 0 - α 0) z * (pY 1 (γY 1 - α 1) z * (pP 0 (γP 0) z * (pP 1 (γP 1) z * pP 2 (γP 2) z)))) _
      (hanaY 2 _)
      (hana_mul (hanaY 0 _) (hana_mul (hanaY 1 _) (hana_mul (hanaP 0 _) (hana_mul (hanaP 1 _) (hanaP 2 _)))))
      (hindep_mul _ (hanaY 0 _) (hana_mul (hanaY 1 _) (hana_mul (hanaP 0 _) (hana_mul (hanaP 1 _) (hanaP 2 _))))
        (hY_indep 2 0 _ (by decide))
        (hindep_mul _ (hanaY 1 _) (hana_mul (hanaP 0 _) (hana_mul (hanaP 1 _) (hanaP 2 _)))
          (hY_indep 2 1 _ (by decide))
          (hindep_mul _ (hanaP 0 _) (hana_mul (hanaP 1 _) (hanaP 2 _))
            (hYP_indep 2 0 _) (hindep_mul _ (hanaP 1 _) (hanaP 2 _) (hYP_indep 2 1 _) (hYP_indep 2 2 _)))))]
    rw [s4DirD_iter_linear_pow (s4DirY 2) (LY 2) (p0.1 2) (hLY_one 2) (γY 2) (α 2)]
    ext z; simp only [pY]; ring
  rw [h3]
  -- Step 4: `(s4DirD (s4DirP 0))^[β 0]`
  have h4 : (s4DirD (s4DirP 0))^[β 0] (fun z => ((Nat.descFactorial (γY 0) (α 0) : ℂ) * (Nat.descFactorial (γY 1) (α 1) : ℂ) *
        (Nat.descFactorial (γY 2) (α 2) : ℂ)) *
        (pP 0 (γP 0) z * (pY 0 (γY 0 - α 0) z * (pY 1 (γY 1 - α 1) z *
          (pY 2 (γY 2 - α 2) z * (pP 1 (γP 1) z * pP 2 (γP 2) z)))))) =
      fun z => ((Nat.descFactorial (γY 0) (α 0) : ℂ) * (Nat.descFactorial (γY 1) (α 1) : ℂ) *
        (Nat.descFactorial (γY 2) (α 2) : ℂ) * (Nat.descFactorial (γP 0) (β 0) : ℂ)) *
        (pP 1 (γP 1) z * (pY 0 (γY 0 - α 0) z * (pY 1 (γY 1 - α 1) z *
          (pY 2 (γY 2 - α 2) z * (pP 0 (γP 0 - β 0) z * pP 2 (γP 2) z))))) := by
    rw [hprod_step (s4DirP 0) (β 0) (pP 0 (γP 0))
      (fun z => pY 0 (γY 0 - α 0) z * (pY 1 (γY 1 - α 1) z * (pY 2 (γY 2 - α 2) z * (pP 1 (γP 1) z * pP 2 (γP 2) z)))) _
      (hanaP 0 _)
      (hana_mul (hanaY 0 _) (hana_mul (hanaY 1 _) (hana_mul (hanaY 2 _) (hana_mul (hanaP 1 _) (hanaP 2 _)))))
      (hindep_mul _ (hanaY 0 _) (hana_mul (hanaY 1 _) (hana_mul (hanaY 2 _) (hana_mul (hanaP 1 _) (hanaP 2 _))))
        (hPY_indep 0 0 _)
        (hindep_mul _ (hanaY 1 _) (hana_mul (hanaY 2 _) (hana_mul (hanaP 1 _) (hanaP 2 _)))
          (hPY_indep 0 1 _)
          (hindep_mul _ (hanaY 2 _) (hana_mul (hanaP 1 _) (hanaP 2 _))
            (hPY_indep 0 2 _) (hindep_mul _ (hanaP 1 _) (hanaP 2 _) (hP_indep 0 1 _ (by decide)) (hP_indep 0 2 _ (by decide))))))]
    rw [s4DirD_iter_linear_pow (s4DirP 0) (LP 0) (p0.2 0) (hLP_one 0) (γP 0) (β 0)]
    ext z; simp only [pP]; ring
  rw [h4]
  -- Step 5: `(s4DirD (s4DirP 1))^[β 1]`
  have h5 : (s4DirD (s4DirP 1))^[β 1] (fun z => ((Nat.descFactorial (γY 0) (α 0) : ℂ) * (Nat.descFactorial (γY 1) (α 1) : ℂ) *
        (Nat.descFactorial (γY 2) (α 2) : ℂ) * (Nat.descFactorial (γP 0) (β 0) : ℂ)) *
        (pP 1 (γP 1) z * (pY 0 (γY 0 - α 0) z * (pY 1 (γY 1 - α 1) z *
          (pY 2 (γY 2 - α 2) z * (pP 0 (γP 0 - β 0) z * pP 2 (γP 2) z)))))) =
      fun z => ((Nat.descFactorial (γY 0) (α 0) : ℂ) * (Nat.descFactorial (γY 1) (α 1) : ℂ) *
        (Nat.descFactorial (γY 2) (α 2) : ℂ) * (Nat.descFactorial (γP 0) (β 0) : ℂ) *
        (Nat.descFactorial (γP 1) (β 1) : ℂ)) *
        (pP 2 (γP 2) z * (pY 0 (γY 0 - α 0) z * (pY 1 (γY 1 - α 1) z *
          (pY 2 (γY 2 - α 2) z * (pP 0 (γP 0 - β 0) z * pP 1 (γP 1 - β 1) z))))) := by
    rw [hprod_step (s4DirP 1) (β 1) (pP 1 (γP 1))
      (fun z => pY 0 (γY 0 - α 0) z * (pY 1 (γY 1 - α 1) z * (pY 2 (γY 2 - α 2) z * (pP 0 (γP 0 - β 0) z * pP 2 (γP 2) z)))) _
      (hanaP 1 _)
      (hana_mul (hanaY 0 _) (hana_mul (hanaY 1 _) (hana_mul (hanaY 2 _) (hana_mul (hanaP 0 _) (hanaP 2 _)))))
      (hindep_mul _ (hanaY 0 _) (hana_mul (hanaY 1 _) (hana_mul (hanaY 2 _) (hana_mul (hanaP 0 _) (hanaP 2 _))))
        (hPY_indep 1 0 _)
        (hindep_mul _ (hanaY 1 _) (hana_mul (hanaY 2 _) (hana_mul (hanaP 0 _) (hanaP 2 _)))
          (hPY_indep 1 1 _)
          (hindep_mul _ (hanaY 2 _) (hana_mul (hanaP 0 _) (hanaP 2 _))
            (hPY_indep 1 2 _) (hindep_mul _ (hanaP 0 _) (hanaP 2 _) (hP_indep 1 0 _ (by decide)) (hP_indep 1 2 _ (by decide))))))]
    rw [s4DirD_iter_linear_pow (s4DirP 1) (LP 1) (p0.2 1) (hLP_one 1) (γP 1) (β 1)]
    ext z; simp only [pP]; ring
  rw [h5]
  -- Step 6: `(s4DirD (s4DirP 2))^[β 2]`
  rw [hprod_step (s4DirP 2) (β 2) (pP 2 (γP 2))
    (fun z => pY 0 (γY 0 - α 0) z * (pY 1 (γY 1 - α 1) z * (pY 2 (γY 2 - α 2) z * (pP 0 (γP 0 - β 0) z * pP 1 (γP 1 - β 1) z)))) _
    (hanaP 2 _)
    (hana_mul (hanaY 0 _) (hana_mul (hanaY 1 _) (hana_mul (hanaY 2 _) (hana_mul (hanaP 0 _) (hanaP 1 _)))))
    (hindep_mul _ (hanaY 0 _) (hana_mul (hanaY 1 _) (hana_mul (hanaY 2 _) (hana_mul (hanaP 0 _) (hanaP 1 _))))
      (hPY_indep 2 0 _)
      (hindep_mul _ (hanaY 1 _) (hana_mul (hanaY 2 _) (hana_mul (hanaP 0 _) (hanaP 1 _)))
        (hPY_indep 2 1 _)
        (hindep_mul _ (hanaY 2 _) (hana_mul (hanaP 0 _) (hanaP 1 _))
          (hPY_indep 2 2 _) (hindep_mul _ (hanaP 0 _) (hanaP 1 _) (hP_indep 2 0 _ (by decide)) (hP_indep 2 1 _ (by decide))))))]
  rw [s4DirD_iter_linear_pow (s4DirP 2) (LP 2) (p0.2 2) (hLP_one 2) (γP 2) (β 2)]
  simp only [pY, pP, hLY_app, hLP_app, sub_self]
  have hre : ((Nat.descFactorial (γY 0) (α 0) : ℂ) * (Nat.descFactorial (γY 1) (α 1) : ℂ) *
      (Nat.descFactorial (γY 2) (α 2) : ℂ) * (Nat.descFactorial (γP 0) (β 0) : ℂ) *
      (Nat.descFactorial (γP 1) (β 1) : ℂ)) *
      (((Nat.descFactorial (γP 2) (β 2) : ℂ) * (0 : ℂ) ^ (γP 2 - β 2)) *
        ((0 : ℂ) ^ (γY 0 - α 0) * ((0 : ℂ) ^ (γY 1 - α 1) * ((0 : ℂ) ^ (γY 2 - α 2) *
          ((0 : ℂ) ^ (γP 0 - β 0) * (0 : ℂ) ^ (γP 1 - β 1)))))) =
      ((Nat.descFactorial (γY 0) (α 0) : ℂ) * (0 : ℂ) ^ (γY 0 - α 0)) *
      ((Nat.descFactorial (γY 1) (α 1) : ℂ) * (0 : ℂ) ^ (γY 1 - α 1)) *
      ((Nat.descFactorial (γY 2) (α 2) : ℂ) * (0 : ℂ) ^ (γY 2 - α 2)) *
      ((Nat.descFactorial (γP 0) (β 0) : ℂ) * (0 : ℂ) ^ (γP 0 - β 0)) *
      ((Nat.descFactorial (γP 1) (β 1) : ℂ) * (0 : ℂ) ^ (γP 1 - β 1)) *
      ((Nat.descFactorial (γP 2) (β 2) : ℂ) * (0 : ℂ) ^ (γP 2 - β 2)) := by ring
  rw [hre, s4DescFact_zero_pow, s4DescFact_zero_pow, s4DescFact_zero_pow,
      s4DescFact_zero_pow, s4DescFact_zero_pow, s4DescFact_zero_pow]
  by_cases hEq : α = γY ∧ β = γP
  · rcases hEq with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, f1MultiFact, Nat.cast_mul]; ring
  · rw [ite_eq_right hEq]
    by_cases h0 : α 0 = γY 0
    · by_cases h1 : α 1 = γY 1
      · by_cases h2 : α 2 = γY 2
        · by_cases h3 : β 0 = γP 0
          · by_cases h4 : β 1 = γP 1
            · by_cases h5 : β 2 = γP 2
              · exfalso; apply hEq; constructor <;> (ext i; fin_cases i <;> assumption)
              · simp [h5]
            · simp [h4]
          · simp [h3]
        · simp [h2]
      · simp [h1]
    · simp [h0]

private theorem s4IterYP_multiSum6 (j : ℕ) (α β : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    (F : (Fin 3 → ℕ) → (Fin 3 → ℕ) → F1PhasePt → ℂ)
    (hF : ∀ γY γP, AnalyticOnNhd ℂ (F γY γP) U) (q : F1PhasePt) (hq : q ∈ U) :
    f4IterYP α β (fun z => f4MultiSum6 j fun γY γP => F γY γP z) q =
      f4MultiSum6 j fun γY γP => f4IterYP α β (F γY γP) q := by
  unfold f4MultiSum6 f1MultiSum
  rw [s4IterYP_finset_sum (Finset.range (j + 1)) α β hU
    (fun a z => ∑ a0 ∈ Finset.range (a + 1), ∑ a1 ∈ Finset.range (a + 1 - a0),
      ∑ b0 ∈ Finset.range (j - a + 1), ∑ b1 ∈ Finset.range (j - a + 1 - b0),
        F ![a0, a1, a - a0 - a1] ![b0, b1, j - a - b0 - b1] z)
    (fun a _ z hz => Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ =>
      Finset.analyticAt_fun_sum _ fun b0 _ => Finset.analyticAt_fun_sum _ fun b1 _ => hF _ _ z hz) q hq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [s4IterYP_finset_sum (Finset.range (a + 1)) α β hU
    (fun a0 z => ∑ a1 ∈ Finset.range (a + 1 - a0), ∑ b0 ∈ Finset.range (j - a + 1),
      ∑ b1 ∈ Finset.range (j - a + 1 - b0), F ![a0, a1, a - a0 - a1] ![b0, b1, j - a - b0 - b1] z)
    (fun a0 _ z hz => Finset.analyticAt_fun_sum _ fun a1 _ => Finset.analyticAt_fun_sum _ fun b0 _ =>
      Finset.analyticAt_fun_sum _ fun b1 _ => hF _ _ z hz) q hq]
  refine Finset.sum_congr rfl fun a0 _ => ?_
  rw [s4IterYP_finset_sum (Finset.range (a + 1 - a0)) α β hU
    (fun a1 z => ∑ b0 ∈ Finset.range (j - a + 1), ∑ b1 ∈ Finset.range (j - a + 1 - b0),
      F ![a0, a1, a - a0 - a1] ![b0, b1, j - a - b0 - b1] z)
    (fun a1 _ z hz => Finset.analyticAt_fun_sum _ fun b0 _ => Finset.analyticAt_fun_sum _ fun b1 _ => hF _ _ z hz) q hq]
  refine Finset.sum_congr rfl fun a1 _ => ?_
  rw [s4IterYP_finset_sum (Finset.range (j - a + 1)) α β hU
    (fun b0 z => ∑ b1 ∈ Finset.range (j - a + 1 - b0), F ![a0, a1, a - a0 - a1] ![b0, b1, j - a - b0 - b1] z)
    (fun b0 _ z hz => Finset.analyticAt_fun_sum _ fun b1 _ => hF _ _ z hz) q hq]
  refine Finset.sum_congr rfl fun b0 _ => ?_
  exact s4IterYP_finset_sum (Finset.range (j - a + 1 - b0)) α β hU
    (fun b1 z => F ![a0, a1, a - a0 - a1] ![b0, b1, j - a - b0 - b1] z)
    (fun b1 _ z hz => hF _ _ z hz) q hq

/-- 6D Taylor composition expansion (`T_f_4` Clause 3b). -/
private theorem s4Clause3b (U_src U_big : Set F1PhasePt) (Φ : F1PhasePt → F1PhasePt)
    (f : F1PhasePt → ℂ) (hUsrc : IsOpen U_src) (hUbig : IsOpen U_big)
    (hΦ : AnalyticOnNhd ℂ Φ U_big) (hf : AnalyticOnNhd ℂ f U_src)
    (q : F1PhasePt) (hq : q ∈ U_big) (hΦq : Φ q ∈ U_src) (α β : Fin 3 → ℕ) :
    f4IterYP α β (fun w => f (Φ w)) q =
      ∑ j ∈ Finset.range (f4MultiLen α + f4MultiLen β + 1),
        f4MultiSum6 j fun γY γP =>
          f4CompTaylorCoeff Φ α β γY γP q * f4IterYP γY γP f (Φ q) := by
  set N := f4MultiLen α + f4MultiLen β
  let termP : (Fin 3 → ℕ) → (Fin 3 → ℕ) → F1PhasePt → ℂ := fun γY γP z =>
    (((f1MultiFact γY : ℂ) * (f1MultiFact γP : ℂ))⁻¹ * f4IterYP γY γP f (Φ q)) *
      f4PhaseMonomial γY γP (f4PhaseSub z (Φ q))
  let P : F1PhasePt → ℂ := fun z =>
    ∑ j ∈ Finset.range (N + 1), f4MultiSum6 j fun γY γP => termP γY γP z
  have hMonoAna : ∀ γY γP : Fin 3 → ℕ, AnalyticOnNhd ℂ (fun z => f4PhaseMonomial γY γP (f4PhaseSub z (Φ q))) Set.univ := by
    intro γY γP z _
    unfold f4PhaseMonomial f4PhaseSub
    have hy : ∀ i : Fin 3, AnalyticAt ℂ (fun w : F1PhasePt => (w.1 i - (Φ q).1 i) ^ (γY i)) z := fun i =>
      ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
        (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt z).sub analyticAt_const).pow (γY i)
    have hp : ∀ i : Fin 3, AnalyticAt ℂ (fun w : F1PhasePt => (w.2 i - (Φ q).2 i) ^ (γP i)) z := fun i =>
      ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
        (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt z).sub analyticAt_const).pow (γP i)
    exact (((((hy 0).mul (hy 1)).mul (hy 2)).mul (hp 0)).mul (hp 1)).mul (hp 2)
  have hTermAna : ∀ γY γP : Fin 3 → ℕ, AnalyticOnNhd ℂ (termP γY γP) U_src := fun γY γP z _ =>
    analyticAt_const.mul (hMonoAna γY γP z trivial)
  have hPAna : AnalyticOnNhd ℂ P U_src := fun z hz => by
    unfold P f4MultiSum6 f1MultiSum
    exact Finset.analyticAt_fun_sum _ fun j _ => Finset.analyticAt_fun_sum _ fun a _ =>
      Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ =>
        Finset.analyticAt_fun_sum _ fun b0 _ => Finset.analyticAt_fun_sum _ fun b1 _ =>
          hTermAna _ _ z hz
  have hP_deriv : ∀ μ ν : Fin 3 → ℕ, f4MultiLen μ + f4MultiLen ν ≤ N →
      f4IterYP μ ν P (Φ q) = f4IterYP μ ν f (Φ q) := by
    intro μ ν hle
    unfold P
    rw [s4IterYP_finset_sum (Finset.range (N + 1)) μ ν hUsrc
      (fun j z => f4MultiSum6 j fun γY γP => termP γY γP z)
      (fun j _ z hz => by
        unfold f4MultiSum6 f1MultiSum
        exact Finset.analyticAt_fun_sum _ fun a _ => Finset.analyticAt_fun_sum _ fun a0 _ =>
          Finset.analyticAt_fun_sum _ fun a1 _ => Finset.analyticAt_fun_sum _ fun b0 _ =>
            Finset.analyticAt_fun_sum _ fun b1 _ => hTermAna _ _ z hz) (Φ q) hΦq]
    set j0 := f4MultiLen μ + f4MultiLen ν
    have hj0 : j0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hTermEval : ∀ γY γP : Fin 3 → ℕ,
        f4IterYP μ ν (termP γY γP) (Φ q) =
          if μ = γY ∧ ν = γP then f4IterYP μ ν f (Φ q) else 0 := by
      intro γY γP
      dsimp only [termP]
      rw [s4IterYP_smul μ ν _ hUsrc ((hMonoAna γY γP).mono (Set.subset_univ _)) (Φ q) hΦq,
          s4IterYP_phaseMonomial μ ν γY γP (Φ q)]
      split_ifs with heq
      · rcases heq with ⟨rfl, rfl⟩
        have hne : (f1MultiFact μ : ℂ) * (f1MultiFact ν : ℂ) ≠ 0 := by
          have h1 : f1MultiFact μ ≠ 0 := by unfold f1MultiFact; positivity
          have h2 : f1MultiFact ν ≠ 0 := by unfold f1MultiFact; positivity
          exact mul_ne_zero (Nat.cast_ne_zero.mpr h1) (Nat.cast_ne_zero.mpr h2)
        rw [mul_assoc, mul_comm (f4IterYP μ ν f (Φ q)), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      · rw [mul_zero]
    rw [Finset.sum_eq_single j0]
    · rw [s4IterYP_multiSum6 j0 μ ν hUsrc termP hTermAna (Φ q) hΦq]
      unfold f4MultiSum6 f1MultiSum
      rw [Finset.sum_eq_single (f4MultiLen μ)]
      · rw [Finset.sum_eq_single (μ 0)]
        · rw [Finset.sum_eq_single (μ 1)]
          · dsimp only
            rw [Finset.sum_eq_single (ν 0)]
            · rw [Finset.sum_eq_single (ν 1)]
              · have hμ_eq : ![μ 0, μ 1, f4MultiLen μ - μ 0 - μ 1] = μ := by
                  ext i; fin_cases i
                  · rfl
                  · rfl
                  · change f4MultiLen μ - μ 0 - μ 1 = μ 2; unfold f4MultiLen; omega
                have hν_eq : ![ν 0, ν 1, j0 - f4MultiLen μ - ν 0 - ν 1] = ν := by
                  ext i; fin_cases i
                  · rfl
                  · rfl
                  · change j0 - f4MultiLen μ - ν 0 - ν 1 = ν 2; unfold j0 f4MultiLen; omega
                rw [hμ_eq, hν_eq, hTermEval, ite_eq_left ⟨rfl, rfl⟩]
              · intro b1 _ hne; rw [hTermEval, ite_eq_right (fun h => hne (congrFun h.2 1).symm)]
              · intro hnot; exact absurd (Finset.mem_range.mpr (by unfold j0 f4MultiLen; omega)) hnot
            · intro b0 _ hne; refine Finset.sum_eq_zero fun b1 _ => ?_
              rw [hTermEval, ite_eq_right (fun h => hne (congrFun h.2 0).symm)]
            · intro hnot; exact absurd (Finset.mem_range.mpr (by unfold j0 f4MultiLen; omega)) hnot
          · intro a1 _ hne; refine Finset.sum_eq_zero fun b0 _ => Finset.sum_eq_zero fun b1 _ => ?_
            dsimp only; rw [hTermEval, ite_eq_right (fun h => hne (congrFun h.1 1).symm)]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by unfold f4MultiLen; omega)) hnot
        · intro a0 _ hne; refine Finset.sum_eq_zero fun a1 _ => Finset.sum_eq_zero fun b0 _ => Finset.sum_eq_zero fun b1 _ => ?_
          dsimp only; rw [hTermEval, ite_eq_right (fun h => hne (congrFun h.1 0).symm)]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by unfold f4MultiLen; omega)) hnot
      · intro a _ hne
        refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 =>
          Finset.sum_eq_zero fun b0 _ => Finset.sum_eq_zero fun b1 _ => ?_
        have hlen : f4MultiLen ![a0, a1, a - a0 - a1] = a := by
          have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1
          unfold f4MultiLen; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
        dsimp only; rw [hTermEval, ite_eq_right (fun h => hne (by rw [← hlen, ← h.1]))]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by unfold j0; omega)) hnot
    · intro j _ hne
      rw [s4IterYP_multiSum6 j μ ν hUsrc termP hTermAna (Φ q) hΦq]
      unfold f4MultiSum6 f1MultiSum
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 =>
        Finset.sum_eq_zero fun b0 hb0 => Finset.sum_eq_zero fun b1 hb1 => ?_
      have hlen : f4MultiLen ![a0, a1, a - a0 - a1] + f4MultiLen ![b0, b1, j - a - b0 - b1] = j := by
        have := Finset.mem_range.mp ha; have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1
        have := Finset.mem_range.mp hb0; have := Finset.mem_range.mp hb1
        unfold f4MultiLen; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
      dsimp only; rw [hTermEval, ite_eq_right (fun h => hne (by rw [← hlen, ← h.1, ← h.2]))]
    · intro hnot; exact absurd hj0 hnot
  have hR0 := s4IterYP_zero_comp hUsrc hUbig hΦ hq hΦq N (R := fun z => f z - P z)
    (fun z hz => (hf z hz).sub (hPAna z hz))
    (fun μ ν hle => by rw [s4IterYP_sub μ ν hUsrc hf hPAna (Φ q) hΦq, hP_deriv μ ν hle, sub_self])
    α β le_rfl
  let W : Set F1PhasePt := U_big ∩ Φ ⁻¹' U_src
  have hW : IsOpen W := hΦ.continuousOn.isOpen_inter_preimage hUbig hUsrc
  have hqW : q ∈ W := ⟨hq, hΦq⟩
  have hdiff_eq : f4IterYP α β (fun w => f (Φ w) - P (Φ w)) q =
      f4IterYP α β (fun w => f (Φ w)) q - f4IterYP α β (fun w => P (Φ w)) q :=
    s4IterYP_sub α β hW (fun z hz => (hf (Φ z) hz.2).comp (hΦ z hz.1))
      (fun z hz => (hPAna (Φ z) hz.2).comp (hΦ z hz.1)) q hqW
  have hEqFP : f4IterYP α β (fun w => f (Φ w)) q = f4IterYP α β (fun w => P (Φ w)) q :=
    sub_eq_zero.mp (hdiff_eq.symm.trans hR0)
  rw [hEqFP]
  unfold P
  have hCompMono : ∀ γY γP : Fin 3 → ℕ, AnalyticOnNhd ℂ (fun w => f4PhaseMonomial γY γP (f4PhaseSub (Φ w) (Φ q))) U_big :=
    fun γY γP z hz => (hMonoAna γY γP (Φ z) trivial).comp (hΦ z hz)
  have hCompTerm : ∀ γY γP : Fin 3 → ℕ, AnalyticOnNhd ℂ (fun w => termP γY γP (Φ w)) U_big :=
    fun γY γP z hz => analyticAt_const.mul (hCompMono γY γP z hz)
  rw [s4IterYP_finset_sum (Finset.range (N + 1)) α β hUbig
    (fun j w => f4MultiSum6 j fun γY γP => termP γY γP (Φ w))
    (fun j _ z hz => by
      unfold f4MultiSum6 f1MultiSum
      exact Finset.analyticAt_fun_sum _ fun a _ => Finset.analyticAt_fun_sum _ fun a0 _ =>
        Finset.analyticAt_fun_sum _ fun a1 _ => Finset.analyticAt_fun_sum _ fun b0 _ =>
          Finset.analyticAt_fun_sum _ fun b1 _ => hCompTerm _ _ z hz) q hq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [s4IterYP_multiSum6 j α β hUbig (fun γY γP w => termP γY γP (Φ w)) hCompTerm q hq]
  unfold f4MultiSum6 f1MultiSum
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ =>
    Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ => ?_
  dsimp only [termP]
  rw [s4IterYP_smul α β _ hUbig (hCompMono _ _) q hq]
  unfold f4CompTaylorCoeff
  ring

/-- Vanishing and Cauchy bound for `f4CompTaylorCoeff` (`T_f_4` Clause 3c). -/
private theorem s4Clause3c (U_big : Set F1PhasePt) (Φ : F1PhasePt → F1PhasePt) (q : F1PhasePt)
    (ρ M_Φ : ℝ) (hUbig : IsOpen U_big) (hρ : 0 < ρ) (hMΦ : 0 ≤ M_Φ)
    (hΦ : AnalyticOnNhd ℂ Φ U_big) (hsub : f4PolyBall q ρ ρ ⊆ U_big)
    (hbΦ : ∀ w ∈ f4PolyBall q ρ ρ, ‖(Φ w).1 - (Φ q).1‖ ≤ M_Φ ∧ ‖(Φ w).2 - (Φ q).2‖ ≤ M_Φ)
    (α β γY γP : Fin 3 → ℕ) :
    let k := f4MultiLen α + f4MultiLen β
    let j := f4MultiLen γY + f4MultiLen γP
    (k < j → f4CompTaylorCoeff Φ α β γY γP q = 0) ∧
    (j ≤ k →
      ‖f4CompTaylorCoeff Φ α β γY γP q‖ ≤
        (max 1 (6 * M_Φ) / ρ) ^ k * ((k.factorial : ℝ) / (j.factorial : ℝ))) := by
  intro k j
  have hMonoAna : AnalyticOnNhd ℂ (fun z => f4PhaseMonomial γY γP (f4PhaseSub z (Φ q))) Set.univ := fun z _ => by
    unfold f4PhaseMonomial f4PhaseSub
    have hy : ∀ i : Fin 3, AnalyticAt ℂ (fun w : F1PhasePt => (w.1 i - (Φ q).1 i) ^ (γY i)) z := fun i =>
      ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
        (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt z).sub analyticAt_const).pow (γY i)
    have hp : ∀ i : Fin 3, AnalyticAt ℂ (fun w : F1PhasePt => (w.2 i - (Φ q).2 i) ^ (γP i)) z := fun i =>
      ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
        (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt z).sub analyticAt_const).pow (γP i)
    exact (((((hy 0).mul (hy 1)).mul (hy 2)).mul (hp 0)).mul (hp 1)).mul (hp 2)
  have hqU : q ∈ U_big := hsub ⟨Metric.mem_closedBall_self hρ.le, Metric.mem_closedBall_self hρ.le⟩
  refine ⟨?_, ?_⟩
  · intro hkj
    unfold f4CompTaylorCoeff
    have h0 := s4IterYP_zero_comp isOpen_univ hUbig hΦ hqU trivial k
      (R := fun z => f4PhaseMonomial γY γP (f4PhaseSub z (Φ q))) hMonoAna
      (fun μ ν hle => by
        rw [s4IterYP_phaseMonomial, ite_eq_right]
        rintro ⟨rfl, rfl⟩; omega)
      α β le_rfl
    rw [h0, mul_zero]
  · intro hjk
    have hCompAna : AnalyticOnNhd ℂ (fun w => f4PhaseMonomial γY γP (f4PhaseSub (Φ w) (Φ q))) U_big :=
      fun w hw => (hMonoAna (Φ w) trivial).comp (hΦ w hw)
    have hBound : ∀ w ∈ f4PolyBall q ρ ρ, ‖f4PhaseMonomial γY γP (f4PhaseSub (Φ w) (Φ q))‖ ≤ M_Φ ^ j := by
      intro w hw
      have ⟨hb1, hb2⟩ := hbΦ w hw
      have h1 : ∀ i : Fin 3, ‖(Φ w).1 i - (Φ q).1 i‖ ≤ M_Φ := fun i =>
        (norm_le_pi_norm ((Φ w).1 - (Φ q).1) i).trans hb1
      have h2 : ∀ i : Fin 3, ‖(Φ w).2 i - (Φ q).2 i‖ ≤ M_Φ := fun i =>
        (norm_le_pi_norm ((Φ w).2 - (Φ q).2) i).trans hb2
      unfold f4PhaseMonomial f4PhaseSub
      simp only [Pi.sub_apply, norm_mul, norm_pow]
      have hpow : M_Φ ^ j = M_Φ ^ γY 0 * M_Φ ^ γY 1 * M_Φ ^ γY 2 * M_Φ ^ γP 0 * M_Φ ^ γP 1 * M_Φ ^ γP 2 := by
        dsimp only [j, f4MultiLen]; repeat rw [← pow_add]
        congr 1; omega
      rw [hpow]
      exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul
        (pow_le_pow_left₀ (norm_nonneg _) (h1 0) _) (pow_le_pow_left₀ (norm_nonneg _) (h1 1) _) (by positivity) (by positivity))
        (pow_le_pow_left₀ (norm_nonneg _) (h1 2) _) (by positivity) (by positivity))
        (pow_le_pow_left₀ (norm_nonneg _) (h2 0) _) (by positivity) (by positivity))
        (pow_le_pow_left₀ (norm_nonneg _) (h2 1) _) (by positivity) (by positivity))
        (pow_le_pow_left₀ (norm_nonneg _) (h2 2) _) (by positivity) (by positivity)
    have hCau := s4Cauchy_6D hUbig hCompAna hρ hρ hsub hBound α β
    rw [← pow_add] at hCau
    have hαβ_fact : (f1MultiFact α : ℝ) * (f1MultiFact β : ℝ) ≤ (k.factorial : ℝ) := by
      have hnat : f1MultiFact α * f1MultiFact β ≤ k.factorial :=
        (Nat.mul_le_mul (s4MultiFact_le_len_fact α) (s4MultiFact_le_len_fact β)).trans (s4Fact_mul_le _ _)
      exact_mod_cast hnat
    have hj_fact : (j.factorial : ℝ) ≤ (6 : ℝ) ^ j * ((f1MultiFact γY : ℝ) * (f1MultiFact γP : ℝ)) := by
      have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (f4MultiLen γY) (f4MultiLen γP))
      rw [Nat.add_sub_cancel_left] at hch
      have hnat : j.factorial ≤ 6 ^ j * (f1MultiFact γY * f1MultiFact γP) := by
        calc j.factorial
            = j.choose (f4MultiLen γY) * (f4MultiLen γY).factorial * (f4MultiLen γP).factorial := hch.symm
          _ ≤ 2 ^ j * ((3 ^ f4MultiLen γY * f1MultiFact γY) * (3 ^ f4MultiLen γP * f1MultiFact γP)) := by
              rw [mul_assoc]
              exact Nat.mul_le_mul (s4Choose_le_two_pow j (f4MultiLen γY))
                (Nat.mul_le_mul (s4Len_fact_le_three_pow_mul_multiFact_nat γY) (s4Len_fact_le_three_pow_mul_multiFact_nat γP))
          _ = 2 ^ j * (3 ^ (f4MultiLen γY + f4MultiLen γP) * (f1MultiFact γY * f1MultiFact γP)) := by
              rw [pow_add]; ring
          _ = (2 * 3) ^ j * (f1MultiFact γY * f1MultiFact γP) := by rw [mul_pow]; dsimp only [j]; ring
          _ = 6 ^ j * (f1MultiFact γY * f1MultiFact γP) := by norm_num
      have hcast : ((6 ^ j * (f1MultiFact γY * f1MultiFact γP) : ℕ) : ℝ) =
          (6 : ℝ) ^ j * ((f1MultiFact γY : ℝ) * (f1MultiFact γP : ℝ)) := by push_cast; rfl
      rw [← hcast]; exact Nat.cast_le.mpr hnat
    have hγ_pos : (0 : ℝ) < (f1MultiFact γY : ℝ) * (f1MultiFact γP : ℝ) := by unfold f1MultiFact; positivity
    have hj_pos : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    have hinv_γ : ((f1MultiFact γY : ℝ) * (f1MultiFact γP : ℝ))⁻¹ ≤ (6 : ℝ) ^ j / (j.factorial : ℝ) := by
      rw [le_div_iff₀ hj_pos, inv_mul_le_iff₀ hγ_pos]
      linarith [hj_fact]
    have h6M_le : (6 * M_Φ) ^ j ≤ (max 1 (6 * M_Φ)) ^ k := by
      calc (6 * M_Φ) ^ j
          ≤ (max 1 (6 * M_Φ)) ^ j := pow_le_pow_left₀ (by positivity) (le_max_right _ _) j
        _ ≤ (max 1 (6 * M_Φ)) ^ k := pow_le_pow_right₀ (le_max_left _ _) hjk
    unfold f4CompTaylorCoeff
    rw [norm_mul, norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    calc ((f1MultiFact γY : ℝ) * (f1MultiFact γP : ℝ))⁻¹ *
          ‖f4IterYP α β (fun w => f4PhaseMonomial γY γP (f4PhaseSub (Φ w) (Φ q))) q‖
        ≤ ((6 : ℝ) ^ j / (j.factorial : ℝ)) * (M_Φ ^ j * (f1MultiFact α : ℝ) * (f1MultiFact β : ℝ) / ρ ^ k) :=
          mul_le_mul hinv_γ hCau (norm_nonneg _) (by positivity)
      _ ≤ ((6 : ℝ) ^ j / (j.factorial : ℝ)) * (M_Φ ^ j * (k.factorial : ℝ) / ρ ^ k) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity)) (by positivity)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hαβ_fact (pow_nonneg hMΦ j)
      _ = (6 * M_Φ) ^ j / ρ ^ k * ((k.factorial : ℝ) / (j.factorial : ℝ)) := by
          rw [mul_pow]; ring
      _ ≤ (max 1 (6 * M_Φ)) ^ k / ρ ^ k * ((k.factorial : ℝ) / (j.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h6M_le (by positivity)) (by positivity)
      _ = (max 1 (6 * M_Φ) / ρ) ^ k * ((k.factorial : ℝ) / (j.factorial : ℝ)) := by rw [div_pow]

/-- Conjugated interaction operator expansion and uniform bound (`T_f_4` Clause 3d, `eq:gg-op-flow-interaction-bound`). -/
private theorem s4Clause3d (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D_t S_t : Set ℂ) (T : ℝ) (Ω_μ S : Set E)
    (U_src U_tgt U_big K_src K_big : Set F1PhasePt)
    (H : ℂ → E → F1PhasePt → ℂ)
    (Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt)
    (B : ℂ → E → F1DropSym)
    (δ ρ rB M_Φ M_B A_B : ℝ)
    (hFlow : f4IsClassicalTubeFlow D_t Ω_μ U_src U_tgt U_big H Φ Ψ)
    (hBuf : f4HasTubeBuffers D_t S_t T Ω_μ S U_src U_big K_src K_big Φ Ψ δ ρ rB M_Φ)
    (hBana : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ l : ℕ, AnalyticOnNhd ℂ (f1Piece (B t μ) l) U_big)
    (hBgev : f1DropHasUniformGevrey (S_t ×ˢ S) (f4Thicken K_big rB rB) (fun x : ℂ × E => B x.1 x.2) M_B A_B) :
    let C_1 : ℝ := max 1 (A_B + 72 * max 1 (6 * M_Φ) / (rB * ρ))
    (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ (Δ : ℕ) (f : F1PhasePt → ℂ),
      AnalyticOnNhd ℂ f U_src → ∀ z ∈ U_src,
        f4ConjDropOp (B t μ) (Φ t μ) (Ψ t μ) Δ f z =
          ∑ j ∈ Finset.range (Δ + 2),
            f4MultiSum6 j fun γY γP =>
              f4ConjDiffCoeff (B t μ) (Φ t μ) (Ψ t μ) Δ γY γP z * f4IterYP γY γP f z) ∧
    (∀ t ∈ S_t, ∀ μ ∈ S, ∀ z ∈ f4Thicken K_src δ δ, ∀ (Δ j : ℕ), j ≤ Δ + 1 →
      (∑ a ∈ Finset.range (j + 1),
        ∑ a0 ∈ Finset.range (a + 1), ∑ a1 ∈ Finset.range (a + 1 - a0),
          ∑ b0 ∈ Finset.range (j - a + 1), ∑ b1 ∈ Finset.range (j - a + 1 - b0),
            ‖f4ConjDiffCoeff (B t μ) (Φ t μ) (Ψ t μ) Δ
              ![a0, a1, a - a0 - a1] ![b0, b1, (j - a) - b0 - b1] z‖) ≤
        M_B * C_1 ^ (Δ + 1) * ((Δ + 1 - j).factorial : ℝ)) := by
  intro C_1
  have ⟨hDt, hΩ, hUsrc, _, _, _, hUbig, _, _, _, _, hΦana, _, _, hΨinv, _, _, _, _, _⟩ := hFlow
  rcases hBuf with ⟨_, hStD, _, _, hSΩ, _, hρ, hrB, hMΦ, _, hKbigρ, hKbigrB, hbuf_pt⟩
  refine ⟨?_, ?_⟩
  · intro t ht μ hμ Δ f hf z hz
    have hΦt : AnalyticOnNhd ℂ (Φ t μ) U_big := fun w hw =>
      (hΦana (t, μ, w) ⟨ht, hμ, hw⟩).comp (f := fun u : F1PhasePt => (t, μ, u))
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
    have ⟨hΨz_big, hΦΨz⟩ := hΨinv t ht μ hμ z hz
    unfold f4ConjDropOp f4WeylDropOp f4WeylDiffOp
    -- Expand `f4IterYP α β (f ∘ Φ) (Ψ z)` by `s4Clause3b`, pad the `j` sum up to `Δ + 1` using `k < j → coeff = 0`:
    have hstep : ∀ l ∈ Finset.range (Δ + 1),
        (f4MultiSum6 (Δ + 1 - l) fun α β =>
          f4WeylCommCoeff (B t μ) l α β (Ψ t μ z) * f4IterYP α β (fun q => f (Φ t μ q)) (Ψ t μ z)) =
        ∑ j ∈ Finset.range (Δ + 2),
          f4MultiSum6 j fun γY γP =>
            (f4MultiSum6 (Δ + 1 - l) fun α β =>
              f4WeylCommCoeff (B t μ) l α β (Ψ t μ z) * f4CompTaylorCoeff (Φ t μ) α β γY γP (Ψ t μ z)) *
              f4IterYP γY γP f z := by
      intro l hl
      have hl_le : l ≤ Δ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hterm : ∀ (a : ℕ), a ∈ Finset.range (Δ + 1 - l + 1) →
          ∀ a0 ∈ Finset.range (a + 1), ∀ a1 ∈ Finset.range (a + 1 - a0),
            ∀ b0 ∈ Finset.range (Δ + 1 - l - a + 1), ∀ b1 ∈ Finset.range (Δ + 1 - l - a + 1 - b0),
              f4WeylCommCoeff (B t μ) l ![a0, a1, a - a0 - a1] ![b0, b1, Δ + 1 - l - a - b0 - b1] (Ψ t μ z) *
                f4IterYP ![a0, a1, a - a0 - a1] ![b0, b1, Δ + 1 - l - a - b0 - b1] (fun q => f (Φ t μ q)) (Ψ t μ z) =
              ∑ j ∈ Finset.range (Δ + 2),
                f4MultiSum6 j fun γY γP =>
                  (f4WeylCommCoeff (B t μ) l ![a0, a1, a - a0 - a1] ![b0, b1, Δ + 1 - l - a - b0 - b1] (Ψ t μ z) *
                    f4CompTaylorCoeff (Φ t μ) ![a0, a1, a - a0 - a1] ![b0, b1, Δ + 1 - l - a - b0 - b1] γY γP (Ψ t μ z)) *
                  f4IterYP γY γP f z := by
        intro a ha a0 ha0 a1 ha1 b0 hb0 b1 hb1
        set α : Fin 3 → ℕ := ![a0, a1, a - a0 - a1]
        set β : Fin 3 → ℕ := ![b0, b1, Δ + 1 - l - a - b0 - b1]
        have hlen : f4MultiLen α + f4MultiLen β = Δ + 1 - l := by
          have := Finset.mem_range.mp ha; have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1
          have := Finset.mem_range.mp hb0; have := Finset.mem_range.mp hb1
          unfold f4MultiLen; simp only [α, β, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
        rw [s4Clause3b U_src U_big (Φ t μ) f hUsrc hUbig hΦt hf (Ψ t μ z) hΨz_big (by rwa [hΦΨz]) α β,
            hΦΨz, hlen, Finset.mul_sum]
        refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnot => ?_).trans
          (Finset.sum_congr rfl fun j _ => ?_)
        · have hjgt : Δ + 1 - l < j := by simp only [Finset.mem_range] at hnot; omega
          rw [mul_eq_zero]; right
          unfold f4MultiSum6 f1MultiSum
          refine Finset.sum_eq_zero fun c hc => Finset.sum_eq_zero fun c0 hc0 =>
            Finset.sum_eq_zero fun c1 hc1 => Finset.sum_eq_zero fun d0 hd0 => Finset.sum_eq_zero fun d1 hd1 => ?_
          set γY : Fin 3 → ℕ := ![c0, c1, c - c0 - c1]
          set γP : Fin 3 → ℕ := ![d0, d1, j - c - d0 - d1]
          have hjlen : f4MultiLen γY + f4MultiLen γP = j := by
            have := Finset.mem_range.mp hc; have := Finset.mem_range.mp hc0; have := Finset.mem_range.mp hc1
            have := Finset.mem_range.mp hd0; have := Finset.mem_range.mp hd1
            unfold f4MultiLen; simp only [γY, γP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
          have h0 : f4CompTaylorCoeff (Φ t μ) α β γY γP (Ψ t μ z) = 0 := by
            unfold f4CompTaylorCoeff
            have hMonoAna : AnalyticOnNhd ℂ (fun w => f4PhaseMonomial γY γP (f4PhaseSub w (Φ t μ (Ψ t μ z)))) Set.univ := fun w _ => by
              unfold f4PhaseMonomial f4PhaseSub
              have hy : ∀ i : Fin 3, AnalyticAt ℂ (fun u : F1PhasePt => (u.1 i - (Φ t μ (Ψ t μ z)).1 i) ^ (γY i)) w := fun i =>
                ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
                  (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt w).sub analyticAt_const).pow (γY i)
              have hp : ∀ i : Fin 3, AnalyticAt ℂ (fun u : F1PhasePt => (u.2 i - (Φ t μ (Ψ t μ z)).2 i) ^ (γP i)) w := fun i =>
                ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
                  (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt w).sub analyticAt_const).pow (γP i)
              exact (((((hy 0).mul (hy 1)).mul (hy 2)).mul (hp 0)).mul (hp 1)).mul (hp 2)
            have hz0 := s4IterYP_zero_comp isOpen_univ hUbig hΦt hΨz_big trivial (f4MultiLen α + f4MultiLen β) hMonoAna
              (fun μ' ν' hle' => by rw [s4IterYP_phaseMonomial, ite_eq_right]; rintro ⟨rfl, rfl⟩; omega) α β le_rfl
            rw [hz0, mul_zero]
          dsimp only
          change f4CompTaylorCoeff (Φ t μ) α β γY γP (Ψ t μ z) * _ = 0
          rw [h0, zero_mul]
        · unfold f4MultiSum6 f1MultiSum
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => by ring
      -- Swap the 5-fold `(α, β)` sum inside the 6-fold `(j, γY, γP)` sum:
      unfold f4MultiSum6 f1MultiSum
      have hsub_eq : (∑ a ∈ Finset.range (Δ + 1 - l + 1),
          ∑ a0 ∈ Finset.range (a + 1), ∑ a1 ∈ Finset.range (a + 1 - a0),
            ∑ b0 ∈ Finset.range (Δ + 1 - l - a + 1), ∑ b1 ∈ Finset.range (Δ + 1 - l - a + 1 - b0),
              f4WeylCommCoeff (B t μ) l ![a0, a1, a - a0 - a1] ![b0, b1, Δ + 1 - l - a - b0 - b1] (Ψ t μ z) *
                f4IterYP ![a0, a1, a - a0 - a1] ![b0, b1, Δ + 1 - l - a - b0 - b1] (fun q => f (Φ t μ q)) (Ψ t μ z)) =
          ∑ a ∈ Finset.range (Δ + 1 - l + 1),
            ∑ a0 ∈ Finset.range (a + 1), ∑ a1 ∈ Finset.range (a + 1 - a0),
              ∑ b0 ∈ Finset.range (Δ + 1 - l - a + 1), ∑ b1 ∈ Finset.range (Δ + 1 - l - a + 1 - b0),
                ∑ j ∈ Finset.range (Δ + 2), ∑ c ∈ Finset.range (j + 1),
                  ∑ c0 ∈ Finset.range (c + 1), ∑ c1 ∈ Finset.range (c + 1 - c0),
                    ∑ d0 ∈ Finset.range (j - c + 1), ∑ d1 ∈ Finset.range (j - c + 1 - d0),
                      (f4WeylCommCoeff (B t μ) l ![a0, a1, a - a0 - a1] ![b0, b1, Δ + 1 - l - a - b0 - b1] (Ψ t μ z) *
                        f4CompTaylorCoeff (Φ t μ) ![a0, a1, a - a0 - a1] ![b0, b1, Δ + 1 - l - a - b0 - b1]
                          ![c0, c1, c - c0 - c1] ![d0, d1, j - c - d0 - d1] (Ψ t μ z)) *
                        f4IterYP ![c0, c1, c - c0 - c1] ![d0, d1, j - c - d0 - d1] f z :=
        Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun a0 ha0 =>
          Finset.sum_congr rfl fun a1 ha1 => Finset.sum_congr rfl fun b0 hb0 =>
            Finset.sum_congr rfl fun b1 hb1 => hterm a ha a0 ha0 a1 ha1 b0 hb0 b1 hb1
      rw [hsub_eq]
      have hswap5 : ∀ {ι : Type} (s : Finset ι) (F : ι → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ),
          (∑ a ∈ Finset.range (Δ + 1 - l + 1), ∑ a0 ∈ Finset.range (a + 1), ∑ a1 ∈ Finset.range (a + 1 - a0),
            ∑ b0 ∈ Finset.range (Δ + 1 - l - a + 1), ∑ b1 ∈ Finset.range (Δ + 1 - l - a + 1 - b0),
              ∑ x ∈ s, F x a a0 a1 b0 b1) =
          ∑ x ∈ s, ∑ a ∈ Finset.range (Δ + 1 - l + 1), ∑ a0 ∈ Finset.range (a + 1), ∑ a1 ∈ Finset.range (a + 1 - a0),
            ∑ b0 ∈ Finset.range (Δ + 1 - l - a + 1), ∑ b1 ∈ Finset.range (Δ + 1 - l - a + 1 - b0),
              F x a a0 a1 b0 b1 := fun s F => by
        simp_rw [Finset.sum_comm (t := s)]
      rw [hswap5]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [hswap5]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [hswap5]; refine Finset.sum_congr rfl fun c0 _ => ?_
      rw [hswap5]; refine Finset.sum_congr rfl fun c1 _ => ?_
      rw [hswap5]; refine Finset.sum_congr rfl fun d0 _ => ?_
      rw [hswap5]; refine Finset.sum_congr rfl fun d1 _ => ?_
      simp_rw [← Finset.sum_mul]
    rw [Finset.sum_congr rfl hstep]
    unfold f4ConjDiffCoeff f4MultiSum6 f1MultiSum
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c0 _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c1 _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d0 _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d1 _ => ?_
    dsimp only
    rw [Finset.sum_mul]
  · intro t ht μ hμ z hz Δ j hj
    rcases hBgev with ⟨hMB, hAB, hBgev_pt⟩
    have hΦt : AnalyticOnNhd ℂ (Φ t μ) U_big := fun w hw =>
      (hΦana (t, μ, w) ⟨hStD ht, hSΩ hμ, hw⟩).comp (f := fun u : F1PhasePt => (t, μ, u))
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
    have ⟨hΨKbig, hΦbd⟩ := hbuf_pt t ht μ hμ z hz
    have hPsub : f4PolyBall (Ψ t μ z) ρ ρ ⊆ U_big := fun w hw => hKbigρ ⟨Ψ t μ z, hΨKbig, hw⟩
    set Lmax : ℕ := min (Δ + 1) (Δ + 1 - j + 1)
    have hsingle : ∀ (γY γP : Fin 3 → ℕ), f4MultiLen γY + f4MultiLen γP = j →
        ‖f4ConjDiffCoeff (B t μ) (Φ t μ) (Ψ t μ) Δ γY γP z‖ ≤
          ∑ l ∈ Finset.range Lmax,
            M_B * A_B ^ l * ((Δ + 1 - j).factorial : ℝ) *
              (12 * max 1 (6 * M_Φ) / (rB * ρ)) ^ (Δ + 1 - l) := by
      intro γY γP hγlen
      unfold f4ConjDiffCoeff
      calc ‖∑ l ∈ Finset.range (Δ + 1), f4MultiSum6 (Δ + 1 - l) fun α β =>
              f4WeylCommCoeff (B t μ) l α β (Ψ t μ z) * f4CompTaylorCoeff (Φ t μ) α β γY γP (Ψ t μ z)‖
          ≤ ∑ l ∈ Finset.range (Δ + 1), ‖f4MultiSum6 (Δ + 1 - l) fun α β =>
              f4WeylCommCoeff (B t μ) l α β (Ψ t μ z) * f4CompTaylorCoeff (Φ t μ) α β γY γP (Ψ t μ z)‖ :=
            norm_sum_le _ _
        _ = ∑ l ∈ Finset.range Lmax, ‖f4MultiSum6 (Δ + 1 - l) fun α β =>
              f4WeylCommCoeff (B t μ) l α β (Ψ t μ z) * f4CompTaylorCoeff (Φ t μ) α β γY γP (Ψ t μ z)‖ := by
            symm
            refine Finset.sum_subset (Finset.range_mono (Nat.min_le_left _ _)) fun l hl hnot => ?_
            have hlt : Δ + 1 - l < j := by
              have := Finset.mem_range.mp hl
              simp only [Finset.mem_range, Lmax] at hnot; omega
            have hzsum : (f4MultiSum6 (Δ + 1 - l) fun α β =>
                f4WeylCommCoeff (B t μ) l α β (Ψ t μ z) * f4CompTaylorCoeff (Φ t μ) α β γY γP (Ψ t μ z)) = 0 := by
              unfold f4MultiSum6 f1MultiSum
              refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun a0 ha0 =>
                Finset.sum_eq_zero fun a1 ha1 => Finset.sum_eq_zero fun b0 hb0 => Finset.sum_eq_zero fun b1 hb1 => ?_
              set α : Fin 3 → ℕ := ![a0, a1, a - a0 - a1]
              set β : Fin 3 → ℕ := ![b0, b1, Δ + 1 - l - a - b0 - b1]
              have hk : f4MultiLen α + f4MultiLen β = Δ + 1 - l := by
                have := Finset.mem_range.mp ha; have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1
                have := Finset.mem_range.mp hb0; have := Finset.mem_range.mp hb1
                unfold f4MultiLen; simp only [α, β, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
              have h0 := (s4Clause3c U_big (Φ t μ) (Ψ t μ z) ρ M_Φ hUbig hρ hMΦ hΦt hPsub hΦbd α β γY γP).1
                (by rw [hk, hγlen]; exact hlt)
              dsimp only
              change f4WeylCommCoeff (B t μ) l α β (Ψ t μ z) * f4CompTaylorCoeff (Φ t μ) α β γY γP (Ψ t μ z) = 0
              rw [h0, mul_zero]
            rw [hzsum, norm_zero]
        _ ≤ ∑ l ∈ Finset.range Lmax,
              M_B * A_B ^ l * ((Δ + 1 - j).factorial : ℝ) *
                (12 * max 1 (6 * M_Φ) / (rB * ρ)) ^ (Δ + 1 - l) := by
            refine Finset.sum_le_sum fun l hl => ?_
            have hl_lt : l < Lmax := Finset.mem_range.mp hl
            have hl_le : l ≤ Δ + 1 - j := by dsimp only [Lmax] at hl_lt; omega
            have hl_Δ : l ≤ Δ := by dsimp only [Lmax] at hl_lt; omega
            set k := Δ + 1 - l
            have hjk : j ≤ k := by omega
            have hk1 : 1 ≤ k := by omega
            have hC_bound : ∀ (α β : Fin 3 → ℕ), f4MultiLen α + f4MultiLen β = k →
                ‖f4CompTaylorCoeff (Φ t μ) α β γY γP (Ψ t μ z)‖ ≤
                  (2 * max 1 (6 * M_Φ) / ρ) ^ k * ((k - j).factorial : ℝ) := by
              intro α β hklen
              have hc1 := (s4Clause3c U_big (Φ t μ) (Ψ t μ z) ρ M_Φ hUbig hρ hMΦ hΦt hPsub hΦbd α β γY γP).2
                (by rw [hklen, hγlen]; exact hjk)
              rw [hklen, hγlen] at hc1
              have hc2 := s4Clause3a j k hjk
              calc ‖f4CompTaylorCoeff (Φ t μ) α β γY γP (Ψ t μ z)‖
                  ≤ (max 1 (6 * M_Φ) / ρ) ^ k * ((k.factorial : ℝ) / (j.factorial : ℝ)) := hc1
                _ ≤ (max 1 (6 * M_Φ) / ρ) ^ k * ((2 : ℝ) ^ k * ((k - j).factorial : ℝ)) :=
                    mul_le_mul_of_nonneg_left hc2 (by positivity)
                _ = (2 * max 1 (6 * M_Φ) / ρ) ^ k * ((k - j).factorial : ℝ) := by
                    rw [show 2 * max 1 (6 * M_Φ) / ρ = 2 * (max 1 (6 * M_Φ) / ρ) by ring, mul_pow]; ring
            have hWeyl := s4Clause2b U_big K_big (B t μ) rB M_B A_B hUbig hrB hKbigrB
              (hBana t (hStD ht) μ (hSΩ hμ)) (hBgev_pt (t, μ) ⟨ht, hμ⟩) l k hk1 (Ψ t μ z) hΨKbig
            unfold f4MultiSum6 f1MultiSum
            calc ‖∑ a ∈ Finset.range (k + 1), ∑ a0 ∈ Finset.range (a + 1), ∑ a1 ∈ Finset.range (a + 1 - a0),
                    ∑ b0 ∈ Finset.range (k - a + 1), ∑ b1 ∈ Finset.range (k - a + 1 - b0),
                      f4WeylCommCoeff (B t μ) l ![a0, a1, a - a0 - a1] ![b0, b1, k - a - b0 - b1] (Ψ t μ z) *
                        f4CompTaylorCoeff (Φ t μ) ![a0, a1, a - a0 - a1] ![b0, b1, k - a - b0 - b1] γY γP (Ψ t μ z)‖
                ≤ ∑ a ∈ Finset.range (k + 1), ∑ a0 ∈ Finset.range (a + 1), ∑ a1 ∈ Finset.range (a + 1 - a0),
                    ∑ b0 ∈ Finset.range (k - a + 1), ∑ b1 ∈ Finset.range (k - a + 1 - b0),
                      ‖f4WeylCommCoeff (B t μ) l ![a0, a1, a - a0 - a1] ![b0, b1, k - a - b0 - b1] (Ψ t μ z)‖ *
                        ((2 * max 1 (6 * M_Φ) / ρ) ^ k * ((k - j).factorial : ℝ)) := by
                  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha =>
                    (norm_sum_le _ _).trans (Finset.sum_le_sum fun a0 ha0 =>
                      (norm_sum_le _ _).trans (Finset.sum_le_sum fun a1 ha1 =>
                        (norm_sum_le _ _).trans (Finset.sum_le_sum fun b0 hb0 =>
                          (norm_sum_le _ _).trans (Finset.sum_le_sum fun b1 hb1 => ?_)))))
                  rw [norm_mul]
                  refine mul_le_mul_of_nonneg_left (hC_bound _ _ ?_) (norm_nonneg _)
                  have := Finset.mem_range.mp ha; have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1
                  have := Finset.mem_range.mp hb0; have := Finset.mem_range.mp hb1
                  unfold f4MultiLen; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
              _ = (∑ a ∈ Finset.range (k + 1), ∑ a0 ∈ Finset.range (a + 1), ∑ a1 ∈ Finset.range (a + 1 - a0),
                    ∑ b0 ∈ Finset.range (k - a + 1), ∑ b1 ∈ Finset.range (k - a + 1 - b0),
                      ‖f4WeylCommCoeff (B t μ) l ![a0, a1, a - a0 - a1] ![b0, b1, k - a - b0 - b1] (Ψ t μ z)‖) *
                    ((2 * max 1 (6 * M_Φ) / ρ) ^ k * ((k - j).factorial : ℝ)) := by
                  simp_rw [← Finset.sum_mul]
              _ ≤ (M_B * A_B ^ l * (l.factorial : ℝ) * (6 / rB) ^ k) *
                    ((2 * max 1 (6 * M_Φ) / ρ) ^ k * ((k - j).factorial : ℝ)) :=
                  mul_le_mul_of_nonneg_right hWeyl (by positivity)
              _ = M_B * A_B ^ l * ((l.factorial : ℝ) * ((k - j).factorial : ℝ)) *
                    (12 * max 1 (6 * M_Φ) / (rB * ρ)) ^ k := by
                  rw [show 12 * max 1 (6 * M_Φ) / (rB * ρ) = (6 / rB) * (2 * max 1 (6 * M_Φ) / ρ) by ring, mul_pow]
                  ring
              _ ≤ M_B * A_B ^ l * ((Δ + 1 - j).factorial : ℝ) *
                    (12 * max 1 (6 * M_Φ) / (rB * ρ)) ^ k := by
                  have hfac : (l.factorial : ℝ) * ((k - j).factorial : ℝ) ≤ ((Δ + 1 - j).factorial : ℝ) := by
                    have hnat : l.factorial * (k - j).factorial ≤ (Δ + 1 - j).factorial := by
                      calc l.factorial * (k - j).factorial
                          ≤ (l + (k - j)).factorial := s4Fact_mul_le _ _
                        _ = (Δ + 1 - j).factorial := by congr 1; omega
                    exact_mod_cast hnat
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (by positivity)) (by positivity)
    let X : ℝ := 72 * max 1 (6 * M_Φ) / (rB * ρ)
    have hX_nn : 0 ≤ X := by positivity
    calc (∑ a ∈ Finset.range (j + 1),
          ∑ a0 ∈ Finset.range (a + 1), ∑ a1 ∈ Finset.range (a + 1 - a0),
            ∑ b0 ∈ Finset.range (j - a + 1), ∑ b1 ∈ Finset.range (j - a + 1 - b0),
              ‖f4ConjDiffCoeff (B t μ) (Φ t μ) (Ψ t μ) Δ
                ![a0, a1, a - a0 - a1] ![b0, b1, (j - a) - b0 - b1] z‖)
        ≤ ∑ a ∈ Finset.range (j + 1),
            ∑ _a0 ∈ Finset.range (a + 1), ∑ _a1 ∈ Finset.range (a + 1 - _a0),
              ∑ _b0 ∈ Finset.range (j - a + 1), ∑ _b1 ∈ Finset.range (j - a + 1 - _b0),
                (∑ l ∈ Finset.range Lmax,
                  M_B * A_B ^ l * ((Δ + 1 - j).factorial : ℝ) *
                    (12 * max 1 (6 * M_Φ) / (rB * ρ)) ^ (Δ + 1 - l)) := by
          refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun a0 ha0 =>
            Finset.sum_le_sum fun a1 ha1 => Finset.sum_le_sum fun b0 hb0 =>
              Finset.sum_le_sum fun b1 hb1 => hsingle _ _ ?_
          have := Finset.mem_range.mp ha; have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1
          have := Finset.mem_range.mp hb0; have := Finset.mem_range.mp hb1
          unfold f4MultiLen; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
      _ = (∑ a ∈ Finset.range (j + 1),
            ∑ _a0 ∈ Finset.range (a + 1), ∑ _a1 ∈ Finset.range (a + 1 - _a0),
              ∑ _b0 ∈ Finset.range (j - a + 1), ∑ _b1 ∈ Finset.range (j - a + 1 - _b0), (1 : ℝ)) *
            (∑ l ∈ Finset.range Lmax,
              M_B * A_B ^ l * ((Δ + 1 - j).factorial : ℝ) *
                (12 * max 1 (6 * M_Φ) / (rB * ρ)) ^ (Δ + 1 - l)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_mul]; simp
      _ ≤ (6 : ℝ) ^ j * (∑ l ∈ Finset.range Lmax,
            M_B * A_B ^ l * ((Δ + 1 - j).factorial : ℝ) *
              (12 * max 1 (6 * M_Φ) / (rB * ρ)) ^ (Δ + 1 - l)) :=
          mul_le_mul_of_nonneg_right (s4MultiCount6_le_six_pow j)
            (Finset.sum_nonneg fun _ _ => by positivity)
      _ ≤ M_B * ((Δ + 1 - j).factorial : ℝ) *
            (∑ l ∈ Finset.range Lmax, A_B ^ l * X ^ (Δ + 1 - l)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun l hl => ?_
          have hl_le : l ≤ Δ + 1 - j := by have := Finset.mem_range.mp hl; dsimp only [Lmax] at this; omega
          have h6pow : (6 : ℝ) ^ j ≤ (6 : ℝ) ^ (Δ + 1 - l) := pow_le_pow_right₀ (by norm_num) (by omega)
          have hXeq : X ^ (Δ + 1 - l) = (6 : ℝ) ^ (Δ + 1 - l) * (12 * max 1 (6 * M_Φ) / (rB * ρ)) ^ (Δ + 1 - l) := by
            dsimp only [X]; rw [show 72 * max 1 (6 * M_Φ) / (rB * ρ) = 6 * (12 * max 1 (6 * M_Φ) / (rB * ρ)) by ring, mul_pow]
          rw [hXeq]
          calc (6 : ℝ) ^ j * (M_B * A_B ^ l * ((Δ + 1 - j).factorial : ℝ) *
                (12 * max 1 (6 * M_Φ) / (rB * ρ)) ^ (Δ + 1 - l))
              = (6 : ℝ) ^ j * (M_B * ((Δ + 1 - j).factorial : ℝ) * A_B ^ l *
                (12 * max 1 (6 * M_Φ) / (rB * ρ)) ^ (Δ + 1 - l)) := by ring
            _ ≤ (6 : ℝ) ^ (Δ + 1 - l) * (M_B * ((Δ + 1 - j).factorial : ℝ) * A_B ^ l *
                (12 * max 1 (6 * M_Φ) / (rB * ρ)) ^ (Δ + 1 - l)) :=
                mul_le_mul_of_nonneg_right h6pow (by positivity)
            _ = _ := by ring
      _ ≤ M_B * ((Δ + 1 - j).factorial : ℝ) *
            (∑ l ∈ Finset.range (Δ + 1 + 1), A_B ^ l * X ^ (Δ + 1 - l)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by dsimp only [Lmax]; omega)) fun _ _ _ => by positivity)
            (by positivity)
      _ ≤ M_B * ((Δ + 1 - j).factorial : ℝ) * (A_B + X) ^ (Δ + 1) :=
          mul_le_mul_of_nonneg_left (s4Sum_pow_le_add_pow hAB.le hX_nn (Δ + 1)) (by positivity)
      _ ≤ M_B * ((Δ + 1 - j).factorial : ℝ) * C_1 ^ (Δ + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_max_right _ _) (Δ + 1)) (by positivity)
      _ = M_B * C_1 ^ (Δ + 1) * ((Δ + 1 - j).factorial : ℝ) := by ring


/-! ### Part E: Clause (5) Nested 6D Polydisc Cauchy Composition and Output Gevrey-1 Bound -/

private def s4StepJ (B : F1DropSym) (Φ Ψ : F1PhasePt → F1PhasePt) (Δ j : ℕ)
    (f : F1PhasePt → ℂ) (z : F1PhasePt) : ℂ :=
  f4MultiSum6 j fun γY γP => f4ConjDiffCoeff B Φ Ψ Δ γY γP z * f4IterYP γY γP f z

private def s4FlowSeqs : ℕ → ℕ → List (List (ℕ × ℕ))
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, d =>
      (List.range d).flatMap fun Δ' =>
        (List.range (Δ' + 3)).flatMap fun j =>
          (s4FlowSeqs n (d - (Δ' + 1))).map fun rest => (Δ' + 1, j) :: rest

private def s4FlowSeqDrop (L : List (ℕ × ℕ)) : ℕ :=
  (L.map Prod.fst).sum

private def s4ApplyFlowSeq (B : ℂ → F1DropSym) (Φ Ψ : ℂ → F1PhasePt → F1PhasePt)
    (P : F1DropSym) (r0 : ℕ) : List (ℕ × ℕ) → ℂ → F1PhasePt → ℂ
  | [], _ => fun z => P r0 z.1 z.2
  | (Δ, j) :: rest, t => fun z =>
      ∫ s in (0 : ℝ)..1,
        t * s4StepJ (B ((s : ℂ) * t)) (Φ ((s : ℂ) * t)) (Ψ ((s : ℂ) * t)) Δ j
          (s4ApplyFlowSeq B Φ Ψ P r0 rest ((s : ℂ) * t)) z

private def s4FlowIterSum (B : ℂ → F1DropSym) (Φ Ψ : ℂ → F1PhasePt → F1PhasePt)
    (P : F1DropSym) (r0 n d : ℕ) (t : ℂ) (z : F1PhasePt) : ℂ :=
  ((s4FlowSeqs n d).map fun L => s4ApplyFlowSeq B Φ Ψ P r0 L t z).sum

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

private theorem s4FlowSeqs_props (n d : ℕ) :
    ∀ L ∈ s4FlowSeqs n d,
      L.length = n ∧ s4FlowSeqDrop L = d ∧ ∀ p ∈ L, 1 ≤ p.1 ∧ p.2 ≤ p.1 + 1 := by
  induction n generalizing d with
  | zero =>
    cases d with
    | zero => intro L hL; simp [s4FlowSeqs] at hL; subst hL; simp [s4FlowSeqDrop]
    | succ d => intro L hL; simp [s4FlowSeqs] at hL
  | succ n ih =>
    intro L hL
    simp only [s4FlowSeqs, List.mem_flatMap, List.mem_range, List.mem_map] at hL
    rcases hL with ⟨Δ', hΔ', j, hj, rest, hrest, rfl⟩
    obtain ⟨hlen, hdrop, hmem⟩ := ih (d - (Δ' + 1)) rest hrest
    refine ⟨by simp [hlen], ?_, ?_⟩
    · simp only [s4FlowSeqDrop, List.map_cons, List.sum_cons]
      have hd' : (rest.map Prod.fst).sum = d - (Δ' + 1) := hdrop
      rw [hd']; omega
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨by omega, by omega⟩
      · exact hmem p hp

private theorem s4FlowSeqs_zero_of_lt {n d : ℕ} (h : d < n) : s4FlowSeqs n d = [] := by
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    simp only [s4FlowSeqs]
    have hempty : ∀ Δ' ∈ List.range d,
        ((List.range (Δ' + 3)).flatMap fun j =>
          (s4FlowSeqs n (d - (Δ' + 1))).map fun rest => (Δ' + 1, j) :: rest) = [] := by
      intro Δ' hΔ'
      have := List.mem_range.mp hΔ'
      rw [ih (by omega)]
      simp [List.flatMap_eq_nil_iff]
    rw [List.flatMap_eq_nil_iff]
    exact hempty

private theorem s4Sum_linear_pow2 (d : ℕ) :
    (∑ Δ' ∈ Finset.range d, (Δ' + 3) * 2 ^ (d - 1 - Δ')) + (d + 4) = 4 * 2 ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hshift : (∑ Δ' ∈ Finset.range d, (Δ' + 3) * 2 ^ (d - Δ')) =
        2 * ∑ Δ' ∈ Finset.range d, (Δ' + 3) * 2 ^ (d - 1 - Δ') := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Δ' hΔ' => ?_
      have hlt : Δ' < d := Finset.mem_range.mp hΔ'
      have hexp : d - Δ' = (d - 1 - Δ') + 1 := by omega
      rw [hexp, pow_succ]; ring
    rw [hshift, pow_succ]; omega

private theorem s4FlowSeqs_length_le (n d : ℕ) :
    (s4FlowSeqs n d).length ≤ 2 ^ d * 4 ^ n := by
  induction n generalizing d with
  | zero =>
    cases d with
    | zero => simp [s4FlowSeqs]
    | succ d => simp [s4FlowSeqs]
  | succ n ih =>
    simp only [s4FlowSeqs]
    rw [s4List_length_flatMap]
    have hstep : ∀ Δ' ∈ List.range d,
        ((List.range (Δ' + 3)).flatMap fun j =>
          (s4FlowSeqs n (d - (Δ' + 1))).map fun rest => (Δ' + 1, j) :: rest).length ≤
        (Δ' + 3) * (2 ^ (d - 1 - Δ') * 4 ^ n) := by
      intro Δ' _
      rw [s4List_length_flatMap]
      have h1 : ∀ j ∈ List.range (Δ' + 3),
          ((s4FlowSeqs n (d - (Δ' + 1))).map fun rest => (Δ' + 1, j) :: rest).length =
          (s4FlowSeqs n (d - (Δ' + 1))).length := fun _ _ => List.length_map _
      have h2 : ((List.range (Δ' + 3)).map fun j =>
            ((s4FlowSeqs n (d - (Δ' + 1))).map fun rest => (Δ' + 1, j) :: rest).length).sum =
          (Δ' + 3) * (s4FlowSeqs n (d - (Δ' + 1))).length := by
        have hm : (List.range (Δ' + 3)).map (fun j =>
            ((s4FlowSeqs n (d - (Δ' + 1))).map fun rest => (Δ' + 1, j) :: rest).length) =
            (List.range (Δ' + 3)).map (fun _ => (s4FlowSeqs n (d - (Δ' + 1))).length) :=
          List.map_congr_left h1
        rw [hm, s4List_sum_map_const_nat, List.length_range]
      rw [h2, show d - (Δ' + 1) = d - 1 - Δ' by omega]
      exact Nat.mul_le_mul_left _ (ih (d - 1 - Δ'))
    calc ((List.range d).map fun Δ' =>
            ((List.range (Δ' + 3)).flatMap fun j =>
              (s4FlowSeqs n (d - (Δ' + 1))).map fun rest => (Δ' + 1, j) :: rest).length).sum
        ≤ ((List.range d).map fun Δ' => (Δ' + 3) * (2 ^ (d - 1 - Δ') * 4 ^ n)).sum :=
          s4List_sum_le_of_le _ _ _ hstep
      _ = ∑ Δ' ∈ Finset.range d, (Δ' + 3) * (2 ^ (d - 1 - Δ') * 4 ^ n) := s4List_sum_range_nat d _
      _ = (∑ Δ' ∈ Finset.range d, (Δ' + 3) * 2 ^ (d - 1 - Δ')) * 4 ^ n := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (4 * 2 ^ d) * 4 ^ n := Nat.mul_le_mul_right _ (by have := s4Sum_linear_pow2 d; omega)
      _ = 2 ^ d * 4 ^ (n + 1) := by rw [pow_succ]; ring

private theorem s4ConjDiffCoeff_joint_analytic
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D_t : Set ℂ} {Ω_μ : Set E} {U_src U_tgt U_big : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    {B : ℂ → E → F1DropSym}
    (hFlow : f4IsClassicalTubeFlow D_t Ω_μ U_src U_tgt U_big H Φ Ψ)
    (hB : ∀ l : ℕ, AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt => B x.1 x.2.1 l x.2.2.1 x.2.2.2) (D_t ×ˢ Ω_μ ×ˢ U_big))
    (Δ : ℕ) (γY γP : Fin 3 → ℕ) :
    AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt =>
      f4ConjDiffCoeff (B x.1 x.2.1) (Φ x.1 x.2.1) (Ψ x.1 x.2.1) Δ γY γP x.2.2) (D_t ×ˢ Ω_μ ×ˢ U_src) := by
  have ⟨hDt, hΩ, hUsrc, _, _, _, hUbig, _, _, _, _, hΦana, hΨana, _, hΨinv, _, _, _, _, _⟩ := hFlow
  let dom : Set (ℂ × E × F1PhasePt) := D_t ×ˢ Ω_μ ×ˢ U_src
  let mapΨ : ℂ × E × F1PhasePt → ℂ × E × F1PhasePt := fun x => (x.1, x.2.1, Ψ x.1 x.2.1 x.2.2)
  have hmapΨ_ana : AnalyticOnNhd ℂ mapΨ dom := fun x hx =>
    ((ContinuousLinearMap.fst ℂ ℂ (E × F1PhasePt)).analyticAt x).prod
      ((((ContinuousLinearMap.fst ℂ E F1PhasePt).comp
        (ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt))).analyticAt x).prod (hΨana x hx))
  have hmapΨ_mem : ∀ x ∈ dom, mapΨ x ∈ D_t ×ˢ Ω_μ ×ˢ U_big := fun x hx =>
    ⟨hx.1, hx.2.1, (hΨinv x.1 hx.1 x.2.1 hx.2.1 x.2.2 hx.2.2).1⟩
  have hWeylCoeff : ∀ (l : ℕ) (α β : Fin 3 → ℕ),
      AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt =>
        f4WeylCommCoeff (B x.1 x.2.1) l α β (Ψ x.1 x.2.1 x.2.2)) dom := by
    intro l α β x hx
    unfold f4WeylCommCoeff
    split_ifs
    · have h1 : AnalyticOnNhd ℂ (fun y : (ℂ × E) × F1PhasePt =>
          f1IterP α (f1IterY β (f1Piece (B y.1.1 y.1.2) l)) y.2) ((D_t ×ˢ Ω_μ) ×ˢ U_big) := by
        let sw : (ℂ × E) × F1PhasePt →L[ℂ] ℂ × E × F1PhasePt :=
          ((ContinuousLinearMap.fst ℂ ℂ E).comp (ContinuousLinearMap.fst ℂ (ℂ × E) F1PhasePt)).prod
            (((ContinuousLinearMap.snd ℂ ℂ E).comp (ContinuousLinearMap.fst ℂ (ℂ × E) F1PhasePt)).prod
              (ContinuousLinearMap.snd ℂ (ℂ × E) F1PhasePt))
        have hB' : AnalyticOnNhd ℂ (fun y : (ℂ × E) × F1PhasePt => B y.1.1 y.1.2 l y.2.1 y.2.2)
            ((D_t ×ˢ Ω_μ) ×ˢ U_big) := fun y hy => (hB l (sw y) ⟨hy.1.1, hy.1.2, hy.2⟩).comp (sw.analyticAt y)
        exact s4JointIterP_analyticOnNhd α (hDt.1.prod hΩ) hUbig
          (s4JointIterY_analyticOnNhd β (hDt.1.prod hΩ) hUbig hB')
      have hsw2 : AnalyticAt ℂ (fun z : ℂ × E × F1PhasePt => ((z.1, z.2.1), Ψ z.1 z.2.1 z.2.2)) x :=
        (((ContinuousLinearMap.fst ℂ ℂ (E × F1PhasePt)).analyticAt x).prod
          (((ContinuousLinearMap.fst ℂ E F1PhasePt).comp
            (ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt))).analyticAt x)).prod (hΨana x hx)
      exact analyticAt_const.mul ((h1 ((x.1, x.2.1), Ψ x.1 x.2.1 x.2.2)
        ⟨⟨hx.1, hx.2.1⟩, (hΨinv x.1 hx.1 x.2.1 hx.2.1 x.2.2 hx.2.2).1⟩).comp
          (f := fun z : ℂ × E × F1PhasePt => ((z.1, z.2.1), Ψ z.1 z.2.1 z.2.2)) hsw2)
    · exact analyticAt_const
  have hTaylorCoeff : ∀ (α β : Fin 3 → ℕ),
      AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt =>
        f4CompTaylorCoeff (Φ x.1 x.2.1) α β γY γP (Ψ x.1 x.2.1 x.2.2)) dom := by
    intro α β x hx
    -- Note `Φ(t, μ, Ψ(t, μ, z)) = z` on `dom`, so the integrand in `f4CompTaylorCoeff` is `((Φ(t, μ, w) - z)^γ)`!
    let G : ((ℂ × E × F1PhasePt) × F1PhasePt) → ℂ := fun u =>
      f4PhaseMonomial γY γP (f4PhaseSub (Φ u.1.1 u.1.2.1 u.2) u.1.2.2)
    have hG : AnalyticOnNhd ℂ G (dom ×ˢ U_big) := by
      intro u hu
      have hΦu : AnalyticAt ℂ (fun v : (ℂ × E × F1PhasePt) × F1PhasePt => Φ v.1.1 v.1.2.1 v.2) u := by
        let pr : (ℂ × E × F1PhasePt) × F1PhasePt →L[ℂ] ℂ × E × F1PhasePt :=
          ((ContinuousLinearMap.fst ℂ ℂ (E × F1PhasePt)).comp (ContinuousLinearMap.fst ℂ _ _)).prod
            ((((ContinuousLinearMap.fst ℂ E F1PhasePt).comp
              (ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt))).comp (ContinuousLinearMap.fst ℂ _ _)).prod
              (ContinuousLinearMap.snd ℂ _ _))
        exact (hΦana (pr u) ⟨hu.1.1, hu.1.2.1, hu.2⟩).comp (pr.analyticAt u)
      have hzu : AnalyticAt ℂ (fun v : (ℂ × E × F1PhasePt) × F1PhasePt => v.1.2.2) u :=
        (((ContinuousLinearMap.snd ℂ E F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt))).comp
          (ContinuousLinearMap.fst ℂ _ _)).analyticAt u
      have hsub := hΦu.sub hzu
      have hy : ∀ i : Fin 3, AnalyticAt ℂ (fun v => ((Φ v.1.1 v.1.2.1 v.2).1 i - v.1.2.2.1 i) ^ (γY i)) u := fun i =>
        ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
          (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt _).comp hsub).pow (γY i)
      have hp : ∀ i : Fin 3, AnalyticAt ℂ (fun v => ((Φ v.1.1 v.1.2.1 v.2).2 i - v.1.2.2.2 i) ^ (γP i)) u := fun i =>
        ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
          (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt _).comp hsub).pow (γP i)
      exact (((((hy 0).mul (hy 1)).mul (hy 2)).mul (hp 0)).mul (hp 1)).mul (hp 2)
    have hdom_open : IsOpen dom := hDt.1.prod (hΩ.prod hUsrc)
    have hD := s4JointIterYP_analyticOnNhd α β hdom_open hUbig hG (x, Ψ x.1 x.2.1 x.2.2)
      ⟨hx, (hΨinv x.1 hx.1 x.2.1 hx.2.1 x.2.2 hx.2.2).1⟩
    have heval : AnalyticAt ℂ (fun y : ℂ × E × F1PhasePt =>
        ((f1MultiFact γY : ℂ) * (f1MultiFact γP : ℂ))⁻¹ *
          f4IterYP α β (fun w => f4PhaseMonomial γY γP (f4PhaseSub (Φ y.1 y.2.1 w) y.2.2)) (Ψ y.1 y.2.1 y.2.2)) x :=
      analyticAt_const.mul (hD.comp (f := fun y : ℂ × E × F1PhasePt => (y, Ψ y.1 y.2.1 y.2.2))
        (analyticAt_id.prod (hΨana x hx)))
    refine heval.congr (Filter.eventually_of_mem (hdom_open.mem_nhds hx) fun y hy => ?_)
    dsimp only
    unfold f4CompTaylorCoeff
    rw [(hΨinv y.1 hy.1 y.2.1 hy.2.1 y.2.2 hy.2.2).2]
  intro x hx
  unfold f4ConjDiffCoeff f4MultiSum6 f1MultiSum
  refine Finset.analyticAt_fun_sum _ fun l _ => Finset.analyticAt_fun_sum _ fun a _ =>
    Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ =>
      Finset.analyticAt_fun_sum _ fun b0 _ => Finset.analyticAt_fun_sum _ fun b1 _ => ?_
  exact (hWeylCoeff l _ _ x hx).mul (hTaylorCoeff _ _ x hx)

private theorem s4ApplyFlowSeq_joint_analytic
    (hStar : T_holo_star_primitive) (hOsg : T_holo_osgood)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {D_t : Set ℂ} {Ω_μ : Set E} {U_src U_tgt U_big : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    {B : ℂ → E → F1DropSym} {P : E → F1DropSym}
    (hFlow : f4IsClassicalTubeFlow D_t Ω_μ U_src U_tgt U_big H Φ Ψ)
    (hB : ∀ l : ℕ, AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt => B x.1 x.2.1 l x.2.2.1 x.2.2.2) (D_t ×ˢ Ω_μ ×ˢ U_big))
    (hP : ∀ r : ℕ, AnalyticOnNhd ℂ (fun x : E × F1PhasePt => P x.1 r x.2.1 x.2.2) (Ω_μ ×ˢ U_src))
    (r0 : ℕ) (L : List (ℕ × ℕ)) :
    AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt =>
      s4ApplyFlowSeq (fun τ => B τ x.2.1) (fun τ => Φ τ x.2.1) (fun τ => Ψ τ x.2.1) (P x.2.1) r0 L x.1 x.2.2)
      (D_t ×ˢ Ω_μ ×ˢ U_src) := by
  have ⟨hDt, hΩ, hUsrc, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hFlow
  induction L with
  | nil =>
    intro x hx
    exact (hP r0 x.2 ⟨hx.2.1, hx.2.2⟩).comp ((ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt)).analyticAt x)
  | cons p rest ih =>
    have hStepAna : AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt =>
        s4StepJ (B x.1 x.2.1) (Φ x.1 x.2.1) (Ψ x.1 x.2.1) p.1 p.2
          (s4ApplyFlowSeq (fun τ => B τ x.2.1) (fun τ => Φ τ x.2.1) (fun τ => Ψ τ x.2.1) (P x.2.1) r0 rest x.1)
          x.2.2) (D_t ×ˢ Ω_μ ×ˢ U_src) := by
      intro x hx
      unfold s4StepJ f4MultiSum6 f1MultiSum
      refine Finset.analyticAt_fun_sum _ fun a _ => Finset.analyticAt_fun_sum _ fun a0 _ =>
        Finset.analyticAt_fun_sum _ fun a1 _ => Finset.analyticAt_fun_sum _ fun b0 _ =>
          Finset.analyticAt_fun_sum _ fun b1 _ => ?_
      have hc := s4ConjDiffCoeff_joint_analytic hFlow hB p.1 ![a0, a1, a - a0 - a1] ![b0, b1, p.2 - a - b0 - b1] x hx
      let sw : (ℂ × E) × F1PhasePt →L[ℂ] ℂ × E × F1PhasePt :=
        ((ContinuousLinearMap.fst ℂ ℂ E).comp (ContinuousLinearMap.fst ℂ (ℂ × E) F1PhasePt)).prod
          (((ContinuousLinearMap.snd ℂ ℂ E).comp (ContinuousLinearMap.fst ℂ (ℂ × E) F1PhasePt)).prod
            (ContinuousLinearMap.snd ℂ (ℂ × E) F1PhasePt))
      let sw' : ℂ × E × F1PhasePt →L[ℂ] (ℂ × E) × F1PhasePt :=
        ((ContinuousLinearMap.fst ℂ ℂ (E × F1PhasePt)).prod
          ((ContinuousLinearMap.fst ℂ E F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt)))).prod
          ((ContinuousLinearMap.snd ℂ E F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt)))
      have hih' : AnalyticOnNhd ℂ (fun y : (ℂ × E) × F1PhasePt =>
          s4ApplyFlowSeq (fun τ => B τ y.1.2) (fun τ => Φ τ y.1.2) (fun τ => Ψ τ y.1.2) (P y.1.2) r0 rest y.1.1 y.2)
          ((D_t ×ˢ Ω_μ) ×ˢ U_src) := fun y hy => (ih (sw y) ⟨hy.1.1, hy.1.2, hy.2⟩).comp (sw.analyticAt y)
      have hd := (s4JointIterYP_analyticOnNhd ![a0, a1, a - a0 - a1] ![b0, b1, p.2 - a - b0 - b1]
        (hDt.1.prod hΩ) hUsrc hih' (sw' x) ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩).comp (sw'.analyticAt x)
      exact hc.mul hd
    exact (s4StarPrimitive_analytic hStar hOsg hDt hΩ hUsrc hStepAna).1

private theorem s4WeylInteractPrefix_stab (B : ℂ → F1DropSym) (Φ Ψ : ℂ → F1PhasePt → F1PhasePt)
    (P : F1DropSym) (r k : ℕ) (hkr : k ≤ r) (t : ℂ) (y p : F1Coord) :
    f4WeylInteractPrefix B Φ Ψ P r t k y p = f4WeylInteractPrefix B Φ Ψ P k t k y p := by
  induction r with
  | zero => rcases Nat.le_zero.mp hkr with rfl; rfl
  | succ r ih =>
    by_cases hle : k ≤ r
    · conv_lhs => unfold f4WeylInteractPrefix
      dsimp only
      rw [ite_eq_left hle]
      exact ih hle
    · have hk : k = r + 1 := by omega
      subst hk; rfl

private theorem s4WeylInteract_joint_analytic
    (hStar : T_holo_star_primitive) (hOsg : T_holo_osgood)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {D_t : Set ℂ} {Ω_μ : Set E} {U_src U_tgt U_big : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    {B : ℂ → E → F1DropSym} {P : E → F1DropSym}
    (hFlow : f4IsClassicalTubeFlow D_t Ω_μ U_src U_tgt U_big H Φ Ψ)
    (hB : ∀ l : ℕ, AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt => B x.1 x.2.1 l x.2.2.1 x.2.2.2) (D_t ×ˢ Ω_μ ×ˢ U_big))
    (hP : ∀ r : ℕ, AnalyticOnNhd ℂ (fun x : E × F1PhasePt => P x.1 r x.2.1 x.2.2) (Ω_μ ×ˢ U_src)) :
    ∀ r : ℕ, AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt =>
      f4WeylInteract (fun τ => B τ x.2.1) (fun τ => Φ τ x.2.1) (fun τ => Ψ τ x.2.1) (P x.2.1) x.1 r x.2.2.1 x.2.2.2)
      (D_t ×ˢ Ω_μ ×ˢ U_src) := by
  have ⟨hDt, hΩ, hUsrc, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hFlow
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    cases r with
    | zero =>
      have hEq : (fun x : ℂ × E × F1PhasePt =>
          f4WeylInteract (fun τ => B τ x.2.1) (fun τ => Φ τ x.2.1) (fun τ => Ψ τ x.2.1) (P x.2.1) x.1 0 x.2.2.1 x.2.2.2) =
          fun x => P x.2.1 0 x.2.2.1 x.2.2.2 := by
        ext x; simp [f4WeylInteract, f4WeylInteractPrefix]
      rw [hEq]
      intro x hx
      exact (hP 0 x.2 ⟨hx.2.1, hx.2.2⟩).comp ((ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt)).analyticAt x)
    | succ r =>
      have hBpt : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ l : ℕ, AnalyticOnNhd ℂ (f1Piece (B t μ) l) U_big := fun t ht μ hμ l q hq =>
        (hB l (t, μ, q) ⟨ht, hμ, hq⟩).comp (f := fun u : F1PhasePt => (t, μ, u))
          (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
      have hF : AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt =>
          ∑ Δ ∈ Finset.Icc 1 (r + 1),
            ∑ j ∈ Finset.range (Δ + 2),
              s4StepJ (B x.1 x.2.1) (Φ x.1 x.2.1) (Ψ x.1 x.2.1) Δ j
                (fun z => f4WeylInteract (fun τ => B τ x.2.1) (fun τ => Φ τ x.2.1) (fun τ => Ψ τ x.2.1)
                  (P x.2.1) x.1 (r + 1 - Δ) z.1 z.2) x.2.2) (D_t ×ˢ Ω_μ ×ˢ U_src) := by
        intro x hx
        refine Finset.analyticAt_fun_sum _ fun Δ hΔ => Finset.analyticAt_fun_sum _ fun j _ => ?_
        have hΔ1 : 1 ≤ Δ := (Finset.mem_Icc.mp hΔ).1
        have hlt : r + 1 - Δ < r + 1 := by omega
        unfold s4StepJ f4MultiSum6 f1MultiSum
        refine Finset.analyticAt_fun_sum _ fun a _ => Finset.analyticAt_fun_sum _ fun a0 _ =>
          Finset.analyticAt_fun_sum _ fun a1 _ => Finset.analyticAt_fun_sum _ fun b0 _ =>
            Finset.analyticAt_fun_sum _ fun b1 _ => ?_
        have hc := s4ConjDiffCoeff_joint_analytic hFlow hB Δ ![a0, a1, a - a0 - a1] ![b0, b1, j - a - b0 - b1] x hx
        let sw : (ℂ × E) × F1PhasePt →L[ℂ] ℂ × E × F1PhasePt :=
          ((ContinuousLinearMap.fst ℂ ℂ E).comp (ContinuousLinearMap.fst ℂ (ℂ × E) F1PhasePt)).prod
            (((ContinuousLinearMap.snd ℂ ℂ E).comp (ContinuousLinearMap.fst ℂ (ℂ × E) F1PhasePt)).prod
              (ContinuousLinearMap.snd ℂ (ℂ × E) F1PhasePt))
        let sw' : ℂ × E × F1PhasePt →L[ℂ] (ℂ × E) × F1PhasePt :=
          ((ContinuousLinearMap.fst ℂ ℂ (E × F1PhasePt)).prod
            ((ContinuousLinearMap.fst ℂ E F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt)))).prod
            ((ContinuousLinearMap.snd ℂ E F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt)))
        have hih' : AnalyticOnNhd ℂ (fun y : (ℂ × E) × F1PhasePt =>
            f4WeylInteract (fun τ => B τ y.1.2) (fun τ => Φ τ y.1.2) (fun τ => Ψ τ y.1.2)
              (P y.1.2) y.1.1 (r + 1 - Δ) y.2.1 y.2.2) ((D_t ×ˢ Ω_μ) ×ˢ U_src) :=
          fun y hy => (ih (r + 1 - Δ) hlt (sw y) ⟨hy.1.1, hy.1.2, hy.2⟩).comp (sw.analyticAt y)
        have hd := (s4JointIterYP_analyticOnNhd ![a0, a1, a - a0 - a1] ![b0, b1, j - a - b0 - b1]
          (hDt.1.prod hΩ) hUsrc hih' (sw' x) ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩).comp (sw'.analyticAt x)
        exact hc.mul hd
      have hPrim := (s4StarPrimitive_analytic hStar hOsg hDt hΩ hUsrc hF).1
      intro x hx
      have hana_sum : AnalyticAt ℂ (fun y : ℂ × E × F1PhasePt =>
          P y.2.1 (r + 1) y.2.2.1 y.2.2.2 +
            ∫ s in (0 : ℝ)..1, y.1 * ∑ Δ ∈ Finset.Icc 1 (r + 1), ∑ j ∈ Finset.range (Δ + 2),
              s4StepJ (B ((s : ℂ) * y.1) y.2.1) (Φ ((s : ℂ) * y.1) y.2.1) (Ψ ((s : ℂ) * y.1) y.2.1) Δ j
                (fun z => f4WeylInteract (fun τ => B τ y.2.1) (fun τ => Φ τ y.2.1) (fun τ => Ψ τ y.2.1)
                  (P y.2.1) ((s : ℂ) * y.1) (r + 1 - Δ) z.1 z.2) y.2.2) x :=
        ((hP (r + 1) x.2 ⟨hx.2.1, hx.2.2⟩).comp ((ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt)).analyticAt x)).add
          (hPrim x hx)
      refine hana_sum.congr (Filter.eventually_of_mem ((hDt.1.prod (hΩ.prod hUsrc)).mem_nhds hx) fun y hy => ?_)
      symm
      unfold f4WeylInteract
      conv_lhs => unfold f4WeylInteractPrefix
      dsimp only
      rw [ite_eq_right (by omega : ¬ (r + 1 ≤ r)), ite_eq_left rfl]
      apply congrArg (fun w : ℂ => P y.2.1 (r + 1) y.2.2.1 y.2.2.2 + w)
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hst : (s : ℂ) * y.1 ∈ D_t := hDt.2.2 y.1 hy.1 s hs
      apply congrArg (fun w : ℂ => y.1 * w)
      refine Finset.sum_congr rfl fun Δ hΔ => ?_
      have hΔ1 : 1 ≤ Δ := (Finset.mem_Icc.mp hΔ).1
      have hle : r + 1 - Δ ≤ r := by omega
      have hEqf : f1Piece (f4WeylInteractPrefix (fun τ => B τ y.2.1) (fun τ => Φ τ y.2.1) (fun τ => Ψ τ y.2.1)
            (P y.2.1) r ((s : ℂ) * y.1)) (r + 1 - Δ) =
          fun z => f4WeylInteract (fun τ => B τ y.2.1) (fun τ => Φ τ y.2.1) (fun τ => Ψ τ y.2.1)
            (P y.2.1) ((s : ℂ) * y.1) (r + 1 - Δ) z.1 z.2 := by
        ext z; exact s4WeylInteractPrefix_stab _ _ _ _ r (r + 1 - Δ) hle _ z.1 z.2
      rw [hEqf]
      have hfAna : AnalyticOnNhd ℂ (fun z => f4WeylInteract (fun τ => B τ y.2.1) (fun τ => Φ τ y.2.1)
          (fun τ => Ψ τ y.2.1) (P y.2.1) ((s : ℂ) * y.1) (r + 1 - Δ) z.1 z.2) U_src := fun z hz =>
        (ih (r + 1 - Δ) (by omega) ((s : ℂ) * y.1, y.2.1, z) ⟨hst, hy.2.1, hz⟩).comp
          (f := fun u : F1PhasePt => ((s : ℂ) * y.1, y.2.1, u))
          (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
      -- Use `s4Clause3d`'s expansion (first conjunct):
      have hExp := (s4Clause3d E D_t ∅ 0 Ω_μ ∅ U_src U_tgt U_big ∅ ∅ H Φ Ψ B 1 1 1 0 0 1 hFlow
        ⟨le_rfl, Set.empty_subset _, by simp, by simp, Set.empty_subset _, one_pos, one_pos, one_pos, le_rfl,
          by intro z ⟨q, hq, _⟩; exact hq.elim, by intro z ⟨q, hq, _⟩; exact hq.elim,
          by intro z ⟨q, hq, _⟩; exact hq.elim, by intro _ ht; exact ht.elim⟩
        hBpt ⟨le_rfl, one_pos, fun x hx => hx.1.elim⟩).1
        ((s : ℂ) * y.1) hst y.2.1 hy.2.1 Δ _ hfAna y.2.2 hy.2.2
      exact hExp

/-- Expansion of `f4WeylInteract` into time-ordered flow sequences `s4FlowSeqs`. -/
private theorem s4WeylInteract_eq_iterSum
    (hStar : T_holo_star_primitive) (hOsg : T_holo_osgood)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {D_t : Set ℂ} {Ω_μ : Set E} {U_src U_tgt U_big : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    {B : ℂ → E → F1DropSym} {P : E → F1DropSym}
    (hFlow : f4IsClassicalTubeFlow D_t Ω_μ U_src U_tgt U_big H Φ Ψ)
    (hB : ∀ l : ℕ, AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt => B x.1 x.2.1 l x.2.2.1 x.2.2.2) (D_t ×ˢ Ω_μ ×ˢ U_big))
    (hP : ∀ r : ℕ, AnalyticOnNhd ℂ (fun x : E × F1PhasePt => P x.1 r x.2.1 x.2.2) (Ω_μ ×ˢ U_src))
    {μ : E} (hμ : μ ∈ Ω_μ) :
    ∀ (r : ℕ), ∀ t ∈ D_t, ∀ z ∈ U_src,
      f4WeylInteract (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) (P μ) t r z.1 z.2 =
        ∑ d ∈ Finset.range (r + 1), ∑ n ∈ Finset.range (d + 1),
          s4FlowIterSum (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) (P μ) (r - d) n d t z := by
  have ⟨hDt, hΩ, hUsrc, _, _, _, hUbig, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hFlow
  let Bμ := fun τ => B τ μ
  let Φμ := fun τ => Φ τ μ
  let Ψμ := fun τ => Ψ τ μ
  have hBpt : ∀ t ∈ D_t, ∀ μ' ∈ Ω_μ, ∀ l : ℕ, AnalyticOnNhd ℂ (f1Piece (B t μ') l) U_big := fun t ht μ' hμ' l q hq =>
    (hB l (t, μ', q) ⟨ht, hμ', hq⟩).comp (f := fun u : F1PhasePt => (t, μ', u))
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
  have hExpOp : ∀ t ∈ D_t, ∀ Δ : ℕ, ∀ f : F1PhasePt → ℂ, AnalyticOnNhd ℂ f U_src → ∀ z ∈ U_src,
      f4ConjDropOp (Bμ t) (Φμ t) (Ψμ t) Δ f z = ∑ j ∈ Finset.range (Δ + 2), s4StepJ (Bμ t) (Φμ t) (Ψμ t) Δ j f z := by
    intro t ht Δ f hf z hz
    exact (s4Clause3d E D_t ∅ 0 Ω_μ ∅ U_src U_tgt U_big ∅ ∅ H Φ Ψ B 1 1 1 0 0 1 hFlow
      ⟨le_rfl, Set.empty_subset _, by simp, by simp, Set.empty_subset _, one_pos, one_pos, one_pos, le_rfl,
        by intro w ⟨q, hq, _⟩; exact hq.elim, by intro w ⟨q, hq, _⟩; exact hq.elim,
        by intro w ⟨q, hq, _⟩; exact hq.elim, by intro _ ht'; exact ht'.elim⟩
      hBpt ⟨le_rfl, one_pos, fun x hx => hx.1.elim⟩).1 t ht μ hμ Δ f hf z hz
  have hStepJ_list_sum : ∀ {β : Type} (Ms : List β) (t : ℂ) (Δ j : ℕ) (F : β → F1PhasePt → ℂ),
      (∀ b ∈ Ms, AnalyticOnNhd ℂ (F b) U_src) → ∀ z ∈ U_src,
      s4StepJ (Bμ t) (Φμ t) (Ψμ t) Δ j (fun w => (Ms.map fun b => F b w).sum) z =
        (Ms.map fun b => s4StepJ (Bμ t) (Φμ t) (Ψμ t) Δ j (F b) z).sum := by
    intro β Ms t Δ j F hF z hz
    induction Ms with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      unfold s4StepJ f4MultiSum6 f1MultiSum
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
      dsimp only
      rw [s4IterYP_zero _ _ hUsrc z hz, mul_zero]
    | cons a tl ihM =>
      have hFa : AnalyticOnNhd ℂ (F a) U_src := hF a (by simp)
      have hFtl : AnalyticOnNhd ℂ (fun w => (tl.map fun b => F b w).sum) U_src := by
        intro w hw
        have haux : ∀ (Ns : List β), (∀ b ∈ Ns, AnalyticOnNhd ℂ (F b) U_src) →
            AnalyticAt ℂ (fun u => (Ns.map fun b => F b u).sum) w := by
          intro Ns hNs; induction Ns with
          | nil => exact (show AnalyticAt ℂ (fun _ => (0 : ℂ)) w from analyticAt_const)
          | cons c cs ihc =>
            have heq : (fun u => ((c :: cs).map fun b => F b u).sum) =
                fun u => F c u + (cs.map fun b => F b u).sum := funext fun _ => by simp
            rw [heq]; exact (hNs c (by simp) w hw).add (ihc fun b hb => hNs b (by simp [hb]))
        exact haux tl (fun b hb => hF b (by simp [hb]))
      have hEq : (fun w => ((a :: tl).map fun b => F b w).sum) =
          fun w => F a w + (tl.map fun b => F b w).sum := funext fun _ => by simp
      rw [hEq]
      simp only [List.map_cons, List.sum_cons]
      rw [← ihM (fun b hb => hF b (by simp [hb]))]
      unfold s4StepJ f4MultiSum6 f1MultiSum
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
      dsimp only
      rw [s4IterYP_add _ _ hUsrc hFa hFtl z hz, mul_add]
  have hStepJ_finset_sum : ∀ {β : Type} (s : Finset β) (t : ℂ) (Δ j : ℕ) (F : β → F1PhasePt → ℂ),
      (∀ b ∈ s, AnalyticOnNhd ℂ (F b) U_src) → ∀ z ∈ U_src,
      s4StepJ (Bμ t) (Φμ t) (Ψμ t) Δ j (fun w => ∑ b ∈ s, F b w) z =
        ∑ b ∈ s, s4StepJ (Bμ t) (Φμ t) (Ψμ t) Δ j (F b) z := by
    intro β s t Δ j F hF z hz
    unfold s4StepJ f4MultiSum6 f1MultiSum
    have h1 : ∀ a ∈ Finset.range (j + 1), ∀ a0 ∈ Finset.range (a + 1), ∀ a1 ∈ Finset.range (a + 1 - a0),
        ∀ b0 ∈ Finset.range (j - a + 1), ∀ b1 ∈ Finset.range (j - a + 1 - b0),
          f4ConjDiffCoeff (Bμ t) (Φμ t) (Ψμ t) Δ ![a0, a1, a - a0 - a1] ![b0, b1, j - a - b0 - b1] z *
            f4IterYP ![a0, a1, a - a0 - a1] ![b0, b1, j - a - b0 - b1] (fun w => ∑ b ∈ s, F b w) z =
          ∑ b ∈ s, f4ConjDiffCoeff (Bμ t) (Φμ t) (Ψμ t) Δ ![a0, a1, a - a0 - a1] ![b0, b1, j - a - b0 - b1] z *
            f4IterYP ![a0, a1, a - a0 - a1] ![b0, b1, j - a - b0 - b1] (F b) z := by
      intro _ _ _ _ _ _ _ _ _ _
      rw [s4IterYP_finset_sum s _ _ hUsrc F hF z hz, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun a0 ha0 => Finset.sum_congr rfl fun a1 ha1 =>
      Finset.sum_congr rfl fun b0 hb0 => Finset.sum_congr rfl fun b1 hb1 => h1 a ha a0 ha0 a1 ha1 b0 hb0 b1 hb1]
    simp_rw [Finset.sum_comm (t := s)]
  have hSeqAna : ∀ (r0 : ℕ) (L : List (ℕ × ℕ)) (t : ℂ), t ∈ D_t →
      AnalyticOnNhd ℂ (s4ApplyFlowSeq Bμ Φμ Ψμ (P μ) r0 L t) U_src := fun r0 L t ht z hz =>
    (s4ApplyFlowSeq_joint_analytic hStar hOsg hFlow hB hP r0 L (t, μ, z) ⟨ht, hμ, hz⟩).comp
      (f := fun u : F1PhasePt => (t, μ, u))
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
  have hInt_list_sum : ∀ {β : Type} (Ms : List β) (F : β → ℝ → ℂ),
      (∀ b ∈ Ms, IntervalIntegrable (F b) MeasureTheory.volume 0 1) →
      (∫ s in (0 : ℝ)..1, (Ms.map fun b => F b s).sum) = (Ms.map fun b => ∫ s in (0 : ℝ)..1, F b s).sum := by
    intro β Ms F hF
    induction Ms with
    | nil => simp
    | cons a tl ihM =>
      have hEq : (fun s => ((a :: tl).map fun b => F b s).sum) =
          fun s => F a s + (tl.map fun b => F b s).sum := funext fun _ => by simp
      have htl_int : IntervalIntegrable (fun s => (tl.map fun b => F b s).sum) MeasureTheory.volume 0 1 := by
        have haux : ∀ (Ns : List β), (∀ b ∈ Ns, IntervalIntegrable (F b) MeasureTheory.volume 0 1) →
            IntervalIntegrable (fun s => (Ns.map fun b => F b s).sum) MeasureTheory.volume 0 1 := by
          intro Ns hNs; induction Ns with
          | nil => exact IntervalIntegrable.zero
          | cons c cs ihc =>
            have heq : (fun s => ((c :: cs).map fun b => F b s).sum) =
                fun s => F c s + (cs.map fun b => F b s).sum := funext fun _ => by simp
            rw [heq]; exact (hNs c (by simp)).add (ihc fun b hb => hNs b (by simp [hb]))
        exact haux tl (fun b hb => hF b (by simp [hb]))
      rw [hEq, intervalIntegral.integral_add (hF a (by simp)) htl_int, ihM (fun b hb => hF b (by simp [hb]))]
      simp
  have hCont_step_on : ∀ (r0 : ℕ) (L : List (ℕ × ℕ)) (Δ j : ℕ) (t : ℂ) (z : F1PhasePt),
      t ∈ D_t → z ∈ U_src →
      ContinuousOn (fun s : ℝ =>
        t * s4StepJ (Bμ ((s : ℂ) * t)) (Φμ ((s : ℂ) * t)) (Ψμ ((s : ℂ) * t)) Δ j
          (s4ApplyFlowSeq Bμ Φμ Ψμ (P μ) r0 L ((s : ℂ) * t)) z) (Set.uIcc (0 : ℝ) 1) := by
    intro r0 L Δ j t z ht hz s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hst : (s : ℂ) * t ∈ D_t := hDt.2.2 t ht s hs
    have hmap : ContinuousAt (fun σ : ℝ => ((σ : ℂ) * t, μ, z)) s :=
      ((Complex.continuous_ofReal.continuousAt.mul continuousAt_const).prodMk continuousAt_const)
    have hS : AnalyticAt ℂ (fun x : ℂ × E × F1PhasePt =>
        s4StepJ (B x.1 x.2.1) (Φ x.1 x.2.1) (Ψ x.1 x.2.1) Δ j
          (s4ApplyFlowSeq (fun τ => B τ x.2.1) (fun τ => Φ τ x.2.1) (fun τ => Ψ τ x.2.1) (P x.2.1) r0 L x.1)
          x.2.2) ((s : ℂ) * t, μ, z) := by
      unfold s4StepJ f4MultiSum6 f1MultiSum
      refine Finset.analyticAt_fun_sum _ fun a _ => Finset.analyticAt_fun_sum _ fun a0 _ =>
        Finset.analyticAt_fun_sum _ fun a1 _ => Finset.analyticAt_fun_sum _ fun b0 _ =>
          Finset.analyticAt_fun_sum _ fun b1 _ => ?_
      have hc := s4ConjDiffCoeff_joint_analytic hFlow hB Δ ![a0, a1, a - a0 - a1] ![b0, b1, j - a - b0 - b1]
        ((s : ℂ) * t, μ, z) ⟨hst, hμ, hz⟩
      let sw : (ℂ × E) × F1PhasePt →L[ℂ] ℂ × E × F1PhasePt :=
        ((ContinuousLinearMap.fst ℂ ℂ E).comp (ContinuousLinearMap.fst ℂ (ℂ × E) F1PhasePt)).prod
          (((ContinuousLinearMap.snd ℂ ℂ E).comp (ContinuousLinearMap.fst ℂ (ℂ × E) F1PhasePt)).prod
            (ContinuousLinearMap.snd ℂ (ℂ × E) F1PhasePt))
      let sw' : ℂ × E × F1PhasePt →L[ℂ] (ℂ × E) × F1PhasePt :=
        ((ContinuousLinearMap.fst ℂ ℂ (E × F1PhasePt)).prod
          ((ContinuousLinearMap.fst ℂ E F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt)))).prod
          ((ContinuousLinearMap.snd ℂ E F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt)))
      have hih' : AnalyticOnNhd ℂ (fun y : (ℂ × E) × F1PhasePt =>
          s4ApplyFlowSeq (fun τ => B τ y.1.2) (fun τ => Φ τ y.1.2) (fun τ => Ψ τ y.1.2) (P y.1.2) r0 L y.1.1 y.2)
          ((D_t ×ˢ Ω_μ) ×ˢ U_src) := fun y hy =>
        (s4ApplyFlowSeq_joint_analytic hStar hOsg hFlow hB hP r0 L (sw y) ⟨hy.1.1, hy.1.2, hy.2⟩).comp (sw.analyticAt y)
      have hd := (s4JointIterYP_analyticOnNhd ![a0, a1, a - a0 - a1] ![b0, b1, j - a - b0 - b1]
        (hDt.1.prod hΩ) hUsrc hih' (sw' ((s : ℂ) * t, μ, z)) ⟨⟨hst, hμ⟩, hz⟩).comp (sw'.analyticAt _)
      exact hc.mul hd
    exact (continuousAt_const.mul
      (ContinuousAt.comp (g := fun x : ℂ × E × F1PhasePt =>
        s4StepJ (B x.1 x.2.1) (Φ x.1 x.2.1) (Ψ x.1 x.2.1) Δ j
          (s4ApplyFlowSeq (fun τ => B τ x.2.1) (fun τ => Φ τ x.2.1) (fun τ => Ψ τ x.2.1) (P x.2.1) r0 L x.1)
          x.2.2)
        (f := fun σ : ℝ => ((σ : ℂ) * t, μ, z)) hS.continuousAt hmap)).continuousWithinAt
  have hCont_step : ∀ (r0 : ℕ) (L : List (ℕ × ℕ)) (Δ j : ℕ) (t : ℂ) (z : F1PhasePt),
      t ∈ D_t → z ∈ U_src →
      IntervalIntegrable (fun s : ℝ =>
        t * s4StepJ (Bμ ((s : ℂ) * t)) (Φμ ((s : ℂ) * t)) (Ψμ ((s : ℂ) * t)) Δ j
          (s4ApplyFlowSeq Bμ Φμ Ψμ (P μ) r0 L ((s : ℂ) * t)) z) MeasureTheory.volume 0 1 :=
    fun r0 L Δ j t z ht hz => (hCont_step_on r0 L Δ j t z ht hz).intervalIntegrable
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    cases r with
    | zero =>
      intro t _ z _
      simp [f4WeylInteract, f4WeylInteractPrefix, s4FlowIterSum, s4FlowSeqs, s4ApplyFlowSeq]
    | succ r =>
      intro t ht z hz
      -- Split `d = 0` (`P (r + 1) z`) from `d = d' + 1` (`1 ≤ d ≤ r + 1`), then expand `n = n' + 1`:
      rw [Finset.sum_range_succ']
      have hd0 : (∑ n ∈ Finset.range (0 + 1), s4FlowIterSum Bμ Φμ Ψμ (P μ) (r + 1 - 0) n 0 t z) =
          P μ (r + 1) z.1 z.2 := by
        simp [s4FlowIterSum, s4FlowSeqs, s4ApplyFlowSeq]
      rw [hd0, add_comm _ (P μ (r + 1) z.1 z.2)]
      unfold f4WeylInteract
      conv_lhs => unfold f4WeylInteractPrefix
      dsimp only
      rw [ite_eq_right (by omega : ¬ (r + 1 ≤ r)), ite_eq_left rfl]
      apply congrArg (fun w => P μ (r + 1) z.1 z.2 + w)
      -- Rewrite the RHS sum over `(d', n)` into the integral on the LHS:
      have hRHS_eq : (∑ d' ∈ Finset.range (r + 1), ∑ n ∈ Finset.range (d' + 1 + 1),
            s4FlowIterSum Bμ Φμ Ψμ (P μ) (r + 1 - (d' + 1)) n (d' + 1) t z) =
          ∫ s in (0 : ℝ)..1,
            t * ∑ Δ' ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (Δ' + 3),
              s4StepJ (Bμ ((s : ℂ) * t)) (Φμ ((s : ℂ) * t)) (Ψμ ((s : ℂ) * t)) (Δ' + 1) j
                (fun w => ∑ d2 ∈ Finset.range (r - Δ' + 1), ∑ n ∈ Finset.range (d2 + 1),
                  s4FlowIterSum Bμ Φμ Ψμ (P μ) (r - Δ' - d2) n d2 ((s : ℂ) * t) w) z := by
        have hstep_d : ∀ d' ∈ Finset.range (r + 1),
            (∑ n ∈ Finset.range (d' + 1 + 1),
              s4FlowIterSum Bμ Φμ Ψμ (P μ) (r + 1 - (d' + 1)) n (d' + 1) t z) =
            ∑ n ∈ Finset.range (d' + 1), ∑ Δ' ∈ Finset.range (d' + 1), ∑ j ∈ Finset.range (Δ' + 3),
              ∫ s in (0 : ℝ)..1, t * s4StepJ (Bμ ((s : ℂ) * t)) (Φμ ((s : ℂ) * t)) (Ψμ ((s : ℂ) * t)) (Δ' + 1) j
                (s4FlowIterSum Bμ Φμ Ψμ (P μ) (r - d') n (d' - Δ') ((s : ℂ) * t)) z := by
          intro d' _
          rw [Finset.sum_range_succ']
          have hn0 : s4FlowIterSum Bμ Φμ Ψμ (P μ) (r + 1 - (d' + 1)) 0 (d' + 1) t z = 0 := by
            simp [s4FlowIterSum, s4FlowSeqs]
          rw [hn0, add_zero]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [show r + 1 - (d' + 1) = r - d' by omega]
          unfold s4FlowIterSum
          simp only [s4FlowSeqs]
          rw [s4List_sum_flatMap_complex, s4List_sum_range_complex]
          refine Finset.sum_congr rfl fun Δ' _ => ?_
          rw [s4List_sum_flatMap_complex, s4List_sum_range_complex]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [List.map_map, show d' + 1 - (Δ' + 1) = d' - Δ' by omega]
          simp only [Function.comp_def, s4ApplyFlowSeq]
          rw [← hInt_list_sum _ _ (fun L _ => hCont_step (r - d') L (Δ' + 1) j t z ht hz)]
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [Set.uIcc_of_le zero_le_one] at hs
          have hst : (s : ℂ) * t ∈ D_t := hDt.2.2 t ht s hs
          have hmul_list : ∀ (Ms : List (List (ℕ × ℕ))) (g : List (ℕ × ℕ) → ℂ),
              (Ms.map fun L => t * g L).sum = t * (Ms.map g).sum := by
            intro Ms g; induction Ms with
            | nil => simp
            | cons a tl iht => simp [iht, mul_add]
          rw [hmul_list]
          congr 1
          exact (hStepJ_list_sum _ ((s : ℂ) * t) (Δ' + 1) j _ (fun L _ => hSeqAna (r - d') L _ hst) z hz).symm
        rw [Finset.sum_congr rfl hstep_d]
        -- Reindex `(d', n, Δ', j)` -> `(Δ', j, d2 = d' - Δ', n)`:
        have hreidx : (∑ d' ∈ Finset.range (r + 1), ∑ n ∈ Finset.range (d' + 1),
              ∑ Δ' ∈ Finset.range (d' + 1), ∑ j ∈ Finset.range (Δ' + 3),
                ∫ s in (0 : ℝ)..1, t * s4StepJ (Bμ ((s : ℂ) * t)) (Φμ ((s : ℂ) * t)) (Ψμ ((s : ℂ) * t)) (Δ' + 1) j
                  (s4FlowIterSum Bμ Φμ Ψμ (P μ) (r - d') n (d' - Δ') ((s : ℂ) * t)) z) =
            ∑ Δ' ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (Δ' + 3),
              ∑ d2 ∈ Finset.range (r - Δ' + 1), ∑ n ∈ Finset.range (d2 + 1),
                ∫ s in (0 : ℝ)..1, t * s4StepJ (Bμ ((s : ℂ) * t)) (Φμ ((s : ℂ) * t)) (Ψμ ((s : ℂ) * t)) (Δ' + 1) j
                  (s4FlowIterSum Bμ Φμ Ψμ (P μ) (r - Δ' - d2) n d2 ((s : ℂ) * t)) z := by
          -- First shrink `n ∈ range (d' + 1)` to `n ∈ range (d' - Δ' + 1)` (since `s4FlowSeqs n (d' - Δ') = []` when `n > d' - Δ'`):
          have hshrink : ∀ d' ∈ Finset.range (r + 1),
              (∑ n ∈ Finset.range (d' + 1), ∑ Δ' ∈ Finset.range (d' + 1), ∑ j ∈ Finset.range (Δ' + 3),
                ∫ s in (0 : ℝ)..1, t * s4StepJ (Bμ ((s : ℂ) * t)) (Φμ ((s : ℂ) * t)) (Ψμ ((s : ℂ) * t)) (Δ' + 1) j
                  (s4FlowIterSum Bμ Φμ Ψμ (P μ) (r - d') n (d' - Δ') ((s : ℂ) * t)) z) =
              ∑ Δ' ∈ Finset.range (d' + 1), ∑ n ∈ Finset.range (d' - Δ' + 1), ∑ j ∈ Finset.range (Δ' + 3),
                ∫ s in (0 : ℝ)..1, t * s4StepJ (Bμ ((s : ℂ) * t)) (Φμ ((s : ℂ) * t)) (Ψμ ((s : ℂ) * t)) (Δ' + 1) j
                  (s4FlowIterSum Bμ Φμ Ψμ (P μ) (r - d') n (d' - Δ') ((s : ℂ) * t)) z := by
            intro d' _
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun Δ' _ => ?_
            symm
            refine Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hnot => ?_
            have hlt : d' - Δ' < n := by simp only [Finset.mem_range] at hnot; omega
            refine Finset.sum_eq_zero fun j _ => ?_
            have h0 : ∀ s : ℝ, s ∈ Set.uIcc (0 : ℝ) 1 →
                t * s4StepJ (Bμ ((s : ℂ) * t)) (Φμ ((s : ℂ) * t)) (Ψμ ((s : ℂ) * t)) (Δ' + 1) j
                  (s4FlowIterSum Bμ Φμ Ψμ (P μ) (r - d') n (d' - Δ') ((s : ℂ) * t)) z = 0 := by
              intro s _
              have hf0 : s4FlowIterSum Bμ Φμ Ψμ (P μ) (r - d') n (d' - Δ') ((s : ℂ) * t) = fun _ => 0 := by
                ext w; unfold s4FlowIterSum; rw [s4FlowSeqs_zero_of_lt hlt]; rfl
              rw [hf0]
              have hs0 : s4StepJ (Bμ ((s : ℂ) * t)) (Φμ ((s : ℂ) * t)) (Ψμ ((s : ℂ) * t)) (Δ' + 1) j (fun _ => 0) z = 0 := by
                unfold s4StepJ f4MultiSum6 f1MultiSum
                refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                  Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
                dsimp only; rw [s4IterYP_zero _ _ hUsrc z hz, mul_zero]
              rw [hs0, mul_zero]
            rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
          rw [Finset.sum_congr rfl hshrink]
          rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma',
              Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
          refine Finset.sum_bij (fun u _ => ⟨⟨⟨u.1.1.2, u.2⟩, u.1.1.1 - u.1.1.2⟩, u.1.2⟩)
            (fun u hu => by simp only [Finset.mem_sigma, Finset.mem_range] at hu ⊢; omega)
            (fun u1 hu1 u2 hu2 h => by
              rcases u1 with ⟨⟨⟨d1, Δ1⟩, n1⟩, j1⟩; rcases u2 with ⟨⟨⟨d2', Δ2⟩, n2⟩, j2⟩
              simp only [Finset.mem_sigma, Finset.mem_range] at hu1 hu2
              simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
              rcases h with ⟨⟨⟨rfl, rfl⟩, hd⟩, rfl⟩
              have : d1 = d2' := by omega
              subst this; rfl)
            (fun v hv => by
              rcases v with ⟨⟨⟨Δ', j⟩, d2⟩, n⟩
              simp only [Finset.mem_sigma, Finset.mem_range] at hv
              refine ⟨⟨⟨⟨Δ' + d2, Δ'⟩, n⟩, j⟩, ?_, ?_⟩
              · simp only [Finset.mem_sigma, Finset.mem_range]; omega
              · simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true, true_and]; omega)
            (fun u hu => by
              simp only [Finset.mem_sigma, Finset.mem_range] at hu
              rw [show r - u.1.1.2 - (u.1.1.1 - u.1.1.2) = r - u.1.1.1 by omega])
        rw [hreidx]
        have hIterInt : ∀ (r0 n d2 Δ' j : ℕ), IntervalIntegrable (fun s : ℝ =>
            t * s4StepJ (Bμ ((s : ℂ) * t)) (Φμ ((s : ℂ) * t)) (Ψμ ((s : ℂ) * t)) (Δ' + 1) j
              (s4FlowIterSum Bμ Φμ Ψμ (P μ) r0 n d2 ((s : ℂ) * t)) z) MeasureTheory.volume 0 1 := by
          intro r0 n d2 Δ' j
          have hContList : ∀ (Ms : List (List (ℕ × ℕ))), ContinuousOn (fun s : ℝ =>
              (Ms.map fun L => t * s4StepJ (Bμ ((s : ℂ) * t)) (Φμ ((s : ℂ) * t)) (Ψμ ((s : ℂ) * t)) (Δ' + 1) j
                (s4ApplyFlowSeq Bμ Φμ Ψμ (P μ) r0 L ((s : ℂ) * t)) z).sum) (Set.uIcc (0 : ℝ) 1) := by
            intro Ms; induction Ms with
            | nil => simp; exact continuousOn_const
            | cons a tl iht =>
              have heq : (fun s : ℝ => ((a :: tl).map fun L =>
                    t * s4StepJ (Bμ ((s : ℂ) * t)) (Φμ ((s : ℂ) * t)) (Ψμ ((s : ℂ) * t)) (Δ' + 1) j
                      (s4ApplyFlowSeq Bμ Φμ Ψμ (P μ) r0 L ((s : ℂ) * t)) z).sum) =
                  fun s : ℝ => t * s4StepJ (Bμ ((s : ℂ) * t)) (Φμ ((s : ℂ) * t)) (Ψμ ((s : ℂ) * t)) (Δ' + 1) j
                      (s4ApplyFlowSeq Bμ Φμ Ψμ (P μ) r0 a ((s : ℂ) * t)) z +
                    (tl.map fun L => t * s4StepJ (Bμ ((s : ℂ) * t)) (Φμ ((s : ℂ) * t)) (Ψμ ((s : ℂ) * t)) (Δ' + 1) j
                      (s4ApplyFlowSeq Bμ Φμ Ψμ (P μ) r0 L ((s : ℂ) * t)) z).sum := funext fun _ => by simp only [List.map_cons, List.sum_cons]
              rw [heq]; exact (hCont_step_on r0 a (Δ' + 1) j t z ht hz).add iht
          refine ((hContList (s4FlowSeqs n d2)).congr fun s hs => ?_).intervalIntegrable
          rw [Set.uIcc_of_le zero_le_one] at hs
          have hst : (s : ℂ) * t ∈ D_t := hDt.2.2 t ht s hs
          have hmul_list : ∀ (Ms : List (List (ℕ × ℕ))) (g : List (ℕ × ℕ) → ℂ),
              (Ms.map fun L => t * g L).sum = t * (Ms.map g).sum := by
            intro Ms g; induction Ms with
            | nil => simp
            | cons a tl iht => simp [iht, mul_add]
          rw [hmul_list]; congr 1
          exact hStepJ_list_sum (s4FlowSeqs n d2) ((s : ℂ) * t) (Δ' + 1) j _
            (fun L _ => hSeqAna r0 L _ hst) z hz
        have hAnaIter : ∀ (r0 n d2 : ℕ) (τ : ℂ), τ ∈ D_t →
            AnalyticOnNhd ℂ (s4FlowIterSum Bμ Φμ Ψμ (P μ) r0 n d2 τ) U_src := fun r0 n d2 τ hτ w hw => by
          unfold s4FlowIterSum
          have haux : ∀ (Ms : List (List (ℕ × ℕ))),
              AnalyticAt ℂ (fun u => (Ms.map fun L => s4ApplyFlowSeq Bμ Φμ Ψμ (P μ) r0 L τ u).sum) w := by
            intro Ms; induction Ms with
            | nil => exact (show AnalyticAt ℂ (fun _ => (0 : ℂ)) w from analyticAt_const)
            | cons a tl iht =>
              have heq : (fun u => ((a :: tl).map fun L => s4ApplyFlowSeq Bμ Φμ Ψμ (P μ) r0 L τ u).sum) =
                  fun u => s4ApplyFlowSeq Bμ Φμ Ψμ (P μ) r0 a τ u +
                    (tl.map fun L => s4ApplyFlowSeq Bμ Φμ Ψμ (P μ) r0 L τ u).sum := funext fun _ => by simp
              rw [heq]; exact (hSeqAna r0 a τ hτ w hw).add iht
          exact haux (s4FlowSeqs n d2)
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
        -- Pull all 4 finite sums inside `∫ s in (0 : ℝ)..1`:
        have hpull_n : ∀ Δ' j d2,
            (∑ n ∈ Finset.range (d2 + 1),
              ∫ s in (0 : ℝ)..1, t * s4StepJ (Bμ ((s : ℂ) * t)) (Φμ ((s : ℂ) * t)) (Ψμ ((s : ℂ) * t)) (Δ' + 1) j
                (s4FlowIterSum Bμ Φμ Ψμ (P μ) (r - Δ' - d2) n d2 ((s : ℂ) * t)) z) =
            ∫ s in (0 : ℝ)..1, ∑ n ∈ Finset.range (d2 + 1),
              t * s4StepJ (Bμ ((s : ℂ) * t)) (Φμ ((s : ℂ) * t)) (Ψμ ((s : ℂ) * t)) (Δ' + 1) j
                (s4FlowIterSum Bμ Φμ Ψμ (P μ) (r - Δ' - d2) n d2 ((s : ℂ) * t)) z := fun Δ' j d2 =>
          (intervalIntegral.integral_finsetSum fun n _ => hIterInt (r - Δ' - d2) n d2 Δ' j).symm
        have hpull_d2 : ∀ Δ' j,
            (∑ d2 ∈ Finset.range (r - Δ' + 1), ∑ n ∈ Finset.range (d2 + 1),
              ∫ s in (0 : ℝ)..1, t * s4StepJ (Bμ ((s : ℂ) * t)) (Φμ ((s : ℂ) * t)) (Ψμ ((s : ℂ) * t)) (Δ' + 1) j
                (s4FlowIterSum Bμ Φμ Ψμ (P μ) (r - Δ' - d2) n d2 ((s : ℂ) * t)) z) =
            ∫ s in (0 : ℝ)..1, ∑ d2 ∈ Finset.range (r - Δ' + 1), ∑ n ∈ Finset.range (d2 + 1),
              t * s4StepJ (Bμ ((s : ℂ) * t)) (Φμ ((s : ℂ) * t)) (Ψμ ((s : ℂ) * t)) (Δ' + 1) j
                (s4FlowIterSum Bμ Φμ Ψμ (P μ) (r - Δ' - d2) n d2 ((s : ℂ) * t)) z := by
          intro Δ' j
          simp_rw [hpull_n]
          exact (intervalIntegral.integral_finsetSum fun d2 _ =>
            hIntFin _ _ fun n _ => hIterInt (r - Δ' - d2) n d2 Δ' j).symm
        have hpull_j : ∀ Δ',
            (∑ j ∈ Finset.range (Δ' + 3), ∑ d2 ∈ Finset.range (r - Δ' + 1), ∑ n ∈ Finset.range (d2 + 1),
              ∫ s in (0 : ℝ)..1, t * s4StepJ (Bμ ((s : ℂ) * t)) (Φμ ((s : ℂ) * t)) (Ψμ ((s : ℂ) * t)) (Δ' + 1) j
                (s4FlowIterSum Bμ Φμ Ψμ (P μ) (r - Δ' - d2) n d2 ((s : ℂ) * t)) z) =
            ∫ s in (0 : ℝ)..1, ∑ j ∈ Finset.range (Δ' + 3), ∑ d2 ∈ Finset.range (r - Δ' + 1), ∑ n ∈ Finset.range (d2 + 1),
              t * s4StepJ (Bμ ((s : ℂ) * t)) (Φμ ((s : ℂ) * t)) (Ψμ ((s : ℂ) * t)) (Δ' + 1) j
                (s4FlowIterSum Bμ Φμ Ψμ (P μ) (r - Δ' - d2) n d2 ((s : ℂ) * t)) z := by
          intro Δ'
          simp_rw [hpull_d2]
          exact (intervalIntegral.integral_finsetSum fun j _ =>
            hIntFin _ _ fun d2 _ => hIntFin _ _ fun n _ =>
              hIterInt (r - Δ' - d2) n d2 Δ' j).symm
        simp_rw [hpull_j]
        rw [← intervalIntegral.integral_finsetSum (fun Δ' _ =>
          hIntFin _ _ fun j _ => hIntFin _ _ fun d2 _ =>
            hIntFin _ _ fun n _ => hIterInt (r - Δ' - d2) n d2 Δ' j)]
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le zero_le_one] at hs
        have hst : (s : ℂ) * t ∈ D_t := hDt.2.2 t ht s hs
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun Δ' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hpull_t : (∑ d2 ∈ Finset.range (r - Δ' + 1), ∑ n ∈ Finset.range (d2 + 1),
              t * s4StepJ (Bμ ((s : ℂ) * t)) (Φμ ((s : ℂ) * t)) (Ψμ ((s : ℂ) * t)) (Δ' + 1) j
                (s4FlowIterSum Bμ Φμ Ψμ (P μ) (r - Δ' - d2) n d2 ((s : ℂ) * t)) z) =
            t * ∑ d2 ∈ Finset.range (r - Δ' + 1), ∑ n ∈ Finset.range (d2 + 1),
              s4StepJ (Bμ ((s : ℂ) * t)) (Φμ ((s : ℂ) * t)) (Ψμ ((s : ℂ) * t)) (Δ' + 1) j
                (s4FlowIterSum Bμ Φμ Ψμ (P μ) (r - Δ' - d2) n d2 ((s : ℂ) * t)) z := by
          simp_rw [← Finset.mul_sum]
        rw [hpull_t]
        apply congrArg (fun w => t * w)
        have hinner : ∀ d2 ∈ Finset.range (r - Δ' + 1),
            (∑ n ∈ Finset.range (d2 + 1),
              s4StepJ (Bμ ((s : ℂ) * t)) (Φμ ((s : ℂ) * t)) (Ψμ ((s : ℂ) * t)) (Δ' + 1) j
                (s4FlowIterSum Bμ Φμ Ψμ (P μ) (r - Δ' - d2) n d2 ((s : ℂ) * t)) z) =
            s4StepJ (Bμ ((s : ℂ) * t)) (Φμ ((s : ℂ) * t)) (Ψμ ((s : ℂ) * t)) (Δ' + 1) j
              (fun w => ∑ n ∈ Finset.range (d2 + 1),
                s4FlowIterSum Bμ Φμ Ψμ (P μ) (r - Δ' - d2) n d2 ((s : ℂ) * t) w) z := fun d2 _ =>
          (hStepJ_finset_sum (Finset.range (d2 + 1)) ((s : ℂ) * t) (Δ' + 1) j _
            (fun n _ => hAnaIter (r - Δ' - d2) n d2 _ hst) z hz).symm
        rw [Finset.sum_congr rfl hinner]
        exact (hStepJ_finset_sum (Finset.range (r - Δ' + 1)) ((s : ℂ) * t) (Δ' + 1) j _
          (fun d2 _ w hw => Finset.analyticAt_fun_sum _ fun n _ => hAnaIter (r - Δ' - d2) n d2 _ hst w hw) z hz).symm
      rw [hRHS_eq]
      have hStepJ_congr : ∀ (τ : ℂ) (Δ j : ℕ) {f g : F1PhasePt → ℂ}, Set.EqOn f g U_src →
          ∀ w ∈ U_src, s4StepJ (Bμ τ) (Φμ τ) (Ψμ τ) Δ j f w = s4StepJ (Bμ τ) (Φμ τ) (Ψμ τ) Δ j g w := by
        intro τ Δ j f g hfg w hw
        unfold s4StepJ f4MultiSum6 f1MultiSum
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        dsimp only; rw [s4IterYP_congr _ _ hUsrc hfg hw]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hst : (s : ℂ) * t ∈ D_t := hDt.2.2 t ht s hs
      apply congrArg (fun w => t * w)
      symm
      refine Finset.sum_bij (fun Δ' _ => Δ' + 1)
        (fun Δ' hΔ' => by simp only [Finset.mem_range, Finset.mem_Icc] at hΔ' ⊢; omega)
        (fun _ _ _ _ h => by omega)
        (fun Δ hΔ => by
          simp only [Finset.mem_Icc] at hΔ
          exact ⟨Δ - 1, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun Δ' hΔ' => ?_)
      have hΔ'lt : Δ' < r + 1 := Finset.mem_range.mp hΔ'
      have hSub : r + 1 - (Δ' + 1) = r - Δ' := by omega
      have hEqOn : Set.EqOn
          (fun w => ∑ d2 ∈ Finset.range (r - Δ' + 1), ∑ n ∈ Finset.range (d2 + 1),
            s4FlowIterSum Bμ Φμ Ψμ (P μ) (r - Δ' - d2) n d2 ((s : ℂ) * t) w)
          (f1Piece (f4WeylInteractPrefix Bμ Φμ Ψμ (P μ) r ((s : ℂ) * t)) (r + 1 - (Δ' + 1))) U_src := by
        intro w hw
        dsimp only [Bμ, Φμ, Ψμ]
        rw [← ih (r - Δ') (by omega) ((s : ℂ) * t) hst w hw, hSub]
        exact (s4WeylInteractPrefix_stab Bμ Φμ Ψμ (P μ) r (r - Δ') (by omega) ((s : ℂ) * t) w.1 w.2).symm
      have hPrefAna : AnalyticOnNhd ℂ
          (f1Piece (f4WeylInteractPrefix Bμ Φμ Ψμ (P μ) r ((s : ℂ) * t)) (r + 1 - (Δ' + 1))) U_src := by
        intro w hw
        have hI := (s4WeylInteract_joint_analytic hStar hOsg hFlow hB hP (r - Δ') (((s : ℂ) * t), μ, w) ⟨hst, hμ, hw⟩).comp
          (f := fun u : F1PhasePt => (((s : ℂ) * t), μ, u))
          (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
        refine hI.congr (Filter.eventually_of_mem (hUsrc.mem_nhds hw) fun u hu => ?_)
        rw [hSub]
        exact (s4WeylInteractPrefix_stab Bμ Φμ Ψμ (P μ) r (r - Δ') (by omega) ((s : ℂ) * t) u.1 u.2).symm
      rw [hExpOp ((s : ℂ) * t) hst (Δ' + 1) _ hPrefAna z hz]
      refine Finset.sum_congr rfl fun j _ => hStepJ_congr ((s : ℂ) * t) (Δ' + 1) j hEqOn z hz

/-- Single-sequence nested 6D Cauchy + time-simplex bound with uniform step size `c > 0`. -/
private theorem s4Nested_6D_Cauchy
    (hStar : T_holo_star_primitive) (hOsg : T_holo_osgood)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {D_t S_t : Set ℂ} {T : ℝ} {Ω_μ S : Set E}
    {U_src U_tgt U_big K_src K_big : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    {B : ℂ → E → F1DropSym} {P : E → F1DropSym}
    {δ ρ rB M_Φ M_B A_B M_P A_P : ℝ}
    (hFlow : f4IsClassicalTubeFlow D_t Ω_μ U_src U_tgt U_big H Φ Ψ)
    (hBuf : f4HasTubeBuffers D_t S_t T Ω_μ S U_src U_big K_src K_big Φ Ψ δ ρ rB M_Φ)
    (hB : ∀ l : ℕ, AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt => B x.1 x.2.1 l x.2.2.1 x.2.2.2) (D_t ×ˢ Ω_μ ×ˢ U_big))
    (hP : ∀ r : ℕ, AnalyticOnNhd ℂ (fun x : E × F1PhasePt => P x.1 r x.2.1 x.2.2) (Ω_μ ×ˢ U_src))
    (hBGev : f1DropHasUniformGevrey (S_t ×ˢ S) (f4Thicken K_big rB rB) (fun x : ℂ × E => B x.1 x.2) M_B A_B)
    (hPGev : f1DropHasUniformGevrey S (f4Thicken K_src δ δ) P M_P A_P)
    {μ : E} (hμ : μ ∈ S)
    (r0 : ℕ) (c : ℝ) (hc : 0 < c) :
    let C_1 : ℝ := max 1 (A_B + 72 * max 1 (6 * M_Φ) / (rB * ρ))
    ∀ (L : List (ℕ × ℕ)), (∀ p ∈ L, 1 ≤ p.1 ∧ p.2 ≤ p.1 + 1) →
      ∀ (ρ1 : ℝ), 0 ≤ ρ1 → ρ1 + c * ((L.map Prod.snd).sum : ℝ) ≤ δ →
      ∀ t ∈ S_t, ∀ z ∈ f4Thicken K_src ρ1 ρ1,
        ‖s4ApplyFlowSeq (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) (P μ) r0 L t z‖ ≤
          M_P * A_P ^ r0 * (r0.factorial : ℝ) *
            M_B ^ L.length * C_1 ^ (s4FlowSeqDrop L + L.length) *
            (((L.map fun p => (p.1 + 1 - p.2).factorial).prod : ℕ) : ℝ) *
            (‖t‖ ^ L.length / (L.length.factorial : ℝ)) *
            (1 / c) ^ (L.map Prod.snd).sum := by
  intro C_1
  have ⟨hDt, hΩ, hUsrc, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hFlow
  have hμΩ : μ ∈ Ω_μ := hBuf.2.2.2.2.1 hμ
  have hBpt : ∀ t ∈ D_t, ∀ μ' ∈ Ω_μ, ∀ l : ℕ, AnalyticOnNhd ℂ (f1Piece (B t μ') l) U_big := fun t ht μ' hμ' l q hq =>
    (hB l (t, μ', q) ⟨ht, hμ', hq⟩).comp (f := fun u : F1PhasePt => (t, μ', u))
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
  have h3d := (s4Clause3d E D_t S_t T Ω_μ S U_src U_tgt U_big K_src K_big H Φ Ψ B δ ρ rB M_Φ M_B A_B
    hFlow hBuf hBpt hBGev).2
  have hMB0 : 0 ≤ M_B := hBGev.1
  have hMP0 : 0 ≤ M_P := hPGev.1
  have hAP0 : 0 ≤ A_P := hPGev.2.1.le
  have hC1_ge1 : (1 : ℝ) ≤ C_1 := le_max_left 1 _
  have hC1_pos : 0 < C_1 := lt_of_lt_of_le zero_lt_one hC1_ge1
  have hThicken_mono : ∀ {a b : ℝ}, a ≤ b → f4Thicken K_src a a ⊆ f4Thicken K_src b b := by
    intro a b hab w ⟨q, hq, hw1, hw2⟩
    exact ⟨q, hq, Metric.closedBall_subset_closedBall hab hw1, Metric.closedBall_subset_closedBall hab hw2⟩
  intro L
  induction L with
  | nil =>
    intro _ ρ1 _ hρ1 t _ z hz
    simp only [List.map_nil, List.sum_nil, Nat.cast_zero, mul_zero, add_zero] at hρ1
    simp only [s4ApplyFlowSeq, s4FlowSeqDrop, List.length_nil, List.map_nil, List.sum_nil,
      List.prod_nil, Nat.cast_one, Nat.factorial_zero, pow_zero, div_one, mul_one]
    have hP0 := (hPGev.2.2 μ hμ).2.2 r0 z (hThicken_mono hρ1 hz)
    simpa [f1Piece] using hP0
  | cons p tl ih =>
    rcases p with ⟨Δ, j⟩
    intro hprops ρ1 hρ1_nonneg hρ1_le t ht z hz
    have hp_prop : 1 ≤ Δ ∧ j ≤ Δ + 1 := hprops (Δ, j) (by simp)
    have htl_props : ∀ q ∈ tl, 1 ≤ q.1 ∧ q.2 ≤ q.1 + 1 := fun q hq => hprops q (by simp [hq])
    have hρ_mid_nonneg : 0 ≤ ρ1 + c * (j : ℝ) := by positivity
    have hρ_mid_le : (ρ1 + c * (j : ℝ)) + c * ((tl.map Prod.snd).sum : ℝ) ≤ δ := by
      simp only [List.map_cons, List.sum_cons, Nat.cast_add] at hρ1_le
      linarith
    have hρ1_le_δ : ρ1 ≤ δ := by
      have h0 : (0 : ℝ) ≤ c * (((((Δ, j) :: tl).map Prod.snd).sum : ℕ) : ℝ) := by positivity
      linarith
    have hρ_mid_le_δ : ρ1 + c * (j : ℝ) ≤ δ := by
      have h0 : (0 : ℝ) ≤ c * ((tl.map Prod.snd).sum : ℝ) := by positivity
      linarith
    set M_tl : ℝ := M_P * A_P ^ r0 * (r0.factorial : ℝ) *
      M_B ^ tl.length * C_1 ^ (s4FlowSeqDrop tl + tl.length) *
      (((tl.map fun q => (q.1 + 1 - q.2).factorial).prod : ℕ) : ℝ) *
      (1 / c) ^ (tl.map Prod.snd).sum
    have hM_tl_nonneg : 0 ≤ M_tl := by positivity
    have hIH_step : ∀ (τ : ℂ), τ ∈ S_t → ∀ w ∈ f4Thicken K_src (ρ1 + c * (j : ℝ)) (ρ1 + c * (j : ℝ)),
        ‖s4ApplyFlowSeq (fun σ => B σ μ) (fun σ => Φ σ μ) (fun σ => Ψ σ μ) (P μ) r0 tl τ w‖ ≤
          M_tl * (‖τ‖ ^ tl.length / (tl.length.factorial : ℝ)) := by
      intro τ hτ w hw
      have h1 := ih htl_props (ρ1 + c * (j : ℝ)) hρ_mid_nonneg hρ_mid_le τ hτ w hw
      calc ‖s4ApplyFlowSeq (fun σ => B σ μ) (fun σ => Φ σ μ) (fun σ => Ψ σ μ) (P μ) r0 tl τ w‖
          ≤ M_P * A_P ^ r0 * (r0.factorial : ℝ) * M_B ^ tl.length * C_1 ^ (s4FlowSeqDrop tl + tl.length) *
              (((tl.map fun q => (q.1 + 1 - q.2).factorial).prod : ℕ) : ℝ) *
              (‖τ‖ ^ tl.length / (tl.length.factorial : ℝ)) * (1 / c) ^ (tl.map Prod.snd).sum := h1
        _ = M_tl * (‖τ‖ ^ tl.length / (tl.length.factorial : ℝ)) := by simp only [M_tl]; ring
    have hDeriv_bd : ∀ (τ : ℂ), τ ∈ S_t → ∀ (α β : Fin 3 → ℕ), f4MultiLen α + f4MultiLen β = j →
        ‖f4IterYP α β (s4ApplyFlowSeq (fun σ => B σ μ) (fun σ => Φ σ μ) (fun σ => Ψ σ μ) (P μ) r0 tl τ) z‖ ≤
          M_tl * (‖τ‖ ^ tl.length / (tl.length.factorial : ℝ)) * (1 / c) ^ j := by
      intro τ hτ α β hlen
      by_cases hj0 : j = 0
      · subst hj0
        have hα0 : α = 0 := by
          ext i; unfold f4MultiLen at hlen
          have h0 : α 0 = 0 := by omega
          have h1 : α 1 = 0 := by omega
          have h2 : α 2 = 0 := by omega
          fin_cases i <;> assumption
        have hβ0 : β = 0 := by
          ext i; unfold f4MultiLen at hlen
          have h0 : β 0 = 0 := by omega
          have h1 : β 1 = 0 := by omega
          have h2 : β 2 = 0 := by omega
          fin_cases i <;> assumption
        subst hα0; subst hβ0
        have heval : f4IterYP 0 0 (s4ApplyFlowSeq (fun σ => B σ μ) (fun σ => Φ σ μ) (fun σ => Ψ σ μ) (P μ) r0 tl τ) z =
            s4ApplyFlowSeq (fun σ => B σ μ) (fun σ => Φ σ μ) (fun σ => Ψ σ μ) (P μ) r0 tl τ z := by
          simp [f4IterYP, f1IterP, f1IterY]
        rw [heval, pow_zero, mul_one]
        have hz' : z ∈ f4Thicken K_src (ρ1 + c * (0 : ℕ)) (ρ1 + c * (0 : ℕ)) := by simpa using hz
        exact hIH_step τ hτ z hz'
      · have hjpos : 0 < (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj0
        set r_step : ℝ := c * (j : ℝ)
        have hr_step_pos : 0 < r_step := mul_pos hc hjpos
        have hball_sub_mid : f4PolyBall z r_step r_step ⊆ f4Thicken K_src (ρ1 + r_step) (ρ1 + r_step) := by
          rcases hz with ⟨q0, hq0, hz1, hz2⟩
          intro w ⟨hw1, hw2⟩
          refine ⟨q0, hq0, ?_, ?_⟩
          · rw [Metric.mem_closedBall] at hw1 hz1 ⊢
            calc dist w.1 q0.1 ≤ dist w.1 z.1 + dist z.1 q0.1 := dist_triangle w.1 z.1 q0.1
              _ ≤ r_step + ρ1 := add_le_add hw1 hz1
              _ = ρ1 + r_step := add_comm _ _
          · rw [Metric.mem_closedBall] at hw2 hz2 ⊢
            calc dist w.2 q0.2 ≤ dist w.2 z.2 + dist z.2 q0.2 := dist_triangle w.2 z.2 q0.2
              _ ≤ r_step + ρ1 := add_le_add hw2 hz2
              _ = ρ1 + r_step := add_comm _ _
        have hball_sub_U : f4PolyBall z r_step r_step ⊆ U_src :=
          hball_sub_mid.trans ((hThicken_mono hρ_mid_le_δ).trans hBuf.2.2.2.2.2.2.2.2.2.1)
        have hAna_tl : AnalyticOnNhd ℂ
            (s4ApplyFlowSeq (fun σ => B σ μ) (fun σ => Φ σ μ) (fun σ => Ψ σ μ) (P μ) r0 tl τ) U_src :=
          fun w hw =>
            (s4ApplyFlowSeq_joint_analytic hStar hOsg hFlow hB hP r0 tl (τ, μ, w) ⟨hBuf.2.1 hτ, hμΩ, hw⟩).comp
              (f := fun u : F1PhasePt => (τ, μ, u))
              (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
        have hC6 := s4Cauchy_6D hUsrc hAna_tl hr_step_pos hr_step_pos hball_sub_U
          (fun w hw => hIH_step τ hτ w (hball_sub_mid hw)) α β
        have hmf : (f1MultiFact α : ℝ) * (f1MultiFact β : ℝ) ≤ (j : ℝ) ^ j := by
          have hnat : f1MultiFact α * f1MultiFact β ≤ j.factorial := by
            calc f1MultiFact α * f1MultiFact β
                ≤ (f4MultiLen α).factorial * (f4MultiLen β).factorial :=
                  Nat.mul_le_mul (s4MultiFact_le_len_fact α) (s4MultiFact_le_len_fact β)
              _ ≤ (f4MultiLen α + f4MultiLen β).factorial := s4Fact_mul_le _ _
              _ = j.factorial := by rw [hlen]
          exact le_trans (by exact_mod_cast hnat) (s4Fact_le_self_pow j)
        have hpow_eq : r_step ^ (f4MultiLen α) * r_step ^ (f4MultiLen β) = c ^ j * (j : ℝ) ^ j := by
          rw [← pow_add, hlen, mul_pow]
        rw [hpow_eq] at hC6
        have hjj_pos : (0 : ℝ) < (j : ℝ) ^ j := pow_pos hjpos j
        have hcj_pos : (0 : ℝ) < c ^ j := pow_pos hc j
        calc ‖f4IterYP α β (s4ApplyFlowSeq (fun σ => B σ μ) (fun σ => Φ σ μ) (fun σ => Ψ σ μ) (P μ) r0 tl τ) z‖
            ≤ M_tl * (‖τ‖ ^ tl.length / (tl.length.factorial : ℝ)) * (f1MultiFact α : ℝ) * (f1MultiFact β : ℝ) /
                (c ^ j * (j : ℝ) ^ j) := hC6
          _ = M_tl * (‖τ‖ ^ tl.length / (tl.length.factorial : ℝ)) *
                ((f1MultiFact α : ℝ) * (f1MultiFact β : ℝ)) / (c ^ j * (j : ℝ) ^ j) := by ring
          _ ≤ M_tl * (‖τ‖ ^ tl.length / (tl.length.factorial : ℝ)) * ((j : ℝ) ^ j) /
                (c ^ j * (j : ℝ) ^ j) := by
              refine div_le_div_of_nonneg_right ?_ (mul_pos hcj_pos hjj_pos).le
              exact mul_le_mul_of_nonneg_left hmf (by positivity)
          _ = M_tl * (‖τ‖ ^ tl.length / (tl.length.factorial : ℝ)) * (1 / c) ^ j := by
              rw [one_div, inv_pow]; field_simp [hjj_pos.ne', hcj_pos.ne']
    have hStep_bd : ∀ (τ : ℂ), τ ∈ S_t →
        ‖s4StepJ (B τ μ) (Φ τ μ) (Ψ τ μ) Δ j
            (s4ApplyFlowSeq (fun σ => B σ μ) (fun σ => Φ σ μ) (fun σ => Ψ σ μ) (P μ) r0 tl τ) z‖ ≤
          M_B * C_1 ^ (Δ + 1) * ((Δ + 1 - j).factorial : ℝ) *
            (M_tl * (‖τ‖ ^ tl.length / (tl.length.factorial : ℝ)) * (1 / c) ^ j) := by
      intro τ hτ
      unfold s4StepJ f4MultiSum6 f1MultiSum
      set B_d : ℝ := M_tl * (‖τ‖ ^ tl.length / (tl.length.factorial : ℝ)) * (1 / c) ^ j
      have hBd0 : 0 ≤ B_d := by positivity
      have hsum_bd : ‖∑ a ∈ Finset.range (j + 1),
            ∑ a0 ∈ Finset.range (a + 1), ∑ a1 ∈ Finset.range (a + 1 - a0),
              ∑ b0 ∈ Finset.range (j - a + 1), ∑ b1 ∈ Finset.range (j - a + 1 - b0),
                f4ConjDiffCoeff (B τ μ) (Φ τ μ) (Ψ τ μ) Δ ![a0, a1, a - a0 - a1] ![b0, b1, j - a - b0 - b1] z *
                  f4IterYP ![a0, a1, a - a0 - a1] ![b0, b1, j - a - b0 - b1]
                    (s4ApplyFlowSeq (fun σ => B σ μ) (fun σ => Φ σ μ) (fun σ => Ψ σ μ) (P μ) r0 tl τ) z‖ ≤
          (∑ a ∈ Finset.range (j + 1),
            ∑ a0 ∈ Finset.range (a + 1), ∑ a1 ∈ Finset.range (a + 1 - a0),
              ∑ b0 ∈ Finset.range (j - a + 1), ∑ b1 ∈ Finset.range (j - a + 1 - b0),
                ‖f4ConjDiffCoeff (B τ μ) (Φ τ μ) (Ψ τ μ) Δ ![a0, a1, a - a0 - a1] ![b0, b1, j - a - b0 - b1] z‖) * B_d := by
        rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
        rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a0 ha0 => ?_)
        rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a1 ha1 => ?_)
        rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b0 hb0 => ?_)
        rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b1 hb1 => ?_)
        rw [norm_mul]
        have hlen : f4MultiLen ![a0, a1, a - a0 - a1] + f4MultiLen ![b0, b1, j - a - b0 - b1] = j := by
          have := Finset.mem_range.mp ha; have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1
          have := Finset.mem_range.mp hb0; have := Finset.mem_range.mp hb1
          simp only [f4MultiLen, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
        exact mul_le_mul_of_nonneg_left (hDeriv_bd τ hτ _ _ hlen) (norm_nonneg _)
      exact hsum_bd.trans (mul_le_mul_of_nonneg_right (h3d τ hτ μ hμ z (hThicken_mono hρ1_le_δ hz) Δ j hp_prop.2) hBd0)
    -- Integrate over `s ∈ [0, 1]`:
    set K_const : ℝ := M_B * C_1 ^ (Δ + 1) * ((Δ + 1 - j).factorial : ℝ) * M_tl * (1 / c) ^ j *
      (‖t‖ ^ (tl.length + 1) / (tl.length.factorial : ℝ))
    have hK0 : 0 ≤ K_const := by positivity
    have hInt_bd : ‖∫ s in (0 : ℝ)..1,
          t * s4StepJ (B ((s : ℂ) * t) μ) (Φ ((s : ℂ) * t) μ) (Ψ ((s : ℂ) * t) μ) Δ j
            (s4ApplyFlowSeq (fun σ => B σ μ) (fun σ => Φ σ μ) (fun σ => Ψ σ μ) (P μ) r0 tl ((s : ℂ) * t)) z‖ ≤
        ∫ s in (0 : ℝ)..1, K_const * s ^ tl.length := by
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
        (((continuousOn_const.mul (continuousOn_id.pow tl.length))).intervalIntegrable)
      refine Filter.Eventually.of_forall fun s hs => ?_
      have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
      have hst : (s : ℂ) * t ∈ S_t := hBuf.2.2.2.1 t ht s hs01
      have hnorm_st : ‖(s : ℂ) * t‖ = s * ‖t‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs01.1]
      rw [norm_mul]
      calc ‖t‖ * ‖s4StepJ (B ((s : ℂ) * t) μ) (Φ ((s : ℂ) * t) μ) (Ψ ((s : ℂ) * t) μ) Δ j
              (s4ApplyFlowSeq (fun σ => B σ μ) (fun σ => Φ σ μ) (fun σ => Ψ σ μ) (P μ) r0 tl ((s : ℂ) * t)) z‖
          ≤ ‖t‖ * (M_B * C_1 ^ (Δ + 1) * ((Δ + 1 - j).factorial : ℝ) *
              (M_tl * (‖(s : ℂ) * t‖ ^ tl.length / (tl.length.factorial : ℝ)) * (1 / c) ^ j)) :=
            mul_le_mul_of_nonneg_left (hStep_bd ((s : ℂ) * t) hst) (norm_nonneg _)
        _ = K_const * s ^ tl.length := by
            rw [hnorm_st, mul_pow, pow_succ]; simp only [K_const]; ring
    have hEval_int : (∫ s in (0 : ℝ)..1, K_const * s ^ tl.length) = K_const / ((tl.length + 1 : ℕ) : ℝ) := by
      rw [intervalIntegral.integral_const_mul, s4Integral_pow, mul_one_div]
    calc ‖s4ApplyFlowSeq (fun σ => B σ μ) (fun σ => Φ σ μ) (fun σ => Ψ σ μ) (P μ) r0 ((Δ, j) :: tl) t z‖
        ≤ ∫ s in (0 : ℝ)..1, K_const * s ^ tl.length := hInt_bd
      _ = K_const / ((tl.length + 1 : ℕ) : ℝ) := hEval_int
      _ = M_P * A_P ^ r0 * (r0.factorial : ℝ) *
            M_B ^ ((Δ, j) :: tl).length * C_1 ^ (s4FlowSeqDrop ((Δ, j) :: tl) + ((Δ, j) :: tl).length) *
            (((((Δ, j) :: tl).map fun q => (q.1 + 1 - q.2).factorial).prod : ℕ) : ℝ) *
            (‖t‖ ^ ((Δ, j) :: tl).length / (((Δ, j) :: tl).length.factorial : ℝ)) *
            (1 / c) ^ (((Δ, j) :: tl).map Prod.snd).sum := by
          simp only [s4FlowSeqDrop, List.length_cons, List.map_cons, List.sum_cons, List.prod_cons,
            Nat.factorial_succ, Nat.cast_mul, K_const, M_tl]
          have hf_ne : (tl.length.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero tl.length
          have hs_ne : ((tl.length + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero tl.length
          rw [show Δ + (tl.map Prod.fst).sum + (tl.length + 1) =
              (Δ + 1) + ((tl.map Prod.fst).sum + tl.length) by omega,
            pow_add C_1 (Δ + 1), pow_succ M_B, pow_add (1 / c) j]
          field_simp [hf_ne, hs_ne]

/-- Clause (5): Theorem F.4 output Gevrey-1 bound (`eq:gg-op-flow-output-bound`, NO `q < 1` smallness). -/
private theorem s4Clause5
    (hStar : T_holo_star_primitive) (hOsg : T_holo_osgood)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (D_t S_t : Set ℂ) (T : ℝ) (Ω_μ S : Set E)
    (U_src U_tgt U_big K_src K_big : Set F1PhasePt)
    (H : ℂ → E → F1PhasePt → ℂ)
    (Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt)
    (B : ℂ → E → F1DropSym) (P : E → F1DropSym)
    (δ ρ rB M_Φ M_B A_B M_P A_P : ℝ)
    (hFlow : f4IsClassicalTubeFlow D_t Ω_μ U_src U_tgt U_big H Φ Ψ)
    (hBuf : f4HasTubeBuffers D_t S_t T Ω_μ S U_src U_big K_src K_big Φ Ψ δ ρ rB M_Φ)
    (hB : ∀ l : ℕ, AnalyticOnNhd ℂ
      (fun x : ℂ × E × F1PhasePt => B x.1 x.2.1 l x.2.2.1 x.2.2.2) (D_t ×ˢ Ω_μ ×ˢ U_big))
    (hP : ∀ r : ℕ, AnalyticOnNhd ℂ
      (fun x : E × F1PhasePt => P x.1 r x.2.1 x.2.2) (Ω_μ ×ˢ U_src))
    (hBGev : f1DropHasUniformGevrey (S_t ×ˢ S) (f4Thicken K_big rB rB)
      (fun x : ℂ × E => B x.1 x.2) M_B A_B)
    (hPGev : f1DropHasUniformGevrey S (f4Thicken K_src δ δ) P M_P A_P) :
    let C_1 : ℝ := max 1 (A_B + 72 * max 1 (6 * M_Φ) / (rB * ρ))
    let D : ℝ := C_1 * max 1 (Real.exp 1 / δ)
    ∀ t ∈ S_t, ∀ μ ∈ S, ∀ z ∈ K_src, ∀ r : ℕ,
      ‖f4WeylInteract (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) (P μ) t r z.1 z.2‖ ≤
        M_P * (r.factorial : ℝ) * (f4FlowOutputBase A_P D M_B T) ^ r := by
  intro C_1 D t ht μ hμ z hz r
  have hT0 : 0 ≤ T := hBuf.1
  have htD : t ∈ D_t := hBuf.2.1 ht
  have htT : ‖t‖ ≤ T := hBuf.2.2.1 t ht
  have hμΩ : μ ∈ Ω_μ := hBuf.2.2.2.2.1 hμ
  have hδpos : 0 < δ := hBuf.2.2.2.2.2.1
  have hMB0 : 0 ≤ M_B := hBGev.1
  have hMP0 : 0 ≤ M_P := hPGev.1
  have hAP0 : 0 ≤ A_P := hPGev.2.1.le
  have hC1_ge1 : (1 : ℝ) ≤ C_1 := le_max_left 1 _
  have hM_ge1 : (1 : ℝ) ≤ max 1 (Real.exp 1 / δ) := le_max_left 1 _
  have hD_ge1 : (1 : ℝ) ≤ D := one_le_mul_of_one_le_of_one_le hC1_ge1 hM_ge1
  have hD0 : 0 ≤ D := le_trans zero_le_one hD_ge1
  have hz_th : z ∈ f4Thicken K_src 0 0 := ⟨z, hz, Metric.mem_closedBall_self le_rfl, Metric.mem_closedBall_self le_rfl⟩
  have hzU : z ∈ U_src := hBuf.2.2.2.2.2.2.2.2.2.1 ⟨z, hz, Metric.mem_closedBall_self hδpos.le, Metric.mem_closedBall_self hδpos.le⟩
  rw [s4WeylInteract_eq_iterSum hStar hOsg hFlow hB hP hμΩ r t htD z hzU]
  -- Bound each single sequence `L ∈ s4FlowSeqs n d` (with `d ≤ r`):
  have hSingle : ∀ d ∈ Finset.range (r + 1), ∀ n ∈ Finset.range (d + 1), ∀ L ∈ s4FlowSeqs n d,
      ‖s4ApplyFlowSeq (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) (P μ) (r - d) L t z‖ ≤
        M_P * A_P ^ (r - d) * (r.factorial : ℝ) * (2 : ℝ) ^ (r + n) * M_B ^ n * T ^ n * D ^ (d + n) := by
    intro d hd n _ L hL
    have hdr : d ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    obtain ⟨hLlen, hLdrop, hLprops⟩ := s4FlowSeqs_props n d L hL
    set J := (L.map Prod.snd).sum
    -- Choose `c = 1` if `J = 0`, else `c = δ / J`:
    have hMain : ‖s4ApplyFlowSeq (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) (P μ) (r - d) L t z‖ ≤
        M_P * A_P ^ (r - d) * ((r - d).factorial : ℝ) * M_B ^ n * C_1 ^ (d + n) *
          (((L.map fun p => (p.1 + 1 - p.2).factorial).prod : ℕ) : ℝ) *
          (T ^ n / (n.factorial : ℝ)) * (Real.exp 1 / δ) ^ J * (J.factorial : ℝ) := by
      by_cases hJ0 : J = 0
      · have hbd := s4Nested_6D_Cauchy hStar hOsg hFlow hBuf hB hP hBGev hPGev hμ (r - d) 1 one_pos L hLprops 0 le_rfl
          (by change 0 + 1 * (J : ℝ) ≤ δ; rw [hJ0]; simp [hδpos.le]) t ht z hz_th
        rw [hLlen, hLdrop] at hbd
        change _ ≤ M_P * A_P ^ (r - d) * ((r - d).factorial : ℝ) * M_B ^ n * C_1 ^ (d + n) *
          (((L.map fun p => (p.1 + 1 - p.2).factorial).prod : ℕ) : ℝ) *
          (‖t‖ ^ n / (n.factorial : ℝ)) * (1 / 1) ^ J at hbd
        simp only [hJ0, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one] at hbd ⊢
        refine hbd.trans ?_
        have htn : ‖t‖ ^ n / (n.factorial : ℝ) ≤ T ^ n / (n.factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) htT n) (by positivity)
        have hfac0 : 0 ≤ M_P * A_P ^ (r - d) * ((r - d).factorial : ℝ) * M_B ^ n * C_1 ^ (d + n) *
            (((L.map fun p => (p.1 + 1 - p.2).factorial).prod : ℕ) : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_left htn hfac0
      · have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hJ0
        have hc_pos : 0 < δ / (J : ℝ) := div_pos hδpos hJpos
        have hbd := s4Nested_6D_Cauchy hStar hOsg hFlow hBuf hB hP hBGev hPGev hμ (r - d) (δ / (J : ℝ)) hc_pos
          L hLprops 0 le_rfl (by rw [zero_add, div_mul_cancel₀ _ hJpos.ne']) t ht z hz_th
        rw [hLlen, hLdrop] at hbd
        have hinv : (1 / (δ / (J : ℝ))) ^ J ≤ (Real.exp 1 / δ) ^ J * (J.factorial : ℝ) := by
          rw [one_div_div, div_pow, div_pow, div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (s4Self_pow_le_exp_fact J) (pow_nonneg hδpos.le J)
        have htn : ‖t‖ ^ n / (n.factorial : ℝ) ≤ T ^ n / (n.factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) htT n) (by positivity)
        calc ‖s4ApplyFlowSeq (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) (P μ) (r - d) L t z‖
            ≤ M_P * A_P ^ (r - d) * ((r - d).factorial : ℝ) * M_B ^ n * C_1 ^ (d + n) *
                (((L.map fun p => (p.1 + 1 - p.2).factorial).prod : ℕ) : ℝ) *
                (‖t‖ ^ n / (n.factorial : ℝ)) * (1 / (δ / (J : ℝ))) ^ J := hbd
          _ ≤ M_P * A_P ^ (r - d) * ((r - d).factorial : ℝ) * M_B ^ n * C_1 ^ (d + n) *
                (((L.map fun p => (p.1 + 1 - p.2).factorial).prod : ℕ) : ℝ) *
                (T ^ n / (n.factorial : ℝ)) * ((Real.exp 1 / δ) ^ J * (J.factorial : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left htn (by positivity)) hinv (by positivity) (by positivity)
          _ = M_P * A_P ^ (r - d) * ((r - d).factorial : ℝ) * M_B ^ n * C_1 ^ (d + n) *
                (((L.map fun p => (p.1 + 1 - p.2).factorial).prod : ℕ) : ℝ) *
                (T ^ n / (n.factorial : ℝ)) * (Real.exp 1 / δ) ^ J * (J.factorial : ℝ) := by ring
    -- Bound `C_1 ^ (d + n) * (e / δ) ^ J ≤ D ^ (d + n)` using `J ≤ d + n`:
    have hJle : J ≤ d + n := by
      have h1 : (L.map Prod.snd).sum ≤ (L.map fun p => p.1 + 1).sum :=
        s4List_sum_le_of_le L Prod.snd (fun p => p.1 + 1) (fun p hp => (hLprops p hp).2)
      have h2 : ∀ M : List (ℕ × ℕ), (M.map fun p => p.1 + 1).sum = s4FlowSeqDrop M + M.length := by
        intro M
        unfold s4FlowSeqDrop
        induction M with
        | nil => simp
        | cons a tl iht => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
      have h2L := h2 L
      omega
    have hCD : C_1 ^ (d + n) * (Real.exp 1 / δ) ^ J ≤ D ^ (d + n) := by
      have h1 : (Real.exp 1 / δ) ^ J ≤ (max 1 (Real.exp 1 / δ)) ^ J :=
        pow_le_pow_left₀ (by positivity) (le_max_right 1 _) J
      have h2 : (max 1 (Real.exp 1 / δ)) ^ J ≤ (max 1 (Real.exp 1 / δ)) ^ (d + n) :=
        pow_le_pow_right₀ hM_ge1 hJle
      calc C_1 ^ (d + n) * (Real.exp 1 / δ) ^ J
          ≤ C_1 ^ (d + n) * (max 1 (Real.exp 1 / δ)) ^ (d + n) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
        _ = D ^ (d + n) := by rw [← mul_pow]
    -- Bound factorial product `(r - d)! * (∏ (Δ_i + 1 - j_i)!) * J! ≤ (r + n)!`:
    have hFact_sum : (r - d) + (L.map fun p => p.1 + 1 - p.2).sum + J = r + n := by
      have hsum_eq : ∀ (M : List (ℕ × ℕ)), (∀ p ∈ M, 1 ≤ p.1 ∧ p.2 ≤ p.1 + 1) →
          (M.map fun p => p.1 + 1 - p.2).sum + (M.map Prod.snd).sum =
            s4FlowSeqDrop M + M.length := by
        intro M hM
        unfold s4FlowSeqDrop
        induction M with
        | nil => simp
        | cons a tl iht =>
          have ha := hM a (by simp)
          have htl := iht (fun q hq => hM q (by simp [hq]))
          simp only [List.map_cons, List.sum_cons, List.length_cons] at htl ⊢
          omega
      have hLsum := hsum_eq L hLprops
      rw [hLdrop, hLlen] at hLsum
      omega
    have hFact_prod : ((r - d).factorial : ℝ) *
        (((L.map fun p => (p.1 + 1 - p.2).factorial).prod : ℕ) : ℝ) * (J.factorial : ℝ) ≤
        ((r + n).factorial : ℝ) := by
      have hnat : (r - d).factorial * (L.map fun p => (p.1 + 1 - p.2).factorial).prod * J.factorial ≤
          (r + n).factorial := by
        have h1 : (L.map fun p : ℕ × ℕ => (p.1 + 1 - p.2).factorial).prod ≤
            ((L.map fun p : ℕ × ℕ => p.1 + 1 - p.2).sum).factorial := by
          have := s4List_prod_fact_le (L.map fun p : ℕ × ℕ => p.1 + 1 - p.2)
          rw [List.map_map] at this
          exact this
        calc (r - d).factorial * (L.map fun p : ℕ × ℕ => (p.1 + 1 - p.2).factorial).prod * J.factorial
            ≤ (r - d).factorial * ((L.map fun p : ℕ × ℕ => p.1 + 1 - p.2).sum).factorial * J.factorial :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
          _ ≤ ((r - d) + (L.map fun p : ℕ × ℕ => p.1 + 1 - p.2).sum).factorial * J.factorial :=
              Nat.mul_le_mul_right _ (s4Fact_mul_le _ _)
          _ ≤ ((r - d) + (L.map fun p : ℕ × ℕ => p.1 + 1 - p.2).sum + J).factorial := s4Fact_mul_le _ _
          _ = (r + n).factorial := by rw [hFact_sum]
      exact_mod_cast hnat
    have hTime := (s4Clause4.2 r n).2
    have hFacTime : ((r - d).factorial : ℝ) * (((L.map fun p => (p.1 + 1 - p.2).factorial).prod : ℕ) : ℝ) *
        (J.factorial : ℝ) / (n.factorial : ℝ) ≤ (r.factorial : ℝ) * (2 : ℝ) ^ (r + n) :=
      (div_le_div_of_nonneg_right hFact_prod (by positivity)).trans hTime
    calc ‖s4ApplyFlowSeq (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) (P μ) (r - d) L t z‖
        ≤ M_P * A_P ^ (r - d) * M_B ^ n * T ^ n * (C_1 ^ (d + n) * (Real.exp 1 / δ) ^ J) *
            (((r - d).factorial : ℝ) * (((L.map fun p => (p.1 + 1 - p.2).factorial).prod : ℕ) : ℝ) *
              (J.factorial : ℝ) / (n.factorial : ℝ)) := by
          refine hMain.trans (le_of_eq ?_); ring
      _ ≤ M_P * A_P ^ (r - d) * M_B ^ n * T ^ n * D ^ (d + n) * ((r.factorial : ℝ) * (2 : ℝ) ^ (r + n)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hCD (by positivity)) hFacTime (by positivity) (by positivity)
      _ = M_P * A_P ^ (r - d) * (r.factorial : ℝ) * (2 : ℝ) ^ (r + n) * M_B ^ n * T ^ n * D ^ (d + n) := by ring
  -- Sum over `L ∈ s4FlowSeqs n d`, then `n ∈ range (d + 1)`, then `d ∈ range (r + 1)`:
  have hInner : ∀ d ∈ Finset.range (r + 1),
      ‖∑ n ∈ Finset.range (d + 1),
          s4FlowIterSum (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) (P μ) (r - d) n d t z‖ ≤
        M_P * (r.factorial : ℝ) * (2 : ℝ) ^ r * A_P ^ (r - d) * (2 * D * (1 + 16 * M_B * D * T)) ^ d := by
    intro d hd
    have hstep_n : ∀ n ∈ Finset.range (d + 1),
        ‖s4FlowIterSum (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) (P μ) (r - d) n d t z‖ ≤
          M_P * (r.factorial : ℝ) * (2 : ℝ) ^ r * A_P ^ (r - d) * (2 * D) ^ d * (16 * M_B * D * T) ^ n := by
      intro n hn
      unfold s4FlowIterSum
      have hlen_le : ((s4FlowSeqs n d).length : ℝ) ≤ (2 : ℝ) ^ d * (4 : ℝ) ^ n := by
        exact_mod_cast s4FlowSeqs_length_le n d
      have hlist := (s4List_norm_sum_le (s4FlowSeqs n d) _).trans
        (s4List_sum_le_length_mul (s4FlowSeqs n d) _ _ (fun L hL => hSingle d hd n hn L hL))
      have h8_16 : (8 * M_B * D * T) ^ n ≤ (16 * M_B * D * T) ^ n :=
        pow_le_pow_left₀ (by positivity) (by nlinarith [mul_nonneg hMB0 (mul_nonneg hD0 hT0)]) n
      calc ‖((s4FlowSeqs n d).map fun L =>
              s4ApplyFlowSeq (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) (P μ) (r - d) L t z).sum‖
          ≤ ((s4FlowSeqs n d).length : ℝ) *
              (M_P * A_P ^ (r - d) * (r.factorial : ℝ) * (2 : ℝ) ^ (r + n) * M_B ^ n * T ^ n * D ^ (d + n)) := hlist
        _ ≤ ((2 : ℝ) ^ d * (4 : ℝ) ^ n) *
              (M_P * A_P ^ (r - d) * (r.factorial : ℝ) * (2 : ℝ) ^ (r + n) * M_B ^ n * T ^ n * D ^ (d + n)) :=
            mul_le_mul_of_nonneg_right hlen_le (by positivity)
        _ = M_P * (r.factorial : ℝ) * (2 : ℝ) ^ r * A_P ^ (r - d) * (2 * D) ^ d * (8 * M_B * D * T) ^ n := by
            rw [pow_add (2 : ℝ) r n, pow_add D d n, mul_pow (2 : ℝ) D d,
              show (8 * M_B * D * T) ^ n = (4 : ℝ) ^ n * (2 : ℝ) ^ n * M_B ^ n * D ^ n * T ^ n by
                rw [← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]; norm_num]
            ring
        _ ≤ M_P * (r.factorial : ℝ) * (2 : ℝ) ^ r * A_P ^ (r - d) * (2 * D) ^ d * (16 * M_B * D * T) ^ n :=
            mul_le_mul_of_nonneg_left h8_16 (by positivity)
    calc ‖∑ n ∈ Finset.range (d + 1),
            s4FlowIterSum (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) (P μ) (r - d) n d t z‖
        ≤ ∑ n ∈ Finset.range (d + 1),
            (M_P * (r.factorial : ℝ) * (2 : ℝ) ^ r * A_P ^ (r - d) * (2 * D) ^ d * (16 * M_B * D * T) ^ n) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hstep_n)
      _ = M_P * (r.factorial : ℝ) * (2 : ℝ) ^ r * A_P ^ (r - d) * (2 * D) ^ d *
            ∑ n ∈ Finset.range (d + 1), (16 * M_B * D * T) ^ n * (1 : ℝ) ^ (d - n) := by
          rw [← Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun _ _ => by rw [one_pow, mul_one]
      _ ≤ M_P * (r.factorial : ℝ) * (2 : ℝ) ^ r * A_P ^ (r - d) * (2 * D) ^ d * (16 * M_B * D * T + 1) ^ d :=
          mul_le_mul_of_nonneg_left (s4Sum_pow_le_add_pow (by positivity) zero_le_one d) (by positivity)
      _ = M_P * (r.factorial : ℝ) * (2 : ℝ) ^ r * A_P ^ (r - d) * (2 * D * (1 + 16 * M_B * D * T)) ^ d := by
          rw [add_comm (16 * M_B * D * T) 1, mul_pow (2 * D) (1 + 16 * M_B * D * T) d]; ring
  calc ‖∑ d ∈ Finset.range (r + 1), ∑ n ∈ Finset.range (d + 1),
          s4FlowIterSum (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) (P μ) (r - d) n d t z‖
      ≤ ∑ d ∈ Finset.range (r + 1),
          (M_P * (r.factorial : ℝ) * (2 : ℝ) ^ r * A_P ^ (r - d) * (2 * D * (1 + 16 * M_B * D * T)) ^ d) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hInner)
    _ = M_P * (r.factorial : ℝ) * (2 : ℝ) ^ r *
          ∑ d ∈ Finset.range (r + 1), (2 * D * (1 + 16 * M_B * D * T)) ^ d * A_P ^ (r - d) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ M_P * (r.factorial : ℝ) * (2 : ℝ) ^ r * (2 * D * (1 + 16 * M_B * D * T) + A_P) ^ r :=
        mul_le_mul_of_nonneg_left (s4Sum_pow_le_add_pow (by positivity) hAP0 r) (by positivity)
    _ = M_P * (r.factorial : ℝ) * (f4FlowOutputBase A_P D M_B T) ^ r := by
        unfold f4FlowOutputBase
        rw [add_comm (2 * D * (1 + 16 * M_B * D * T)) A_P, mul_pow (2 : ℝ) _ r]; ring



private theorem s4WeylConv_analytic (c : ℂ) {U : Set F1PhasePt} {P : F1DropSym}
    (hP : ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece P r) U) (k : ℕ) :
    AnalyticOnNhd ℂ (f1Piece (f1DropWeylConv c P) k) U := fun q hq => by
  unfold f1Piece f1DropWeylConv f1MultiSum
  refine Finset.analyticAt_fun_sum _ fun r _ => Finset.analyticAt_fun_sum _ fun a0 _ =>
    Finset.analyticAt_fun_sum _ fun a1 _ => ?_
  exact analyticAt_const.mul (s4IterP_analyticOnNhd _ (s4IterY_analyticOnNhd _ (hP r)) q hq)


/-- Composition of formal Weyl conversions `f1DropWeylConv c1 (f1DropWeylConv c2 P) = f1DropWeylConv (c1 + c2) P`
for any formal-analytic drop symbol `P` on an open set `U` (no Gevrey bounds needed). -/
private theorem s4WeylConv_comp (c1 c2 : ℂ) {U : Set F1PhasePt} (hU : IsOpen U) {P : F1DropSym}
    (hP : ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece P r) U) (k : ℕ) :
    ∀ q ∈ U, f1DropWeylConv c1 (f1DropWeylConv c2 P) k q.1 q.2 = f1DropWeylConv (c1 + c2) P k q.1 q.2 := by
  intro q hq
  have hW : IsOpen (U ×ˢ U) := hU.prod hU
  have h1c : AnalyticOnNhd ℂ (fun _ : F1PhasePt => (1 : ℂ)) U := fun _ _ => analyticAt_const
  have hOp_eq : ∀ (c : ℂ) (m : ℕ) (f : F1PhasePt → ℂ), AnalyticOnNhd ℂ f U → ∀ w ∈ U,
      (f1MultiSum m fun α => (c ^ m * ((f1MultiFact α : ℂ))⁻¹) * f1IterP α (f1IterY α f) w) =
        s4ExpOp c 0 0 0 m (s4Tensor f (fun _ => 1)) (w, w) := by
    intro c m f hf w hw
    have h := s4ExpOp_c000_tensor c m hU hf h1c (show (w, w) ∈ U ×ˢ U from ⟨hw, hw⟩)
    dsimp only at h; rw [mul_one] at h; exact h.symm
  unfold f1DropWeylConv
  have hStep : ∀ s ∈ Finset.range (k + 1),
      (f1MultiSum (k - s) fun α => (c1 ^ (k - s) * ((f1MultiFact α : ℂ))⁻¹) *
        f1IterP α (f1IterY α (f1Piece (f1DropWeylConv c2 P) s)) q) =
      ∑ r ∈ Finset.range (s + 1),
        s4ExpOp c1 0 0 0 (k - s) (s4ExpOp c2 0 0 0 (s - r) (s4Tensor (f1Piece P r) (fun _ => 1))) (q, q) := by
    intro s _
    rw [hOp_eq c1 (k - s) _ (s4WeylConv_analytic c2 hP s) q hq]
    have hEq_tens : Set.EqOn (s4Tensor (f1Piece (f1DropWeylConv c2 P) s) (fun _ => 1))
        (fun x => ∑ r ∈ Finset.range (s + 1), s4ExpOp c2 0 0 0 (s - r) (s4Tensor (f1Piece P r) (fun _ => 1)) x)
        (U ×ˢ U) := by
      intro x hx
      unfold s4Tensor f1Piece f1DropWeylConv
      rw [mul_one]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h := s4ExpOp_c000_tensor c2 (s - r) hU (hP r) h1c hx
      dsimp only at h; rw [mul_one] at h; exact h.symm
    rw [s4ExpOp_congr c1 0 0 0 (k - s) hW hEq_tens ⟨hq, hq⟩]
    exact s4ExpOp_finset_sum (Finset.range (s + 1)) c1 0 0 0 (k - s) hW _
      (fun r _ => s4ExpOp_analyticOnNhd c2 0 0 0 (s - r) (s4Tensor_analyticOnNhd (hP r) h1c)) ⟨hq, hq⟩
  change (∑ s ∈ Finset.range (k + 1),
    f1MultiSum (k - s) fun α => (c1 ^ (k - s) * ((f1MultiFact α : ℂ))⁻¹) *
      f1IterP α (f1IterY α (f1Piece (f1DropWeylConv c2 P) s)) q) = _
  rw [Finset.sum_congr rfl hStep]
  -- Swap sums `(s ≤ k, r ≤ s) ↔ (r ≤ k, m = k - s ≤ k - r)`:
  rw [Finset.sum_sigma']
  have hSwap : (∑ u ∈ (Finset.range (k + 1)).sigma (fun s => Finset.range (s + 1)),
        s4ExpOp c1 0 0 0 (k - u.1) (s4ExpOp c2 0 0 0 (u.1 - u.2) (s4Tensor (f1Piece P u.2) (fun _ => 1))) (q, q)) =
      ∑ r ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (k - r + 1),
        s4ExpOp c1 0 0 0 m (s4ExpOp c2 0 0 0 (k - r - m) (s4Tensor (f1Piece P r) (fun _ => 1))) (q, q) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun u _ => ⟨u.2, k - u.1⟩)
      (fun u hu => by simp only [Finset.mem_sigma, Finset.mem_range] at hu ⊢; omega)
      (fun u1 hu1 u2 hu2 h => by
        rcases u1 with ⟨s1, r1⟩; rcases u2 with ⟨s2, r2⟩
        simp only [Finset.mem_sigma, Finset.mem_range] at hu1 hu2
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        rcases h with ⟨rfl, hs⟩
        have : s1 = s2 := by omega
        subst this; rfl)
      (fun v hv => by
        rcases v with ⟨r, m⟩
        simp only [Finset.mem_sigma, Finset.mem_range] at hv
        refine ⟨⟨k - m, r⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range]; omega
        · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]; omega)
      (fun u hu => by
        simp only [Finset.mem_sigma, Finset.mem_range] at hu
        rw [show k - u.2 - (k - u.1) = u.1 - u.2 by omega])
  rw [hSwap]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [s4ExpOp_comp c1 0 0 0 c2 0 0 0 (k - r) hW (s4Tensor_analyticOnNhd (hP r) h1c) (q, q) ⟨hq, hq⟩]
  simp only [add_zero]
  exact (hOp_eq (c1 + c2) (k - r) (f1Piece P r) (hP r) q hq).symm


/-- Main proof of Theorem F.4 quantitative Weyl–Gevrey bounds (`T_f_4_weyl_gevrey_bounds_v1`). -/
theorem S_f_4_weyl_gevrey_bounds_v1_v1
    (hStar : T_holo_star_primitive)
    (hOsg : T_holo_osgood) :
    T_f_4_weyl_gevrey_bounds_v1 :=
  ⟨s4Clause1,
   ⟨s4Clause2a, s4Clause2b⟩,
   ⟨s4Clause3a, s4Clause3b, s4Clause3c, s4Clause3d⟩,
   s4Clause4,
   s4Clause5 hStar hOsg,
   fun c1 c2 _ hU _ hP k => s4WeylConv_comp c1 c2 hU hP k,
   ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ hFlow hB =>
      s4ConjDiffCoeff_joint_analytic hFlow hB,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hFlow hB hP =>
      s4WeylInteract_joint_analytic hStar hOsg hFlow hB hP⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards
