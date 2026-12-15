module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_4_weyl_gevrey_bounds_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_star_primitive
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_4_transport_inv_v1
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
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

/-!
# Proof of Theorem F.4 Uniqueness, Reverse-Evolution Inverse, and Witness (`S_f_4_transport_inv_v1_v1`)
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators Topology
open Complex


/-! ### Part A: Phase-Space Directional Derivatives, Schwarz Symmetry, 6D Cauchy, Combinatorics -/

private lemma s4HasDerivAt_pi {f : ℂ → F1Coord} {f' : F1Coord} {t : ℂ}
    (h : ∀ i, HasDerivAt (fun τ => f τ i) (f' i) t) : HasDerivAt f f' t := by
  have hf : HasFDerivAt f (ContinuousLinearMap.pi fun i => (ContinuousLinearMap.id ℂ ℂ).smulRight (f' i)) t :=
    hasFDerivAt_pi.mpr fun i => (h i).hasFDerivAt
  have h1 := hf.hasDerivAt
  have hEq : (ContinuousLinearMap.pi fun i => (ContinuousLinearMap.id ℂ ℂ).smulRight (f' i)) (1 : ℂ) = f' := by
    ext i; simp
  rwa [hEq] at h1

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


private theorem s4PhasePt_decomp (v : F1PhasePt) :
    v = ∑ k : Fin 3, (v.1 k • s4DirY k + v.2 k • s4DirP k) := by
  ext i <;>
    simp [s4DirY, s4DirP, Fin.sum_univ_three] <;>
    fin_cases i <;> simp


private def s4StepJ (B : F1DropSym) (Φ Ψ : F1PhasePt → F1PhasePt) (Δ j : ℕ)
    (f : F1PhasePt → ℂ) (z : F1PhasePt) : ℂ :=
  f4MultiSum6 j fun γY γP => f4ConjDiffCoeff B Φ Ψ Δ γY γP z * f4IterYP γY γP f z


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



private theorem s4WeylConv_comp (hBds : T_f_4_weyl_gevrey_bounds_v1) (c1 c2 : ℂ)
    {U : Set F1PhasePt} (hU : IsOpen U) {P : F1DropSym}
    (hP : ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece P r) U) (k : ℕ) :
    ∀ q ∈ U, f1DropWeylConv c1 (f1DropWeylConv c2 P) k q.1 q.2 = f1DropWeylConv (c1 + c2) P k q.1 q.2 :=
  hBds.2.2.2.2.2.1 c1 c2 U hU P hP k

private theorem s4ConjDiffCoeff_joint_analytic (hBds : T_f_4_weyl_gevrey_bounds_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D_t : Set ℂ} {Ω_μ : Set E} {U_src U_tgt U_big : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    {B : ℂ → E → F1DropSym}
    (hFlow : f4IsClassicalTubeFlow D_t Ω_μ U_src U_tgt U_big H Φ Ψ)
    (hB : ∀ l : ℕ, AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt => B x.1 x.2.1 l x.2.2.1 x.2.2.2) (D_t ×ˢ Ω_μ ×ˢ U_big))
    (Δ : ℕ) (γY γP : Fin 3 → ℕ) :
    AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt =>
      f4ConjDiffCoeff (B x.1 x.2.1) (Φ x.1 x.2.1) (Ψ x.1 x.2.1) Δ γY γP x.2.2) (D_t ×ˢ Ω_μ ×ˢ U_src) :=
  hBds.2.2.2.2.2.2.1 E D_t Ω_μ U_src U_tgt U_big H Φ Ψ B hFlow hB Δ γY γP

private theorem s4WeylInteract_joint_analytic (hBds : T_f_4_weyl_gevrey_bounds_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {D_t : Set ℂ} {Ω_μ : Set E} {U_src U_tgt U_big : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    {B : ℂ → E → F1DropSym} {P : E → F1DropSym}
    (hFlow : f4IsClassicalTubeFlow D_t Ω_μ U_src U_tgt U_big H Φ Ψ)
    (hB : ∀ l : ℕ, AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt => B x.1 x.2.1 l x.2.2.1 x.2.2.2) (D_t ×ˢ Ω_μ ×ˢ U_big))
    (hP : ∀ r : ℕ, AnalyticOnNhd ℂ (fun x : E × F1PhasePt => P x.1 r x.2.1 x.2.2) (Ω_μ ×ˢ U_src)) :
    ∀ r : ℕ, AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt =>
      f4WeylInteract (fun τ => B τ x.2.1) (fun τ => Φ τ x.2.1) (fun τ => Ψ τ x.2.1) (P x.2.1) x.1 r x.2.2.1 x.2.2.2)
      (D_t ×ˢ Ω_μ ×ˢ U_src) :=
  hBds.2.2.2.2.2.2.2 E D_t Ω_μ U_src U_tgt U_big H Φ Ψ B P hFlow hB hP


/-! ### Part F: Clause (6) (Theorem F.4 Full Analytic Transport and Non-Vacuity Witness) -/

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

private theorem s4IterYP_homog (α β : Fin 3 → ℕ) {d : ℤ} {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hh : f1IsHomog d U f) :
    f1IsHomog (d - (f4MultiLen β : ℤ)) U (f4IterYP α β f) :=
  s4IterP_homog β hU hUc (s4IterY_analyticOnNhd α hf) (s4IterY_homog α hU hUc hf hh)

/-- Weyl conversion `f1DropWeylConv c` preserves analyticity, joint analyticity, homogeneity, and congruence. -/
private theorem s4WeylConv_analytic (c : ℂ) {U : Set F1PhasePt} {P : F1DropSym}
    (hP : ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece P r) U) (k : ℕ) :
    AnalyticOnNhd ℂ (f1Piece (f1DropWeylConv c P) k) U := fun q hq => by
  unfold f1Piece f1DropWeylConv f1MultiSum
  refine Finset.analyticAt_fun_sum _ fun r _ => Finset.analyticAt_fun_sum _ fun a0 _ =>
    Finset.analyticAt_fun_sum _ fun a1 _ => ?_
  exact analyticAt_const.mul (s4IterP_analyticOnNhd _ (s4IterY_analyticOnNhd _ (hP r)) q hq)

private theorem s4WeylConv_joint_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℂ) {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {P : E → F1DropSym}
    (hP : ∀ r : ℕ, AnalyticOnNhd ℂ (fun x : E × F1PhasePt => P x.1 r x.2.1 x.2.2) (Ω ×ˢ U)) (k : ℕ) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => f1DropWeylConv c (P x.1) k x.2.1 x.2.2) (Ω ×ˢ U) := fun x hx => by
  unfold f1DropWeylConv f1MultiSum
  refine Finset.analyticAt_fun_sum _ fun r _ => Finset.analyticAt_fun_sum _ fun a0 _ =>
    Finset.analyticAt_fun_sum _ fun a1 _ => ?_
  exact analyticAt_const.mul (s4JointIterYP_analyticOnNhd _ _ hΩ hU (hP r) x hx)

private theorem s4WeylConv_homog (c : ℂ) {m : ℤ} {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {P : F1DropSym} (hP : ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece P r) U ∧ f1IsHomog (m - (r : ℤ)) U (f1Piece P r))
    (k : ℕ) : f1IsHomog (m - (k : ℤ)) U (f1Piece (f1DropWeylConv c P) k) := by
  intro q hq lam hlam
  unfold f1Piece f1DropWeylConv f1MultiSum
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr => ?_
  have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a0 ha0 => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a1 ha1 => ?_
  have ha0' := Finset.mem_range.mp ha0; have ha1' := Finset.mem_range.mp ha1
  set α : Fin 3 → ℕ := ![a0, a1, k - r - a0 - a1]
  have hlen : f4MultiLen α = k - r := by
    simp only [f4MultiLen, α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
  have hhom := s4IterYP_homog α α hU hUc (hP r).1 (hP r).2 q hq lam hlam
  unfold f4IterYP at hhom
  dsimp only
  rw [hhom, hlen, show m - (r : ℤ) - ((k - r : ℕ) : ℤ) = m - (k : ℤ) by omega]
  ring

private theorem s4WeylConv_congr (c : ℂ) {U : Set F1PhasePt} (hU : IsOpen U) {P Q : F1DropSym}
    (hEq : ∀ r : ℕ, Set.EqOn (f1Piece P r) (f1Piece Q r) U) (k : ℕ) :
    Set.EqOn (f1Piece (f1DropWeylConv c P) k) (f1Piece (f1DropWeylConv c Q) k) U := by
  intro q hq
  unfold f1Piece f1DropWeylConv f1MultiSum
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
  dsimp only
  rw [s4IterP_congr _ hU (s4IterY_congr _ hU (hEq r)) hq]

private theorem s4WeylConv_congr_pt (c : ℂ) {U : Set F1PhasePt} (hU : IsOpen U) {P Q : F1DropSym}
    (hEq : ∀ r : ℕ, Set.EqOn (f1Piece P r) (f1Piece Q r) U) (k : ℕ) {q : F1PhasePt} (hq : q ∈ U) :
    f1DropWeylConv c P k q.1 q.2 = f1DropWeylConv c Q k q.1 q.2 :=
  s4WeylConv_congr c hU hEq k hq

private theorem s4DropWeylConv_zero (P : F1DropSym) (k : ℕ) (q : F1PhasePt) :
    f1DropWeylConv 0 P k q.1 q.2 = P k q.1 q.2 := by
  unfold f1DropWeylConv
  rw [Finset.sum_eq_single k]
  · simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece]
  · intro r hr hne
    have hpos : k - r ≠ 0 := by have := Finset.mem_range.mp hr; omega
    unfold f1MultiSum
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
    dsimp only; rw [zero_pow hpos, zero_mul, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h

private theorem s4NormalToWeyl_WeylToNormal (hBds : T_f_4_weyl_gevrey_bounds_v1) {U : Set F1PhasePt} (hU : IsOpen U) {P : F1DropSym}
    (hP : ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece P r) U) (k : ℕ) :
    ∀ q ∈ U, f1NormalToWeyl (f1WeylToNormal P) k q.1 q.2 = P k q.1 q.2 := fun q hq => by
  unfold f1NormalToWeyl f1WeylToNormal
  rw [s4WeylConv_comp hBds _ _ hU hP k q hq, show (-(1 / 2 : ℂ)) + (1 / 2 : ℂ) = 0 by ring, s4DropWeylConv_zero]

private theorem s4WeylToNormal_NormalToWeyl (hBds : T_f_4_weyl_gevrey_bounds_v1) {U : Set F1PhasePt} (hU : IsOpen U) {P : F1DropSym}
    (hP : ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece P r) U) (k : ℕ) :
    ∀ q ∈ U, f1WeylToNormal (f1NormalToWeyl P) k q.1 q.2 = P k q.1 q.2 := fun q hq => by
  unfold f1NormalToWeyl f1WeylToNormal
  rw [s4WeylConv_comp hBds _ _ hU hP k q hq, show (1 / 2 : ℂ) + (-(1 / 2 : ℂ)) = 0 by ring, s4DropWeylConv_zero]

/-- Homogeneity of `f4WeylInteract` on conic `U_src`. -/
private theorem s4WeylInteract_homog
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D_t : Set ℂ} {Ω_μ : Set E} {U_src U_tgt U_big : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    {B : ℂ → E → F1DropSym} {P : F1DropSym} {m : ℤ} {μ : E}
    (hFlow : f4IsClassicalTubeFlow D_t Ω_μ U_src U_tgt U_big H Φ Ψ)
    (hμ : μ ∈ Ω_μ)
    (hB : ∀ t ∈ D_t, ∀ l : ℕ, AnalyticOnNhd ℂ (f1Piece (B t μ) l) U_big ∧ f1IsHomog (1 - (l : ℤ)) U_big (f1Piece (B t μ) l))
    (hP : ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece P r) U_src ∧ f1IsHomog (m - (r : ℤ)) U_src (f1Piece P r))
    (hVana : ∀ r : ℕ, ∀ t ∈ D_t, AnalyticOnNhd ℂ (f1Piece (f4WeylInteract (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) P t) r) U_src) :
    ∀ (r : ℕ), ∀ t ∈ D_t,
      f1IsHomog (m - (r : ℤ)) U_src (f1Piece (f4WeylInteract (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) P t) r) := by
  have ⟨hDt, _, hUsrc, hUcsrc, _, _, hUbig, hUcbig, _, _, _, hΦana, _, _, hΨbig, _, _, hΦeq, hΨeq, _⟩ := hFlow
  have hConj_homog : ∀ (τ : ℂ), τ ∈ D_t → ∀ (Δ : ℕ) (d : ℤ) (f : F1PhasePt → ℂ),
      AnalyticOnNhd ℂ f U_src → f1IsHomog d U_src f →
      f1IsHomog (d - (Δ : ℤ)) U_src (f4ConjDropOp (B τ μ) (Φ τ μ) (Ψ τ μ) Δ f) := by
    intro τ hτ Δ d f hf hfh z hz c hc
    unfold f4ConjDropOp f4WeylDropOp f4WeylDiffOp f4MultiSum6 f1MultiSum
    rw [hΨeq τ hτ μ hμ z hz c hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hlΔ : l ≤ Δ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a0 ha0 => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a1 ha1 => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b0 hb0 => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b1 hb1 => ?_
    set α : Fin 3 → ℕ := ![a0, a1, a - a0 - a1]
    set β : Fin 3 → ℕ := ![b0, b1, (Δ + 1 - l) - a - b0 - b1]
    have hlen : f4MultiLen α + f4MultiLen β = Δ + 1 - l := by
      have := Finset.mem_range.mp ha; have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1
      have := Finset.mem_range.mp hb0; have := Finset.mem_range.mp hb1
      simp only [f4MultiLen, α, β, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
    have hq_big : Ψ τ μ z ∈ U_big := (hΨbig τ hτ μ hμ z hz).1
    -- Homogeneity of `f4WeylCommCoeff`: degree `1 - l - |α|`:
    have hBhom : f4WeylCommCoeff (B τ μ) l α β ((Ψ τ μ z).1, c • (Ψ τ μ z).2) =
        c ^ (1 - (l : ℤ) - (f4MultiLen α : ℤ)) * f4WeylCommCoeff (B τ μ) l α β (Ψ τ μ z) := by
      unfold f4WeylCommCoeff
      split_ifs
      · have hh := s4IterYP_homog β α hUbig hUcbig (hB τ hτ l).1 (hB τ hτ l).2 (Ψ τ μ z) hq_big c hc
        unfold f4IterYP at hh; rw [hh]; ring
      · rw [mul_zero]
    -- Local homogeneity of `g := fun q => f (Φ τ μ q)` on open conic neighborhood `W := {q ∈ U_big | Φ τ μ q ∈ U_src}`:
    let W : Set F1PhasePt := {q ∈ U_big | Φ τ μ q ∈ U_src}
    have hWopen : IsOpen W := by
      have hΦpt : ContinuousOn (Φ τ μ) U_big := fun q hq =>
        ((hΦana (τ, μ, q) ⟨hτ, hμ, hq⟩).comp (f := fun u : F1PhasePt => (τ, μ, u))
          (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).continuousAt.continuousWithinAt
      exact hΦpt.isOpen_inter_preimage hUbig hUsrc
    have hWconic : f1IsConic W := fun q ⟨hqb, hqs⟩ lam hlam =>
      ⟨hUcbig q hqb lam hlam, by rw [hΦeq τ hτ μ hμ q hqb lam hlam]; exact hUcsrc _ hqs lam hlam⟩
    have hqW : Ψ τ μ z ∈ W := ⟨hq_big, by rw [(hΨbig τ hτ μ hμ z hz).2]; exact hz⟩
    have hg_ana : AnalyticOnNhd ℂ (fun q => f (Φ τ μ q)) W := fun q ⟨hqb, hqs⟩ =>
      (hf (Φ τ μ q) hqs).comp
        ((hΦana (τ, μ, q) ⟨hτ, hμ, hqb⟩).comp (f := fun u : F1PhasePt => (τ, μ, u))
          (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)))
    have hg_hom : f1IsHomog d W (fun q => f (Φ τ μ q)) := fun q ⟨hqb, hqs⟩ lam hlam => by
      dsimp only; rw [hΦeq τ hτ μ hμ q hqb lam hlam]; exact hfh (Φ τ μ q) hqs lam hlam
    have hfhom := s4IterYP_homog α β hWopen hWconic hg_ana hg_hom (Ψ τ μ z) hqW c hc
    dsimp only; rw [hBhom, hfhom]
    have hexp : c ^ (1 - (l : ℤ) - (f4MultiLen α : ℤ)) * c ^ (d - (f4MultiLen β : ℤ)) = c ^ (d - (Δ : ℤ)) := by
      rw [← zpow_add₀ hc]
      congr 1; omega
    calc c ^ (1 - (l : ℤ) - (f4MultiLen α : ℤ)) * f4WeylCommCoeff (B τ μ) l α β (Ψ τ μ z) *
          (c ^ (d - (f4MultiLen β : ℤ)) * f4IterYP α β (fun q => f (Φ τ μ q)) (Ψ τ μ z))
        = (c ^ (1 - (l : ℤ) - (f4MultiLen α : ℤ)) * c ^ (d - (f4MultiLen β : ℤ))) *
            (f4WeylCommCoeff (B τ μ) l α β (Ψ τ μ z) * f4IterYP α β (fun q => f (Φ τ μ q)) (Ψ τ μ z)) := by ring
      _ = c ^ (d - (Δ : ℤ)) *
            (f4WeylCommCoeff (B τ μ) l α β (Ψ τ μ z) * f4IterYP α β (fun q => f (Φ τ μ q)) (Ψ τ μ z)) := by rw [hexp]
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    cases r with
    | zero =>
      intro t _ z hz c hc
      simpa [f1Piece, f4WeylInteract, f4WeylInteractPrefix] using (hP 0).2 z hz c hc
    | succ r =>
      intro t ht z hz c hc
      unfold f1Piece f4WeylInteract
      conv_lhs => unfold f4WeylInteractPrefix
      conv_rhs => unfold f4WeylInteractPrefix
      dsimp only
      simp only [show ¬ (r + 1 ≤ r) by omega, ↓reduceIte, mul_add]
      have hp := (hP (r + 1)).2 z hz c hc
      rw [show P (r + 1) z.1 (c • z.2) = c ^ (m - ((r + 1 : ℕ) : ℤ)) * P (r + 1) z.1 z.2 from hp]
      apply congrArg (fun w => c ^ (m - ((r + 1 : ℕ) : ℤ)) * P (r + 1) z.1 z.2 + w)
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hst : (s : ℂ) * t ∈ D_t := hDt.2.2 t ht s hs
      rw [← mul_assoc, mul_comm (c ^ (m - ((r + 1 : ℕ) : ℤ))) t, mul_assoc]
      apply congrArg (fun w => t * w)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Δ hΔ => ?_
      have hΔ1 : 1 ≤ Δ := (Finset.mem_Icc.mp hΔ).1
      have hΔle : Δ ≤ r + 1 := (Finset.mem_Icc.mp hΔ).2
      have hEqf : f1Piece (f4WeylInteractPrefix (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) P r ((s : ℂ) * t)) (r + 1 - Δ) =
          f1Piece (f4WeylInteract (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) P ((s : ℂ) * t)) (r + 1 - Δ) := by
        ext w; exact s4WeylInteractPrefix_stab _ _ _ _ r (r + 1 - Δ) (by omega) _ w.1 w.2
      rw [hEqf]
      have hch := hConj_homog ((s : ℂ) * t) hst Δ (m - ((r + 1 - Δ : ℕ) : ℤ)) _
        (hVana (r + 1 - Δ) ((s : ℂ) * t) hst) (ih (r + 1 - Δ) (by omega) ((s : ℂ) * t) hst) z hz c hc
      rw [show m - ((r + 1 - Δ : ℕ) : ℤ) - (Δ : ℤ) = m - ((r + 1 : ℕ) : ℤ) by omega] at hch
      exact hch

/-- Sheaf locality of `f4WeylInteract`: depends only on the germ of `P` in any open `W ⊆ U_src`. -/
private theorem s4WeylInteract_local
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D_t : Set ℂ} {Ω_μ : Set E} {U_src U_tgt U_big W : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    {B : ℂ → E → F1DropSym} {P P' : F1DropSym} {μ : E}
    (hFlow : f4IsClassicalTubeFlow D_t Ω_μ U_src U_tgt U_big H Φ Ψ)
    (hμ : μ ∈ Ω_μ) (hW : IsOpen W) (hWU : W ⊆ U_src)
    (hEq : ∀ r : ℕ, Set.EqOn (f1Piece P r) (f1Piece P' r) W) :
    ∀ (r : ℕ), ∀ t ∈ D_t, ∀ z ∈ W,
      f4WeylInteract (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) P t r z.1 z.2 =
        f4WeylInteract (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) P' t r z.1 z.2 := by
  have ⟨hDt, _, _, _, _, _, hUbig, _, _, _, _, hΦana, _, _, hΨbig, _, _, _, _, _⟩ := hFlow
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    cases r with
    | zero =>
      intro t _ z hz
      simpa [f1Piece, f4WeylInteract, f4WeylInteractPrefix] using hEq 0 hz
    | succ r =>
      intro t ht z hz
      unfold f4WeylInteract
      conv_lhs => unfold f4WeylInteractPrefix
      conv_rhs => unfold f4WeylInteractPrefix
      dsimp only
      simp only [show ¬ (r + 1 ≤ r) by omega, ↓reduceIte]
      rw [show P (r + 1) z.1 z.2 = P' (r + 1) z.1 z.2 from hEq (r + 1) hz]
      apply congrArg (fun w => P' (r + 1) z.1 z.2 + w)
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hst : (s : ℂ) * t ∈ D_t := hDt.2.2 t ht s hs
      apply congrArg (fun w => t * w)
      refine Finset.sum_congr rfl fun Δ hΔ => ?_
      have hΔ1 : 1 ≤ Δ := (Finset.mem_Icc.mp hΔ).1
      unfold f4ConjDropOp f4WeylDropOp f4WeylDiffOp f4MultiSum6 f1MultiSum
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      dsimp only; congr 1
      -- Both pullbacks agree on the open neighborhood `{q ∈ U_big | Φ (s*t) μ q ∈ W}` of `Ψ (s*t) μ z`!
      let V : Set F1PhasePt := {q ∈ U_big | Φ ((s : ℂ) * t) μ q ∈ W}
      have hΦcont : ContinuousOn (Φ ((s : ℂ) * t) μ) U_big := fun q hq =>
        ((hΦana (((s : ℂ) * t), μ, q) ⟨hst, hμ, hq⟩).comp (f := fun u : F1PhasePt => (((s : ℂ) * t), μ, u))
          (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).continuousAt.continuousWithinAt
      have hVopen : IsOpen V := hΦcont.isOpen_inter_preimage hUbig hW
      have hqV : Ψ ((s : ℂ) * t) μ z ∈ V :=
        ⟨(hΨbig ((s : ℂ) * t) hst μ hμ z (hWU hz)).1, by rw [(hΨbig ((s : ℂ) * t) hst μ hμ z (hWU hz)).2]; exact hz⟩
      refine s4IterYP_congr _ _ hVopen (fun q hq => ?_) hqV
      have hle : r + 1 - Δ ≤ r := by omega
      unfold f1Piece
      rw [s4WeylInteractPrefix_stab _ _ _ _ r (r + 1 - Δ) hle,
          s4WeylInteractPrefix_stab _ _ _ _ r (r + 1 - Δ) hle]
      exact ih (r + 1 - Δ) (by omega) ((s : ℂ) * t) hst (Φ ((s : ℂ) * t) μ q) hq.2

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
private theorem s4Local_left_inv_of_right_inv {U_big U_src : Set F1PhasePt}
    (hUbig : IsOpen U_big) (hUsrc : IsOpen U_src)
    {Φ Ψ : F1PhasePt → F1PhasePt}
    (hΦ : AnalyticOnNhd ℂ Φ U_big) (hΨ : AnalyticOnNhd ℂ Ψ U_src)
    (hΨsub : ∀ z ∈ U_src, Ψ z ∈ U_big ∧ Φ (Ψ z) = z)
    {z : F1PhasePt} (hz : z ∈ U_src) :
    ∃ V : Set F1PhasePt, IsOpen V ∧ Ψ z ∈ V ∧ V ⊆ U_big ∧
      ∀ q ∈ V, Φ q ∈ U_src ∧ Ψ (Φ q) = q := by
  set q0 := Ψ z
  have hq0 : q0 ∈ U_big := (hΨsub z hz).1
  have hΦq0 : Φ q0 = z := (hΨsub z hz).2
  set A : F1PhasePt →L[ℂ] F1PhasePt := fderiv ℂ Φ q0
  set B : F1PhasePt →L[ℂ] F1PhasePt := fderiv ℂ Ψ z
  have hAB : A.comp B = ContinuousLinearMap.id ℂ F1PhasePt := by
    have hcomp : HasFDerivAt (fun w => Φ (Ψ w)) (A.comp B) z :=
      (hΦ q0 hq0).differentiableAt.hasFDerivAt.comp z (hΨ z hz).differentiableAt.hasFDerivAt
    have hEq : (fun w => Φ (Ψ w)) =ᶠ[nhds z] id :=
      Filter.eventually_of_mem (hUsrc.mem_nhds hz) fun w hw => (hΨsub w hw).2
    exact (hcomp.congr_of_eventuallyEq hEq.symm).unique (hasFDerivAt_id z)
  have hAsurj : Function.Surjective A.toLinearMap := fun y =>
    ⟨B y, congrArg (fun T : F1PhasePt →L[ℂ] F1PhasePt => T y) hAB⟩
  have hAinj : Function.Injective A.toLinearMap := LinearMap.injective_iff_surjective.mpr hAsurj
  have hBA : B.comp A = ContinuousLinearMap.id ℂ F1PhasePt := by
    apply ContinuousLinearMap.ext; intro v
    exact hAinj (congrArg (fun T : F1PhasePt →L[ℂ] F1PhasePt => T (A v)) hAB)
  have hstrict : HasStrictFDerivAt Φ A q0 := (hΦ q0 hq0).hasStrictFDerivAt
  set c : ℝ := ‖B‖
  have hc0 : 0 ≤ c := norm_nonneg B
  set r : ℝ := (2 * (c + 1))⁻¹
  have hrpos : 0 < r := inv_pos.mpr (by positivity)
  have hev := Asymptotics.isLittleO_iff.mp hstrict.isLittleO hrpos
  rw [nhds_prod_eq] at hev
  obtain ⟨s1, hs1, s2, hs2, hsub⟩ := Filter.mem_prod_iff.mp hev
  obtain ⟨ε1, hε1, hball1⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs1 hs2)
  obtain ⟨ε2, hε2, hball2⟩ := Metric.isOpen_iff.mp hUbig q0 hq0
  set ε := min ε1 ε2
  have hεpos : 0 < ε := lt_min hε1 hε2
  set W := Metric.ball q0 ε
  have hW_inj : ∀ x ∈ W, ∀ y ∈ W, Φ x = Φ y → x = y := by
    intro x hx y hy hxy
    have hx1 : x ∈ s1 := (hball1 (Metric.ball_subset_ball (min_le_left _ _) hx)).1
    have hy2 : y ∈ s2 := (hball1 (Metric.ball_subset_ball (min_le_left _ _) hy)).2
    have hbd := hsub (Set.mk_mem_prod hx1 hy2)
    rw [Set.mem_ofPred_eq] at hbd
    dsimp only at hbd
    rw [hxy, sub_self, zero_sub, norm_neg] at hbd
    have hnorm : ‖x - y‖ ≤ c * ‖A (x - y)‖ := by
      have hid : B (A (x - y)) = x - y := congrArg (fun T : F1PhasePt →L[ℂ] F1PhasePt => T (x - y)) hBA
      calc ‖x - y‖ = ‖B (A (x - y))‖ := by rw [hid]
        _ ≤ c * ‖A (x - y)‖ := B.le_opNorm (A (x - y))
    have hcr : c * r < 1 := by
      rw [mul_inv_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (c + 1))]
      linarith
    have hle : ‖x - y‖ ≤ (c * r) * ‖x - y‖ := by
      calc ‖x - y‖ ≤ c * ‖A (x - y)‖ := hnorm
        _ ≤ c * (r * ‖x - y‖) := mul_le_mul_of_nonneg_left hbd hc0
        _ = (c * r) * ‖x - y‖ := by ring
    have h0 : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hWopen : IsOpen W := Metric.isOpen_ball
  have hWsub : W ⊆ U_big := (Metric.ball_subset_ball (min_le_right _ _)).trans hball2
  -- Shrink `W` to `V := {q ∈ W | Φ q ∈ U_src ∧ Ψ (Φ q) ∈ W}`:
  have hΦcont : ContinuousOn Φ W := fun q hq => (hΦ q (hWsub hq)).continuousAt.continuousWithinAt
  set V0 := {q ∈ W | Φ q ∈ U_src}
  have hV0open : IsOpen V0 := hΦcont.isOpen_inter_preimage hWopen hUsrc
  have hΨΦcont : ContinuousOn (fun q => Ψ (Φ q)) V0 := fun q hq =>
    ((hΨ (Φ q) hq.2).continuousAt.comp (hΦ q (hWsub hq.1)).continuousAt).continuousWithinAt
  set V := {q ∈ V0 | Ψ (Φ q) ∈ W}
  have hVopen : IsOpen V := hΨΦcont.isOpen_inter_preimage hV0open hWopen
  have hq0V : q0 ∈ V := ⟨⟨Metric.mem_ball_self hεpos, by rwa [hΦq0]⟩, by rw [hΦq0]; exact Metric.mem_ball_self hεpos⟩
  refine ⟨V, hVopen, hq0V, fun q hq => hWsub hq.1.1, fun q hq => ⟨hq.1.2, ?_⟩⟩
  exact hW_inj (Ψ (Φ q)) hq.2 q hq.1.1 (hΨsub (Φ q) hq.1.2).2

/-- Hamiltonian vector field `v_H(q) = (∂_p H(q), -∂_y H(q))` on phase space. -/
private def s4HamVec (H : F1PhasePt → ℂ) (q : F1PhasePt) : F1PhasePt :=
  (fun i => f1DP i H q, fun i => -f1DY i H q)

private theorem s4FDeriv_hamVec (H f : F1PhasePt → ℂ) (q : F1PhasePt) :
    fderiv ℂ f q (s4HamVec H q) = f1Poisson H f q := by
  conv_lhs => rw [s4PhasePt_decomp (s4HamVec H q)]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, s4HamVec, f1Poisson]
  refine Finset.sum_congr rfl fun i _ => ?_
  change f1DP i H q * f1DY i f q + (-f1DY i H q) * f1DP i f q = _
  ring

/-- Time-derivative chain rule for `τ ↦ F(τ, Φ τ μ q)` along the classical tube flow. -/
private theorem s4Pullback_chain_rule
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D_t : Set ℂ} {Ω_μ : Set E} {U_src U_tgt U_big : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    (hFlow : f4IsClassicalTubeFlow D_t Ω_μ U_src U_tgt U_big H Φ Ψ)
    {μ : E} (hμ : μ ∈ Ω_μ)
    {F : ℂ × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (D_t ×ˢ U_src))
    {t : ℂ} (ht : t ∈ D_t) {q : F1PhasePt} (hq_big : q ∈ U_big) (hΦq : Φ t μ q ∈ U_src) :
    HasDerivAt (fun τ => F (τ, Φ τ μ q))
      (deriv (fun τ => F (τ, Φ t μ q)) t + f1Poisson (H t μ) (fun w => F (t, Φ t μ w)) q) t := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, hΦana, _, _, _, _, _, _, _, hΦode⟩ := hFlow
  have hΦ_d1 : HasDerivAt (fun τ => (Φ τ μ q).1) (fun i => f1Poisson (H t μ) (fun w => (Φ t μ w).1 i) q) t :=
    s4HasDerivAt_pi fun i => (hΦode t ht μ hμ q hq_big i).1
  have hΦ_d2 : HasDerivAt (fun τ => (Φ τ μ q).2) (fun i => f1Poisson (H t μ) (fun w => (Φ t μ w).2 i) q) t :=
    s4HasDerivAt_pi fun i => (hΦode t ht μ hμ q hq_big i).2
  set vΦ : F1PhasePt :=
    (fun i => f1Poisson (H t μ) (fun w => (Φ t μ w).1 i) q,
     fun i => f1Poisson (H t μ) (fun w => (Φ t μ w).2 i) q)
  have hΦ_d : HasDerivAt (fun τ => Φ τ μ q) vΦ t := hΦ_d1.prodMk hΦ_d2
  have hpair : HasDerivAt (fun τ => (τ, Φ τ μ q)) (1, vΦ) t := (hasDerivAt_id t).prodMk hΦ_d
  have hcomp := (hF (t, Φ t μ q) ⟨ht, hΦq⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt t hpair
  have hsplit : (1, vΦ) = ((1 : ℂ), (0 : F1PhasePt)) + ((0 : ℂ), vΦ) := by ext <;> simp
  have ht_deriv : fderiv ℂ F (t, Φ t μ q) ((1 : ℂ), (0 : F1PhasePt)) = deriv (fun τ => F (τ, Φ t μ q)) t := by
    have hL : HasDerivAt (fun τ : ℂ => (τ, Φ t μ q)) ((1 : ℂ), (0 : F1PhasePt)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (Φ t μ q))
    exact ((hF (t, Φ t μ q) ⟨ht, hΦq⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt t hL).deriv.symm
  have hΦ_vec : vΦ = fderiv ℂ (Φ t μ) q (s4HamVec (H t μ) q) := by
    have hΦdiff : DifferentiableAt ℂ (Φ t μ) q :=
      ((hΦana (t, μ, q) ⟨ht, hμ, hq_big⟩).comp (f := fun u : F1PhasePt => (t, μ, u))
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).differentiableAt
    ext i
    · have h1 := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
        (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt.comp q hΦdiff.hasFDerivAt
      have heq : fderiv ℂ (fun w => (Φ t μ w).1 i) q (s4HamVec (H t μ) q) = ((fderiv ℂ (Φ t μ) q) (s4HamVec (H t μ) q)).1 i :=
        congrArg (fun T : F1PhasePt →L[ℂ] ℂ => T (s4HamVec (H t μ) q)) h1.fderiv
      change f1Poisson (H t μ) (fun w => (Φ t μ w).1 i) q = _
      rw [← s4FDeriv_hamVec (H t μ) (fun w => (Φ t μ w).1 i) q, heq]
    · have h2 := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
        (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt.comp q hΦdiff.hasFDerivAt
      have heq : fderiv ℂ (fun w => (Φ t μ w).2 i) q (s4HamVec (H t μ) q) = ((fderiv ℂ (Φ t μ) q) (s4HamVec (H t μ) q)).2 i :=
        congrArg (fun T : F1PhasePt →L[ℂ] ℂ => T (s4HamVec (H t μ) q)) h2.fderiv
      change f1Poisson (H t μ) (fun w => (Φ t μ w).2 i) q = _
      rw [← s4FDeriv_hamVec (H t μ) (fun w => (Φ t μ w).2 i) q, heq]
  have hx_deriv : fderiv ℂ F (t, Φ t μ q) ((0 : ℂ), vΦ) = f1Poisson (H t μ) (fun w => F (t, Φ t μ w)) q := by
    have hΦdiff : DifferentiableAt ℂ (Φ t μ) q :=
      ((hΦana (t, μ, q) ⟨ht, hμ, hq_big⟩).comp (f := fun u : F1PhasePt => (t, μ, u))
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).differentiableAt
    have hFt_diff : DifferentiableAt ℂ (fun z => F (t, z)) (Φ t μ q) :=
      ((hF (t, Φ t μ q) ⟨ht, hΦq⟩).comp (f := fun z : F1PhasePt => (t, z))
        (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hsec : fderiv ℂ F (t, Φ t μ q) ((0 : ℂ), vΦ) = fderiv ℂ (fun z => F (t, z)) (Φ t μ q) vΦ := by
      have hfd := (hF (t, Φ t μ q) ⟨ht, hΦq⟩).differentiableAt.hasFDerivAt.comp (Φ t μ q)
        ((hasFDerivAt_const t (Φ t μ q)).prodMk (hasFDerivAt_id (Φ t μ q)))
      exact (congrArg (fun T : F1PhasePt →L[ℂ] ℂ => T vΦ) hfd.fderiv).symm
    have hchain := hFt_diff.hasFDerivAt.comp q hΦdiff.hasFDerivAt
    rw [hsec, hΦ_vec, ← s4FDeriv_hamVec (H t μ) (fun w => F (t, Φ t μ w)) q]
    exact (congrArg (fun T : F1PhasePt →L[ℂ] ℂ => T (s4HamVec (H t μ) q)) hchain.fderiv).symm
  rw [hsplit, map_add, ht_deriv, hx_deriv] at hcomp
  exact hcomp

/-- Time derivative of `τ ↦ Ψ τ μ z` along the classical tube flow: `∂_t Ψ(t, z) = -v_H(t, Ψ t z)`. -/
private theorem s4Psi_hasDerivAt
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D_t : Set ℂ} {Ω_μ : Set E} {U_src U_tgt U_big : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    (hFlow : f4IsClassicalTubeFlow D_t Ω_μ U_src U_tgt U_big H Φ Ψ)
    {μ : E} (hμ : μ ∈ Ω_μ) {t : ℂ} (ht : t ∈ D_t) {z : F1PhasePt} (hz : z ∈ U_src) :
    HasDerivAt (fun τ => Ψ τ μ z) (-s4HamVec (H t μ) (Ψ t μ z)) t := by
  have ⟨hDt, _, hUsrc, _, _, _, hUbig, _, _, _, _, hΦana, hΨana, _, hΨbig, _, _, _, _, hΦode⟩ := hFlow
  set q0 := Ψ t μ z
  have hq0 : q0 ∈ U_big := (hΨbig t ht μ hμ z hz).1
  have hΨ_t_diff : DifferentiableAt ℂ (fun τ => Ψ τ μ z) t :=
    ((hΨana (t, μ, z) ⟨ht, hμ, hz⟩).comp (f := fun τ : ℂ => (τ, μ, z))
      (analyticAt_id.prod (analyticAt_const.prod analyticAt_const))).differentiableAt
  have hΨ_t_d : HasDerivAt (fun τ => Ψ τ μ z) (deriv (fun τ => Ψ τ μ z) t) t := hΨ_t_diff.hasDerivAt
  have hmap_Φ : AnalyticAt ℂ (fun x : ℂ × F1PhasePt => (x.1, μ, x.2)) (t, q0) :=
    ((ContinuousLinearMap.fst ℂ ℂ F1PhasePt).analyticAt (t, q0)).prod
      (analyticAt_const.prod ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).analyticAt (t, q0)))
  have hΦ_diff : DifferentiableAt ℂ (fun x : ℂ × F1PhasePt => Φ x.1 μ x.2) (t, q0) := by
    simpa [Function.comp_def] using
      ((hΦana (t, μ, q0) ⟨ht, hμ, hq0⟩).comp (f := fun x : ℂ × F1PhasePt => (x.1, μ, x.2)) hmap_Φ).differentiableAt
  have hpair : HasDerivAt (fun τ => (τ, Ψ τ μ z)) (1, deriv (fun τ => Ψ τ μ z) t) t :=
    (hasDerivAt_id t).prodMk hΨ_t_d
  have hcomp := hΦ_diff.hasFDerivAt.comp_hasDerivAt t hpair
  have hconst : (fun τ => Φ τ μ (Ψ τ μ z)) =ᶠ[nhds t] fun _ => z :=
    Filter.eventually_of_mem (hDt.1.mem_nhds ht) fun τ hτ => (hΨbig τ hτ μ hμ z hz).2
  have hzero : fderiv ℂ (fun x : ℂ × F1PhasePt => Φ x.1 μ x.2) (t, q0) (1, deriv (fun τ => Ψ τ μ z) t) = 0 :=
    (hcomp.congr_of_eventuallyEq hconst.symm).unique (hasDerivAt_const t z)
  have hsplit : ((1 : ℂ), deriv (fun τ => Ψ τ μ z) t) = ((1 : ℂ), (0 : F1PhasePt)) + ((0 : ℂ), deriv (fun τ => Ψ τ μ z) t) := by
    ext <;> simp
  rw [hsplit, map_add] at hzero
  -- First term is `fderiv ℂ (Φ t μ) q0 (s4HamVec (H t μ) q0)`:
  have hΦ_pt_diff : DifferentiableAt ℂ (Φ t μ) q0 :=
    ((hΦana (t, μ, q0) ⟨ht, hμ, hq0⟩).comp (f := fun u : F1PhasePt => (t, μ, u))
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).differentiableAt
  have h1 : fderiv ℂ (fun x : ℂ × F1PhasePt => Φ x.1 μ x.2) (t, q0) ((1 : ℂ), (0 : F1PhasePt)) =
      fderiv ℂ (Φ t μ) q0 (s4HamVec (H t μ) q0) := by
    have hL : HasDerivAt (fun τ : ℂ => (τ, q0)) ((1 : ℂ), (0 : F1PhasePt)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t q0)
    have hd1 := hΦ_diff.hasFDerivAt.comp_hasDerivAt t hL
    have hd2 : HasDerivAt (fun τ => Φ τ μ q0)
        (fun i => f1Poisson (H t μ) (fun w => (Φ t μ w).1 i) q0,
         fun i => f1Poisson (H t μ) (fun w => (Φ t μ w).2 i) q0) t :=
      (s4HasDerivAt_pi fun i => (hΦode t ht μ hμ q0 hq0 i).1).prodMk
        (s4HasDerivAt_pi fun i => (hΦode t ht μ hμ q0 hq0 i).2)
    rw [hd1.unique hd2]
    ext i
    · have hc := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
        (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt.comp q0 hΦ_pt_diff.hasFDerivAt
      have heq : fderiv ℂ (fun w => (Φ t μ w).1 i) q0 (s4HamVec (H t μ) q0) = ((fderiv ℂ (Φ t μ) q0) (s4HamVec (H t μ) q0)).1 i :=
        congrArg (fun T : F1PhasePt →L[ℂ] ℂ => T (s4HamVec (H t μ) q0)) hc.fderiv
      change f1Poisson (H t μ) (fun w => (Φ t μ w).1 i) q0 = _
      rw [← s4FDeriv_hamVec (H t μ) (fun w => (Φ t μ w).1 i) q0, heq]
    · have hc := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
        (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt.comp q0 hΦ_pt_diff.hasFDerivAt
      have heq : fderiv ℂ (fun w => (Φ t μ w).2 i) q0 (s4HamVec (H t μ) q0) = ((fderiv ℂ (Φ t μ) q0) (s4HamVec (H t μ) q0)).2 i :=
        congrArg (fun T : F1PhasePt →L[ℂ] ℂ => T (s4HamVec (H t μ) q0)) hc.fderiv
      change f1Poisson (H t μ) (fun w => (Φ t μ w).2 i) q0 = _
      rw [← s4FDeriv_hamVec (H t μ) (fun w => (Φ t μ w).2 i) q0, heq]
  -- Second term is `fderiv ℂ (Φ t μ) q0 (deriv (fun τ => Ψ τ μ z) t)`:
  have h2 : fderiv ℂ (fun x : ℂ × F1PhasePt => Φ x.1 μ x.2) (t, q0) ((0 : ℂ), deriv (fun τ => Ψ τ μ z) t) =
      fderiv ℂ (Φ t μ) q0 (deriv (fun τ => Ψ τ μ z) t) := by
    have hfd := hΦ_diff.hasFDerivAt.comp q0 ((hasFDerivAt_const t q0).prodMk (hasFDerivAt_id q0))
    exact (congrArg (fun T : F1PhasePt →L[ℂ] F1PhasePt => T (deriv (fun τ => Ψ τ μ z) t)) hfd.fderiv).symm
  rw [h1, h2, ← map_add] at hzero
  -- `fderiv ℂ (Φ t μ) q0` is injective (right inverse `fderiv ℂ (Ψ t μ) z` in finite dimensions):
  have hΨ_pt_diff : DifferentiableAt ℂ (Ψ t μ) z :=
    ((hΨana (t, μ, z) ⟨ht, hμ, hz⟩).comp (f := fun u : F1PhasePt => (t, μ, u))
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).differentiableAt
  have hAB : (fderiv ℂ (Φ t μ) q0).comp (fderiv ℂ (Ψ t μ) z) = ContinuousLinearMap.id ℂ F1PhasePt := by
    have hc := hΦ_pt_diff.hasFDerivAt.comp z hΨ_pt_diff.hasFDerivAt
    have hEq : (fun w => Φ t μ (Ψ t μ w)) =ᶠ[nhds z] id :=
      Filter.eventually_of_mem (hUsrc.mem_nhds hz) fun w hw => (hΨbig t ht μ hμ w hw).2
    exact (hc.congr_of_eventuallyEq hEq.symm).unique (hasFDerivAt_id z)
  have hAsurj : Function.Surjective (fderiv ℂ (Φ t μ) q0).toLinearMap := fun y =>
    ⟨fderiv ℂ (Ψ t μ) z y, congrArg (fun T : F1PhasePt →L[ℂ] F1PhasePt => T y) hAB⟩
  have hAinj : Function.Injective (fderiv ℂ (Φ t μ) q0).toLinearMap :=
    LinearMap.injective_iff_surjective.mpr hAsurj
  have hsum0 : s4HamVec (H t μ) q0 + deriv (fun τ => Ψ τ μ z) t = 0 :=
    hAinj (hzero.trans (map_zero _).symm)
  have hderiv_eq : deriv (fun τ => Ψ τ μ z) t = -s4HamVec (H t μ) q0 := eq_neg_of_add_eq_zero_right hsum0
  rwa [hderiv_eq] at hΨ_t_d

/-- Time derivative of `f4WeylInteract` on `D_t ×ˢ U_src`. -/
private theorem s4WeylInteract_hasDerivAt (hBds : T_f_4_weyl_gevrey_bounds_v1)
    (hStar : T_holo_star_primitive) (hOsg : T_holo_osgood)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {D_t : Set ℂ} {Ω_μ : Set E} {U_src U_tgt U_big : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    {B : ℂ → E → F1DropSym} {P : E → F1DropSym}
    (hFlow : f4IsClassicalTubeFlow D_t Ω_μ U_src U_tgt U_big H Φ Ψ)
    (hB : ∀ l : ℕ, AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt => B x.1 x.2.1 l x.2.2.1 x.2.2.2) (D_t ×ˢ Ω_μ ×ˢ U_big))
    (hP : ∀ r : ℕ, AnalyticOnNhd ℂ (fun x : E × F1PhasePt => P x.1 r x.2.1 x.2.2) (Ω_μ ×ˢ U_src))
    {μ : E} (hμ : μ ∈ Ω_μ) (r : ℕ) {t : ℂ} (ht : t ∈ D_t) {z : F1PhasePt} (hz : z ∈ U_src) :
    HasDerivAt (fun τ => f4WeylInteract (fun σ => B σ μ) (fun σ => Φ σ μ) (fun σ => Ψ σ μ) (P μ) τ r z.1 z.2)
      (if r = 0 then 0
       else ∑ Δ ∈ Finset.Icc 1 r,
         f4ConjDropOp (B t μ) (Φ t μ) (Ψ t μ) Δ
           (f1Piece (f4WeylInteract (fun σ => B σ μ) (fun σ => Φ σ μ) (fun σ => Ψ σ μ) (P μ) t) (r - Δ)) z) t := by
  have ⟨hDt, hΩ, hUsrc, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hFlow
  cases r with
  | zero =>
    simp only [↓reduceIte]
    have hEq : (fun τ => f4WeylInteract (fun σ => B σ μ) (fun σ => Φ σ μ) (fun σ => Ψ σ μ) (P μ) τ 0 z.1 z.2) =
        fun _ => P μ 0 z.1 z.2 := by ext τ; simp [f4WeylInteract, f4WeylInteractPrefix]
    rw [hEq]; exact hasDerivAt_const t _
  | succ r =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hBpt : ∀ τ ∈ D_t, ∀ μ' ∈ Ω_μ, ∀ l : ℕ, AnalyticOnNhd ℂ (f1Piece (B τ μ') l) U_big := fun τ hτ μ' hμ' l w hw =>
      (hB l (τ, μ', w) ⟨hτ, hμ', hw⟩).comp (f := fun u : F1PhasePt => (τ, μ', u))
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
    let F : ℂ × E × F1PhasePt → ℂ := fun x =>
      ∑ Δ ∈ Finset.Icc 1 (r + 1), ∑ j ∈ Finset.range (Δ + 2),
        s4StepJ (B x.1 x.2.1) (Φ x.1 x.2.1) (Ψ x.1 x.2.1) Δ j
          (fun w => f4WeylInteract (fun σ => B σ x.2.1) (fun σ => Φ σ x.2.1) (fun σ => Ψ σ x.2.1)
            (P x.2.1) x.1 (r + 1 - Δ) w.1 w.2) x.2.2
    have hF_ana : AnalyticOnNhd ℂ F (D_t ×ˢ Ω_μ ×ˢ U_src) := by
      intro x hx
      refine Finset.analyticAt_fun_sum _ fun Δ hΔ => Finset.analyticAt_fun_sum _ fun j _ => ?_
      unfold s4StepJ f4MultiSum6 f1MultiSum
      refine Finset.analyticAt_fun_sum _ fun a _ => Finset.analyticAt_fun_sum _ fun a0 _ =>
        Finset.analyticAt_fun_sum _ fun a1 _ => Finset.analyticAt_fun_sum _ fun b0 _ =>
          Finset.analyticAt_fun_sum _ fun b1 _ => ?_
      have hc := s4ConjDiffCoeff_joint_analytic hBds hFlow hB Δ ![a0, a1, a - a0 - a1] ![b0, b1, j - a - b0 - b1] x hx
      let sw : (ℂ × E) × F1PhasePt →L[ℂ] ℂ × E × F1PhasePt :=
        ((ContinuousLinearMap.fst ℂ ℂ E).comp (ContinuousLinearMap.fst ℂ (ℂ × E) F1PhasePt)).prod
          (((ContinuousLinearMap.snd ℂ ℂ E).comp (ContinuousLinearMap.fst ℂ (ℂ × E) F1PhasePt)).prod
            (ContinuousLinearMap.snd ℂ (ℂ × E) F1PhasePt))
      let sw' : ℂ × E × F1PhasePt →L[ℂ] (ℂ × E) × F1PhasePt :=
        ((ContinuousLinearMap.fst ℂ ℂ (E × F1PhasePt)).prod
          ((ContinuousLinearMap.fst ℂ E F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt)))).prod
          ((ContinuousLinearMap.snd ℂ E F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt)))
      have hV' : AnalyticOnNhd ℂ (fun y : (ℂ × E) × F1PhasePt =>
          f4WeylInteract (fun σ => B σ y.1.2) (fun σ => Φ σ y.1.2) (fun σ => Ψ σ y.1.2)
            (P y.1.2) y.1.1 (r + 1 - Δ) y.2.1 y.2.2) ((D_t ×ˢ Ω_μ) ×ˢ U_src) := fun y hy =>
        (s4WeylInteract_joint_analytic hBds hFlow hB hP (r + 1 - Δ) (sw y) ⟨hy.1.1, hy.1.2, hy.2⟩).comp (sw.analyticAt y)
      exact hc.mul ((s4JointIterYP_analyticOnNhd _ _ (hDt.1.prod hΩ) hUsrc hV' (sw' x) ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩).comp (sw'.analyticAt x))
    have hF_eq : ∀ τ ∈ D_t, ∀ w ∈ U_src,
        F (τ, μ, w) = ∑ Δ ∈ Finset.Icc 1 (r + 1),
          f4ConjDropOp (B τ μ) (Φ τ μ) (Ψ τ μ) Δ
            (f1Piece (f4WeylInteract (fun σ => B σ μ) (fun σ => Φ σ μ) (fun σ => Ψ σ μ) (P μ) τ) (r + 1 - Δ)) w := by
      intro τ hτ w hw
      refine Finset.sum_congr rfl fun Δ _ => ?_
      have hfAna : AnalyticOnNhd ℂ (fun u => f4WeylInteract (fun σ => B σ μ) (fun σ => Φ σ μ) (fun σ => Ψ σ μ)
          (P μ) τ (r + 1 - Δ) u.1 u.2) U_src := fun u hu =>
        (s4WeylInteract_joint_analytic hBds hFlow hB hP (r + 1 - Δ) (τ, μ, u) ⟨hτ, hμ, hu⟩).comp
          (f := fun v : F1PhasePt => (τ, μ, v)) (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
      exact ((hBds.2.2.1.2.2.2 E D_t ∅ 0 Ω_μ ∅ U_src U_tgt U_big ∅ ∅ H Φ Ψ B 1 1 1 0 0 1 hFlow
        ⟨le_rfl, Set.empty_subset _, by simp, by simp, Set.empty_subset _, one_pos, one_pos, one_pos, le_rfl,
          by intro u ⟨q, hq, _⟩; exact hq.elim, by intro u ⟨q, hq, _⟩; exact hq.elim,
          by intro u ⟨q, hq, _⟩; exact hq.elim, by intro _ ht'; exact ht'.elim⟩
        hBpt ⟨le_rfl, one_pos, fun x hx => hx.1.elim⟩).1 τ hτ μ hμ Δ _ hfAna w hw).symm
    have hPrim := (s4StarPrimitive_analytic hStar hOsg hDt hΩ hUsrc hF_ana).2 t ht μ hμ z hz
    have hPrim' := hPrim.const_add (P μ (r + 1) z.1 z.2)
    rw [hF_eq t ht z hz] at hPrim'
    refine hPrim'.congr_of_eventuallyEq (Filter.eventually_of_mem (hDt.1.mem_nhds ht) fun τ hτ => ?_)
    unfold f4WeylInteract
    conv_lhs => unfold f4WeylInteractPrefix
    dsimp only
    rw [ite_eq_right (by omega : ¬ (r + 1 ≤ r)), ite_eq_left rfl]
    apply congrArg (fun w => P μ (r + 1) z.1 z.2 + w)
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hst : (s : ℂ) * τ ∈ D_t := hDt.2.2 τ hτ s hs
    rw [hF_eq ((s : ℂ) * τ) hst z hz]
    apply congrArg (fun w => τ * w)
    refine Finset.sum_congr rfl fun Δ hΔ => ?_
    have hΔ1 : 1 ≤ Δ := (Finset.mem_Icc.mp hΔ).1
    have hEqf : f1Piece (f4WeylInteractPrefix (fun σ => B σ μ) (fun σ => Φ σ μ) (fun σ => Ψ σ μ) (P μ) r ((s : ℂ) * τ)) (r + 1 - Δ) =
        f1Piece (f4WeylInteract (fun σ => B σ μ) (fun σ => Φ σ μ) (fun σ => Ψ σ μ) (P μ) ((s : ℂ) * τ)) (r + 1 - Δ) := by
      ext w; exact s4WeylInteractPrefix_stab _ _ _ _ r (r + 1 - Δ) (by omega) _ w.1 w.2
    rw [hEqf]

/-- Weyl-level evolution ODE for `f4WeylTransport` at any `(t, q)` with `Φ t μ q ∈ U_src` and `Ψ t μ (Φ t μ q) = q`. -/
private theorem s4WeylTransport_hasDerivAt (hBds : T_f_4_weyl_gevrey_bounds_v1)
    (hStar : T_holo_star_primitive) (hOsg : T_holo_osgood)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {D_t : Set ℂ} {Ω_μ : Set E} {U_src U_tgt U_big : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    {B : ℂ → E → F1DropSym} {P : E → F1DropSym}
    (hFlow : f4IsClassicalTubeFlow D_t Ω_μ U_src U_tgt U_big H Φ Ψ)
    (hB : ∀ l : ℕ, AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt => B x.1 x.2.1 l x.2.2.1 x.2.2.2) (D_t ×ˢ Ω_μ ×ˢ U_big))
    (hBH : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U_big, B t μ 0 q.1 q.2 = H t μ q)
    (hP : ∀ r : ℕ, AnalyticOnNhd ℂ (fun x : E × F1PhasePt => P x.1 r x.2.1 x.2.2) (Ω_μ ×ˢ U_src))
    {μ : E} (hμ : μ ∈ Ω_μ) (r : ℕ) {t : ℂ} (ht : t ∈ D_t) {q : F1PhasePt}
    (hq_big : q ∈ U_big) (hΦq : Φ t μ q ∈ U_src) (hΨΦ : Ψ t μ (Φ t μ q) = q) :
    HasDerivAt (fun τ => f4WeylTransport (fun σ => B σ μ) (fun σ => Φ σ μ) (fun σ => Ψ σ μ) (P μ) τ r q.1 q.2)
      (f1DropWeylComm (B t μ) (f4WeylTransport (fun σ => B σ μ) (fun σ => Φ σ μ) (fun σ => Ψ σ μ) (P μ) t) (r + 1) q.1 q.2) t := by
  have ⟨hDt, hΩ, hUsrc, _, _, _, hUbig, _, _, _, _, hΦana, _, _, _, _, _, _, _, _⟩ := hFlow
  let V : ℂ → F1DropSym := f4WeylInteract (fun σ => B σ μ) (fun σ => Φ σ μ) (fun σ => Ψ σ μ) (P μ)
  let Qw : ℂ → F1DropSym := f4WeylTransport (fun σ => B σ μ) (fun σ => Φ σ μ) (fun σ => Ψ σ μ) (P μ)
  have hVr_ana : AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => V x.1 r x.2.1 x.2.2) (D_t ×ˢ U_src) := fun x hx =>
    (s4WeylInteract_joint_analytic hBds hFlow hB hP r (x.1, μ, x.2) ⟨hx.1, hμ, hx.2⟩).comp
      (f := fun y : ℂ × F1PhasePt => (y.1, μ, y.2))
      ((ContinuousLinearMap.fst ℂ ℂ F1PhasePt).analyticAt x |>.prod
        (analyticAt_const.prod ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).analyticAt x)))
  have hchain := s4Pullback_chain_rule hFlow hμ hVr_ana ht hq_big hΦq
  have hVd := s4WeylInteract_hasDerivAt hBds hStar hOsg hFlow hB hP hμ r ht hΦq
  rw [hVd.deriv] at hchain
  -- Open neighborhood `U_dom := {w ∈ U_big | Φ t μ w ∈ U_src}` of `q` where `Qw t` is analytic:
  have hΦcont : ContinuousOn (Φ t μ) U_big := fun w hw =>
    ((hΦana (t, μ, w) ⟨ht, hμ, hw⟩).comp (f := fun u : F1PhasePt => (t, μ, u))
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).continuousAt.continuousWithinAt
  let U_dom : Set F1PhasePt := {w ∈ U_big | Φ t μ w ∈ U_src}
  have hUdom : IsOpen U_dom := hΦcont.isOpen_inter_preimage hUbig hUsrc
  have hqdom : q ∈ U_dom := ⟨hq_big, hΦq⟩
  have hBdom : ∀ l : ℕ, AnalyticOnNhd ℂ (f1Piece (B t μ) l) U_dom := fun l w hw =>
    (hB l (t, μ, w) ⟨ht, hμ, hw.1⟩).comp (f := fun u : F1PhasePt => (t, μ, u))
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
  have hQdom : ∀ k : ℕ, AnalyticOnNhd ℂ (f1Piece (Qw t) k) U_dom := fun k w hw =>
    ((s4WeylInteract_joint_analytic hBds hFlow hB hP k (t, μ, Φ t μ w) ⟨ht, hμ, hw.2⟩).comp
      (f := fun u : F1PhasePt => (t, μ, u)) (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).comp
      ((hΦana (t, μ, w) ⟨ht, hμ, hw.1⟩).comp (f := fun u : F1PhasePt => (t, μ, u))
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)))
  have h2a := hBds.2.1.1 U_dom (B t μ) (Qw t) hUdom hBdom hQdom
  have hPoisson_eq : f1Poisson (H t μ) (fun w => V t r (Φ t μ w).1 (Φ t μ w).2) q =
      f4WeylDropOp (B t μ) 0 (f1Piece (Qw t) r) q := by
    rw [h2a.2.1 (f1Piece (Qw t) r) (hQdom r) q hqdom]
    unfold f1Poisson
    refine Finset.sum_congr rfl fun i _ => ?_
    have hEqH : Set.EqOn (H t μ) (f1Piece (B t μ) 0) U_dom := fun w hw => (hBH t ht μ hμ w hw.1).symm
    rw [show f1DP i (H t μ) q = f1DP i (f1Piece (B t μ) 0) q from s4DirD_congr (s4DirP i) hUdom hEqH hqdom,
        show f1DY i (H t μ) q = f1DY i (f1Piece (B t μ) 0) q from s4DirD_congr (s4DirY i) hUdom hEqH hqdom]; rfl
  have hComm_eq : (if r = 0 then 0 else ∑ Δ ∈ Finset.Icc 1 r,
        f4ConjDropOp (B t μ) (Φ t μ) (Ψ t μ) Δ (f1Piece (V t) (r - Δ)) (Φ t μ q)) +
        f1Poisson (H t μ) (fun w => V t r (Φ t μ w).1 (Φ t μ w).2) q =
      f1DropWeylComm (B t μ) (Qw t) (r + 1) q.1 q.2 := by
    rw [hPoisson_eq, h2a.2.2 r q hqdom, Finset.sum_range_succ']
    simp only [Nat.sub_zero]
    apply congrArg (fun w => w + f4WeylDropOp (B t μ) 0 (f1Piece (Qw t) r) q)
    cases r with
    | zero => simp
    | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      symm
      refine Finset.sum_bij (fun Δ' _ => Δ' + 1)
        (fun Δ' hΔ' => by simp only [Finset.mem_range, Finset.mem_Icc] at hΔ' ⊢; omega)
        (fun _ _ _ _ h => by omega)
        (fun Δ hΔ => by simp only [Finset.mem_Icc] at hΔ; exact ⟨Δ - 1, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun Δ' _ => ?_)
      unfold f4ConjDropOp
      rw [hΨΦ]
      rfl
  rw [hComm_eq] at hchain
  exact hchain

/-- Drop-recursive uniqueness for Weyl evolution ODE on `D_t ×ˢ U_src`:
any solution `M` on `Ω_dom := {(t, q) ∈ D_t ×ˢ U_big | Φ t μ q ∈ U_src}` with `M 0 = P` on `U_src`
agrees with `f4WeylInteract` at `q = Ψ t μ z` (and hence with `f4WeylTransport` on `U_tgt`). -/
private theorem s4WeylODE_unique_on_src (hBds : T_f_4_weyl_gevrey_bounds_v1)
    (hStar : T_holo_star_primitive) (hOsg : T_holo_osgood)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {D_t : Set ℂ} {Ω_μ : Set E} {U_src U_tgt U_big : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    {B : ℂ → E → F1DropSym} {P : E → F1DropSym}
    (hFlow : f4IsClassicalTubeFlow D_t Ω_μ U_src U_tgt U_big H Φ Ψ)
    (hB : ∀ l : ℕ, AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt => B x.1 x.2.1 l x.2.2.1 x.2.2.2) (D_t ×ˢ Ω_μ ×ˢ U_big))
    (hBH : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U_big, B t μ 0 q.1 q.2 = H t μ q)
    (hP : ∀ r : ℕ, AnalyticOnNhd ℂ (fun x : E × F1PhasePt => P x.1 r x.2.1 x.2.2) (Ω_μ ×ˢ U_src))
    {μ : E} (hμ : μ ∈ Ω_μ)
    {M : ℂ → F1DropSym}
    (hMana : ∀ r : ℕ, AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => M x.1 r x.2.1 x.2.2)
      {x : ℂ × F1PhasePt | x.1 ∈ D_t ∧ x.2 ∈ U_big ∧ Φ x.1 μ x.2 ∈ U_src})
    (hM0 : ∀ r : ℕ, ∀ z ∈ U_src, M 0 r z.1 z.2 = P μ r z.1 z.2)
    (hMode : ∀ t ∈ D_t, ∀ z ∈ U_src, ∀ r : ℕ,
      HasDerivAt (fun τ => M τ r (Ψ t μ z).1 (Ψ t μ z).2)
        (f1DropWeylComm (B t μ) (M t) (r + 1) (Ψ t μ z).1 (Ψ t μ z).2) t) :
    ∀ (r : ℕ), ∀ t ∈ D_t, ∀ z ∈ U_src,
      M t r (Ψ t μ z).1 (Ψ t μ z).2 =
        f4WeylInteract (fun σ => B σ μ) (fun σ => Φ σ μ) (fun σ => Ψ σ μ) (P μ) t r z.1 z.2 := by
  have ⟨hDt, hΩ, hUsrc, _, _, _, hUbig, _, _, _, _, hΦana, hΨana, _, hΨbig, _, hΨ0, _, _, _⟩ := hFlow
  let V : ℂ → F1DropSym := f4WeylInteract (fun σ => B σ μ) (fun σ => Φ σ μ) (fun σ => Ψ σ μ) (P μ)
  let W : ℂ → F1DropSym := fun t r y p => M t r (Ψ t μ (y, p)).1 (Ψ t μ (y, p)).2
  -- Compute time derivative of `τ ↦ W τ r z` for any `r, t ∈ D_t, z ∈ U_src`:
  have hW_deriv : ∀ (r : ℕ), ∀ t ∈ D_t, ∀ z ∈ U_src,
      HasDerivAt (fun τ => W τ r z.1 z.2)
        (if r = 0 then 0
         else ∑ Δ ∈ Finset.Icc 1 r,
           f4ConjDropOp (B t μ) (Φ t μ) (Ψ t μ) Δ (f1Piece (W t) (r - Δ)) z) t := by
    intro r t ht z hz
    set q0 := Ψ t μ z
    have hq0 : q0 ∈ U_big := (hΨbig t ht μ hμ z hz).1
    have hΦq0 : Φ t μ q0 = z := (hΨbig t ht μ hμ z hz).2
    have hMdiff : DifferentiableAt ℂ (fun x : ℂ × F1PhasePt => M x.1 r x.2.1 x.2.2) (t, q0) :=
      (hMana r (t, q0) ⟨ht, hq0, by rwa [hΦq0]⟩).differentiableAt
    have hΨd := s4Psi_hasDerivAt hFlow hμ ht hz
    have hpair : HasDerivAt (fun τ => (τ, Ψ τ μ z)) ((1 : ℂ), -s4HamVec (H t μ) q0) t :=
      (hasDerivAt_id t).prodMk hΨd
    have hcomp := hMdiff.hasFDerivAt.comp_hasDerivAt t hpair
    have hsplit : ((1 : ℂ), -s4HamVec (H t μ) q0) =
        ((1 : ℂ), (0 : F1PhasePt)) + ((0 : ℂ), -s4HamVec (H t μ) q0) := by ext <;> simp
    rw [hsplit, map_add] at hcomp
    -- First term is `f1DropWeylComm (B t μ) (M t) (r + 1) q0`:
    have h1 : fderiv ℂ (fun x : ℂ × F1PhasePt => M x.1 r x.2.1 x.2.2) (t, q0) ((1 : ℂ), (0 : F1PhasePt)) =
        f1DropWeylComm (B t μ) (M t) (r + 1) q0.1 q0.2 := by
      have hL : HasDerivAt (fun τ : ℂ => (τ, q0)) ((1 : ℂ), (0 : F1PhasePt)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t q0)
      have hMt : HasDerivAt (fun τ => M τ r q0.1 q0.2) (fderiv ℂ (fun x : ℂ × F1PhasePt => M x.1 r x.2.1 x.2.2) (t, q0) ((1 : ℂ), (0 : F1PhasePt))) t :=
        by simpa [Function.comp_def] using hMdiff.hasFDerivAt.comp_hasDerivAt t hL
      exact hMt.unique (hMode t ht z hz r)
    -- Second term is `-f1Poisson (H t μ) (f1Piece (M t) r) q0`:
    have h2 : fderiv ℂ (fun x : ℂ × F1PhasePt => M x.1 r x.2.1 x.2.2) (t, q0) ((0 : ℂ), -s4HamVec (H t μ) q0) =
        -f1Poisson (H t μ) (f1Piece (M t) r) q0 := by
      have hfd := hMdiff.hasFDerivAt.comp q0 ((hasFDerivAt_const t q0).prodMk (hasFDerivAt_id q0))
      have heq : fderiv ℂ (f1Piece (M t) r) q0 (-s4HamVec (H t μ) q0) = fderiv ℂ (fun x : ℂ × F1PhasePt => M x.1 r x.2.1 x.2.2) (t, q0) ((0 : ℂ), -s4HamVec (H t μ) q0) :=
        congrArg (fun T : F1PhasePt →L[ℂ] ℂ => T (-s4HamVec (H t μ) q0)) hfd.fderiv
      rw [← heq, map_neg, s4FDeriv_hamVec]
    rw [h1, h2] at hcomp
    -- Local inverse neighborhood `V0` of `q0` where `Ψ t μ (Φ t μ q) = q`:
    have hΦ_pt : AnalyticOnNhd ℂ (Φ t μ) U_big := fun w hw =>
      (hΦana (t, μ, w) ⟨ht, hμ, hw⟩).comp (f := fun u : F1PhasePt => (t, μ, u))
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
    have hΨ_pt : AnalyticOnNhd ℂ (Ψ t μ) U_src := fun w hw =>
      (hΨana (t, μ, w) ⟨ht, hμ, hw⟩).comp (f := fun u : F1PhasePt => (t, μ, u))
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
    obtain ⟨V0, hV0open, hq0V0, hV0big, hV0inv⟩ :=
      s4Local_left_inv_of_right_inv hUbig hUsrc hΦ_pt hΨ_pt (fun w hw => hΨbig t ht μ hμ w hw) hz
    have hB_V0 : ∀ l : ℕ, AnalyticOnNhd ℂ (f1Piece (B t μ) l) V0 := fun l w hw =>
      (hB l (t, μ, w) ⟨ht, hμ, hV0big hw⟩).comp (f := fun u : F1PhasePt => (t, μ, u))
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
    have hM_V0 : ∀ k : ℕ, AnalyticOnNhd ℂ (f1Piece (M t) k) V0 := fun k w hw =>
      (hMana k (t, w) ⟨ht, hV0big hw, (hV0inv w hw).1⟩).comp (f := fun u : F1PhasePt => (t, u))
        (analyticAt_const.prod analyticAt_id)
    have h2a := hBds.2.1.1 V0 (B t μ) (M t) hV0open hB_V0 hM_V0
    have hPeq : f1Poisson (H t μ) (f1Piece (M t) r) q0 = f4WeylDropOp (B t μ) 0 (f1Piece (M t) r) q0 := by
      rw [h2a.2.1 (f1Piece (M t) r) (hM_V0 r) q0 hq0V0]
      unfold f1Poisson
      refine Finset.sum_congr rfl fun i _ => ?_
      have hEqH : Set.EqOn (H t μ) (f1Piece (B t μ) 0) V0 := fun w hw => (hBH t ht μ hμ w (hV0big hw)).symm
      rw [show f1DP i (H t μ) q0 = f1DP i (f1Piece (B t μ) 0) q0 from s4DirD_congr (s4DirP i) hV0open hEqH hq0V0,
          show f1DY i (H t μ) q0 = f1DY i (f1Piece (B t μ) 0) q0 from s4DirD_congr (s4DirY i) hV0open hEqH hq0V0]
    have hRHS_eq : f1DropWeylComm (B t μ) (M t) (r + 1) q0.1 q0.2 + -f1Poisson (H t μ) (f1Piece (M t) r) q0 =
        if r = 0 then 0 else ∑ Δ ∈ Finset.Icc 1 r, f4ConjDropOp (B t μ) (Φ t μ) (Ψ t μ) Δ (f1Piece (W t) (r - Δ)) z := by
      rw [hPeq, h2a.2.2 r q0 hq0V0, Finset.sum_range_succ']
      simp only [Nat.sub_zero, add_neg_cancel_right]
      cases r with
      | zero => simp
      | succ r =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        refine Finset.sum_bij (fun Δ' _ => Δ' + 1)
          (fun Δ' hΔ' => by simp only [Finset.mem_range, Finset.mem_Icc] at hΔ' ⊢; omega)
          (fun _ _ _ _ h => by omega)
          (fun Δ hΔ => by simp only [Finset.mem_Icc] at hΔ; exact ⟨Δ - 1, Finset.mem_range.mpr (by omega), by omega⟩)
          (fun Δ' _ => ?_)
        unfold f4ConjDropOp f4WeylDropOp f4WeylDiffOp f4MultiSum6 f1MultiSum
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        dsimp only
        have hEqYP : Set.EqOn (f1Piece (M t) (r + 1 - (Δ' + 1))) (fun w => f1Piece (W t) (r + 1 - (Δ' + 1)) (Φ t μ w)) V0 := fun w hw => by
          change M t (r + 1 - (Δ' + 1)) w.1 w.2 = M t (r + 1 - (Δ' + 1)) (Ψ t μ (Φ t μ w)).1 (Ψ t μ (Φ t μ w)).2
          rw [(hV0inv w hw).2]
        rw [s4IterYP_congr _ _ hV0open hEqYP hq0V0]
    rw [hRHS_eq] at hcomp
    exact hcomp
  -- Now prove `W t r z = V t r z` by strong induction on `r`:
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro t ht z hz
    have hdiff0 : ∀ τ ∈ D_t, HasDerivAt (fun σ => W σ r z.1 z.2 - V σ r z.1 z.2) 0 τ := by
      intro τ hτ
      have h1 := hW_deriv r τ hτ z hz
      have h2 : HasDerivAt (fun σ => V σ r z.1 z.2)
          (if r = 0 then 0 else ∑ Δ ∈ Finset.Icc 1 r,
            f4ConjDropOp (B τ μ) (Φ τ μ) (Ψ τ μ) Δ (f1Piece (V τ) (r - Δ)) z) τ :=
        s4WeylInteract_hasDerivAt hBds hStar hOsg hFlow hB hP hμ r hτ hz
      have heq_rhs : (if r = 0 then 0 else ∑ Δ ∈ Finset.Icc 1 r,
            f4ConjDropOp (B τ μ) (Φ τ μ) (Ψ τ μ) Δ (f1Piece (W τ) (r - Δ)) z) =
          (if r = 0 then 0 else ∑ Δ ∈ Finset.Icc 1 r,
            f4ConjDropOp (B τ μ) (Φ τ μ) (Ψ τ μ) Δ (f1Piece (V τ) (r - Δ)) z) := by
        cases r with
        | zero => simp only [↓reduceIte]
        | succ r =>
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          have hΦcont : ContinuousOn (Φ τ μ) U_big := fun w hw =>
            ((hΦana (τ, μ, w) ⟨hτ, hμ, hw⟩).comp (f := fun u : F1PhasePt => (τ, μ, u))
              (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).continuousAt.continuousWithinAt
          let U_d : Set F1PhasePt := {w ∈ U_big | Φ τ μ w ∈ U_src}
          have hUd : IsOpen U_d := hΦcont.isOpen_inter_preimage hUbig hUsrc
          have hqUd : Ψ τ μ z ∈ U_d := ⟨(hΨbig τ hτ μ hμ z hz).1, by rw [(hΨbig τ hτ μ hμ z hz).2]; exact hz⟩
          refine Finset.sum_congr rfl fun Δ hΔ => ?_
          have hΔ1 : 1 ≤ Δ := (Finset.mem_Icc.mp hΔ).1
          have hEqWV : Set.EqOn (fun w => f1Piece (W τ) (r + 1 - Δ) (Φ τ μ w))
              (fun w => f1Piece (V τ) (r + 1 - Δ) (Φ τ μ w)) U_d :=
            fun w hw => ih (r + 1 - Δ) (by omega) τ hτ (Φ τ μ w) hw.2
          unfold f4ConjDropOp f4WeylDropOp f4WeylDiffOp f4MultiSum6 f1MultiSum
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          dsimp only
          rw [s4IterYP_congr _ _ hUd hEqWV hqUd]
      have hsub := h1.sub h2
      rw [heq_rhs, sub_self] at hsub
      exact hsub
    have hconst := s4Star_const_of_hasDerivAt_zero hDt hdiff0 t ht
    have h0 : W 0 r z.1 z.2 = V 0 r z.1 z.2 := by
      have hW0 : W 0 r z.1 z.2 = P μ r z.1 z.2 := by
        change M 0 r (Ψ 0 μ z).1 (Ψ 0 μ z).2 = P μ r z.1 z.2
        rw [hΨ0 μ hμ z hz]; exact hM0 r z hz
      have hV0 : V 0 r z.1 z.2 = P μ r z.1 z.2 := by
        cases r with
        | zero => simp [V, f4WeylInteract, f4WeylInteractPrefix]
        | succ r =>
          unfold V f4WeylInteract
          conv_lhs => unfold f4WeylInteractPrefix
          simp
      rw [hW0, hV0]
    exact sub_eq_zero.mp (hconst.trans (sub_eq_zero.mpr h0))

/-- Differentiation under spatial directional derivatives `s4DirD`, `f4IterYP`, `f1DropWeylConv`, and `f1DropProd`. -/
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

private theorem s4WeylConv_hasDerivAt (c : ℂ) {Ω : Set (ℂ × F1PhasePt)} (hΩ : IsOpen Ω)
    {A : ℂ → F1DropSym} (hA : ∀ r : ℕ, AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => A x.1 r x.2.1 x.2.2) Ω)
    {t : ℂ} {V : Set F1PhasePt} (hV : IsOpen V) (hsub : ∀ w ∈ V, (t, w) ∈ Ω)
    {A' : F1DropSym} (hder : ∀ r : ℕ, ∀ w ∈ V, HasDerivAt (fun τ => A τ r w.1 w.2) (A' r w.1 w.2) t)
    (k : ℕ) {q : F1PhasePt} (hq : q ∈ V) :
    HasDerivAt (fun τ => f1DropWeylConv c (A τ) k q.1 q.2) (f1DropWeylConv c A' k q.1 q.2) t := by
  unfold f1DropWeylConv f1MultiSum
  refine HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum fun a0 _ => HasDerivAt.fun_sum fun a1 _ => ?_
  exact (s4IterYP_hasDerivAt_param _ _ hΩ (hA r) hV hsub (hder r) hq).const_mul _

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

/-- Uniform Gevrey-1 bound for `f4NormalTransportDrop` on any compact `(S_t, S, K_tgt)` whose `Φ`-image
lies in `U_src` (without requiring `K_tgt ⊆ U_tgt`, so it also applies on `U_dom(t)`!). -/
private theorem s4NormalTransport_gevrey_on_compact (hBds : T_f_4_weyl_gevrey_bounds_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {D_t : Set ℂ} {Ω_μ : Set E} {U_src U_tgt U_big : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    {B : ℂ → E → F1ZSym} {P : E → F1ZSym} {m : ℤ}
    (hFlow : f4IsClassicalTubeFlow D_t Ω_μ U_src U_tgt U_big H Φ Ψ)
    (hB : f4FamilyIsAnalytic 1 (D_t ×ˢ Ω_μ) U_big (fun x : ℂ × E => B x.1 x.2))
    (hP : f4FamilyIsAnalytic m Ω_μ U_src P)
    {S_t : Set ℂ} {S : Set E} {K_tgt : Set F1PhasePt}
    (hSt : IsCompact S_t) (hStD : S_t ⊆ D_t)
    (hS : IsCompact S) (hSΩ : S ⊆ Ω_μ)
    (hK : IsCompact K_tgt) (hKbig : K_tgt ⊆ U_big)
    (hKΦ : ∀ t ∈ S_t, ∀ μ ∈ S, ∀ q ∈ K_tgt, Φ t μ q ∈ U_src) :
    ∃ M A : ℝ, f1DropHasUniformGevrey (S_t ×ˢ S) K_tgt
      (fun x : ℂ × E => f4NormalTransportDrop (fun τ => f1ToDrop 1 (B τ x.2)) (fun τ => Φ τ x.2)
        (fun τ => Ψ τ x.2) (f1ToDrop m (P x.2)) x.1) M A := by
  have ⟨hDt, hΩ, hUsrc, _, _, _, hUbig, _, _, _, _, hΦana, hΨana, _, hΨbig, _, _, _, _, _⟩ := hFlow
  obtain ⟨S_t', T, hSt'comp, hT0, hSt_sub, hSt'D, hSt'T, hSt'star⟩ := s4StarHull_compact hDt hSt hStD
  -- Find `r_tgt > 0` such that `K_tgt1 := f4Thicken K_tgt r_tgt r_tgt ⊆ U_big` and `Φ t μ q ∈ U_src` for `(t, μ, q) ∈ S_t ×ˢ S ×ˢ K_tgt1`:
  have hUdom_open : IsOpen {x : ℂ × E × F1PhasePt | x.1 ∈ D_t ∧ x.2.1 ∈ Ω_μ ∧ x.2.2 ∈ U_big ∧ Φ x.1 x.2.1 x.2.2 ∈ U_src} := by
    have hΦcont : ContinuousOn (fun x : ℂ × E × F1PhasePt => Φ x.1 x.2.1 x.2.2) (D_t ×ˢ Ω_μ ×ˢ U_big) :=
      fun x hx => (hΦana x hx).continuousAt.continuousWithinAt
    convert hΦcont.isOpen_inter_preimage (hDt.1.prod (hΩ.prod hUbig)) hUsrc using 1
    ext x; simp [and_assoc]
  -- For each `q ∈ K_tgt`, compact `S_t ×ˢ S ×ˢ {q}` sits in `hUdom_open`, so by tube lemma there is a ball `ball q r_q` whose product with `S_t ×ˢ S` sits in `hUdom_open`:
  obtain ⟨r_tgt, hr_tgt_pos, hKt1_comp, hKt1_big, hKt1_Φ⟩ :
      ∃ r_tgt : ℝ, 0 < r_tgt ∧ IsCompact (f4Thicken K_tgt r_tgt r_tgt) ∧
        f4Thicken K_tgt r_tgt r_tgt ⊆ U_big ∧
        ∀ t ∈ S_t, ∀ μ ∈ S, ∀ q ∈ f4Thicken K_tgt r_tgt r_tgt, Φ t μ q ∈ U_src := by
    by_cases hne : K_tgt.Nonempty
    · have hloc : ∀ q ∈ K_tgt, ∃ r_q : ℝ, 0 < r_q ∧ Metric.closedBall q r_q ⊆ U_big ∧
          ∀ t ∈ S_t, ∀ μ ∈ S, ∀ w ∈ Metric.closedBall q r_q, Φ t μ w ∈ U_src := by
        intro q hq
        have hsub : (S_t ×ˢ S) ×ˢ ({q} : Set F1PhasePt) ⊆
            {p : (ℂ × E) × F1PhasePt | p.1.1 ∈ D_t ∧ p.1.2 ∈ Ω_μ ∧ p.2 ∈ U_big ∧ Φ p.1.1 p.1.2 p.2 ∈ U_src} := by
          rintro ⟨⟨t, μ⟩, w⟩ ⟨⟨ht, hμ⟩, hw⟩
          rw [Set.mem_singleton_iff] at hw
          dsimp only at ht hμ hw
          exact ⟨hStD ht, hSΩ hμ, hw ▸ hKbig hq, hw ▸ hKΦ t ht μ hμ q hq⟩
        have hopen_p : IsOpen {p : (ℂ × E) × F1PhasePt | p.1.1 ∈ D_t ∧ p.1.2 ∈ Ω_μ ∧ p.2 ∈ U_big ∧ Φ p.1.1 p.1.2 p.2 ∈ U_src} := by
          let sw : (ℂ × E) × F1PhasePt → ℂ × E × F1PhasePt := fun p => (p.1.1, p.1.2, p.2)
          exact hUdom_open.preimage ((continuous_fst.comp continuous_fst).prodMk
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
        obtain ⟨W1, W2, hW1, hW2, hSW1, hqW2, hWsub⟩ :=
          generalized_tube_lemma (hSt.prod hS) isCompact_singleton hopen_p hsub
        obtain ⟨ρ, hρpos, hball⟩ := Metric.isOpen_iff.mp hW2 q (hqW2 (Set.mem_singleton q))
        obtain ⟨ρ2, hρ2pos, hball2⟩ := Metric.isOpen_iff.mp hUbig q (hKbig hq)
        set r_q := min (ρ / 2) (ρ2 / 2)
        have hrq_pos : 0 < r_q := lt_min (half_pos hρpos) (half_pos hρ2pos)
        refine ⟨r_q, hrq_pos, (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ2pos))).trans hball2,
          fun t ht μ hμ w hw => ?_⟩
        have hwW2 : w ∈ W2 := hball (Metric.closedBall_subset_ball
          (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρpos)) hw)
        exact (hWsub (Set.mk_mem_prod (hSW1 (show (t, μ) ∈ S_t ×ˢ S from ⟨ht, hμ⟩)) hwW2)).2.2.2
      choose rq hrq_pos hrq_big hrq_Φ using hloc
      obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun q : K_tgt => Metric.ball q.1 (rq q.1 q.2 / 2))
        (fun _ => Metric.isOpen_ball) (fun q hq => Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (half_pos (hrq_pos q hq))⟩)
      have hs_ne : s.Nonempty := by
        rcases hne with ⟨q0, hq0⟩
        have := hs hq0; simp only [Set.mem_iUnion, exists_prop] at this
        rcases this with ⟨x, hx, _⟩; exact ⟨x, hx⟩
      set r_tgt := (s.image fun x : K_tgt => rq x.1 x.2 / 2).min' (hs_ne.image _)
      have hr_pos : 0 < r_tgt := by
        rcases Finset.mem_image.mp (Finset.min'_mem _ (hs_ne.image (fun x : K_tgt => rq x.1 x.2 / 2))) with ⟨x, _, hx⟩
        dsimp only [r_tgt]; rw [← hx]; exact half_pos (hrq_pos x.1 x.2)
      -- Compactness of `f4Thicken K_tgt r_tgt r_tgt` via `s4Compact_thicken_exists`-style image of product:
      have hcomp_t : IsCompact (f4Thicken K_tgt r_tgt r_tgt) := by
        have hEq : f4Thicken K_tgt r_tgt r_tgt =
            (fun p : F1PhasePt × F1PhasePt => p.1 + p.2) '' (K_tgt ×ˢ Metric.closedBall (0 : F1PhasePt) r_tgt) := by
          ext w; constructor
          · rintro ⟨q, hq, hw1, hw2⟩
            refine ⟨(q, w - q), ⟨hq, ?_⟩, add_sub_cancel q w⟩
            rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
            exact max_le (by simpa [dist_eq_norm] using hw1) (by simpa [dist_eq_norm] using hw2)
          · rintro ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩
            rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hv
            refine ⟨q, hq, ?_, ?_⟩
            · rw [Metric.mem_closedBall, Prod.fst_add, dist_eq_norm, add_sub_cancel_left]; exact le_trans (le_max_left _ _) hv
            · rw [Metric.mem_closedBall, Prod.snd_add, dist_eq_norm, add_sub_cancel_left]; exact le_trans (le_max_right _ _) hv
        rw [hEq]; exact (hK.prod (isCompact_closedBall 0 r_tgt)).image continuous_add
      have hmem_cb : ∀ w ∈ f4Thicken K_tgt r_tgt r_tgt, ∃ x : K_tgt, w ∈ Metric.closedBall x.1 (rq x.1 x.2) := by
        rintro w ⟨q, hq, hw1, hw2⟩
        have hqs := hs hq; simp only [Set.mem_iUnion, exists_prop] at hqs
        rcases hqs with ⟨x, hxs, hqx⟩
        have hrle : r_tgt ≤ rq x.1 x.2 / 2 := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨x, hxs, rfl⟩)
        refine ⟨x, ?_⟩
        rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hqx
        have hdwq : dist w q ≤ r_tgt := by rw [Prod.dist_eq]; exact max_le hw1 hw2
        linarith [dist_triangle w q x.1]
      refine ⟨r_tgt, hr_pos, hcomp_t, fun w hw => ?_, fun t ht μ hμ w hw => ?_⟩
      · rcases hmem_cb w hw with ⟨x, hx⟩; exact hrq_big x.1 x.2 hx
      · rcases hmem_cb w hw with ⟨x, hx⟩; exact hrq_Φ x.1 x.2 t ht μ hμ w hx
    · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne
      have hempty : f4Thicken (∅ : Set F1PhasePt) 1 1 = ∅ := by ext w; simp [f4Thicken]
      exact ⟨1, one_pos, by rw [hempty]; exact isCompact_empty, by rw [hempty]; exact Set.empty_subset _,
        fun _ _ _ _ _ hw => by rw [hempty] at hw; exact hw.elim⟩
  set K_tgt1 := f4Thicken K_tgt r_tgt r_tgt
  set K_src := (fun x : ℂ × E × F1PhasePt => Φ x.1 x.2.1 x.2.2) '' (S_t ×ˢ S ×ˢ K_tgt1)
  have hKsrc_comp : IsCompact K_src :=
    (hSt.prod (hS.prod hKt1_comp)).image_of_continuousOn
      (fun x hx => (hΦana x ⟨hStD hx.1, hSΩ hx.2.1, hKt1_big hx.2.2⟩).continuousAt.continuousWithinAt)
  have hKsrc_sub : K_src ⊆ U_src := by
    rintro _ ⟨⟨t, μ, q⟩, ⟨ht, hμ, hq⟩, rfl⟩; exact hKt1_Φ t ht μ hμ q hq
  obtain ⟨δ, hδpos, hKsrc1_comp, hKsrc1_sub⟩ := s4Compact_thicken_exists hKsrc_comp hUsrc hKsrc_sub
  set K_src1 := f4Thicken K_src δ δ
  obtain ⟨rP, hrPpos, hKsrc2_comp, hKsrc2_sub⟩ := s4Compact_thicken_exists hKsrc1_comp hUsrc hKsrc1_sub
  obtain ⟨M_P0, A_P0, hPgev0⟩ := hP.2 S (f4Thicken K_src1 rP rP) hS hSΩ hKsrc2_comp hKsrc2_sub
  have hPW_gev : f1DropHasUniformGevrey S K_src1 (fun μ => f1NormalToWeyl (f1ToDrop m (P μ)))
      M_P0 (A_P0 + 3 / (2 * rP * rP)) :=
    (hBds.1.2 E S U_src K_src1 (fun μ => f1ToDrop m (P μ)) rP rP M_P0 A_P0
      hUsrc hrPpos hrPpos hKsrc2_sub
      (fun μ hμ r q hq => (hP.1.2.2.2.2 r).1 (μ, q) ⟨hSΩ hμ, hq⟩ |>.comp (f := fun u : F1PhasePt => (μ, u))
        (analyticAt_const.prod analyticAt_id))
      hPgev0).2
  set K_big := (fun x : ℂ × E × F1PhasePt => Ψ x.1 x.2.1 x.2.2) '' (S_t' ×ˢ S ×ˢ K_src1)
  have hKbig_comp : IsCompact K_big :=
    (hSt'comp.prod (hS.prod hKsrc1_comp)).image_of_continuousOn
      (fun x hx => (hΨana x ⟨hSt'D hx.1, hSΩ hx.2.1, hKsrc1_sub hx.2.2⟩).continuousAt.continuousWithinAt)
  have hKbig_sub : K_big ⊆ U_big := by
    rintro _ ⟨⟨t, μ, z⟩, ⟨ht, hμ, hz⟩, rfl⟩; exact (hΨbig t (hSt'D ht) μ (hSΩ hμ) z (hKsrc1_sub hz)).1
  obtain ⟨ρ, hρpos, hKbig1_comp, hKbig1_sub⟩ := s4Compact_thicken_exists hKbig_comp hUbig hKbig_sub
  set K_big1 := f4Thicken K_big ρ ρ
  obtain ⟨rB1, hrB1pos, hKbig2_comp, hKbig2_sub⟩ := s4Compact_thicken_exists hKbig1_comp hUbig hKbig1_sub
  obtain ⟨M_B0, A_B0, hBgev0⟩ := hB.2 (S_t' ×ˢ S) (f4Thicken K_big1 rB1 rB1) (hSt'comp.prod hS)
    (Set.prod_mono hSt'D hSΩ) hKbig2_comp hKbig2_sub
  have hBW_gev : f1DropHasUniformGevrey (S_t' ×ˢ S) K_big1
      (fun x : ℂ × E => f1NormalToWeyl (f1ToDrop 1 (B x.1 x.2))) M_B0 (A_B0 + 3 / (2 * rB1 * rB1)) :=
    (hBds.1.2 (ℂ × E) (S_t' ×ˢ S) U_big K_big1 (fun x => f1ToDrop 1 (B x.1 x.2)) rB1 rB1 M_B0 A_B0
      hUbig hrB1pos hrB1pos hKbig2_sub
      (fun x hx l q hq => (hB.1.2.2.2.2 l).1 (x, q) ⟨⟨hSt'D hx.1, hSΩ hx.2⟩, hq⟩ |>.comp (f := fun u : F1PhasePt => (x, u))
        (analyticAt_const.prod analyticAt_id))
      hBgev0).2
  -- Bound `Φ` on `S_t' ×ˢ S ×ˢ K_big1` to obtain `M_Φ`:
  obtain ⟨M_0, hM0_nonneg, hΦ_bd⟩ : ∃ M_0 : ℝ, 0 ≤ M_0 ∧
      ∀ t ∈ S_t', ∀ μ ∈ S, ∀ w ∈ K_big1, ‖(Φ t μ w).1‖ ≤ M_0 ∧ ‖(Φ t μ w).2‖ ≤ M_0 := by
    by_cases hne : (S_t' ×ˢ S ×ˢ K_big1).Nonempty
    · have hcont0 : ContinuousOn (fun x : ℂ × E × F1PhasePt => Φ x.1 x.2.1 x.2.2) (S_t' ×ˢ S ×ˢ K_big1) :=
        fun x hx => (hΦana x ⟨hSt'D hx.1, hSΩ hx.2.1, hKbig1_sub hx.2.2⟩).continuousAt.continuousWithinAt
      have hcont : ContinuousOn (fun x : ℂ × E × F1PhasePt => ‖Φ x.1 x.2.1 x.2.2‖) (S_t' ×ˢ S ×ˢ K_big1) := hcont0.norm
      obtain ⟨x0, _, hx0⟩ := (hSt'comp.prod (hS.prod hKbig1_comp)).exists_isMaxOn hne hcont
      refine ⟨‖Φ x0.1 x0.2.1 x0.2.2‖, norm_nonneg _, fun t ht μ hμ w hw => ?_⟩
      have hmem : (t, μ, w) ∈ S_t' ×ˢ S ×ˢ K_big1 := ⟨ht, hμ, hw⟩
      have hle : ‖Φ t μ w‖ ≤ ‖Φ x0.1 x0.2.1 x0.2.2‖ := isMaxOn_iff.mp hx0 (t, μ, w) hmem
      rw [Prod.norm_def] at hle
      exact ⟨le_trans (le_max_left _ _) hle, le_trans (le_max_right _ _) hle⟩
    · refine ⟨0, le_rfl, fun t ht μ hμ w hw => absurd ⟨(t, μ, w), ht, hμ, hw⟩ hne⟩
  have hBuf : f4HasTubeBuffers D_t S_t' T Ω_μ S U_src U_big K_src K_big Φ Ψ δ ρ ρ (2 * M_0) := by
    refine ⟨hT0, hSt'D, hSt'T, hSt'star, hSΩ, hδpos, hρpos, hρpos, by positivity,
      hKsrc1_sub, hKbig1_sub, hKbig1_sub, fun t ht μ hμ z hz => ?_⟩
    have hΨmem : Ψ t μ z ∈ K_big := ⟨(t, μ, z), ⟨ht, hμ, hz⟩, rfl⟩
    refine ⟨hΨmem, fun w hw => ?_⟩
    have hw1 : w ∈ K_big1 := ⟨Ψ t μ z, hΨmem, hw⟩
    have hz1 : Ψ t μ z ∈ K_big1 := ⟨Ψ t μ z, hΨmem, Metric.mem_closedBall_self hρpos.le, Metric.mem_closedBall_self hρpos.le⟩
    have h1 := hΦ_bd t ht μ hμ w hw1
    have h2 := hΦ_bd t ht μ hμ (Ψ t μ z) hz1
    exact ⟨(norm_sub_le _ _).trans (by linarith [h1.1, h2.1]),
      (norm_sub_le _ _).trans (by linarith [h1.2, h2.2])⟩
  have hBW_ana : ∀ l : ℕ, AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt =>
      f1NormalToWeyl (f1ToDrop 1 (B x.1 x.2.1)) l x.2.2.1 x.2.2.2) (D_t ×ˢ Ω_μ ×ˢ U_big) := by
    intro l
    let sw : ℂ × E × F1PhasePt →L[ℂ] (ℂ × E) × F1PhasePt :=
      ((ContinuousLinearMap.fst ℂ ℂ (E × F1PhasePt)).prod
        ((ContinuousLinearMap.fst ℂ E F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt)))).prod
        ((ContinuousLinearMap.snd ℂ E F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt)))
    have h1 := s4WeylConv_joint_analytic (-(1 / 2 : ℂ)) (hDt.1.prod hΩ) hUbig
      (P := fun x : ℂ × E => f1ToDrop 1 (B x.1 x.2)) (fun r => (hB.1.2.2.2.2 r).1) l
    exact fun x hx => (h1 (sw x) ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩).comp (sw.analyticAt x)
  have hPW_ana : ∀ r : ℕ, AnalyticOnNhd ℂ (fun x : E × F1PhasePt =>
      f1NormalToWeyl (f1ToDrop m (P x.1)) r x.2.1 x.2.2) (Ω_μ ×ˢ U_src) := fun r =>
    s4WeylConv_joint_analytic (-(1 / 2 : ℂ)) hΩ hUsrc (P := fun x : E => f1ToDrop m (P x)) (fun k => (hP.1.2.2.2.2 k).1) r
  -- Apply `s4Clause5` to get uniform Gevrey-1 on `(S_t' ×ˢ S) × K_src`, hence on `(S_t ×ˢ S) × K_tgt1`:
  have h5 := hBds.2.2.2.2.1 E D_t S_t' T Ω_μ S U_src U_tgt U_big K_src K_big H Φ Ψ
    (fun t μ => f1NormalToWeyl (f1ToDrop 1 (B t μ))) (fun μ => f1NormalToWeyl (f1ToDrop m (P μ)))
    δ ρ ρ (2 * M_0) M_B0 (A_B0 + 3 / (2 * rB1 * rB1)) M_P0 (A_P0 + 3 / (2 * rP * rP))
    hFlow hBuf hBW_ana hPW_ana hBW_gev hPW_gev
  set C_1 : ℝ := max 1 ((A_B0 + 3 / (2 * rB1 * rB1)) + 72 * max 1 (6 * (2 * M_0)) / (ρ * ρ))
  set D_val : ℝ := C_1 * max 1 (Real.exp 1 / δ)
  set A_V : ℝ := f4FlowOutputBase (A_P0 + 3 / (2 * rP * rP)) D_val M_B0 T
  have hAV_pos : 0 < A_V := by
    unfold A_V f4FlowOutputBase
    have hAPpos : 0 < A_P0 + 3 / (2 * rP * rP) := by linarith [hPgev0.2.1, div_pos (by norm_num : (0 : ℝ) < 3) (by positivity : (0 : ℝ) < 2 * rP * rP)]
    have hC1pos : (1 : ℝ) ≤ C_1 := le_max_left 1 _
    have hDpos : (1 : ℝ) ≤ D_val := one_le_mul_of_one_le_of_one_le hC1pos (le_max_left 1 _)
    have hMB0 : 0 ≤ M_B0 := hBgev0.1
    have hqnn : 0 ≤ 16 * M_B0 * D_val * T := by positivity
    nlinarith
  -- Convert back to normal symbol across the `r_tgt` buffer via `hBds.1` on an open set `U_tgt_open` containing `K_tgt1`!
  -- Specifically, `K_tgt1` sits inside `U_dom(t, μ)` for each `(t, μ) ∈ S_t ×ˢ S`, so apply `hBds.1` pointwise in `(t, μ)`:
  refine ⟨M_P0, A_V + 3 / (2 * r_tgt * r_tgt), hPgev0.1, by positivity, fun x hx => ?_⟩
  rcases x with ⟨t, μ⟩; rcases hx with ⟨ht, hμ⟩
  have hΦcont : ContinuousOn (Φ t μ) U_big := fun w hw =>
    ((hΦana (t, μ, w) ⟨hStD ht, hSΩ hμ, hw⟩).comp (f := fun u : F1PhasePt => (t, μ, u))
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).continuousAt.continuousWithinAt
  let U_dom : Set F1PhasePt := {w ∈ U_big | Φ t μ w ∈ U_src}
  have hUdom : IsOpen U_dom := hΦcont.isOpen_inter_preimage hUbig hUsrc
  have hKt1_dom : f4Thicken K_tgt r_tgt r_tgt ⊆ U_dom := fun w hw => ⟨hKt1_big hw, hKt1_Φ t ht μ hμ w hw⟩
  have hQw_ana : ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece (f4WeylTransport (fun τ => f1NormalToWeyl (f1ToDrop 1 (B τ μ)))
      (fun τ => Φ τ μ) (fun τ => Ψ τ μ) (f1NormalToWeyl (f1ToDrop m (P μ))) t) r) U_dom := fun r w hw =>
    ((s4WeylInteract_joint_analytic hBds hFlow
        (B := fun τ μ' => f1NormalToWeyl (f1ToDrop 1 (B τ μ')))
        (P := fun μ' => f1NormalToWeyl (f1ToDrop m (P μ')))
        hBW_ana hPW_ana r (t, μ, Φ t μ w) ⟨hStD ht, hSΩ hμ, hw.2⟩).comp
      (f := fun u : F1PhasePt => (t, μ, u)) (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).comp
      ((hΦana (t, μ, w) ⟨hStD ht, hSΩ hμ, hw.1⟩).comp (f := fun u : F1PhasePt => (t, μ, u))
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)))
  have hQw_gev : f1DropHasUniformGevrey ({()} : Set Unit) (f4Thicken K_tgt r_tgt r_tgt)
      (fun _ => f4WeylTransport (fun τ => f1NormalToWeyl (f1ToDrop 1 (B τ μ)))
        (fun τ => Φ τ μ) (fun τ => Ψ τ μ) (f1NormalToWeyl (f1ToDrop m (P μ))) t) M_P0 A_V := by
    refine ⟨hPgev0.1, hAV_pos, fun _ _ => ⟨hPgev0.1, hAV_pos, fun r q hq => ?_⟩⟩
    have hΦmem : Φ t μ q ∈ K_src := ⟨(t, μ, q), ⟨ht, hμ, hq⟩, rfl⟩
    have hbd := h5 t (hSt_sub ht) μ hμ (Φ t μ q) hΦmem r
    change ‖f4WeylInteract (fun τ => f1NormalToWeyl (f1ToDrop 1 (B τ μ))) (fun τ => Φ τ μ) (fun τ => Ψ τ μ)
        (f1NormalToWeyl (f1ToDrop m (P μ))) t r (Φ t μ q).1 (Φ t μ q).2‖ ≤ M_P0 * A_V ^ r * (r.factorial : ℝ)
    exact hbd.trans_eq (by ring)
  exact (hBds.1.2 Unit {()} U_dom K_tgt _ r_tgt r_tgt M_P0 A_V hUdom hr_tgt_pos hr_tgt_pos hKt1_dom
    (fun _ _ => hQw_ana) hQw_gev).1.2.2 () rfl

/-- For any star-shaped open time domain `D_t` and `t0 ∈ D_t`, there exists an open star-shaped
reverse time domain `D_rev0` containing `0` and `t0` such that `∀ s ∈ D_rev0, t0 - s ∈ D_t`. -/
private theorem s4RevTimeDom_exists {D_t : Set ℂ} (hDt : f4IsStarTimeDom D_t) {t0 : ℂ} (ht0 : t0 ∈ D_t) :
    ∃ D_rev0 : Set ℂ, f4IsStarTimeDom D_rev0 ∧ t0 ∈ D_rev0 ∧ ∀ s ∈ D_rev0, t0 - s ∈ D_t := by
  let K_seg : Set ℂ := (fun x : ℝ => (x : ℂ) * t0) '' Set.Icc (0 : ℝ) 1
  have hKcomp : IsCompact K_seg :=
    isCompact_Icc.image (Complex.continuous_ofReal.mul continuous_const)
  have hKsub : K_seg ⊆ D_t := by
    rintro _ ⟨x, hx, rfl⟩; exact hDt.2.2 t0 ht0 x hx
  have hrad : ∀ z ∈ K_seg, ∃ r : ℝ, 0 < r ∧ Metric.ball z r ⊆ D_t := fun z hz =>
    Metric.isOpen_iff.mp hDt.1 z (hKsub hz)
  choose rz hrz_pos hrz_sub using hrad
  obtain ⟨s, hs⟩ := hKcomp.elim_finite_subcover (fun z : K_seg => Metric.ball z.1 (rz z.1 z.2 / 2))
    (fun _ => Metric.isOpen_ball)
    (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hrz_pos z hz))⟩)
  have hs_ne : s.Nonempty := by
    have h0mem : (0 : ℂ) ∈ K_seg := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    have := hs h0mem; simp only [Set.mem_iUnion, exists_prop] at this
    rcases this with ⟨x, hx, _⟩; exact ⟨x, hx⟩
  classical
  set ε : ℝ := (s.image fun z : K_seg => rz z.1 z.2 / 2).min' (hs_ne.image _)
  have hεpos : 0 < ε := by
    rcases Finset.mem_image.mp (Finset.min'_mem _ (hs_ne.image (fun z : K_seg => rz z.1 z.2 / 2))) with ⟨x, _, hx⟩
    dsimp only [ε]; rw [← hx]; exact half_pos (hrz_pos x.1 x.2)
  have hKball : ∀ z ∈ K_seg, Metric.ball z ε ⊆ D_t := by
    intro z hz w hw
    have hzs := hs hz; simp only [Set.mem_iUnion, exists_prop] at hzs
    rcases hzs with ⟨x, hxs, hzx⟩
    have hle : ε ≤ rz x.1 x.2 / 2 := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨x, hxs, rfl⟩)
    rw [Metric.mem_ball] at hw hzx
    exact hrz_sub x.1 x.2 (Metric.mem_ball.mpr (by linarith [dist_triangle w z x.1]))
  let D_rev0 : Set ℂ := ⋃ x ∈ Set.Icc (0 : ℝ) 1, Metric.ball ((x : ℂ) * t0) ε
  refine ⟨D_rev0, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact isOpen_biUnion fun _ _ => Metric.isOpen_ball
  · exact Set.mem_iUnion₂.mpr ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩, by simp [hεpos]⟩
  · intro u hu σ hσ
    rcases Set.mem_iUnion₂.mp hu with ⟨x, hx, hux⟩
    refine Set.mem_biUnion ⟨mul_nonneg hσ.1 hx.1, s4Mul_le_one hσ.2 hx.1 hx.2⟩ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hux ⊢
    have hfac : (σ : ℂ) * u - ((σ * x : ℝ) : ℂ) * t0 = (σ : ℂ) * (u - (x : ℂ) * t0) := by push_cast; ring
    rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.1]
    calc σ * ‖u - (x : ℂ) * t0‖ ≤ 1 * ‖u - (x : ℂ) * t0‖ :=
          mul_le_mul_of_nonneg_right hσ.2 (norm_nonneg _)
      _ = ‖u - (x : ℂ) * t0‖ := one_mul _
      _ < ε := hux
  · exact Set.mem_iUnion₂.mpr ⟨(1 : ℝ), ⟨zero_le_one, le_rfl⟩, by simp [hεpos]⟩
  · intro u hu
    rcases Set.mem_iUnion₂.mp hu with ⟨x, hx, hux⟩
    have h1x : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hmemK : ((1 - x : ℝ) : ℂ) * t0 ∈ K_seg := ⟨1 - x, h1x, rfl⟩
    refine hKball _ hmemK ?_
    rw [Metric.mem_ball, dist_eq_norm] at hux ⊢
    have heq : (t0 - u) - ((1 - x : ℝ) : ℂ) * t0 = -(u - (x : ℂ) * t0) := by push_cast; ring
    rwa [heq, norm_neg]

/-- 1D real linear integral cancellation identity powering both halves of reverse-evolution inversion:
`∫ x in 0..1, g x - ∫ u in 0..1, σ * g(1 - u * σ) = ∫ v in 0..1, (1 - σ) * g(v * (1 - σ))`. -/
private theorem s4StarIntegral_rev_sub {g : ℝ → ℂ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..1, g x) - (∫ u in (0 : ℝ)..1, (σ : ℂ) * g (1 - u * σ)) =
      ∫ v in (0 : ℝ)..1, ((1 - σ : ℝ) : ℂ) * g (v * (1 - σ)) := by
  have h1 : ∀ a : ℝ, a ∈ Set.Icc (0 : ℝ) 1 →
      (∫ v in (0 : ℝ)..1, (a : ℂ) * g (v * a)) = ∫ x in (0 : ℝ)..a, g x := by
    intro a ha
    by_cases ha0 : a = 0
    · subst ha0; simp
    · have hapos : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm ha0)
      have hsub := intervalIntegral.integral_comp_mul_right (f := g) (a := (0 : ℝ)) (b := 1) ha0
      simp only [zero_mul, one_mul] at hsub
      rw [intervalIntegral.integral_const_mul, hsub]
      have hsm : (a⁻¹ : ℝ) • (∫ x in (0 : ℝ)..a, g x) = ((a⁻¹ : ℝ) : ℂ) * (∫ x in (0 : ℝ)..a, g x) := rfl
      rw [hsm, ← mul_assoc]
      have hca : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0
      push_cast; field_simp [hca]
  have h2 : (∫ u in (0 : ℝ)..1, (σ : ℂ) * g (1 - u * σ)) = ∫ x in (1 - σ)..1, g x := by
    by_cases hσ0 : σ = 0
    · subst hσ0; simp
    · have hsub1 : (∫ u in (0 : ℝ)..1, g (1 - u * σ)) =
          ∫ u in (0 : ℝ)..1, g (1 + u * (-σ)) := by
        refine intervalIntegral.integral_congr fun u _ => ?_; ring_nf
      rw [intervalIntegral.integral_const_mul, hsub1]
      have haff := intervalIntegral.integral_comp_mul_right (f := fun x => g (1 + x)) (a := (0 : ℝ)) (b := 1) (neg_ne_zero.mpr hσ0)
      simp only [zero_mul, one_mul] at haff
      rw [haff]
      have htr := intervalIntegral.integral_comp_add_left (f := g) (d := (1 : ℝ)) (a := (0 : ℝ)) (b := -σ)
      simp only [add_zero] at htr
      rw [htr, intervalIntegral.integral_symm (1 + -σ) 1]
      have h1s : 1 + -σ = 1 - σ := by ring
      rw [h1s]
      have hsm : ((-σ)⁻¹ : ℝ) • -(∫ x in (1 - σ)..1, g x) =
          (((-σ)⁻¹ : ℝ) : ℂ) * (-(∫ x in (1 - σ)..1, g x)) := rfl
      rw [hsm, ← mul_assoc]
      have hcσ : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ0
      push_cast; field_simp [hcσ]
  have hint1 : IntervalIntegrable g MeasureTheory.volume 0 (1 - σ) :=
    (hg.mono (by rw [Set.uIcc_of_le (by linarith [hσ.2])]; intro x hx; exact ⟨hx.1, by linarith [hx.2, hσ.1]⟩)).intervalIntegrable
  have hint2 : IntervalIntegrable g MeasureTheory.volume (1 - σ) 1 :=
    (hg.mono (by rw [Set.uIcc_of_le (by linarith [hσ.1])]; intro x hx; exact ⟨by linarith [hx.1, hσ.2], hx.2⟩)).intervalIntegrable
  rw [h2, h1 (1 - σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩,
    ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, add_sub_cancel_right]

/-- Drop shift helper for filtration consistency `(6c)`. -/
private def s4DropShift (s : ℕ) (P : F1DropSym) : F1DropSym :=
  fun r y p => if r < s then 0 else P (r - s) y p

private theorem s4WeylConv_dropShift (c : ℂ) (s : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (P : F1DropSym) (k : ℕ) :
    ∀ q ∈ U, f1DropWeylConv c (s4DropShift s P) k q.1 q.2 = s4DropShift s (f1DropWeylConv c P) k q.1 q.2 := by
  intro q hq
  unfold s4DropShift f1DropWeylConv
  by_cases hks : k < s
  · rw [ite_eq_left hks]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hrs : r < s := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hks
    unfold f1MultiSum
    refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
    have h0 : Set.EqOn (f1Piece (fun r' y p => if r' < s then 0 else P (r' - s) y p) r) (fun _ => 0) U :=
      fun _ _ => by simp [f1Piece, hrs]
    dsimp only
    have hYP : f1IterP ![a0, a1, k - r - a0 - a1] (f1IterY ![a0, a1, k - r - a0 - a1] (f1Piece (fun r' y p => if r' < s then 0 else P (r' - s) y p) r)) q = 0 :=
      (s4IterYP_congr _ _ hU h0 hq).trans (s4IterYP_zero _ _ hU q hq)
    rw [hYP, mul_zero]
  · rw [ite_eq_right hks]
    have hsk : s ≤ k := Nat.le_of_not_lt hks
    symm
    refine Finset.sum_bij_ne_zero (fun r' _ _ => s + r')
      (fun r' hr' _ => Finset.mem_range.mpr (by have := Finset.mem_range.mp hr'; omega))
      (fun _ _ _ _ _ _ h => by omega)
      (fun r hr hne => by
        by_cases hrs : r < s
        · exfalso; apply hne
          unfold f1MultiSum
          refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
          have h0 : Set.EqOn (f1Piece (fun r' y p => if r' < s then 0 else P (r' - s) y p) r) (fun _ => 0) U :=
            fun _ _ => by simp [f1Piece, hrs]
          dsimp only
          rw [s4IterP_congr _ hU (s4IterY_congr _ hU h0) hq,
              show f1IterP _ (f1IterY _ (fun _ => 0)) q = 0 from s4IterYP_zero _ _ hU q hq, mul_zero]
        · refine ⟨r - s, Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega), ?_, by omega⟩
          intro h0; apply hne
          have heq : k - s - (r - s) = k - r := by omega
          rw [heq] at h0
          convert h0 using 1
          unfold f1MultiSum
          refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
          dsimp only
          have hYP : f1IterP ![a0, a1, k - r - a0 - a1] (f1IterY ![a0, a1, k - r - a0 - a1] (f1Piece (fun r' y p => if r' < s then 0 else P (r' - s) y p) r)) q =
              f1IterP ![a0, a1, k - r - a0 - a1] (f1IterY ![a0, a1, k - r - a0 - a1] (f1Piece P (r - s))) q :=
            s4IterYP_congr _ _ hU (fun _ _ => by simp [f1Piece, hrs]) hq
          rw [hYP])
      (fun r' _ _ => by
        rw [show k - (s + r') = k - s - r' by omega]
        unfold f1MultiSum
        refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
        dsimp only
        have hYP : f1IterP ![a0, a1, k - s - r' - a0 - a1] (f1IterY ![a0, a1, k - s - r' - a0 - a1] (f1Piece P r')) q =
            f1IterP ![a0, a1, k - s - r' - a0 - a1] (f1IterY ![a0, a1, k - s - r' - a0 - a1] (f1Piece (fun r'' y p => if r'' < s then 0 else P (r'' - s) y p) (s + r'))) q :=
          s4IterYP_congr _ _ hU (fun _ _ => by simp [f1Piece, show ¬ (s + r' < s) by omega]) hq
        rw [hYP])

private theorem s4IterYP_negMom (α β : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ q ∈ U, f4IterYP α β (f1NegMom f) q = (-1 : ℂ) ^ (f4MultiLen β) * f4IterYP α β f (q.1, -q.2) := by
  have hY1 : ∀ (i : Fin 3) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g U →
      ∀ q ∈ U, f1DY i (f1NegMom g) q = f1DY i g (q.1, -q.2) := by
    intro i g hg q hq
    let L : F1PhasePt →L[ℂ] F1PhasePt :=
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod (-(ContinuousLinearMap.snd ℂ F1Coord F1Coord))
    have hneg : (q.1, -q.2) ∈ U := by simpa using hUc q hq (-1) (by norm_num)
    have hfd := (hg (q.1, -q.2) hneg).differentiableAt.hasFDerivAt.comp q L.hasFDerivAt
    have h1 := congrArg (fun T : F1PhasePt →L[ℂ] ℂ => T (Pi.single i 1, 0)) hfd.fderiv
    change (fderiv ℂ (g ∘ L) q) (Pi.single i 1, 0) = (fderiv ℂ g (q.1, -q.2)) (Pi.single i 1, 0)
    simpa [Function.comp_def, L] using h1
  have hP1 : ∀ (i : Fin 3) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g U →
      ∀ q ∈ U, f1DP i (f1NegMom g) q = -f1DP i g (q.1, -q.2) := by
    intro i g hg q hq
    let L : F1PhasePt →L[ℂ] F1PhasePt :=
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod (-(ContinuousLinearMap.snd ℂ F1Coord F1Coord))
    have hneg : (q.1, -q.2) ∈ U := by simpa using hUc q hq (-1) (by norm_num)
    have hfd := (hg (q.1, -q.2) hneg).differentiableAt.hasFDerivAt.comp q L.hasFDerivAt
    have h1 := congrArg (fun T : F1PhasePt →L[ℂ] ℂ => T (0, Pi.single i 1)) hfd.fderiv
    have hLv : L (0, Pi.single i 1) = -((0, Pi.single i 1) : F1PhasePt) := by ext j <;> simp [L]
    change (fderiv ℂ (g ∘ L) q) (0, Pi.single i 1) = -((fderiv ℂ g (q.1, -q.2)) (0, Pi.single i 1))
    have h1' : (fderiv ℂ (g ∘ L) q) (0, Pi.single i 1) = (fderiv ℂ g (q.1, -q.2)) (L (0, Pi.single i 1)) := by
      simpa [ContinuousLinearMap.comp_apply] using h1
    rw [h1', hLv, map_neg]
  have hNegAna : ∀ (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g U → AnalyticOnNhd ℂ (f1NegMom g) U := by
    intro g hg q hq
    let L : F1PhasePt →L[ℂ] F1PhasePt :=
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod (-(ContinuousLinearMap.snd ℂ F1Coord F1Coord))
    have hneg : L q ∈ U := by simpa [L] using hUc q hq (-1) (by norm_num)
    exact (hg (L q) hneg).comp (L.analyticAt q)
  have hYiter : ∀ (i : Fin 3) (n : ℕ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g U →
      Set.EqOn ((f1DY i)^[n] (f1NegMom g)) (f1NegMom ((f1DY i)^[n] g)) U := by
    intro i n
    induction n with
    | zero => intro _ _ _ _; rfl
    | succ n ih =>
      intro g hg q hq
      simp only [Function.iterate_succ_apply]
      change (s4DirD (s4DirY i))^[n] (f1DY i (f1NegMom g)) q = _
      rw [s4DirD_iter_congr (s4DirY i) n hU (fun w hw => hY1 i g hg w hw) hq]
      exact ih _ (s4DirD_analyticOnNhd (s4DirY i) hg) hq
  have hPiter : ∀ (i : Fin 3) (n : ℕ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g U →
      ∀ q ∈ U, (f1DP i)^[n] (f1NegMom g) q = (-1 : ℂ) ^ n * (f1DP i)^[n] g (q.1, -q.2) := by
    intro i n
    induction n with
    | zero => intro _ _ _ _; simp [f1NegMom]
    | succ n ih =>
      intro g hg q hq
      simp only [Function.iterate_succ_apply]
      change (s4DirD (s4DirP i))^[n] (f1DP i (f1NegMom g)) q = _
      rw [s4DirD_iter_congr (s4DirP i) n hU (fun w hw => hP1 i g hg w hw) hq]
      have hsm := s4DirD_iter_smul (s4DirP i) n (-1) hU (hNegAna _ (s4DirD_analyticOnNhd (s4DirP i) hg)) q hq
      have hneg_eq : (fun w => -f1DP i g (w.1, -w.2)) = fun w => (-1 : ℂ) * f1NegMom (s4DirD (s4DirP i) g) w := by
        ext w; simp [f1NegMom, s4DP_eq]
      have hdp : s4DirD (s4DirP i) = f1DP i := (s4DP_eq i).symm
      rw [hneg_eq, hsm, hdp]
      rw [ih _ (by rw [← hdp]; exact s4DirD_analyticOnNhd (s4DirP i) hg) q hq, pow_succ']
      ring
  intro q hq
  have hY : Set.EqOn (f1IterY α (f1NegMom f)) (f1NegMom (f1IterY α f)) U := by
    intro w hw
    unfold f1IterY
    have ha0 : AnalyticOnNhd ℂ ((f1DY 0)^[α 0] f) U := s4DirD_iter_analyticOnNhd (s4DirY 0) (α 0) hf
    have ha1 : AnalyticOnNhd ℂ ((f1DY 1)^[α 1] ((f1DY 0)^[α 0] f)) U := s4DirD_iter_analyticOnNhd (s4DirY 1) (α 1) ha0
    have e0 := hYiter 0 (α 0) f hf
    have e1 : Set.EqOn ((f1DY 1)^[α 1] ((f1DY 0)^[α 0] (f1NegMom f))) (f1NegMom ((f1DY 1)^[α 1] ((f1DY 0)^[α 0] f))) U :=
      fun z hz => (s4DirD_iter_congr (s4DirY 1) (α 1) hU e0 hz).trans (hYiter 1 (α 1) _ ha0 hz)
    exact (s4DirD_iter_congr (s4DirY 2) (α 2) hU e1 hw).trans (hYiter 2 (α 2) _ ha1 hw)
  unfold f4IterYP
  rw [s4IterP_congr β hU hY hq]
  set g := f1IterY α f
  have hg : AnalyticOnNhd ℂ g U := s4IterY_analyticOnNhd α hf
  have hg0 : AnalyticOnNhd ℂ ((f1DP 0)^[β 0] g) U := s4DirD_iter_analyticOnNhd (s4DirP 0) (β 0) hg
  have hg1 : AnalyticOnNhd ℂ ((f1DP 1)^[β 1] ((f1DP 0)^[β 0] g)) U := s4DirD_iter_analyticOnNhd (s4DirP 1) (β 1) hg0
  unfold f1IterP f4MultiLen
  have e0 : Set.EqOn ((f1DP 0)^[β 0] (f1NegMom g)) (fun w => (-1 : ℂ) ^ (β 0) * f1NegMom ((f1DP 0)^[β 0] g) w) U :=
    fun w hw => hPiter 0 (β 0) g hg w hw
  have e1 : Set.EqOn ((f1DP 1)^[β 1] ((f1DP 0)^[β 0] (f1NegMom g)))
      (fun w => ((-1 : ℂ) ^ (β 0) * (-1 : ℂ) ^ (β 1)) * f1NegMom ((f1DP 1)^[β 1] ((f1DP 0)^[β 0] g)) w) U := by
    intro w hw
    change (s4DirD (s4DirP 1))^[β 1] ((f1DP 0)^[β 0] (f1NegMom g)) w = _
    rw [s4DirD_iter_congr (s4DirP 1) (β 1) hU e0 hw,
      s4DirD_iter_smul (s4DirP 1) (β 1) ((-1 : ℂ) ^ (β 0)) hU (hNegAna _ hg0) w hw,
      ← s4DP_eq, hPiter 1 (β 1) _ hg0 w hw]
    unfold f1NegMom; ring
  change (s4DirD (s4DirP 2))^[β 2] ((f1DP 1)^[β 1] ((f1DP 0)^[β 0] (f1NegMom g))) q = _
  rw [s4DirD_iter_congr (s4DirP 2) (β 2) hU e1 hq,
    s4DirD_iter_smul (s4DirP 2) (β 2) _ hU (hNegAna _ hg1) q hq,
    ← s4DP_eq, hPiter 2 (β 2) _ hg1 q hq, pow_add, pow_add]
  ring

private theorem s4WeylConv_shift (c : ℂ) {U : Set F1PhasePt} (hU : IsOpen U) {X : F1DropSym}
    (hX0 : Set.EqOn (f1Piece X 0) (fun _ => 0) U) (r : ℕ) {q : F1PhasePt} (hq : q ∈ U) :
    f1DropWeylConv c (fun k => X (k + 1)) r q.1 q.2 = f1DropWeylConv c X (r + 1) q.1 q.2 := by
  unfold f1DropWeylConv
  conv_rhs => rw [Finset.sum_range_succ']
  have h0 : f1MultiSum (r + 1 - 0) (fun α => (c ^ (r + 1 - 0) * ((f1MultiFact α : ℂ))⁻¹) *
      f1IterP α (f1IterY α (f1Piece X 0)) q) = 0 := by
    unfold f1MultiSum; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
    dsimp only
    rw [s4IterP_congr _ hU (s4IterY_congr _ hU hX0) hq,
        show f1IterP _ (f1IterY _ (fun _ => 0)) q = 0 from s4IterYP_zero _ _ hU q hq, mul_zero]
  rw [show (q.1, q.2) = q from rfl, h0, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show r + 1 - (k + 1) = r - k by omega]; rfl

private theorem s4DropProd_congr {U : Set F1PhasePt} (hU : IsOpen U) {X1 X2 Y1 Y2 : F1DropSym}
    (h1 : ∀ r, Set.EqOn (f1Piece X1 r) (f1Piece X2 r) U)
    (h2 : ∀ r, Set.EqOn (f1Piece Y1 r) (f1Piece Y2 r) U) (k : ℕ) :
    Set.EqOn (f1Piece (f1DropProd X1 Y1) k) (f1Piece (f1DropProd X2 Y2) k) U := by
  intro u hu; unfold f1Piece f1DropProd f1MultiSum
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => by
      dsimp only; rw [show (u.1, u.2) = u from rfl, s4IterP_congr _ hU (h1 a) hu, s4IterY_congr _ hU (h2 b) hu]

private theorem s4MultiSum6_congr (k : ℕ) {F G : (Fin 3 → ℕ) → (Fin 3 → ℕ) → ℂ}
    (h : ∀ a a0 a1 b0 b1, a ≤ k → a0 ≤ a → a1 ≤ a - a0 → b0 ≤ k - a → b1 ≤ k - a - b0 →
      F ![a0, a1, a - a0 - a1] ![b0, b1, k - a - b0 - b1] =
      G ![a0, a1, a - a0 - a1] ![b0, b1, k - a - b0 - b1]) :
    f4MultiSum6 k F = f4MultiSum6 k G := by
  unfold f4MultiSum6 f1MultiSum
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun a0 ha0 =>
    Finset.sum_congr rfl fun a1 ha1 => Finset.sum_congr rfl fun b0 hb0 =>
      Finset.sum_congr rfl fun b1 hb1 => ?_
  exact h a a0 a1 b0 b1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)) (by have := Finset.mem_range.mp ha1; omega)
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb0)) (by have := Finset.mem_range.mp hb1; omega)

private theorem s4MultiSum6_sum_comm (k : ℕ) {ι : Type*} (S : Finset ι)
    (F : (Fin 3 → ℕ) → (Fin 3 → ℕ) → ι → ℂ) :
    f4MultiSum6 k (fun α β => ∑ i ∈ S, F α β i) = ∑ i ∈ S, f4MultiSum6 k (fun α β => F α β i) := by
  unfold f4MultiSum6 f1MultiSum
  have h1 : ∀ a b, (∑ a0 ∈ Finset.range (a + 1), ∑ a1 ∈ Finset.range (a + 1 - a0),
      ∑ b0 ∈ Finset.range (b + 1), ∑ b1 ∈ Finset.range (b + 1 - b0),
        ∑ i ∈ S, F ![a0, a1, a - a0 - a1] ![b0, b1, b - b0 - b1] i) =
      ∑ i ∈ S, ∑ a0 ∈ Finset.range (a + 1), ∑ a1 ∈ Finset.range (a + 1 - a0),
        ∑ b0 ∈ Finset.range (b + 1), ∑ b1 ∈ Finset.range (b + 1 - b0),
          F ![a0, a1, a - a0 - a1] ![b0, b1, b - b0 - b1] i := fun a b => by
    calc _ = ∑ a0 ∈ Finset.range (a + 1), ∑ a1 ∈ Finset.range (a + 1 - a0),
              ∑ b0 ∈ Finset.range (b + 1), ∑ i ∈ S, ∑ b1 ∈ Finset.range (b + 1 - b0),
                F ![a0, a1, a - a0 - a1] ![b0, b1, b - b0 - b1] i :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a0 ∈ Finset.range (a + 1), ∑ a1 ∈ Finset.range (a + 1 - a0),
              ∑ i ∈ S, ∑ b0 ∈ Finset.range (b + 1), ∑ b1 ∈ Finset.range (b + 1 - b0),
                F ![a0, a1, a - a0 - a1] ![b0, b1, b - b0 - b1] i :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a0 ∈ Finset.range (a + 1), ∑ i ∈ S, ∑ a1 ∈ Finset.range (a + 1 - a0),
              ∑ b0 ∈ Finset.range (b + 1), ∑ b1 ∈ Finset.range (b + 1 - b0),
                F ![a0, a1, a - a0 - a1] ![b0, b1, b - b0 - b1] i :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  calc (∑ a ∈ Finset.range (k + 1), ∑ a0 ∈ Finset.range (a + 1), ∑ a1 ∈ Finset.range (a + 1 - a0),
        ∑ b0 ∈ Finset.range (k - a + 1), ∑ b1 ∈ Finset.range (k - a + 1 - b0),
          ∑ i ∈ S, F ![a0, a1, a - a0 - a1] ![b0, b1, k - a - b0 - b1] i)
      = ∑ a ∈ Finset.range (k + 1), ∑ i ∈ S, ∑ a0 ∈ Finset.range (a + 1), ∑ a1 ∈ Finset.range (a + 1 - a0),
          ∑ b0 ∈ Finset.range (k - a + 1), ∑ b1 ∈ Finset.range (k - a + 1 - b0),
            F ![a0, a1, a - a0 - a1] ![b0, b1, k - a - b0 - b1] i :=
        Finset.sum_congr rfl fun a _ => h1 a (k - a)
    _ = _ := Finset.sum_comm

private theorem s4MultiSum6_comm (k j : ℕ)
    (F : (Fin 3 → ℕ) → (Fin 3 → ℕ) → (Fin 3 → ℕ) → (Fin 3 → ℕ) → ℂ) :
    f4MultiSum6 k (fun α β => f4MultiSum6 j (fun γY γP => F α β γY γP)) =
    f4MultiSum6 j (fun γY γP => f4MultiSum6 k (fun α β => F α β γY γP)) := by
  conv_lhs => unfold f4MultiSum6; simp only [f1MultiSum]
  have h1 : ∀ a b,
      f4MultiSum6 k (fun α β => ∑ c0 ∈ Finset.range (a + 1), ∑ c1 ∈ Finset.range (a + 1 - c0),
        ∑ d0 ∈ Finset.range (b + 1), ∑ d1 ∈ Finset.range (b + 1 - d0),
          F α β ![c0, c1, a - c0 - c1] ![d0, d1, b - d0 - d1]) =
      ∑ c0 ∈ Finset.range (a + 1), ∑ c1 ∈ Finset.range (a + 1 - c0),
        ∑ d0 ∈ Finset.range (b + 1), ∑ d1 ∈ Finset.range (b + 1 - d0),
          f4MultiSum6 k (fun α β => F α β ![c0, c1, a - c0 - c1] ![d0, d1, b - d0 - d1]) := fun a b => by
    rw [s4MultiSum6_sum_comm]
    refine Finset.sum_congr rfl fun c0 _ => ?_
    rw [s4MultiSum6_sum_comm]
    refine Finset.sum_congr rfl fun c1 _ => ?_
    rw [s4MultiSum6_sum_comm]
    refine Finset.sum_congr rfl fun d0 _ => ?_
    exact s4MultiSum6_sum_comm k _ _
  conv_rhs => unfold f4MultiSum6; simp only [f1MultiSum]
  change f4MultiSum6 k (fun α β => ∑ c ∈ Finset.range (j + 1), ∑ c0 ∈ Finset.range (c + 1),
    ∑ c1 ∈ Finset.range (c + 1 - c0), ∑ d0 ∈ Finset.range (j - c + 1), ∑ d1 ∈ Finset.range (j - c + 1 - d0),
      F α β ![c0, c1, c - c0 - c1] ![d0, d1, j - c - d0 - d1]) = _
  rw [s4MultiSum6_sum_comm]
  exact Finset.sum_congr rfl fun c _ => h1 c (j - c)

private theorem s4MultiSum6_mul_right (k : ℕ) (F : (Fin 3 → ℕ) → (Fin 3 → ℕ) → ℂ) (c : ℂ) :
    f4MultiSum6 k (fun α β => F α β * c) = f4MultiSum6 k F * c := by
  unfold f4MultiSum6 f1MultiSum
  simp_rw [← Finset.sum_mul]

private theorem s4Clause6_d (hBds : T_f_4_weyl_gevrey_bounds_v1)
    (hStar : T_holo_star_primitive) (hOsg : T_holo_osgood)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (D_t : Set ℂ) (Ω_μ : Set E) (U_src U_tgt U_big : Set F1PhasePt)
    (H : ℂ → E → F1PhasePt → ℂ)
    (Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt)
    (B : ℂ → E → F1ZSym)
    (hFlow : f4IsClassicalTubeFlow D_t Ω_μ U_src U_tgt U_big H Φ Ψ)
    (hB : f4FamilyIsAnalytic 1 (D_t ×ˢ Ω_μ) U_big (fun x : ℂ × E => B x.1 x.2))
    (hBH : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U_big, f1Principal 1 (B t μ) q = H t μ q) :
    let Q : ℤ → E → F1ZSym → ℂ → F1ZSym := fun m μ P t =>
      f4NormalTransportZ (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) m P t
    ∀ (m : ℤ) (μ : E) (P : F1ZSym) (A : ℂ → F1ZSym),
      μ ∈ Ω_μ → f1ZIsAnalytic m U_src P →
      f4FamilyIsFormalAnalytic m D_t U_big A →
      f1ZEqOn U_src (A 0) P →
      (∀ t ∈ D_t, ∀ d : ℤ, d ≤ m → ∀ q ∈ U_big,
        HasDerivAt (fun τ => A τ d q.1 q.2) (f1ZComm 1 m (B t μ) (A t) d q.1 q.2) t) →
      ∀ t ∈ D_t, f1ZEqOn U_tgt (A t) (Q m μ P t) := by
  intro Q
  have ⟨hDt, hΩ, hUsrc, hUcsrc, hUtgt, hUctgt, hUbig, hUcbig, hTgtBig, hHana, hHhom,
    hΦana, hΨana, hΦtgt, hΨbig, hΦ0, hΨ0, hΦeq, hΨeq, hΦode⟩ := hFlow
  let BW : ℂ → E → F1DropSym := fun t μ => f1NormalToWeyl (f1ToDrop 1 (B t μ))
  have hBW_ana : ∀ l : ℕ, AnalyticOnNhd ℂ
      (fun x : ℂ × E × F1PhasePt => BW x.1 x.2.1 l x.2.2.1 x.2.2.2) (D_t ×ˢ Ω_μ ×ˢ U_big) := by
    intro l
    let sw : ℂ × E × F1PhasePt →L[ℂ] (ℂ × E) × F1PhasePt :=
      ((ContinuousLinearMap.fst ℂ ℂ (E × F1PhasePt)).prod
        ((ContinuousLinearMap.fst ℂ E F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt)))).prod
        ((ContinuousLinearMap.snd ℂ E F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt)))
    have h1 := s4WeylConv_joint_analytic (-(1 / 2 : ℂ)) (hDt.1.prod hΩ) hUbig
      (P := fun x : ℂ × E => f1ToDrop 1 (B x.1 x.2)) (fun r => (hB.1.2.2.2.2 r).1) l
    exact fun x hx => (h1 (sw x) ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩).comp (sw.analyticAt x)
  have hBW_H : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U_big, BW t μ 0 q.1 q.2 = H t μ q := by
    intro t ht μ hμ q hq
    have h0 : BW t μ 0 q.1 q.2 = B t μ 1 q.1 q.2 := by
      simp [BW, f1NormalToWeyl, f1DropWeylConv, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop]
    rw [h0]; exact hBH t ht μ hμ q hq
  have hBW_hom : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ l : ℕ,
      AnalyticOnNhd ℂ (f1Piece (BW t μ) l) U_big ∧ f1IsHomog (1 - (l : ℤ)) U_big (f1Piece (BW t μ) l) := by
    intro t ht μ hμ l
    have hBpt : ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece (f1ToDrop 1 (B t μ)) r) U_big ∧
        f1IsHomog (1 - (r : ℤ)) U_big (f1Piece (f1ToDrop 1 (B t μ)) r) := fun r =>
      ⟨fun q hq => ((hB.1.2.2.2.2 r).1 ((t, μ), q) ⟨⟨ht, hμ⟩, hq⟩).comp (f := fun u : F1PhasePt => ((t, μ), u))
          (analyticAt_const.prod analyticAt_id),
       (hB.1.2.2.2.2 r).2 (t, μ) ⟨ht, hμ⟩⟩
    exact ⟨s4WeylConv_analytic (-(1 / 2 : ℂ)) (fun r => (hBpt r).1) l, s4WeylConv_homog _ hUbig hUcbig hBpt l⟩
  have hB_isAna : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, f1DropIsAnalytic 1 U_big (f1ToDrop 1 (B t μ)) := by
    intro t ht μ hμ
    refine ⟨hUbig, hUcbig, fun r => ⟨fun q hq => ((hB.1.2.2.2.2 r).1 ((t, μ), q) ⟨⟨ht, hμ⟩, hq⟩).comp
        (f := fun u : F1PhasePt => ((t, μ), u)) (analyticAt_const.prod analyticAt_id),
      (hB.1.2.2.2.2 r).2 (t, μ) ⟨ht, hμ⟩⟩, fun K hK hKU => ?_⟩
    obtain ⟨M, A, hG⟩ := hB.2 {(t, μ)} K isCompact_singleton (Set.singleton_subset_iff.mpr ⟨ht, hμ⟩) hK hKU
    exact ⟨M, A, hG.2.2 (t, μ) rfl⟩
  have hConstFam : ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U_src P → f4FamilyIsAnalytic m Ω_μ U_src (fun _ => P) := by
    intro m P hP
    refine ⟨⟨hΩ, hUsrc, hUcsrc, fun _ _ => hP.1, fun r => ?_⟩, fun S K _ _ hK hKU => ?_⟩
    · refine ⟨fun x hx => ((hP.2.2.2.1 r).1 x.2 hx.2).comp ((ContinuousLinearMap.snd ℂ E F1PhasePt).analyticAt x),
        fun _ _ => (hP.2.2.2.1 r).2⟩
    · obtain ⟨M, A, hG⟩ := hP.2.2.2.2 K hK hKU
      exact ⟨M, A, hG.1, hG.2.1, fun _ _ => hG⟩
  -- (6d) Drop-recursive uniqueness on the tube:
  have h6d : ∀ (m : ℤ) (μ : E) (P : F1ZSym) (A : ℂ → F1ZSym),
      μ ∈ Ω_μ → f1ZIsAnalytic m U_src P →
      f4FamilyIsFormalAnalytic m D_t U_big A →
      f1ZEqOn U_src (A 0) P →
      (∀ t ∈ D_t, ∀ d : ℤ, d ≤ m → ∀ q ∈ U_big,
        HasDerivAt (fun τ => A τ d q.1 q.2) (f1ZComm 1 m (B t μ) (A t) d q.1 q.2) t) →
      ∀ t ∈ D_t, f1ZEqOn U_tgt (A t) (Q m μ P t) := by
    intro m μ P A hμ hP hA hA0 hAode
    have hPf := hConstFam m P hP
    have hPW_ana : ∀ r, AnalyticOnNhd ℂ (fun x : E × F1PhasePt => f1NormalToWeyl (f1ToDrop m P) r x.2.1 x.2.2) (Ω_μ ×ˢ U_src) :=
      fun r => s4WeylConv_joint_analytic (-(1 / 2 : ℂ)) hΩ hUsrc (P := fun _ : E => f1ToDrop m P) (fun k => (hPf.1.2.2.2.2 k).1) r
    let M : ℂ → F1DropSym := fun τ => f1NormalToWeyl (f1ToDrop m (A τ))
    have hA_drop_ana : ∀ r, AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => f1ToDrop m (A x.1) r x.2.1 x.2.2) (D_t ×ˢ U_big) :=
      fun r => (hA.2.2.2.2 r).1
    have hM_ana : ∀ r, AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => M x.1 r x.2.1 x.2.2)
        {x : ℂ × F1PhasePt | x.1 ∈ D_t ∧ x.2 ∈ U_big ∧ Φ x.1 μ x.2 ∈ U_src} := fun r x hx =>
      s4WeylConv_joint_analytic (-(1 / 2 : ℂ)) hDt.1 hUbig (P := fun τ => f1ToDrop m (A τ)) hA_drop_ana r x ⟨hx.1, hx.2.1⟩
    have hM_eq := s4WeylODE_unique_on_src hBds hStar hOsg hFlow (B := BW) (P := fun _ => f1NormalToWeyl (f1ToDrop m P))
      hBW_ana hBW_H hPW_ana hμ (M := M) hM_ana
      (fun r z hz => s4WeylConv_congr _ hUsrc (fun k w hw => hA0 (m - (k : ℤ)) w hw) r hz)
      (by
        intro t ht z hz r
        set q0 := Ψ t μ z
        have hq0b : q0 ∈ U_big := (hΨbig t ht μ hμ z hz).1
        have hAd_drop : ∀ k, ∀ w ∈ U_big, HasDerivAt (fun τ => f1ToDrop m (A τ) k w.1 w.2)
            (f1DropProd (f1ToDrop 1 (B t μ)) (f1ToDrop m (A t)) (k + 1) w.1 w.2 -
             f1DropProd (f1ToDrop m (A t)) (f1ToDrop 1 (B t μ)) (k + 1) w.1 w.2) t := by
          intro k w hw
          have h1 := hAode t ht (m - (k : ℤ)) (by omega) w hw
          unfold f1ZComm f1ZSub f1ZProd f1OfDrop at h1
          rw [ite_eq_left (by omega : m - (k : ℤ) ≤ 1 + m), ite_eq_left (by omega : m - (k : ℤ) ≤ m + 1),
            show (1 + m - (m - (k : ℤ))).toNat = k + 1 by omega,
            show (m + 1 - (m - (k : ℤ))).toNat = k + 1 by omega] at h1
          exact h1
        have hMd := s4WeylConv_hasDerivAt (-(1 / 2 : ℂ)) (hDt.1.prod hUbig) (A := fun τ => f1ToDrop m (A τ)) hA_drop_ana hUbig
          (fun w hw => ⟨ht, hw⟩)
          (A' := fun k y p => f1DropProd (f1ToDrop 1 (B t μ)) (f1ToDrop m (A t)) (k + 1) y p - f1DropProd (f1ToDrop m (A t)) (f1ToDrop 1 (B t μ)) (k + 1) y p)
          hAd_drop r hq0b
        have hBpt : ∀ k, AnalyticOnNhd ℂ (f1Piece (f1ToDrop 1 (B t μ)) k) U_big := fun k => (hB_isAna t ht μ hμ).2.2.1 k |>.1
        have hApt : ∀ k, AnalyticOnNhd ℂ (f1Piece (f1ToDrop m (A t)) k) U_big := fun k w hw =>
          (hA_drop_ana k (t, w) ⟨ht, hw⟩).comp (f := fun u : F1PhasePt => (t, u)) (analyticAt_const.prod analyticAt_id)
        have hProdAna : ∀ (X Y : F1DropSym), (∀ k, AnalyticOnNhd ℂ (f1Piece X k) U_big) →
            (∀ k, AnalyticOnNhd ℂ (f1Piece Y k) U_big) → ∀ k, AnalyticOnNhd ℂ (f1Piece (f1DropProd X Y) k) U_big := by
          intro X Y hX hY k u hu; unfold f1Piece f1DropProd f1MultiSum
          refine Finset.analyticAt_fun_sum _ fun a _ => Finset.analyticAt_fun_sum _ fun b _ =>
            Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ =>
              (analyticAt_const.mul (s4IterP_analyticOnNhd _ (hX a) u hu)).mul (s4IterY_analyticOnNhd _ (hY b) u hu)
        have hC0 : ∀ u ∈ U_big, f1DropProd (f1ToDrop 1 (B t μ)) (f1ToDrop m (A t)) 0 u.1 u.2 -
            f1DropProd (f1ToDrop m (A t)) (f1ToDrop 1 (B t μ)) 0 u.1 u.2 = 0 := fun u _ => by
          simp [f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece]; ring
        have hSh : f1NormalToWeyl (fun k y p => f1DropProd (f1ToDrop 1 (B t μ)) (f1ToDrop m (A t)) (k + 1) y p -
              f1DropProd (f1ToDrop m (A t)) (f1ToDrop 1 (B t μ)) (k + 1) y p) r q0.1 q0.2 =
            f1DropWeylComm (BW t μ) (M t) (r + 1) q0.1 q0.2 := by
          have h1 : f1NormalToWeyl (fun k y p => f1DropProd (f1ToDrop 1 (B t μ)) (f1ToDrop m (A t)) (k + 1) y p -
                f1DropProd (f1ToDrop m (A t)) (f1ToDrop 1 (B t μ)) (k + 1) y p) r q0.1 q0.2 =
              f1NormalToWeyl (fun k y p => f1DropProd (f1ToDrop 1 (B t μ)) (f1ToDrop m (A t)) k y p -
                f1DropProd (f1ToDrop m (A t)) (f1ToDrop 1 (B t μ)) k y p) (r + 1) q0.1 q0.2 := by
            unfold f1NormalToWeyl f1DropWeylConv; conv_rhs => rw [Finset.sum_range_succ']
            have h0 : f1MultiSum (r + 1 - 0) (fun α => ((-(1 / 2 : ℂ)) ^ (r + 1 - 0) * ((f1MultiFact α : ℂ))⁻¹) *
                f1IterP α (f1IterY α (f1Piece (fun k y p => f1DropProd (f1ToDrop 1 (B t μ)) (f1ToDrop m (A t)) k y p -
                  f1DropProd (f1ToDrop m (A t)) (f1ToDrop 1 (B t μ)) k y p) 0)) q0) = 0 := by
              unfold f1MultiSum; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
              dsimp only
              rw [s4IterP_congr _ hUbig (s4IterY_congr _ hUbig (fun u hu => show f1Piece (fun k y p => f1DropProd (f1ToDrop 1 (B t μ)) (f1ToDrop m (A t)) k y p -
                    f1DropProd (f1ToDrop m (A t)) (f1ToDrop 1 (B t μ)) k y p) 0 u = 0 from hC0 u hu)) hq0b,
                  show f1IterP _ (f1IterY _ (fun _ => 0)) q0 = 0 from s4IterYP_zero _ _ hUbig q0 hq0b, mul_zero]
            rw [show (q0.1, q0.2) = q0 from rfl, h0, add_zero]
            refine Finset.sum_congr rfl fun k _ => ?_; rw [show r + 1 - (k + 1) = r - k by omega]
            exact congrArg (f1MultiSum (r - k)) (funext fun α => congrArg _ (congrFun (congrArg (f1IterP α) (congrArg (f1IterY α) (funext fun _ => rfl))) q0))
          rw [h1]
          have hlin : f1NormalToWeyl (fun k y p => f1DropProd (f1ToDrop 1 (B t μ)) (f1ToDrop m (A t)) k y p -
                f1DropProd (f1ToDrop m (A t)) (f1ToDrop 1 (B t μ)) k y p) (r + 1) q0.1 q0.2 =
              f1NormalToWeyl (f1DropProd (f1ToDrop 1 (B t μ)) (f1ToDrop m (A t))) (r + 1) q0.1 q0.2 -
              f1NormalToWeyl (f1DropProd (f1ToDrop m (A t)) (f1ToDrop 1 (B t μ))) (r + 1) q0.1 q0.2 := by
            unfold f1NormalToWeyl f1DropWeylConv f1MultiSum
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a0 _ => ?_
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a1 _ => ?_
            dsimp only; rw [show (q0.1, q0.2) = q0 from rfl, ← mul_sub]; congr 1
            exact s4IterYP_sub _ _ hUbig (hProdAna _ _ hBpt hApt k) (hProdAna _ _ hApt hBpt k) q0 hq0b
          rw [hlin]; unfold f1DropWeylComm f1DropWeylProd
          have hB_inv : ∀ k, Set.EqOn (f1Piece (f1ToDrop 1 (B t μ)) k) (f1Piece (f1WeylToNormal (BW t μ)) k) U_big :=
            fun k u hu => (s4WeylToNormal_NormalToWeyl hBds hUbig hBpt k u hu).symm
          have hA_inv : ∀ k, Set.EqOn (f1Piece (f1ToDrop m (A t)) k) (f1Piece (f1WeylToNormal (M t)) k) U_big :=
            fun k u hu => (s4WeylToNormal_NormalToWeyl hBds hUbig hApt k u hu).symm
          have hPc1 : ∀ k, Set.EqOn (f1Piece (f1DropProd (f1ToDrop 1 (B t μ)) (f1ToDrop m (A t))) k)
              (f1Piece (f1DropProd (f1WeylToNormal (BW t μ)) (f1WeylToNormal (M t))) k) U_big := fun k u hu => by
            unfold f1Piece f1DropProd f1MultiSum
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => by
                dsimp only; rw [show (u.1, u.2) = u from rfl, s4IterP_congr _ hUbig (hB_inv a) hu, s4IterY_congr _ hUbig (hA_inv b) hu]
          have hPc2 : ∀ k, Set.EqOn (f1Piece (f1DropProd (f1ToDrop m (A t)) (f1ToDrop 1 (B t μ))) k)
              (f1Piece (f1DropProd (f1WeylToNormal (M t)) (f1WeylToNormal (BW t μ))) k) U_big := fun k u hu => by
            unfold f1Piece f1DropProd f1MultiSum
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => by
                dsimp only; rw [show (u.1, u.2) = u from rfl, s4IterP_congr _ hUbig (hA_inv a) hu, s4IterY_congr _ hUbig (hB_inv b) hu]
          unfold f1NormalToWeyl
          rw [s4WeylConv_congr_pt (-(1 / 2 : ℂ)) hUbig hPc1 (r + 1) hq0b,
              s4WeylConv_congr_pt (-(1 / 2 : ℂ)) hUbig hPc2 (r + 1) hq0b]
        change HasDerivAt (fun τ => M τ r q0.1 q0.2)
          (f1NormalToWeyl (fun k y p => f1DropProd (f1ToDrop 1 (B t μ)) (f1ToDrop m (A t)) (k + 1) y p -
            f1DropProd (f1ToDrop m (A t)) (f1ToDrop 1 (B t μ)) (k + 1) y p) r q0.1 q0.2) t at hMd
        rwa [hSh] at hMd)
    intro t ht d q hq
    unfold Q f4NormalTransportZ f1OfDrop f4NormalTransportDrop
    by_cases hdm : d ≤ m
    · rw [ite_eq_left hdm]
      set k := (m - d).toNat
      have hdk : d = m - (k : ℤ) := by omega
      have hApt : ∀ j, AnalyticOnNhd ℂ (f1Piece (f1ToDrop m (A t)) j) U_tgt := fun j w hw =>
        (hA_drop_ana j (t, w) ⟨ht, hTgtBig hw⟩).comp (f := fun u : F1PhasePt => (t, u)) (analyticAt_const.prod analyticAt_id)
      have hEqM : ∀ j, Set.EqOn (f1Piece (M t) j)
          (f1Piece (f4WeylTransport (fun σ => BW σ μ) (fun σ => Φ σ μ) (fun σ => Ψ σ μ)
            (f1NormalToWeyl (f1ToDrop m P)) t) j) U_tgt := by
        intro j w hw
        have h := hM_eq j t ht (Φ t μ w) (hΦtgt t ht μ hμ w hw).1
        rwa [(hΦtgt t ht μ hμ w hw).2] at h
      calc A t d q.1 q.2 = f1ToDrop m (A t) k q.1 q.2 := by unfold f1ToDrop; rw [← hdk]
        _ = f1WeylToNormal (M t) k q.1 q.2 := (s4WeylToNormal_NormalToWeyl hBds hUtgt hApt k q hq).symm
        _ = _ := s4WeylConv_congr _ hUtgt hEqM k hq
    · rw [ite_eq_right hdm]
      exact hA.2.2.2.1 t ht d (by omega) q (hTgtBig hq)
  exact h6d

private theorem s4Clause6_e1 (hBds : T_f_4_weyl_gevrey_bounds_v1)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (D_t : Set ℂ) (Ω_μ : Set E) (U_src U_tgt U_big : Set F1PhasePt)
    (H : ℂ → E → F1PhasePt → ℂ)
    (Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt)
    (B : ℂ → E → F1ZSym)
    (hFlow : f4IsClassicalTubeFlow D_t Ω_μ U_src U_tgt U_big H Φ Ψ)
    (hB : f4FamilyIsAnalytic 1 (D_t ×ˢ Ω_μ) U_big (fun x : ℂ × E => B x.1 x.2))
    (hBH : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U_big, f1Principal 1 (B t μ) q = H t μ q) :
    let Q : ℤ → E → F1ZSym → ℂ → F1ZSym := fun m μ P t =>
      f4NormalTransportZ (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) m P t
    ∀ (m : ℤ) (t0 : ℂ) (μ : E) (U_rev : Set F1PhasePt) (P : F1ZSym),
      t0 ∈ D_t → μ ∈ Ω_μ →
      IsOpen U_rev → f1IsConic U_rev → U_rev ⊆ U_src →
      (∀ q ∈ U_rev, Ψ t0 μ q ∈ U_tgt) →
      f1ZIsAnalytic m U_src P →
      f1ZEqOn U_rev
        (f4NormalTransportZ (fun s => f1ZSmul (-1) (B (t0 - s) μ))
          (f4RevPhi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) t0)
          (f4RevPsi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) t0)
          m (Q m μ P t0) t0)
        P := by
  intro Q
  have ⟨hDt, hΩ, hUsrc, hUcsrc, hUtgt, hUctgt, hUbig, hUcbig, hTgtBig, hHana, hHhom,
    hΦana, hΨana, hΦtgt, hΨbig, hΦ0, hΨ0, hΦeq, hΨeq, hΦode⟩ := hFlow
  let BW : ℂ → E → F1DropSym := fun t μ => f1NormalToWeyl (f1ToDrop 1 (B t μ))
  have hBW_ana : ∀ l : ℕ, AnalyticOnNhd ℂ
      (fun x : ℂ × E × F1PhasePt => BW x.1 x.2.1 l x.2.2.1 x.2.2.2) (D_t ×ˢ Ω_μ ×ˢ U_big) := by
    intro l
    let sw : ℂ × E × F1PhasePt →L[ℂ] (ℂ × E) × F1PhasePt :=
      ((ContinuousLinearMap.fst ℂ ℂ (E × F1PhasePt)).prod
        ((ContinuousLinearMap.fst ℂ E F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt)))).prod
        ((ContinuousLinearMap.snd ℂ E F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt)))
    have h1 := s4WeylConv_joint_analytic (-(1 / 2 : ℂ)) (hDt.1.prod hΩ) hUbig
      (P := fun x : ℂ × E => f1ToDrop 1 (B x.1 x.2)) (fun r => (hB.1.2.2.2.2 r).1) l
    exact fun x hx => (h1 (sw x) ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩).comp (sw.analyticAt x)
  have hBW_H : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U_big, BW t μ 0 q.1 q.2 = H t μ q := by
    intro t ht μ hμ q hq
    have h0 : BW t μ 0 q.1 q.2 = B t μ 1 q.1 q.2 := by
      simp [BW, f1NormalToWeyl, f1DropWeylConv, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop]
    rw [h0]; exact hBH t ht μ hμ q hq
  have hBW_hom : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ l : ℕ,
      AnalyticOnNhd ℂ (f1Piece (BW t μ) l) U_big ∧ f1IsHomog (1 - (l : ℤ)) U_big (f1Piece (BW t μ) l) := by
    intro t ht μ hμ l
    have hBpt : ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece (f1ToDrop 1 (B t μ)) r) U_big ∧
        f1IsHomog (1 - (r : ℤ)) U_big (f1Piece (f1ToDrop 1 (B t μ)) r) := fun r =>
      ⟨fun q hq => ((hB.1.2.2.2.2 r).1 ((t, μ), q) ⟨⟨ht, hμ⟩, hq⟩).comp (f := fun u : F1PhasePt => ((t, μ), u))
          (analyticAt_const.prod analyticAt_id),
       (hB.1.2.2.2.2 r).2 (t, μ) ⟨ht, hμ⟩⟩
    exact ⟨s4WeylConv_analytic (-(1 / 2 : ℂ)) (fun r => (hBpt r).1) l, s4WeylConv_homog _ hUbig hUcbig hBpt l⟩
  have hB_isAna : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, f1DropIsAnalytic 1 U_big (f1ToDrop 1 (B t μ)) := by
    intro t ht μ hμ
    refine ⟨hUbig, hUcbig, fun r => ⟨fun q hq => ((hB.1.2.2.2.2 r).1 ((t, μ), q) ⟨⟨ht, hμ⟩, hq⟩).comp
        (f := fun u : F1PhasePt => ((t, μ), u)) (analyticAt_const.prod analyticAt_id),
      (hB.1.2.2.2.2 r).2 (t, μ) ⟨ht, hμ⟩⟩, fun K hK hKU => ?_⟩
    obtain ⟨M, A, hG⟩ := hB.2 {(t, μ)} K isCompact_singleton (Set.singleton_subset_iff.mpr ⟨ht, hμ⟩) hK hKU
    exact ⟨M, A, hG.2.2 (t, μ) rfl⟩
  have hConstFam : ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U_src P → f4FamilyIsAnalytic m Ω_μ U_src (fun _ => P) := by
    intro m P hP
    refine ⟨⟨hΩ, hUsrc, hUcsrc, fun _ _ => hP.1, fun r => ?_⟩, fun S K _ _ hK hKU => ?_⟩
    · refine ⟨fun x hx => ((hP.2.2.2.1 r).1 x.2 hx.2).comp ((ContinuousLinearMap.snd ℂ E F1PhasePt).analyticAt x),
        fun _ _ => (hP.2.2.2.1 r).2⟩
    · obtain ⟨M, A, hG⟩ := hP.2.2.2.2 K hK hKU
      exact ⟨M, A, hG.1, hG.2.1, fun _ _ => hG⟩
  -- (6e-1) Reverse-evolution left inverse `Q_rev (Q P t0) t0 = P` on `U_rev`:
  have h6e1 : ∀ (m : ℤ) (t0 : ℂ) (μ : E) (U_rev : Set F1PhasePt) (P : F1ZSym),
      t0 ∈ D_t → μ ∈ Ω_μ →
      IsOpen U_rev → f1IsConic U_rev → U_rev ⊆ U_src →
      (∀ q ∈ U_rev, Ψ t0 μ q ∈ U_tgt) →
      f1ZIsAnalytic m U_src P →
      f1ZEqOn U_rev
        (f4NormalTransportZ (fun s => f1ZSmul (-1) (B (t0 - s) μ))
          (f4RevPhi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) t0)
          (f4RevPsi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) t0)
          m (Q m μ P t0) t0)
        P := by
    intro m t0 μ U_rev P ht0 hμ hUrev _ hUrev_src hUrev_tgt hP
    let B_rev : ℂ → F1DropSym := fun s => f1NormalToWeyl (f1ToDrop 1 (f1ZSmul (-1) (B (t0 - s) μ)))
    let Φ_rev : ℂ → F1PhasePt → F1PhasePt := f4RevPhi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) t0
    let Ψ_rev : ℂ → F1PhasePt → F1PhasePt := f4RevPsi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) t0
    let PW : F1DropSym := f1NormalToWeyl (f1ToDrop m P)
    let V_fwd : ℂ → F1DropSym := f4WeylInteract (fun τ => BW τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) PW
    let Qw_t0 : F1DropSym := f4WeylTransport (fun τ => BW τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) PW t0
    let V_rev : ℂ → F1DropSym := f4WeylInteract B_rev Φ_rev Ψ_rev Qw_t0
    have hPf := hConstFam m P hP
    have hPW_ana : ∀ r, AnalyticOnNhd ℂ (fun x : E × F1PhasePt => PW r x.2.1 x.2.2) (Ω_μ ×ˢ U_src) :=
      fun r => s4WeylConv_joint_analytic (-(1 / 2 : ℂ)) hΩ hUsrc (P := fun _ : E => f1ToDrop m P) (fun k => (hPf.1.2.2.2.2 k).1) r
    have hVfwd_ana : ∀ r, AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => V_fwd x.1 r x.2.1 x.2.2) (D_t ×ˢ U_src) :=
      fun r x hx => (s4WeylInteract_joint_analytic hBds hFlow (B := BW) (P := fun _ => PW) hBW_ana hPW_ana r
        (x.1, μ, x.2) ⟨hx.1, hμ, hx.2⟩).comp (f := fun y : ℂ × F1PhasePt => (y.1, μ, y.2))
        (((ContinuousLinearMap.fst ℂ ℂ F1PhasePt).analyticAt x).prod
          (analyticAt_const.prod ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).analyticAt x)))
    have hBrev_neg : ∀ s : ℂ, t0 - s ∈ D_t → ∀ l : ℕ, ∀ w ∈ U_big, B_rev s l w.1 w.2 = -BW (t0 - s) μ l w.1 w.2 := by
      intro s hs l w hw
      have hBa := (hB_isAna (t0 - s) hs μ hμ).2.2.1
      unfold B_rev BW f1NormalToWeyl f1DropWeylConv f1MultiSum
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a0 _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a1 _ => ?_
      have hsm : f1Piece (f1ToDrop 1 (f1ZSmul (-1) (B (t0 - s) μ))) a =
          fun u => (-1 : ℂ) * f1Piece (f1ToDrop 1 (B (t0 - s) μ)) a u := by ext u; simp [f1Piece, f1ToDrop, f1ZSmul]
      dsimp only
      have hsm2 : f4IterYP ![a0, a1, l - a - a0 - a1] ![a0, a1, l - a - a0 - a1] (f1Piece (f1ToDrop 1 (f1ZSmul (-1) (B (t0 - s) μ))) a) w =
          (-1 : ℂ) * f4IterYP ![a0, a1, l - a - a0 - a1] ![a0, a1, l - a - a0 - a1] (f1Piece (f1ToDrop 1 (B (t0 - s) μ)) a) w := by
        rw [hsm]; exact s4IterYP_smul _ _ (-1) hUbig (hBa a).1 w hw
      unfold f4IterYP at hsm2; rw [show (w.1, w.2) = w from rfl, hsm2]; ring
    -- Key identity: `V_rev (σ * t0) r z = V_fwd ((1 - σ) * t0) r (Φ t0 μ z)` for all `σ ∈ [0, 1]`, `z ∈ U_tgt`:
    have hRev_eq : ∀ (r : ℕ), ∀ σ : ℝ, σ ∈ Set.Icc (0 : ℝ) 1 → ∀ z ∈ U_tgt,
        V_rev ((σ : ℂ) * t0) r z.1 z.2 = V_fwd (((1 - σ : ℝ) : ℂ) * t0) r (Φ t0 μ z).1 (Φ t0 μ z).2 := by
      intro r
      induction r using Nat.strong_induction_on with
      | h r ih =>
        cases r with
        | zero => intro _ _ _ _; simp [V_rev, Qw_t0, V_fwd, f4WeylTransport, f4WeylInteract, f4WeylInteractPrefix]
        | succ r =>
          intro σ hσ z hz
          have hΦz : Φ t0 μ z ∈ U_src := (hΦtgt t0 ht0 μ hμ z hz).1
          let g : ℝ → ℂ := fun x => t0 * ∑ Δ ∈ Finset.Icc 1 (r + 1),
            f4ConjDropOp (BW ((x : ℂ) * t0) μ) (Φ ((x : ℂ) * t0) μ) (Ψ ((x : ℂ) * t0) μ) Δ
              (f1Piece (V_fwd ((x : ℂ) * t0)) (r + 1 - Δ)) (Φ t0 μ z)
          have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
            -- Rewrite `f4ConjDropOp` as `∑ j, s4StepJ` (using `hBds.2.2.1.2.2.2.1`) which is continuous on `[0, 1]`:
            have hBpt : ∀ τ ∈ D_t, ∀ μ' ∈ Ω_μ, ∀ l, AnalyticOnNhd ℂ (f1Piece (BW τ μ') l) U_big :=
              fun τ hτ μ' hμ' l => (hBW_hom τ hτ μ' hμ' l).1
            have hg_ana_fn : AnalyticOnNhd ℂ (fun τ : ℂ => t0 * ∑ Δ ∈ Finset.Icc 1 (r + 1), ∑ j ∈ Finset.range (Δ + 2),
                s4StepJ (BW τ μ) (Φ τ μ) (Ψ τ μ) Δ j (f1Piece (V_fwd τ) (r + 1 - Δ)) (Φ t0 μ z)) D_t := by
              intro τ hτ
              refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun Δ _ => Finset.analyticAt_fun_sum _ fun j _ => ?_)
              unfold s4StepJ f4MultiSum6 f1MultiSum
              refine Finset.analyticAt_fun_sum _ fun a _ => Finset.analyticAt_fun_sum _ fun a0 _ =>
                Finset.analyticAt_fun_sum _ fun a1 _ => Finset.analyticAt_fun_sum _ fun b0 _ =>
                  Finset.analyticAt_fun_sum _ fun b1 _ => ?_
              have hc := (s4ConjDiffCoeff_joint_analytic hBds hFlow hBW_ana Δ ![a0, a1, a - a0 - a1] ![b0, b1, j - a - b0 - b1]
                (τ, μ, Φ t0 μ z) ⟨hτ, hμ, hΦz⟩).comp (f := fun τ' : ℂ => (τ', μ, Φ t0 μ z))
                (analyticAt_id.prod (analyticAt_const.prod analyticAt_const))
              have hVslice : AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => V_fwd x.1 (r + 1 - Δ) x.2.1 x.2.2) (D_t ×ˢ U_src) :=
                hVfwd_ana (r + 1 - Δ)
              have hd := (s4JointIterYP_analyticOnNhd ![a0, a1, a - a0 - a1] ![b0, b1, j - a - b0 - b1] hDt.1 hUsrc hVslice (τ, Φ t0 μ z) ⟨hτ, hΦz⟩).comp
                (f := fun τ' : ℂ => (τ', Φ t0 μ z)) (analyticAt_id.prod analyticAt_const)
              exact hc.mul hd
            have hg_eq : Set.EqOn g (fun x : ℝ => t0 * ∑ Δ ∈ Finset.Icc 1 (r + 1), ∑ j ∈ Finset.range (Δ + 2),
                s4StepJ (BW ((x : ℂ) * t0) μ) (Φ ((x : ℂ) * t0) μ) (Ψ ((x : ℂ) * t0) μ) Δ j
                  (f1Piece (V_fwd ((x : ℂ) * t0)) (r + 1 - Δ)) (Φ t0 μ z)) (Set.Icc (0 : ℝ) 1) := by
              intro x hx
              have hxt : (x : ℂ) * t0 ∈ D_t := hDt.2.2 t0 ht0 x hx
              apply congrArg (fun w => t0 * w)
              refine Finset.sum_congr rfl fun Δ _ => ?_
              have hVa : AnalyticOnNhd ℂ (f1Piece (V_fwd ((x : ℂ) * t0)) (r + 1 - Δ)) U_src := fun w hw =>
                (hVfwd_ana (r + 1 - Δ) (((x : ℂ) * t0), w) ⟨hxt, hw⟩).comp
                  (f := fun v : F1PhasePt => (((x : ℂ) * t0), v)) (analyticAt_const.prod analyticAt_id)
              exact (hBds.2.2.1.2.2.2 E D_t ∅ 0 Ω_μ ∅ U_src U_tgt U_big ∅ ∅ H Φ Ψ BW 1 1 1 0 0 1 hFlow
                ⟨le_rfl, Set.empty_subset _, by simp, by simp, Set.empty_subset _, one_pos, one_pos, one_pos, le_rfl,
                  by intro u ⟨q, hq, _⟩; exact hq.elim, by intro u ⟨q, hq, _⟩; exact hq.elim,
                  by intro u ⟨q, hq, _⟩; exact hq.elim, by intro _ ht'; exact ht'.elim⟩
                hBpt ⟨le_rfl, one_pos, fun x' hx' => hx'.1.elim⟩).1 ((x : ℂ) * t0) hxt μ hμ Δ _ hVa (Φ t0 μ z) hΦz
            refine ContinuousOn.congr (fun x hx => ?_) hg_eq
            exact ((hg_ana_fn ((x : ℂ) * t0) (hDt.2.2 t0 ht0 x hx)).continuousAt.comp
              (f := fun y : ℝ => (y : ℂ) * t0)
              (Complex.continuous_ofReal.mul continuous_const).continuousAt).continuousWithinAt
          -- Expand LHS `V_rev (σ * t0) (r + 1) z` and RHS `V_fwd ((1 - σ) * t0) (r + 1) (Φ t0 μ z)`:
          have hLHS_exp : V_rev ((σ : ℂ) * t0) (r + 1) z.1 z.2 =
              PW (r + 1) (Φ t0 μ z).1 (Φ t0 μ z).2 + (∫ x in (0 : ℝ)..1, g x) -
              ∫ u in (0 : ℝ)..1, (σ : ℂ) * g (1 - u * σ) := by
            unfold V_rev f4WeylInteract
            conv_lhs => unfold f4WeylInteractPrefix
            dsimp only
            rw [ite_eq_right (by omega : ¬ (r + 1 ≤ r)), ite_eq_left rfl]
            have hQ_exp : Qw_t0 (r + 1) z.1 z.2 = PW (r + 1) (Φ t0 μ z).1 (Φ t0 μ z).2 + ∫ x in (0 : ℝ)..1, g x := by
              unfold Qw_t0 f4WeylTransport f4WeylInteract
              conv_lhs => unfold f4WeylInteractPrefix
              dsimp only
              rw [ite_eq_right (by omega : ¬ (r + 1 ≤ r)), ite_eq_left rfl]
              apply congrArg (fun w => PW (r + 1) (Φ t0 μ z).1 (Φ t0 μ z).2 + w)
              refine intervalIntegral.integral_congr fun x hx => ?_
              apply congrArg (fun w => t0 * w)
              refine Finset.sum_congr rfl fun Δ hΔ => ?_
              have hΔ1 : 1 ≤ Δ := (Finset.mem_Icc.mp hΔ).1
              have hEqf : f1Piece (f4WeylInteractPrefix (fun τ => BW τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) PW r ((x : ℂ) * t0)) (r + 1 - Δ) =
                  f1Piece (V_fwd ((x : ℂ) * t0)) (r + 1 - Δ) := by
                ext w; exact s4WeylInteractPrefix_stab _ _ _ _ r (r + 1 - Δ) (by omega) _ w.1 w.2
              rw [hEqf]
            rw [hQ_exp, add_assoc, add_sub_assoc]
            apply congrArg (fun w => PW (r + 1) (Φ t0 μ z).1 (Φ t0 μ z).2 + w)
            rw [sub_eq_add_neg, ← intervalIntegral.integral_neg]
            apply congrArg (fun w => (∫ x in (0 : ℝ)..1, g x) + w)
            refine intervalIntegral.integral_congr fun u hu => ?_
            rw [Set.uIcc_of_le zero_le_one] at hu
            have huσ : u * σ ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg hu.1 hσ.1, s4Mul_le_one hu.2 hσ.1 hσ.2⟩
            have h1uσ : 1 - u * σ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [huσ.2], by linarith [huσ.1]⟩
            have hτD : ((1 - u * σ : ℝ) : ℂ) * t0 ∈ D_t := hDt.2.2 t0 ht0 (1 - u * σ) h1uσ
            have ht_sub : t0 - (u : ℂ) * ((σ : ℂ) * t0) = ((1 - u * σ : ℝ) : ℂ) * t0 := by push_cast; ring
            have hsum_neg : ∑ Δ ∈ Finset.Icc 1 (r + 1),
                f4ConjDropOp (B_rev ((u : ℂ) * ((σ : ℂ) * t0))) (Φ_rev ((u : ℂ) * ((σ : ℂ) * t0)))
                  (Ψ_rev ((u : ℂ) * ((σ : ℂ) * t0))) Δ
                  (f1Piece (f4WeylInteractPrefix B_rev Φ_rev Ψ_rev Qw_t0 r ((u : ℂ) * ((σ : ℂ) * t0))) (r + 1 - Δ)) z =
                -(∑ Δ ∈ Finset.Icc 1 (r + 1),
                  f4ConjDropOp (BW (((1 - u * σ : ℝ) : ℂ) * t0) μ) (Φ (((1 - u * σ : ℝ) : ℂ) * t0) μ)
                    (Ψ (((1 - u * σ : ℝ) : ℂ) * t0) μ) Δ
                    (f1Piece (V_fwd (((1 - u * σ : ℝ) : ℂ) * t0)) (r + 1 - Δ)) (Φ t0 μ z)) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun Δ hΔ => ?_
              have hΔ1 : 1 ≤ Δ := (Finset.mem_Icc.mp hΔ).1
              set τ := ((1 - u * σ : ℝ) : ℂ) * t0
              set q_u := Ψ τ μ (Φ t0 μ z)
              have hΨrev_eq : Ψ_rev ((u : ℂ) * ((σ : ℂ) * t0)) z = q_u := by unfold Ψ_rev f4RevPsi; rw [ht_sub]
              have hqu_big : q_u ∈ U_big := (hΨbig τ hτD μ hμ (Φ t0 μ z) hΦz).1
              have hΦqu : Φ τ μ q_u = Φ t0 μ z := (hΨbig τ hτD μ hμ (Φ t0 μ z) hΦz).2
              -- Open neighborhood `Wu` of `q_u` in `U_big` where `Φ τ μ w ∈ U_src` and `Ψ t0 μ (Φ τ μ w) ∈ U_tgt`:
              have hΦτc : ContinuousOn (Φ τ μ) U_big := fun w hw =>
                ((hΦana (τ, μ, w) ⟨hτD, hμ, hw⟩).comp (f := fun v : F1PhasePt => (τ, μ, v))
                  (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).continuousAt.continuousWithinAt
              let W0 : Set F1PhasePt := {w ∈ U_big | Φ τ μ w ∈ U_src}
              have hW0 : IsOpen W0 := hΦτc.isOpen_inter_preimage hUbig hUsrc
              have hΨΦc : ContinuousOn (fun w => Ψ t0 μ (Φ τ μ w)) W0 := fun w hw =>
                (((hΨana (t0, μ, Φ τ μ w) ⟨ht0, hμ, hw.2⟩).comp (f := fun v : F1PhasePt => (t0, μ, v))
                  (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).continuousAt.comp
                  ((hΦana (τ, μ, w) ⟨hτD, hμ, hw.1⟩).comp (f := fun v : F1PhasePt => (τ, μ, v))
                    (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).continuousAt).continuousWithinAt
              let Wu : Set F1PhasePt := {w ∈ W0 | Ψ t0 μ (Φ τ μ w) ∈ U_tgt}
              have hWu : IsOpen Wu := hΨΦc.isOpen_inter_preimage hW0 hUtgt
              have hquWu : q_u ∈ Wu := ⟨⟨hqu_big, by rwa [hΦqu]⟩, by rw [hΦqu, (hΦtgt t0 ht0 μ hμ z hz).2]; exact hz⟩
              have hPullEq : Set.EqOn
                  (fun w => f1Piece (f4WeylInteractPrefix B_rev Φ_rev Ψ_rev Qw_t0 r ((u : ℂ) * ((σ : ℂ) * t0)))
                    (r + 1 - Δ) (Φ_rev ((u : ℂ) * ((σ : ℂ) * t0)) w))
                  (fun w => f1Piece (V_fwd τ) (r + 1 - Δ) (Φ τ μ w)) Wu := by
                intro w hw
                dsimp only
                rw [show f1Piece _ (r + 1 - Δ) _ = V_rev ((u : ℂ) * ((σ : ℂ) * t0)) (r + 1 - Δ) _ _ from
                  s4WeylInteractPrefix_stab _ _ _ _ r (r + 1 - Δ) (by omega) _ _ _]
                have hΦrev_w : Φ_rev ((u : ℂ) * ((σ : ℂ) * t0)) w = Ψ t0 μ (Φ τ μ w) := by
                  unfold Φ_rev f4RevPhi; rw [ht_sub]
                have hus : (u : ℂ) * ((σ : ℂ) * t0) = ((u * σ : ℝ) : ℂ) * t0 := by push_cast; ring
                rw [hΦrev_w, hus, ih (r + 1 - Δ) (by omega) (u * σ) huσ _ hw.2]
                rw [(hΨbig t0 ht0 μ hμ (Φ τ μ w) hw.1.2).2]; rfl
              unfold f4ConjDropOp f4WeylDropOp f4WeylDiffOp f4MultiSum6 f1MultiSum
              rw [hΨrev_eq, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l _ => ?_
              rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a0 _ => ?_
              rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a1 _ => ?_
              rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun b0 _ => ?_
              rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun b1 _ => ?_
              dsimp only; rw [s4IterYP_congr _ _ hWu hPullEq hquWu]
              have hCneg : f4WeylCommCoeff (B_rev ((u : ℂ) * ((σ : ℂ) * t0))) l
                  ![a0, a1, a - a0 - a1] ![b0, b1, Δ + 1 - l - a - b0 - b1] q_u =
                  -f4WeylCommCoeff (BW τ μ) l ![a0, a1, a - a0 - a1] ![b0, b1, Δ + 1 - l - a - b0 - b1] q_u := by
                unfold f4WeylCommCoeff; split_ifs
                · have hEqB : Set.EqOn (f1Piece (B_rev ((u : ℂ) * ((σ : ℂ) * t0))) l)
                      (fun w => (-1 : ℂ) * f1Piece (BW τ μ) l w) U_big := fun w hw => by
                    simpa [f1Piece, ht_sub] using hBrev_neg ((u : ℂ) * ((σ : ℂ) * t0)) (by rwa [ht_sub]) l w hw
                  have hd := s4IterYP_congr ![b0, b1, Δ + 1 - l - a - b0 - b1] ![a0, a1, a - a0 - a1] hUbig hEqB hqu_big
                  rw [s4IterYP_smul _ _ (-1) hUbig (hBW_hom τ hτD μ hμ l).1 q_u hqu_big] at hd
                  unfold f4IterYP at hd; rw [hd]; ring
                · simp
              rw [hCneg]; ring
            rw [hsum_neg]; simp only [g]; ring
          have hRHS_exp : V_fwd (((1 - σ : ℝ) : ℂ) * t0) (r + 1) (Φ t0 μ z).1 (Φ t0 μ z).2 =
              PW (r + 1) (Φ t0 μ z).1 (Φ t0 μ z).2 + ∫ v in (0 : ℝ)..1, ((1 - σ : ℝ) : ℂ) * g (v * (1 - σ)) := by
            unfold V_fwd f4WeylInteract
            conv_lhs => unfold f4WeylInteractPrefix
            dsimp only
            rw [ite_eq_right (by omega : ¬ (r + 1 ≤ r)), ite_eq_left rfl]
            apply congrArg (fun w => PW (r + 1) (Φ t0 μ z).1 (Φ t0 μ z).2 + w)
            refine intervalIntegral.integral_congr fun v _ => ?_
            have hv : (v : ℂ) * (((1 - σ : ℝ) : ℂ) * t0) = ((v * (1 - σ) : ℝ) : ℂ) * t0 := by push_cast; ring
            simp only [g, hv, ← mul_assoc]
            apply congrArg (fun w => ((1 - σ : ℝ) : ℂ) * t0 * w)
            refine Finset.sum_congr rfl fun Δ hΔ => ?_
            have hΔ1 : 1 ≤ Δ := (Finset.mem_Icc.mp hΔ).1
            have hEqf : f1Piece (f4WeylInteractPrefix (fun τ => BW τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) PW r
                (((v * (1 - σ) : ℝ) : ℂ) * t0)) (r + 1 - Δ) =
                f1Piece (V_fwd (((v * (1 - σ) : ℝ) : ℂ) * t0)) (r + 1 - Δ) := by
              ext w; exact s4WeylInteractPrefix_stab _ _ _ _ r (r + 1 - Δ) (by omega) _ w.1 w.2
            rw [hEqf]
          rw [hLHS_exp, hRHS_exp, add_sub_assoc, s4StarIntegral_rev_sub hg_cont hσ]
    -- Evaluate `hRev_eq` at `σ = 1` on `U_rev`:
    have hQt0_NW : ∀ r, Set.EqOn (f1Piece (f1NormalToWeyl (f1ToDrop m (Q m μ P t0))) r) (f1Piece Qw_t0 r) U_tgt := by
      intro r w hw
      have h1 : ∀ j, Set.EqOn (f1Piece (f1ToDrop m (Q m μ P t0)) j) (f1Piece (f1WeylToNormal Qw_t0) j) U_tgt :=
        fun j u _ => by
          unfold f1Piece f1ToDrop Q f4NormalTransportZ f1OfDrop f4NormalTransportDrop Qw_t0
          rw [ite_eq_left (by omega : m - (j : ℤ) ≤ m), show (m - (m - (j : ℤ))).toNat = j by omega]
      have hQw_ana : ∀ j, AnalyticOnNhd ℂ (f1Piece Qw_t0 j) U_tgt := fun j u hu =>
        ((hVfwd_ana j (t0, Φ t0 μ u) ⟨ht0, (hΦtgt t0 ht0 μ hμ u hu).1⟩).comp
          (f := fun v : F1PhasePt => (t0, v)) (analyticAt_const.prod analyticAt_id)).comp
          ((hΦana (t0, μ, u) ⟨ht0, hμ, hTgtBig hu⟩).comp (f := fun v : F1PhasePt => (t0, μ, v))
            (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)))
      exact (s4WeylConv_congr _ hUtgt h1 r hw).trans (s4NormalToWeyl_WeylToNormal hBds hUtgt hQw_ana r w hw)
    have hVrev_eq_PW : ∀ r, Set.EqOn
        (f1Piece (f4WeylTransport B_rev Φ_rev Ψ_rev (f1NormalToWeyl (f1ToDrop m (Q m μ P t0))) t0) r)
        (f1Piece PW r) U_rev := by
      intro r w hw
      have hΦrev_w : Φ_rev t0 w = Ψ t0 μ w := by
        unfold Φ_rev f4RevPhi; dsimp only; rw [sub_self]
        rw [hΦ0 μ hμ w (by rw [← hΨ0 μ hμ w (hUrev_src hw)]; exact (hΨbig 0 hDt.2.1 μ hμ w (hUrev_src hw)).1)]
      -- First prove `f4WeylInteract B_rev Φ_rev Ψ_rev (f1NormalToWeyl (f1ToDrop m (Q m μ P t0))) (σ * t0) r z = V_rev (σ * t0) r z` on `U_tgt`:
      have hLoc : ∀ k, ∀ σ : ℝ, σ ∈ Set.Icc (0 : ℝ) 1 → ∀ z ∈ U_tgt,
          f4WeylInteract B_rev Φ_rev Ψ_rev (f1NormalToWeyl (f1ToDrop m (Q m μ P t0))) ((σ : ℂ) * t0) k z.1 z.2 =
          V_rev ((σ : ℂ) * t0) k z.1 z.2 := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ihk =>
          cases k with
          | zero => intro _ _ z hz; simp only [V_rev, f4WeylInteract, f4WeylInteractPrefix]; exact hQt0_NW 0 hz
          | succ k =>
            intro σ hσ z hz
            unfold V_rev f4WeylInteract
            conv_lhs => unfold f4WeylInteractPrefix
            conv_rhs => unfold f4WeylInteractPrefix
            dsimp only
            simp only [show ¬ (k + 1 ≤ k) by omega, ↓reduceIte]
            rw [show f1NormalToWeyl (f1ToDrop m (Q m μ P t0)) (k + 1) z.1 z.2 = Qw_t0 (k + 1) z.1 z.2 from hQt0_NW (k + 1) hz]
            apply congrArg (fun x => Qw_t0 (k + 1) z.1 z.2 + x)
            refine intervalIntegral.integral_congr fun u hu => ?_
            rw [Set.uIcc_of_le zero_le_one] at hu
            have huσ : u * σ ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg hu.1 hσ.1, s4Mul_le_one hu.2 hσ.1 hσ.2⟩
            have h1uσ : 1 - u * σ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [huσ.2], by linarith [huσ.1]⟩
            have hτD : ((1 - u * σ : ℝ) : ℂ) * t0 ∈ D_t := hDt.2.2 t0 ht0 (1 - u * σ) h1uσ
            have ht_sub : t0 - (u : ℂ) * ((σ : ℂ) * t0) = ((1 - u * σ : ℝ) : ℂ) * t0 := by push_cast; ring
            apply congrArg (fun x => (σ : ℂ) * t0 * x)
            refine Finset.sum_congr rfl fun Δ hΔ => ?_
            have hΔ1 : 1 ≤ Δ := (Finset.mem_Icc.mp hΔ).1
            set τ := ((1 - u * σ : ℝ) : ℂ) * t0
            set q_u := Ψ τ μ (Φ t0 μ z)
            have hΦz : Φ t0 μ z ∈ U_src := (hΦtgt t0 ht0 μ hμ z hz).1
            have hΦτc : ContinuousOn (Φ τ μ) U_big := fun v hv =>
              ((hΦana (τ, μ, v) ⟨hτD, hμ, hv⟩).comp (f := fun v' : F1PhasePt => (τ, μ, v'))
                (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).continuousAt.continuousWithinAt
            let W0 : Set F1PhasePt := {v ∈ U_big | Φ τ μ v ∈ U_src}
            have hW0 : IsOpen W0 := hΦτc.isOpen_inter_preimage hUbig hUsrc
            have hΨΦc : ContinuousOn (fun v => Ψ t0 μ (Φ τ μ v)) W0 := fun v hv =>
              (((hΨana (t0, μ, Φ τ μ v) ⟨ht0, hμ, hv.2⟩).comp (f := fun v' : F1PhasePt => (t0, μ, v'))
                (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).continuousAt.comp
                ((hΦana (τ, μ, v) ⟨hτD, hμ, hv.1⟩).comp (f := fun v' : F1PhasePt => (τ, μ, v'))
                  (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).continuousAt).continuousWithinAt
            let Wu : Set F1PhasePt := {v ∈ W0 | Ψ t0 μ (Φ τ μ v) ∈ U_tgt}
            have hWu : IsOpen Wu := hΨΦc.isOpen_inter_preimage hW0 hUtgt
            have hquWu : Ψ_rev ((u : ℂ) * ((σ : ℂ) * t0)) z ∈ Wu := by
              have hΨeq' : Ψ_rev ((u : ℂ) * ((σ : ℂ) * t0)) z = q_u := by unfold Ψ_rev f4RevPsi; rw [ht_sub]
              rw [hΨeq']
              exact ⟨⟨(hΨbig τ hτD μ hμ _ hΦz).1, by rw [(hΨbig τ hτD μ hμ _ hΦz).2]; exact hΦz⟩,
                by rw [(hΨbig τ hτD μ hμ _ hΦz).2, (hΦtgt t0 ht0 μ hμ z hz).2]; exact hz⟩
            unfold f4ConjDropOp f4WeylDropOp f4WeylDiffOp f4MultiSum6 f1MultiSum
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
            dsimp only; congr 1
            refine s4IterYP_congr _ _ hWu (fun v hv => ?_) hquWu
            have hΦrev_v : Φ_rev ((u : ℂ) * ((σ : ℂ) * t0)) v = Ψ t0 μ (Φ τ μ v) := by
              unfold Φ_rev f4RevPhi; rw [ht_sub]
            have hus : (u : ℂ) * ((σ : ℂ) * t0) = ((u * σ : ℝ) : ℂ) * t0 := by push_cast; ring
            rw [show f1Piece _ (k + 1 - Δ) _ = f4WeylInteract _ _ _ _ ((u : ℂ) * ((σ : ℂ) * t0)) (k + 1 - Δ) _ _ from
                  s4WeylInteractPrefix_stab _ _ _ _ k (k + 1 - Δ) (by omega) _ _ _,
                show f1Piece _ (k + 1 - Δ) _ = V_rev ((u : ℂ) * ((σ : ℂ) * t0)) (k + 1 - Δ) _ _ from
                  s4WeylInteractPrefix_stab _ _ _ _ k (k + 1 - Δ) (by omega) _ _ _,
                hΦrev_v, hus]
            exact ihk (k + 1 - Δ) (by omega) (u * σ) huσ _ hv.2
      unfold f1Piece f4WeylTransport
      rw [show (w.1, w.2) = w from rfl, hΦrev_w]
      have h1 := hLoc r 1 ⟨zero_le_one, le_rfl⟩ (Ψ t0 μ w) (hUrev_tgt w hw)
      have h2 := hRev_eq r 1 ⟨zero_le_one, le_rfl⟩ (Ψ t0 μ w) (hUrev_tgt w hw)
      simp only [Complex.ofReal_one, one_mul, sub_self, Complex.ofReal_zero, zero_mul] at h1 h2
      rw [h1, h2, (hΨbig t0 ht0 μ hμ w (hUrev_src hw)).2]
      cases r with
      | zero => simp [V_fwd, f4WeylInteract, f4WeylInteractPrefix]
      | succ r => unfold V_fwd f4WeylInteract; conv_lhs => unfold f4WeylInteractPrefix; simp
    intro d q hq
    unfold f4NormalTransportZ f1OfDrop f4NormalTransportDrop
    by_cases hdm : d ≤ m
    · rw [ite_eq_left hdm]
      change f1DropWeylConv (1 / 2 : ℂ) (f4WeylTransport B_rev Φ_rev Ψ_rev (f1NormalToWeyl (f1ToDrop m (Q m μ P t0))) t0) (m - d).toNat q.1 q.2 = _
      rw [s4WeylConv_congr_pt (1 / 2 : ℂ) hUrev hVrev_eq_PW (m - d).toNat hq]
      change f1WeylToNormal (f1NormalToWeyl (f1ToDrop m P)) (m - d).toNat q.1 q.2 = _
      rw [s4WeylToNormal_NormalToWeyl hBds hUrev (fun j w hw => (hP.2.2.2.1 j).1 w (hUrev_src hw)) (m - d).toNat q hq]
      unfold f1ToDrop; congr 1; omega
    · rw [ite_eq_right hdm]
      exact (hP.1 d (by omega) q (hUrev_src hq)).symm
  exact h6e1

private theorem s4Rev_step12 (hBds : T_f_4_weyl_gevrey_bounds_v1)
    (hStar : T_holo_star_primitive) (hOsg : T_holo_osgood)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {D_t : Set ℂ} {Ω_μ : Set E} {U_src U_tgt U_big : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ}
    {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    {B : ℂ → E → F1ZSym}
    (hFlow : f4IsClassicalTubeFlow D_t Ω_μ U_src U_tgt U_big H Φ Ψ)
    (hB : f4FamilyIsAnalytic 1 (D_t ×ˢ Ω_μ) U_big (fun x : ℂ × E => B x.1 x.2))
    {m : ℤ} {t0 : ℂ} {μ : E} {U_rev : Set F1PhasePt} {P : F1ZSym}
    (ht0 : t0 ∈ D_t) (hμ : μ ∈ Ω_μ)
    (hUrev : IsOpen U_rev) (hUrev_src : U_rev ⊆ U_src)
    (hUrev_tgt : ∀ q ∈ U_rev, Ψ t0 μ q ∈ U_tgt)
    (hP : f1ZIsAnalytic m U_tgt P) :
    let BW : ℂ → E → F1DropSym := fun t μ => f1NormalToWeyl (f1ToDrop 1 (B t μ))
    let B_rev : ℂ → F1DropSym := fun s => f1NormalToWeyl (f1ToDrop 1 (f1ZSmul (-1) (B (t0 - s) μ)))
    let Φ_rev : ℂ → F1PhasePt → F1PhasePt := f4RevPhi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) t0
    let Ψ_rev : ℂ → F1PhasePt → F1PhasePt := f4RevPsi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) t0
    let PW : F1DropSym := f1NormalToWeyl (f1ToDrop m P)
    let V_rev : ℂ → F1DropSym := f4WeylInteract B_rev Φ_rev Ψ_rev PW
    let Q_rev_W : F1DropSym := f4WeylTransport B_rev Φ_rev Ψ_rev PW t0
    ∃ D_rev0 : Set ℂ, f4IsStarTimeDom D_rev0 ∧ t0 ∈ D_rev0 ∧ (∀ s ∈ D_rev0, t0 - s ∈ D_t) ∧
      (∀ s : ℂ, t0 - s ∈ D_t → ∀ l : ℕ, ∀ w ∈ U_big, B_rev s l w.1 w.2 = -BW (t0 - s) μ l w.1 w.2) ∧
      (∀ (Δ : ℕ) (γY γP : Fin 3 → ℕ),
        AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => f4ConjDiffCoeff (B_rev x.1) (Φ_rev x.1) (Ψ_rev x.1) Δ γY γP x.2)
          (D_rev0 ×ˢ U_tgt)) ∧
      (∀ (s : ℂ), s ∈ D_rev0 → ∀ (Δ : ℕ) (f : F1PhasePt → ℂ), AnalyticOnNhd ℂ f U_tgt → ∀ z ∈ U_tgt,
        f4ConjDropOp (B_rev s) (Φ_rev s) (Ψ_rev s) Δ f z =
          ∑ j ∈ Finset.range (Δ + 2), s4StepJ (B_rev s) (Φ_rev s) (Ψ_rev s) Δ j f z) ∧
      (∀ r : ℕ, AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => V_rev x.1 r x.2.1 x.2.2) (D_rev0 ×ˢ U_tgt)) ∧
      (∀ r : ℕ, Set.EqOn
        (f1Piece (f1NormalToWeyl (f1ToDrop m (f4NormalTransportZ (fun s => f1ZSmul (-1) (B (t0 - s) μ))
          Φ_rev Ψ_rev m P t0))) r)
        (f1Piece Q_rev_W r) U_rev) := by
  intro BW B_rev Φ_rev Ψ_rev PW V_rev Q_rev_W
  have ⟨hDt, hΩ, hUsrc, hUcsrc, hUtgt, hUctgt, hUbig, hUcbig, hTgtBig, hHana, hHhom,
    hΦana, hΨana, hΦtgt, hΨbig, hΦ0, hΨ0, hΦeq, hΨeq, hΦode⟩ := hFlow
  have hBW_ana : ∀ l : ℕ, AnalyticOnNhd ℂ
      (fun x : ℂ × E × F1PhasePt => BW x.1 x.2.1 l x.2.2.1 x.2.2.2) (D_t ×ˢ Ω_μ ×ˢ U_big) := by
    intro l
    let sw : ℂ × E × F1PhasePt →L[ℂ] (ℂ × E) × F1PhasePt :=
      ((ContinuousLinearMap.fst ℂ ℂ (E × F1PhasePt)).prod
        ((ContinuousLinearMap.fst ℂ E F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt)))).prod
        ((ContinuousLinearMap.snd ℂ E F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt)))
    have h1 := s4WeylConv_joint_analytic (-(1 / 2 : ℂ)) (hDt.1.prod hΩ) hUbig
      (P := fun x : ℂ × E => f1ToDrop 1 (B x.1 x.2)) (fun r => (hB.1.2.2.2.2 r).1) l
    exact fun x hx => (h1 (sw x) ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩).comp (sw.analyticAt x)
  have hB_isAna : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, f1DropIsAnalytic 1 U_big (f1ToDrop 1 (B t μ)) := by
    intro t ht μ hμ
    refine ⟨hUbig, hUcbig, fun r => ⟨fun q hq => ((hB.1.2.2.2.2 r).1 ((t, μ), q) ⟨⟨ht, hμ⟩, hq⟩).comp
        (f := fun u : F1PhasePt => ((t, μ), u)) (analyticAt_const.prod analyticAt_id),
      (hB.1.2.2.2.2 r).2 (t, μ) ⟨ht, hμ⟩⟩, fun K hK hKU => ?_⟩
    obtain ⟨M, A, hG⟩ := hB.2 {(t, μ)} K isCompact_singleton (Set.singleton_subset_iff.mpr ⟨ht, hμ⟩) hK hKU
    exact ⟨M, A, hG.2.2 (t, μ) rfl⟩
  obtain ⟨D_rev0, hDrev0, ht0_rev, hDrev_sub⟩ := s4RevTimeDom_exists hDt ht0
  have hBrev_neg : ∀ s : ℂ, t0 - s ∈ D_t → ∀ l : ℕ, ∀ w ∈ U_big, B_rev s l w.1 w.2 = -BW (t0 - s) μ l w.1 w.2 := by
    intro s hs l w hw
    have hBa := (hB_isAna (t0 - s) hs μ hμ).2.2.1
    unfold B_rev BW f1NormalToWeyl f1DropWeylConv f1MultiSum
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a0 _ => ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a1 _ => ?_
    have hsm : f1Piece (f1ToDrop 1 (f1ZSmul (-1) (B (t0 - s) μ))) a =
        fun u => (-1 : ℂ) * f1Piece (f1ToDrop 1 (B (t0 - s) μ)) a u := by ext u; simp [f1Piece, f1ToDrop, f1ZSmul]
    dsimp only
    have hsm2 : f4IterYP ![a0, a1, l - a - a0 - a1] ![a0, a1, l - a - a0 - a1] (f1Piece (f1ToDrop 1 (f1ZSmul (-1) (B (t0 - s) μ))) a) w =
        (-1 : ℂ) * f4IterYP ![a0, a1, l - a - a0 - a1] ![a0, a1, l - a - a0 - a1] (f1Piece (f1ToDrop 1 (B (t0 - s) μ)) a) w := by
      rw [hsm]; exact s4IterYP_smul _ _ (-1) hUbig (hBa a).1 w hw
    unfold f4IterYP at hsm2; rw [show (w.1, w.2) = w from rfl, hsm2]; ring
  -- Step 1: Joint analyticity of `V_rev` on `D_rev0 ×ˢ U_tgt` (using `s4StarPrimitive_analytic` on `E = Unit`):
  have hRevConjCoeff_ana : ∀ (Δ : ℕ) (γY γP : Fin 3 → ℕ),
      AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => f4ConjDiffCoeff (B_rev x.1) (Φ_rev x.1) (Ψ_rev x.1) Δ γY γP x.2)
        (D_rev0 ×ˢ U_tgt) := by
    intro Δ γY γP x hx
    have hts : t0 - x.1 ∈ D_t := hDrev_sub x.1 hx.1
    have hΦz : Φ t0 μ x.2 ∈ U_src := (hΦtgt t0 ht0 μ hμ x.2 hx.2).1
    set q0 := Ψ (t0 - x.1) μ (Φ t0 μ x.2)
    have hq0b : q0 ∈ U_big := (hΨbig (t0 - x.1) hts μ hμ _ hΦz).1
    have hΦq0 : Φ (t0 - x.1) μ q0 = Φ t0 μ x.2 := (hΨbig (t0 - x.1) hts μ hμ _ hΦz).2
    -- Open neighborhood `U_s ×ˢ U_q ⊆ D_rev0 ×ˢ U_big` of `(x.1, q0)` where `Φ (t0 - s) μ q ∈ U_src`:
    let Ω_rev_Φ : Set (ℂ × F1PhasePt) := {y : ℂ × F1PhasePt | y.1 ∈ D_rev0 ∧ y.2 ∈ U_big ∧ Φ (t0 - y.1) μ y.2 ∈ U_src}
    have hΩ_rev_open : IsOpen Ω_rev_Φ := by
      have hcont : ContinuousOn (fun y : ℂ × F1PhasePt => Φ (t0 - y.1) μ y.2) (D_rev0 ×ˢ U_big) := fun y hy =>
        ((hΦana (t0 - y.1, μ, y.2) ⟨hDrev_sub y.1 hy.1, hμ, hy.2⟩).comp
          (f := fun z : ℂ × F1PhasePt => (t0 - z.1, μ, z.2))
          ((analyticAt_const.sub ((ContinuousLinearMap.fst ℂ ℂ F1PhasePt).analyticAt y)).prod
            (analyticAt_const.prod ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).analyticAt y)))).continuousAt.continuousWithinAt
      convert hcont.isOpen_inter_preimage (hDrev0.1.prod hUbig) hUsrc using 1
      ext y; simp [Ω_rev_Φ, and_assoc]
    obtain ⟨Us, Uq, hUs_open, hUq_open, hxs, hq0Uq, hUsUq_sub⟩ :=
      isOpen_prod_iff.mp hΩ_rev_open x.1 q0 ⟨hx.1, hq0b, by rwa [hΦq0]⟩
    have hΦrev_ana : AnalyticOnNhd ℂ (fun y : ℂ × F1PhasePt => Φ_rev y.1 y.2) (Us ×ˢ Uq) := by
      intro y hy
      have hmem := hUsUq_sub hy
      have hΦy : AnalyticAt ℂ (fun z : ℂ × F1PhasePt => Φ (t0 - z.1) μ z.2) y :=
        (hΦana (t0 - y.1, μ, y.2) ⟨hDrev_sub y.1 hmem.1, hμ, hmem.2.1⟩).comp
          (f := fun z : ℂ × F1PhasePt => (t0 - z.1, μ, z.2))
          ((analyticAt_const.sub ((ContinuousLinearMap.fst ℂ ℂ F1PhasePt).analyticAt y)).prod
            (analyticAt_const.prod ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).analyticAt y)))
      have hΨ_pt : AnalyticAt ℂ (fun v : F1PhasePt => Ψ t0 μ v) (Φ (t0 - y.1) μ y.2) :=
        (hΨana (t0, μ, Φ (t0 - y.1) μ y.2) ⟨ht0, hμ, hmem.2.2⟩).comp
          (f := fun v : F1PhasePt => (t0, μ, v)) (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
      exact hΨ_pt.comp (f := fun z : ℂ × F1PhasePt => Φ (t0 - z.1) μ z.2) hΦy
    have hΨrev_ana : AnalyticAt ℂ (fun y : ℂ × F1PhasePt => Ψ_rev y.1 y.2) x := by
      have hΦ0y : AnalyticAt ℂ (fun y : ℂ × F1PhasePt => Φ t0 μ y.2) x :=
        ((hΦana (t0, μ, x.2) ⟨ht0, hμ, hTgtBig hx.2⟩).comp (f := fun v : F1PhasePt => (t0, μ, v))
          (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).comp
          ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).analyticAt x)
      exact (hΨana (t0 - x.1, μ, Φ t0 μ x.2) ⟨hts, hμ, hΦz⟩).comp
        (f := fun y : ℂ × F1PhasePt => (t0 - y.1, μ, Φ t0 μ y.2))
        ((analyticAt_const.sub ((ContinuousLinearMap.fst ℂ ℂ F1PhasePt).analyticAt x)).prod
          (analyticAt_const.prod hΦ0y))
    unfold f4ConjDiffCoeff f4MultiSum6 f1MultiSum
    refine Finset.analyticAt_fun_sum _ fun l _ => Finset.analyticAt_fun_sum _ fun a _ =>
      Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ =>
        Finset.analyticAt_fun_sum _ fun b0 _ => Finset.analyticAt_fun_sum _ fun b1 _ => ?_
    set α : Fin 3 → ℕ := ![a0, a1, a - a0 - a1]
    set β : Fin 3 → ℕ := ![b0, b1, (Δ + 1 - l) - a - b0 - b1]
    have hmap : AnalyticAt ℂ (fun y : ℂ × F1PhasePt => (y.1, Ψ_rev y.1 y.2)) x :=
      ((ContinuousLinearMap.fst ℂ ℂ F1PhasePt).analyticAt x).prod hΨrev_ana
    have hC1 : AnalyticAt ℂ (fun y : ℂ × F1PhasePt => f4WeylCommCoeff (B_rev y.1) l α β (Ψ_rev y.1 y.2)) x := by
      unfold f4WeylCommCoeff; split_ifs
      · refine analyticAt_const.mul ?_
        have hBana_s : AnalyticOnNhd ℂ (fun y : ℂ × F1PhasePt => B_rev y.1 l y.2.1 y.2.2) (D_rev0 ×ˢ U_big) := by
          intro y hy
          have hneg : AnalyticAt ℂ (fun z : ℂ × F1PhasePt => -BW (t0 - z.1) μ l z.2.1 z.2.2) y :=
            ((hBW_ana l (t0 - y.1, μ, y.2) ⟨hDrev_sub y.1 hy.1, hμ, hy.2⟩).comp
              (f := fun z : ℂ × F1PhasePt => (t0 - z.1, μ, z.2))
              ((analyticAt_const.sub ((ContinuousLinearMap.fst ℂ ℂ F1PhasePt).analyticAt y)).prod
                (analyticAt_const.prod ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).analyticAt y)))).neg
          exact hneg.congr (Filter.eventually_of_mem ((hDrev0.1.prod hUbig).mem_nhds hy)
            fun z hz => (hBrev_neg z.1 (hDrev_sub z.1 hz.1) l z.2 hz.2).symm)
        exact (s4JointIterYP_analyticOnNhd β α hDrev0.1 hUbig hBana_s (x.1, q0) ⟨hx.1, hq0b⟩).comp
          (f := fun y : ℂ × F1PhasePt => (y.1, Ψ_rev y.1 y.2)) hmap
      · exact analyticAt_const
    have hC2 : AnalyticAt ℂ (fun y : ℂ × F1PhasePt => f4CompTaylorCoeff (Φ_rev y.1) α β γY γP (Ψ_rev y.1 y.2)) x := by
      unfold f4CompTaylorCoeff
      refine analyticAt_const.mul ?_
      -- `((s, q), w) ↦ f4PhaseMonomial γY γP (f4PhaseSub (Φ_rev s w) (Φ_rev s q))` is analytic on `(Us ×ˢ Uq) ×ˢ Uq`:
      have hM_ana : AnalyticOnNhd ℂ (fun p : (ℂ × F1PhasePt) × F1PhasePt =>
          f4PhaseMonomial γY γP (f4PhaseSub (Φ_rev p.1.1 p.2) (Φ_rev p.1.1 p.1.2))) ((Us ×ˢ Uq) ×ˢ Uq) := by
        intro p hp
        have h1 : AnalyticAt ℂ (fun r : (ℂ × F1PhasePt) × F1PhasePt => Φ_rev r.1.1 r.2) p :=
          (hΦrev_ana (p.1.1, p.2) ⟨hp.1.1, hp.2⟩).comp (f := fun r : (ℂ × F1PhasePt) × F1PhasePt => (r.1.1, r.2))
            (((ContinuousLinearMap.fst ℂ ℂ F1PhasePt).comp (ContinuousLinearMap.fst ℂ (ℂ × F1PhasePt) F1PhasePt)).analyticAt p |>.prod
              ((ContinuousLinearMap.snd ℂ (ℂ × F1PhasePt) F1PhasePt).analyticAt p))
        have h2 : AnalyticAt ℂ (fun r : (ℂ × F1PhasePt) × F1PhasePt => Φ_rev r.1.1 r.1.2) p :=
          (hΦrev_ana p.1 hp.1).comp ((ContinuousLinearMap.fst ℂ (ℂ × F1PhasePt) F1PhasePt).analyticAt p)
        have hsub : AnalyticAt ℂ (fun r : (ℂ × F1PhasePt) × F1PhasePt => f4PhaseSub (Φ_rev r.1.1 r.2) (Φ_rev r.1.1 r.1.2)) p :=
          (((ContinuousLinearMap.fst ℂ F1Coord F1Coord).analyticAt _).comp h1 |>.sub
            (((ContinuousLinearMap.fst ℂ F1Coord F1Coord).analyticAt _).comp h2)).prod
          (((ContinuousLinearMap.snd ℂ F1Coord F1Coord).analyticAt _).comp h1 |>.sub
            (((ContinuousLinearMap.snd ℂ F1Coord F1Coord).analyticAt _).comp h2))
        unfold f4PhaseMonomial
        have hc1 : ∀ i : Fin 3, AnalyticAt ℂ (fun r : (ℂ × F1PhasePt) × F1PhasePt =>
            (f4PhaseSub (Φ_rev r.1.1 r.2) (Φ_rev r.1.1 r.1.2)).1 i) p := fun i =>
          (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
            (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt _).comp hsub
        have hc2 : ∀ i : Fin 3, AnalyticAt ℂ (fun r : (ℂ × F1PhasePt) × F1PhasePt =>
            (f4PhaseSub (Φ_rev r.1.1 r.2) (Φ_rev r.1.1 r.1.2)).2 i) p := fun i =>
          (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
            (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt _).comp hsub
        exact ((((((hc1 0).pow _).mul ((hc1 1).pow _)).mul ((hc1 2).pow _)).mul
          ((hc2 0).pow _)).mul ((hc2 1).pow _)).mul ((hc2 2).pow _)
      have hD := s4JointIterYP_analyticOnNhd α β (hUs_open.prod hUq_open) hUq_open hM_ana ((x.1, q0), q0) ⟨⟨hxs, hq0Uq⟩, hq0Uq⟩
      exact hD.comp (f := fun y : ℂ × F1PhasePt => ((y.1, Ψ_rev y.1 y.2), Ψ_rev y.1 y.2)) (hmap.prod hΨrev_ana)
    exact hC1.mul hC2
  have hRevConj_expand : ∀ (s : ℂ), s ∈ D_rev0 → ∀ (Δ : ℕ) (f : F1PhasePt → ℂ),
      AnalyticOnNhd ℂ f U_tgt → ∀ z ∈ U_tgt,
        f4ConjDropOp (B_rev s) (Φ_rev s) (Ψ_rev s) Δ f z =
          ∑ j ∈ Finset.range (Δ + 2), s4StepJ (B_rev s) (Φ_rev s) (Ψ_rev s) Δ j f z := by
    intro s hs Δ f hf z hz
    set τ := t0 - s
    have hτD : τ ∈ D_t := hDrev_sub s hs
    have hΦz : Φ t0 μ z ∈ U_src := (hΦtgt t0 ht0 μ hμ z hz).1
    set q_s := Ψ τ μ (Φ t0 μ z)
    have hqs_big : q_s ∈ U_big := (hΨbig τ hτD μ hμ _ hΦz).1
    have hΦqs : Φ τ μ q_s = Φ t0 μ z := (hΨbig τ hτD μ hμ _ hΦz).2
    have hΦτc : ContinuousOn (Φ τ μ) U_big := fun v hv =>
      ((hΦana (τ, μ, v) ⟨hτD, hμ, hv⟩).comp (f := fun v' : F1PhasePt => (τ, μ, v'))
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).continuousAt.continuousWithinAt
    let W0 : Set F1PhasePt := {v ∈ U_big | Φ τ μ v ∈ U_src}
    have hW0 : IsOpen W0 := hΦτc.isOpen_inter_preimage hUbig hUsrc
    have hΦrevc : ContinuousOn (Φ_rev s) W0 := fun v hv =>
      (((hΨana (t0, μ, Φ τ μ v) ⟨ht0, hμ, hv.2⟩).comp (f := fun v' : F1PhasePt => (t0, μ, v'))
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).continuousAt.comp
        ((hΦana (τ, μ, v) ⟨hτD, hμ, hv.1⟩).comp (f := fun v' : F1PhasePt => (τ, μ, v'))
          (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).continuousAt).continuousWithinAt
    let Wu : Set F1PhasePt := {v ∈ W0 | Φ_rev s v ∈ U_tgt}
    have hWu : IsOpen Wu := hΦrevc.isOpen_inter_preimage hW0 hUtgt
    have hqs_Wu : q_s ∈ Wu := ⟨⟨hqs_big, by rwa [hΦqs]⟩, by
      change Ψ t0 μ (Φ τ μ q_s) ∈ U_tgt; rw [hΦqs, (hΦtgt t0 ht0 μ hμ z hz).2]; exact hz⟩
    have hΦrev_Wu : AnalyticOnNhd ℂ (Φ_rev s) Wu := fun v hv =>
      ((hΨana (t0, μ, Φ τ μ v) ⟨ht0, hμ, hv.1.2⟩).comp (f := fun v' : F1PhasePt => (t0, μ, v'))
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).comp
        ((hΦana (τ, μ, v) ⟨hτD, hμ, hv.1.1⟩).comp (f := fun v' : F1PhasePt => (τ, μ, v'))
          (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)))
    have hΦrev_qs : Φ_rev s q_s = z := by
      change Ψ t0 μ (Φ τ μ q_s) = z; rw [hΦqs, (hΦtgt t0 ht0 μ hμ z hz).2]
    unfold f4ConjDropOp f4WeylDropOp f4WeylDiffOp s4StepJ f4ConjDiffCoeff
    have hExp : ∀ l ∈ Finset.range (Δ + 1),
        (f4MultiSum6 (Δ + 1 - l) fun α β => f4WeylCommCoeff (B_rev s) l α β q_s *
          f4IterYP α β (fun q => f (Φ_rev s q)) q_s) =
        ∑ j ∈ Finset.range (Δ + 2), f4MultiSum6 j fun γY γP =>
          (f4MultiSum6 (Δ + 1 - l) fun α β => f4WeylCommCoeff (B_rev s) l α β q_s *
            f4CompTaylorCoeff (Φ_rev s) α β γY γP q_s) *
            f4IterYP γY γP f z := by
      intro l hl
      have hlΔ : l ≤ Δ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hT : ∀ (a a0 a1 b0 b1 : ℕ), a ≤ Δ + 1 - l → a0 ≤ a → a1 ≤ a - a0 →
          b0 ≤ Δ + 1 - l - a → b1 ≤ Δ + 1 - l - a - b0 →
          f4WeylCommCoeff (B_rev s) l ![a0, a1, a - a0 - a1] ![b0, b1, Δ + 1 - l - a - b0 - b1] q_s *
            f4IterYP ![a0, a1, a - a0 - a1] ![b0, b1, Δ + 1 - l - a - b0 - b1] (fun q => f (Φ_rev s q)) q_s =
          ∑ j ∈ Finset.range (Δ + 2), f4MultiSum6 j fun γY γP =>
            (f4WeylCommCoeff (B_rev s) l ![a0, a1, a - a0 - a1] ![b0, b1, Δ + 1 - l - a - b0 - b1] q_s *
              f4CompTaylorCoeff (Φ_rev s) ![a0, a1, a - a0 - a1] ![b0, b1, Δ + 1 - l - a - b0 - b1] γY γP q_s) *
              f4IterYP γY γP f z := by
        intro a a0 a1 b0 b1 ha ha0 ha1 hb0 hb1
        set α := ![a0, a1, a - a0 - a1]
        set β := ![b0, b1, Δ + 1 - l - a - b0 - b1]
        have hlen : f4MultiLen α + f4MultiLen β = Δ + 1 - l := by
          simp only [f4MultiLen, α, β, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
        rw [hBds.2.2.1.2.1 U_tgt Wu (Φ_rev s) f hUtgt hWu hΦrev_Wu hf q_s hqs_Wu hqs_Wu.2 α β,
            hΦrev_qs, hlen, Finset.mul_sum]
        have hpad : (∑ j ∈ Finset.range (Δ + 1 - l + 1), f4WeylCommCoeff (B_rev s) l α β q_s *
              f4MultiSum6 j fun γY γP => f4CompTaylorCoeff (Φ_rev s) α β γY γP q_s * f4IterYP γY γP f z) =
            ∑ j ∈ Finset.range (Δ + 2), f4WeylCommCoeff (B_rev s) l α β q_s *
              f4MultiSum6 j fun γY γP => f4CompTaylorCoeff (Φ_rev s) α β γY γP q_s * f4IterYP γY γP f z := by
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnot => ?_
          have hjgt : Δ + 1 - l < j := by simp only [Finset.mem_range] at hnot; omega
          have hzero : f4MultiSum6 j (fun γY γP => f4CompTaylorCoeff (Φ_rev s) α β γY γP q_s * f4IterYP γY γP f z) = 0 := by
            unfold f4MultiSum6 f1MultiSum
            refine Finset.sum_eq_zero fun c hc => Finset.sum_eq_zero fun c0 hc0 =>
              Finset.sum_eq_zero fun c1 hc1 => Finset.sum_eq_zero fun d0 hd0 =>
                Finset.sum_eq_zero fun d1 hd1 => ?_
            set γY := ![c0, c1, c - c0 - c1]; set γP := ![d0, d1, j - c - d0 - d1]
            have hlt : f4MultiLen α + f4MultiLen β < f4MultiLen γY + f4MultiLen γP := by
              have := Finset.mem_range.mp hc; have := Finset.mem_range.mp hc0; have := Finset.mem_range.mp hc1
              have := Finset.mem_range.mp hd0; have := Finset.mem_range.mp hd1
              rw [hlen]; simp only [f4MultiLen, γY, γP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
            obtain ⟨ρ0, hρ0, hball0⟩ := Metric.isOpen_iff.mp hWu q_s hqs_Wu
            have hsub0 : f4PolyBall q_s (ρ0 / 2) (ρ0 / 2) ⊆ Wu := fun w ⟨hw1, hw2⟩ =>
              hball0 (Metric.mem_ball.mpr (by rw [Prod.dist_eq]; exact lt_of_le_of_lt (max_le hw1 hw2) (half_lt_self hρ0)))
            have hbd0 : ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ w ∈ f4PolyBall q_s (ρ0 / 2) (ρ0 / 2),
                ‖(Φ_rev s w).1 - (Φ_rev s q_s).1‖ ≤ M0 ∧ ‖(Φ_rev s w).2 - (Φ_rev s q_s).2‖ ≤ M0 := by
              have hcp : IsCompact (f4PolyBall q_s (ρ0 / 2) (ρ0 / 2)) :=
                (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
              have hΦrev_cont : ContinuousOn (Φ_rev s) (f4PolyBall q_s (ρ0 / 2) (ρ0 / 2)) :=
                fun w hw => (hΦrev_Wu w (hsub0 hw)).continuousAt.continuousWithinAt
              have hct : ContinuousOn (fun w => ‖Φ_rev s w - Φ_rev s q_s‖) (f4PolyBall q_s (ρ0 / 2) (ρ0 / 2)) :=
                (hΦrev_cont.sub continuousOn_const).norm
              obtain ⟨w0, _, hw0⟩ := hcp.exists_isMaxOn ⟨q_s, Metric.mem_closedBall_self (half_pos hρ0).le,
                Metric.mem_closedBall_self (half_pos hρ0).le⟩ hct
              refine ⟨‖Φ_rev s w0 - Φ_rev s q_s‖, norm_nonneg _, fun w hw => ?_⟩
              have hle : ‖Φ_rev s w - Φ_rev s q_s‖ ≤ _ := hw0 hw
              rw [Prod.norm_def] at hle
              exact ⟨le_trans (le_max_left _ _) hle, le_trans (le_max_right _ _) hle⟩
            obtain ⟨M0, hM0, hΦbd⟩ := hbd0
            have htc0 := (hBds.2.2.1.2.2.1 Wu (Φ_rev s) q_s (ρ0 / 2) M0 hWu (half_pos hρ0) hM0 hΦrev_Wu hsub0 hΦbd α β γY γP).1 hlt
            dsimp only; rw [htc0, zero_mul]
          rw [hzero, mul_zero]
        rw [hpad]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold f4MultiSum6 f1MultiSum
        simp_rw [Finset.mul_sum, mul_assoc]
      rw [s4MultiSum6_congr (Δ + 1 - l)
            (G := fun α β => ∑ j ∈ Finset.range (Δ + 2), f4MultiSum6 j fun γY γP =>
              (f4WeylCommCoeff (B_rev s) l α β q_s * f4CompTaylorCoeff (Φ_rev s) α β γY γP q_s) *
                f4IterYP γY γP f z) hT,
          s4MultiSum6_sum_comm (Δ + 1 - l) (Finset.range (Δ + 2))
            (fun α β j => f4MultiSum6 j fun γY γP =>
              (f4WeylCommCoeff (B_rev s) l α β q_s * f4CompTaylorCoeff (Φ_rev s) α β γY γP q_s) *
                f4IterYP γY γP f z)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [s4MultiSum6_comm (Δ + 1 - l) j
            (fun α β γY γP =>
              (f4WeylCommCoeff (B_rev s) l α β q_s * f4CompTaylorCoeff (Φ_rev s) α β γY γP q_s) *
                f4IterYP γY γP f z)]
      exact s4MultiSum6_congr j fun _ _ _ _ _ _ _ _ _ _ => s4MultiSum6_mul_right (Δ + 1 - l) _ _
    refine (Finset.sum_congr rfl hExp).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← s4MultiSum6_sum_comm j (Finset.range (Δ + 1)) _]
    exact s4MultiSum6_congr j fun _ _ _ _ _ _ _ _ _ _ => (Finset.sum_mul _ _ _).symm
  have hVrev_ana : ∀ r : ℕ, AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => V_rev x.1 r x.2.1 x.2.2) (D_rev0 ×ˢ U_tgt) := by
    have hPW_tgt : ∀ r, AnalyticOnNhd ℂ (f1Piece PW r) U_tgt := fun r =>
      s4WeylConv_analytic (-(1 / 2 : ℂ)) (fun k => (hP.2.2.2.1 k).1) r
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      cases r with
      | zero =>
        intro x hx
        have h1 := (hPW_tgt 0 x.2 hx.2).comp ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).analyticAt x)
        exact h1.congr (Filter.eventually_of_mem ((hDrev0.1.prod hUtgt).mem_nhds hx) fun y _ => by
          simp [V_rev, f4WeylInteract, f4WeylInteractPrefix, f1Piece])
      | succ r =>
        let F : ℂ × Unit × F1PhasePt → ℂ := fun p =>
          ∑ Δ ∈ Finset.Icc 1 (r + 1), ∑ j ∈ Finset.range (Δ + 2),
            s4StepJ (B_rev p.1) (Φ_rev p.1) (Ψ_rev p.1) Δ j (f1Piece (V_rev p.1) (r + 1 - Δ)) p.2.2
        have hF_ana : AnalyticOnNhd ℂ F (D_rev0 ×ˢ (Set.univ : Set Unit) ×ˢ U_tgt) := by
          intro p hp
          refine Finset.analyticAt_fun_sum _ fun Δ hΔ => Finset.analyticAt_fun_sum _ fun j _ => ?_
          have hΔ1 : 1 ≤ Δ := (Finset.mem_Icc.mp hΔ).1
          unfold s4StepJ f4MultiSum6 f1MultiSum
          refine Finset.analyticAt_fun_sum _ fun a _ => Finset.analyticAt_fun_sum _ fun a0 _ =>
            Finset.analyticAt_fun_sum _ fun a1 _ => Finset.analyticAt_fun_sum _ fun b0 _ =>
              Finset.analyticAt_fun_sum _ fun b1 _ => ?_
          have hproj : AnalyticAt ℂ (fun q : ℂ × Unit × F1PhasePt => (q.1, q.2.2)) p :=
            ((ContinuousLinearMap.fst ℂ ℂ (Unit × F1PhasePt)).analyticAt p).prod
              (((ContinuousLinearMap.snd ℂ Unit F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (Unit × F1PhasePt))).analyticAt p)
          have hc := (hRevConjCoeff_ana Δ ![a0, a1, a - a0 - a1] ![b0, b1, j - a - b0 - b1]
            (p.1, p.2.2) ⟨hp.1, hp.2.2⟩).comp (f := fun q : ℂ × Unit × F1PhasePt => (q.1, q.2.2)) hproj
          have hd := (s4JointIterYP_analyticOnNhd ![a0, a1, a - a0 - a1] ![b0, b1, j - a - b0 - b1]
            hDrev0.1 hUtgt (ih (r + 1 - Δ) (by omega)) (p.1, p.2.2) ⟨hp.1, hp.2.2⟩).comp
            (f := fun q : ℂ × Unit × F1PhasePt => (q.1, q.2.2)) hproj
          exact hc.mul hd
        have hPrim := (s4StarPrimitive_analytic hStar hOsg hDrev0 isOpen_univ hUtgt hF_ana).1
        intro x hx
        have h1 : AnalyticAt ℂ (fun y : ℂ × F1PhasePt =>
            PW (r + 1) y.2.1 y.2.2 + ∫ s in (0 : ℝ)..1, y.1 * F ((s : ℂ) * y.1, (), y.2)) x :=
          ((hPW_tgt (r + 1) x.2 hx.2).comp ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).analyticAt x)).add
            ((hPrim (x.1, (), x.2) ⟨hx.1, trivial, hx.2⟩).comp
              (f := fun y : ℂ × F1PhasePt => (y.1, (), y.2))
              (((ContinuousLinearMap.fst ℂ ℂ F1PhasePt).analyticAt x).prod
                (analyticAt_const.prod ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).analyticAt x))))
        refine h1.congr (Filter.eventually_of_mem ((hDrev0.1.prod hUtgt).mem_nhds hx) fun y hy => ?_)
        symm
        unfold V_rev f4WeylInteract
        conv_lhs => unfold f4WeylInteractPrefix
        dsimp only
        rw [ite_eq_right (by omega : ¬ (r + 1 ≤ r)), ite_eq_left rfl]
        apply congrArg (fun w => PW (r + 1) y.2.1 y.2.2 + w)
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le zero_le_one] at hs
        have hsy : (s : ℂ) * y.1 ∈ D_rev0 := hDrev0.2.2 y.1 hy.1 s hs
        apply congrArg (fun w => y.1 * w)
        refine Finset.sum_congr rfl fun Δ hΔ => ?_
        have hΔ1 : 1 ≤ Δ := (Finset.mem_Icc.mp hΔ).1
        have hEqf : f1Piece (f4WeylInteractPrefix B_rev Φ_rev Ψ_rev PW r ((s : ℂ) * y.1)) (r + 1 - Δ) =
            f1Piece (V_rev ((s : ℂ) * y.1)) (r + 1 - Δ) := by
          ext w; exact s4WeylInteractPrefix_stab _ _ _ _ r (r + 1 - Δ) (by omega) _ w.1 w.2
        rw [hEqf]
        have hVf_tgt : AnalyticOnNhd ℂ (f1Piece (V_rev ((s : ℂ) * y.1)) (r + 1 - Δ)) U_tgt := fun v hv =>
          (ih (r + 1 - Δ) (by omega) ((s : ℂ) * y.1, v) ⟨hsy, hv⟩).comp (f := fun v' : F1PhasePt => ((s : ℂ) * y.1, v'))
            (analyticAt_const.prod analyticAt_id)
        exact hRevConj_expand ((s : ℂ) * y.1) hsy Δ _ hVf_tgt y.2 hy.2
  -- Step 2: `Q_rev_W` is analytic on `U_rev`, so `f1NormalToWeyl (f1ToDrop m (Q_rev m P t0)) = Q_rev_W` on `U_rev`:
  have hQrevW_ana : ∀ r, AnalyticOnNhd ℂ (f1Piece Q_rev_W r) U_rev := by
    intro r w hw
    have hΦrev_eq : ∀ u ∈ U_rev, Φ_rev t0 u = Ψ t0 μ u := fun u hu => by
      unfold Φ_rev f4RevPhi; dsimp only; rw [sub_self]
      rw [hΦ0 μ hμ u (by rw [← hΨ0 μ hμ u (hUrev_src hu)]; exact (hΨbig 0 hDt.2.1 μ hμ u (hUrev_src hu)).1)]
    have hana : AnalyticAt ℂ (fun u => V_rev t0 r (Ψ t0 μ u).1 (Ψ t0 μ u).2) w :=
      ((hVrev_ana r (t0, Ψ t0 μ w) ⟨ht0_rev, hUrev_tgt w hw⟩).comp (f := fun v : F1PhasePt => (t0, v))
        (analyticAt_const.prod analyticAt_id)).comp
        ((hΨana (t0, μ, w) ⟨ht0, hμ, hUrev_src hw⟩).comp (f := fun v : F1PhasePt => (t0, μ, v))
          (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)))
    exact hana.congr (Filter.eventually_of_mem (hUrev.mem_nhds hw) fun u hu => by
      unfold f1Piece Q_rev_W f4WeylTransport; dsimp only; rw [show (u.1, u.2) = u from rfl, hΦrev_eq u hu])
  have hQrev_NW : ∀ r, Set.EqOn
      (f1Piece (f1NormalToWeyl (f1ToDrop m (f4NormalTransportZ (fun s => f1ZSmul (-1) (B (t0 - s) μ))
        Φ_rev Ψ_rev m P t0))) r)
      (f1Piece Q_rev_W r) U_rev := by
    intro r w hw
    have h1 : ∀ j, Set.EqOn
        (f1Piece (f1ToDrop m (f4NormalTransportZ (fun s => f1ZSmul (-1) (B (t0 - s) μ)) Φ_rev Ψ_rev m P t0)) j)
        (f1Piece (f1WeylToNormal Q_rev_W) j) U_rev := fun j u _ => by
      unfold f1Piece f1ToDrop f4NormalTransportZ f1OfDrop f4NormalTransportDrop Q_rev_W
      rw [ite_eq_left (by omega : m - (j : ℤ) ≤ m), show (m - (m - (j : ℤ))).toNat = j by omega]
    exact (s4WeylConv_congr _ hUrev h1 r hw).trans (s4NormalToWeyl_WeylToNormal hBds hUrev hQrevW_ana r w hw)
  exact ⟨D_rev0, hDrev0, ht0_rev, hDrev_sub, hBrev_neg, hRevConjCoeff_ana, hRevConj_expand, hVrev_ana, hQrev_NW⟩

private theorem s4Clause6_e2 (hBds : T_f_4_weyl_gevrey_bounds_v1)
    (hStar : T_holo_star_primitive) (hOsg : T_holo_osgood)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (D_t : Set ℂ) (Ω_μ : Set E) (U_src U_tgt U_big : Set F1PhasePt)
    (H : ℂ → E → F1PhasePt → ℂ)
    (Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt)
    (B : ℂ → E → F1ZSym)
    (hFlow : f4IsClassicalTubeFlow D_t Ω_μ U_src U_tgt U_big H Φ Ψ)
    (hB : f4FamilyIsAnalytic 1 (D_t ×ˢ Ω_μ) U_big (fun x : ℂ × E => B x.1 x.2))
    (hBH : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U_big, f1Principal 1 (B t μ) q = H t μ q) :
    let Q : ℤ → E → F1ZSym → ℂ → F1ZSym := fun m μ P t =>
      f4NormalTransportZ (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) m P t
    ∀ (m : ℤ) (t0 : ℂ) (μ : E) (U_rev U_inv : Set F1PhasePt) (P : F1ZSym),
      t0 ∈ D_t → μ ∈ Ω_μ →
      IsOpen U_rev → f1IsConic U_rev → U_rev ⊆ U_src →
      IsOpen U_inv → f1IsConic U_inv → U_inv ⊆ U_tgt →
      (∀ q ∈ U_rev, Ψ t0 μ q ∈ U_tgt) →
      (∀ q ∈ U_inv, Φ t0 μ q ∈ U_rev) →
      f1ZIsAnalytic m U_tgt P →
      f1ZEqOn U_inv
        (Q m μ
          (f4NormalTransportZ (fun s => f1ZSmul (-1) (B (t0 - s) μ))
            (f4RevPhi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) t0)
            (f4RevPsi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) t0)
            m P t0)
          t0)
        P := by
  intro Q
  have ⟨hDt, hΩ, hUsrc, hUcsrc, hUtgt, hUctgt, hUbig, hUcbig, hTgtBig, hHana, hHhom,
    hΦana, hΨana, hΦtgt, hΨbig, hΦ0, hΨ0, hΦeq, hΨeq, hΦode⟩ := hFlow
  let BW : ℂ → E → F1DropSym := fun t μ => f1NormalToWeyl (f1ToDrop 1 (B t μ))
  have hBW_ana : ∀ l : ℕ, AnalyticOnNhd ℂ
      (fun x : ℂ × E × F1PhasePt => BW x.1 x.2.1 l x.2.2.1 x.2.2.2) (D_t ×ˢ Ω_μ ×ˢ U_big) := by
    intro l
    let sw : ℂ × E × F1PhasePt →L[ℂ] (ℂ × E) × F1PhasePt :=
      ((ContinuousLinearMap.fst ℂ ℂ (E × F1PhasePt)).prod
        ((ContinuousLinearMap.fst ℂ E F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt)))).prod
        ((ContinuousLinearMap.snd ℂ E F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (E × F1PhasePt)))
    have h1 := s4WeylConv_joint_analytic (-(1 / 2 : ℂ)) (hDt.1.prod hΩ) hUbig
      (P := fun x : ℂ × E => f1ToDrop 1 (B x.1 x.2)) (fun r => (hB.1.2.2.2.2 r).1) l
    exact fun x hx => (h1 (sw x) ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩).comp (sw.analyticAt x)
  have hBW_H : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U_big, BW t μ 0 q.1 q.2 = H t μ q := by
    intro t ht μ hμ q hq
    have h0 : BW t μ 0 q.1 q.2 = B t μ 1 q.1 q.2 := by
      simp [BW, f1NormalToWeyl, f1DropWeylConv, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop]
    rw [h0]; exact hBH t ht μ hμ q hq
  have hBW_hom : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ l : ℕ,
      AnalyticOnNhd ℂ (f1Piece (BW t μ) l) U_big ∧ f1IsHomog (1 - (l : ℤ)) U_big (f1Piece (BW t μ) l) := by
    intro t ht μ hμ l
    have hBpt : ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece (f1ToDrop 1 (B t μ)) r) U_big ∧
        f1IsHomog (1 - (r : ℤ)) U_big (f1Piece (f1ToDrop 1 (B t μ)) r) := fun r =>
      ⟨fun q hq => ((hB.1.2.2.2.2 r).1 ((t, μ), q) ⟨⟨ht, hμ⟩, hq⟩).comp (f := fun u : F1PhasePt => ((t, μ), u))
          (analyticAt_const.prod analyticAt_id),
       (hB.1.2.2.2.2 r).2 (t, μ) ⟨ht, hμ⟩⟩
    exact ⟨s4WeylConv_analytic (-(1 / 2 : ℂ)) (fun r => (hBpt r).1) l, s4WeylConv_homog _ hUbig hUcbig hBpt l⟩
  have hB_isAna : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, f1DropIsAnalytic 1 U_big (f1ToDrop 1 (B t μ)) := by
    intro t ht μ hμ
    refine ⟨hUbig, hUcbig, fun r => ⟨fun q hq => ((hB.1.2.2.2.2 r).1 ((t, μ), q) ⟨⟨ht, hμ⟩, hq⟩).comp
        (f := fun u : F1PhasePt => ((t, μ), u)) (analyticAt_const.prod analyticAt_id),
      (hB.1.2.2.2.2 r).2 (t, μ) ⟨ht, hμ⟩⟩, fun K hK hKU => ?_⟩
    obtain ⟨M, A, hG⟩ := hB.2 {(t, μ)} K isCompact_singleton (Set.singleton_subset_iff.mpr ⟨ht, hμ⟩) hK hKU
    exact ⟨M, A, hG.2.2 (t, μ) rfl⟩
  have hConstFam : ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U_src P → f4FamilyIsAnalytic m Ω_μ U_src (fun _ => P) := by
    intro m P hP
    refine ⟨⟨hΩ, hUsrc, hUcsrc, fun _ _ => hP.1, fun r => ?_⟩, fun S K _ _ hK hKU => ?_⟩
    · refine ⟨fun x hx => ((hP.2.2.2.1 r).1 x.2 hx.2).comp ((ContinuousLinearMap.snd ℂ E F1PhasePt).analyticAt x),
        fun _ _ => (hP.2.2.2.1 r).2⟩
    · obtain ⟨M, A, hG⟩ := hP.2.2.2.2 K hK hKU
      exact ⟨M, A, hG.1, hG.2.1, fun _ _ => hG⟩
  -- (6e-2) Reverse-evolution right inverse `Q (Q_rev P t0) t0 = P` on `U_inv`:
  have h6e2 : ∀ (m : ℤ) (t0 : ℂ) (μ : E) (U_rev U_inv : Set F1PhasePt) (P : F1ZSym),
      t0 ∈ D_t → μ ∈ Ω_μ →
      IsOpen U_rev → f1IsConic U_rev → U_rev ⊆ U_src →
      IsOpen U_inv → f1IsConic U_inv → U_inv ⊆ U_tgt →
      (∀ q ∈ U_rev, Ψ t0 μ q ∈ U_tgt) →
      (∀ q ∈ U_inv, Φ t0 μ q ∈ U_rev) →
      f1ZIsAnalytic m U_tgt P →
      f1ZEqOn U_inv
        (Q m μ
          (f4NormalTransportZ (fun s => f1ZSmul (-1) (B (t0 - s) μ))
            (f4RevPhi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) t0)
            (f4RevPsi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) t0)
            m P t0)
          t0)
        P := by
    intro m t0 μ U_rev U_inv P ht0 hμ hUrev _ hUrev_src hUinv _ hUinv_tgt hUrev_tgt hUinv_rev hP
    let B_rev : ℂ → F1DropSym := fun s => f1NormalToWeyl (f1ToDrop 1 (f1ZSmul (-1) (B (t0 - s) μ)))
    let Φ_rev : ℂ → F1PhasePt → F1PhasePt := f4RevPhi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) t0
    let Ψ_rev : ℂ → F1PhasePt → F1PhasePt := f4RevPsi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) t0
    let PW : F1DropSym := f1NormalToWeyl (f1ToDrop m P)
    let V_rev : ℂ → F1DropSym := f4WeylInteract B_rev Φ_rev Ψ_rev PW
    let Q_rev_W : F1DropSym := f4WeylTransport B_rev Φ_rev Ψ_rev PW t0
    let V_fwd : ℂ → F1DropSym := f4WeylInteract (fun τ => BW τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) Q_rev_W
    obtain ⟨D_rev0, hDrev0, ht0_rev, hDrev_sub, hBrev_neg, hRevConjCoeff_ana, hRevConj_expand, hVrev_ana, hQrev_NW⟩ :=
      s4Rev_step12 hBds hStar hOsg hFlow hB ht0 hμ hUrev hUrev_src hUrev_tgt hP
    -- Step 3: Key identity `V_fwd (σ * t0) r z = V_rev ((1 - σ) * t0) r (Ψ t0 μ z)` for all `σ ∈ [0, 1]`, `z ∈ U_rev`:
    have hFwd_eq : ∀ (r : ℕ), ∀ σ : ℝ, σ ∈ Set.Icc (0 : ℝ) 1 → ∀ z ∈ U_rev,
        V_fwd ((σ : ℂ) * t0) r z.1 z.2 = V_rev (((1 - σ : ℝ) : ℂ) * t0) r (Ψ t0 μ z).1 (Ψ t0 μ z).2 := by
      intro r
      induction r using Nat.strong_induction_on with
      | h r ih =>
        cases r with
        | zero =>
          intro _ _ z hz
          have hΦrev_z : Φ_rev t0 z = Ψ t0 μ z := by
            unfold Φ_rev f4RevPhi; dsimp only; rw [sub_self]
            rw [hΦ0 μ hμ z (by rw [← hΨ0 μ hμ z (hUrev_src hz)]; exact (hΨbig 0 hDt.2.1 μ hμ z (hUrev_src hz)).1)]
          simp [V_fwd, Q_rev_W, V_rev, f4WeylTransport, f4WeylInteract, f4WeylInteractPrefix, hΦrev_z]
        | succ r =>
          intro σ hσ z hz
          have hΨz : Ψ t0 μ z ∈ U_tgt := hUrev_tgt z hz
          let g : ℝ → ℂ := fun x => t0 * ∑ Δ ∈ Finset.Icc 1 (r + 1),
            f4ConjDropOp (B_rev ((x : ℂ) * t0)) (Φ_rev ((x : ℂ) * t0)) (Ψ_rev ((x : ℂ) * t0)) Δ
              (f1Piece (V_rev ((x : ℂ) * t0)) (r + 1 - Δ)) (Ψ t0 μ z)
          have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
            have hg_ana : AnalyticOnNhd ℂ (fun s : ℂ => t0 * ∑ Δ ∈ Finset.Icc 1 (r + 1), ∑ j ∈ Finset.range (Δ + 2),
                s4StepJ (B_rev s) (Φ_rev s) (Ψ_rev s) Δ j (f1Piece (V_rev s) (r + 1 - Δ)) (Ψ t0 μ z)) D_rev0 := by
              intro s hs
              refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun Δ _ => Finset.analyticAt_fun_sum _ fun j _ => ?_)
              unfold s4StepJ f4MultiSum6 f1MultiSum
              refine Finset.analyticAt_fun_sum _ fun a _ => Finset.analyticAt_fun_sum _ fun a0 _ =>
                Finset.analyticAt_fun_sum _ fun a1 _ => Finset.analyticAt_fun_sum _ fun b0 _ =>
                  Finset.analyticAt_fun_sum _ fun b1 _ => ?_
              have hc := (hRevConjCoeff_ana Δ ![a0, a1, a - a0 - a1] ![b0, b1, j - a - b0 - b1]
                (s, Ψ t0 μ z) ⟨hs, hΨz⟩).comp (f := fun s' : ℂ => (s', Ψ t0 μ z)) (analyticAt_id.prod analyticAt_const)
              have hd := (s4JointIterYP_analyticOnNhd ![a0, a1, a - a0 - a1] ![b0, b1, j - a - b0 - b1]
                hDrev0.1 hUtgt (hVrev_ana (r + 1 - Δ)) (s, Ψ t0 μ z) ⟨hs, hΨz⟩).comp
                (f := fun s' : ℂ => (s', Ψ t0 μ z)) (analyticAt_id.prod analyticAt_const)
              exact hc.mul hd
            refine ContinuousOn.congr (fun x hx => ((hg_ana ((x : ℂ) * t0) (hDrev0.2.2 t0 ht0_rev x hx)).continuousAt.comp
              (f := fun y : ℝ => (y : ℂ) * t0)
              (Complex.continuous_ofReal.mul continuous_const).continuousAt).continuousWithinAt) (fun x hx => ?_)
            have hxs : (x : ℂ) * t0 ∈ D_rev0 := hDrev0.2.2 t0 ht0_rev x hx
            apply congrArg (fun w => t0 * w)
            refine Finset.sum_congr rfl fun Δ _ => ?_
            have hVf_tgt : AnalyticOnNhd ℂ (f1Piece (V_rev ((x : ℂ) * t0)) (r + 1 - Δ)) U_tgt := fun v hv =>
              (hVrev_ana (r + 1 - Δ) ((x : ℂ) * t0, v) ⟨hxs, hv⟩).comp (f := fun v' : F1PhasePt => ((x : ℂ) * t0, v'))
                (analyticAt_const.prod analyticAt_id)
            exact hRevConj_expand ((x : ℂ) * t0) hxs Δ _ hVf_tgt (Ψ t0 μ z) hΨz
          -- Now apply `s4StarIntegral_rev_sub hg_cont hσ` identically to `h6e1`:
          have hLHS_exp : V_fwd ((σ : ℂ) * t0) (r + 1) z.1 z.2 =
              PW (r + 1) (Ψ t0 μ z).1 (Ψ t0 μ z).2 + (∫ x in (0 : ℝ)..1, g x) -
              ∫ u in (0 : ℝ)..1, (σ : ℂ) * g (1 - u * σ) := by
            unfold V_fwd f4WeylInteract
            conv_lhs => unfold f4WeylInteractPrefix
            dsimp only
            rw [ite_eq_right (by omega : ¬ (r + 1 ≤ r)), ite_eq_left rfl]
            have hQ_exp : Q_rev_W (r + 1) z.1 z.2 = PW (r + 1) (Ψ t0 μ z).1 (Ψ t0 μ z).2 + ∫ x in (0 : ℝ)..1, g x := by
              have hΦrev_z : Φ_rev t0 z = Ψ t0 μ z := by
                unfold Φ_rev f4RevPhi; dsimp only; rw [sub_self]
                rw [hΦ0 μ hμ z (by rw [← hΨ0 μ hμ z (hUrev_src hz)]; exact (hΨbig 0 hDt.2.1 μ hμ z (hUrev_src hz)).1)]
              unfold Q_rev_W f4WeylTransport f4WeylInteract
              rw [show (z.1, z.2) = z from rfl, hΦrev_z]
              conv_lhs => unfold f4WeylInteractPrefix
              dsimp only
              rw [ite_eq_right (by omega : ¬ (r + 1 ≤ r)), ite_eq_left rfl]
              apply congrArg (fun w => PW (r + 1) (Ψ t0 μ z).1 (Ψ t0 μ z).2 + w)
              refine intervalIntegral.integral_congr fun x _ => ?_
              apply congrArg (fun w => t0 * w)
              refine Finset.sum_congr rfl fun Δ hΔ => ?_
              have hΔ1 : 1 ≤ Δ := (Finset.mem_Icc.mp hΔ).1
              have hEqf : f1Piece (f4WeylInteractPrefix B_rev Φ_rev Ψ_rev PW r ((x : ℂ) * t0)) (r + 1 - Δ) =
                  f1Piece (V_rev ((x : ℂ) * t0)) (r + 1 - Δ) := by
                ext w; exact s4WeylInteractPrefix_stab _ _ _ _ r (r + 1 - Δ) (by omega) _ w.1 w.2
              rw [hEqf]
            rw [hQ_exp, add_assoc, add_sub_assoc]
            apply congrArg (fun w => PW (r + 1) (Ψ t0 μ z).1 (Ψ t0 μ z).2 + w)
            rw [sub_eq_add_neg, ← intervalIntegral.integral_neg]
            apply congrArg (fun w => (∫ x in (0 : ℝ)..1, g x) + w)
            refine intervalIntegral.integral_congr fun u hu => ?_
            rw [Set.uIcc_of_le zero_le_one] at hu
            have huσ : u * σ ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg hu.1 hσ.1, s4Mul_le_one hu.2 hσ.1 hσ.2⟩
            have h1uσ : 1 - u * σ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [huσ.2], by linarith [huσ.1]⟩
            have hτD : ((u * σ : ℝ) : ℂ) * t0 ∈ D_t := hDt.2.2 t0 ht0 (u * σ) huσ
            have ht_sub : t0 - ((1 - u * σ : ℝ) : ℂ) * t0 = ((u * σ : ℝ) : ℂ) * t0 := by push_cast; ring
            have hus : (u : ℂ) * ((σ : ℂ) * t0) = ((u * σ : ℝ) : ℂ) * t0 := by push_cast; ring
            rw [hus]
            have hsum_neg : ∑ Δ ∈ Finset.Icc 1 (r + 1),
                f4ConjDropOp (BW (((u * σ : ℝ) : ℂ) * t0) μ) (Φ (((u * σ : ℝ) : ℂ) * t0) μ)
                  (Ψ (((u * σ : ℝ) : ℂ) * t0) μ) Δ
                  (f1Piece (f4WeylInteractPrefix (fun τ => BW τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) Q_rev_W r
                    (((u * σ : ℝ) : ℂ) * t0)) (r + 1 - Δ)) z =
                -(∑ Δ ∈ Finset.Icc 1 (r + 1),
                  f4ConjDropOp (B_rev (((1 - u * σ : ℝ) : ℂ) * t0)) (Φ_rev (((1 - u * σ : ℝ) : ℂ) * t0))
                    (Ψ_rev (((1 - u * σ : ℝ) : ℂ) * t0)) Δ
                    (f1Piece (V_rev (((1 - u * σ : ℝ) : ℂ) * t0)) (r + 1 - Δ)) (Ψ t0 μ z)) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun Δ hΔ => ?_
              have hΔ1 : 1 ≤ Δ := (Finset.mem_Icc.mp hΔ).1
              set τ := ((u * σ : ℝ) : ℂ) * t0
              set q_u := Ψ τ μ z
              have hΨrev_eq : Ψ_rev (((1 - u * σ : ℝ) : ℂ) * t0) (Ψ t0 μ z) = q_u := by
                unfold Ψ_rev f4RevPsi; dsimp only; rw [ht_sub, (hΨbig t0 ht0 μ hμ z (hUrev_src hz)).2]
              have hqu_big : q_u ∈ U_big := (hΨbig τ hτD μ hμ z (hUrev_src hz)).1
              have hΦqu : Φ τ μ q_u = z := (hΨbig τ hτD μ hμ z (hUrev_src hz)).2
              have hΦτc : ContinuousOn (Φ τ μ) U_big := fun v hv =>
                ((hΦana (τ, μ, v) ⟨hτD, hμ, hv⟩).comp (f := fun v' : F1PhasePt => (τ, μ, v'))
                  (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).continuousAt.continuousWithinAt
              let Wu : Set F1PhasePt := {v ∈ U_big | Φ τ μ v ∈ U_rev}
              have hWu : IsOpen Wu := hΦτc.isOpen_inter_preimage hUbig hUrev
              have hquWu : q_u ∈ Wu := ⟨hqu_big, by rwa [hΦqu]⟩
              have hPullEq : Set.EqOn
                  (fun v => f1Piece (f4WeylInteractPrefix (fun τ' => BW τ' μ) (fun τ' => Φ τ' μ) (fun τ' => Ψ τ' μ)
                    Q_rev_W r τ) (r + 1 - Δ) (Φ τ μ v))
                  (fun v => f1Piece (V_rev (((1 - u * σ : ℝ) : ℂ) * t0)) (r + 1 - Δ)
                    (Φ_rev (((1 - u * σ : ℝ) : ℂ) * t0) v)) Wu := by
                intro v hv
                dsimp only
                have hΦrev_v : Φ_rev (((1 - u * σ : ℝ) : ℂ) * t0) v = Ψ t0 μ (Φ τ μ v) := by
                  unfold Φ_rev f4RevPhi; dsimp only; rw [ht_sub]
                rw [show f1Piece _ (r + 1 - Δ) _ = V_fwd τ (r + 1 - Δ) _ _ from
                      s4WeylInteractPrefix_stab _ _ _ _ r (r + 1 - Δ) (by omega) _ _ _,
                    hΦrev_v]
                exact ih (r + 1 - Δ) (by omega) (u * σ) huσ (Φ τ μ v) hv.2
              unfold f4ConjDropOp f4WeylDropOp f4WeylDiffOp f4MultiSum6 f1MultiSum
              rw [hΨrev_eq, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l _ => ?_
              rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a0 _ => ?_
              rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a1 _ => ?_
              rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun b0 _ => ?_
              rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun b1 _ => ?_
              dsimp only; rw [s4IterYP_congr _ _ hWu hPullEq hquWu]
              have hCneg : f4WeylCommCoeff (BW τ μ) l ![a0, a1, a - a0 - a1] ![b0, b1, Δ + 1 - l - a - b0 - b1] q_u =
                  -f4WeylCommCoeff (B_rev (((1 - u * σ : ℝ) : ℂ) * t0)) l
                    ![a0, a1, a - a0 - a1] ![b0, b1, Δ + 1 - l - a - b0 - b1] q_u := by
                unfold f4WeylCommCoeff; split_ifs
                · have hEqB : Set.EqOn (f1Piece (B_rev (((1 - u * σ : ℝ) : ℂ) * t0)) l)
                      (fun v => (-1 : ℂ) * f1Piece (BW τ μ) l v) U_big := fun v hv => by
                    have h1 := hBrev_neg (((1 - u * σ : ℝ) : ℂ) * t0) (by rw [ht_sub]; exact hτD) l v hv
                    dsimp only at h1
                    unfold f1Piece B_rev BW; dsimp only; rw [h1, ht_sub]; ring
                  have hd := s4IterYP_congr ![b0, b1, Δ + 1 - l - a - b0 - b1] ![a0, a1, a - a0 - a1] hUbig hEqB hqu_big
                  rw [s4IterYP_smul _ _ (-1) hUbig (hBW_hom τ hτD μ hμ l).1 q_u hqu_big] at hd
                  unfold f4IterYP at hd; rw [hd]; ring
                · simp
              rw [hCneg]; ring
            rw [hsum_neg]; simp only [g]; ring
          have hRHS_exp : V_rev (((1 - σ : ℝ) : ℂ) * t0) (r + 1) (Ψ t0 μ z).1 (Ψ t0 μ z).2 =
              PW (r + 1) (Ψ t0 μ z).1 (Ψ t0 μ z).2 + ∫ v in (0 : ℝ)..1, ((1 - σ : ℝ) : ℂ) * g (v * (1 - σ)) := by
            unfold V_rev f4WeylInteract
            conv_lhs => unfold f4WeylInteractPrefix
            dsimp only
            rw [ite_eq_right (by omega : ¬ (r + 1 ≤ r)), ite_eq_left rfl]
            apply congrArg (fun w => PW (r + 1) (Ψ t0 μ z).1 (Ψ t0 μ z).2 + w)
            refine intervalIntegral.integral_congr fun v _ => ?_
            have hv : (v : ℂ) * (((1 - σ : ℝ) : ℂ) * t0) = ((v * (1 - σ) : ℝ) : ℂ) * t0 := by push_cast; ring
            simp only [g, hv, ← mul_assoc]
            apply congrArg (fun w => ((1 - σ : ℝ) : ℂ) * t0 * w)
            refine Finset.sum_congr rfl fun Δ hΔ => ?_
            have hΔ1 : 1 ≤ Δ := (Finset.mem_Icc.mp hΔ).1
            have hEqf : f1Piece (f4WeylInteractPrefix B_rev Φ_rev Ψ_rev PW r (((v * (1 - σ) : ℝ) : ℂ) * t0)) (r + 1 - Δ) =
                f1Piece (V_rev (((v * (1 - σ) : ℝ) : ℂ) * t0)) (r + 1 - Δ) := by
              ext w; exact s4WeylInteractPrefix_stab _ _ _ _ r (r + 1 - Δ) (by omega) _ w.1 w.2
            rw [hEqf]
          rw [hLHS_exp, hRHS_exp, add_sub_assoc, s4StarIntegral_rev_sub hg_cont hσ]
    -- Step 4: Evaluate at `σ = 1` on `U_inv` and convert back to normal symbols:
    have hVfwd_eq_PW : ∀ r, Set.EqOn
        (f1Piece (f4WeylTransport (fun τ => BW τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ)
          (f1NormalToWeyl (f1ToDrop m (f4NormalTransportZ (fun s => f1ZSmul (-1) (B (t0 - s) μ))
            Φ_rev Ψ_rev m P t0))) t0) r)
        (f1Piece PW r) U_inv := by
      intro r w hw
      have h1 := s4WeylInteract_local (B := BW) hFlow hμ hUrev hUrev_src hQrev_NW r t0 ht0 (Φ t0 μ w) (hUinv_rev w hw)
      have h2 := hFwd_eq r 1 ⟨zero_le_one, le_rfl⟩ (Φ t0 μ w) (hUinv_rev w hw)
      simp only [Complex.ofReal_one, one_mul, sub_self, Complex.ofReal_zero, zero_mul] at h2
      unfold f1Piece f4WeylTransport; dsimp only
      rw [show (w.1, w.2) = w from rfl, h1]
      change V_fwd t0 r (Φ t0 μ w).1 (Φ t0 μ w).2 = PW r w.1 w.2
      rw [h2, (hΦtgt t0 ht0 μ hμ w (hUinv_tgt hw)).2]
      cases r with
      | zero => simp [V_rev, f4WeylInteract, f4WeylInteractPrefix]
      | succ r => unfold V_rev f4WeylInteract; conv_lhs => unfold f4WeylInteractPrefix; simp
    intro d q hq
    unfold Q f4NormalTransportZ f1OfDrop f4NormalTransportDrop
    by_cases hdm : d ≤ m
    · rw [ite_eq_left hdm]
      change f1DropWeylConv (1 / 2 : ℂ) (f4WeylTransport (fun τ => BW τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ)
        (f1NormalToWeyl (f1ToDrop m (f4NormalTransportZ (fun s => f1ZSmul (-1) (B (t0 - s) μ)) Φ_rev Ψ_rev m P t0))) t0) (m - d).toNat q.1 q.2 = _
      rw [s4WeylConv_congr_pt (1 / 2 : ℂ) hUinv hVfwd_eq_PW (m - d).toNat hq]
      change f1WeylToNormal (f1NormalToWeyl (f1ToDrop m P)) (m - d).toNat q.1 q.2 = _
      rw [s4WeylToNormal_NormalToWeyl hBds hUinv (fun j w hw => (hP.2.2.2.1 j).1 w (hUinv_tgt hw)) (m - d).toNat q hq]
      unfold f1ToDrop; congr 1; omega
    · rw [ite_eq_right hdm]
      exact (hP.1 d (by omega) q (hUinv_tgt hq)).symm
  exact h6e2


/-- Clause (6f): Concrete nontrivial witness for Theorem F.4 (nontrivial classical transport
and nontrivial negative drop `-2` under a skew-adjoint order-1 generator `B`). -/
private theorem s4Clause6f :
    ∃ (D_t : Set ℂ) (Ω_μ : Set ℂ) (U : Set F1PhasePt)
      (H : ℂ → ℂ → F1PhasePt → ℂ)
      (Φ Ψ : ℂ → ℂ → F1PhasePt → F1PhasePt)
      (B : ℂ → ℂ → F1ZSym),
      f4IsClassicalTubeFlow D_t Ω_μ U U U H Φ Ψ ∧
      f4FamilyIsAnalytic 1 (D_t ×ˢ Ω_μ) U (fun x : ℂ × ℂ => B x.1 x.2) ∧
      (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U, f1Principal 1 (B t μ) q = H t μ q) ∧
      (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, f1ZEqOn U (f1ZAdjoint 1 (B t μ)) (f1ZSmul (-1) (B t μ))) ∧
      (1 : ℂ) ∈ D_t ∧ (1 : ℂ) ∈ Ω_μ ∧
      ∃ q ∈ U,
        f4NormalTransportZ (fun τ => B τ 1) (fun τ => Φ τ 1) (fun τ => Ψ τ 1)
          0 (f1ZCoordY 0) 1 0 q.1 q.2 ≠ q.1 0 ∧
        f4NormalTransportZ (fun τ => B τ 1) (fun τ => Φ τ 1) (fun τ => Ψ τ 1)
          0 (f1ZCoordY 0) 1 (-2) q.1 q.2 ≠ 0 := by
  let D_t : Set ℂ := Metric.ball (0 : ℂ) 2
  let Ω_μ : Set ℂ := Metric.ball (0 : ℂ) 2
  let U : Set F1PhasePt := f1ConicSector
  let H : ℂ → ℂ → F1PhasePt → ℂ := fun _ μ q => μ * q.2 0
  let Φ : ℂ → ℂ → F1PhasePt → F1PhasePt := fun t μ q => (q.1 + (t * μ) • Pi.single 0 1, q.2)
  let Ψ : ℂ → ℂ → F1PhasePt → F1PhasePt := fun t μ q => (q.1 - (t * μ) • Pi.single 0 1, q.2)
  let Bdrop : ℂ → ℂ → F1DropSym := fun _ μ r _ p => if r = 0 then μ * p 0 else if r = 2 then (p 0)⁻¹ else 0
  let B : ℂ → ℂ → F1ZSym := fun t μ => f1OfDrop 1 (Bdrop t μ)
  have hUopen : IsOpen U := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hUconic : f1IsConic U := fun q hq c hc => by simp only [U, f1ConicSector, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul]; exact mul_ne_zero hc hq
  have hDt_star : f4IsStarTimeDom D_t := by
    refine ⟨Metric.isOpen_ball, Metric.mem_ball_self (by norm_num), fun t ht σ hσ => ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at ht ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.1]
    calc σ * ‖t‖ ≤ 1 * ‖t‖ := mul_le_mul_of_nonneg_right hσ.2 (norm_nonneg _)
      _ = ‖t‖ := one_mul _
      _ < 2 := ht
  have h1mem : (1 : ℂ) ∈ D_t := by simp [D_t]
  -- (1) Classical tube flow:
  have hFlow : f4IsClassicalTubeFlow D_t Ω_μ U U U H Φ Ψ := by
    refine ⟨hDt_star, Metric.isOpen_ball, hUopen, hUconic, hUopen, hUconic, hUopen, hUconic, Set.Subset.rfl,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x _
      exact (((ContinuousLinearMap.fst ℂ ℂ F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × F1PhasePt))).analyticAt x).mul
        ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).comp
          (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).comp
          ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × F1PhasePt)))).analyticAt x)
    · intro _ _ μ _ q _ c _
      simp only [H, Pi.smul_apply, smul_eq_mul, zpow_one]; ring
    · intro x _
      have h1 : AnalyticAt ℂ (fun y : ℂ × ℂ × F1PhasePt => y.2.2.1) x :=
        ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).comp
          ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × F1PhasePt)))).analyticAt x
      have h2 : AnalyticAt ℂ (fun y : ℂ × ℂ × F1PhasePt => y.1 * y.2.1) x :=
        ((ContinuousLinearMap.fst ℂ ℂ (ℂ × F1PhasePt)).analyticAt x).mul
          (((ContinuousLinearMap.fst ℂ ℂ F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × F1PhasePt))).analyticAt x)
      have h3 : AnalyticAt ℂ (fun y : ℂ × ℂ × F1PhasePt => y.2.2.2) x :=
        ((ContinuousLinearMap.snd ℂ F1Coord F1Coord).comp
          ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × F1PhasePt)))).analyticAt x
      exact (h1.add (h2.smul analyticAt_const)).prod h3
    · intro x _
      have h1 : AnalyticAt ℂ (fun y : ℂ × ℂ × F1PhasePt => y.2.2.1) x :=
        ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).comp
          ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × F1PhasePt)))).analyticAt x
      have h2 : AnalyticAt ℂ (fun y : ℂ × ℂ × F1PhasePt => y.1 * y.2.1) x :=
        ((ContinuousLinearMap.fst ℂ ℂ (ℂ × F1PhasePt)).analyticAt x).mul
          (((ContinuousLinearMap.fst ℂ ℂ F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × F1PhasePt))).analyticAt x)
      have h3 : AnalyticAt ℂ (fun y : ℂ × ℂ × F1PhasePt => y.2.2.2) x :=
        ((ContinuousLinearMap.snd ℂ F1Coord F1Coord).comp
          ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × F1PhasePt)))).analyticAt x
      exact (h1.sub (h2.smul analyticAt_const)).prod h3
    · intro t _ μ _ q hq; exact ⟨hq, by simp [Φ, Ψ]⟩
    · intro t _ μ _ z hz; exact ⟨hz, by simp [Φ, Ψ]⟩
    · intro μ _ q _; simp [Φ]
    · intro μ _ z _; simp [Ψ]
    · intro t _ μ _ q _ c _; rfl
    · intro t _ μ _ z _ c _; rfl
    · intro t _ μ _ q _ i
      have hDP_H : ∀ j : Fin 3, f1DP j (H t μ) q = if j = 0 then μ else 0 := by
        intro j
        let L : F1PhasePt →L[ℂ] ℂ := μ • ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).comp
          (ContinuousLinearMap.snd ℂ F1Coord F1Coord))
        change fderiv ℂ (fun w => L w) q (0, Pi.single j 1) = _
        rw [L.fderiv]; by_cases hj : j = 0 <;> simp [L, hj]
      have hDY_H : ∀ j : Fin 3, f1DY j (H t μ) q = 0 := by
        intro j
        let L : F1PhasePt →L[ℂ] ℂ := μ • ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).comp
          (ContinuousLinearMap.snd ℂ F1Coord F1Coord))
        change fderiv ℂ (fun w => L w) q (Pi.single j 1, 0) = 0; rw [L.fderiv]; simp [L]
      have hDY_Φ1 : ∀ j : Fin 3, f1DY j (fun w => (Φ t μ w).1 i) q = if j = i then 1 else 0 := by
        intro j
        let L : F1PhasePt →L[ℂ] ℂ := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
          (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
        have hEq : (fun w => (Φ t μ w).1 i) = fun w => L w + (t * μ) * ((Pi.single 0 (1 : ℂ) : F1Coord) i) := by
          ext w; simp [Φ, L]
        change fderiv ℂ (fun w => (Φ t μ w).1 i) q (Pi.single j 1, 0) = _
        rw [hEq, (L.hasFDerivAt.add_const _).fderiv]
        by_cases hji : j = i <;> simp [L, hji]
      have hDY_Φ2 : ∀ j : Fin 3, f1DY j (fun w => (Φ t μ w).2 i) q = 0 := by
        intro j
        let L : F1PhasePt →L[ℂ] ℂ := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
          (ContinuousLinearMap.snd ℂ F1Coord F1Coord)
        change fderiv ℂ (fun w => L w) q (Pi.single j 1, 0) = 0; rw [L.fderiv]; simp [L]
      constructor
      · have hP : f1Poisson (H t μ) (fun w => (Φ t μ w).1 i) q = if i = 0 then μ else 0 := by
          unfold f1Poisson; simp only [hDP_H, hDY_H, hDY_Φ1, zero_mul, sub_zero]
          rw [Fin.sum_univ_three]; fin_cases i <;> simp
        rw [hP]
        have hd : HasDerivAt (fun τ : ℂ => q.1 i + (τ * μ) * ((Pi.single 0 (1 : ℂ) : F1Coord) i))
            ((1 * μ) * ((Pi.single 0 (1 : ℂ) : F1Coord) i)) t :=
          (((hasDerivAt_id t).mul_const μ).mul_const ((Pi.single 0 (1 : ℂ) : F1Coord) i)).const_add (q.1 i)
        have hval : (1 * μ) * ((Pi.single 0 (1 : ℂ) : F1Coord) i) = if i = 0 then μ else 0 := by
          fin_cases i <;> simp
        rw [hval] at hd
        have hEqΦ : (fun τ : ℂ => (Φ τ μ q).1 i) = fun τ => q.1 i + (τ * μ) * ((Pi.single 0 (1 : ℂ) : F1Coord) i) := by
          ext τ; simp [Φ]
        rwa [hEqΦ]
      · have hP : f1Poisson (H t μ) (fun w => (Φ t μ w).2 i) q = 0 := by
          unfold f1Poisson; simp only [hDY_H, hDY_Φ2, mul_zero, zero_mul, sub_zero, Finset.sum_const_zero]
        rw [hP]; exact hasDerivAt_const t (q.2 i)
  -- (2) `B` is an analytic family of order 1 on `(D_t ×ˢ Ω_μ) × U`:
  have hB_ana : f4FamilyIsAnalytic 1 (D_t ×ˢ Ω_μ) U (fun x : ℂ × ℂ => B x.1 x.2) := by
    refine ⟨⟨Metric.isOpen_ball.prod Metric.isOpen_ball, hUopen, hUconic,
      fun x _ d hd _ _ => by dsimp only; unfold B f1OfDrop; rw [ite_eq_right (by omega)], fun r => ?_⟩,
      fun S K hS hSsub hK hKU => ?_⟩
    · have hEq : (fun x : (ℂ × ℂ) × F1PhasePt => B x.1.1 x.1.2 (1 - (r : ℤ)) x.2.1 x.2.2) =
          fun x => Bdrop x.1.1 x.1.2 r x.2.1 x.2.2 := by
        ext x; unfold B f1OfDrop
        rw [ite_eq_left (by omega : 1 - (r : ℤ) ≤ 1), show (1 - (1 - (r : ℤ))).toNat = r by omega]
      rw [hEq]
      refine ⟨?_, ?_⟩
      · intro x hx
        unfold Bdrop
        by_cases hr0 : r = 0
        · subst hr0; simp only [↓reduceIte]
          exact (((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) F1PhasePt)).analyticAt x).mul
            ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).comp
              (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).comp
              (ContinuousLinearMap.snd ℂ (ℂ × ℂ) F1PhasePt)).analyticAt x)
        · simp only [hr0, ↓reduceIte]
          by_cases hr2 : r = 2
          · subst hr2; simp only [↓reduceIte]
            exact ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).comp
              (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).comp
              (ContinuousLinearMap.snd ℂ (ℂ × ℂ) F1PhasePt)).analyticAt x).inv hx.2
          · simp only [hr2, ↓reduceIte]; exact analyticAt_const
      · intro x _ q hq c hc
        change B x.1 x.2 (1 - (r : ℤ)) q.1 (c • q.2) = c ^ (1 - (r : ℤ)) * B x.1 x.2 (1 - (r : ℤ)) q.1 q.2
        unfold B f1OfDrop
        simp only [show (1 : ℤ) - (r : ℤ) ≤ 1 by omega, ↓reduceIte, show (1 - (1 - (r : ℤ))).toNat = r by omega]
        unfold Bdrop
        by_cases hr0 : r = 0
        · subst hr0; simp [Pi.smul_apply, smul_eq_mul]; ring
        · simp only [hr0, ↓reduceIte]
          by_cases hr2 : r = 2
          · subst hr2
            have hz : c ^ ((1 : ℤ) - ((2 : ℕ) : ℤ)) = c⁻¹ := by
              rw [show (1 : ℤ) - ((2 : ℕ) : ℤ) = -1 by omega, zpow_neg_one]
            simp only [↓reduceIte, Pi.smul_apply, smul_eq_mul, mul_inv, hz]
          · simp only [hr2, ↓reduceIte, mul_zero]
    · by_cases hne : (S ×ˢ K).Nonempty
      · have hc0 : ContinuousOn (fun x : (ℂ × ℂ) × F1PhasePt => ‖x.1.2 * x.2.2 0‖) (S ×ˢ K) :=
          ((Continuous.mul (continuous_snd.comp (continuous_fst : Continuous fun x : (ℂ × ℂ) × F1PhasePt => x.1))
            ((continuous_apply 0).comp (continuous_snd.comp (continuous_snd : Continuous fun x : (ℂ × ℂ) × F1PhasePt => x.2)))).norm).continuousOn
        have hc2 : ContinuousOn (fun x : (ℂ × ℂ) × F1PhasePt => ‖(x.2.2 0)⁻¹‖) (S ×ˢ K) :=
          ((((continuous_apply 0).comp continuous_snd).comp continuous_snd).continuousOn.inv₀
            fun x hx => hKU hx.2).norm
        obtain ⟨x0, _, hx0⟩ := (hS.prod hK).exists_isMaxOn hne hc0
        obtain ⟨x2, _, hx2⟩ := (hS.prod hK).exists_isMaxOn hne hc2
        set M := max ‖x0.1.2 * x0.2.2 0‖ ‖(x2.2.2 0)⁻¹‖
        refine ⟨M, 1, le_trans (norm_nonneg _) (le_max_left _ _), one_pos,
          fun x hx => ⟨le_trans (norm_nonneg _) (le_max_left _ _), one_pos, fun r q hq => ?_⟩⟩
        unfold f1ToDrop B f1OfDrop; dsimp only
        rw [ite_eq_left (by omega : 1 - (r : ℤ) ≤ 1), show (1 - (1 - (r : ℤ))).toNat = r by omega]
        unfold Bdrop
        by_cases hr0 : r = 0
        · subst hr0; simp only [↓reduceIte, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
          exact le_trans (hx0 (Set.mk_mem_prod hx hq)) (le_max_left _ _)
        · rw [ite_eq_right hr0]
          by_cases hr2 : r = 2
          · subst hr2; simp only [↓reduceIte, one_pow, mul_one]
            have hle : ‖(q.2 0)⁻¹‖ ≤ M := le_trans (hx2 (Set.mk_mem_prod hx hq)) (le_max_right _ _)
            have h2 : (1 : ℝ) ≤ ((2 : ℕ).factorial : ℝ) := by norm_num
            exact hle.trans (le_mul_of_one_le_right (le_trans (norm_nonneg _) (le_max_left _ _)) h2)
          · rw [ite_eq_right hr2, norm_zero]; positivity
      · refine ⟨0, 1, le_rfl, one_pos, fun x hx => ⟨le_rfl, one_pos, fun _ q hq => absurd ⟨(x, q), hx, hq⟩ hne⟩⟩
  -- (3) Principal symbol of `B` equals `H`:
  have hBH : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U, f1Principal 1 (B t μ) q = H t μ q := by
    intro t _ μ _ q _
    simp [f1Principal, B, f1OfDrop, Bdrop, H]
  -- (4) `B` is skew-adjoint (`f1ZAdjoint 1 (B t μ) = -B t μ`):
  have hBskew : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, f1ZEqOn U (f1ZAdjoint 1 (B t μ)) (f1ZSmul (-1) (B t μ)) := by
    intro t _ μ _ d q hq
    -- Every piece of `Bdrop t μ` is independent of `y`, so `f1IterY α = 0` for `|α| ≥ 1`:
    have hY_indep : ∀ (f : F1Coord → ℂ) (α : Fin 3 → ℕ), 1 ≤ f4MultiLen α →
        Set.EqOn (f1IterY α (fun z : F1PhasePt => f z.2)) (fun _ => 0) U := by
      intro f α hpos w hw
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
          rw [hconst] at hc
          exact hc.unique (hasDerivAt_const 0 (g z.2))
        · unfold f1DY; rw [fderiv_zero_of_not_differentiableAt hd]; rfl
      have hiter : ∀ (i : Fin 3) (n : ℕ) (g : F1Coord → ℂ), 1 ≤ n →
          (f1DY i)^[n] (fun u : F1PhasePt => g u.2) = fun _ => 0 := by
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
    unfold f1ZAdjoint f1ZSmul B f1OfDrop
    by_cases hd1 : d ≤ 1
    · rw [ite_eq_left hd1, ite_eq_left hd1]
      set k := (1 - d).toNat
      unfold f1DropAdjoint
      rw [Finset.sum_eq_single k]
      · simp only [Nat.sub_self, f1MultiSum, zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
          f1MultiFact, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Nat.factorial_zero, mul_one, Nat.cast_one, inv_one, one_mul,
          f1IterP, f1IterY, Function.iterate_zero_apply, f1NegMom, f1Piece, f1ToDrop]
        rw [ite_eq_left (by omega : 1 - (k : ℤ) ≤ 1), show (1 - (1 - (k : ℤ))).toNat = k by omega]
        unfold Bdrop
        by_cases hk0 : k = 0
        · rw [hk0]; simp
        · rw [ite_eq_right hk0, ite_eq_right hk0]
          by_cases hk2 : k = 2
          · rw [hk2]; simp
          · rw [ite_eq_right hk2, ite_eq_right hk2]; ring
      · intro r hr hne
        have hpos : 1 ≤ k - r := by have := Finset.mem_range.mp hr; omega
        unfold f1MultiSum
        refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
        set α : Fin 3 → ℕ := ![a0, a1, k - r - a0 - a1]
        have hlen : 1 ≤ f4MultiLen α := by
          have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1
          simp only [f4MultiLen, α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
        have hEqf : f1NegMom (f1Piece (f1ToDrop 1 (fun d y p => if d ≤ 1 then Bdrop t μ (1 - d).toNat y p else 0)) r) =
            fun z : F1PhasePt => (if r = 0 then μ * (-z.2) 0 else if r = 2 then ((-z.2) 0)⁻¹ else 0) := by
          ext z; unfold f1NegMom f1Piece f1ToDrop; dsimp only
          rw [ite_eq_left (by omega : 1 - (r : ℤ) ≤ 1), show (1 - (1 - (r : ℤ))).toNat = r by omega]
        have hYzero : Set.EqOn (f1IterY α (fun z : F1PhasePt => if r = 0 then μ * (-z.2) 0 else if r = 2 then ((-z.2) 0)⁻¹ else 0)) (fun _ => 0) U :=
          hY_indep (fun p => if r = 0 then μ * (-p) 0 else if r = 2 then ((-p) 0)⁻¹ else 0) α hlen
        dsimp only
        rw [hEqf, show (q.1, q.2) = q from rfl, s4IterP_congr α hUopen hYzero hq,
            show f1IterP α (fun _ => 0) q = 0 from s4IterYP_zero 0 α hUopen q hq, mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h
    · rw [ite_eq_right hd1, ite_eq_right hd1, mul_zero]
  -- (5) Nontriviality at `q0 = (0, ![1, 0, 0]) ∈ U` for `t = 1, μ = 1`:
  let q0 : F1PhasePt := (0, ![1, 0, 0])
  have hq0 : q0 ∈ U := by simp [U, f1ConicSector, q0]
  -- Helper: `f1IterY α` of any `y`-independent function vanishes for `|α| ≥ 1`, and `f1IterP β` of any `p`-independent function vanishes for `|β| ≥ 1`:
  have hY0_of_pOnly : ∀ (f : F1Coord → ℂ) (α : Fin 3 → ℕ), 1 ≤ f4MultiLen α →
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
        rw [hconst] at hc
        exact hc.unique (hasDerivAt_const 0 (g z.2))
      · unfold f1DY; rw [fderiv_zero_of_not_differentiableAt hd]; rfl
    have hiter : ∀ (i : Fin 3) (n : ℕ) (g : F1Coord → ℂ), 1 ≤ n →
        (f1DY i)^[n] (fun u : F1PhasePt => g u.2) = fun _ => 0 := by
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
  have hP0_of_yOnly : ∀ (f : F1Coord → ℂ) (β : Fin 3 → ℕ), 1 ≤ f4MultiLen β →
      Set.EqOn (f1IterP β (fun z : F1PhasePt => f z.1)) (fun _ => 0) U := by
    intro f β hpos w _
    have hDP0 : ∀ (i : Fin 3) (g : F1Coord → ℂ) (z : F1PhasePt), f1DP i (fun u => g u.1) z = 0 := by
      intro i g z
      by_cases hd : DifferentiableAt ℂ (fun u : F1PhasePt => g u.1) z
      · have hL : HasDerivAt (fun τ : ℂ => z + τ • s4DirP i) (s4DirP i) 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (s4DirP i)).const_add z
        have hz0 : z + (0 : ℂ) • s4DirP i = z := by simp
        have hc := (hz0.symm ▸ hd.hasFDerivAt).comp_hasDerivAt 0 hL
        rw [hz0] at hc
        have hconst : (fun τ : ℂ => g (z + τ • s4DirP i).1) = fun _ => g z.1 := by ext τ; simp [s4DirP]
        change HasDerivAt (fun τ : ℂ => g (z + τ • s4DirP i).1) (f1DP i (fun u => g u.1) z) 0 at hc
        rw [hconst] at hc
        exact hc.unique (hasDerivAt_const 0 (g z.1))
      · unfold f1DP; rw [fderiv_zero_of_not_differentiableAt hd]; rfl
    have hiter : ∀ (i : Fin 3) (n : ℕ) (g : F1Coord → ℂ), 1 ≤ n →
        (f1DP i)^[n] (fun u : F1PhasePt => g u.1) = fun _ => 0 := by
      intro i n g hn; obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      ext z; rw [Function.iterate_succ_apply]
      have h1 : f1DP i (fun v : F1PhasePt => g v.1) = fun _ => 0 := funext fun v => hDP0 i g v
      rw [h1]; exact s4DirD_iter_zero _ u isOpen_univ z trivial
    unfold f1IterP
    by_cases h0 : 1 ≤ β 0
    · rw [hiter 0 (β 0) f h0]
      have h1 : (f1DP 1)^[β 1] (fun _ => (0 : ℂ)) = fun _ => 0 := funext fun z => s4DirD_iter_zero _ _ isOpen_univ z trivial
      rw [h1]; exact s4DirD_iter_zero _ _ isOpen_univ w trivial
    · rw [show β 0 = 0 by omega, Function.iterate_zero_apply]
      by_cases h1 : 1 ≤ β 1
      · rw [hiter 1 (β 1) f h1]; exact s4DirD_iter_zero _ _ isOpen_univ w trivial
      · rw [show β 1 = 0 by omega, Function.iterate_zero_apply]
        have h2 : 1 ≤ β 2 := by unfold f4MultiLen at hpos; omega
        rw [hiter 2 (β 2) f h2]
  -- Simplify `BW1 τ := f1NormalToWeyl (f1ToDrop 1 (B τ 1))` and `YW := f1NormalToWeyl (f1ToDrop 0 (f1ZCoordY 0))` on `U`:
  let BW1 : ℂ → F1DropSym := fun τ => f1NormalToWeyl (f1ToDrop 1 (B τ 1))
  let YW : F1DropSym := f1NormalToWeyl (f1ToDrop 0 (f1ZCoordY 0))
  have hBW1_eq : ∀ τ r, Set.EqOn (f1Piece (BW1 τ) r) (f1Piece (Bdrop τ 1) r) U := by
    intro τ r w hw
    unfold f1Piece BW1 f1NormalToWeyl f1DropWeylConv
    rw [Finset.sum_eq_single r]
    · simp only [Nat.sub_self, pow_zero, f1MultiSum, zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
        f1MultiFact, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Nat.factorial_zero, mul_one, Nat.cast_one, inv_one, one_mul,
        f1IterP, f1IterY, Function.iterate_zero_apply, f1Piece, f1ToDrop, B, f1OfDrop]
      rw [ite_eq_left (by omega : 1 - (r : ℤ) ≤ 1), show (1 - (1 - (r : ℤ))).toNat = r by omega]
    · intro k hk hne
      have hpos : 1 ≤ r - k := by have := Finset.mem_range.mp hk; omega
      unfold f1MultiSum
      refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
      set α : Fin 3 → ℕ := ![a0, a1, r - k - a0 - a1]
      have hlen : 1 ≤ f4MultiLen α := by
        have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1
        simp only [f4MultiLen, α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
      have hEqf : f1Piece (f1ToDrop 1 (B τ 1)) k = fun z : F1PhasePt => (if k = 0 then (1 : ℂ) * z.2 0 else if k = 2 then (z.2 0)⁻¹ else 0) := by
        ext z; unfold f1Piece f1ToDrop B f1OfDrop
        rw [ite_eq_left (by omega : 1 - (k : ℤ) ≤ 1), show (1 - (1 - (k : ℤ))).toNat = k by omega]
      have hYzero : Set.EqOn (f1IterY α (fun z : F1PhasePt => if k = 0 then (1 : ℂ) * z.2 0 else if k = 2 then (z.2 0)⁻¹ else 0)) (fun _ => 0) U :=
        hY0_of_pOnly (fun p => if k = 0 then (1 : ℂ) * p 0 else if k = 2 then (p 0)⁻¹ else 0) α hlen
      dsimp only
      rw [hEqf, show (w.1, w.2) = w from rfl, s4IterP_congr α hUopen hYzero hw,
          show f1IterP α (fun _ => 0) w = 0 from s4IterYP_zero 0 α hUopen w hw, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) h
  have hYW_eq : ∀ r, Set.EqOn (f1Piece YW r) (fun z : F1PhasePt => if r = 0 then z.1 0 else 0) U := by
    intro r w hw
    unfold f1Piece YW f1NormalToWeyl f1DropWeylConv
    cases r with
    | zero =>
      simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
    | succ r =>
      dsimp only; rw [ite_eq_right (Nat.succ_ne_zero r)]
      refine Finset.sum_eq_zero fun k hk => ?_
      cases k with
      | zero =>
        unfold f1MultiSum
        refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
        set α : Fin 3 → ℕ := ![a0, a1, r + 1 - 0 - a0 - a1]
        have hlen : 1 ≤ f4MultiLen α := by
          have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1
          simp only [f4MultiLen, α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
        have hEqf : f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 0 = fun z : F1PhasePt => z.1 0 := by
          ext z; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
        have hAna_y : AnalyticOnNhd ℂ (fun z : F1PhasePt => z.1 0) U := fun z _ =>
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).comp
            (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt z
        dsimp only
        rw [show (w.1, w.2) = w from rfl, hEqf, ← s4IterP_iterY_comm α α hUopen hAna_y hw,
            s4IterY_congr α hUopen (hP0_of_yOnly (fun y => y 0) α hlen) hw,
            show f1IterY α (fun _ => 0) w = 0 from s4IterYP_zero α 0 hUopen w hw, mul_zero]
      | succ k =>
        unfold f1MultiSum
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
        have h0 : Set.EqOn (f1Piece (f1ToDrop 0 (f1ZCoordY 0)) (k + 1)) (fun _ => 0) U := fun z _ => by
          unfold f1Piece f1ToDrop f1ZCoordY f1OfDrop f1DropQ0
          rw [ite_eq_left (by omega : 0 - ((k + 1 : ℕ) : ℤ) ≤ 0),
            ite_eq_right (by omega : (0 - (0 - ((k + 1 : ℕ) : ℤ))).toNat ≠ 0)]
        dsimp only
        rw [show (w.1, w.2) = w from rfl, s4IterP_congr _ hUopen (s4IterY_congr _ hUopen h0) hw,
            show f1IterP _ (f1IterY _ (fun _ => 0)) w = 0 from s4IterYP_zero _ _ hUopen w hw, mul_zero]
  -- Compute `V(τ) = f4WeylInteract BW1 (Φ · 1) (Ψ · 1) YW τ` for drops `0, 1, 2` on `U`:
  let V : ℂ → F1DropSym := f4WeylInteract BW1 (fun τ => Φ τ 1) (fun τ => Ψ τ 1) YW
  have hV0 : ∀ τ, ∀ z ∈ U, V τ 0 z.1 z.2 = z.1 0 := fun τ z hz => by
    simpa [f1Piece, V, f4WeylInteract, f4WeylInteractPrefix] using hYW_eq 0 hz
  -- Helper for `f4IterYP α β (fun w => w.1 0 + c)` (linear in `y_0`):
  have hIter_y0 : ∀ (c : ℂ) (α β : Fin 3 → ℕ), ∀ w ∈ U,
      f4IterYP α β (fun z : F1PhasePt => z.1 0 + c) w =
        if α = 0 ∧ β = 0 then w.1 0 + c else if α = Pi.single 0 1 ∧ β = 0 then 1 else 0 := by
    intro c α β w hw
    by_cases hβ0 : β = 0
    · subst hβ0
      unfold f4IterYP; simp only [f1IterP, Pi.zero_apply, Function.iterate_zero_apply, and_true]
      have hDY : ∀ i : Fin 3, f1DY i (fun z : F1PhasePt => z.1 0 + c) = fun _ => if i = 0 then 1 else 0 := by
        intro i; ext z
        let L : F1PhasePt →L[ℂ] ℂ := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).comp
          (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
        change fderiv ℂ (fun u => L u + c) z (Pi.single i 1, 0) = _
        rw [(L.hasFDerivAt.add_const c).fderiv]; by_cases hi : i = 0 <;> simp [L, hi]
      unfold f1IterY
      by_cases ha0 : α 0 = 0
      · rw [ha0, Function.iterate_zero_apply]
        by_cases ha1 : α 1 = 0
        · rw [ha1, Function.iterate_zero_apply]
          by_cases ha2 : α 2 = 0
          · rw [ha2, Function.iterate_zero_apply]
            have hα : α = 0 := by ext i; fin_cases i <;> assumption
            rw [ite_eq_left hα]
          · obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero ha2
            rw [hu, Function.iterate_succ_apply, hDY 2]; simp only [Fin.reduceEq, ↓reduceIte, s4DY_eq]
            rw [s4DirD_iter_zero _ u isOpen_univ w trivial]
            have hne0 : α ≠ 0 := fun h => ha2 (congrFun h 2)
            have hne1 : α ≠ Pi.single 0 1 := fun h => ha2 (by have := congrFun h 2; simpa using this)
            rw [ite_eq_right hne0, ite_eq_right hne1]
        · obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero ha1
          rw [hu, Function.iterate_succ_apply, hDY 1]; simp only [Fin.reduceEq, ↓reduceIte]
          have hz1 : (f1DY 1)^[u] (fun _ => (0 : ℂ)) = fun _ => 0 := funext fun z => s4DirD_iter_zero _ _ isOpen_univ z trivial
          rw [hz1]; simp only [s4DY_eq]; rw [s4DirD_iter_zero _ _ isOpen_univ w trivial]
          have hne0 : α ≠ 0 := fun h => ha1 (congrFun h 1)
          have hne1 : α ≠ Pi.single 0 1 := fun h => ha1 (by have := congrFun h 1; simpa using this)
          rw [ite_eq_right hne0, ite_eq_right hne1]
      · obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero ha0
        rw [hu, Function.iterate_succ_apply, hDY 0]; simp only [↓reduceIte]
        cases u with
        | zero =>
          rw [Function.iterate_zero_apply]
          by_cases h12 : α 1 = 0 ∧ α 2 = 0
          · rw [h12.1, h12.2, Function.iterate_zero_apply, Function.iterate_zero_apply]
            have hne0 : α ≠ 0 := fun h => ha0 (congrFun h 0)
            have heq1 : α = Pi.single 0 1 := by ext i; fin_cases i <;> simp [hu, h12.1, h12.2]
            rw [ite_eq_right hne0, ite_eq_left heq1]
          · have hne0 : α ≠ 0 := fun h => ha0 (congrFun h 0)
            have hne1 : α ≠ Pi.single 0 1 := fun h => h12 ⟨by have := congrFun h 1; simpa using this,
              by have := congrFun h 2; simpa using this⟩
            rw [ite_eq_right hne0, ite_eq_right hne1]
            by_cases ha1 : α 1 = 0
            · rw [ha1, Function.iterate_zero_apply]
              obtain ⟨v, hv⟩ := Nat.exists_eq_succ_of_ne_zero (show α 2 ≠ 0 by omega)
              rw [hv, Function.iterate_succ_apply]
              have hc0 : f1DY 2 (fun _ => (1 : ℂ)) = fun _ => 0 := funext fun z => s4DirD_const _ 1 z
              rw [hc0]; exact s4DirD_iter_zero _ v isOpen_univ w trivial
            · obtain ⟨v, hv⟩ := Nat.exists_eq_succ_of_ne_zero ha1
              rw [hv, Function.iterate_succ_apply]
              have hc0 : f1DY 1 (fun _ => (1 : ℂ)) = fun _ => 0 := funext fun z => s4DirD_const _ 1 z
              rw [hc0]
              have hz1 : (f1DY 1)^[v] (fun _ => (0 : ℂ)) = fun _ => 0 := funext fun z => s4DirD_iter_zero _ _ isOpen_univ z trivial
              rw [hz1]; exact s4DirD_iter_zero _ _ isOpen_univ w trivial
        | succ u' =>
          have hne0 : α ≠ 0 := fun h => ha0 (congrFun h 0)
          have hne1 : α ≠ Pi.single 0 1 := fun h => by have := congrFun h 0; simp [hu] at this
          rw [ite_eq_right hne0, ite_eq_right hne1]
          rw [Function.iterate_succ_apply]
          have hc0 : f1DY 0 (fun _ => (1 : ℂ)) = fun _ => 0 := funext fun z => s4DirD_const _ 1 z
          rw [hc0]
          have hz0 : (f1DY 0)^[u'] (fun _ => (0 : ℂ)) = fun _ => 0 := funext fun z => s4DirD_iter_zero _ _ isOpen_univ z trivial
          have hz1 : (f1DY 1)^[α 1] (fun _ => (0 : ℂ)) = fun _ => 0 := funext fun z => s4DirD_iter_zero _ _ isOpen_univ z trivial
          rw [hz0, hz1]; exact s4DirD_iter_zero _ _ isOpen_univ w trivial
    · have hβpos : 1 ≤ f4MultiLen β := by
        by_contra h; push Not at h; apply hβ0; ext i; unfold f4MultiLen at h
        have h0 : β 0 = 0 := by omega
        have h1 : β 1 = 0 := by omega
        have h2 : β 2 = 0 := by omega
        fin_cases i <;> assumption
      rw [ite_eq_right (fun h => hβ0 h.2), ite_eq_right (fun h => hβ0 h.2)]
      have hAna_y : AnalyticOnNhd ℂ (fun z : F1PhasePt => z.1 0 + c) U := fun z _ =>
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).comp
          (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt z).add analyticAt_const
      unfold f4IterYP
      rw [← s4IterP_iterY_comm α β hUopen hAna_y hw,
          s4IterY_congr α hUopen (hP0_of_yOnly (fun y => y 0 + c) β hβpos) hw,
          show f1IterY α (fun _ => 0) w = 0 from s4IterYP_zero α 0 hUopen w hw]
  have hConj_y0 : ∀ (τ : ℂ) (Δ : ℕ), 1 ≤ Δ → ∀ z ∈ U,
      f4ConjDropOp (BW1 τ) (Φ τ 1) (Ψ τ 1) Δ (fun w => w.1 0) z =
        if Δ = 2 then -(z.2 0) ^ (-2 : ℤ) else 0 := by
    intro τ Δ hΔ1 z hz
    unfold f4ConjDropOp f4WeylDropOp f4WeylDiffOp f4MultiSum6 f1MultiSum
    have hpull : (fun q => (Φ τ 1 q).1 0) = fun q : F1PhasePt => q.1 0 + τ * 1 := by ext q; simp [Φ]
    rw [hpull]
    have hterm : ∀ l ∈ Finset.range (Δ + 1),
        (∑ a ∈ Finset.range (Δ + 1 - l + 1), ∑ a0 ∈ Finset.range (a + 1), ∑ a1 ∈ Finset.range (a + 1 - a0),
          ∑ b0 ∈ Finset.range (Δ + 1 - l - a + 1), ∑ b1 ∈ Finset.range (Δ + 1 - l - a + 1 - b0),
            f4WeylCommCoeff (BW1 τ) l ![a0, a1, a - a0 - a1] ![b0, b1, Δ + 1 - l - a - b0 - b1] (Ψ τ 1 z) *
              f4IterYP ![a0, a1, a - a0 - a1] ![b0, b1, Δ + 1 - l - a - b0 - b1] (fun q => q.1 0 + τ * 1) (Ψ τ 1 z)) =
        if l = Δ then f4WeylCommCoeff (BW1 τ) Δ (Pi.single 0 1) 0 (Ψ τ 1 z) else 0 := by
      intro l hl
      have hlΔ : l ≤ Δ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      by_cases hld : l = Δ
      · subst l; rw [ite_eq_left rfl, show Δ + 1 - Δ = 1 by omega]
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        have h0 : ∑ a0 ∈ Finset.range (0 + 1), ∑ a1 ∈ Finset.range (0 + 1 - a0),
            ∑ b0 ∈ Finset.range (1 - 0 + 1), ∑ b1 ∈ Finset.range (1 - 0 + 1 - b0),
              f4WeylCommCoeff (BW1 τ) Δ ![a0, a1, 0 - a0 - a1] ![b0, b1, 1 - 0 - b0 - b1] (Ψ τ 1 z) *
                f4IterYP ![a0, a1, 0 - a0 - a1] ![b0, b1, 1 - 0 - b0 - b1] (fun q => q.1 0 + τ * 1) (Ψ τ 1 z) = 0 := by
          refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 =>
            Finset.sum_eq_zero fun b0 hb0 => Finset.sum_eq_zero fun b1 hb1 => ?_
          rw [hIter_y0 _ _ _ (Ψ τ 1 z) hz]
          have hβne : (![b0, b1, 1 - 0 - b0 - b1] : Fin 3 → ℕ) ≠ 0 := by
            intro h
            have := Finset.mem_range.mp hb0; have := Finset.mem_range.mp hb1
            have h0' := congrFun h 0; have h1' := congrFun h 1; have h2' := congrFun h 2
            simp at h0' h1' h2'; omega
          rw [ite_eq_right (fun h => hβne h.2), ite_eq_right (fun h => hβne h.2), mul_zero]
        rw [h0, zero_add]
        simp only [Nat.sub_self, Finset.range_one, Finset.sum_singleton, Finset.sum_range_succ,
          Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero]
        have hΨz : Ψ τ 1 z ∈ U := hz
        rw [hIter_y0 _ ![0, 0, 1] ![0, 0, 0] _ hΨz, hIter_y0 _ ![0, 1, 0] ![0, 0, 0] _ hΨz,
            hIter_y0 _ ![1, 0, 0] ![0, 0, 0] _ hΨz]
        have hz0 : (![0, 0, 0] : Fin 3 → ℕ) = 0 := by ext i; fin_cases i <;> rfl
        have h100 : (![1, 0, 0] : Fin 3 → ℕ) = Pi.single 0 1 := by ext i; fin_cases i <;> simp
        have h010 : (![0, 1, 0] : Fin 3 → ℕ) ≠ 0 ∧ (![0, 1, 0] : Fin 3 → ℕ) ≠ Pi.single 0 1 :=
          ⟨fun h => by have := congrFun h 1; simp at this, fun h => by have := congrFun h 1; simp at this⟩
        have h001 : (![0, 0, 1] : Fin 3 → ℕ) ≠ 0 ∧ (![0, 0, 1] : Fin 3 → ℕ) ≠ Pi.single 0 1 :=
          ⟨fun h => by have := congrFun h 2; simp at this, fun h => by have := congrFun h 2; simp at this⟩
        have h100ne : (![1, 0, 0] : Fin 3 → ℕ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
        rw [ite_eq_right (fun h => h001.1 h.1), ite_eq_right (fun h => h001.2 h.1),
            ite_eq_right (fun h => h010.1 h.1), ite_eq_right (fun h => h010.2 h.1),
            ite_eq_right (fun h => h100ne h.1), ite_eq_left ⟨h100, hz0⟩, h100, hz0]
        ring
      · rw [ite_eq_right hld]
        refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 =>
          Finset.sum_eq_zero fun b0 hb0 => Finset.sum_eq_zero fun b1 hb1 => ?_
        rw [hIter_y0 _ _ _ (Ψ τ 1 z) hz]
        set α := ![a0, a1, a - a0 - a1]; set β := ![b0, b1, Δ + 1 - l - a - b0 - b1]
        have hlen : f4MultiLen α + f4MultiLen β ≥ 2 := by
          have := Finset.mem_range.mp ha; have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1
          have := Finset.mem_range.mp hb0; have := Finset.mem_range.mp hb1
          simp only [f4MultiLen, α, β, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
        have hne0 : ¬ (α = 0 ∧ β = 0) := by rintro ⟨h1, h2⟩; rw [h1, h2] at hlen; simp [f4MultiLen] at hlen
        have hne1 : ¬ (α = Pi.single 0 1 ∧ β = 0) := by rintro ⟨h1, h2⟩; rw [h1, h2] at hlen; simp [f4MultiLen] at hlen
        rw [ite_eq_right hne0, ite_eq_right hne1, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (Δ + 1)) Δ,
      ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_self Δ))]
    unfold f4WeylCommCoeff
    have hlen1 : f4MultiLen (Pi.single 0 1 : Fin 3 → ℕ) + f4MultiLen (0 : Fin 3 → ℕ) = 1 := by simp [f4MultiLen]
    rw [hlen1]; simp only [Nat.one_mod, ↓reduceIte, show f4MultiLen (Pi.single 0 1 : Fin 3 → ℕ) = 1 by simp [f4MultiLen],
      show f4MultiLen (0 : Fin 3 → ℕ) = 0 by simp [f4MultiLen],
      show f1MultiFact (Pi.single 0 1 : Fin 3 → ℕ) = 1 by simp [f1MultiFact],
      show f1MultiFact (0 : Fin 3 → ℕ) = 1 by simp [f1MultiFact],
      pow_one, pow_zero, mul_one, Nat.cast_one, inv_one]
    rw [show (2 : ℂ) * (1 / 2 : ℂ) = 1 by ring, one_mul]
    have hP0 : f1IterP (Pi.single 0 1) (f1IterY 0 (f1Piece (BW1 τ) Δ)) (Ψ τ 1 z) =
        f1DP 0 (f1Piece (Bdrop τ 1) Δ) (Ψ τ 1 z) := by
      have h1 : f1IterY 0 (f1Piece (BW1 τ) Δ) = f1Piece (BW1 τ) Δ := by ext w; simp [f1IterY]
      have h2 : f1IterP (Pi.single 0 1) (f1Piece (BW1 τ) Δ) (Ψ τ 1 z) = f1DP 0 (f1Piece (BW1 τ) Δ) (Ψ τ 1 z) := by
        simp [f1IterP]
      rw [h1, h2]
      exact s4DirD_congr (s4DirP 0) hUopen (hBW1_eq τ Δ) hz
    rw [hP0]
    by_cases hΔ2 : Δ = 2
    · subst hΔ2; rw [ite_eq_left rfl]
      have hEq2 : f1Piece (Bdrop τ 1) 2 = fun w : F1PhasePt => (w.2 0)⁻¹ := by ext w; simp [f1Piece, Bdrop]
      rw [hEq2]
      have hdiff : DifferentiableAt ℂ (fun w : F1PhasePt => (w.2 0)⁻¹) (Ψ τ 1 z) :=
        ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).comp
          (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt (Ψ τ 1 z)).inv hz).differentiableAt
      have hL : HasDerivAt (fun s : ℂ => Ψ τ 1 z + s • s4DirP 0) (s4DirP 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (s4DirP 0)).const_add (Ψ τ 1 z)
      have hz0 : Ψ τ 1 z + (0 : ℂ) • s4DirP 0 = Ψ τ 1 z := by simp
      have hc := (hz0.symm ▸ hdiff.hasFDerivAt).comp_hasDerivAt 0 hL
      rw [hz0] at hc
      have hline : (fun s : ℂ => ((Ψ τ 1 z + s • s4DirP 0).2 0)⁻¹) = fun s => (z.2 0 + s)⁻¹ := by
        ext s; simp [Ψ, s4DirP]
      change HasDerivAt (fun s : ℂ => ((Ψ τ 1 z + s • s4DirP 0).2 0)⁻¹) (f1DP 0 (fun w => (w.2 0)⁻¹) (Ψ τ 1 z)) 0 at hc
      rw [hline] at hc
      have hd1 : HasDerivAt (fun s : ℂ => z.2 0 + s) 1 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_add (z.2 0)
      have hd2 := hd1.inv (by simpa [U, f1ConicSector] using hz)
      have heq := hc.unique hd2
      rw [heq, add_zero, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]; ring
    · rw [ite_eq_right hΔ2]
      have hEq0 : f1Piece (Bdrop τ 1) Δ = fun _ => 0 := by
        ext w; unfold f1Piece Bdrop; rw [ite_eq_right (by omega), ite_eq_right hΔ2]
      rw [hEq0]; exact s4DirD_const _ 0 _
  have hV1 : ∀ τ, ∀ z ∈ U, V τ 1 z.1 z.2 = 0 := by
    intro τ z hz
    unfold V f4WeylInteract; conv_lhs => unfold f4WeylInteractPrefix
    have hY1 : YW 1 z.1 z.2 = 0 := by simpa [f1Piece] using hYW_eq 1 hz
    dsimp only; rw [ite_eq_right (by omega : ¬ (1 ≤ 0)), ite_eq_left rfl, hY1, zero_add]
    refine (intervalIntegral.integral_congr fun s _ => ?_).trans intervalIntegral.integral_zero
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self]
    have hEq0 : Set.EqOn (f1Piece (f4WeylInteractPrefix BW1 (fun τ => Φ τ 1) (fun τ => Ψ τ 1) YW 0 ((s : ℂ) * τ)) 0)
        (fun w => w.1 0) U := fun w hw => by simpa [f1Piece, f4WeylInteractPrefix] using hYW_eq 0 hw
    have hce : f4ConjDropOp (BW1 ((s : ℂ) * τ)) (Φ ((s : ℂ) * τ) 1) (Ψ ((s : ℂ) * τ) 1) 1
        (f1Piece (f4WeylInteractPrefix BW1 (fun τ => Φ τ 1) (fun τ => Ψ τ 1) YW 0 ((s : ℂ) * τ)) 0) z =
        f4ConjDropOp (BW1 ((s : ℂ) * τ)) (Φ ((s : ℂ) * τ) 1) (Ψ ((s : ℂ) * τ) 1) 1 (fun w => w.1 0) z := by
      unfold f4ConjDropOp f4WeylDropOp f4WeylDiffOp f4MultiSum6 f1MultiSum
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      dsimp only
      rw [s4IterYP_congr _ _ hUopen (fun w hw => hEq0 (show Φ ((s : ℂ) * τ) 1 w ∈ U from hw)) (show Ψ ((s : ℂ) * τ) 1 z ∈ U from hz)]
    rw [hce, hConj_y0 ((s : ℂ) * τ) 1 le_rfl z hz]; simp
  have hV2 : ∀ τ, ∀ z ∈ U, V τ 2 z.1 z.2 = -τ * (z.2 0) ^ (-2 : ℤ) := by
    intro τ z hz
    unfold V f4WeylInteract; conv_lhs => unfold f4WeylInteractPrefix
    have hY2 : YW 2 z.1 z.2 = 0 := by simpa [f1Piece] using hYW_eq 2 hz
    dsimp only; rw [ite_eq_right (by omega : ¬ (2 ≤ 1)), ite_eq_left rfl, hY2, zero_add]
    have hint : (∫ s in (0 : ℝ)..1, τ * ∑ Δ ∈ Finset.Icc 1 2,
          f4ConjDropOp (BW1 ((s : ℂ) * τ)) (Φ ((s : ℂ) * τ) 1) (Ψ ((s : ℂ) * τ) 1) Δ
            (f1Piece (f4WeylInteractPrefix BW1 (fun σ => Φ σ 1) (fun σ => Ψ σ 1) YW 1 ((s : ℂ) * τ)) (2 - Δ)) z) =
        ∫ _s in (0 : ℝ)..1, -(τ * (z.2 0) ^ (-2 : ℤ)) := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
      rw [hIcc, Finset.sum_pair (by omega : (1 : ℕ) ≠ 2)]
      have h1 : f4ConjDropOp (BW1 ((s : ℂ) * τ)) (Φ ((s : ℂ) * τ) 1) (Ψ ((s : ℂ) * τ) 1) 1
          (f1Piece (f4WeylInteractPrefix BW1 (fun σ => Φ σ 1) (fun σ => Ψ σ 1) YW 1 ((s : ℂ) * τ)) (2 - 1)) z = 0 := by
        have hEq1 : Set.EqOn (f1Piece (f4WeylInteractPrefix BW1 (fun σ => Φ σ 1) (fun σ => Ψ σ 1) YW 1 ((s : ℂ) * τ)) 1)
            (fun _ => 0) U := fun w hw =>
          (s4WeylInteractPrefix_stab BW1 (fun σ => Φ σ 1) (fun σ => Ψ σ 1) YW 1 1 le_rfl ((s : ℂ) * τ) w.1 w.2).trans (hV1 _ w hw)
        unfold f4ConjDropOp f4WeylDropOp f4WeylDiffOp f4MultiSum6 f1MultiSum
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
        dsimp only
        rw [s4IterYP_congr _ _ hUopen (fun w hw => hEq1 (show Φ ((s : ℂ) * τ) 1 w ∈ U from hw)) (show Ψ ((s : ℂ) * τ) 1 z ∈ U from hz),
            s4IterYP_zero _ _ hUopen _ (show Ψ ((s : ℂ) * τ) 1 z ∈ U from hz), mul_zero]
      have h2 : f4ConjDropOp (BW1 ((s : ℂ) * τ)) (Φ ((s : ℂ) * τ) 1) (Ψ ((s : ℂ) * τ) 1) 2
          (f1Piece (f4WeylInteractPrefix BW1 (fun σ => Φ σ 1) (fun σ => Ψ σ 1) YW 1 ((s : ℂ) * τ)) (2 - 2)) z =
          -(z.2 0) ^ (-2 : ℤ) := by
        have hEq0 : Set.EqOn (f1Piece (f4WeylInteractPrefix BW1 (fun σ => Φ σ 1) (fun σ => Ψ σ 1) YW 1 ((s : ℂ) * τ)) 0)
            (fun w => w.1 0) U := fun w hw =>
          (s4WeylInteractPrefix_stab BW1 (fun σ => Φ σ 1) (fun σ => Ψ σ 1) YW 1 0 (by omega) ((s : ℂ) * τ) w.1 w.2).trans (hV0 _ w hw)
        have hce : f4ConjDropOp (BW1 ((s : ℂ) * τ)) (Φ ((s : ℂ) * τ) 1) (Ψ ((s : ℂ) * τ) 1) 2
            (f1Piece (f4WeylInteractPrefix BW1 (fun σ => Φ σ 1) (fun σ => Ψ σ 1) YW 1 ((s : ℂ) * τ)) 0) z =
            f4ConjDropOp (BW1 ((s : ℂ) * τ)) (Φ ((s : ℂ) * τ) 1) (Ψ ((s : ℂ) * τ) 1) 2 (fun w => w.1 0) z := by
          unfold f4ConjDropOp f4WeylDropOp f4WeylDiffOp f4MultiSum6 f1MultiSum
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          dsimp only
          rw [s4IterYP_congr _ _ hUopen (fun w hw => hEq0 (show Φ ((s : ℂ) * τ) 1 w ∈ U from hw)) (show Ψ ((s : ℂ) * τ) 1 z ∈ U from hz)]
        rw [hce, hConj_y0 ((s : ℂ) * τ) 2 (by omega) z hz]; simp
      rw [h1, h2, zero_add]; ring
    rw [hint, intervalIntegral.integral_const]; simp
  refine ⟨D_t, Ω_μ, U, H, Φ, Ψ, B, hFlow, hB_ana, hBH, hBskew, h1mem, h1mem, q0, hq0, ?_, ?_⟩
  · -- Degree `0` piece equals `q0.1 0 + 1 ≠ q0.1 0`:
    have hval0 : f4NormalTransportZ (fun τ => B τ 1) (fun τ => Φ τ 1) (fun τ => Ψ τ 1) 0 (f1ZCoordY 0) 1 0 q0.1 q0.2 = 1 := by
      unfold f4NormalTransportZ f1OfDrop f4NormalTransportDrop
      rw [ite_eq_left le_rfl, show (0 - 0 : ℤ).toNat = 0 by rfl]
      unfold f1WeylToNormal f1DropWeylConv f1MultiSum
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, pow_zero,
        f1MultiFact, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.factorial_zero,
        mul_one, Nat.cast_one, inv_one, one_mul, f1IterP, f1IterY, Function.iterate_zero_apply, f1Piece, f4WeylTransport]
      change V 1 0 (Φ 1 1 q0).1 (Φ 1 1 q0).2 = 1
      rw [hV0 1 (Φ 1 1 q0) hq0]; simp [Φ, q0]
    rw [hval0]; simp [q0]
  · -- Degree `-2` piece equals `-1 ≠ 0`:
    have hval2 : f4NormalTransportZ (fun τ => B τ 1) (fun τ => Φ τ 1) (fun τ => Ψ τ 1) 0 (f1ZCoordY 0) 1 (-2) q0.1 q0.2 = -1 := by
      unfold f4NormalTransportZ f1OfDrop f4NormalTransportDrop
      rw [ite_eq_left (by omega : (-2 : ℤ) ≤ 0), show (0 - (-2 : ℤ)).toNat = 2 by omega]
      unfold f1WeylToNormal f1DropWeylConv
      rw [Finset.sum_eq_single 2]
      · simp only [Nat.sub_self, pow_zero, f1MultiSum, zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
          f1MultiFact, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.factorial_zero,
          mul_one, Nat.cast_one, inv_one, one_mul, f1IterP, f1IterY, Function.iterate_zero_apply, f1Piece, f4WeylTransport]
        change V 1 2 (Φ 1 1 q0).1 (Φ 1 1 q0).2 = -1
        rw [hV2 1 (Φ 1 1 q0) hq0]; simp [Φ, q0]
      · intro k hk hne
        have hlt : k < 2 := by have := Finset.mem_range.mp hk; omega
        unfold f1MultiSum
        refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
        set α : Fin 3 → ℕ := ![a0, a1, 2 - k - a0 - a1]
        have hlen : 1 ≤ f4MultiLen α := by
          have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1
          simp only [f4MultiLen, α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
        interval_cases k
        · have hEq : Set.EqOn (f1Piece (f4WeylTransport BW1 (fun τ => Φ τ 1) (fun τ => Ψ τ 1) YW 1) 0)
              (fun z => z.1 0 + 1) U := fun z hz => by
            change V 1 0 (Φ 1 1 z).1 (Φ 1 1 z).2 = z.1 0 + 1
            rw [hV0 1 (Φ 1 1 z) hz]; simp [Φ]
          have h0 : f4IterYP α α (fun z => z.1 0 + 1) q0 = 0 := by
            rw [hIter_y0 1 α α q0 hq0]
            have hne0 : α ≠ 0 := fun h => by rw [h] at hlen; simp [f4MultiLen] at hlen
            rw [ite_eq_right (fun h => hne0 h.1), ite_eq_right (fun h => hne0 h.2)]
          dsimp only; unfold f4IterYP at h0
          rw [show (q0.1, q0.2) = q0 from rfl, s4IterP_congr α hUopen (s4IterY_congr α hUopen hEq) hq0, h0, mul_zero]
        · have hEq : Set.EqOn (f1Piece (f4WeylTransport BW1 (fun τ => Φ τ 1) (fun τ => Ψ τ 1) YW 1) 1)
              (fun _ => 0) U := fun z hz => by
            change V 1 1 (Φ 1 1 z).1 (Φ 1 1 z).2 = 0
            exact hV1 1 (Φ 1 1 z) hz
          dsimp only
          rw [show (q0.1, q0.2) = q0 from rfl, s4IterP_congr α hUopen (s4IterY_congr α hUopen hEq) hq0,
              show f1IterP α (f1IterY α (fun _ => 0)) q0 = 0 from s4IterYP_zero α α hUopen q0 hq0, mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    rw [hval2]; norm_num




/-- Main proof of `T_f_4_transport_inv_v1` (Theorem F.4 Clauses `(6d)–(6f)`). -/
theorem S_f_4_transport_inv_v1_v1
    (hBds : T_f_4_weyl_gevrey_bounds_v1)
    (hStar : T_holo_star_primitive)
    (hOsg : T_holo_osgood) :
    T_f_4_transport_inv_v1 :=
  ⟨fun E _ _ _ D_t Ω_μ U_src U_tgt U_big H Φ Ψ B hFlow hB hBH =>
      ⟨s4Clause6_d hBds hStar hOsg E D_t Ω_μ U_src U_tgt U_big H Φ Ψ B hFlow hB hBH,
       s4Clause6_e1 hBds E D_t Ω_μ U_src U_tgt U_big H Φ Ψ B hFlow hB hBH,
       s4Clause6_e2 hBds hStar hOsg E D_t Ω_μ U_src U_tgt U_big H Φ Ψ B hFlow hB hBH⟩,
   s4Clause6f⟩

end ProjectiveTwistorEinsteinGerms.Cards
