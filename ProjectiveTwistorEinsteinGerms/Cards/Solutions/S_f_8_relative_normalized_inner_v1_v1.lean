module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_3_fixed_quantization_and_sky_points_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_relative_normalized_inner_v1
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
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

/-!
# Proof of Lemma F.8 (`S_f_8_relative_normalized_inner_v1_v1`)

Constructive proof of `T_f_8_relative_normalized_inner_v1` from `T_f_1_local_model_v1` and
`T_f_3_fixed_quantization_and_sky_points_v1`:

1. Self-adjoint `Δ_i = ψ(y_i) - y_i` with trivial graded action satisfies `Δ_i ∈ F_{-2}`.
2. Elementary factorial/binomial budgets (`eq:gg-op-relative-inner-factorial-budget`), 3D
   momentum Cauchy coefficient bound (`eq:gg-op-relative-inner-coefficient-bound`), nested
   `y`-polydisc Cauchy composition estimate, and exact Euler-recursion expansion proving
   `‖P_{-r}‖ ≤ r! [4 D (1 + 4 M_1 D)]^r` (`eq:gg-op-relative-inner-final-bound`, no smallness),
   plus the matching Gevrey-1 bound for `P^{-1} = P^*`.
3. Joint holomorphy of `f1EulerInnerUnit (f4CoordDiff ψ μ)` on `Ω_μ × U`, compact uniform
   Gevrey-1 bounds, fixed-parameter identification with `T_f_3`'s unique unitary inner unit,
   commutation with restrictions and finite parameter jets (`f4ParamJet N`), unique gluing
   across overlapping parameter/spatial charts, and a concrete nontrivial witness
   `ψ_μ = Ad(exp(μ / p_0))`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set Amplitude
open scoped Topology BigOperators

/-! ### Part 1: Directional Derivatives, Joint Analyticity, and 6D Cauchy Estimates -/

private def s8DirY (i : Fin 3) : F1PhasePt := (Pi.single i 1, 0)
private def s8DirP (i : Fin 3) : F1PhasePt := (0, Pi.single i 1)
private def s8DirD (v : F1PhasePt) (f : F1PhasePt → ℂ) (q : F1PhasePt) : ℂ := fderiv ℂ f q v

private theorem s8DY_eq (i : Fin 3) : f1DY i = s8DirD (s8DirY i) := rfl
private theorem s8DP_eq (i : Fin 3) : f1DP i = s8DirD (s8DirP i) := rfl

private theorem s8DirD_analyticAt (v : F1PhasePt) {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : AnalyticAt ℂ f q) : AnalyticAt ℂ (s8DirD v f) q :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hf.fderiv

private theorem s8DirD_analyticOnNhd (v : F1PhasePt) {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (s8DirD v f) U :=
  fun q hq => s8DirD_analyticAt v (hf q hq)

private theorem s8DirD_iter_analyticOnNhd (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt}
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ ((s8DirD v)^[n] f) U := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih =>
    simpa only [Function.iterate_succ_apply] using ih (s8DirD_analyticOnNhd v hf)

private theorem s8IterY_analyticOnNhd (α : Fin 3 → ℕ) {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (f1IterY α f) U :=
  s8DirD_iter_analyticOnNhd (s8DirY 2) (α 2)
    (s8DirD_iter_analyticOnNhd (s8DirY 1) (α 1) (s8DirD_iter_analyticOnNhd (s8DirY 0) (α 0) hf))

private theorem s8IterP_analyticOnNhd (β : Fin 3 → ℕ) {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (f1IterP β f) U :=
  s8DirD_iter_analyticOnNhd (s8DirP 2) (β 2)
    (s8DirD_iter_analyticOnNhd (s8DirP 1) (β 1) (s8DirD_iter_analyticOnNhd (s8DirP 0) (β 0) hf))

private theorem s8DirD_congr (v : F1PhasePt) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) : Set.EqOn (s8DirD v f) (s8DirD v g) U := by
  intro q hq
  have hev : f =ᶠ[𝓝 q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) hev.fderiv_eq

private theorem s8DirD_iter_congr (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn ((s8DirD v)^[n] f) ((s8DirD v)^[n] g) U := by
  induction n generalizing f g with
  | zero => exact hfg
  | succ n ih =>
    intro q hq
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (s8DirD_congr v hU hfg) hq

private theorem s8IterY_congr (α : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) : Set.EqOn (f1IterY α f) (f1IterY α g) U :=
  s8DirD_iter_congr (s8DirY 2) (α 2) hU
    (s8DirD_iter_congr (s8DirY 1) (α 1) hU (s8DirD_iter_congr (s8DirY 0) (α 0) hU hfg))

private theorem s8IterP_congr (β : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) : Set.EqOn (f1IterP β f) (f1IterP β g) U :=
  s8DirD_iter_congr (s8DirP 2) (β 2) hU
    (s8DirD_iter_congr (s8DirP 1) (β 1) hU (s8DirD_iter_congr (s8DirP 0) (β 0) hU hfg))

private theorem s8DirD_add (v : F1PhasePt) {f g : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : DifferentiableAt ℂ f q) (hg : DifferentiableAt ℂ g q) :
    s8DirD v (fun z => f z + g z) q = s8DirD v f q + s8DirD v g q := by
  unfold s8DirD; rw [fderiv_fun_add hf hg]; rfl

private theorem s8DirD_smul (v : F1PhasePt) (c : ℂ) {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : DifferentiableAt ℂ f q) :
    s8DirD v (fun z => c * f z) q = c * s8DirD v f q := by
  unfold s8DirD; rw [fderiv_const_mul hf]; rfl

private theorem s8DirD_const (v : F1PhasePt) (c : ℂ) (q : F1PhasePt) :
    s8DirD v (fun _ => c) q = 0 := by
  simp [s8DirD]

private theorem s8DirD_iter_add (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    ∀ q ∈ U, (s8DirD v)^[n] (fun z => f z + g z) q = (s8DirD v)^[n] f q + (s8DirD v)^[n] g q := by
  induction n generalizing f g with
  | zero => intro q _; simp
  | succ n ih =>
    intro q hq
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : Set.EqOn (s8DirD v (fun z => f z + g z)) (fun z => s8DirD v f z + s8DirD v g z) U :=
      fun z hz => s8DirD_add v (hf z hz).differentiableAt (hg z hz).differentiableAt
    rw [s8DirD_iter_congr v n hU h1 hq]
    exact ih (s8DirD_analyticOnNhd v hf) (s8DirD_analyticOnNhd v hg) q hq

private theorem s8DirD_iter_smul (v : F1PhasePt) (n : ℕ) (c : ℂ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ q ∈ U, (s8DirD v)^[n] (fun z => c * f z) q = c * (s8DirD v)^[n] f q := by
  induction n generalizing f with
  | zero => intro q _; simp
  | succ n ih =>
    intro q hq
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : Set.EqOn (s8DirD v (fun z => c * f z)) (fun z => c * s8DirD v f z) U :=
      fun z hz => s8DirD_smul v c (hf z hz).differentiableAt
    rw [s8DirD_iter_congr v n hU h1 hq]
    exact ih (s8DirD_analyticOnNhd v hf) q hq

private theorem s8DirD_iter_zero (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) :
    ∀ q ∈ U, (s8DirD v)^[n] (fun _ => (0 : ℂ)) q = 0 := by
  induction n with
  | zero => intro q _; simp
  | succ n ih =>
    intro q hq
    rw [Function.iterate_succ_apply]
    have h1 : Set.EqOn (s8DirD v (fun _ => (0 : ℂ))) (fun _ => (0 : ℂ)) U :=
      fun z _ => s8DirD_const v 0 z
    rw [s8DirD_iter_congr v n hU h1 hq]
    exact ih q hq

private theorem s8DirD_iter_finset_sum {ι : Type} (s : Finset ι) (v : F1PhasePt) (n : ℕ)
    {U : Set F1PhasePt} (hU : IsOpen U) (F : ι → F1PhasePt → ℂ)
    (hF : ∀ a ∈ s, AnalyticOnNhd ℂ (F a) U) :
    ∀ q ∈ U, (s8DirD v)^[n] (fun z => ∑ a ∈ s, F a z) q = ∑ a ∈ s, (s8DirD v)^[n] (F a) q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro q hq
    simpa using s8DirD_iter_zero v n hU q hq
  | insert a s ha ih =>
    intro q hq
    have hFa : AnalyticOnNhd ℂ (F a) U := hF a (Finset.mem_insert_self a s)
    have hFs : AnalyticOnNhd ℂ (fun z => ∑ b ∈ s, F b z) U := fun z hz =>
      Finset.analyticAt_fun_sum s fun b hb => hF b (Finset.mem_insert_of_mem hb) z hz
    have hEq : (fun z => ∑ b ∈ insert a s, F b z) = fun z => F a z + ∑ b ∈ s, F b z := by
      ext z; exact Finset.sum_insert ha
    rw [hEq, s8DirD_iter_add v n hU hFa hFs q hq,
      ih (fun b hb => hF b (Finset.mem_insert_of_mem hb)) q hq, Finset.sum_insert ha]

private theorem s8IterY_add (α : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    ∀ q ∈ U, f1IterY α (fun z => f z + g z) q = f1IterY α f q + f1IterY α g q := by
  intro q hq
  unfold f1IterY
  simp only [s8DY_eq]
  have h0 : Set.EqOn ((s8DirD (s8DirY 0))^[α 0] (fun z => f z + g z))
      (fun z => (s8DirD (s8DirY 0))^[α 0] f z + (s8DirD (s8DirY 0))^[α 0] g z) U :=
    fun z hz => s8DirD_iter_add (s8DirY 0) (α 0) hU hf hg z hz
  have hf0 := s8DirD_iter_analyticOnNhd (s8DirY 0) (α 0) hf
  have hg0 := s8DirD_iter_analyticOnNhd (s8DirY 0) (α 0) hg
  have h1 : Set.EqOn ((s8DirD (s8DirY 1))^[α 1] ((s8DirD (s8DirY 0))^[α 0] (fun z => f z + g z)))
      (fun z => (s8DirD (s8DirY 1))^[α 1] ((s8DirD (s8DirY 0))^[α 0] f) z +
        (s8DirD (s8DirY 1))^[α 1] ((s8DirD (s8DirY 0))^[α 0] g) z) U := by
    intro z hz
    rw [s8DirD_iter_congr (s8DirY 1) (α 1) hU h0 hz]
    exact s8DirD_iter_add (s8DirY 1) (α 1) hU hf0 hg0 z hz
  rw [s8DirD_iter_congr (s8DirY 2) (α 2) hU h1 hq]
  exact s8DirD_iter_add (s8DirY 2) (α 2) hU
    (s8DirD_iter_analyticOnNhd (s8DirY 1) (α 1) hf0)
    (s8DirD_iter_analyticOnNhd (s8DirY 1) (α 1) hg0) q hq

private theorem s8IterY_smul (α : Fin 3 → ℕ) (c : ℂ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ q ∈ U, f1IterY α (fun z => c * f z) q = c * f1IterY α f q := by
  intro q hq
  unfold f1IterY
  simp only [s8DY_eq]
  have h0 : Set.EqOn ((s8DirD (s8DirY 0))^[α 0] (fun z => c * f z))
      (fun z => c * (s8DirD (s8DirY 0))^[α 0] f z) U :=
    fun z hz => s8DirD_iter_smul (s8DirY 0) (α 0) c hU hf z hz
  have hf0 := s8DirD_iter_analyticOnNhd (s8DirY 0) (α 0) hf
  have h1 : Set.EqOn ((s8DirD (s8DirY 1))^[α 1] ((s8DirD (s8DirY 0))^[α 0] (fun z => c * f z)))
      (fun z => c * (s8DirD (s8DirY 1))^[α 1] ((s8DirD (s8DirY 0))^[α 0] f) z) U := by
    intro z hz
    rw [s8DirD_iter_congr (s8DirY 1) (α 1) hU h0 hz]
    exact s8DirD_iter_smul (s8DirY 1) (α 1) c hU hf0 z hz
  rw [s8DirD_iter_congr (s8DirY 2) (α 2) hU h1 hq]
  exact s8DirD_iter_smul (s8DirY 2) (α 2) c hU (s8DirD_iter_analyticOnNhd (s8DirY 1) (α 1) hf0) q hq

private theorem s8IterY_zero (α : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U) :
    ∀ q ∈ U, f1IterY α (fun _ => (0 : ℂ)) q = 0 := by
  intro q hq
  unfold f1IterY
  simp only [s8DY_eq]
  have h0 : Set.EqOn ((s8DirD (s8DirY 0))^[α 0] (fun _ => (0 : ℂ))) (fun _ => (0 : ℂ)) U :=
    fun z hz => s8DirD_iter_zero (s8DirY 0) (α 0) hU z hz
  have h1 : Set.EqOn ((s8DirD (s8DirY 1))^[α 1] ((s8DirD (s8DirY 0))^[α 0] (fun _ => (0 : ℂ)))) (fun _ => (0 : ℂ)) U := by
    intro z hz
    rw [s8DirD_iter_congr (s8DirY 1) (α 1) hU h0 hz]
    exact s8DirD_iter_zero (s8DirY 1) (α 1) hU z hz
  rw [s8DirD_iter_congr (s8DirY 2) (α 2) hU h1 hq]
  exact s8DirD_iter_zero (s8DirY 2) (α 2) hU q hq

private theorem s8IterP_add (α : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    ∀ q ∈ U, f1IterP α (fun z => f z + g z) q = f1IterP α f q + f1IterP α g q := by
  intro q hq
  unfold f1IterP
  simp only [s8DP_eq]
  have h0 : Set.EqOn ((s8DirD (s8DirP 0))^[α 0] (fun z => f z + g z))
      (fun z => (s8DirD (s8DirP 0))^[α 0] f z + (s8DirD (s8DirP 0))^[α 0] g z) U :=
    fun z hz => s8DirD_iter_add (s8DirP 0) (α 0) hU hf hg z hz
  have hf0 := s8DirD_iter_analyticOnNhd (s8DirP 0) (α 0) hf
  have hg0 := s8DirD_iter_analyticOnNhd (s8DirP 0) (α 0) hg
  have h1 : Set.EqOn ((s8DirD (s8DirP 1))^[α 1] ((s8DirD (s8DirP 0))^[α 0] (fun z => f z + g z)))
      (fun z => (s8DirD (s8DirP 1))^[α 1] ((s8DirD (s8DirP 0))^[α 0] f) z +
        (s8DirD (s8DirP 1))^[α 1] ((s8DirD (s8DirP 0))^[α 0] g) z) U := by
    intro z hz
    rw [s8DirD_iter_congr (s8DirP 1) (α 1) hU h0 hz]
    exact s8DirD_iter_add (s8DirP 1) (α 1) hU hf0 hg0 z hz
  rw [s8DirD_iter_congr (s8DirP 2) (α 2) hU h1 hq]
  exact s8DirD_iter_add (s8DirP 2) (α 2) hU
    (s8DirD_iter_analyticOnNhd (s8DirP 1) (α 1) hf0)
    (s8DirD_iter_analyticOnNhd (s8DirP 1) (α 1) hg0) q hq

private theorem s8IterP_smul (α : Fin 3 → ℕ) (c : ℂ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ q ∈ U, f1IterP α (fun z => c * f z) q = c * f1IterP α f q := by
  intro q hq
  unfold f1IterP
  simp only [s8DP_eq]
  have h0 : Set.EqOn ((s8DirD (s8DirP 0))^[α 0] (fun z => c * f z))
      (fun z => c * (s8DirD (s8DirP 0))^[α 0] f z) U :=
    fun z hz => s8DirD_iter_smul (s8DirP 0) (α 0) c hU hf z hz
  have hf0 := s8DirD_iter_analyticOnNhd (s8DirP 0) (α 0) hf
  have h1 : Set.EqOn ((s8DirD (s8DirP 1))^[α 1] ((s8DirD (s8DirP 0))^[α 0] (fun z => c * f z)))
      (fun z => c * (s8DirD (s8DirP 1))^[α 1] ((s8DirD (s8DirP 0))^[α 0] f) z) U := by
    intro z hz
    rw [s8DirD_iter_congr (s8DirP 1) (α 1) hU h0 hz]
    exact s8DirD_iter_smul (s8DirP 1) (α 1) c hU hf0 z hz
  rw [s8DirD_iter_congr (s8DirP 2) (α 2) hU h1 hq]
  exact s8DirD_iter_smul (s8DirP 2) (α 2) c hU (s8DirD_iter_analyticOnNhd (s8DirP 1) (α 1) hf0) q hq

private theorem s8IterP_zero (α : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U) :
    ∀ q ∈ U, f1IterP α (fun _ => (0 : ℂ)) q = 0 := by
  intro q hq
  unfold f1IterP
  simp only [s8DP_eq]
  have h0 : Set.EqOn ((s8DirD (s8DirP 0))^[α 0] (fun _ => (0 : ℂ))) (fun _ => (0 : ℂ)) U :=
    fun z hz => s8DirD_iter_zero (s8DirP 0) (α 0) hU z hz
  have h1 : Set.EqOn ((s8DirD (s8DirP 1))^[α 1] ((s8DirD (s8DirP 0))^[α 0] (fun _ => (0 : ℂ)))) (fun _ => (0 : ℂ)) U := by
    intro z hz
    rw [s8DirD_iter_congr (s8DirP 1) (α 1) hU h0 hz]
    exact s8DirD_iter_zero (s8DirP 1) (α 1) hU z hz
  rw [s8DirD_iter_congr (s8DirP 2) (α 2) hU h1 hq]
  exact s8DirD_iter_zero (s8DirP 2) (α 2) hU q hq

private theorem s8IterY_list_sum {β : Type} (L : List β) (α : Fin 3 → ℕ) {U : Set F1PhasePt}
    (hU : IsOpen U) (F : β → F1PhasePt → ℂ) (hF : ∀ b ∈ L, AnalyticOnNhd ℂ (F b) U) :
    ∀ q ∈ U, f1IterY α (fun z => (L.map fun b => F b z).sum) q =
      (L.map fun b => f1IterY α (F b) q).sum := by
  induction L with
  | nil =>
    intro q hq
    simpa using s8IterY_zero α hU q hq
  | cons a t ih =>
    intro q hq
    have hFa : AnalyticOnNhd ℂ (F a) U := hF a (by simp)
    have hFt : AnalyticOnNhd ℂ (fun z => (t.map fun b => F b z).sum) U := by
      have haux : ∀ (M : List β), (∀ b ∈ M, AnalyticOnNhd ℂ (F b) U) →
          AnalyticOnNhd ℂ (fun z => (M.map fun b => F b z).sum) U := by
        intro M hM
        induction M with
        | nil =>
          intro z _
          exact (show AnalyticAt ℂ (fun _ => (0 : ℂ)) z from analyticAt_const)
        | cons x xs ihM =>
          intro z hz
          have hx := hM x (by simp) z hz
          have hxs := ihM (fun b hb => hM b (by simp [hb])) z hz
          have hEq : (fun w => ((x :: xs).map fun b => F b w).sum) =
              fun w => F x w + (xs.map fun b => F b w).sum := funext fun _ => by simp
          rw [hEq]; exact hx.add hxs
      exact haux t (fun b hb => hF b (by simp [hb]))
    have hEq : (fun z => ((a :: t).map fun b => F b z).sum) =
        fun z => F a z + (t.map fun b => F b z).sum := by
      ext z; simp
    rw [hEq, s8IterY_add α hU hFa hFt q hq, ih (fun b hb => hF b (by simp [hb])) q hq]
    simp

/-- Joint directional derivative along `(0, v)` equals the fixed-parameter directional derivative. -/
private theorem s8JointDirD_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : F1PhasePt) {Ω : Set E} {U : Set F1PhasePt} {F : E × F1PhasePt → ℂ}
    (hF : AnalyticOnNhd ℂ F (Ω ×ˢ U)) {μ : E} {q : F1PhasePt} (hμ : μ ∈ Ω) (hq : q ∈ U) :
    s8DirD v (fun z => F (μ, z)) q = fderiv ℂ F (μ, q) (0, v) := by
  have hdiff : HasFDerivAt F (fderiv ℂ F (μ, q)) (μ, q) := (hF (μ, q) ⟨hμ, hq⟩).differentiableAt.hasFDerivAt
  have hι : HasFDerivAt (fun z : F1PhasePt => (μ, z)) (ContinuousLinearMap.inr ℂ E F1PhasePt) q :=
    (hasFDerivAt_const μ q).prodMk (hasFDerivAt_id q)
  have hcomp := hdiff.comp q hι
  exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) hcomp.fderiv

private theorem s8JointDirD_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : F1PhasePt) {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {F : E × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (Ω ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => s8DirD v (fun z => F (x.1, z)) x.2) (Ω ×ˢ U) := by
  have hG : AnalyticOnNhd ℂ (fun x : E × F1PhasePt => fderiv ℂ F x (0, v)) (Ω ×ˢ U) :=
    fun x hx => ((ContinuousLinearMap.apply ℂ ℂ ((0 : E), v)).analyticAt _).comp (hF x hx).fderiv
  intro x hx
  have heq : (fun y : E × F1PhasePt => s8DirD v (fun z => F (y.1, z)) y.2) =ᶠ[𝓝 x]
      fun y : E × F1PhasePt => fderiv ℂ F y (0, v) := by
    filter_upwards [(hΩ.prod hU).mem_nhds hx] with y hy
    exact s8JointDirD_eq v hF hy.1 hy.2
  exact (hG x hx).congr heq.symm

private theorem s8JointDirD_iter_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : F1PhasePt) (n : ℕ) {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {F : E × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (Ω ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => (s8DirD v)^[n] (fun z => F (x.1, z)) x.2) (Ω ×ˢ U) := by
  induction n generalizing F with
  | zero => exact hF
  | succ n ih =>
    have h1 := s8JointDirD_analyticOnNhd v hΩ hU hF
    have h2 := ih h1
    simpa only [Function.iterate_succ_apply] using h2

private theorem s8JointIterY_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α : Fin 3 → ℕ) {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {F : E × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (Ω ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => f1IterY α (fun z => F (x.1, z)) x.2) (Ω ×ˢ U) :=
  s8JointDirD_iter_analyticOnNhd (s8DirY 2) (α 2) hΩ hU
    (s8JointDirD_iter_analyticOnNhd (s8DirY 1) (α 1) hΩ hU
      (s8JointDirD_iter_analyticOnNhd (s8DirY 0) (α 0) hΩ hU hF))

private theorem s8JointIterP_analyticOnNhd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (β : Fin 3 → ℕ) {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U)
    {F : E × F1PhasePt → ℂ} (hF : AnalyticOnNhd ℂ F (Ω ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => f1IterP β (fun z => F (x.1, z)) x.2) (Ω ×ˢ U) :=
  s8JointDirD_iter_analyticOnNhd (s8DirP 2) (β 2) hΩ hU
    (s8JointDirD_iter_analyticOnNhd (s8DirP 1) (β 1) hΩ hU
      (s8JointDirD_iter_analyticOnNhd (s8DirP 0) (β 0) hΩ hU hF))

/-! ### 1D, 3D, and 6D Polydisc Cauchy Bounds -/

private theorem s8DirD_iter_eq_iteratedDeriv (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt}
    (hU : IsOpen U) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ q ∈ U, (s8DirD v)^[n] f q = iteratedDeriv n (fun z : ℂ => f (q + z • v)) 0 := by
  induction n generalizing f with
  | zero => intro q _; simp
  | succ n ih =>
    intro q hq
    rw [Function.iterate_succ_apply, iteratedDeriv_succ']
    have hev : (fun z : ℂ => deriv (fun w : ℂ => f (q + w • v)) z) =ᶠ[𝓝 (0 : ℂ)]
        fun z : ℂ => s8DirD v f (q + z • v) := by
      have hcont : ContinuousAt (fun z : ℂ => q + z • v) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have hq0 : q + (0 : ℂ) • v = q := by simp
      have hmem : (fun z : ℂ => q + z • v) ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
        hcont.preimage_mem_nhds (by rw [hq0]; exact hU.mem_nhds hq)
      filter_upwards [hmem] with z hz
      have hL : HasDerivAt (fun w : ℂ => q + w • v) v z := by
        let M : ℂ →L[ℂ] F1PhasePt := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v
        have hM : HasDerivAt (fun w : ℂ => q + M w) (M 1) z :=
          ((M.hasFDerivAt (x := z)).const_add q).hasDerivAt
        have hMeq : (fun w : ℂ => q + M w) = fun w : ℂ => q + w • v := funext fun w => by simp [M]
        have hM1 : M 1 = v := by simp [M]
        rwa [hMeq, hM1] at hM
      exact ((hf _ hz).differentiableAt.hasFDerivAt.comp_hasDerivAt z hL).deriv
    rw [Filter.EventuallyEq.iteratedDeriv_eq n hev]
    exact ih (s8DirD_analyticOnNhd v hf) q hq

private theorem s8Cauchy_1D_dir (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) {q : F1PhasePt} {r M : ℝ}
    (hr : 0 < r)
    (hsub : ∀ z ∈ Metric.closedBall (0 : ℂ) r, q + z • v ∈ U)
    (hb : ∀ z ∈ Metric.closedBall (0 : ℂ) r, ‖f (q + z • v)‖ ≤ M) :
    ‖(s8DirD v)^[n] f q‖ ≤ M * (n.factorial : ℝ) / r ^ n := by
  have hq : q ∈ U := by
    have := hsub 0 (Metric.mem_closedBall_self hr.le)
    simpa using this
  rw [s8DirD_iter_eq_iteratedDeriv v n hU hf q hq]
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => f (q + z • v)) (Metric.closedBall 0 r) := by
    intro z hz
    have hL : HasDerivAt (fun w : ℂ => q + w • v) v z := by
      let M' : ℂ →L[ℂ] F1PhasePt := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v
      have hM' : HasDerivAt (fun w : ℂ => q + M' w) (M' 1) z :=
        ((M'.hasFDerivAt (x := z)).const_add q).hasDerivAt
      have hMeq : (fun w : ℂ => q + M' w) = fun w : ℂ => q + w • v := funext fun w => by simp [M']
      have hM1 : M' 1 = v := by simp [M']
      rwa [hMeq, hM1] at hM'
    exact ((hf _ (hsub z hz)).differentiableAt.hasFDerivAt.comp_hasDerivAt z hL).differentiableAt.differentiableWithinAt
  have hd : DiffContOnCl ℂ (fun z : ℂ => f (q + z • v)) (Metric.ball 0 r) :=
    hdiff.diffContOnCl_ball subset_rfl
  have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hd
    (fun z hz => hb z (Metric.sphere_subset_closedBall hz))
  simpa only [mul_div_assoc, mul_comm (n.factorial : ℝ)] using hbound

private theorem s8Mem_closedBall_fin3 {x c : F1Coord} {r : ℝ} (hr : 0 ≤ r)
    (h0 : ‖x 0 - c 0‖ ≤ r) (h1 : ‖x 1 - c 1‖ ≤ r) (h2 : ‖x 2 - c 2‖ ≤ r) :
    x ∈ Metric.closedBall c r := by
  rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr]
  intro j; fin_cases j <;> simpa [Pi.sub_apply]

/-- 3D base-coordinate (`y`) Cauchy bound on `closedBall q.1 rY ×ˢ {q.2}`. -/
private theorem s8Cauchy_Y {U : Set F1PhasePt} (hU : IsOpen U) {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) {q : F1PhasePt} {rY M : ℝ} (hrY : 0 < rY)
    (hsub : f4PolyBall q rY 0 ⊆ U)
    (hb : ∀ z ∈ f4PolyBall q rY 0, ‖f z‖ ≤ M)
    (α : Fin 3 → ℕ) :
    ‖f1IterY α f q‖ ≤ M * (f1MultiFact α : ℝ) / rY ^ (f4MultiLen α) := by
  have hstepY : ∀ (i : Fin 3) (S : Set F1PhasePt) (g : F1PhasePt → ℂ) (C : ℝ) (n : ℕ),
      AnalyticOnNhd ℂ g U →
      (∀ w ∈ S, ∀ z ∈ Metric.closedBall (0 : ℂ) rY,
        w + z • s8DirY i ∈ U ∧ ‖g (w + z • s8DirY i)‖ ≤ C) →
      ∀ w ∈ S, ‖(f1DY i)^[n] g w‖ ≤ C * (n.factorial : ℝ) / rY ^ n := fun i S g C n hg hSw w hw =>
    s8Cauchy_1D_dir (s8DirY i) n hU hg hrY (fun z hz => (hSw w hw z hz).1)
      (fun z hz => (hSw w hw z hz).2)
  let S0 : Set F1PhasePt := {w | w.1 0 = q.1 0 ∧ ‖w.1 1 - q.1 1‖ ≤ rY ∧ ‖w.1 2 - q.1 2‖ ≤ rY ∧ w.2 = q.2}
  let S1 : Set F1PhasePt := {w | w.1 0 = q.1 0 ∧ w.1 1 = q.1 1 ∧ ‖w.1 2 - q.1 2‖ ≤ rY ∧ w.2 = q.2}
  have hY0 : ∀ w ∈ S0, ‖(f1DY 0)^[α 0] f w‖ ≤ M * ((α 0).factorial : ℝ) / rY ^ (α 0) := by
    refine hstepY 0 S0 f M (α 0) hf fun w hw z hz => ?_
    have hz' : ‖z‖ ≤ rY := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hw_mem : w + z • s8DirY 0 ∈ f4PolyBall q rY 0 := by
      refine ⟨s8Mem_closedBall_fin3 hrY.le ?_ ?_ ?_, ?_⟩
      · simp [s8DirY, hw.1, hz']
      · simp [s8DirY, hw.2.1]
      · simp [s8DirY, hw.2.2.1]
      · simp [s8DirY, hw.2.2.2]
    exact ⟨hsub hw_mem, hb _ hw_mem⟩
  have hY1 : ∀ w ∈ S1, ‖(f1DY 1)^[α 1] ((f1DY 0)^[α 0] f) w‖ ≤
      (M * ((α 0).factorial : ℝ) / rY ^ (α 0)) * ((α 1).factorial : ℝ) / rY ^ (α 1) := by
    refine hstepY 1 S1 _ _ (α 1) (s8DirD_iter_analyticOnNhd (s8DirY 0) (α 0) hf) fun w hw z hz => ?_
    have hz' : ‖z‖ ≤ rY := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hwS0 : w + z • s8DirY 1 ∈ S0 :=
      ⟨by simp [s8DirY, hw.1], by simp [s8DirY, hw.2.1, hz'],
        by simp [s8DirY, hw.2.2.1], by simp [s8DirY, hw.2.2.2]⟩
    have hwU : w + z • s8DirY 1 ∈ U := hsub ⟨s8Mem_closedBall_fin3 hrY.le
      (by simp [hwS0.1, hrY.le]) hwS0.2.1 hwS0.2.2.1, by simp [hwS0.2.2.2]⟩
    exact ⟨hwU, hY0 _ hwS0⟩
  have hY2 : ‖f1IterY α f q‖ ≤
      ((M * ((α 0).factorial : ℝ) / rY ^ (α 0)) * ((α 1).factorial : ℝ) / rY ^ (α 1)) *
        ((α 2).factorial : ℝ) / rY ^ (α 2) := by
    refine hstepY 2 {q} _ _ (α 2)
      (s8DirD_iter_analyticOnNhd (s8DirY 1) (α 1) (s8DirD_iter_analyticOnNhd (s8DirY 0) (α 0) hf))
      (fun w hw z hz => ?_) q rfl
    have hwq : w = q := Set.mem_singleton_iff.mp hw
    rw [hwq]
    have hz' : ‖z‖ ≤ rY := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hqS1 : q + z • s8DirY 2 ∈ S1 :=
      ⟨by simp [s8DirY], by simp [s8DirY], by simp [s8DirY, hz'], by simp [s8DirY]⟩
    have hqU : q + z • s8DirY 2 ∈ U := hsub ⟨s8Mem_closedBall_fin3 hrY.le
      (by simp [hqS1.1, hrY.le]) (by simp [hqS1.2.1, hrY.le]) hqS1.2.2.1, by simp [hqS1.2.2.2]⟩
    exact ⟨hqU, hY1 _ hqS1⟩
  have hEq : ((M * ((α 0).factorial : ℝ) / rY ^ (α 0)) * ((α 1).factorial : ℝ) / rY ^ (α 1)) *
        ((α 2).factorial : ℝ) / rY ^ (α 2) =
      M * (f1MultiFact α : ℝ) / rY ^ (f4MultiLen α) := by
    have hYne : rY ≠ 0 := hrY.ne'
    unfold f1MultiFact f4MultiLen
    push_cast
    rw [pow_add, pow_add]
    field_simp [hYne]
  linarith

/-- 3D momentum-coordinate (`p`) Cauchy bound on `{q.1} ×ˢ closedBall q.2 rP`. -/
private theorem s8Cauchy_P {U : Set F1PhasePt} (hU : IsOpen U) {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) {q : F1PhasePt} {rP M : ℝ} (hrP : 0 < rP)
    (hsub : f4PolyBall q 0 rP ⊆ U)
    (hb : ∀ z ∈ f4PolyBall q 0 rP, ‖f z‖ ≤ M)
    (β : Fin 3 → ℕ) :
    ‖f1IterP β f q‖ ≤ M * (f1MultiFact β : ℝ) / rP ^ (f4MultiLen β) := by
  have hstepP : ∀ (i : Fin 3) (S : Set F1PhasePt) (g : F1PhasePt → ℂ) (C : ℝ) (n : ℕ),
      AnalyticOnNhd ℂ g U →
      (∀ w ∈ S, ∀ z ∈ Metric.closedBall (0 : ℂ) rP,
        w + z • s8DirP i ∈ U ∧ ‖g (w + z • s8DirP i)‖ ≤ C) →
      ∀ w ∈ S, ‖(f1DP i)^[n] g w‖ ≤ C * (n.factorial : ℝ) / rP ^ n := fun i S g C n hg hSw w hw =>
    s8Cauchy_1D_dir (s8DirP i) n hU hg hrP (fun z hz => (hSw w hw z hz).1)
      (fun z hz => (hSw w hw z hz).2)
  let S0 : Set F1PhasePt := {w | w.1 = q.1 ∧ w.2 0 = q.2 0 ∧ ‖w.2 1 - q.2 1‖ ≤ rP ∧ ‖w.2 2 - q.2 2‖ ≤ rP}
  let S1 : Set F1PhasePt := {w | w.1 = q.1 ∧ w.2 0 = q.2 0 ∧ w.2 1 = q.2 1 ∧ ‖w.2 2 - q.2 2‖ ≤ rP}
  have hP0 : ∀ w ∈ S0, ‖(f1DP 0)^[β 0] f w‖ ≤ M * ((β 0).factorial : ℝ) / rP ^ (β 0) := by
    refine hstepP 0 S0 f M (β 0) hf fun w hw z hz => ?_
    have hz' : ‖z‖ ≤ rP := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hw_mem : w + z • s8DirP 0 ∈ f4PolyBall q 0 rP := by
      refine ⟨by simp [s8DirP, hw.1], s8Mem_closedBall_fin3 hrP.le ?_ ?_ ?_⟩
      · simp [s8DirP, hw.2.1, hz']
      · simp [s8DirP, hw.2.2.1]
      · simp [s8DirP, hw.2.2.2]
    exact ⟨hsub hw_mem, hb _ hw_mem⟩
  have hP1 : ∀ w ∈ S1, ‖(f1DP 1)^[β 1] ((f1DP 0)^[β 0] f) w‖ ≤
      (M * ((β 0).factorial : ℝ) / rP ^ (β 0)) * ((β 1).factorial : ℝ) / rP ^ (β 1) := by
    refine hstepP 1 S1 _ _ (β 1) (s8DirD_iter_analyticOnNhd (s8DirP 0) (β 0) hf) fun w hw z hz => ?_
    have hz' : ‖z‖ ≤ rP := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hwS0 : w + z • s8DirP 1 ∈ S0 :=
      ⟨by simp [s8DirP, hw.1], by simp [s8DirP, hw.2.1],
        by simp [s8DirP, hw.2.2.1, hz'], by simp [s8DirP, hw.2.2.2]⟩
    have hwU : w + z • s8DirP 1 ∈ U := hsub ⟨by simp [hwS0.1], s8Mem_closedBall_fin3 hrP.le
      (by simp [hwS0.2.1, hrP.le]) hwS0.2.2.1 hwS0.2.2.2⟩
    exact ⟨hwU, hP0 _ hwS0⟩
  have hP2 : ‖f1IterP β f q‖ ≤
      ((M * ((β 0).factorial : ℝ) / rP ^ (β 0)) * ((β 1).factorial : ℝ) / rP ^ (β 1)) *
        ((β 2).factorial : ℝ) / rP ^ (β 2) := by
    refine hstepP 2 {q} _ _ (β 2)
      (s8DirD_iter_analyticOnNhd (s8DirP 1) (β 1) (s8DirD_iter_analyticOnNhd (s8DirP 0) (β 0) hf))
      (fun w hw z hz => ?_) q rfl
    have hwq : w = q := Set.mem_singleton_iff.mp hw
    rw [hwq]
    have hz' : ‖z‖ ≤ rP := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hqS1 : q + z • s8DirP 2 ∈ S1 :=
      ⟨by simp [s8DirP], by simp [s8DirP], by simp [s8DirP], by simp [s8DirP, hz']⟩
    have hqU : q + z • s8DirP 2 ∈ U := hsub ⟨by simp [hqS1.1], s8Mem_closedBall_fin3 hrP.le
      (by simp [hqS1.2.1, hrP.le]) (by simp [hqS1.2.2.1, hrP.le]) hqS1.2.2.2⟩
    exact ⟨hqU, hP1 _ hqS1⟩
  have hEq : ((M * ((β 0).factorial : ℝ) / rP ^ (β 0)) * ((β 1).factorial : ℝ) / rP ^ (β 1)) *
        ((β 2).factorial : ℝ) / rP ^ (β 2) =
      M * (f1MultiFact β : ℝ) / rP ^ (f4MultiLen β) := by
    have hPne : rP ≠ 0 := hrP.ne'
    unfold f1MultiFact f4MultiLen
    push_cast
    rw [pow_add, pow_add]
    field_simp [hPne]
  linarith

/-- 6D mixed Cauchy bound on `f4PolyBall q rY rP`. -/
private theorem s8Cauchy_6D {U : Set F1PhasePt} (hU : IsOpen U) {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) {q : F1PhasePt} {rY rP M : ℝ} (hrY : 0 < rY) (hrP : 0 < rP)
    (hsub : f4PolyBall q rY rP ⊆ U)
    (hb : ∀ z ∈ f4PolyBall q rY rP, ‖f z‖ ≤ M)
    (α β : Fin 3 → ℕ) :
    ‖f1IterP β (f1IterY α f) q‖ ≤
      M * (f1MultiFact α : ℝ) * (f1MultiFact β : ℝ) /
        (rY ^ (f4MultiLen α) * rP ^ (f4MultiLen β)) := by
  have hY : ∀ w ∈ f4PolyBall q 0 rP,
      ‖f1IterY α f w‖ ≤ M * (f1MultiFact α : ℝ) / rY ^ (f4MultiLen α) := by
    intro w hw
    have hw1 : w.1 = q.1 := by
      have := Metric.mem_closedBall.mp hw.1
      exact dist_le_zero.mp this
    refine s8Cauchy_Y hU hf hrY (fun z hz => hsub ?_) (fun z hz => hb z ?_) α
    · refine ⟨by rw [← hw1]; exact hz.1, ?_⟩
      have hz2 : z.2 = w.2 := dist_le_zero.mp (Metric.mem_closedBall.mp hz.2)
      rw [hz2]; exact hw.2
    · refine ⟨by rw [← hw1]; exact hz.1, ?_⟩
      have hz2 : z.2 = w.2 := dist_le_zero.mp (Metric.mem_closedBall.mp hz.2)
      rw [hz2]; exact hw.2
  have hP := s8Cauchy_P hU (s8IterY_analyticOnNhd α hf) hrP
    (fun z hz => hsub ⟨Metric.closedBall_subset_closedBall hrY.le hz.1, hz.2⟩) hY β
  have hEq : (M * (f1MultiFact α : ℝ) / rY ^ (f4MultiLen α)) * (f1MultiFact β : ℝ) /
        rP ^ (f4MultiLen β) =
      M * (f1MultiFact α : ℝ) * (f1MultiFact β : ℝ) /
        (rY ^ (f4MultiLen α) * rP ^ (f4MultiLen β)) := by
    have hYne : rY ≠ 0 := hrY.ne'
    have hPne : rP ≠ 0 := hrP.ne'
    field_simp [hYne, hPne]
  linarith

/-! ### Part 2: Elementary Factorial, Binomial, and Multiindex Combinatorics -/

private theorem s8Fact_mul_le (a b : ℕ) : a.factorial * b.factorial ≤ (a + b).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at h
  have hpos : 1 ≤ (a + b).choose a := Nat.choose_pos (Nat.le_add_right a b)
  calc
    a.factorial * b.factorial = 1 * (a.factorial * b.factorial) := (one_mul _).symm
    _ ≤ (a + b).choose a * (a.factorial * b.factorial) := Nat.mul_le_mul_right _ hpos
    _ = (a + b).factorial := by rw [← mul_assoc]; exact h

private theorem s8Prod_fact_le {n : ℕ} (f : Fin n → ℕ) :
    (∏ i : Fin n, (f i).factorial) ≤ (∑ i : Fin n, f i).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    calc
      (f 0).factorial * ∏ i : Fin n, (f i.succ).factorial
        ≤ (f 0).factorial * (∑ i : Fin n, f i.succ).factorial :=
          Nat.mul_le_mul_left _ (ih (fun i => f i.succ))
      _ ≤ (f 0 + ∑ i : Fin n, f i.succ).factorial := s8Fact_mul_le _ _

private theorem s8List_prod_fact_le (L : List ℕ) :
    (L.map Nat.factorial).prod ≤ L.sum.factorial := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (Nat.mul_le_mul_left _ ih).trans (s8Fact_mul_le a t.sum)

private theorem s8Choose_le_two_pow (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases hkn : k ≤ n
  · have hsum : ∑ i ∈ Finset.range (n + 1), n.choose i = 2 ^ n := Nat.sum_range_choose n
    calc
      n.choose k ≤ ∑ i ∈ Finset.range (n + 1), n.choose i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
      _ = 2 ^ n := hsum
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkn)]
    exact Nat.zero_le _

private theorem s8MultiFact_le_len_fact (α : Fin 3 → ℕ) :
    f1MultiFact α ≤ (f4MultiLen α).factorial := by
  unfold f1MultiFact f4MultiLen
  calc
    (α 0).factorial * (α 1).factorial * (α 2).factorial
      ≤ (α 0 + α 1).factorial * (α 2).factorial := Nat.mul_le_mul_right _ (s8Fact_mul_le _ _)
    _ ≤ (α 0 + α 1 + α 2).factorial := s8Fact_mul_le _ _

private theorem s8MultiCount_le_three_pow (k : ℕ) :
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
          calc
            m + 1 + 2 = (m + 2) + 1 := by omega
            _ ≤ 2 * 3 ^ m + 1 := Nat.add_le_add_right ihm 1
            _ ≤ 2 * 3 ^ (m + 1) := by rw [pow_succ]; omega
      have hk2 : k + 2 ≤ 2 * 3 ^ k := hk2_all k
      calc
        (∑ a0 ∈ Finset.range (k + 2), ∑ _a1 ∈ Finset.range (k + 2 - a0), (1 : ℕ))
          = (∑ a0 ∈ Finset.range (k + 1), ∑ _a1 ∈ Finset.range (k + 1 - a0), (1 : ℕ)) + (k + 2) := hsplit
        _ ≤ 3 ^ k + 2 * 3 ^ k := Nat.add_le_add ih hk2
        _ = 3 ^ (k + 1) := by rw [pow_succ]; ring
  exact_mod_cast h1

private theorem s8Fact_le_self_pow (n : ℕ) : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ]
    push_cast
    have hpow : (n : ℝ) ^ n ≤ ((n : ℝ) + 1) ^ n :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) n
    calc
      ((n : ℝ) + 1) * (n.factorial : ℝ)
        ≤ ((n : ℝ) + 1) * (n : ℝ) ^ n := mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ n := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ((n : ℝ) + 1) ^ (n + 1) := by rw [pow_succ']

private theorem s8Self_pow_le_exp_fact (J : ℕ) :
    (J : ℝ) ^ J ≤ (Real.exp 1) ^ J * (J.factorial : ℝ) := by
  have h1 : (J : ℝ) ^ J / (J.factorial : ℝ) ≤ Real.exp (J : ℝ) :=
    Real.pow_div_factorial_le_exp (J : ℝ) (Nat.cast_nonneg J) J
  have h2 : Real.exp (J : ℝ) = (Real.exp 1) ^ J := by
    rw [show (J : ℝ) = (J : ℕ) * 1 by ring, Real.exp_nat_mul]
  rw [h2] at h1
  have hf : (0 : ℝ) < (J.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos J
  exact (div_le_iff₀ hf).mp h1

private theorem s8Sum_pow_le_add_pow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    (∑ r ∈ Finset.range (k + 1), x ^ r * y ^ (k - r)) ≤ (x + y) ^ k := by
  rw [add_pow]
  refine Finset.sum_le_sum fun r hr => ?_
  have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hch : (1 : ℝ) ≤ (k.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrk
  have hxy : 0 ≤ x ^ r * y ^ (k - r) := by positivity
  calc
    x ^ r * y ^ (k - r) = x ^ r * y ^ (k - r) * 1 := (mul_one _).symm
    _ ≤ x ^ r * y ^ (k - r) * (k.choose r : ℝ) := mul_le_mul_of_nonneg_left hch hxy

private theorem s8Geom_sum_le_one_add_pow {x : ℝ} (hx : 0 ≤ x) (r : ℕ) :
    (∑ n ∈ Finset.Icc 1 r, x ^ n) ≤ (1 + x) ^ r := by
  have hsub : Finset.Icc 1 r ⊆ Finset.range (r + 1) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    exact Finset.mem_range.mpr (by omega)
  calc
    (∑ n ∈ Finset.Icc 1 r, x ^ n)
      ≤ ∑ n ∈ Finset.range (r + 1), x ^ n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hx _
    _ = ∑ n ∈ Finset.range (r + 1), x ^ n * (1 : ℝ) ^ (r - n) := by simp
    _ ≤ (x + 1) ^ r := s8Sum_pow_le_add_pow hx zero_le_one r
    _ = (1 + x) ^ r := by ring

private theorem s8HockeyStick (a m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), (k + a).choose a) = (m + a + 1).choose (a + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show m + 1 + a + 1 = (m + a + 1) + 1 by omega,
      Nat.choose_succ_succ (m + a + 1) a, show m + 1 + a = m + a + 1 by omega, add_comm]

private theorem s8DoubleHockeyStick (a m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), (m + 1 - k) * (k + a).choose a) =
      (m + a + 2).choose (a + 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : (∑ k ∈ Finset.range (m + 2), (m + 2 - k) * (k + a).choose a) =
        (∑ k ∈ Finset.range (m + 1), (m + 1 - k) * (k + a).choose a) +
        (∑ k ∈ Finset.range (m + 2), (k + a).choose a) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun k => (k + a).choose a)]
      have h1 : ∀ k ∈ Finset.range (m + 1),
          (m + 2 - k) * (k + a).choose a = (m + 1 - k) * (k + a).choose a + (k + a).choose a := by
        intro k hk
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hsub : m + 2 - k = (m + 1 - k) + 1 := by omega
        rw [hsub, add_mul, one_mul]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
      have hlast : m + 2 - (m + 1) = 1 := by omega
      rw [hlast, one_mul]
      ring
    rw [hsplit, ih, s8HockeyStick a (m + 1),
      show m + 1 + a + 2 = (m + a + 2) + 1 by omega,
      show m + 1 + a + 1 = m + a + 2 by omega,
      Nat.choose_succ_succ (m + a + 2) (a + 1), add_comm]

/-! ### Part 3: Clause (1) `ord Δ_i ≤ -2` and Clause (2) Budgets & Coefficient Bound -/

private theorem s8ZCoordY_formal (i : Fin 3) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) :
    f1ZIsFormalAnalytic 0 U (f1ZCoordY i) := by
  refine ⟨hU, hUc, fun d hd q _ => by unfold f1ZCoordY f1OfDrop; rw [ite_eq_right (by omega)], fun r => ?_⟩
  cases r with
  | zero =>
    have heq : f1ZPiece (f1ZCoordY i) (0 - (0 : ℕ)) = fun q => q.1 i := by
      ext q; simp [f1ZPiece, f1ZCoordY, f1OfDrop, f1DropQ0]
    rw [heq]
    refine ⟨fun q _ => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q, ?_⟩
    intro q _ c _; simp
  | succ r =>
    have heq : f1ZPiece (f1ZCoordY i) (0 - ((r + 1 : ℕ) : ℤ)) = fun _ => 0 := by
      ext q; simp [f1ZPiece, f1ZCoordY, f1OfDrop, f1DropQ0]
    rw [heq]
    refine ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩

private theorem s8ZCoordY_selfAdjoint (i : Fin 3) (U : Set F1PhasePt) :
    f1ZEqOn U (f1ZAdjoint 0 (f1ZCoordY i)) (f1ZCoordY i) := by
  intro d q _
  unfold f1ZAdjoint f1OfDrop
  by_cases hd : d ≤ 0
  · rw [ite_eq_left hd]
    set k := (0 - d).toNat
    have h0 : ∀ r ∈ Finset.range (k + 1), r ≠ 0 →
        f1MultiSum (k - r) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (f1IterY α (f1NegMom (f1Piece (f1ToDrop 0 (f1ZCoordY i)) r))) q) = 0 := by
      intro r _ hr
      have hpiece : f1NegMom (f1Piece (f1ToDrop 0 (f1ZCoordY i)) r) = fun _ => 0 := by
        ext z
        simp [f1NegMom, f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, hr]
      rw [hpiece]
      unfold f1MultiSum
      refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
      dsimp only
      have hY0 : f1IterY ![a0, a1, k - r - a0 - a1] (fun _ => (0 : ℂ)) = fun _ => 0 := by
        ext z; exact s8IterY_zero _ isOpen_univ z trivial
      rw [hY0, s8IterP_zero _ isOpen_univ q trivial, mul_zero]
    have hsum0 : f1DropAdjoint (f1ToDrop 0 (f1ZCoordY i)) k q.1 q.2 =
        f1MultiSum (k - 0) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (f1IterY α (f1NegMom (f1Piece (f1ToDrop 0 (f1ZCoordY i)) 0))) q) := by
      unfold f1DropAdjoint
      exact Finset.sum_eq_single 0 (fun r hr hne => h0 r hr hne) (by simp)
    rw [hsum0]
    have hpiece0 : f1NegMom (f1Piece (f1ToDrop 0 (f1ZCoordY i)) 0) = fun z => z.1 i := by
      ext z; simp [f1NegMom, f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
    rw [hpiece0]
    unfold f1ZCoordY f1OfDrop
    rw [ite_eq_left hd]
    change _ = f1DropQ0 (fun q => q.1 i) k q.1 q.2
    cases k with
    | zero =>
      simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1DropQ0]
    | succ k =>
      have hzero : f1DropQ0 (fun q => q.1 i) (k + 1) q.1 q.2 = 0 := by simp [f1DropQ0]
      rw [hzero, Nat.sub_zero]
      unfold f1MultiSum
      refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
      dsimp only
      set α : Fin 3 → ℕ := ![a0, a1, k + 1 - a0 - a1]
      have hYconst : ∃ c : ℂ, f1IterY α (fun z => z.1 i) = fun _ => c := by
        have hlin : ∀ (j : Fin 3), f1DY j (fun z => z.1 i) = fun _ => if j = i then 1 else 0 := by
          intro j; ext z
          change fderiv ℂ (fun w : F1PhasePt => w.1 i) z (Pi.single j 1, 0) = _
          let L : F1PhasePt →L[ℂ] ℂ :=
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
              (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
          have hL : (fun w : F1PhasePt => w.1 i) = fun w => L w := rfl
          rw [hL, L.fderiv]
          change Pi.single (M := fun _ : Fin 3 => ℂ) j (1 : ℂ) i = _
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        have hstep : ∀ (j : Fin 3) (n : ℕ) (c : ℂ), ∃ c' : ℂ,
            (f1DY j)^[n] (fun _ => c) = fun _ => c' := by
          intro j n c
          cases n with
          | zero => exact ⟨c, rfl⟩
          | succ n =>
            refine ⟨0, ?_⟩
            ext z
            rw [Function.iterate_succ_apply]
            have hc : f1DY j (fun _ => c) = fun _ => 0 := funext fun w => s8DirD_const (s8DirY j) c w
            rw [hc]
            exact s8DirD_iter_zero (s8DirY j) n isOpen_univ z trivial
        have hstepY : ∀ (j : Fin 3) (n : ℕ), (∃ c : ℂ, (f1DY j)^[n] (fun z => z.1 i) = fun _ => c) ∨
            (n = 0 ∧ (f1DY j)^[n] (fun z => z.1 i) = fun z => z.1 i) := by
          intro j n
          cases n with
          | zero => exact Or.inr ⟨rfl, rfl⟩
          | succ n =>
            rw [Function.iterate_succ_apply, hlin j]
            exact Or.inl (hstep j n _)
        unfold f1IterY
        rcases hstepY 0 (α 0) with ⟨c0, hc0⟩ | ⟨h0z, hc0⟩
        · rw [hc0]
          obtain ⟨c1, hc1⟩ := hstep 1 (α 1) c0
          rw [hc1]
          exact hstep 2 (α 2) c1
        · rw [hc0]
          rcases hstepY 1 (α 1) with ⟨c1, hc1⟩ | ⟨h1z, hc1⟩
          · rw [hc1]; exact hstep 2 (α 2) c1
          · rw [hc1]
            rcases hstepY 2 (α 2) with ⟨c2, hc2⟩ | ⟨h2z, _⟩
            · exact ⟨c2, hc2⟩
            · exfalso
              have hlen : α 0 + α 1 + α 2 = k + 1 := by
                have ha0' : a0 ≤ k + 1 := by have := Finset.mem_range.mp ha0; omega
                have ha1' : a1 ≤ k + 1 - a0 := by have := Finset.mem_range.mp ha1; omega
                simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
                omega
              omega
      obtain ⟨c, hc⟩ := hYconst
      rw [hc]
      have hPzero : f1IterP α (fun _ => c) q = 0 := by
        have ha0' : a0 ≤ k + 1 := by have := Finset.mem_range.mp ha0; omega
        have ha1' : a1 ≤ k + 1 - a0 := by have := Finset.mem_range.mp ha1; omega
        have hlen : α 0 + α 1 + α 2 = k + 1 := by
          simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
        have hPconst : ∀ (j : Fin 3) (n : ℕ) (c0 : ℂ), 1 ≤ n →
            (f1DP j)^[n] (fun _ => c0) = fun _ => 0 := by
          intro j n c0 hn
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
          ext z; rw [Function.iterate_succ_apply]
          have h1 : f1DP j (fun _ => c0) = fun _ => 0 := funext fun w => s8DirD_const (s8DirP j) c0 w
          rw [h1]; exact s8DirD_iter_zero (s8DirP j) m isOpen_univ z trivial
        unfold f1IterP
        by_cases h0 : 1 ≤ α 0
        · rw [hPconst 0 (α 0) c h0]
          have h1 : (f1DP 1)^[α 1] (fun _ => (0 : ℂ)) = fun _ => 0 :=
            funext fun z => s8DirD_iter_zero (s8DirP 1) (α 1) isOpen_univ z trivial
          rw [h1]; exact s8DirD_iter_zero (s8DirP 2) (α 2) isOpen_univ q trivial
        · have h0z : α 0 = 0 := by omega
          rw [h0z, Function.iterate_zero_apply]
          by_cases h1 : 1 ≤ α 1
          · rw [hPconst 1 (α 1) c h1]
            exact s8DirD_iter_zero (s8DirP 2) (α 2) isOpen_univ q trivial
          · have h1z : α 1 = 0 := by omega
            rw [h1z, Function.iterate_zero_apply]
            have h2 : 1 ≤ α 2 := by omega
            rw [hPconst 2 (α 2) c h2]
      rw [hPzero, mul_zero]
  · rw [ite_eq_right hd]
    unfold f1ZCoordY f1OfDrop
    rw [ite_eq_right hd]

private theorem s8ZAdjoint_sub (m : ℤ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    (hF1 : T_f_1_local_model_v1) {P Q : F1ZSym}
    (hP : f1ZIsFormalAnalytic m U P) (hQ : f1ZIsFormalAnalytic m U Q) :
    f1ZEqOn U (f1ZAdjoint m (f1ZSub P Q)) (f1ZSub (f1ZAdjoint m P) (f1ZAdjoint m Q)) := by
  rcases hF1 with ⟨_, _, _, _, _, _, _, _, _, _, _, h7⟩
  rcases h7 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hAdjAdd0, hAdjSmul0⟩
  have hSubEq : f1ZSub P Q = f1ZAdd P (f1ZSmul (-1) Q) := by
    ext d y p; unfold f1ZSub f1ZAdd f1ZSmul; ring
  have hAdjAdd := hAdjAdd0 m U hU hUc P (f1ZSmul (-1) Q)
    (fun r => (hP.2.2.2 r).1)
    (fun r => fun q hq => analyticAt_const.mul ((hQ.2.2.2 r).1 q hq))
  have hAdjSmul := hAdjSmul0 m U hU hUc (-1) Q
    (fun r => (hQ.2.2.2 r).1)
  intro d q hq
  rw [hSubEq, hAdjAdd d q hq]
  unfold f1ZAdd f1ZSub
  rw [hAdjSmul d q hq]
  unfold f1ZSmul
  ring

private theorem s8Clause1 (hF1 : T_f_1_local_model_v1)
    (U : Set F1PhasePt) (ψ : F1ZSym → F1ZSym)
    (hψ : f1IsStructuredLocalAuto U ψ) (i : Fin 3) :
    let Δi : F1ZSym := f1ZSub (ψ (f1ZCoordY i)) (f1ZCoordY i)
    f1ZIsFormalAnalytic (-2) U Δi ∧ f1ZEqOn U (f1ZAdjoint (-2) Δi) Δi := by
  rcases hψ with ⟨hU, hUc, hCongr, _, _, _, hFil, _, hAdj⟩
  have hY : f1ZIsFormalAnalytic 0 U (f1ZCoordY i) := s8ZCoordY_formal i hU hUc
  have hψY := hFil 0 (f1ZCoordY i) hY
  have hψY_adj : f1ZEqOn U (f1ZAdjoint 0 (ψ (f1ZCoordY i))) (ψ (f1ZCoordY i)) := by
    intro d q hq
    rw [← hAdj 0 (f1ZCoordY i) hY d q hq]
    exact hCongr (f1ZAdjoint 0 (f1ZCoordY i)) (f1ZCoordY i) (s8ZCoordY_selfAdjoint i U) d q hq
  let Δi : F1ZSym := f1ZSub (ψ (f1ZCoordY i)) (f1ZCoordY i)
  have hΔ0 : f1ZIsFormalAnalytic 0 U Δi := by
    refine ⟨hU, hUc, fun d hd q hq => ?_, fun r => ?_⟩
    · unfold Δi f1ZSub
      rw [hψY.1.2.2.1 d hd q hq, hY.2.2.1 d hd q hq, sub_self]
    · refine ⟨fun q hq => ((hψY.1.2.2.2 r).1 q hq).sub ((hY.2.2.2 r).1 q hq), ?_⟩
      intro q hq c hc
      change f1ZPiece (ψ (f1ZCoordY i)) (0 - r) (q.1, c • q.2) -
        f1ZPiece (f1ZCoordY i) (0 - r) (q.1, c • q.2) =
        c ^ ((0 : ℤ) - r) * (f1ZPiece (ψ (f1ZCoordY i)) (0 - r) q - f1ZPiece (f1ZCoordY i) (0 - r) q)
      rw [(hψY.1.2.2.2 r).2 q hq c hc, (hY.2.2.2 r).2 q hq c hc]
      ring
  have hΔ_sa0 : f1ZEqOn U (f1ZAdjoint 0 Δi) Δi := by
    intro d q hq
    rw [s8ZAdjoint_sub 0 hU hUc hF1 hψY.1 hY d q hq]
    unfold Δi; unfold f1ZSub
    rw [hψY_adj d q hq, s8ZCoordY_selfAdjoint i U d q hq]
  have hΔ_d0 : ∀ q ∈ U, Δi 0 q.1 q.2 = 0 := by
    intro q hq
    unfold Δi f1ZSub
    have hp := hψY.2 q hq
    unfold f1Principal at hp
    rw [hp, sub_self]
  have hΔ_fil1 : f1InFiltration (-1) U Δi := by
    intro d hd q hq
    by_cases h0 : 0 < d
    · exact hΔ0.2.2.1 d h0 q hq
    · have hd0 : d = 0 := by omega
      subst hd0; exact hΔ_d0 q hq
  have hΔ_sa1 : f1ZEqOn U (f1ZAdjoint (-1) Δi) Δi := by
    intro d q hq
    have hord := hF1.2.2.2.2.2.2.2.2.2.1.2.1 U hU hUc (-1) 0 (by omega) Δi hΔ_fil1 d q hq
    exact hord.symm.trans (hΔ_sa0 d q hq)
  have hΔ_dneg1 : ∀ q ∈ U, Δi (-1) q.1 q.2 = 0 := by
    intro q hq
    have hsa := hΔ_sa1 (-1) q hq
    have hneg : f1ZAdjoint (-1) Δi (-1) q.1 q.2 = -Δi (-1) q.1 q.2 := by
      have hhom : f1IsHomog (-1) U (f1ZPiece Δi (-1)) := by
        simpa using (hΔ0.2.2.2 1).2
      have hneg1 := hhom q hq (-1) (by norm_num)
      have hc : ((-1 : ℂ) ^ (-1 : ℤ)) = -1 := by norm_num
      rw [hc] at hneg1
      unfold f1ZAdjoint f1OfDrop
      rw [ite_eq_left (le_refl (-1 : ℤ))]
      simp only [sub_self, Int.toNat_zero, f1DropAdjoint, f1MultiSum, f1MultiFact, f1IterP, f1IterY]
      simpa [f1NegMom, f1Piece, f1ToDrop, f1ZPiece] using hneg1
    rw [hneg] at hsa
    have h2 : (2 : ℂ) * Δi (-1) q.1 q.2 = 0 := by linear_combination -hsa
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hΔ_fil2 : f1InFiltration (-2) U Δi := by
    intro d hd q hq
    by_cases h1 : (-1 : ℤ) < d
    · exact hΔ_fil1 d h1 q hq
    · have hd1 : d = -1 := by omega
      subst hd1; exact hΔ_dneg1 q hq
  refine ⟨⟨hU, hUc, hΔ_fil2, fun r => ?_⟩, ?_⟩
  · have hEq : (-2 : ℤ) - (r : ℤ) = (0 : ℤ) - ((r + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [hEq]
    exact hΔ0.2.2.2 (r + 2)
  · intro d q hq
    have hord := hF1.2.2.2.2.2.2.2.2.2.1.2.1 U hU hUc (-2) 0 (by omega) Δi hΔ_fil2 d q hq
    exact hord.symm.trans (hΔ_sa0 d q hq)

private theorem s8Clause2a (n r : ℕ) (l k : Fin n → ℕ)
    (hn : 1 ≤ n) (_hnr : n ≤ r) (hl : ∀ i : Fin n, 2 ≤ l i)
    (hsum : (∑ i : Fin n, (l i + k i - 1)) = r) :
    (∏ i : Fin n, ((l i).factorial : ℝ)) * ((∑ i : Fin n, k i).factorial : ℝ) ≤
      ((r + n).factorial : ℝ) ∧
    ((r + n).factorial : ℝ) / (n.factorial : ℝ) ≤ (r.factorial : ℝ) * (2 : ℝ) ^ (r + n) ∧
    ((r + n - 1).choose (2 * n - 1) : ℝ) ≤ (2 : ℝ) ^ (r + n) := by
  have hsum_lk : (∑ i : Fin n, l i) + (∑ i : Fin n, k i) = r + n := by
    have h1 : ∀ i : Fin n, (l i + k i - 1) + 1 = l i + k i := fun i => by have := hl i; omega
    have h2 : (∑ i : Fin n, ((l i + k i - 1) + 1)) = r + n := by
      rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have h3 : (∑ i : Fin n, ((l i + k i - 1) + 1)) = (∑ i : Fin n, l i) + (∑ i : Fin n, k i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => h1 i
    omega
  refine ⟨?_, ?_, ?_⟩
  · have hnat : (∏ i : Fin n, (l i).factorial) * (∑ i : Fin n, k i).factorial ≤ (r + n).factorial := by
      calc
        (∏ i : Fin n, (l i).factorial) * (∑ i : Fin n, k i).factorial
          ≤ (∑ i : Fin n, l i).factorial * (∑ i : Fin n, k i).factorial :=
            Nat.mul_le_mul_right _ (s8Prod_fact_le l)
        _ ≤ ((∑ i : Fin n, l i) + (∑ i : Fin n, k i)).factorial := s8Fact_mul_le _ _
        _ = (r + n).factorial := by rw [hsum_lk]
    exact_mod_cast hnat
  · have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right r n)
    rw [Nat.add_sub_cancel_left] at hch
    have hn_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hratio : ((r + n).factorial : ℝ) / (n.factorial : ℝ) =
        (r.factorial : ℝ) * ((r + n).choose r : ℝ) := by
      rw [div_eq_iff hn_pos.ne']
      have hchR : ((r + n).choose r : ℝ) * (r.factorial : ℝ) * (n.factorial : ℝ) =
          ((r + n).factorial : ℝ) := by exact_mod_cast hch
      linarith
    rw [hratio]
    have hle : ((r + n).choose r : ℝ) ≤ (2 : ℝ) ^ (r + n) := by
      exact_mod_cast s8Choose_le_two_pow (r + n) r
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  · have hle1 : (r + n - 1).choose (2 * n - 1) ≤ 2 ^ (r + n - 1) := s8Choose_le_two_pow _ _
    have hle2 : 2 ^ (r + n - 1) ≤ 2 ^ (r + n) := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast hle1.trans hle2

private theorem s8Clause2b (U K : Set F1PhasePt) (Δ : Fin 3 → F1DropSym) (rP M A R_p : ℝ)
    (hU : IsOpen U) (hrP : 0 < rP) (hM : 0 ≤ M) (hA : 0 < A) (hRp : 0 ≤ R_p)
    (hsub : f4Thicken K 0 rP ⊆ U)
    (hAna : ∀ i : Fin 3, ∀ l' : ℕ, AnalyticOnNhd ℂ (f1Piece (Δ i) l') U)
    (hb : ∀ i : Fin 3, ∀ l' : ℕ, ∀ z ∈ f4Thicken K 0 rP,
      ‖Δ i l' z.1 z.2‖ ≤ M * A ^ (l' + 2) * ((l' + 2).factorial : ℝ))
    (hp : ∀ q ∈ K, ∀ i : Fin 3, ‖q.2 i‖ ≤ R_p)
    (l' k : ℕ) (q : F1PhasePt) (hq : q ∈ K) :
    (∑ i : Fin 3,
      ∑ a0 ∈ Finset.range (k + 1), ∑ a1 ∈ Finset.range (k + 1 - a0),
        ‖q.2 i * ((f1MultiFact ![a0, a1, k - a0 - a1] : ℂ))⁻¹ *
          f1IterP ![a0, a1, k - a0 - a1] (f1Piece (Δ i) l') q‖) ≤
      (3 * M * R_p) * A ^ (l' + 2) * ((l' + 2).factorial : ℝ) * (3 / rP) ^ k := by
  have hterm : ∀ (i : Fin 3) (a0 a1 : ℕ), a0 ≤ k → a1 ≤ k - a0 →
      ‖q.2 i * ((f1MultiFact ![a0, a1, k - a0 - a1] : ℂ))⁻¹ *
        f1IterP ![a0, a1, k - a0 - a1] (f1Piece (Δ i) l') q‖ ≤
        R_p * (M * A ^ (l' + 2) * ((l' + 2).factorial : ℝ)) / rP ^ k := by
    intro i a0 a1 ha0 ha1
    set α : Fin 3 → ℕ := ![a0, a1, k - a0 - a1]
    have hlen : f4MultiLen α = k := by
      unfold f4MultiLen; simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
    have hPsub : f4PolyBall q 0 rP ⊆ U := fun z hz => hsub ⟨q, hq, hz⟩
    have hPb : ∀ z ∈ f4PolyBall q 0 rP, ‖f1Piece (Δ i) l' z‖ ≤ M * A ^ (l' + 2) * ((l' + 2).factorial : ℝ) :=
      fun z hz => hb i l' z ⟨q, hq, hz⟩
    have hcau := s8Cauchy_P hU (hAna i l') hrP hPsub hPb α
    rw [hlen] at hcau
    have hmf_pos : (0 : ℝ) < (f1MultiFact α : ℝ) := by
      unfold f1MultiFact; positivity
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
    have h1 : ‖q.2 i‖ * ((f1MultiFact α : ℝ))⁻¹ * ‖f1IterP α (f1Piece (Δ i) l') q‖ ≤
        R_p * ((f1MultiFact α : ℝ))⁻¹ *
          (M * A ^ (l' + 2) * ((l' + 2).factorial : ℝ) * (f1MultiFact α : ℝ) / rP ^ k) := by
      have hpi := hp q hq i
      have hmf_nn : 0 ≤ ((f1MultiFact α : ℝ))⁻¹ := inv_nonneg.mpr hmf_pos.le
      calc
        ‖q.2 i‖ * ((f1MultiFact α : ℝ))⁻¹ * ‖f1IterP α (f1Piece (Δ i) l') q‖
          ≤ R_p * ((f1MultiFact α : ℝ))⁻¹ * ‖f1IterP α (f1Piece (Δ i) l') q‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpi hmf_nn) (norm_nonneg _)
        _ ≤ R_p * ((f1MultiFact α : ℝ))⁻¹ *
            (M * A ^ (l' + 2) * ((l' + 2).factorial : ℝ) * (f1MultiFact α : ℝ) / rP ^ k) :=
            mul_le_mul_of_nonneg_left hcau (mul_nonneg hRp hmf_nn)
    have hcancel : R_p * ((f1MultiFact α : ℝ))⁻¹ *
        (M * A ^ (l' + 2) * ((l' + 2).factorial : ℝ) * (f1MultiFact α : ℝ) / rP ^ k) =
        R_p * (M * A ^ (l' + 2) * ((l' + 2).factorial : ℝ)) / rP ^ k := by
      field_simp [hmf_pos.ne']
    linarith
  have hinner : ∀ i : Fin 3,
      (∑ a0 ∈ Finset.range (k + 1), ∑ a1 ∈ Finset.range (k + 1 - a0),
        ‖q.2 i * ((f1MultiFact ![a0, a1, k - a0 - a1] : ℂ))⁻¹ *
          f1IterP ![a0, a1, k - a0 - a1] (f1Piece (Δ i) l') q‖) ≤
        (3 : ℝ) ^ k * (R_p * (M * A ^ (l' + 2) * ((l' + 2).factorial : ℝ)) / rP ^ k) := by
    intro i
    calc
      (∑ a0 ∈ Finset.range (k + 1), ∑ a1 ∈ Finset.range (k + 1 - a0),
          ‖q.2 i * ((f1MultiFact ![a0, a1, k - a0 - a1] : ℂ))⁻¹ *
            f1IterP ![a0, a1, k - a0 - a1] (f1Piece (Δ i) l') q‖)
        ≤ ∑ a0 ∈ Finset.range (k + 1), ∑ _a1 ∈ Finset.range (k + 1 - a0),
            (R_p * (M * A ^ (l' + 2) * ((l' + 2).factorial : ℝ)) / rP ^ k) := by
          refine Finset.sum_le_sum fun a0 ha0 => Finset.sum_le_sum fun a1 ha1 => ?_
          exact hterm i a0 a1 (by have := Finset.mem_range.mp ha0; omega)
            (by have := Finset.mem_range.mp ha1; omega)
      _ = (∑ a0 ∈ Finset.range (k + 1), ∑ _a1 ∈ Finset.range (k + 1 - a0), (1 : ℝ)) *
            (R_p * (M * A ^ (l' + 2) * ((l' + 2).factorial : ℝ)) / rP ^ k) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a0 _ => ?_
          rw [Finset.sum_mul]; simp
      _ ≤ (3 : ℝ) ^ k * (R_p * (M * A ^ (l' + 2) * ((l' + 2).factorial : ℝ)) / rP ^ k) := by
          refine mul_le_mul_of_nonneg_right (s8MultiCount_le_three_pow k) ?_
          positivity
  calc
    (∑ i : Fin 3, ∑ a0 ∈ Finset.range (k + 1), ∑ a1 ∈ Finset.range (k + 1 - a0),
        ‖q.2 i * ((f1MultiFact ![a0, a1, k - a0 - a1] : ℂ))⁻¹ *
          f1IterP ![a0, a1, k - a0 - a1] (f1Piece (Δ i) l') q‖)
      ≤ ∑ _i : Fin 3, ((3 : ℝ) ^ k * (R_p * (M * A ^ (l' + 2) * ((l' + 2).factorial : ℝ)) / rP ^ k)) :=
        Finset.sum_le_sum fun i _ => hinner i
    _ = 3 * ((3 : ℝ) ^ k * (R_p * (M * A ^ (l' + 2) * ((l' + 2).factorial : ℝ)) / rP ^ k)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (3 * M * R_p) * A ^ (l' + 2) * ((l' + 2).factorial : ℝ) * (3 / rP) ^ k := by
        rw [div_pow]; ring

/-! ### Part 4: Nested `y`-Polydisc Cauchy Engine & Clause (3a) Euler Gevrey-1 Bound -/

private def s8StepOp (Δ : Fin 3 → F1ZSym) (l' k : ℕ) (f : F1PhasePt → ℂ) : F1PhasePt → ℂ :=
  fun q =>
    ∑ i : Fin 3,
      f1MultiSum k fun α =>
        (q.2 i * ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (f1ZPiece (Δ i) (-((l' + 2 : ℕ) : ℤ))) q) *
        f1IterY α f q

private theorem s8StepOp_analyticOnNhd {U : Set F1PhasePt} {Δ : Fin 3 → F1ZSym} (l' k : ℕ)
    (hΔ : ∀ i : Fin 3, AnalyticOnNhd ℂ (f1ZPiece (Δ i) (-((l' + 2 : ℕ) : ℤ))) U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (s8StepOp Δ l' k f) U := by
  intro q hq
  unfold s8StepOp f1MultiSum
  refine Finset.analyticAt_fun_sum (Finset.univ : Finset (Fin 3)) fun i _ =>
    Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ => ?_
  have hp : AnalyticAt ℂ (fun z : F1PhasePt => z.2 i) q :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
  exact ((hp.mul analyticAt_const).mul (s8IterP_analyticOnNhd _ (hΔ i) q hq)).mul
    (s8IterY_analyticOnNhd _ hf q hq)

private theorem s8StepOp_list_sum {β : Type} (L : List β) {U : Set F1PhasePt} (hU : IsOpen U)
    (Δ : Fin 3 → F1ZSym) (l' k : ℕ) (F : β → F1PhasePt → ℂ)
    (hF : ∀ b ∈ L, AnalyticOnNhd ℂ (F b) U) :
    ∀ q ∈ U, s8StepOp Δ l' k (fun z => (L.map fun b => F b z).sum) q =
      (L.map fun b => s8StepOp Δ l' k (F b) q).sum := by
  intro q hq
  unfold s8StepOp f1MultiSum
  dsimp only
  have h1 : ∀ (i : Fin 3) (a0 a1 : ℕ),
      (q.2 i * ((f1MultiFact ![a0, a1, k - a0 - a1] : ℂ))⁻¹ *
        f1IterP ![a0, a1, k - a0 - a1] (f1ZPiece (Δ i) (-((l' + 2 : ℕ) : ℤ))) q) *
        f1IterY ![a0, a1, k - a0 - a1] (fun z => (L.map fun b => F b z).sum) q =
      (L.map fun b =>
        (q.2 i * ((f1MultiFact ![a0, a1, k - a0 - a1] : ℂ))⁻¹ *
          f1IterP ![a0, a1, k - a0 - a1] (f1ZPiece (Δ i) (-((l' + 2 : ℕ) : ℤ))) q) *
          f1IterY ![a0, a1, k - a0 - a1] (F b) q).sum := by
    intro i a0 a1
    rw [s8IterY_list_sum L _ hU F hF q hq]
    clear hF
    induction L with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]
  have hsum_swap : ∀ (M : List β) (g : β → ℂ),
      (M.map g).sum = ∑ j : Fin M.length, g (M.get j) := by
    intro M g
    induction M with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ, List.get_eq_getElem]
      rw [ih]; rfl
  simp_rw [h1, hsum_swap]
  have hinner : ∀ i : Fin 3,
      (∑ a0 ∈ Finset.range (k + 1), ∑ a1 ∈ Finset.range (k + 1 - a0), ∑ j : Fin L.length,
        (q.2 i * ((f1MultiFact ![a0, a1, k - a0 - a1] : ℂ))⁻¹ *
          f1IterP ![a0, a1, k - a0 - a1] (f1ZPiece (Δ i) (-((l' + 2 : ℕ) : ℤ))) q) *
          f1IterY ![a0, a1, k - a0 - a1] (F (L.get j)) q) =
      ∑ j : Fin L.length, ∑ a0 ∈ Finset.range (k + 1), ∑ a1 ∈ Finset.range (k + 1 - a0),
        (q.2 i * ((f1MultiFact ![a0, a1, k - a0 - a1] : ℂ))⁻¹ *
          f1IterP ![a0, a1, k - a0 - a1] (f1ZPiece (Δ i) (-((l' + 2 : ℕ) : ℤ))) q) *
          f1IterY ![a0, a1, k - a0 - a1] (F (L.get j)) q := by
    intro i
    have h2 : ∀ a0 ∈ Finset.range (k + 1),
        (∑ a1 ∈ Finset.range (k + 1 - a0), ∑ j : Fin L.length,
          (q.2 i * ((f1MultiFact ![a0, a1, k - a0 - a1] : ℂ))⁻¹ *
            f1IterP ![a0, a1, k - a0 - a1] (f1ZPiece (Δ i) (-((l' + 2 : ℕ) : ℤ))) q) *
            f1IterY ![a0, a1, k - a0 - a1] (F (L.get j)) q) =
        ∑ j : Fin L.length, ∑ a1 ∈ Finset.range (k + 1 - a0),
          (q.2 i * ((f1MultiFact ![a0, a1, k - a0 - a1] : ℂ))⁻¹ *
            f1IterP ![a0, a1, k - a0 - a1] (f1ZPiece (Δ i) (-((l' + 2 : ℕ) : ℤ))) q) *
            f1IterY ![a0, a1, k - a0 - a1] (F (L.get j)) q :=
      fun a0 _ => Finset.sum_comm
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun i _ => hinner i), Finset.sum_comm]

/-- List of all `n`-step Euler sequences `(l'_m, k_m)` with `∑ (l'_m + k_m + 1) = r`. -/
private def s8Seqs : ℕ → ℕ → List (List (ℕ × ℕ))
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | _ + 1, 0 => []
  | n + 1, r + 1 =>
      (List.range (r + 1)).flatMap fun d0 =>
        let d := d0 + 1
        (List.range d).flatMap fun l' =>
          (s8Seqs n (r + 1 - d)).map fun rest => (l', d - 1 - l') :: rest

private def s8SeqDrop (L : List (ℕ × ℕ)) : ℕ :=
  (L.map fun p => p.1 + p.2 + 1).sum

private def s8DivProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | p :: rest => s8SeqDrop (p :: rest) * s8DivProd rest

private def s8ApplySeq (Δ : Fin 3 → F1ZSym) : List (ℕ × ℕ) → F1PhasePt → ℂ
  | [] => fun _ => 1
  | (l', k) :: rest =>
      fun q =>
        -((s8SeqDrop ((l', k) :: rest) : ℂ))⁻¹ *
          s8StepOp Δ l' k (s8ApplySeq Δ rest) q

private def s8IterSum (Δ : Fin 3 → F1ZSym) (n r : ℕ) (q : F1PhasePt) : ℂ :=
  ((s8Seqs n r).map fun L => s8ApplySeq Δ L q).sum

private theorem s8Seqs_props (n r : ℕ) :
    ∀ L ∈ s8Seqs n r, L.length = n ∧ s8SeqDrop L = r := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => intro L hL; simp [s8Seqs] at hL; subst hL; simp [s8SeqDrop]
    | succ r => intro L hL; simp [s8Seqs] at hL
  | succ n ih =>
    cases r with
    | zero => intro L hL; simp [s8Seqs] at hL
    | succ r =>
      intro L hL
      simp only [s8Seqs, List.mem_flatMap, List.mem_range, List.mem_map] at hL
      rcases hL with ⟨d0, hd0, l', hl', rest, hrest, rfl⟩
      have hih := ih (r + 1 - (d0 + 1)) rest hrest
      refine ⟨by simp [hih.1], ?_⟩
      simp only [s8SeqDrop, List.map_cons, List.sum_cons]
      have hrest_eq : (rest.map fun p => p.1 + p.2 + 1).sum = r + 1 - (d0 + 1) := hih.2
      rw [hrest_eq]
      omega

private theorem s8Seqs_zero_of_lt {n r : ℕ} (h : r < n) : s8Seqs n r = [] := by
  by_contra hne
  obtain ⟨L, hL⟩ := List.exists_mem_of_ne_nil _ hne
  have ⟨hlen, hdrop⟩ := s8Seqs_props n r L hL
  have hge : ∀ M : List (ℕ × ℕ), M.length ≤ s8SeqDrop M := by
    intro M
    induction M with
    | nil => simp [s8SeqDrop]
    | cons p t ihM => simp [s8SeqDrop] at ihM ⊢; omega
  have := hge L
  omega

private theorem s8DivProd_ge_fact (L : List (ℕ × ℕ)) : L.length.factorial ≤ s8DivProd L := by
  induction L with
  | nil => simp [s8DivProd]
  | cons p rest ih =>
    simp only [List.length_cons, Nat.factorial_succ, s8DivProd]
    have hge : ∀ M : List (ℕ × ℕ), M.length ≤ s8SeqDrop M := by
      intro M
      induction M with
      | nil => simp [s8SeqDrop]
      | cons x t ihM => simp [s8SeqDrop] at ihM ⊢; omega
    have h1 : rest.length + 1 ≤ s8SeqDrop (p :: rest) := by
      have := hge (p :: rest); simpa using this
    exact Nat.mul_le_mul h1 ih

private theorem s8List_sum_map_const {α : Type} (L : List α) (c : ℕ) :
    (L.map fun _ => c).sum = L.length * c := by
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

private theorem s8List_sum_range_nat (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Finset.sum_range_succ]

private theorem s8List_sum_range_complex (n : ℕ) (f : ℕ → ℂ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Finset.sum_range_succ]

private theorem s8List_sum_flatMap {α β : Type} (L : List α) (f : α → List β) (g : β → ℂ) :
    ((L.flatMap f).map g).sum = (L.map fun a => ((f a).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

private theorem s8Seqs_length_eq (n r : ℕ) (hn : 1 ≤ n) (hnr : n ≤ r) :
    (s8Seqs n r).length = (r + n - 1).choose (2 * n - 1) := by
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
    cases r with
    | zero => omega
    | succ r =>
      have hlen : (s8Seqs (n + 1) (r + 1)).length =
          ∑ d0 ∈ Finset.range (r + 1), (d0 + 1) * (s8Seqs n (r + 1 - (d0 + 1))).length := by
        simp only [s8Seqs, List.length_flatMap, List.length_map]
        rw [s8List_sum_range_nat]
        refine Finset.sum_congr rfl fun d0 _ => ?_
        rw [s8List_sum_map_const, List.length_range]
      rw [hlen]
      cases n with
      | zero =>
        rw [Finset.sum_eq_single r]
        · simp [s8Seqs]
        · intro d0 hd0 hne
          have hlt : d0 < r := by
            have := Finset.mem_range.mp hd0; omega
          have hsub : r + 1 - (d0 + 1) = (r - d0 - 1) + 1 := by omega
          rw [hsub]; simp [s8Seqs]
        · simp
      | succ n =>
        have hstep : ∀ d0 ∈ Finset.range (r + 1),
            (d0 + 1) * (s8Seqs (n + 1) (r + 1 - (d0 + 1))).length =
            if d0 ≤ r - (n + 1) then
              (d0 + 1) * ((r - d0 - (n + 1)) + (2 * n + 1)).choose (2 * n + 1)
            else 0 := by
          intro d0 _
          by_cases hle : d0 ≤ r - (n + 1)
          · rw [ite_eq_left hle]
            have hge : n + 1 ≤ r + 1 - (d0 + 1) := by omega
            rw [ih (r + 1 - (d0 + 1)) (by omega) hge]
            have h1 : r + 1 - (d0 + 1) + (n + 1) - 1 = (r - d0 - (n + 1)) + (2 * n + 1) := by omega
            have h2 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
            rw [h1, h2]
          · rw [ite_eq_right hle]
            have hlt : r + 1 - (d0 + 1) < n + 1 := by omega
            rw [s8Seqs_zero_of_lt hlt]; simp
        rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter]
        have hfilt : (Finset.range (r + 1)).filter (fun d0 => d0 ≤ r - (n + 1)) =
            Finset.range (r - (n + 1) + 1) := by
          ext d0; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt]
        set m := r - (n + 1)
        have hrev : (∑ d0 ∈ Finset.range (m + 1),
              (d0 + 1) * ((r - d0 - (n + 1)) + (2 * n + 1)).choose (2 * n + 1)) =
            ∑ k ∈ Finset.range (m + 1), (m + 1 - k) * (k + (2 * n + 1)).choose (2 * n + 1) := by
          rw [← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have h1 : m + 1 - 1 - k + 1 = m + 1 - k := by omega
          have h2 : r - (m + 1 - 1 - k) - (n + 1) = k := by omega
          rw [h1, h2]
        rw [hrev, s8DoubleHockeyStick (2 * n + 1) m]
        have h3 : m + (2 * n + 1) + 2 = (r + 1) + (n + 1 + 1) - 1 := by omega
        have h4 : 2 * n + 1 + 2 = 2 * (n + 1 + 1) - 1 := by omega
        rw [h3, h4]

private theorem s8ApplySeq_analyticOnNhd {U : Set F1PhasePt} {Δ : Fin 3 → F1ZSym}
    (hΔ : ∀ i : Fin 3, ∀ l' : ℕ, AnalyticOnNhd ℂ (f1ZPiece (Δ i) (-((l' + 2 : ℕ) : ℤ))) U)
    (L : List (ℕ × ℕ)) :
    AnalyticOnNhd ℂ (s8ApplySeq Δ L) U := by
  induction L with
  | nil => intro q _; exact analyticAt_const
  | cons p rest ih =>
    intro q hq
    exact analyticAt_const.mul (s8StepOp_analyticOnNhd p.1 p.2 (fun i => hΔ i p.1) ih q hq)

private theorem s8EulerPrefix_stab (Δ : Fin 3 → F1ZSym) :
    ∀ r k, k ≤ r → f1EulerPrefix Δ r k = f1EulerPrefix Δ k k := by
  intro r
  induction r with
  | zero => intro k hk; rcases Nat.le_zero.mp hk with rfl; rfl
  | succ r ih =>
    intro k hk
    by_cases hkr : k ≤ r
    · ext y p
      conv_lhs => unfold f1EulerPrefix
      dsimp only
      rw [ite_eq_left hkr]
      exact congrFun (congrFun (ih k hkr) y) p
    · have hk' : k = r + 1 := by omega
      subst hk'; rfl

private theorem s8EulerInnerDrop_eq_iterSum {U : Set F1PhasePt} (hU : IsOpen U)
    (Δ : Fin 3 → F1ZSym)
    (hΔ : ∀ i : Fin 3, ∀ l' : ℕ, AnalyticOnNhd ℂ (f1ZPiece (Δ i) (-((l' + 2 : ℕ) : ℤ))) U) :
    ∀ (r : ℕ), ∀ q ∈ U,
      f1Piece (f1EulerInnerDrop Δ) r q = ∑ n ∈ Finset.range (r + 1), s8IterSum Δ n r q := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    cases r with
    | zero =>
      intro q _
      simp [f1Piece, f1EulerInnerDrop, f1EulerPrefix, f1DropOne, s8IterSum, s8Seqs, s8ApplySeq]
    | succ r =>
      intro q hq
      have hRec : f1Piece (f1EulerInnerDrop Δ) (r + 1) q =
          -((r + 1 : ℂ))⁻¹ *
            ∑ d0 ∈ Finset.range (r + 1),
              ∑ l' ∈ Finset.range (d0 + 1),
                s8StepOp Δ l' (d0 - l') (f1Piece (f1EulerInnerDrop Δ) (r - d0)) q := by
        change f1EulerPrefix Δ (r + 1) (r + 1) q.1 q.2 = _
        conv_lhs => unfold f1EulerPrefix
        dsimp only
        have hnotle : ¬ (r + 1 ≤ r) := by omega
        rw [ite_eq_right hnotle, ite_eq_left rfl]
        congr 1
        unfold f1DropProd s8StepOp
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hswap : (∑ l' ∈ Finset.range (r + 1), ∑ i : Fin 3,
              ∑ s ∈ Finset.range (r + 1 - l'),
                q.2 i * f1MultiSum (r - l' - s) fun α =>
                  ((f1MultiFact α : ℂ))⁻¹ *
                    f1IterP α (f1Piece (f1ToDrop (-2) (Δ i)) l') q *
                    f1IterY α (f1Piece (f1EulerPrefix Δ r) s) q) =
            ∑ d0 ∈ Finset.range (r + 1), ∑ l' ∈ Finset.range (d0 + 1),
              ∑ i : Fin 3,
                f1MultiSum (d0 - l') fun α =>
                  (q.2 i * ((f1MultiFact α : ℂ))⁻¹ *
                    f1IterP α (f1ZPiece (Δ i) (-((l' + 2 : ℕ) : ℤ))) q) *
                  f1IterY α (f1Piece (f1EulerInnerDrop Δ) (r - d0)) q := by
          have h1 : ∀ l' ∈ Finset.range (r + 1),
              (∑ i : Fin 3, ∑ s ∈ Finset.range (r + 1 - l'),
                q.2 i * f1MultiSum (r - l' - s) fun α =>
                  ((f1MultiFact α : ℂ))⁻¹ *
                    f1IterP α (f1Piece (f1ToDrop (-2) (Δ i)) l') q *
                    f1IterY α (f1Piece (f1EulerPrefix Δ r) s) q) =
              ∑ d0 ∈ Finset.Ico l' (r + 1), ∑ i : Fin 3,
                f1MultiSum (d0 - l') fun α =>
                  (q.2 i * ((f1MultiFact α : ℂ))⁻¹ *
                    f1IterP α (f1ZPiece (Δ i) (-((l' + 2 : ℕ) : ℤ))) q) *
                  f1IterY α (f1Piece (f1EulerInnerDrop Δ) (r - d0)) q := by
            intro l' hl'
            have hl'le : l' ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl')
            rw [Finset.sum_comm]
            refine Finset.sum_bij (fun s _ => r - s) ?_ ?_ ?_ ?_
            · intro s hs
              have hsr : s ≤ r - l' := by have := Finset.mem_range.mp hs; omega
              exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
            · intro s1 hs1 s2 hs2 hEq
              have h1' : s1 ≤ r := by have := Finset.mem_range.mp hs1; omega
              have h2' : s2 ≤ r := by have := Finset.mem_range.mp hs2; omega
              omega
            · intro d0 hd0
              have hd0' := Finset.mem_Ico.mp hd0
              exact ⟨r - d0, Finset.mem_range.mpr (by omega), by omega⟩
            · intro s hs
              have hsr : s ≤ r - l' := by have := Finset.mem_range.mp hs; omega
              refine Finset.sum_congr rfl fun i _ => ?_
              have hsub1 : r - l' - s = (r - s) - l' := by omega
              have hsub2 : r - (r - s) = s := by omega
              rw [hsub1, hsub2]
              unfold f1MultiSum
              simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
              have hdeg : (-2 : ℤ) - (l' : ℤ) = -((l' + 2 : ℕ) : ℤ) := by push_cast; ring
              have hp_eq : f1Piece (f1ToDrop (-2) (Δ i)) l' =
                  f1ZPiece (Δ i) (-((l' + 2 : ℕ) : ℤ)) := by
                ext z; unfold f1Piece f1ToDrop f1ZPiece; rw [hdeg]
              have hpr_eq : Set.EqOn (f1Piece (f1EulerPrefix Δ r) s)
                  (f1Piece (f1EulerInnerDrop Δ) s) U := by
                intro z _
                change f1EulerPrefix Δ r s z.1 z.2 = f1EulerPrefix Δ s s z.1 z.2
                rw [s8EulerPrefix_stab Δ r s (by omega)]
              rw [hp_eq, s8IterY_congr _ hU hpr_eq hq]
              ring
          rw [Finset.sum_congr rfl h1]
          have htri : ∀ (G : ℕ → ℕ → ℂ),
              (∑ l' ∈ Finset.range (r + 1), ∑ d0 ∈ Finset.Ico l' (r + 1), G l' d0) =
              ∑ d0 ∈ Finset.range (r + 1), ∑ l' ∈ Finset.range (d0 + 1), G l' d0 := by
            intro G
            have hL : (∑ l' ∈ Finset.range (r + 1), ∑ d0 ∈ Finset.Ico l' (r + 1), G l' d0) =
                ∑ l' ∈ Finset.range (r + 1), ∑ d0 ∈ Finset.range (r + 1), if l' ≤ d0 then G l' d0 else 0 := by
              refine Finset.sum_congr rfl fun l' _ => ?_
              rw [← Finset.sum_filter]
              congr 1; ext d0; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
            have hR : (∑ d0 ∈ Finset.range (r + 1), ∑ l' ∈ Finset.range (d0 + 1), G l' d0) =
                ∑ d0 ∈ Finset.range (r + 1), ∑ l' ∈ Finset.range (r + 1), if l' ≤ d0 then G l' d0 else 0 := by
              refine Finset.sum_congr rfl fun d0 hd0 => ?_
              have hd0' : d0 < r + 1 := Finset.mem_range.mp hd0
              rw [← Finset.sum_filter]
              congr 1; ext l'; simp only [Finset.mem_filter, Finset.mem_range]; omega
            rw [hL, hR, Finset.sum_comm]
          exact htri _
        exact hswap
      rw [hRec]
      -- Expand RHS: ∑ n ∈ range (r + 2), s8IterSum Δ n (r + 1) q
      have hR : (∑ n ∈ Finset.range (r + 2), s8IterSum Δ n (r + 1) q) =
          -((r + 1 : ℂ))⁻¹ *
            ∑ d0 ∈ Finset.range (r + 1),
              ∑ l' ∈ Finset.range (d0 + 1),
                s8StepOp Δ l' (d0 - l') (fun z => ∑ n ∈ Finset.range (r + 1), s8IterSum Δ n (r - d0) z) q := by
        rw [Finset.sum_range_succ']
        have h0 : s8IterSum Δ 0 (r + 1) q = 0 := by simp [s8IterSum, s8Seqs]
        rw [h0, add_zero]
        have hstep : ∀ n ∈ Finset.range (r + 1),
            s8IterSum Δ (n + 1) (r + 1) q =
              -((r + 1 : ℂ))⁻¹ *
                ∑ d0 ∈ Finset.range (r + 1),
                  ∑ l' ∈ Finset.range (d0 + 1),
                    s8StepOp Δ l' (d0 - l') (s8IterSum Δ n (r - d0)) q := by
          intro n _
          unfold s8IterSum
          simp only [s8Seqs]
          rw [s8List_sum_flatMap, s8List_sum_range_complex, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d0 hd0 => ?_
          rw [s8List_sum_flatMap, s8List_sum_range_complex, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l' hl' => ?_
          rw [List.map_map]
          have hsub : r + 1 - (d0 + 1) = r - d0 := by omega
          have hsub2 : d0 + 1 - 1 - l' = d0 - l' := by omega
          rw [hsub, hsub2]
          have hmap : ∀ rest ∈ s8Seqs n (r - d0),
              s8ApplySeq Δ ((l', d0 - l') :: rest) q =
                -((r + 1 : ℂ))⁻¹ * s8StepOp Δ l' (d0 - l') (s8ApplySeq Δ rest) q := by
            intro rest hrest
            have hd := (s8Seqs_props n (r - d0) rest hrest).2
            have hdrop : s8SeqDrop ((l', d0 - l') :: rest) = r + 1 := by
              simp only [s8SeqDrop, List.map_cons, List.sum_cons]
              have hd' : (rest.map fun p => p.1 + p.2 + 1).sum = r - d0 := hd
              rw [hd']
              have hd0' := Finset.mem_range.mp hd0
              have hl'' := Finset.mem_range.mp hl'
              omega
            conv_lhs => unfold s8ApplySeq
            rw [hdrop]
            push_cast
            rfl
          have hsum_eq : (List.map (fun rest => s8ApplySeq Δ ((l', d0 - l') :: rest) q) (s8Seqs n (r - d0))).sum =
              -((r + 1 : ℂ))⁻¹ *
                (List.map (fun rest => s8StepOp Δ l' (d0 - l') (s8ApplySeq Δ rest) q) (s8Seqs n (r - d0))).sum := by
            have haux : ∀ (Ms : List (List (ℕ × ℕ))),
                (∀ rest ∈ Ms, s8ApplySeq Δ ((l', d0 - l') :: rest) q =
                  -((r + 1 : ℂ))⁻¹ * s8StepOp Δ l' (d0 - l') (s8ApplySeq Δ rest) q) →
                (Ms.map fun rest => s8ApplySeq Δ ((l', d0 - l') :: rest) q).sum =
                  -((r + 1 : ℂ))⁻¹ * (Ms.map fun rest => s8StepOp Δ l' (d0 - l') (s8ApplySeq Δ rest) q).sum := by
              intro Ms hMs
              induction Ms with
              | nil => simp
              | cons a t ihM =>
                simp only [List.map_cons, List.sum_cons, hMs a (by simp),
                  ihM (fun b hb => hMs b (by simp [hb])), mul_add]
            exact haux (s8Seqs n (r - d0)) hmap
          simpa only [Function.comp_def] using hsum_eq.trans (by
            congr 1
            exact (s8StepOp_list_sum (s8Seqs n (r - d0)) hU Δ l' (d0 - l') (s8ApplySeq Δ)
              (fun L _ => s8ApplySeq_analyticOnNhd hΔ L) q hq).symm)
        rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d0 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l' _ => ?_
        unfold s8StepOp f1MultiSum
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a0 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        have hAna_sum : ∀ n ∈ Finset.range (r + 1), AnalyticOnNhd ℂ (s8IterSum Δ n (r - d0)) U := by
          intro n _ z hz
          unfold s8IterSum
          have haux : ∀ (Ms : List (List (ℕ × ℕ))),
              AnalyticAt ℂ (fun w => (Ms.map fun L => s8ApplySeq Δ L w).sum) z := by
            intro Ms
            induction Ms with
            | nil => exact (show AnalyticAt ℂ (fun _ => (0 : ℂ)) z from analyticAt_const)
            | cons a t ihM =>
              have hEq : (fun w => ((a :: t).map fun L => s8ApplySeq Δ L w).sum) =
                  fun w => s8ApplySeq Δ a w + (t.map fun L => s8ApplySeq Δ L w).sum := funext fun _ => by simp
              rw [hEq]; exact (s8ApplySeq_analyticOnNhd hΔ a z hz).add ihM
          exact haux (s8Seqs n (r - d0))
        have hIterY_fin : ∀ (α : Fin 3 → ℕ),
            f1IterY α (fun z => ∑ n ∈ Finset.range (r + 1), s8IterSum Δ n (r - d0) z) q =
              ∑ n ∈ Finset.range (r + 1), f1IterY α (s8IterSum Δ n (r - d0)) q := by
          intro α
          unfold f1IterY
          simp only [s8DY_eq]
          have h0 : Set.EqOn ((s8DirD (s8DirY 0))^[α 0] (fun z => ∑ n ∈ Finset.range (r + 1), s8IterSum Δ n (r - d0) z))
              (fun z => ∑ n ∈ Finset.range (r + 1), (s8DirD (s8DirY 0))^[α 0] (s8IterSum Δ n (r - d0)) z) U :=
            fun z hz => s8DirD_iter_finset_sum (Finset.range (r + 1)) (s8DirY 0) (α 0) hU _ hAna_sum z hz
          have h1 : Set.EqOn ((s8DirD (s8DirY 1))^[α 1] ((s8DirD (s8DirY 0))^[α 0] (fun z => ∑ n ∈ Finset.range (r + 1), s8IterSum Δ n (r - d0) z)))
              (fun z => ∑ n ∈ Finset.range (r + 1), (s8DirD (s8DirY 1))^[α 1] ((s8DirD (s8DirY 0))^[α 0] (s8IterSum Δ n (r - d0))) z) U := by
            intro z hz
            rw [s8DirD_iter_congr (s8DirY 1) (α 1) hU h0 hz]
            exact s8DirD_iter_finset_sum (Finset.range (r + 1)) (s8DirY 1) (α 1) hU _
              (fun n hn => s8DirD_iter_analyticOnNhd (s8DirY 0) (α 0) (hAna_sum n hn)) z hz
          rw [s8DirD_iter_congr (s8DirY 2) (α 2) hU h1 hq]
          exact s8DirD_iter_finset_sum (Finset.range (r + 1)) (s8DirY 2) (α 2) hU _
            (fun n hn => s8DirD_iter_analyticOnNhd (s8DirY 1) (α 1)
              (s8DirD_iter_analyticOnNhd (s8DirY 0) (α 0) (hAna_sum n hn))) q hq
        exact (hIterY_fin _).symm
      rw [hR]
      apply congrArg (fun w : ℂ => -((r + 1 : ℂ))⁻¹ * w)
      refine Finset.sum_congr rfl fun d0 hd0 => Finset.sum_congr rfl fun l' _ => ?_
      have hd0lt : d0 < r + 1 := Finset.mem_range.mp hd0
      have hEqOn : Set.EqOn (f1Piece (f1EulerInnerDrop Δ) (r - d0))
          (fun z => ∑ n ∈ Finset.range (r + 1), s8IterSum Δ n (r - d0) z) U := by
        intro z hz
        rw [ih (r - d0) (by omega) z hz]
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hnot => ?_
        have hlt : r - d0 < n := by simp only [Finset.mem_range] at hnot; omega
        unfold s8IterSum
        rw [s8Seqs_zero_of_lt hlt]
        simp
      unfold s8StepOp f1MultiSum
      refine Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
      dsimp only
      rw [s8IterY_congr _ hU hEqOn hq]

private theorem s8List_prod_natCast_nonneg {α : Type} (L : List α) (f : α → ℕ) :
    (0 : ℝ) ≤ (L.map fun x => (f x : ℝ)).prod :=
  List.prod_nonneg fun y hy => by
    rcases List.mem_map.mp hy with ⟨x, _, rfl⟩
    exact Nat.cast_nonneg (f x)

private theorem s8List_prod_natCast_eq {α : Type} (L : List α) (f : α → ℕ) :
    (L.map fun x => (f x : ℝ)).prod = (((L.map f).prod : ℕ) : ℝ) := by
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.prod_cons, Nat.cast_mul, ih]

/-- Nested `y`-polydisc Cauchy composition bound for a single Euler sequence `L`. -/
private theorem s8Nested_Y_Cauchy {U K : Set F1PhasePt} (hU : IsOpen U)
    (Δ : Fin 3 → F1ZSym) {δ rP M A R_p : ℝ}
    (hδ : 0 < δ) (hrP : 0 < rP) (hM : 0 ≤ M) (hA : 0 < A) (hRp : 0 ≤ R_p)
    (hsub : f4Thicken (f4Thicken K δ 0) 0 rP ⊆ U)
    (hAna : ∀ i : Fin 3, ∀ l' : ℕ, AnalyticOnNhd ℂ (f1ZPiece (Δ i) (-((l' + 2 : ℕ) : ℤ))) U)
    (hb : ∀ i : Fin 3, ∀ l' : ℕ, ∀ z ∈ f4Thicken (f4Thicken K δ 0) 0 rP,
      ‖Δ i (-((l' + 2 : ℕ) : ℤ)) z.1 z.2‖ ≤ M * A ^ (l' + 2) * ((l' + 2).factorial : ℝ))
    (hp : ∀ z ∈ f4Thicken K δ 0, ∀ i : Fin 3, ‖z.2 i‖ ≤ R_p)
    (L : List (ℕ × ℕ)) :
    let M_1 : ℝ := 3 * M * R_p
    let C : ℝ := 3 / rP
    let Ktot : ℕ := (L.map Prod.snd).sum
    ∀ q ∈ K,
      ‖s8ApplySeq Δ L q‖ ≤
        ((s8DivProd L : ℝ))⁻¹ *
        M_1 ^ L.length *
        A ^ ((L.map fun p => p.1 + 2).sum) *
        ((L.map fun p => (p.1 + 2).factorial).prod : ℝ) *
        C ^ Ktot *
        (Real.exp 1 / δ) ^ Ktot *
        (Ktot.factorial : ℝ) := by
  intro M_1 C Ktot q hq
  -- Helper: given total shrink budget `δ`, any suffix `M` of `L` is bounded on `f4Thicken K ρ 0`
  -- where `ρ = δ * (remaining k-sum) / Ktot` (when `Ktot > 0`) or `ρ = δ` (when `Ktot = 0`).
  have hCoeff : ∀ (l' k : ℕ), ∀ z ∈ f4Thicken K δ 0,
      (∑ i : Fin 3, ∑ a0 ∈ Finset.range (k + 1), ∑ a1 ∈ Finset.range (k + 1 - a0),
        ‖z.2 i * ((f1MultiFact ![a0, a1, k - a0 - a1] : ℂ))⁻¹ *
          f1IterP ![a0, a1, k - a0 - a1] (f1ZPiece (Δ i) (-((l' + 2 : ℕ) : ℤ))) z‖) ≤
        M_1 * A ^ (l' + 2) * ((l' + 2).factorial : ℝ) * C ^ k := by
    intro l' k z hz
    let Δdrop : Fin 3 → F1DropSym := fun i l y p => Δ i (-((l + 2 : ℕ) : ℤ)) y p
    have hEq : ∀ i : Fin 3, f1Piece (Δdrop i) l' = f1ZPiece (Δ i) (-((l' + 2 : ℕ) : ℤ)) :=
      fun _ => rfl
    simpa only [hEq] using s8Clause2b U (f4Thicken K δ 0) Δdrop rP M A R_p hU hrP hM hA hRp hsub
      (fun i l => hAna i l) (fun i l w hw => hb i l w hw) hp l' k z hz
  have hThicken_sub : ∀ {ρ₁ ρ₂ : ℝ}, 0 ≤ ρ₁ → ρ₁ ≤ ρ₂ → f4Thicken K ρ₁ 0 ⊆ f4Thicken K ρ₂ 0 := by
    intro ρ₁ ρ₂ _ h12 w ⟨q0, hq0, hw1, hw2⟩
    exact ⟨q0, hq0, Metric.closedBall_subset_closedBall h12 hw1, hw2⟩
  have hBall_in_thicken : ∀ {ρ₁ dρ : ℝ} {z : F1PhasePt}, 0 ≤ ρ₁ → 0 ≤ dρ →
      z ∈ f4Thicken K ρ₁ 0 → f4PolyBall z dρ 0 ⊆ f4Thicken K (ρ₁ + dρ) 0 := by
    intro ρ₁ dρ z _ _ ⟨q0, hq0, hz1, hz2⟩ w ⟨hw1, hw2⟩
    refine ⟨q0, hq0, ?_, ?_⟩
    · rw [Metric.mem_closedBall] at hz1 hw1 ⊢
      exact (dist_triangle w.1 z.1 q0.1).trans (by linarith)
    · have hw2' : w.2 = z.2 := dist_le_zero.mp (Metric.mem_closedBall.mp hw2)
      rw [hw2']; exact hz2
  have hStep : ∀ (l' k : ℕ) {f : F1PhasePt → ℂ} {B : ℝ} {ρ₁ dρ : ℝ},
      AnalyticOnNhd ℂ f U → 0 ≤ B → 0 ≤ ρ₁ → 0 ≤ dρ → ρ₁ + dρ ≤ δ →
      (∀ w ∈ f4Thicken K (ρ₁ + dρ) 0, ‖f w‖ ≤ B) →
      (k = 0 ∨ 0 < dρ) →
      ∀ z ∈ f4Thicken K ρ₁ 0,
        ‖s8StepOp Δ l' k f z‖ ≤
          M_1 * A ^ (l' + 2) * ((l' + 2).factorial : ℝ) * C ^ k *
            (if k = 0 then B else B * (k.factorial : ℝ) / dρ ^ k) := by
    intro l' k f B ρ₁ dρ hf hB hρ₁ hdρ hle hfb hk z hz
    have hzδ : z ∈ f4Thicken K δ 0 := hThicken_sub hρ₁ (by linarith) hz
    have hYbound : ∀ (a0 a1 : ℕ), a0 ≤ k → a1 ≤ k - a0 →
        ‖f1IterY ![a0, a1, k - a0 - a1] f z‖ ≤
          if k = 0 then B else B * (k.factorial : ℝ) / dρ ^ k := by
      intro a0 a1 ha0 ha1
      by_cases hk0 : k = 0
      · subst hk0
        have ha0z : a0 = 0 := by omega
        have ha1z : a1 = 0 := by omega
        subst ha0z; subst ha1z
        have hEq : f1IterY ![0, 0, 0] f z = f z := rfl
        rw [ite_eq_left rfl, hEq]
        exact hfb z (hThicken_sub hρ₁ (by linarith) hz)
      · rw [ite_eq_right hk0]
        have hdρ_pos : 0 < dρ := hk.resolve_left hk0
        set α : Fin 3 → ℕ := ![a0, a1, k - a0 - a1]
        have hlen : f4MultiLen α = k := by
          unfold f4MultiLen; simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
        have hPsub : f4PolyBall z dρ 0 ⊆ U := fun w hw =>
          hsub ⟨w, hThicken_sub (by linarith) hle (hBall_in_thicken hρ₁ hdρ hz hw),
            Metric.mem_closedBall_self le_rfl, Metric.mem_closedBall_self hrP.le⟩
        have hPb : ∀ w ∈ f4PolyBall z dρ 0, ‖f w‖ ≤ B :=
          fun w hw => hfb w (hBall_in_thicken hρ₁ hdρ hz hw)
        have hc := s8Cauchy_Y hU hf hdρ_pos hPsub hPb α
        rw [hlen] at hc
        have hmf : (f1MultiFact α : ℝ) ≤ (k.factorial : ℝ) := by
          rw [← hlen]; exact_mod_cast s8MultiFact_le_len_fact α
        exact hc.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmf hB) (pow_nonneg hdρ_pos.le k))
    have hD_nn : 0 ≤ (if k = 0 then B else B * (k.factorial : ℝ) / dρ ^ k) := by
      split_ifs with hk0
      · exact hB
      · have hdρ_pos : 0 < dρ := hk.resolve_left hk0
        positivity
    unfold s8StepOp f1MultiSum
    calc
      ‖∑ i : Fin 3, ∑ a0 ∈ Finset.range (k + 1), ∑ a1 ∈ Finset.range (k + 1 - a0),
          (z.2 i * ((f1MultiFact ![a0, a1, k - a0 - a1] : ℂ))⁻¹ *
            f1IterP ![a0, a1, k - a0 - a1] (f1ZPiece (Δ i) (-((l' + 2 : ℕ) : ℤ))) z) *
          f1IterY ![a0, a1, k - a0 - a1] f z‖
        ≤ ∑ i : Fin 3, ∑ a0 ∈ Finset.range (k + 1), ∑ a1 ∈ Finset.range (k + 1 - a0),
            ‖z.2 i * ((f1MultiFact ![a0, a1, k - a0 - a1] : ℂ))⁻¹ *
              f1IterP ![a0, a1, k - a0 - a1] (f1ZPiece (Δ i) (-((l' + 2 : ℕ) : ℤ))) z‖ *
            ‖f1IterY ![a0, a1, k - a0 - a1] f z‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun a0 _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun a1 _ => by rw [norm_mul])))
      _ ≤ ∑ i : Fin 3, ∑ a0 ∈ Finset.range (k + 1), ∑ a1 ∈ Finset.range (k + 1 - a0),
            ‖z.2 i * ((f1MultiFact ![a0, a1, k - a0 - a1] : ℂ))⁻¹ *
              f1IterP ![a0, a1, k - a0 - a1] (f1ZPiece (Δ i) (-((l' + 2 : ℕ) : ℤ))) z‖ *
            (if k = 0 then B else B * (k.factorial : ℝ) / dρ ^ k) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a0 ha0 =>
            Finset.sum_le_sum fun a1 ha1 => mul_le_mul_of_nonneg_left
              (hYbound a0 a1 (by have := Finset.mem_range.mp ha0; omega)
                (by have := Finset.mem_range.mp ha1; omega)) (norm_nonneg _)
      _ = (∑ i : Fin 3, ∑ a0 ∈ Finset.range (k + 1), ∑ a1 ∈ Finset.range (k + 1 - a0),
            ‖z.2 i * ((f1MultiFact ![a0, a1, k - a0 - a1] : ℂ))⁻¹ *
              f1IterP ![a0, a1, k - a0 - a1] (f1ZPiece (Δ i) (-((l' + 2 : ℕ) : ℤ))) z‖) *
            (if k = 0 then B else B * (k.factorial : ℝ) / dρ ^ k) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a0 _ => ?_
          rw [Finset.sum_mul]
      _ ≤ (M_1 * A ^ (l' + 2) * ((l' + 2).factorial : ℝ) * C ^ k) *
            (if k = 0 then B else B * (k.factorial : ℝ) / dρ ^ k) :=
          mul_le_mul_of_nonneg_right (hCoeff l' k z hzδ) hD_nn
  by_cases hK0 : Ktot = 0
  · -- Zero derivatives along the whole list: no shrinking needed.
    have hall : ∀ (M : List (ℕ × ℕ)), (M.map Prod.snd).sum = 0 →
        ∀ z ∈ f4Thicken K δ 0,
          ‖s8ApplySeq Δ M z‖ ≤
            ((s8DivProd M : ℝ))⁻¹ * M_1 ^ M.length * A ^ ((M.map fun p => p.1 + 2).sum) *
              ((M.map fun p => (p.1 + 2).factorial).prod : ℝ) := by
      intro Ms
      induction Ms with
      | nil => intro _ z _; simp [s8ApplySeq, s8DivProd]
      | cons p rest ih =>
        intro hMs z hz
        have hp2 : p.2 = 0 := by simp at hMs; omega
        have hrest : (rest.map Prod.snd).sum = 0 := by simp at hMs; omega
        have hB_nn : 0 ≤ ((s8DivProd rest : ℝ))⁻¹ * M_1 ^ rest.length *
            A ^ ((rest.map fun x => x.1 + 2).sum) *
            ((rest.map fun x => (x.1 + 2).factorial).prod : ℝ) := by
          have : 0 ≤ M_1 := by positivity
          have : (0 : ℝ) ≤ ((rest.map fun x => (x.1 + 2).factorial).prod : ℝ) :=
            s8List_prod_natCast_nonneg rest (fun x => (x.1 + 2).factorial)
          positivity
        have hst := hStep p.1 p.2 (s8ApplySeq_analyticOnNhd hAna rest) hB_nn hδ.le le_rfl
          (by linarith) (fun w hw => ih hrest w (by simpa [add_zero] using hw)) (Or.inl hp2) z hz
        rw [ite_eq_left hp2, hp2, pow_zero, mul_one] at hst
        have hdiv_pos : (0 : ℝ) < (s8SeqDrop (p :: rest) : ℝ) := by
          simp only [s8SeqDrop, List.map_cons, List.sum_cons]; positivity
        change ‖-((s8SeqDrop (p :: rest) : ℂ))⁻¹ * s8StepOp Δ p.1 p.2 (s8ApplySeq Δ rest) z‖ ≤ _
        rw [norm_mul, norm_neg, norm_inv, Complex.norm_natCast]
        calc
          ((s8SeqDrop (p :: rest) : ℝ))⁻¹ * ‖s8StepOp Δ p.1 p.2 (s8ApplySeq Δ rest) z‖
            ≤ ((s8SeqDrop (p :: rest) : ℝ))⁻¹ *
                (M_1 * A ^ (p.1 + 2) * ((p.1 + 2).factorial : ℝ) *
                  (((s8DivProd rest : ℝ))⁻¹ * M_1 ^ rest.length *
                    A ^ ((rest.map fun x => x.1 + 2).sum) *
                    ((rest.map fun x => (x.1 + 2).factorial).prod : ℝ))) :=
              mul_le_mul_of_nonneg_left (by simpa [hp2] using hst) (inv_nonneg.mpr hdiv_pos.le)
          _ = ((s8DivProd (p :: rest) : ℝ))⁻¹ * M_1 ^ (p :: rest).length *
                A ^ (((p :: rest).map fun x => x.1 + 2).sum) *
                (((p :: rest).map fun x => (x.1 + 2).factorial).prod : ℝ) := by
              simp only [s8DivProd, List.length_cons, List.map_cons, List.sum_cons, List.prod_cons,
                Nat.cast_mul, mul_inv, pow_succ, pow_add]
              ring
    have hqδ : q ∈ f4Thicken K δ 0 := ⟨q, hq, Metric.mem_closedBall_self hδ.le, Metric.mem_closedBall_self le_rfl⟩
    have hres := hall L hK0 q hqδ
    simpa [hK0] using hres
  · -- Positive total derivative order `Ktot > 0`: proportional shrinking `δ_i = δ * k_i / Ktot`.
    have hKpos : (0 : ℝ) < (Ktot : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hK0
    have hind : ∀ (Ms : List (ℕ × ℕ)), (Ms.map Prod.snd).sum ≤ Ktot →
        ∀ z ∈ f4Thicken K (δ * ((Ktot - (Ms.map Prod.snd).sum : ℕ) : ℝ) / (Ktot : ℝ)) 0,
          ‖s8ApplySeq Δ Ms z‖ ≤
            ((s8DivProd Ms : ℝ))⁻¹ *
            M_1 ^ Ms.length *
            A ^ ((Ms.map fun p => p.1 + 2).sum) *
            ((Ms.map fun p => (p.1 + 2).factorial).prod : ℝ) *
            C ^ (Ms.map Prod.snd).sum *
            ((Ktot : ℝ) / δ) ^ (Ms.map Prod.snd).sum := by
      intro Ms
      induction Ms with
      | nil => intro _ z _; simp [s8ApplySeq, s8DivProd]
      | cons p rest ih =>
        intro hMs z hz
        have hMs' : p.2 + (rest.map Prod.snd).sum ≤ Ktot := by simpa using hMs
        have hrest_le : (rest.map Prod.snd).sum ≤ Ktot := by omega
        set ρ₁ : ℝ := δ * ((Ktot - (p.2 + (rest.map Prod.snd).sum) : ℕ) : ℝ) / (Ktot : ℝ)
        set dρ : ℝ := δ * (p.2 : ℝ) / (Ktot : ℝ)
        have hρ₁_nn : 0 ≤ ρ₁ := by positivity
        have hdρ_nn : 0 ≤ dρ := by positivity
        have hρ_add : ρ₁ + dρ = δ * ((Ktot - (rest.map Prod.snd).sum : ℕ) : ℝ) / (Ktot : ℝ) := by
          have hnat : (Ktot - (p.2 + (rest.map Prod.snd).sum) : ℕ) + p.2 = Ktot - (rest.map Prod.snd).sum := by omega
          have hreal : ((Ktot - (p.2 + (rest.map Prod.snd).sum) : ℕ) : ℝ) + (p.2 : ℝ) =
              ((Ktot - (rest.map Prod.snd).sum : ℕ) : ℝ) := by exact_mod_cast hnat
          dsimp [ρ₁, dρ]
          rw [← add_div, ← mul_add, hreal]
        have hρ_le_δ : ρ₁ + dρ ≤ δ := by
          rw [hρ_add, div_le_iff₀ hKpos]
          have hle : ((Ktot - (rest.map Prod.snd).sum : ℕ) : ℝ) ≤ (Ktot : ℝ) := by
            exact_mod_cast Nat.sub_le Ktot _
          exact mul_le_mul_of_nonneg_left hle hδ.le
        have hB_nn : 0 ≤ ((s8DivProd rest : ℝ))⁻¹ * M_1 ^ rest.length *
            A ^ ((rest.map fun x => x.1 + 2).sum) *
            ((rest.map fun x => (x.1 + 2).factorial).prod : ℝ) *
            C ^ (rest.map Prod.snd).sum *
            ((Ktot : ℝ) / δ) ^ (rest.map Prod.snd).sum := by
          have : 0 ≤ M_1 := by positivity
          have : 0 ≤ C := by positivity
          have : (0 : ℝ) ≤ ((rest.map fun x => (x.1 + 2).factorial).prod : ℝ) :=
            s8List_prod_natCast_nonneg rest (fun x => (x.1 + 2).factorial)
          positivity
        have hkdρ : p.2 = 0 ∨ 0 < dρ := by
          by_cases hp2 : p.2 = 0
          · exact Or.inl hp2
          · right
            have hp2pos : (0 : ℝ) < (p.2 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp2
            dsimp [dρ]; positivity
        have hst := hStep p.1 p.2 (s8ApplySeq_analyticOnNhd hAna rest) hB_nn hρ₁_nn hdρ_nn hρ_le_δ
          (fun w hw => ih hrest_le w (by rwa [← hρ_add])) hkdρ z (by simpa [ρ₁] using hz)
        have hfac : (if p.2 = 0 then (1 : ℝ) else (p.2.factorial : ℝ) / dρ ^ p.2) ≤
            ((Ktot : ℝ) / δ) ^ p.2 := by
          split_ifs with hp2
          · simp [hp2]
          · have hp2pos : (0 : ℝ) < (p.2 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp2
            have hpow_pos : (0 : ℝ) < (p.2 : ℝ) ^ p.2 := pow_pos hp2pos p.2
            have hle_pow := s8Fact_le_self_pow p.2
            have hdρ_eq : dρ ^ p.2 = (δ / (Ktot : ℝ)) ^ p.2 * (p.2 : ℝ) ^ p.2 := by
              dsimp [dρ]; rw [mul_div_right_comm, mul_pow]
            rw [hdρ_eq]
            have h1 : (p.2.factorial : ℝ) / ((δ / (Ktot : ℝ)) ^ p.2 * (p.2 : ℝ) ^ p.2) ≤
                (p.2 : ℝ) ^ p.2 / ((δ / (Ktot : ℝ)) ^ p.2 * (p.2 : ℝ) ^ p.2) :=
              div_le_div_of_nonneg_right hle_pow (by positivity)
            have h2 : (p.2 : ℝ) ^ p.2 / ((δ / (Ktot : ℝ)) ^ p.2 * (p.2 : ℝ) ^ p.2) =
                ((Ktot : ℝ) / δ) ^ p.2 := by
              rw [div_pow, div_pow]
              field_simp [hδ.ne', hKpos.ne', hpow_pos.ne']
            linarith
        have hdiv_pos : (0 : ℝ) < (s8SeqDrop (p :: rest) : ℝ) := by
          simp only [s8SeqDrop, List.map_cons, List.sum_cons]; positivity
        have hBfac : (if p.2 = 0 then
              ((s8DivProd rest : ℝ))⁻¹ * M_1 ^ rest.length *
                A ^ ((rest.map fun x => x.1 + 2).sum) *
                ((rest.map fun x => (x.1 + 2).factorial).prod : ℝ) *
                C ^ (rest.map Prod.snd).sum *
                ((Ktot : ℝ) / δ) ^ (rest.map Prod.snd).sum
            else
              (((s8DivProd rest : ℝ))⁻¹ * M_1 ^ rest.length *
                A ^ ((rest.map fun x => x.1 + 2).sum) *
                ((rest.map fun x => (x.1 + 2).factorial).prod : ℝ) *
                C ^ (rest.map Prod.snd).sum *
                ((Ktot : ℝ) / δ) ^ (rest.map Prod.snd).sum) *
                (p.2.factorial : ℝ) / dρ ^ p.2) ≤
            (((s8DivProd rest : ℝ))⁻¹ * M_1 ^ rest.length *
              A ^ ((rest.map fun x => x.1 + 2).sum) *
              ((rest.map fun x => (x.1 + 2).factorial).prod : ℝ) *
              C ^ (rest.map Prod.snd).sum *
              ((Ktot : ℝ) / δ) ^ (rest.map Prod.snd).sum) * ((Ktot : ℝ) / δ) ^ p.2 := by
          split_ifs with hp2
          · simp [hp2]
          · rw [mul_div_assoc]
            refine mul_le_mul_of_nonneg_left ?_ hB_nn
            simpa [hp2] using hfac
        change ‖-((s8SeqDrop (p :: rest) : ℂ))⁻¹ * s8StepOp Δ p.1 p.2 (s8ApplySeq Δ rest) z‖ ≤ _
        rw [norm_mul, norm_neg, norm_inv, Complex.norm_natCast]
        have hM1C_nn : 0 ≤ M_1 * A ^ (p.1 + 2) * ((p.1 + 2).factorial : ℝ) * C ^ p.2 := by
          have : 0 ≤ M_1 := by positivity
          have : 0 ≤ C := by positivity
          positivity
        calc
          ((s8SeqDrop (p :: rest) : ℝ))⁻¹ * ‖s8StepOp Δ p.1 p.2 (s8ApplySeq Δ rest) z‖
            ≤ ((s8SeqDrop (p :: rest) : ℝ))⁻¹ *
                ((M_1 * A ^ (p.1 + 2) * ((p.1 + 2).factorial : ℝ) * C ^ p.2) *
                  ((((s8DivProd rest : ℝ))⁻¹ * M_1 ^ rest.length *
                    A ^ ((rest.map fun x => x.1 + 2).sum) *
                    ((rest.map fun x => (x.1 + 2).factorial).prod : ℝ) *
                    C ^ (rest.map Prod.snd).sum *
                    ((Ktot : ℝ) / δ) ^ (rest.map Prod.snd).sum) * ((Ktot : ℝ) / δ) ^ p.2)) :=
              mul_le_mul_of_nonneg_left (hst.trans (mul_le_mul_of_nonneg_left hBfac hM1C_nn))
                (inv_nonneg.mpr hdiv_pos.le)
          _ = ((s8DivProd (p :: rest) : ℝ))⁻¹ * M_1 ^ (p :: rest).length *
                A ^ (((p :: rest).map fun x => x.1 + 2).sum) *
                (((p :: rest).map fun x => (x.1 + 2).factorial).prod : ℝ) *
                C ^ ((p :: rest).map Prod.snd).sum *
                ((Ktot : ℝ) / δ) ^ ((p :: rest).map Prod.snd).sum := by
              simp only [s8DivProd, List.length_cons, List.map_cons, List.sum_cons, List.prod_cons,
                Nat.cast_mul, mul_inv, pow_succ, pow_add]
              ring
    have hq0 : q ∈ f4Thicken K (δ * ((Ktot - (L.map Prod.snd).sum : ℕ) : ℝ) / (Ktot : ℝ)) 0 := by
      have h0 : δ * ((Ktot - (L.map Prod.snd).sum : ℕ) : ℝ) / (Ktot : ℝ) = 0 := by
        simp [Ktot]
      rw [h0]
      exact ⟨q, hq, Metric.mem_closedBall_self le_rfl, Metric.mem_closedBall_self le_rfl⟩
    have hres := hind L le_rfl q hq0
    have hKK : ((Ktot : ℝ) / δ) ^ Ktot ≤ (Real.exp 1 / δ) ^ Ktot * (Ktot.factorial : ℝ) := by
      rw [div_pow, div_pow, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (s8Self_pow_le_exp_fact Ktot) (pow_nonneg hδ.le Ktot)
    have hpre_nn : 0 ≤ ((s8DivProd L : ℝ))⁻¹ * M_1 ^ L.length *
        A ^ ((L.map fun p => p.1 + 2).sum) *
        ((L.map fun p => (p.1 + 2).factorial).prod : ℝ) * C ^ Ktot := by
      have : 0 ≤ M_1 := by positivity
      have : 0 ≤ C := by positivity
      have : (0 : ℝ) ≤ ((L.map fun p => (p.1 + 2).factorial).prod : ℝ) :=
        s8List_prod_natCast_nonneg L (fun p => (p.1 + 2).factorial)
      positivity
    calc
      ‖s8ApplySeq Δ L q‖
        ≤ (((s8DivProd L : ℝ))⁻¹ * M_1 ^ L.length * A ^ ((L.map fun p => p.1 + 2).sum) *
            ((L.map fun p => (p.1 + 2).factorial).prod : ℝ) * C ^ Ktot) *
            ((Ktot : ℝ) / δ) ^ Ktot := hres
      _ ≤ (((s8DivProd L : ℝ))⁻¹ * M_1 ^ L.length * A ^ ((L.map fun p => p.1 + 2).sum) *
            ((L.map fun p => (p.1 + 2).factorial).prod : ℝ) * C ^ Ktot) *
            ((Real.exp 1 / δ) ^ Ktot * (Ktot.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hKK hpre_nn
      _ = ((s8DivProd L : ℝ))⁻¹ * M_1 ^ L.length * A ^ ((L.map fun p => p.1 + 2).sum) *
            ((L.map fun p => (p.1 + 2).factorial).prod : ℝ) * C ^ Ktot *
            (Real.exp 1 / δ) ^ Ktot * (Ktot.factorial : ℝ) := by ring

private theorem s8Clause3a (ι : Type) (S : Set ι) (U K : Set F1PhasePt) (Δ : ι → Fin 3 → F1ZSym)
    (δ rP M A R_p : ℝ) (hU : IsOpen U) (hδ : 0 < δ) (hrP : 0 < rP) (hM : 0 ≤ M) (hA : 0 < A)
    (hRp : 0 ≤ R_p) (hsub : f4Thicken (f4Thicken K δ 0) 0 rP ⊆ U)
    (hAna : ∀ μ ∈ S, ∀ i : Fin 3, ∀ l' : ℕ, AnalyticOnNhd ℂ (f1ZPiece (Δ μ i) (-((l' + 2 : ℕ) : ℤ))) U)
    (hb : ∀ μ ∈ S, ∀ i : Fin 3, ∀ l' : ℕ, ∀ z ∈ f4Thicken (f4Thicken K δ 0) 0 rP,
      ‖Δ μ i (-((l' + 2 : ℕ) : ℤ)) z.1 z.2‖ ≤ M * A ^ (l' + 2) * ((l' + 2).factorial : ℝ))
    (hp : ∀ z ∈ f4Thicken K δ 0, ∀ i : Fin 3, ‖z.2 i‖ ≤ R_p) :
    let M_1 : ℝ := 3 * M * R_p
    let C : ℝ := 3 / rP
    let D : ℝ := max 1 (max A (Real.exp 1 * C / δ))
    ∀ μ ∈ S, ∀ q ∈ K, ∀ r : ℕ, ‖f1EulerInnerDrop (Δ μ) r q.1 q.2‖ ≤ f4RelInnerBound M_1 D r := by
  intro M_1 C D μ hμ q hq r
  have hD1 : 1 ≤ D := le_max_left _ _
  have hDA : A ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hDC : Real.exp 1 * C / δ ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hM1_nn : 0 ≤ M_1 := by positivity
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  cases r with
  | zero =>
    simp [f1EulerInnerDrop, f1EulerPrefix, f1DropOne, f4RelInnerBound]
  | succ r =>
    have hqU : q ∈ U := hsub ⟨q, ⟨q, hq, Metric.mem_closedBall_self hδ.le, Metric.mem_closedBall_self le_rfl⟩,
      Metric.mem_closedBall_self le_rfl, Metric.mem_closedBall_self hrP.le⟩
    have hexp := s8EulerInnerDrop_eq_iterSum hU (Δ μ) (hAna μ hμ) (r + 1) q hqU
    change ‖f1Piece (f1EulerInnerDrop (Δ μ)) (r + 1) q‖ ≤ _
    rw [hexp, Finset.sum_range_succ']
    have h0 : s8IterSum (Δ μ) 0 (r + 1) q = 0 := by simp [s8IterSum, s8Seqs]
    rw [h0, add_zero]
    have hterm_n : ∀ n ∈ Finset.range (r + 1),
        ‖s8IterSum (Δ μ) (n + 1) (r + 1) q‖ ≤
          (((r + 1).factorial : ℝ) * (4 * D) ^ (r + 1)) * (4 * M_1 * D) ^ (n + 1) := by
      intro n hn
      have hnr : n + 1 ≤ r + 1 := by have := Finset.mem_range.mp hn; omega
      have hLbound : ∀ L ∈ s8Seqs (n + 1) (r + 1),
          ‖s8ApplySeq (Δ μ) L q‖ ≤
            ((r + 1).factorial : ℝ) * (2 : ℝ) ^ ((r + 1) + (n + 1)) *
              M_1 ^ (n + 1) * D ^ ((r + 1) + (n + 1)) := by
        intro L hL
        have ⟨hlen, hdrop⟩ := s8Seqs_props (n + 1) (r + 1) L hL
        have hnc := s8Nested_Y_Cauchy hU (Δ μ) hδ hrP hM hA hRp hsub (hAna μ hμ) (hb μ hμ) hp L q hq
        set Lsum := (L.map fun p => p.1 + 2).sum
        set Ktot := (L.map Prod.snd).sum
        have hLK : Lsum + Ktot = (r + 1) + (n + 1) := by
          have haux : ∀ M : List (ℕ × ℕ),
              (M.map fun p => p.1 + 2).sum + (M.map Prod.snd).sum = s8SeqDrop M + M.length := by
            intro Ms
            induction Ms with
            | nil => simp [s8SeqDrop]
            | cons p t ihM => simp [s8SeqDrop] at ihM ⊢; omega
          rw [haux L, hdrop, hlen]
        have hdiv : ((s8DivProd L : ℝ))⁻¹ ≤ (((n + 1).factorial : ℝ))⁻¹ := by
          have hge : (n + 1).factorial ≤ s8DivProd L := by rw [← hlen]; exact s8DivProd_ge_fact L
          have hpos : (0 : ℝ) < ((n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n + 1)
          exact inv_anti₀ hpos (by exact_mod_cast hge)
        have hfact : ((L.map fun p => (p.1 + 2).factorial).prod : ℝ) * (Ktot.factorial : ℝ) ≤
            (((r + 1) + (n + 1)).factorial : ℝ) := by
          have h1 : (L.map fun p => (p.1 + 2).factorial).prod ≤ Lsum.factorial := by
            have heq : (L.map fun p => (p.1 + 2).factorial) = ((L.map fun p => p.1 + 2).map Nat.factorial) := by
              rw [List.map_map]; rfl
            rw [heq]; exact s8List_prod_fact_le _
          have h2 : (L.map fun p => (p.1 + 2).factorial).prod * Ktot.factorial ≤
              ((r + 1) + (n + 1)).factorial := by
            calc
              (L.map fun p => (p.1 + 2).factorial).prod * Ktot.factorial
                ≤ Lsum.factorial * Ktot.factorial := Nat.mul_le_mul_right _ h1
              _ ≤ (Lsum + Ktot).factorial := s8Fact_mul_le _ _
              _ = ((r + 1) + (n + 1)).factorial := by rw [hLK]
          rw [s8List_prod_natCast_eq L (fun p => (p.1 + 2).factorial), ← Nat.cast_mul]
          exact Nat.cast_le.mpr h2
        have hpow : A ^ Lsum * (C ^ Ktot * (Real.exp 1 / δ) ^ Ktot) ≤ D ^ ((r + 1) + (n + 1)) := by
          have h1 : A ^ Lsum ≤ D ^ Lsum := pow_le_pow_left₀ hA.le hDA Lsum
          have h2 : C ^ Ktot * (Real.exp 1 / δ) ^ Ktot = (Real.exp 1 * C / δ) ^ Ktot := by
            rw [← mul_pow]; congr 1; ring
          have h3 : (Real.exp 1 * C / δ) ^ Ktot ≤ D ^ Ktot := by
            refine pow_le_pow_left₀ ?_ hDC Ktot
            have : 0 ≤ C := by positivity
            positivity
          calc
            A ^ Lsum * (C ^ Ktot * (Real.exp 1 / δ) ^ Ktot)
              ≤ D ^ Lsum * D ^ Ktot := by rw [h2]; exact mul_le_mul h1 h3 (by positivity) (pow_nonneg hD_pos.le _)
            _ = D ^ (Lsum + Ktot) := (pow_add D Lsum Ktot).symm
            _ = D ^ ((r + 1) + (n + 1)) := by rw [hLK]
        have hratio : (((n + 1).factorial : ℝ))⁻¹ * (((r + 1) + (n + 1)).factorial : ℝ) ≤
            ((r + 1).factorial : ℝ) * (2 : ℝ) ^ ((r + 1) + (n + 1)) := by
          have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (r + 1) (n + 1))
          rw [Nat.add_sub_cancel_left] at hch
          have hn_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n + 1)
          have heq : (((n + 1).factorial : ℝ))⁻¹ * (((r + 1) + (n + 1)).factorial : ℝ) =
              ((r + 1).factorial : ℝ) * (((r + 1) + (n + 1)).choose (r + 1) : ℝ) := by
            have hchR : (((r + 1) + (n + 1)).choose (r + 1) : ℝ) * ((r + 1).factorial : ℝ) *
                ((n + 1).factorial : ℝ) = (((r + 1) + (n + 1)).factorial : ℝ) := by exact_mod_cast hch
            field_simp [hn_pos.ne']
            linarith
          rw [heq]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast s8Choose_le_two_pow _ _) (by positivity)
        have hrearr : ((s8DivProd L : ℝ))⁻¹ * M_1 ^ L.length * A ^ Lsum *
              ((L.map fun p => (p.1 + 2).factorial).prod : ℝ) * C ^ Ktot *
              (Real.exp 1 / δ) ^ Ktot * (Ktot.factorial : ℝ) =
            ((s8DivProd L : ℝ))⁻¹ *
              (((L.map fun p => (p.1 + 2).factorial).prod : ℝ) * (Ktot.factorial : ℝ)) *
              M_1 ^ L.length *
              (A ^ Lsum * (C ^ Ktot * (Real.exp 1 / δ) ^ Ktot)) := by ring
        calc
          ‖s8ApplySeq (Δ μ) L q‖
            ≤ ((s8DivProd L : ℝ))⁻¹ *
                (((L.map fun p => (p.1 + 2).factorial).prod : ℝ) * (Ktot.factorial : ℝ)) *
                M_1 ^ L.length *
                (A ^ Lsum * (C ^ Ktot * (Real.exp 1 / δ) ^ Ktot)) := by rw [← hrearr]; exact hnc
          _ ≤ (((n + 1).factorial : ℝ))⁻¹ * (((r + 1) + (n + 1)).factorial : ℝ) *
                M_1 ^ (n + 1) * D ^ ((r + 1) + (n + 1)) := by
              rw [hlen]
              have hprod_nn : (0 : ℝ) ≤ ((L.map fun p => (p.1 + 2).factorial).prod : ℝ) :=
                s8List_prod_natCast_nonneg L (fun p => (p.1 + 2).factorial)
              have ha := mul_le_mul hdiv hfact (by positivity) (by positivity)
              have hb' := mul_le_mul_of_nonneg_right ha (pow_nonneg hM1_nn (n + 1))
              have hC_nn : 0 ≤ A ^ Lsum * (C ^ Ktot * (Real.exp 1 / δ) ^ Ktot) := by
                have : 0 ≤ C := by positivity
                positivity
              exact mul_le_mul hb' hpow hC_nn (by positivity)
          _ ≤ (((r + 1).factorial : ℝ) * (2 : ℝ) ^ ((r + 1) + (n + 1))) *
                M_1 ^ (n + 1) * D ^ ((r + 1) + (n + 1)) := by
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hratio (pow_nonneg hM1_nn _))
                (pow_nonneg hD_pos.le _)
      have hcnt : ((s8Seqs (n + 1) (r + 1)).length : ℝ) ≤ (2 : ℝ) ^ ((r + 1) + (n + 1)) := by
        rw [s8Seqs_length_eq (n + 1) (r + 1) (by omega) hnr]
        have h1 : ((r + 1) + (n + 1) - 1).choose (2 * (n + 1) - 1) ≤ 2 ^ ((r + 1) + (n + 1) - 1) :=
          s8Choose_le_two_pow _ _
        have h2 : 2 ^ ((r + 1) + (n + 1) - 1) ≤ 2 ^ ((r + 1) + (n + 1)) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast h1.trans h2
      have hlist_le : ∀ (Ms : List (List (ℕ × ℕ))) (B : ℝ), 0 ≤ B →
          (∀ L ∈ Ms, ‖s8ApplySeq (Δ μ) L q‖ ≤ B) →
          ‖(Ms.map fun L => s8ApplySeq (Δ μ) L q).sum‖ ≤ (Ms.length : ℝ) * B := by
        intro Ms B _ hMs
        induction Ms with
        | nil => simp
        | cons a t ihM =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          calc
            ‖s8ApplySeq (Δ μ) a q + (t.map fun L => s8ApplySeq (Δ μ) L q).sum‖
              ≤ ‖s8ApplySeq (Δ μ) a q‖ + ‖(t.map fun L => s8ApplySeq (Δ μ) L q).sum‖ := norm_add_le _ _
            _ ≤ B + (t.length : ℝ) * B := add_le_add (hMs a (by simp)) (ihM fun b hb => hMs b (by simp [hb]))
            _ = ((t.length : ℝ) + 1) * B := by ring
      have hB_nn : 0 ≤ ((r + 1).factorial : ℝ) * (2 : ℝ) ^ ((r + 1) + (n + 1)) *
          M_1 ^ (n + 1) * D ^ ((r + 1) + (n + 1)) := by positivity
      calc
        ‖s8IterSum (Δ μ) (n + 1) (r + 1) q‖
          ≤ ((s8Seqs (n + 1) (r + 1)).length : ℝ) *
              (((r + 1).factorial : ℝ) * (2 : ℝ) ^ ((r + 1) + (n + 1)) *
                M_1 ^ (n + 1) * D ^ ((r + 1) + (n + 1))) := hlist_le _ _ hB_nn hLbound
        _ ≤ (2 : ℝ) ^ ((r + 1) + (n + 1)) *
              (((r + 1).factorial : ℝ) * (2 : ℝ) ^ ((r + 1) + (n + 1)) *
                M_1 ^ (n + 1) * D ^ ((r + 1) + (n + 1))) := mul_le_mul_of_nonneg_right hcnt hB_nn
        _ = (((r + 1).factorial : ℝ) * (4 * D) ^ (r + 1)) * (4 * M_1 * D) ^ (n + 1) := by
            rw [show (4 : ℝ) = 2 * 2 by norm_num]
            simp only [pow_add, mul_pow]
            ring
    have hsum_le : ‖∑ n ∈ Finset.range (r + 1), s8IterSum (Δ μ) (n + 1) (r + 1) q‖ ≤
        (((r + 1).factorial : ℝ) * (4 * D) ^ (r + 1)) *
          ∑ n ∈ Finset.Icc 1 (r + 1), (4 * M_1 * D) ^ n := by
      calc
        ‖∑ n ∈ Finset.range (r + 1), s8IterSum (Δ μ) (n + 1) (r + 1) q‖
          ≤ ∑ n ∈ Finset.range (r + 1), ‖s8IterSum (Δ μ) (n + 1) (r + 1) q‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.range (r + 1),
              (((r + 1).factorial : ℝ) * (4 * D) ^ (r + 1)) * (4 * M_1 * D) ^ (n + 1) :=
            Finset.sum_le_sum hterm_n
        _ = (((r + 1).factorial : ℝ) * (4 * D) ^ (r + 1)) *
              ∑ n ∈ Finset.range (r + 1), (4 * M_1 * D) ^ (n + 1) := by rw [← Finset.mul_sum]
        _ = (((r + 1).factorial : ℝ) * (4 * D) ^ (r + 1)) *
              ∑ n ∈ Finset.Icc 1 (r + 1), (4 * M_1 * D) ^ n := by
            congr 1
            refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
            · intro n hn; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hn; omega⟩
            · intro a _ b _ h; omega
            · intro m hm
              have hm' := Finset.mem_Icc.mp hm
              exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
            · intro _ _; rfl
    have hgeom := s8Geom_sum_le_one_add_pow (show 0 ≤ 4 * M_1 * D by positivity) (r + 1)
    calc
      ‖∑ n ∈ Finset.range (r + 1), s8IterSum (Δ μ) (n + 1) (r + 1) q‖
        ≤ (((r + 1).factorial : ℝ) * (4 * D) ^ (r + 1)) * (1 + 4 * M_1 * D) ^ (r + 1) :=
          hsum_le.trans (mul_le_mul_of_nonneg_left hgeom (by positivity))
      _ = f4RelInnerBound M_1 D (r + 1) := by
          unfold f4RelInnerBound; rw [mul_assoc, ← mul_pow]

/-! ### Part 5: Clause (3b) Gevrey-1 Bound for the Formal Adjoint `P^*` -/

private theorem s8Clause3b (ι : Type) (S : Set ι) (U K K_1 : Set F1PhasePt) (P : ι → F1DropSym)
    (rY rP M_0 A_0 : ℝ) (hU : IsOpen U) (hUc : f1IsConic U) (hrY : 0 < rY) (hrP : 0 < rP)
    (hKK1 : f4Thicken K rY rP ⊆ K_1) (hK1U : K_1 ⊆ U)
    (hsym : ∀ z ∈ K_1, (z.1, -z.2) ∈ K_1)
    (hAna : ∀ μ ∈ S, ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece (P μ) r) U)
    (hGev : f1DropHasUniformGevrey S K_1 P M_0 A_0) :
    f1DropHasUniformGevrey S K (fun μ => f1DropAdjoint (P μ)) M_0 (A_0 + 3 / (rY * rP)) := by
  rcases hGev with ⟨hM0, hA0, hGevμ⟩
  refine ⟨hM0, by positivity, fun μ hμ => ⟨hM0, by positivity, fun r q hq => ?_⟩⟩
  have hterm : ∀ s ∈ Finset.range (r + 1),
      ‖f1MultiSum (r - s) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (f1IterY α (f1NegMom (f1Piece (P μ) s))) q)‖ ≤
        M_0 * A_0 ^ s * (3 / (rY * rP)) ^ (r - s) * (r.factorial : ℝ) := by
    intro s hs
    have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hNegAna : AnalyticOnNhd ℂ (f1NegMom (f1Piece (P μ) s)) U := by
      intro z hz
      have hnegz : (z.1, -z.2) ∈ U := by
        simpa [neg_one_smul] using hUc z hz (-1) (by norm_num)
      let L : F1PhasePt →L[ℂ] F1PhasePt :=
        (ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod
          (-(ContinuousLinearMap.snd ℂ F1Coord F1Coord))
      have hLz : L z = (z.1, -z.2) := rfl
      exact (show AnalyticAt ℂ (f1Piece (P μ) s ∘ L) z from
        (hAna μ hμ s (L z) (by rwa [hLz])).comp (L.analyticAt z))
    have hNegB : ∀ z ∈ f4PolyBall q rY rP,
        ‖f1NegMom (f1Piece (P μ) s) z‖ ≤ M_0 * A_0 ^ s * (s.factorial : ℝ) := by
      intro z hz
      have hzK1 : z ∈ K_1 := hKK1 ⟨q, hq, hz⟩
      exact (hGevμ μ hμ).2.2 s (z.1, -z.2) (hsym z hzK1)
    have hPsub : f4PolyBall q rY rP ⊆ U := fun z hz => hK1U (hKK1 ⟨q, hq, hz⟩)
    unfold f1MultiSum
    calc
      ‖∑ a0 ∈ Finset.range (r - s + 1), ∑ a1 ∈ Finset.range (r - s + 1 - a0),
          ((f1MultiFact ![a0, a1, r - s - a0 - a1] : ℂ))⁻¹ *
            f1IterP ![a0, a1, r - s - a0 - a1]
              (f1IterY ![a0, a1, r - s - a0 - a1] (f1NegMom (f1Piece (P μ) s))) q‖
        ≤ ∑ a0 ∈ Finset.range (r - s + 1), ∑ a1 ∈ Finset.range (r - s + 1 - a0),
            M_0 * A_0 ^ s * (r.factorial : ℝ) / (rY * rP) ^ (r - s) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a0 ha0 =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun a1 ha1 => ?_))
          set α : Fin 3 → ℕ := ![a0, a1, r - s - a0 - a1]
          have hlen : f4MultiLen α = r - s := by
            have ha0' : a0 ≤ r - s := by have := Finset.mem_range.mp ha0; omega
            have ha1' : a1 ≤ r - s - a0 := by have := Finset.mem_range.mp ha1; omega
            unfold f4MultiLen; simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
          have hc := s8Cauchy_6D hU hNegAna hrY hrP hPsub hNegB α α
          rw [hlen, ← mul_pow] at hc
          have hmf_pos : (0 : ℝ) < (f1MultiFact α : ℝ) := by unfold f1MultiFact; positivity
          rw [norm_mul, norm_inv, Complex.norm_natCast]
          have h1 : ((f1MultiFact α : ℝ))⁻¹ * ‖f1IterP α (f1IterY α (f1NegMom (f1Piece (P μ) s))) q‖ ≤
              (M_0 * A_0 ^ s * (s.factorial : ℝ)) * (f1MultiFact α : ℝ) / (rY * rP) ^ (r - s) := by
            have h := mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hmf_pos.le)
            have heq : ((f1MultiFact α : ℝ))⁻¹ *
                (M_0 * A_0 ^ s * (s.factorial : ℝ) * (f1MultiFact α : ℝ) * (f1MultiFact α : ℝ) /
                  (rY * rP) ^ (r - s)) =
                (M_0 * A_0 ^ s * (s.factorial : ℝ)) * (f1MultiFact α : ℝ) / (rY * rP) ^ (r - s) := by
              field_simp [hmf_pos.ne']
            linarith
          have hfact : (s.factorial : ℝ) * (f1MultiFact α : ℝ) ≤ (r.factorial : ℝ) := by
            have hle1 : f1MultiFact α ≤ (r - s).factorial := by
              rw [← hlen]; exact s8MultiFact_le_len_fact α
            have hle2 : s.factorial * f1MultiFact α ≤ r.factorial := by
              calc
                s.factorial * f1MultiFact α ≤ s.factorial * (r - s).factorial :=
                  Nat.mul_le_mul_left _ hle1
                _ ≤ (s + (r - s)).factorial := s8Fact_mul_le _ _
                _ = r.factorial := by rw [Nat.add_sub_of_le hsr]
            exact_mod_cast hle2
          have h2 : (M_0 * A_0 ^ s * (s.factorial : ℝ)) * (f1MultiFact α : ℝ) / (rY * rP) ^ (r - s) ≤
              M_0 * A_0 ^ s * (r.factorial : ℝ) / (rY * rP) ^ (r - s) := by
            rw [mul_assoc (M_0 * A_0 ^ s)]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfact (by positivity)) (by positivity)
          linarith
      _ = (∑ a0 ∈ Finset.range (r - s + 1), ∑ _a1 ∈ Finset.range (r - s + 1 - a0), (1 : ℝ)) *
            (M_0 * A_0 ^ s * (r.factorial : ℝ) / (rY * rP) ^ (r - s)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a0 _ => ?_
          rw [Finset.sum_mul]; simp
      _ ≤ (3 : ℝ) ^ (r - s) * (M_0 * A_0 ^ s * (r.factorial : ℝ) / (rY * rP) ^ (r - s)) :=
          mul_le_mul_of_nonneg_right (s8MultiCount_le_three_pow (r - s)) (by positivity)
      _ = M_0 * A_0 ^ s * (3 / (rY * rP)) ^ (r - s) * (r.factorial : ℝ) := by
          rw [div_pow]; ring
  unfold f1DropAdjoint
  calc
    ‖∑ s ∈ Finset.range (r + 1), f1MultiSum (r - s) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (f1IterY α (f1NegMom (f1Piece (P μ) s))) q)‖
      ≤ ∑ s ∈ Finset.range (r + 1),
          M_0 * A_0 ^ s * (3 / (rY * rP)) ^ (r - s) * (r.factorial : ℝ) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = M_0 * (∑ s ∈ Finset.range (r + 1), A_0 ^ s * (3 / (rY * rP)) ^ (r - s)) * (r.factorial : ℝ) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => by ring
    _ ≤ M_0 * (A_0 + 3 / (rY * rP)) ^ r * (r.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (s8Sum_pow_le_add_pow hA0.le (by positivity) r) hM0)
          (by positivity)

/-! ### Part 6: Compact Buffers, Joint Homogeneity, Parameter Jets, and Clauses (4)–(5) -/

private theorem s8Compact_polydisc_buffer {U K : Set F1PhasePt} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (r : ℝ) (K' : Set F1PhasePt), 0 < r ∧ IsCompact K' ∧ K' ⊆ U ∧
      f4Thicken K r r ⊆ K' := by
  have hex : ∀ q ∈ K, ∃ r : ℝ, 0 < r ∧ f4PolyBall q (2 * r) (2 * r) ⊆ U := by
    intro q hq
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU q (hKU hq)
    refine ⟨ε / 4, by linarith, fun z hz => hball ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    have hz1 : dist z.1 q.1 ≤ 2 * (ε / 4) := Metric.mem_closedBall.mp hz.1
    have hz2 : dist z.2 q.2 ≤ 2 * (ε / 4) := Metric.mem_closedBall.mp hz.2
    exact ⟨by linarith, by linarith⟩
  choose rfun hrfun_pos hrfun_sub using hex
  have hcov : K ⊆ ⋃ (q : K), Metric.ball q.1 (rfun q.1 q.2) := fun q hq =>
    Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hrfun_pos q hq)⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun q : K => Metric.ball q.1 (rfun q.1 q.2))
    (fun _ => Metric.isOpen_ball) hcov
  by_cases hte : t.Nonempty
  · let r0 : ℝ := t.inf' hte fun q => rfun q.1 q.2
    have hr0 : 0 < r0 := (Finset.lt_inf'_iff hte).mpr fun q _ => hrfun_pos q.1 q.2
    let K' : Set F1PhasePt := ⋃ q ∈ t, f4PolyBall q.1 (2 * rfun q.1 q.2) (2 * rfun q.1 q.2)
    refine ⟨r0, K', hr0, ?_, ?_, ?_⟩
    · refine t.isCompact_biUnion fun q _ => ?_
      exact (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    · intro z hz
      simp only [K', Set.mem_iUnion] at hz
      rcases hz with ⟨q, _, hzq⟩
      exact hrfun_sub q.1 q.2 hzq
    · intro w ⟨z, hzK, hw1, hw2⟩
      have hzc := ht hzK
      simp only [Set.mem_iUnion] at hzc
      rcases hzc with ⟨q, hqt, hzq⟩
      have hrle : r0 ≤ rfun q.1 q.2 := Finset.inf'_le (fun p : K => rfun p.1 p.2) hqt
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hzq
      rw [Metric.mem_closedBall] at hw1 hw2
      refine Set.mem_iUnion₂.mpr ⟨q, hqt, ?_, ?_⟩
      · rw [Metric.mem_closedBall]
        exact (dist_triangle w.1 z.1 q.1.1).trans (by linarith)
      · rw [Metric.mem_closedBall]
        exact (dist_triangle w.2 z.2 q.1.2).trans (by linarith)
  · rw [Finset.not_nonempty_iff_eq_empty] at hte
    have hKe : K = ∅ := Set.subset_eq_empty (by simpa [hte] using ht) rfl
    exact ⟨1, ∅, one_pos, isCompact_empty, Set.empty_subset U, by simp [hKe, f4Thicken]⟩

private theorem s8DirD_homog_Y (i : Fin 3) {d : ℤ} {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hhom : f1IsHomog d U f) :
    f1IsHomog d U (f1DY i f) := by
  intro q hq c hc
  have hcq : (q.1, c • q.2) ∈ U := hUc q hq c hc
  let S : F1PhasePt →L[ℂ] F1PhasePt :=
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod
      (c • ContinuousLinearMap.snd ℂ F1Coord F1Coord)
  have hEq : (fun z => f (S z)) =ᶠ[𝓝 q] fun z => c ^ d * f z := by
    filter_upwards [hU.mem_nhds hq] with z hz
    exact hhom z hz c hc
  have h1 : HasFDerivAt (fun z => f (S z)) ((fderiv ℂ f (S q)).comp S) q :=
    (hf (S q) hcq).differentiableAt.hasFDerivAt.comp q S.hasFDerivAt
  have h2 : HasFDerivAt (fun z => c ^ d * f z) (c ^ d • fderiv ℂ f q) q :=
    (hf q hq).differentiableAt.hasFDerivAt.const_mul (c ^ d)
  have heq_fd : (fderiv ℂ f (S q)).comp S = c ^ d • fderiv ℂ f q :=
    (h1.congr_of_eventuallyEq hEq.symm).unique h2
  have happ := congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (s8DirY i)) heq_fd
  simpa [f1DY, s8DirY, S] using happ

private theorem s8DirD_homog_P (i : Fin 3) {d : ℤ} {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hhom : f1IsHomog d U f) :
    f1IsHomog (d - 1) U (f1DP i f) := by
  intro q hq c hc
  have hcq : (q.1, c • q.2) ∈ U := hUc q hq c hc
  let S : F1PhasePt →L[ℂ] F1PhasePt :=
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod
      (c • ContinuousLinearMap.snd ℂ F1Coord F1Coord)
  have hEq : (fun z => f (S z)) =ᶠ[𝓝 q] fun z => c ^ d * f z := by
    filter_upwards [hU.mem_nhds hq] with z hz
    exact hhom z hz c hc
  have h1 : HasFDerivAt (fun z => f (S z)) ((fderiv ℂ f (S q)).comp S) q :=
    (hf (S q) hcq).differentiableAt.hasFDerivAt.comp q S.hasFDerivAt
  have h2 : HasFDerivAt (fun z => c ^ d * f z) (c ^ d • fderiv ℂ f q) q :=
    (hf q hq).differentiableAt.hasFDerivAt.const_mul (c ^ d)
  have heq_fd : (fderiv ℂ f (S q)).comp S = c ^ d • fderiv ℂ f q :=
    (h1.congr_of_eventuallyEq hEq.symm).unique h2
  have happ := congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (s8DirP i)) heq_fd
  have hSv : S (s8DirP i) = c • s8DirP i := by
    ext j <;> simp [S, s8DirP]
  rw [ContinuousLinearMap.comp_apply, hSv, map_smul, smul_eq_mul] at happ
  change c * f1DP i f (q.1, c • q.2) = c ^ d * f1DP i f q at happ
  have hpow : c ^ (d - 1) = c⁻¹ * c ^ d := by
    rw [zpow_sub₀ hc, zpow_one]; ring
  rw [hpow]
  have hmul := congrArg (fun w : ℂ => c⁻¹ * w) happ
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul] at hmul
  exact hmul.trans (by ring)

private theorem s8IterY_homog (α : Fin 3 → ℕ) {d : ℤ} {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hhom : f1IsHomog d U f) :
    f1IsHomog d U (f1IterY α f) := by
  have hstep : ∀ (i : Fin 3) (n : ℕ) {g : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ g U → f1IsHomog d U g → f1IsHomog d U ((f1DY i)^[n] g) := by
    intro i n
    induction n with
    | zero => intro _ _ h; exact h
    | succ n ih =>
      intro g hg hgh
      rw [Function.iterate_succ_apply]
      exact ih (s8DirD_analyticOnNhd (s8DirY i) hg) (s8DirD_homog_Y i hU hUc hg hgh)
  exact hstep 2 (α 2)
    (s8DirD_iter_analyticOnNhd (s8DirY 1) (α 1) (s8DirD_iter_analyticOnNhd (s8DirY 0) (α 0) hf))
    (hstep 1 (α 1) (s8DirD_iter_analyticOnNhd (s8DirY 0) (α 0) hf) (hstep 0 (α 0) hf hhom))

private theorem s8IterP_homog (β : Fin 3 → ℕ) {d : ℤ} {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hhom : f1IsHomog d U f) :
    f1IsHomog (d - (f4MultiLen β : ℤ)) U (f1IterP β f) := by
  have hstep : ∀ (i : Fin 3) (n : ℕ) {e : ℤ} {g : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ g U → f1IsHomog e U g → f1IsHomog (e - n) U ((f1DP i)^[n] g) := by
    intro i n
    induction n with
    | zero => intro e g _ h; simpa using h
    | succ n ih =>
      intro e g hg hgh
      rw [Function.iterate_succ_apply]
      have h1 := ih (s8DirD_analyticOnNhd (s8DirP i) hg) (s8DirD_homog_P i hU hUc hg hgh)
      have heq : (e - 1) - (n : ℤ) = e - ((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rwa [heq] at h1
  have h0 := hstep 0 (β 0) hf hhom
  have h1 := hstep 1 (β 1) (s8DirD_iter_analyticOnNhd (s8DirP 0) (β 0) hf) h0
  have h2 := hstep 2 (β 2)
    (s8DirD_iter_analyticOnNhd (s8DirP 1) (β 1) (s8DirD_iter_analyticOnNhd (s8DirP 0) (β 0) hf)) h1
  have heq : d - (β 0 : ℤ) - (β 1 : ℤ) - (β 2 : ℤ) = d - (f4MultiLen β : ℤ) := by
    unfold f4MultiLen; push_cast; ring
  rwa [heq] at h2

private theorem s8EulerInner_joint_formal {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {U : Set F1PhasePt} (hΩ : IsOpen Ω) (hU : IsOpen U) (hUc : f1IsConic U)
    {Δ : E → Fin 3 → F1ZSym}
    (hΔ : ∀ i : Fin 3, f4FamilyIsFormalAnalytic (-2) Ω U (fun μ => Δ μ i)) :
    f4FamilyIsFormalAnalytic 0 Ω U (fun μ => f1EulerInnerUnit (Δ μ)) := by
  have hpref : ∀ (r k : ℕ),
      AnalyticOnNhd ℂ (fun x : E × F1PhasePt => f1EulerPrefix (Δ x.1) r k x.2.1 x.2.2) (Ω ×ˢ U) ∧
      ∀ μ ∈ Ω, f1IsHomog (0 - (k : ℤ)) U (f1Piece (f1EulerPrefix (Δ μ) r) k) := by
    intro r
    induction r with
    | zero =>
      intro k
      cases k with
      | zero =>
        refine ⟨fun _ _ => analyticAt_const, fun _ _ q _ c _ => by simp [f1Piece, f1EulerPrefix, f1DropOne]⟩
      | succ k =>
        refine ⟨fun _ _ => analyticAt_const, fun _ _ q _ c _ => by simp [f1Piece, f1EulerPrefix, f1DropOne]⟩
    | succ r ih =>
      intro k
      by_cases hkr : k ≤ r
      · have heq : (fun x : E × F1PhasePt => f1EulerPrefix (Δ x.1) (r + 1) k x.2.1 x.2.2) =
            fun x => f1EulerPrefix (Δ x.1) r k x.2.1 x.2.2 := by
          ext x; conv_lhs => unfold f1EulerPrefix
          simp [hkr]
        have heq2 : ∀ μ, f1Piece (f1EulerPrefix (Δ μ) (r + 1)) k = f1Piece (f1EulerPrefix (Δ μ) r) k := by
          intro μ; ext q; unfold f1Piece; conv_lhs => unfold f1EulerPrefix
          simp [hkr]
        rw [heq]; simp_rw [heq2]; exact ih k
      · by_cases hkeq : k = r + 1
        · subst hkeq
          have hform : (fun x : E × F1PhasePt => f1EulerPrefix (Δ x.1) (r + 1) (r + 1) x.2.1 x.2.2) =
              fun x => -((r + 1 : ℂ))⁻¹ *
                ∑ i : Fin 3, x.2.2 i *
                  ∑ l' ∈ Finset.range (r + 1), ∑ s ∈ Finset.range (r + 1 - l'),
                    f1MultiSum (r - l' - s) fun α =>
                      ((f1MultiFact α : ℂ))⁻¹ *
                        f1IterP α (fun z => Δ x.1 i (-2 - (l' : ℤ)) z.1 z.2) x.2 *
                        f1IterY α (fun z => f1EulerPrefix (Δ x.1) r s z.1 z.2) x.2 := by
            ext x; conv_lhs => unfold f1EulerPrefix
            dsimp only
            rw [ite_eq_right (by omega : ¬ (r + 1 ≤ r)), ite_eq_left rfl]
            simp only [f1DropProd]; rfl
          refine ⟨?_, ?_⟩
          · rw [hform]
            intro x hx
            refine analyticAt_const.mul (Finset.analyticAt_fun_sum (Finset.univ : Finset (Fin 3)) fun i _ => ?_)
            have hpi : AnalyticAt ℂ (fun y : E × F1PhasePt => y.2.2 i) x :=
              ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
                ((ContinuousLinearMap.snd ℂ F1Coord F1Coord).comp
                  (ContinuousLinearMap.snd ℂ E F1PhasePt))).analyticAt x
            refine hpi.mul (Finset.analyticAt_fun_sum _ fun l' _ => Finset.analyticAt_fun_sum _ fun s _ => ?_)
            unfold f1MultiSum
            refine Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ => ?_
            exact (analyticAt_const.mul
              (s8JointIterP_analyticOnNhd _ hΩ hU ((hΔ i).2.2.2.2 l').1 x hx)).mul
              (s8JointIterY_analyticOnNhd _ hΩ hU (ih s).1 x hx)
          · intro μ hμ q hq c hc
            have h1 : f1Piece (f1EulerPrefix (Δ μ) (r + 1)) (r + 1) =
                fun z => -((r + 1 : ℂ))⁻¹ *
                  ∑ i : Fin 3, z.2 i *
                    ∑ l' ∈ Finset.range (r + 1), ∑ s ∈ Finset.range (r + 1 - l'),
                      f1MultiSum (r - l' - s) fun α =>
                        ((f1MultiFact α : ℂ))⁻¹ *
                          f1IterP α (f1ZPiece (Δ μ i) (-2 - (l' : ℤ))) z *
                          f1IterY α (f1Piece (f1EulerPrefix (Δ μ) r) s) z := by
              ext z; unfold f1Piece; conv_lhs => unfold f1EulerPrefix
              dsimp only
              rw [ite_eq_right (by omega : ¬ (r + 1 ≤ r)), ite_eq_left rfl]
              simp only [f1DropProd]; rfl
            rw [h1]
            simp only [Pi.smul_apply, smul_eq_mul]
            rw [mul_left_comm (c ^ _)]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l' hl' => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s hs => ?_
            unfold f1MultiSum
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a0 ha0 => Finset.sum_congr rfl fun a1 ha1 => ?_
            set α : Fin 3 → ℕ := ![a0, a1, r - l' - s - a0 - a1]
            have hlen : f4MultiLen α = r - l' - s := by
              have hl'le : l' ≤ r := by have := Finset.mem_range.mp hl'; omega
              have hsle : s ≤ r - l' := by have := Finset.mem_range.mp hs; omega
              have ha0le : a0 ≤ r - l' - s := by have := Finset.mem_range.mp ha0; omega
              have ha1le : a1 ≤ r - l' - s - a0 := by have := Finset.mem_range.mp ha1; omega
              unfold f4MultiLen; simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
            have hΔana : AnalyticOnNhd ℂ (f1ZPiece (Δ μ i) (-2 - (l' : ℤ))) U := by
              intro z hz
              have h := ((hΔ i).2.2.2.2 l').1 (μ, z) ⟨hμ, hz⟩
              exact h.comp (analyticAt_const.prod analyticAt_id)
            have hPana : AnalyticOnNhd ℂ (f1Piece (f1EulerPrefix (Δ μ) r) s) U := by
              intro z hz
              have h := (ih s).1 (μ, z) ⟨hμ, hz⟩
              exact h.comp (analyticAt_const.prod analyticAt_id)
            have hPh := s8IterP_homog α hU hUc hΔana (((hΔ i).2.2.2.2 l').2 μ hμ) q hq c hc
            have hYh := s8IterY_homog α hU hUc hPana ((ih s).2 μ hμ) q hq c hc
            rw [hPh, hYh]
            have hexp : c * c ^ (-2 - (l' : ℤ) - (f4MultiLen α : ℤ)) * c ^ ((0 : ℤ) - (s : ℤ)) =
                c ^ ((0 : ℤ) - ((r + 1 : ℕ) : ℤ)) := by
              have hsum_deg : (1 : ℤ) + (-2 - (l' : ℤ) - (f4MultiLen α : ℤ)) + ((0 : ℤ) - (s : ℤ)) =
                  (0 : ℤ) - ((r + 1 : ℕ) : ℤ) := by
                have hl'le : l' ≤ r := by have := Finset.mem_range.mp hl'; omega
                have hsle : s ≤ r - l' := by have := Finset.mem_range.mp hs; omega
                rw [hlen]; omega
              conv_lhs => arg 1; arg 1; rw [← zpow_one c]
              rw [← zpow_add₀ hc, ← zpow_add₀ hc, hsum_deg]
            calc
              (c * q.2 i) * (((f1MultiFact α : ℂ))⁻¹ *
                (c ^ (-2 - (l' : ℤ) - (f4MultiLen α : ℤ)) *
                  f1IterP α (f1ZPiece (Δ μ i) (-2 - (l' : ℤ))) q) *
                (c ^ ((0 : ℤ) - (s : ℤ)) * f1IterY α (f1Piece (f1EulerPrefix (Δ μ) r) s) q))
                = (c * c ^ (-2 - (l' : ℤ) - (f4MultiLen α : ℤ)) * c ^ ((0 : ℤ) - (s : ℤ))) *
                  (q.2 i * (((f1MultiFact α : ℂ))⁻¹ *
                    f1IterP α (f1ZPiece (Δ μ i) (-2 - (l' : ℤ))) q *
                    f1IterY α (f1Piece (f1EulerPrefix (Δ μ) r) s) q)) := by ring
              _ = c ^ ((0 : ℤ) - ((r + 1 : ℕ) : ℤ)) * _ := by rw [hexp]
        · have heq : (fun x : E × F1PhasePt => f1EulerPrefix (Δ x.1) (r + 1) k x.2.1 x.2.2) =
              fun _ => 0 := by
            ext x; conv_lhs => unfold f1EulerPrefix
            simp [hkr, hkeq]
          have heq2 : ∀ μ, f1Piece (f1EulerPrefix (Δ μ) (r + 1)) k = fun _ => 0 := by
            intro μ; ext q; unfold f1Piece; conv_lhs => unfold f1EulerPrefix
            simp [hkr, hkeq]
          rw [heq]; simp_rw [heq2]
          exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ _ _ => by simp⟩
  refine ⟨hΩ, hU, hUc, fun μ _ d hd q _ => by dsimp only; unfold f1EulerInnerUnit f1OfDrop; rw [ite_eq_right (by omega)], fun r => ?_⟩
  have hEq : (fun x : E × F1PhasePt => f1EulerInnerUnit (Δ x.1) (0 - (r : ℤ)) x.2.1 x.2.2) =
      fun x => f1EulerPrefix (Δ x.1) r r x.2.1 x.2.2 := by
    ext x
    unfold f1EulerInnerUnit f1OfDrop f1EulerInnerDrop
    have hle : (0 : ℤ) - (r : ℤ) ≤ 0 := by omega
    rw [ite_eq_left hle]
    have hto : (0 - ((0 : ℤ) - (r : ℤ))).toNat = r := by omega
    rw [hto]
  have hEq2 : ∀ μ, f1ZPiece (f1EulerInnerUnit (Δ μ)) (0 - (r : ℤ)) =
      f1Piece (f1EulerPrefix (Δ μ) r) r := by
    intro μ; ext q
    exact congrFun hEq (μ, q)
  rw [hEq]; simp_rw [hEq2]
  exact hpref r r

/-- Commutation of `iteratedDeriv k` in a holomorphic parameter `a` with spatial derivative `s8DirD v`. -/
private theorem s8IteratedDeriv_comm_dirD (v : F1PhasePt) (k : ℕ) {a0 : ℂ} {r_a : ℝ}
    {U : Set F1PhasePt} (hr : 0 < r_a) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball a0 r_a ×ˢ U)) :
    ∀ q ∈ U, iteratedDeriv k (fun a => s8DirD v (fun z => F (a, z)) q) a0 =
      s8DirD v (fun z => iteratedDeriv k (fun a => F (a, z)) a0) q := by
  have hstep : ∀ (G : ℂ × F1PhasePt → ℂ),
      AnalyticOnNhd ℂ G (Metric.ball a0 r_a ×ˢ U) →
      (∀ q ∈ U, deriv (fun a => s8DirD v (fun z => G (a, z)) q) a0 =
        s8DirD v (fun z => deriv (fun a => G (a, z)) a0) q) ∧
      AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => deriv (fun a => G (a, x.2)) x.1)
        (Metric.ball a0 r_a ×ˢ U) := by
    intro G hG
    have hda : ∀ (x : ℂ × F1PhasePt), x ∈ Metric.ball a0 r_a ×ˢ U →
        deriv (fun a => G (a, x.2)) x.1 = fderiv ℂ G x ((1 : ℂ), (0 : F1PhasePt)) := by
      intro x hx
      have h1 := (hG x hx).differentiableAt.hasFDerivAt
      have h2 : HasDerivAt (fun a : ℂ => (a, x.2)) ((1 : ℂ), (0 : F1PhasePt)) x.1 :=
        (hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2)
      exact (h1.comp_hasDerivAt x.1 h2).deriv
    have hG_da : AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => deriv (fun a => G (a, x.2)) x.1)
        (Metric.ball a0 r_a ×ˢ U) := by
      intro x hx
      have hfd : AnalyticAt ℂ (fun y : ℂ × F1PhasePt => fderiv ℂ G y ((1 : ℂ), (0 : F1PhasePt))) x :=
        ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : F1PhasePt))).analyticAt _).comp (hG x hx).fderiv
      have hev : (fun y : ℂ × F1PhasePt => deriv (fun a => G (a, y.2)) y.1) =ᶠ[𝓝 x]
          fun y => fderiv ℂ G y ((1 : ℂ), (0 : F1PhasePt)) := by
        filter_upwards [(Metric.isOpen_ball.prod hU).mem_nhds hx] with y hy
        exact hda y hy
      exact hfd.congr hev.symm
    refine ⟨fun q hq => ?_, hG_da⟩
    have ha0 : a0 ∈ Metric.ball a0 r_a := Metric.mem_ball_self hr
    have hG_v := s8JointDirD_analyticOnNhd v Metric.isOpen_ball hU hG
    have hLHS : deriv (fun a => s8DirD v (fun z => G (a, z)) q) a0 =
        fderiv ℂ (fderiv ℂ G) (a0, q) ((1 : ℂ), (0 : F1PhasePt)) ((0 : ℂ), v) := by
      have hev1 : (fun a => s8DirD v (fun z => G (a, z)) q) =ᶠ[𝓝 a0]
          fun a => fderiv ℂ G (a, q) ((0 : ℂ), v) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds ha0] with a ha
        exact s8JointDirD_eq v hG ha hq
      rw [hev1.deriv_eq]
      have hd := (hG (a0, q) ⟨ha0, hq⟩).fderiv.differentiableAt.hasFDerivAt
      have h2 : HasDerivAt (fun a : ℂ => (a, q)) ((1 : ℂ), (0 : F1PhasePt)) a0 :=
        (hasDerivAt_id a0).prodMk (hasDerivAt_const a0 q)
      have hcomp := ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), v)).hasFDerivAt.comp (a0, q) hd).comp_hasDerivAt a0 h2
      exact hcomp.deriv
    have hRHS : s8DirD v (fun z => deriv (fun a => G (a, z)) a0) q =
        fderiv ℂ (fderiv ℂ G) (a0, q) ((0 : ℂ), v) ((1 : ℂ), (0 : F1PhasePt)) := by
      have hev1 : (fun z => deriv (fun a => G (a, z)) a0) =ᶠ[𝓝 q]
          fun z => fderiv ℂ G (a0, z) ((1 : ℂ), (0 : F1PhasePt)) := by
        filter_upwards [hU.mem_nhds hq] with z hz
        exact hda (a0, z) ⟨ha0, hz⟩
      unfold s8DirD
      rw [hev1.fderiv_eq]
      have hd := (hG (a0, q) ⟨ha0, hq⟩).fderiv.differentiableAt.hasFDerivAt
      have h2 : HasFDerivAt (fun z : F1PhasePt => (a0, z)) (ContinuousLinearMap.inr ℂ ℂ F1PhasePt) q :=
        (hasFDerivAt_const a0 q).prodMk (hasFDerivAt_id q)
      have hcomp := ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : F1PhasePt))).hasFDerivAt.comp (a0, q) hd).comp q h2
      exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) hcomp.fderiv
    rw [hLHS, hRHS]
    have hreg : ∀ᶠ y in 𝓝 (a0, q), HasFDerivAt G (fderiv ℂ G y) y :=
      (hG (a0, q) ⟨ha0, hq⟩).eventually_analyticAt.mono fun _ hy => hy.differentiableAt.hasFDerivAt
    exact second_derivative_symmetric_of_eventually hreg
      (hG (a0, q) ⟨ha0, hq⟩).fderiv.differentiableAt.hasFDerivAt ((1 : ℂ), (0 : F1PhasePt)) ((0 : ℂ), v)
  induction k generalizing F with
  | zero => intro q _; simp
  | succ k ih =>
    intro q hq
    rw [iteratedDeriv_succ']
    have hG_v := s8JointDirD_analyticOnNhd v Metric.isOpen_ball hU hF
    have ⟨_, hF_da⟩ := hstep F hF
    have hderiv_eq : (fun a => deriv (fun b => s8DirD v (fun z => F (b, z)) q) a) =ᶠ[𝓝 a0]
        fun a => s8DirD v (fun z => deriv (fun b => F (b, z)) a) q := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with a ha
      obtain ⟨r', hr', hsub'⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball a ha
      have hF' : AnalyticOnNhd ℂ F (Metric.ball a r' ×ˢ U) :=
        hF.mono (Set.prod_mono hsub' subset_rfl)
      have hda : ∀ (x : ℂ × F1PhasePt), x ∈ Metric.ball a r' ×ˢ U →
          deriv (fun b => F (b, x.2)) x.1 = fderiv ℂ F x ((1 : ℂ), (0 : F1PhasePt)) := by
        intro x hx
        have h1 := (hF' x hx).differentiableAt.hasFDerivAt
        have h2 : HasDerivAt (fun b : ℂ => (b, x.2)) ((1 : ℂ), (0 : F1PhasePt)) x.1 :=
          (hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2)
        exact (h1.comp_hasDerivAt x.1 h2).deriv
      have ha' : a ∈ Metric.ball a r' := Metric.mem_ball_self hr'
      have hLHS : deriv (fun b => s8DirD v (fun z => F (b, z)) q) a =
          fderiv ℂ (fderiv ℂ F) (a, q) ((1 : ℂ), (0 : F1PhasePt)) ((0 : ℂ), v) := by
        have hev1 : (fun b => s8DirD v (fun z => F (b, z)) q) =ᶠ[𝓝 a]
            fun b => fderiv ℂ F (b, q) ((0 : ℂ), v) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds ha'] with b hb
          exact s8JointDirD_eq v hF' hb hq
        rw [hev1.deriv_eq]
        have hd := (hF' (a, q) ⟨ha', hq⟩).fderiv.differentiableAt.hasFDerivAt
        have h2 : HasDerivAt (fun b : ℂ => (b, q)) ((1 : ℂ), (0 : F1PhasePt)) a :=
          (hasDerivAt_id a).prodMk (hasDerivAt_const a q)
        exact (((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), v)).hasFDerivAt.comp (a, q) hd).comp_hasDerivAt a h2).deriv
      have hRHS : s8DirD v (fun z => deriv (fun b => F (b, z)) a) q =
          fderiv ℂ (fderiv ℂ F) (a, q) ((0 : ℂ), v) ((1 : ℂ), (0 : F1PhasePt)) := by
        have hev1 : (fun z => deriv (fun b => F (b, z)) a) =ᶠ[𝓝 q]
            fun z => fderiv ℂ F (a, z) ((1 : ℂ), (0 : F1PhasePt)) := by
          filter_upwards [hU.mem_nhds hq] with z hz
          exact hda (a, z) ⟨ha', hz⟩
        unfold s8DirD; rw [hev1.fderiv_eq]
        have hd := (hF' (a, q) ⟨ha', hq⟩).fderiv.differentiableAt.hasFDerivAt
        have h2 : HasFDerivAt (fun z : F1PhasePt => (a, z)) (ContinuousLinearMap.inr ℂ ℂ F1PhasePt) q :=
          (hasFDerivAt_const a q).prodMk (hasFDerivAt_id q)
        have hcomp := ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : F1PhasePt))).hasFDerivAt.comp (a, q) hd).comp q h2
        exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) hcomp.fderiv
      rw [hLHS, hRHS]
      have hreg : ∀ᶠ y in 𝓝 (a, q), HasFDerivAt F (fderiv ℂ F y) y :=
        (hF' (a, q) ⟨ha', hq⟩).eventually_analyticAt.mono fun _ hy => hy.differentiableAt.hasFDerivAt
      exact second_derivative_symmetric_of_eventually hreg
        (hF' (a, q) ⟨ha', hq⟩).fderiv.differentiableAt.hasFDerivAt ((1 : ℂ), (0 : F1PhasePt)) ((0 : ℂ), v)
    rw [hderiv_eq.iteratedDeriv_eq k]
    have hih := ih hF_da q hq
    rw [hih]
    have hev2 : Set.EqOn (fun z => iteratedDeriv k (fun a => deriv (fun b => F (b, z)) a) a0)
        (fun z => iteratedDeriv (k + 1) (fun a => F (a, z)) a0) U := by
      intro z _; exact (congrFun (iteratedDeriv_succ' (n := k) (f := fun a => F (a, z))) a0).symm
    exact s8DirD_congr v hU hev2 hq

private theorem s8IteratedDeriv_comm_iterDirD (v : F1PhasePt) (n k : ℕ) {a0 : ℂ} {r_a : ℝ}
    {U : Set F1PhasePt} (hr : 0 < r_a) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball a0 r_a ×ˢ U)) :
    ∀ q ∈ U, iteratedDeriv k (fun a => (s8DirD v)^[n] (fun z => F (a, z)) q) a0 =
      (s8DirD v)^[n] (fun z => iteratedDeriv k (fun a => F (a, z)) a0) q := by
  induction n generalizing F with
  | zero => intro q _; simp
  | succ n ih =>
    intro q hq
    have h1 := s8JointDirD_analyticOnNhd v Metric.isOpen_ball hU hF
    have hih := ih h1 q hq
    simp only [Function.iterate_succ_apply]
    rw [hih]
    exact s8DirD_iter_congr v n hU (fun z hz => s8IteratedDeriv_comm_dirD v k hr hU hF z hz) hq

private theorem s8IteratedDeriv_comm_iterY (α : Fin 3 → ℕ) (k : ℕ) {a0 : ℂ} {r_a : ℝ}
    {U : Set F1PhasePt} (hr : 0 < r_a) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball a0 r_a ×ˢ U)) :
    ∀ q ∈ U, iteratedDeriv k (fun a => f1IterY α (fun z => F (a, z)) q) a0 =
      f1IterY α (fun z => iteratedDeriv k (fun a => F (a, z)) a0) q := by
  intro q hq
  unfold f1IterY
  simp only [s8DY_eq]
  have h0 := s8JointDirD_iter_analyticOnNhd (s8DirY 0) (α 0) Metric.isOpen_ball hU hF
  have h1 := s8JointDirD_iter_analyticOnNhd (s8DirY 1) (α 1) Metric.isOpen_ball hU h0
  rw [s8IteratedDeriv_comm_iterDirD (s8DirY 2) (α 2) k hr hU h1 q hq]
  refine s8DirD_iter_congr (s8DirY 2) (α 2) hU (fun z hz => ?_) hq
  rw [s8IteratedDeriv_comm_iterDirD (s8DirY 1) (α 1) k hr hU h0 z hz]
  exact s8DirD_iter_congr (s8DirY 1) (α 1) hU
    (fun w hw => s8IteratedDeriv_comm_iterDirD (s8DirY 0) (α 0) k hr hU hF w hw) hz

private theorem s8IteratedDeriv_comm_iterP (β : Fin 3 → ℕ) (k : ℕ) {a0 : ℂ} {r_a : ℝ}
    {U : Set F1PhasePt} (hr : 0 < r_a) (hU : IsOpen U) {F : ℂ × F1PhasePt → ℂ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball a0 r_a ×ˢ U)) :
    ∀ q ∈ U, iteratedDeriv k (fun a => f1IterP β (fun z => F (a, z)) q) a0 =
      f1IterP β (fun z => iteratedDeriv k (fun a => F (a, z)) a0) q := by
  intro q hq
  unfold f1IterP
  simp only [s8DP_eq]
  have h0 := s8JointDirD_iter_analyticOnNhd (s8DirP 0) (β 0) Metric.isOpen_ball hU hF
  have h1 := s8JointDirD_iter_analyticOnNhd (s8DirP 1) (β 1) Metric.isOpen_ball hU h0
  rw [s8IteratedDeriv_comm_iterDirD (s8DirP 2) (β 2) k hr hU h1 q hq]
  refine s8DirD_iter_congr (s8DirP 2) (β 2) hU (fun z hz => ?_) hq
  rw [s8IteratedDeriv_comm_iterDirD (s8DirP 1) (β 1) k hr hU h0 z hz]
  exact s8DirD_iter_congr (s8DirP 1) (β 1) hU
    (fun w hw => s8IteratedDeriv_comm_iterDirD (s8DirP 0) (β 0) k hr hU hF w hw) hz

private theorem s8IteratedDeriv_mul_div_fact (k : ℕ) {a0 : ℂ} {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f a0) (hg : AnalyticAt ℂ g a0) :
    ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => f a * g a) a0 =
      ∑ j ∈ Finset.range (k + 1),
        (((j.factorial : ℂ))⁻¹ * iteratedDeriv j f a0) *
        ((((k - j).factorial : ℂ))⁻¹ * iteratedDeriv (k - j) g a0) := by
  have hL : iteratedDeriv k (fun a => f a * g a) a0 =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * iteratedDeriv j f a0 * iteratedDeriv (k - j) g a0 := by
    have hcont : ∀ m, ContDiffAt ℂ m f a0 ∧ ContDiffAt ℂ m g a0 :=
      fun _ => ⟨hf.contDiffAt, hg.contDiffAt⟩
    exact iteratedDeriv_mul (hcont k).1 (hcont k).2
  rw [hL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hch : (k.choose j : ℂ) * (j.factorial : ℂ) * ((k - j).factorial : ℂ) = (k.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
  have hfk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hfj : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hfkj : ((k - j).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k - j)
  have hratio : ((k.factorial : ℂ))⁻¹ * (k.choose j : ℂ) =
      ((j.factorial : ℂ))⁻¹ * (((k - j).factorial : ℂ))⁻¹ := by
    rw [← hch]
    have hc0 : (k.choose j : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hjk)
    field_simp [hc0, hfj, hfkj]
  calc
    ((k.factorial : ℂ))⁻¹ * ((k.choose j : ℂ) * iteratedDeriv j f a0 * iteratedDeriv (k - j) g a0)
      = (((k.factorial : ℂ))⁻¹ * (k.choose j : ℂ)) * (iteratedDeriv j f a0 * iteratedDeriv (k - j) g a0) := by ring
    _ = (((j.factorial : ℂ))⁻¹ * (((k - j).factorial : ℂ))⁻¹) *
        (iteratedDeriv j f a0 * iteratedDeriv (k - j) g a0) := by rw [hratio]
    _ = _ := by ring

private theorem s8CoeffPoly_sum_param (N : ℕ) (c : ℕ → ℂ) :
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
  refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le k (c k)) ?_
  exact WithBot.coe_lt_coe.mpr hkn

private theorem s8JetCoeff_ofCoeffs (N k : ℕ) (hk : k ≤ N) (c : ℕ → F1ZSym) (d : ℤ) (y p : F1Coord) :
    f1JetCoeff N k (f1JetOfCoeffs N c) d y p = c k d y p := by
  unfold f1JetCoeff f1JetOfCoeffs
  rw [s8CoeffPoly_sum_param N, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single k]
  · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro j _ hjk
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hjk)]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot

private theorem s8JetEqOn_iff_coeff (N : ℕ) (U : Set F1PhasePt) (P Q : F1JetSym N) :
    f1JetEqOn N U P Q ↔ ∀ k ≤ N, f1ZEqOn U (f1JetCoeff N k P) (f1JetCoeff N k Q) := by
  constructor
  · intro h k _ d q hq
    unfold f1JetCoeff; rw [h d q hq]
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

private theorem s8IteratedDeriv_param_analytic {a0 : ℂ} {r_a : ℝ} {U : Set F1PhasePt}
    (hU : IsOpen U) (m : ℕ) {G : ℂ × F1PhasePt → ℂ}
    (hG : AnalyticOnNhd ℂ G (Metric.ball a0 r_a ×ˢ U)) :
    AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => iteratedDeriv m (fun a => G (a, x.2)) x.1)
      (Metric.ball a0 r_a ×ˢ U) := by
  induction m generalizing G with
  | zero => simpa using hG
  | succ m ihm =>
    have hda : AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => deriv (fun a => G (a, x.2)) x.1)
        (Metric.ball a0 r_a ×ˢ U) := by
      intro x hx
      have hfd : AnalyticAt ℂ (fun y : ℂ × F1PhasePt =>
          fderiv ℂ G y ((1 : ℂ), (0 : F1PhasePt))) x :=
        ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : F1PhasePt))).analyticAt _).comp
          (hG x hx).fderiv
      have hev : (fun y : ℂ × F1PhasePt => deriv (fun a => G (a, y.2)) y.1) =ᶠ[𝓝 x]
          fun y => fderiv ℂ G y ((1 : ℂ), (0 : F1PhasePt)) := by
        filter_upwards [(Metric.isOpen_ball.prod hU).mem_nhds hx] with y hy
        have h1 := (hG y hy).differentiableAt.hasFDerivAt
        have h2 : HasDerivAt (fun a : ℂ => (a, y.2)) ((1 : ℂ), (0 : F1PhasePt)) y.1 :=
          (hasDerivAt_id y.1).prodMk (hasDerivAt_const y.1 y.2)
        exact (h1.comp_hasDerivAt y.1 h2).deriv
      exact hfd.congr hev.symm
    have hnext := ihm hda
    have hEq : (fun x : ℂ × F1PhasePt => iteratedDeriv (m + 1) (fun a => G (a, x.2)) x.1) =
        fun x => iteratedDeriv m (fun a => deriv (fun b => G (b, x.2)) a) x.1 := by
      ext x; exact congrFun (iteratedDeriv_succ' (n := m) (f := fun a => G (a, x.2))) x.1
    rw [hEq]; exact hnext

private theorem s8IteratedDeriv_finset_sum {γ : Type} (S : Finset γ) (k : ℕ) (a0 : ℂ)
    (F : γ → ℂ → ℂ) (hFS : ∀ x ∈ S, AnalyticAt ℂ (F x) a0) :
    iteratedDeriv k (fun a => ∑ x ∈ S, F x a) a0 =
      ∑ x ∈ S, iteratedDeriv k (F x) a0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x T hx ihT =>
    have hEq : (fun a => ∑ y ∈ insert x T, F y a) = fun a => F x a + ∑ y ∈ T, F y a := by
      ext a; exact Finset.sum_insert hx
    have hFT : AnalyticAt ℂ (fun a => ∑ y ∈ T, F y a) a0 :=
      Finset.analyticAt_fun_sum T fun y hy => hFS y (Finset.mem_insert_of_mem hy)
    rw [hEq]
    change iteratedDeriv k (F x + fun a => ∑ y ∈ T, F y a) a0 = _
    rw [iteratedDeriv_add (hFS x (Finset.mem_insert_self x T)).contDiffAt hFT.contDiffAt,
      ihT (fun y hy => hFS y (Finset.mem_insert_of_mem hy)), Finset.sum_insert hx]

private theorem s8ZProd_apply_of_le (m n : ℤ) (P Q : F1ZSym) {d : ℤ} (hd : d ≤ m + n)
    (y p : F1Coord) :
    f1ZProd m n P Q d y p = f1DropProd (f1ToDrop m P) (f1ToDrop n Q) (m + n - d).toNat y p := by
  unfold f1ZProd f1OfDrop
  rw [ite_eq_left hd]

private theorem s8ZAdjoint_apply_of_le (m : ℤ) (P : F1ZSym) {d : ℤ} (hd : d ≤ m)
    (y p : F1Coord) :
    f1ZAdjoint m P d y p = f1DropAdjoint (f1ToDrop m P) (m - d).toNat y p := by
  unfold f1ZAdjoint f1OfDrop
  rw [ite_eq_left hd]

private theorem s8Param_ZProd_analyticAt {a0 : ℂ} {r_a : ℝ} (hr : 0 < r_a) {U : Set F1PhasePt}
    (hU : IsOpen U) (m n : ℤ) (F G : ℂ → F1ZSym)
    (hF : f4FamilyIsFormalAnalytic m (Metric.ball a0 r_a) U F)
    (hG : f4FamilyIsFormalAnalytic n (Metric.ball a0 r_a) U G)
    (d : ℤ) (hd : d ≤ m + n) (q : F1PhasePt) (hq : q ∈ U) :
    AnalyticAt ℂ (fun a => f1ZProd m n (F a) (G a) d q.1 q.2) a0 := by
  have ha0 : a0 ∈ Metric.ball a0 r_a := Metric.mem_ball_self hr
  set r := (m + n - d).toNat
  have hfun : (fun a => f1ZProd m n (F a) (G a) d q.1 q.2) =
      fun a => ∑ l' ∈ Finset.range (r + 1), ∑ s ∈ Finset.range (r + 1 - l'),
        f1MultiSum (r - l' - s) fun α =>
          ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (fun z => F a (m - (l' : ℤ)) z.1 z.2) q *
            f1IterY α (fun z => G a (n - (s : ℤ)) z.1 z.2) q := by
    ext a
    rw [s8ZProd_apply_of_le m n (F a) (G a) hd]
    rfl
  rw [hfun]
  refine Finset.analyticAt_fun_sum _ fun l' _ => Finset.analyticAt_fun_sum _ fun s _ =>
    Finset.analyticAt_fun_sum _ fun a0' _ => Finset.analyticAt_fun_sum _ fun a1' _ => ?_
  set α : Fin 3 → ℕ := ![a0', a1', r - l' - s - a0' - a1']
  have h1 := s8JointIterP_analyticOnNhd α Metric.isOpen_ball hU (hF.2.2.2.2 l').1 (a0, q) ⟨ha0, hq⟩
  have h2 := s8JointIterY_analyticOnNhd α Metric.isOpen_ball hU (hG.2.2.2.2 s).1 (a0, q) ⟨ha0, hq⟩
  have hsec : AnalyticAt ℂ (fun a : ℂ => (a, q)) a0 := analyticAt_id.prod analyticAt_const
  exact (analyticAt_const.mul (h1.comp (f := fun a : ℂ => (a, q)) hsec)).mul (h2.comp (f := fun a : ℂ => (a, q)) hsec)

private theorem s8ParamJet_ZProd {a0 : ℂ} {r_a : ℝ} (hr : 0 < r_a) {U : Set F1PhasePt}
    (hU : IsOpen U) (N : ℕ) (m n : ℤ) (F G : ℂ → F1ZSym)
    (hF : f4FamilyIsFormalAnalytic m (Metric.ball a0 r_a) U F)
    (hG : f4FamilyIsFormalAnalytic n (Metric.ball a0 r_a) U G)
    (k : ℕ) (hk : k ≤ N) (d : ℤ) (hd : d ≤ m + n) (q : F1PhasePt) (hq : q ∈ U) :
    ((k.factorial : ℂ))⁻¹ *
        iteratedDeriv k (fun a => f1ZProd m n (F a) (G a) d q.1 q.2) a0 =
      ∑ j ∈ Finset.range (k + 1),
        f1ZProd m n
          (f1JetCoeff N j (f4ParamJet N a0 F))
          (f1JetCoeff N (k - j) (f4ParamJet N a0 G)) d q.1 q.2 := by
  have ha0 : a0 ∈ Metric.ball a0 r_a := Metric.mem_ball_self hr
  set r := (m + n - d).toNat
  have hfun : (fun a => f1ZProd m n (F a) (G a) d q.1 q.2) =
      fun a => ∑ l' ∈ Finset.range (r + 1), ∑ s ∈ Finset.range (r + 1 - l'),
        f1MultiSum (r - l' - s) fun α =>
          ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (fun z => F a (m - (l' : ℤ)) z.1 z.2) q *
            f1IterY α (fun z => G a (n - (s : ℤ)) z.1 z.2) q := by
    ext a
    rw [s8ZProd_apply_of_le m n (F a) (G a) hd]
    rfl
  have hTermAna : ∀ (l' s : ℕ) (α : Fin 3 → ℕ),
      AnalyticAt ℂ (fun a =>
        ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (fun z => F a (m - (l' : ℤ)) z.1 z.2) q *
          f1IterY α (fun z => G a (n - (s : ℤ)) z.1 z.2) q) a0 := by
    intro l' s α
    have h1 := s8JointIterP_analyticOnNhd α Metric.isOpen_ball hU (hF.2.2.2.2 l').1 (a0, q) ⟨ha0, hq⟩
    have h2 := s8JointIterY_analyticOnNhd α Metric.isOpen_ball hU (hG.2.2.2.2 s).1 (a0, q) ⟨ha0, hq⟩
    have hsec : AnalyticAt ℂ (fun a : ℂ => (a, q)) a0 := analyticAt_id.prod analyticAt_const
    exact (analyticAt_const.mul (h1.comp (f := fun a : ℂ => (a, q)) hsec)).mul (h2.comp (f := fun a : ℂ => (a, q)) hsec)
  have hL'Ana : ∀ l' ∈ Finset.range (r + 1),
      AnalyticAt ℂ (fun a => ∑ s ∈ Finset.range (r + 1 - l'),
        f1MultiSum (r - l' - s) fun α =>
          ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (fun z => F a (m - (l' : ℤ)) z.1 z.2) q *
            f1IterY α (fun z => G a (n - (s : ℤ)) z.1 z.2) q) a0 := fun l' _ =>
    Finset.analyticAt_fun_sum _ fun s _ => Finset.analyticAt_fun_sum _ fun a0' _ =>
      Finset.analyticAt_fun_sum _ fun a1' _ => hTermAna l' s _
  rw [hfun, s8IteratedDeriv_finset_sum _ k a0 _ hL'Ana, Finset.mul_sum]
  have hExpand : ∀ l' ∈ Finset.range (r + 1),
      ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => ∑ s ∈ Finset.range (r + 1 - l'),
        f1MultiSum (r - l' - s) fun α =>
          ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (fun z => F a (m - (l' : ℤ)) z.1 z.2) q *
            f1IterY α (fun z => G a (n - (s : ℤ)) z.1 z.2) q) a0 =
      ∑ j ∈ Finset.range (k + 1),
        ∑ s ∈ Finset.range (r + 1 - l'),
          f1MultiSum (r - l' - s) fun α =>
            ((f1MultiFact α : ℂ))⁻¹ *
              f1IterP α (f1Piece (f1ToDrop m (f1JetCoeff N j (f4ParamJet N a0 F))) l') q *
              f1IterY α (f1Piece (f1ToDrop n (f1JetCoeff N (k - j) (f4ParamJet N a0 G))) s) q := by
    intro l' _
    have hSAna : ∀ s ∈ Finset.range (r + 1 - l'),
        AnalyticAt ℂ (fun a => f1MultiSum (r - l' - s) fun α =>
          ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (fun z => F a (m - (l' : ℤ)) z.1 z.2) q *
            f1IterY α (fun z => G a (n - (s : ℤ)) z.1 z.2) q) a0 := fun s _ =>
      Finset.analyticAt_fun_sum _ fun a0' _ => Finset.analyticAt_fun_sum _ fun a1' _ => hTermAna l' s _
    rw [s8IteratedDeriv_finset_sum _ k a0 _ hSAna, Finset.mul_sum]
    have hstep_s : ∀ s ∈ Finset.range (r + 1 - l'),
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
      rw [s8IteratedDeriv_finset_sum _ k a0 _ (fun a0' _ => Finset.analyticAt_fun_sum _ fun a1' _ => hTermAna l' s _),
        Finset.mul_sum]
      have hstep_a0 : ∀ a0' ∈ Finset.range (r - l' - s + 1),
          ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => ∑ a1' ∈ Finset.range (r - l' - s + 1 - a0'),
            ((f1MultiFact ![a0', a1', r - l' - s - a0' - a1'] : ℂ))⁻¹ *
              f1IterP ![a0', a1', r - l' - s - a0' - a1'] (fun z => F a (m - (l' : ℤ)) z.1 z.2) q *
              f1IterY ![a0', a1', r - l' - s - a0' - a1'] (fun z => G a (n - (s : ℤ)) z.1 z.2) q) a0 =
          ∑ j ∈ Finset.range (k + 1), ∑ a1' ∈ Finset.range (r - l' - s + 1 - a0'),
            ((f1MultiFact ![a0', a1', r - l' - s - a0' - a1'] : ℂ))⁻¹ *
              f1IterP ![a0', a1', r - l' - s - a0' - a1']
                (f1Piece (f1ToDrop m (f1JetCoeff N j (f4ParamJet N a0 F))) l') q *
              f1IterY ![a0', a1', r - l' - s - a0' - a1']
                (f1Piece (f1ToDrop n (f1JetCoeff N (k - j) (f4ParamJet N a0 G))) s) q := by
        intro a0' _
        rw [s8IteratedDeriv_finset_sum _ k a0 _ (fun a1' _ => hTermAna l' s _), Finset.mul_sum]
        have hstep_a1 : ∀ a1' ∈ Finset.range (r - l' - s + 1 - a0'),
            ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a =>
              ((f1MultiFact ![a0', a1', r - l' - s - a0' - a1'] : ℂ))⁻¹ *
                f1IterP ![a0', a1', r - l' - s - a0' - a1'] (fun z => F a (m - (l' : ℤ)) z.1 z.2) q *
                f1IterY ![a0', a1', r - l' - s - a0' - a1'] (fun z => G a (n - (s : ℤ)) z.1 z.2) q) a0 =
            ∑ j ∈ Finset.range (k + 1),
              ((f1MultiFact ![a0', a1', r - l' - s - a0' - a1'] : ℂ))⁻¹ *
                f1IterP ![a0', a1', r - l' - s - a0' - a1']
                  (f1Piece (f1ToDrop m (f1JetCoeff N j (f4ParamJet N a0 F))) l') q *
                f1IterY ![a0', a1', r - l' - s - a0' - a1']
                  (f1Piece (f1ToDrop n (f1JetCoeff N (k - j) (f4ParamJet N a0 G))) s) q := by
          intro a1' _
          set α : Fin 3 → ℕ := ![a0', a1', r - l' - s - a0' - a1']
          have hsec : AnalyticAt ℂ (fun a : ℂ => (a, q)) a0 := analyticAt_id.prod analyticAt_const
          have h1_ana : AnalyticAt ℂ (fun a => f1IterP α (fun z => F a (m - (l' : ℤ)) z.1 z.2) q) a0 :=
            (s8JointIterP_analyticOnNhd α Metric.isOpen_ball hU (hF.2.2.2.2 l').1 (a0, q) ⟨ha0, hq⟩).comp
              (f := fun a : ℂ => (a, q)) hsec
          have h2_ana : AnalyticAt ℂ (fun a => f1IterY α (fun z => G a (n - (s : ℤ)) z.1 z.2) q) a0 :=
            (s8JointIterY_analyticOnNhd α Metric.isOpen_ball hU (hG.2.2.2.2 s).1 (a0, q) ⟨ha0, hq⟩).comp
              (f := fun a : ℂ => (a, q)) hsec
          have hmul_assoc : (fun a => ((f1MultiFact α : ℂ))⁻¹ *
              f1IterP α (fun z => F a (m - (l' : ℤ)) z.1 z.2) q *
              f1IterY α (fun z => G a (n - (s : ℤ)) z.1 z.2) q) =
              fun a => ((f1MultiFact α : ℂ))⁻¹ *
                (f1IterP α (fun z => F a (m - (l' : ℤ)) z.1 z.2) q *
                 f1IterY α (fun z => G a (n - (s : ℤ)) z.1 z.2) q) := by
            ext a; ring
          rw [hmul_assoc, iteratedDeriv_const_mul_field, mul_left_comm,
            s8IteratedDeriv_mul_div_fact k h1_ana h2_ana, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjle : j ≤ N := by have := Finset.mem_range.mp hj; omega
          have hkjle : k - j ≤ N := by omega
          rw [s8IteratedDeriv_comm_iterP α j hr hU (hF.2.2.2.2 l').1 q hq,
            s8IteratedDeriv_comm_iterY α (k - j) hr hU (hG.2.2.2.2 s).1 q hq]
          have hP_smul : ((j.factorial : ℂ))⁻¹ *
              f1IterP α (fun z => iteratedDeriv j (fun a => F a (m - (l' : ℤ)) z.1 z.2) a0) q =
              f1IterP α (f1Piece (f1ToDrop m (f1JetCoeff N j (f4ParamJet N a0 F))) l') q := by
            have hAna_j : AnalyticOnNhd ℂ (fun z => iteratedDeriv j (fun a => F a (m - (l' : ℤ)) z.1 z.2) a0) U :=
              fun z hz => (s8IteratedDeriv_param_analytic hU j (hF.2.2.2.2 l').1 (a0, z) ⟨ha0, hz⟩).comp
                (analyticAt_const.prod analyticAt_id)
            have hEqP : Set.EqOn (fun z => ((j.factorial : ℂ))⁻¹ *
                  iteratedDeriv j (fun a => F a (m - (l' : ℤ)) z.1 z.2) a0)
                (f1Piece (f1ToDrop m (f1JetCoeff N j (f4ParamJet N a0 F))) l') U := fun z _ => by
              unfold f1Piece f1ToDrop f4ParamJet
              rw [s8JetCoeff_ofCoeffs N j hjle]
            rw [← s8IterP_congr α hU hEqP hq, s8IterP_smul α _ hU hAna_j q hq]
          have hY_smul : (((k - j).factorial : ℂ))⁻¹ *
              f1IterY α (fun z => iteratedDeriv (k - j) (fun a => G a (n - (s : ℤ)) z.1 z.2) a0) q =
              f1IterY α (f1Piece (f1ToDrop n (f1JetCoeff N (k - j) (f4ParamJet N a0 G))) s) q := by
            have hAna_kj : AnalyticOnNhd ℂ (fun z => iteratedDeriv (k - j) (fun a => G a (n - (s : ℤ)) z.1 z.2) a0) U :=
              fun z hz => (s8IteratedDeriv_param_analytic hU (k - j) (hG.2.2.2.2 s).1 (a0, z) ⟨ha0, hz⟩).comp
                (analyticAt_const.prod analyticAt_id)
            have hEqY : Set.EqOn (fun z => (((k - j).factorial : ℂ))⁻¹ *
                  iteratedDeriv (k - j) (fun a => G a (n - (s : ℤ)) z.1 z.2) a0)
                (f1Piece (f1ToDrop n (f1JetCoeff N (k - j) (f4ParamJet N a0 G))) s) U := fun z _ => by
              unfold f1Piece f1ToDrop f4ParamJet
              rw [s8JetCoeff_ofCoeffs N (k - j) hkjle]
            rw [← s8IterY_congr α hU hEqY hq, s8IterY_smul α _ hU hAna_kj q hq]
          rw [hP_smul, hY_smul]; ring
        rw [Finset.sum_congr rfl hstep_a1, Finset.sum_comm]
      rw [Finset.sum_congr rfl hstep_a0, Finset.sum_comm]
    rw [Finset.sum_congr rfl hstep_s, Finset.sum_comm]
  rw [Finset.sum_congr rfl hExpand, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [s8ZProd_apply_of_le m n _ _ hd]
  rfl

private theorem s8ParamJet_euler {a0 : ℂ} {r_a : ℝ} (hr : 0 < r_a) {U : Set F1PhasePt}
    (hU : IsOpen U) (hUc : f1IsConic U) (N : ℕ)
    (Δ : ℂ → Fin 3 → F1ZSym)
    (hΔ : ∀ i : Fin 3, f4FamilyIsFormalAnalytic (-2) (Metric.ball a0 r_a) U (fun a => Δ a i)) :
    f1JetEqOn N U
      (f4ParamJet N a0 (fun a => f1EulerInnerUnit (Δ a)))
      (f4JetEulerInnerUnit N (fun i => f4ParamJet N a0 (fun a => Δ a i))) := by
  have hP_fam := s8EulerInner_joint_formal Metric.isOpen_ball hU hUc hΔ
  have hJetStab : ∀ (r k : ℕ), k ≤ r → ∀ (ΔJ : Fin 3 → F1JetSym N) (d : ℤ),
      d ≤ 0 → (0 - d).toNat = k →
      f4JetEulerPrefix N ΔJ r d = f4JetEulerPrefix N ΔJ k d := by
    intro r
    induction r with
    | zero => intro k hk ΔJ d _ _; rcases Nat.le_zero.mp hk with rfl; rfl
    | succ r ih =>
      intro k hk ΔJ d hd hkd
      by_cases hkr : k ≤ r
      · ext y p
        conv_lhs => unfold f4JetEulerPrefix
        dsimp only
        have hnotpos : ¬ (0 < d) := by omega
        rw [ite_eq_right hnotpos, hkd, ite_eq_left hkr]
        exact congrFun (congrFun (ih k hkr ΔJ d hd hkd) y) p
      · have hk' : k = r + 1 := by omega
        subst hk'; rfl
  set ΔJ : Fin 3 → F1JetSym N := fun i => f4ParamJet N a0 (fun a => Δ a i)
  have hdrop : ∀ (r : ℕ), ∀ (k : ℕ), k ≤ N → ∀ q ∈ U,
      f1JetCoeff N k (f4ParamJet N a0 (fun a => f1EulerInnerUnit (Δ a))) (0 - (r : ℤ)) q.1 q.2 =
      f1JetCoeff N k (f4JetEulerInnerUnit N ΔJ) (0 - (r : ℤ)) q.1 q.2 := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      cases r with
      | zero =>
        intro k hk q _
        have hL : f1JetCoeff N k (f4ParamJet N a0 (fun a => f1EulerInnerUnit (Δ a))) 0 q.1 q.2 =
            if k = 0 then 1 else 0 := by
          unfold f4ParamJet
          rw [s8JetCoeff_ofCoeffs N k hk]
          have hconst : (fun a : ℂ => f1EulerInnerUnit (Δ a) 0 q.1 q.2) = fun _ => (1 : ℂ) := by
            ext a; simp [f1EulerInnerUnit, f1OfDrop, f1EulerInnerDrop, f1EulerPrefix, f1DropOne]
          rw [hconst]
          cases k with
          | zero => simp
          | succ k => simp [iteratedDeriv_const]
        have hR : f1JetCoeff N k (f4JetEulerInnerUnit N ΔJ) 0 q.1 q.2 = if k = 0 then 1 else 0 := by
          have hEq : f4JetEulerInnerUnit N ΔJ 0 q.1 q.2 = f1JetOne N 0 q.1 q.2 := by
            simp [f4JetEulerInnerUnit, f4JetEulerPrefix]
          unfold f1JetCoeff; rw [hEq]
          change f1JetCoeff N k (f1JetOne N) 0 q.1 q.2 = _
          unfold f1JetOne
          rw [s8JetCoeff_ofCoeffs N k hk]
          cases k with
          | zero => simp [f1ZOne, f1OfDrop, f1DropOne]
          | succ k => simp [f1ZZero]
        simpa using hL.trans hR.symm
      | succ r =>
        intro k hk q hq
        have hnotpos : ¬ ((0 : ℤ) < 0 - ((r + 1 : ℕ) : ℤ)) := by omega
        have hto : (0 - ((0 : ℤ) - ((r + 1 : ℕ) : ℤ))).toNat = r + 1 := by omega
        have hle2 : (-((r + 2 : ℕ) : ℤ)) ≤ (-2 : ℤ) + 0 := by omega
        have hto2 : ((-2 : ℤ) + 0 - (-((r + 2 : ℕ) : ℤ))).toNat = r := by omega
        have hR : f1JetCoeff N k (f4JetEulerInnerUnit N ΔJ) (0 - ((r + 1 : ℕ) : ℤ)) q.1 q.2 =
            -((r + 1 : ℂ))⁻¹ *
              ∑ i : Fin 3, q.2 i *
                ∑ j ∈ Finset.range (k + 1),
                  f1ZProd (-2) 0 (f1JetCoeff N j (ΔJ i))
                    (f1JetCoeff N (k - j) (f4JetEulerPrefix N ΔJ r)) (-((r + 2 : ℕ) : ℤ)) q.1 q.2 := by
          have hval : f4JetEulerInnerUnit N ΔJ (0 - ((r + 1 : ℕ) : ℤ)) q.1 q.2 =
              (-((r + 1 : ℂ))⁻¹) •
                ∑ i : Fin 3, (q.2 i) •
                  f1JetProd N (-2) 0 (ΔJ i) (f4JetEulerPrefix N ΔJ r) (-((r + 2 : ℕ) : ℤ)) q.1 q.2 := by
            unfold f4JetEulerInnerUnit
            rw [ite_eq_right hnotpos, hto]
            conv_lhs => unfold f4JetEulerPrefix
            dsimp only
            have hnotle : ¬ (r + 1 ≤ r) := by omega
            rw [ite_eq_right hnotpos, hto, ite_eq_right hnotle, ite_eq_left rfl]
          unfold f1JetCoeff
          rw [hval, map_smul, map_sum, Polynomial.coeff_smul, smul_eq_mul, Polynomial.finsetSum_coeff]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, Polynomial.coeff_smul, smul_eq_mul]
          congr 1
          change f1JetCoeff N k (f1JetProd N (-2) 0 (ΔJ i) (f4JetEulerPrefix N ΔJ r)) (-((r + 2 : ℕ) : ℤ)) q.1 q.2 = _
          unfold f1JetProd
          rw [s8JetCoeff_ofCoeffs N k hk]
          rfl
        have hL : f1JetCoeff N k (f4ParamJet N a0 (fun a => f1EulerInnerUnit (Δ a)))
              (0 - ((r + 1 : ℕ) : ℤ)) q.1 q.2 =
            -((r + 1 : ℂ))⁻¹ *
              ∑ i : Fin 3, q.2 i *
                ∑ j ∈ Finset.range (k + 1),
                  f1ZProd (-2) 0
                    (f1JetCoeff N j (ΔJ i))
                    (f1JetCoeff N (k - j) (f4ParamJet N a0 (fun a => f1EulerInnerUnit (Δ a))))
                    (-((r + 2 : ℕ) : ℤ)) q.1 q.2 := by
          unfold f4ParamJet
          rw [s8JetCoeff_ofCoeffs N k hk]
          have hfun : (fun a : ℂ => f1EulerInnerUnit (Δ a) (0 - ((r + 1 : ℕ) : ℤ)) q.1 q.2) =
              fun a => -((r + 1 : ℂ))⁻¹ *
                ∑ i : Fin 3, q.2 i *
                  f1ZProd (-2) 0 (Δ a i) (f1EulerInnerUnit (Δ a)) (-((r + 2 : ℕ) : ℤ)) q.1 q.2 := by
            ext a
            unfold f1EulerInnerUnit f1OfDrop f1EulerInnerDrop
            rw [ite_eq_left (by omega : (0 : ℤ) - ((r + 1 : ℕ) : ℤ) ≤ 0), hto]
            conv_lhs => unfold f1EulerPrefix
            dsimp only
            rw [ite_eq_right (by omega : ¬ (r + 1 ≤ r)), ite_eq_left rfl]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1
            rw [s8ZProd_apply_of_le (-2) 0 _ _ hle2, hto2]
            unfold f1DropProd
            refine Finset.sum_congr rfl fun l' hl' => Finset.sum_congr rfl fun s hs => ?_
            unfold f1MultiSum
            refine Finset.sum_congr rfl fun a0' _ => Finset.sum_congr rfl fun a1' _ => ?_
            dsimp only [Prod.mk.eta]
            have hsle : s ≤ r := by
              have := Finset.mem_range.mp hl'
              have := Finset.mem_range.mp hs
              omega
            have hEqY : Set.EqOn (f1Piece (f1EulerPrefix (Δ a) r) s)
                (f1Piece (f1ToDrop 0 (f1EulerInnerUnit (Δ a))) s) U := by
              intro z _
              unfold f1Piece f1ToDrop f1EulerInnerUnit f1OfDrop f1EulerInnerDrop
              rw [ite_eq_left (by omega : (0 : ℤ) - (s : ℤ) ≤ 0),
                show (0 - ((0 : ℤ) - (s : ℤ))).toNat = s by omega, s8EulerPrefix_stab (Δ a) r s hsle]
            rw [s8IterY_congr _ hU hEqY hq]
            rfl
          have hIAna : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
              AnalyticAt ℂ (fun a => q.2 i * f1ZProd (-2) 0 (Δ a i) (f1EulerInnerUnit (Δ a)) (-((r + 2 : ℕ) : ℤ)) q.1 q.2) a0 :=
            fun i _ => analyticAt_const.mul (s8Param_ZProd_analyticAt hr hU (-2) 0
              (fun a => Δ a i) (fun a => f1EulerInnerUnit (Δ a)) (hΔ i) hP_fam _ hle2 q hq)
          rw [hfun, iteratedDeriv_const_mul_field, mul_left_comm]
          rw [s8IteratedDeriv_finset_sum Finset.univ k a0 _ hIAna, Finset.mul_sum]
          apply congrArg (fun w : ℂ => -((r + 1 : ℂ))⁻¹ * w)
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [iteratedDeriv_const_mul_field, mul_left_comm]
          apply congrArg (fun w : ℂ => q.2 i * w)
          exact s8ParamJet_ZProd hr hU N (-2) 0 (fun a => Δ a i)
            (fun a => f1EulerInnerUnit (Δ a)) (hΔ i) hP_fam k hk _ hle2 q hq
        rw [hL, hR]
        apply congrArg (fun w : ℂ => -((r + 1 : ℂ))⁻¹ * w)
        refine Finset.sum_congr rfl fun i _ => ?_
        apply congrArg (fun w : ℂ => q.2 i * w)
        refine Finset.sum_congr rfl fun j hj => ?_
        have hkj : k - j ≤ N := by omega
        rw [s8ZProd_apply_of_le (-2) 0 _ _ hle2, s8ZProd_apply_of_le (-2) 0 _ _ hle2, hto2]
        unfold f1DropProd
        refine Finset.sum_congr rfl fun l' hl' => Finset.sum_congr rfl fun s hs => ?_
        have hsle : s ≤ r := by
          have := Finset.mem_range.mp hl'
          have := Finset.mem_range.mp hs
          omega
        unfold f1MultiSum
        refine Finset.sum_congr rfl fun a0' _ => Finset.sum_congr rfl fun a1' _ => ?_
        dsimp only [Prod.mk.eta]
        have hEq_s : Set.EqOn
            (f1Piece (f1ToDrop 0 (f1JetCoeff N (k - j)
              (f4ParamJet N a0 (fun a => f1EulerInnerUnit (Δ a))))) s)
            (f1Piece (f1ToDrop 0 (f1JetCoeff N (k - j) (f4JetEulerPrefix N ΔJ r))) s) U := by
          intro z hz
          unfold f1Piece f1ToDrop
          rw [ih s (by omega) (k - j) hkj z hz]
          unfold f1JetCoeff
          have hstab := hJetStab r s hsle ΔJ (0 - (s : ℤ)) (by omega) (by omega)
          have hinner : f4JetEulerInnerUnit N ΔJ (0 - (s : ℤ)) z.1 z.2 =
              f4JetEulerPrefix N ΔJ r (0 - (s : ℤ)) z.1 z.2 := by
            unfold f4JetEulerInnerUnit
            rw [ite_eq_right (by omega : ¬ (0 < (0 : ℤ) - (s : ℤ))),
              show (0 - ((0 : ℤ) - (s : ℤ))).toNat = s by omega]
            exact (congrFun (congrFun hstab z.1) z.2).symm
          rw [hinner]
        rw [s8IterY_congr _ hU hEq_s hq]
  rw [s8JetEqOn_iff_coeff]
  intro k hk d q hq
  by_cases hd : 0 < d
  · have hL : f1JetCoeff N k (f4ParamJet N a0 (fun a => f1EulerInnerUnit (Δ a))) d q.1 q.2 = 0 := by
      unfold f4ParamJet
      rw [s8JetCoeff_ofCoeffs N k hk]
      have h0 : (fun a : ℂ => f1EulerInnerUnit (Δ a) d q.1 q.2) = fun _ => (0 : ℂ) := by
        ext a; unfold f1EulerInnerUnit f1OfDrop; rw [ite_eq_right (by omega)]
      rw [h0]
      cases k with
      | zero => simp
      | succ k => simp
    have hR : f1JetCoeff N k (f4JetEulerInnerUnit N ΔJ) d q.1 q.2 = 0 := by
      unfold f1JetCoeff f4JetEulerInnerUnit
      rw [ite_eq_left hd, map_zero, Polynomial.coeff_zero]
    rw [hL, hR]
  · set r := (0 - d).toNat
    have hdr : d = 0 - (r : ℤ) := by omega
    rw [hdr]
    exact hdrop r k hk q hq

private theorem s8Euler_eq_of_coord_comm (hF1 : T_f_1_local_model_v1)
    {U : Set F1PhasePt} {P : F1ZSym} {Δ : Fin 3 → F1ZSym}
    (hP : f1ZIsFormalAnalytic 0 U P) (hP1 : f1FirstUnitClass U P)
    (_hΔ : ∀ i : Fin 3, f1ZIsFormalAnalytic (-2) U (Δ i))
    (hcomm : ∀ i : Fin 3, f1ZEqOn U (f1ZComm 0 0 P (f1ZCoordY i)) (f1ZProd (-2) 0 (Δ i) P)) :
    f1ZEqOn U P (f1EulerInnerUnit Δ) := by
  rcases hP with ⟨hU, hUc, hPfil, hPana⟩
  -- For any formal-analytic P of order 0, `[P, y_i]_{-r-1} = ∂_{p_i} P_{-r}` on U.
  have hComm_y : ∀ (i : Fin 3) (r : ℕ), ∀ q ∈ U,
      f1ZComm 0 0 P (f1ZCoordY i) (-(r + 1 : ℕ)) q.1 q.2 =
        f1DP i (f1ZPiece P (0 - (r : ℤ))) q := by
    intro i r q hq
    unfold f1ZComm f1ZSub f1ZProd f1OfDrop
    have hle : (-((r + 1 : ℕ) : ℤ)) ≤ 0 + 0 := by omega
    rw [ite_eq_left hle, show (0 + 0 - (-((r + 1 : ℕ) : ℤ))).toNat = r + 1 by omega]
    -- Compute `(y_i ∘ P)_{r+1} = y_i * P_{r+1}` (since y_i has no p-derivatives):
    have hyP : f1DropProd (f1ToDrop 0 (f1ZCoordY i)) (f1ToDrop 0 P) (r + 1) q.1 q.2 =
        q.1 i * P (0 - ((r + 1 : ℕ) : ℤ)) q.1 q.2 := by
      unfold f1DropProd
      rw [Finset.sum_eq_single 0]
      · simp only [Nat.sub_zero]
        rw [Finset.sum_eq_single (r + 1)]
        · simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
        · intro s hs hne
          have hslt : s ≤ r := by have := Finset.mem_range.mp hs; omega
          unfold f1MultiSum
          refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
          set α : Fin 3 → ℕ := ![a0, a1, r + 1 - s - a0 - a1]
          have hlen : α 0 + α 1 + α 2 = r + 1 - s := by
            have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1
            simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
          have hP0 : f1IterP α (f1Piece (f1ToDrop 0 (f1ZCoordY i)) 0) q = 0 := by
            have hEq : f1Piece (f1ToDrop 0 (f1ZCoordY i)) 0 = fun z => z.1 i := by
              ext z; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
            rw [hEq]
            have hdp0 : ∀ j : Fin 3, f1DP j (fun z => z.1 i) = fun _ => 0 := by
              intro j; ext z
              change fderiv ℂ (fun w : F1PhasePt => w.1 i) z (0, Pi.single j 1) = 0
              let L : F1PhasePt →L[ℂ] ℂ :=
                (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
                  (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
              change fderiv ℂ (fun w => L w) z (0, Pi.single j 1) = 0
              rw [L.fderiv]; rfl
            have hstep : ∀ (j : Fin 3) (n : ℕ), 1 ≤ n →
                (f1DP j)^[n] (fun z => z.1 i) = fun _ => 0 := by
              intro j n hn
              obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
              ext z; rw [Function.iterate_succ_apply, hdp0 j]
              exact s8DirD_iter_zero (s8DirP j) m isOpen_univ z trivial
            unfold f1IterP
            by_cases h0 : 1 ≤ α 0
            · rw [hstep 0 (α 0) h0]
              have h1 : (f1DP 1)^[α 1] (fun _ => (0 : ℂ)) = fun _ => 0 :=
                funext fun z => s8DirD_iter_zero (s8DirP 1) (α 1) isOpen_univ z trivial
              rw [h1]; exact s8DirD_iter_zero (s8DirP 2) (α 2) isOpen_univ q trivial
            · have h0z : α 0 = 0 := by omega
              rw [h0z, Function.iterate_zero_apply]
              by_cases h1 : 1 ≤ α 1
              · rw [hstep 1 (α 1) h1]
                exact s8DirD_iter_zero (s8DirP 2) (α 2) isOpen_univ q trivial
              · have h1z : α 1 = 0 := by omega
                rw [h1z, Function.iterate_zero_apply]
                rw [hstep 2 (α 2) (by omega)]
          dsimp only [Prod.mk.eta]
          rw [hP0, mul_zero, zero_mul]
        · simp
      · intro k _ hk
        refine Finset.sum_eq_zero fun s _ => ?_
        unfold f1MultiSum
        refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
        dsimp only [Prod.mk.eta]
        have hEq : f1Piece (f1ToDrop 0 (f1ZCoordY i)) k = fun _ => 0 := by
          ext z; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, hk]
        rw [hEq, s8IterP_zero _ isOpen_univ q trivial, mul_zero, zero_mul]
      · simp
    -- Compute `(P ∘ y_i)_{r+1} = P_{r+1} * y_i + ∂_{p_i} P_r`:
    have hPy : f1DropProd (f1ToDrop 0 P) (f1ToDrop 0 (f1ZCoordY i)) (r + 1) q.1 q.2 =
        P (0 - ((r + 1 : ℕ) : ℤ)) q.1 q.2 * q.1 i + f1DP i (f1ZPiece P (0 - (r : ℤ))) q := by
      unfold f1DropProd
      have hinner_s : ∀ k ∈ Finset.range (r + 2),
          (∑ s ∈ Finset.range (r + 2 - k), f1MultiSum (r + 1 - k - s) fun α =>
            ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop 0 P) k) q *
              f1IterY α (f1Piece (f1ToDrop 0 (f1ZCoordY i)) s) q) =
          f1MultiSum (r + 1 - k) fun α =>
            ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop 0 P) k) q *
              f1IterY α (fun z => z.1 i) q := by
        intro k hk
        rw [Finset.sum_eq_single 0]
        · simp only [Nat.sub_zero]
          have hEq : f1Piece (f1ToDrop 0 (f1ZCoordY i)) 0 = fun z => z.1 i := by
            ext z; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
          rw [hEq]
        · intro s _ hs
          have hEq : f1Piece (f1ToDrop 0 (f1ZCoordY i)) s = fun _ => 0 := by
            ext z; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, hs]
          rw [hEq]
          unfold f1MultiSum
          refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
          dsimp only
          rw [s8IterY_zero _ isOpen_univ q trivial, mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)) hnot
      rw [Finset.sum_congr rfl hinner_s]
      have hY_val : ∀ (α : Fin 3 → ℕ),
          f1IterY α (fun z => z.1 i) q =
            if α = 0 then q.1 i else if α = Pi.single i 1 then 1 else 0 := by
        intro α
        have hlin : ∀ j : Fin 3, f1DY j (fun z => z.1 i) = fun _ => if j = i then 1 else 0 := by
          intro j; ext z
          change fderiv ℂ (fun w : F1PhasePt => w.1 i) z (Pi.single j 1, 0) = _
          let L : F1PhasePt →L[ℂ] ℂ :=
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
              (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
          change fderiv ℂ (fun w => L w) z (Pi.single j 1, 0) = _
          rw [L.fderiv]
          change Pi.single (M := fun _ : Fin 3 => ℂ) j (1 : ℂ) i = _
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        have hYconst : ∀ (j : Fin 3) (n : ℕ) (c : ℂ), 1 ≤ n →
            (f1DY j)^[n] (fun _ => c) = fun _ => 0 := by
          intro j n c hn
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
          ext z; rw [Function.iterate_succ_apply]
          have h1 : f1DY j (fun _ => c) = fun _ => 0 := funext fun w => s8DirD_const (s8DirY j) c w
          rw [h1]; exact s8DirD_iter_zero (s8DirY j) m isOpen_univ z trivial
        unfold f1IterY
        by_cases h0 : α 0 = 0
        · rw [h0, Function.iterate_zero_apply]
          by_cases h1 : α 1 = 0
          · rw [h1, Function.iterate_zero_apply]
            by_cases h2 : α 2 = 0
            · have ha0 : α = 0 := by ext j; fin_cases j <;> assumption
              simp [ha0]
            · cases hα2 : α 2 with
              | zero => omega
              | succ m =>
                rw [Function.iterate_succ_apply, hlin 2]
                cases m with
                | zero =>
                  have ha1 : α = Pi.single 2 1 := by
                    ext j; fin_cases j <;> simp [h0, h1, hα2]
                  have hne0 : α ≠ 0 := by intro h; have := congrFun h 2; simp [hα2] at this
                  rw [ite_eq_right hne0]
                  fin_cases i
                  · have hne : α ≠ Pi.single 0 1 := by intro h; have := congrFun h 2; simp [hα2] at this
                    simp [hne]
                  · have hne : α ≠ Pi.single 1 1 := by intro h; have := congrFun h 2; simp [hα2] at this
                    simp [hne]
                  · simp [ha1]
                | succ m =>
                  rw [hYconst 2 (m + 1) _ (by omega)]
                  have hne0 : α ≠ 0 := by intro h; have := congrFun h 2; simp [hα2] at this
                  have hne1 : α ≠ Pi.single i 1 := by
                    intro h; have := congrFun h 2
                    have hle : (Pi.single i (1 : ℕ) : Fin 3 → ℕ) 2 ≤ 1 := by
                      fin_cases i <;> simp
                    omega
                  rw [ite_eq_right hne0, ite_eq_right hne1]
          · cases hα1 : α 1 with
            | zero => omega
            | succ m =>
              rw [Function.iterate_succ_apply, hlin 1]
              cases m with
              | zero =>
                cases hα2 : α 2 with
                | zero =>
                  have ha1 : α = Pi.single 1 1 := by ext j; fin_cases j <;> simp [h0, hα1, hα2]
                  have hne0 : α ≠ 0 := by intro h; have := congrFun h 1; simp [hα1] at this
                  rw [ite_eq_right hne0]
                  fin_cases i
                  · have hne : α ≠ Pi.single 0 1 := by intro h; have := congrFun h 1; simp [hα1] at this
                    simp [hne]
                  · simp [ha1]
                  · have hne : α ≠ Pi.single 2 1 := by intro h; have := congrFun h 1; simp [hα1] at this
                    simp [hne]
                | succ m2 =>
                  rw [Function.iterate_zero_apply, hYconst 2 (m2 + 1) _ (by omega)]
                  have hne0 : α ≠ 0 := by intro h; have := congrFun h 1; simp [hα1] at this
                  have hne1 : α ≠ Pi.single i 1 := by
                    intro h
                    have h1' := congrFun h 1
                    have h2' := congrFun h 2
                    fin_cases i <;> simp [hα1, hα2] at h1' h2'
                  rw [ite_eq_right hne0, ite_eq_right hne1]
              | succ m =>
                rw [hYconst 1 (m + 1) _ (by omega)]
                have h2 : (f1DY 2)^[α 2] (fun _ => (0 : ℂ)) q = 0 :=
                  s8DirD_iter_zero (s8DirY 2) (α 2) isOpen_univ q trivial
                rw [h2]
                have hne0 : α ≠ 0 := by intro h; have := congrFun h 1; simp [hα1] at this
                have hne1 : α ≠ Pi.single i 1 := by
                  intro h; have := congrFun h 1
                  have hle : (Pi.single i (1 : ℕ) : Fin 3 → ℕ) 1 ≤ 1 := by fin_cases i <;> simp
                  omega
                rw [ite_eq_right hne0, ite_eq_right hne1]
        · cases hα0 : α 0 with
          | zero => omega
          | succ m =>
            rw [Function.iterate_succ_apply, hlin 0]
            cases m with
            | zero =>
              by_cases h12 : α 1 = 0 ∧ α 2 = 0
              · rw [h12.1, h12.2, Function.iterate_zero_apply, Function.iterate_zero_apply,
                  Function.iterate_zero_apply]
                have ha1 : α = Pi.single 0 1 := by ext j; fin_cases j <;> simp [hα0, h12.1, h12.2]
                have hne0 : α ≠ 0 := by intro h; have := congrFun h 0; simp [hα0] at this
                rw [ite_eq_right hne0]
                fin_cases i
                · simp [ha1]
                · have hne : α ≠ Pi.single 1 1 := by intro h; have := congrFun h 0; simp [hα0] at this
                  simp [hne]
                · have hne : α ≠ Pi.single 2 1 := by intro h; have := congrFun h 0; simp [hα0] at this
                  simp [hne]
              · have hzero_out : (f1DY 2)^[α 2] ((f1DY 1)^[α 1] (fun _ => if (0 : Fin 3) = i then (1 : ℂ) else 0)) q = 0 := by
                  by_cases h1 : 1 ≤ α 1
                  · rw [hYconst 1 (α 1) _ h1]; exact s8DirD_iter_zero (s8DirY 2) (α 2) isOpen_univ q trivial
                  · have h1z : α 1 = 0 := by omega
                    have h2 : 1 ≤ α 2 := by omega
                    rw [h1z, Function.iterate_zero_apply, hYconst 2 (α 2) _ h2]
                rw [Function.iterate_zero_apply, hzero_out]
                have hne0 : α ≠ 0 := by intro h; have := congrFun h 0; simp [hα0] at this
                have hne1 : α ≠ Pi.single i 1 := by
                  intro h
                  have h0' := congrFun h 0
                  have h1' := congrFun h 1
                  have h2' := congrFun h 2
                  fin_cases i
                  · simp at h1' h2'; omega
                  · simp [hα0] at h0'
                  · simp [hα0] at h0'
                rw [ite_eq_right hne0, ite_eq_right hne1]
            | succ m =>
              rw [hYconst 0 (m + 1) _ (by omega)]
              have h1 : (f1DY 1)^[α 1] (fun _ => (0 : ℂ)) = fun _ => 0 :=
                funext fun z => s8DirD_iter_zero (s8DirY 1) (α 1) isOpen_univ z trivial
              have h2 : (f1DY 2)^[α 2] (fun _ => (0 : ℂ)) q = 0 :=
                s8DirD_iter_zero (s8DirY 2) (α 2) isOpen_univ q trivial
              rw [h1, h2]
              have hne0 : α ≠ 0 := by intro h; have := congrFun h 0; simp [hα0] at this
              have hne1 : α ≠ Pi.single i 1 := by
                intro h; have := congrFun h 0
                have hle : (Pi.single i (1 : ℕ) : Fin 3 → ℕ) 0 ≤ 1 := by fin_cases i <;> simp
                omega
              rw [ite_eq_right hne0, ite_eq_right hne1]
      -- Only `k = r + 1` (gives `P_{r+1} * y_i`) and `k = r` (gives `∂_{p_i} P_r`) survive!
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hbelow : ∑ k ∈ Finset.range r, f1MultiSum (r + 1 - k) (fun α =>
            ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop 0 P) k) q *
              f1IterY α (fun z => z.1 i) q) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkr : k < r := Finset.mem_range.mp hk
        unfold f1MultiSum
        refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
        dsimp only
        set α : Fin 3 → ℕ := ![a0, a1, r + 1 - k - a0 - a1]
        have hlen : α 0 + α 1 + α 2 ≥ 2 := by
          have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1
          simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
        have hne0 : α ≠ 0 := by intro h; simp [h] at hlen
        have hne1 : α ≠ Pi.single i 1 := by
          intro h; rw [h] at hlen; fin_cases i <;> simp at hlen
        rw [hY_val α, ite_eq_right hne0, ite_eq_right hne1, mul_zero]
      rw [hbelow, zero_add]
      have hlast : f1MultiSum (r + 1 - (r + 1)) (fun α =>
            ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop 0 P) (r + 1)) q *
              f1IterY α (fun z => z.1 i) q) = P (0 - ((r + 1 : ℕ) : ℤ)) q.1 q.2 * q.1 i := by
        simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop]
      have hmid : f1MultiSum (r + 1 - r) (fun α =>
            ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop 0 P) r) q *
              f1IterY α (fun z => z.1 i) q) = f1DP i (f1ZPiece P (0 - (r : ℤ))) q := by
        rw [show r + 1 - r = 1 by omega]
        unfold f1MultiSum
        have hsum3 : ∀ g : (Fin 3 → ℕ) → ℂ,
            (∑ a0 ∈ Finset.range (1 + 1), ∑ a1 ∈ Finset.range (1 + 1 - a0), g ![a0, a1, 1 - a0 - a1]) =
              g ![0, 0, 1] + g ![0, 1, 0] + g ![1, 0, 0] := by
          intro g; simp [Finset.sum_range_succ]
        dsimp only
        rw [hsum3 (fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop 0 P) r) q *
          f1IterY α (fun z => z.1 i) q)]
        have hne0_0 : (![1, 0, 0] : Fin 3 → ℕ) ≠ 0 := by intro h; have := congrFun h 0; simp at this
        have hne0_1 : (![0, 1, 0] : Fin 3 → ℕ) ≠ 0 := by intro h; have := congrFun h 1; simp at this
        have hne0_2 : (![0, 0, 1] : Fin 3 → ℕ) ≠ 0 := by intro h; have := congrFun h 2; simp at this
        have hs0 : (![1, 0, 0] : Fin 3 → ℕ) = Pi.single 0 1 := by ext j; fin_cases j <;> simp
        have hs1 : (![0, 1, 0] : Fin 3 → ℕ) = Pi.single 1 1 := by ext j; fin_cases j <;> simp
        have hs2 : (![0, 0, 1] : Fin 3 → ℕ) = Pi.single 2 1 := by ext j; fin_cases j <;> simp
        rw [hY_val ![0, 0, 1], hY_val ![0, 1, 0], hY_val ![1, 0, 0],
          ite_eq_right hne0_2, ite_eq_right hne0_1, ite_eq_right hne0_0, hs0, hs1, hs2]
        fin_cases i
        · dsimp only
          have heq : ∀ h, (⟨0, h⟩ : Fin 3) = 0 := fun _ => rfl
          simp only [heq]
          have h20 : (Pi.single 2 1 : Fin 3 → ℕ) ≠ Pi.single 0 1 := by intro h; have := congrFun h 0; simp at this
          have h10 : (Pi.single 1 1 : Fin 3 → ℕ) ≠ Pi.single 0 1 := by intro h; have := congrFun h 0; simp at this
          rw [ite_eq_right h20, ite_eq_right h10]
          simp [f1MultiFact, f1IterP]; congr 1; ext z; simp [f1Piece, f1ToDrop, f1ZPiece]
        · dsimp only
          have heq : ∀ h, (⟨1, h⟩ : Fin 3) = 1 := fun _ => rfl
          simp only [heq]
          have h21 : (Pi.single 2 1 : Fin 3 → ℕ) ≠ Pi.single 1 1 := by intro h; have := congrFun h 1; simp at this
          have h01 : (Pi.single 0 1 : Fin 3 → ℕ) ≠ Pi.single 1 1 := by intro h; have := congrFun h 1; simp at this
          rw [ite_eq_right h21, ite_eq_right h01]
          simp [f1MultiFact, f1IterP]; congr 1; ext z; simp [f1Piece, f1ToDrop, f1ZPiece]
        · dsimp only
          have heq : ∀ h, (⟨2, h⟩ : Fin 3) = 2 := fun _ => rfl
          simp only [heq]
          have h12 : (Pi.single 1 1 : Fin 3 → ℕ) ≠ Pi.single 2 1 := by intro h; have := congrFun h 2; simp at this
          have h02 : (Pi.single 0 1 : Fin 3 → ℕ) ≠ Pi.single 2 1 := by intro h; have := congrFun h 2; simp at this
          rw [ite_eq_right h12, ite_eq_right h02]
          simp [f1MultiFact, f1IterP]; congr 1; ext z; simp [f1Piece, f1ToDrop, f1ZPiece]
      rw [hmid, hlast]; ring
    rw [hPy, hyP, ite_eq_left hle]; ring
  -- Now prove `P (0 - r) = f1EulerInnerUnit Δ (0 - r)` on `U` by strong induction on `r`:
  have hdrop : ∀ r : ℕ, ∀ q ∈ U,
      P (0 - (r : ℤ)) q.1 q.2 = f1EulerInnerUnit Δ (0 - (r : ℤ)) q.1 q.2 := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      cases r with
      | zero =>
        intro q hq
        have hp0 := hP1.2 q hq
        simpa [f1EulerInnerUnit, f1OfDrop, f1EulerInnerDrop, f1EulerPrefix, f1DropOne] using hp0
      | succ r =>
        intro q hq
        have heul := hF1.2.2.2.2.2.2.2.2.2.1.2.2.2.1 (0 - ((r + 1 : ℕ) : ℤ)) U hUc
          (f1ZPiece P (0 - ((r + 1 : ℕ) : ℤ))) (hPana (r + 1)).1 (hPana (r + 1)).2 q hq
        have hsum : ∑ i : Fin 3, q.2 i * f1DP i (f1ZPiece P (0 - ((r + 1 : ℕ) : ℤ))) q =
            ∑ i : Fin 3, q.2 i * f1DropProd (f1ToDrop (-2) (Δ i)) (f1EulerPrefix Δ r) r q.1 q.2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          have h1 := (hComm_y i (r + 1) q hq).symm
          have h2 := hcomm i (-((r + 2 : ℕ) : ℤ)) q hq
          have heq_deg : (-((r + 1 + 1 : ℕ) : ℤ)) = -((r + 2 : ℕ) : ℤ) := rfl
          rw [heq_deg] at h1
          rw [h1, h2]
          unfold f1ZProd f1OfDrop
          rw [ite_eq_left (by omega : -((r + 2 : ℕ) : ℤ) ≤ -2 + 0),
            show (-2 + 0 - (-((r + 2 : ℕ) : ℤ))).toNat = r by omega]
          unfold f1DropProd
          refine Finset.sum_congr rfl fun l' hl' => Finset.sum_congr rfl fun s hs => ?_
          have hsle : s ≤ r := by
            have := Finset.mem_range.mp hl'
            have := Finset.mem_range.mp hs
            omega
          unfold f1MultiSum
          refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
          dsimp only [Prod.mk.eta]
          have hEqY : Set.EqOn (f1Piece (f1ToDrop 0 P) s) (f1Piece (f1EulerPrefix Δ r) s) U := by
            intro z hz
            unfold f1Piece f1ToDrop
            rw [ih s (by omega) z hz]
            unfold f1EulerInnerUnit f1OfDrop f1EulerInnerDrop
            rw [ite_eq_left (by omega : (0 : ℤ) - (s : ℤ) ≤ 0),
              show (0 - ((0 : ℤ) - (s : ℤ))).toNat = s by omega, s8EulerPrefix_stab Δ r s hsle]
          rw [s8IterY_congr _ hU hEqY hq]
        rw [hsum] at heul
        have hcast : ((0 - ((r + 1 : ℕ) : ℤ) : ℤ) : ℂ) = -((r + 1 : ℕ) : ℂ) := by push_cast; ring
        rw [hcast] at heul
        have hval : P (0 - ((r + 1 : ℕ) : ℤ)) q.1 q.2 =
            -((r + 1 : ℂ))⁻¹ *
              ∑ i : Fin 3, q.2 i * f1DropProd (f1ToDrop (-2) (Δ i)) (f1EulerPrefix Δ r) r q.1 q.2 := by
          have hne' : ((r + 1 : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
          unfold f1ZPiece at heul
          push_cast at heul
          have hmul := congrArg (fun w : ℂ => -((r + 1 : ℂ))⁻¹ * w) heul.symm
          have hsimp : -((r + 1 : ℂ))⁻¹ * (-((r + 1 : ℂ)) * P (0 - ((r + 1 : ℕ) : ℤ)) q.1 q.2) =
              P (0 - ((r + 1 : ℕ) : ℤ)) q.1 q.2 := by
            rw [← mul_assoc, neg_mul_neg, inv_mul_cancel₀ hne', one_mul]
          rw [← hsimp]; exact hmul
        rw [hval]
        unfold f1EulerInnerUnit f1OfDrop f1EulerInnerDrop
        rw [ite_eq_left (by omega : (0 : ℤ) - ((r + 1 : ℕ) : ℤ) ≤ 0),
          show (0 - ((0 : ℤ) - ((r + 1 : ℕ) : ℤ))).toNat = r + 1 by omega]
        conv_rhs => unfold f1EulerPrefix
        dsimp only
        rw [ite_eq_right (by omega : ¬ (r + 1 ≤ r)), ite_eq_left rfl]
  intro d q hq
  by_cases hd : 0 < d
  · rw [hPfil d hd q hq]
    unfold f1EulerInnerUnit f1OfDrop; rw [ite_eq_right (by omega)]
  · set r := (0 - d).toNat
    have hdr : d = 0 - (r : ℤ) := by omega
    rw [hdr]; exact hdrop r q hq

private theorem s8Clause5a (hF1 : T_f_1_local_model_v1) (U : Set F1PhasePt) (Q : F1ZSym)
    (hQ : f1ZIsFormalAnalytic 0 U Q) (hQ1 : f1FirstUnitClass U Q)
    (hcomm : ∀ i : Fin 3, f1ZEqOn U (f1ZComm 0 0 Q (f1ZCoordY i)) f1ZZero) :
    f1ZEqOn U Q f1ZOne := by
  have hΔ0 : ∀ i : Fin 3, f1ZIsFormalAnalytic (-2) U f1ZZero := fun _ =>
    ⟨hQ.1, hQ.2.1, fun _ _ _ _ => rfl, fun _ => ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp [f1ZPiece, f1ZZero]⟩⟩
  have hcomm' : ∀ i : Fin 3, f1ZEqOn U (f1ZComm 0 0 Q (f1ZCoordY i)) (f1ZProd (-2) 0 f1ZZero Q) := by
    intro i d q hq
    rw [hcomm i d q hq]
    unfold f1ZZero f1ZProd f1OfDrop
    by_cases hd : d ≤ -2 + 0
    · rw [ite_eq_left hd]
      unfold f1DropProd
      symm
      refine Finset.sum_eq_zero fun l' _ => Finset.sum_eq_zero fun s _ => ?_
      unfold f1MultiSum
      refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
      dsimp only [Prod.mk.eta]
      have h0 : f1Piece (f1ToDrop (-2) (fun _ _ _ => 0)) l' = fun _ => 0 := rfl
      rw [h0, s8IterP_zero _ isOpen_univ q trivial, mul_zero, zero_mul]
    · rw [ite_eq_right hd]
  have h1 := s8Euler_eq_of_coord_comm hF1 hQ hQ1 hΔ0 hcomm'
  have h2 : ∀ r : ℕ, f1EulerPrefix (fun _ => f1ZZero) r = f1DropOne := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      ext k y p
      conv_lhs => unfold f1EulerPrefix
      dsimp only
      by_cases hkr : k ≤ r
      · rw [ite_eq_left hkr, ih]
      · by_cases hkeq : k = r + 1
        · subst hkeq
          rw [ite_eq_right hkr, ite_eq_left rfl]
          have hzero : ∀ i : Fin 3, f1DropProd (f1ToDrop (-2) f1ZZero) (f1EulerPrefix (fun _ => f1ZZero) r) r y p = 0 := by
            intro i; unfold f1DropProd
            refine Finset.sum_eq_zero fun l' _ => Finset.sum_eq_zero fun s _ => ?_
            unfold f1MultiSum
            refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
            dsimp only
            have h0 : f1Piece (f1ToDrop (-2) f1ZZero) l' = fun _ => 0 := rfl
            rw [h0, s8IterP_zero _ isOpen_univ (y, p) trivial, mul_zero, zero_mul]
          rw [Finset.sum_eq_zero (fun i _ => by rw [hzero i, mul_zero]), mul_zero]
          simp [f1DropOne]
        · rw [ite_eq_right hkr, ite_eq_right hkeq]
          have hne : k ≠ 0 := by omega
          simp [f1DropOne, hne]
  intro d q hq
  rw [h1 d q hq]
  unfold f1EulerInnerUnit f1EulerInnerDrop f1ZOne f1OfDrop
  by_cases hd : d ≤ 0
  · rw [ite_eq_left hd, ite_eq_left hd]
    dsimp only
    rw [h2]
  · rw [ite_eq_right hd, ite_eq_right hd]

/-! ### Part 7: Clause (6) Concrete Nontrivial Holomorphic Family Witness `ψ_μ = Ad(exp(μ / p₀))` -/

private def s8ExpInvP0 (μ : ℂ) : F1ZSym :=
  fun d _ p =>
    if 0 < d then 0
    else μ ^ (-d).toNat / (((-d).toNat.factorial : ℂ) * (p 0) ^ (-d).toNat)

private theorem s8ConicSector_open : IsOpen f1ConicSector :=
  isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)

private theorem s8ConicSector_conic : f1IsConic f1ConicSector := by
  intro q hq c hc
  change c * q.2 0 ≠ 0
  exact mul_ne_zero hc hq

private theorem s8ExpInvP0_formal (μ : ℂ) : f1ZIsFormalAnalytic 0 f1ConicSector (s8ExpInvP0 μ) := by
  refine ⟨s8ConicSector_open, s8ConicSector_conic,
    fun d hd q _ => by unfold s8ExpInvP0; rw [ite_eq_left hd], fun r => ?_⟩
  have heq : f1ZPiece (s8ExpInvP0 μ) (0 - (r : ℤ)) =
      fun q => μ ^ r / ((r.factorial : ℂ) * (q.2 0) ^ r) := by
    ext q
    unfold f1ZPiece s8ExpInvP0
    rw [ite_eq_right (by omega : ¬ (0 < (0 : ℤ) - (r : ℤ))),
      show (-((0 : ℤ) - (r : ℤ))).toNat = r by omega]
  rw [heq]
  refine ⟨fun q hq => ?_, fun q hq c hc => ?_⟩
  · have hp0 : AnalyticAt ℂ (fun z : F1PhasePt => z.2 0) q :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).comp
        (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
    have hden_ne : (r.factorial : ℂ) * (q.2 0) ^ r ≠ 0 :=
      mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero r) (pow_ne_zero r hq)
    exact analyticAt_const.div (analyticAt_const.mul (hp0.pow r)) hden_ne
  · simp only [Pi.smul_apply, smul_eq_mul, mul_pow, zpow_sub₀ hc, zpow_zero, one_div, zpow_natCast]
    have hcr : c ^ r ≠ 0 := pow_ne_zero r hc
    field_simp [hcr]

private theorem s8ExpInvP0_analytic (μ : ℂ) : f1ZIsAnalytic 0 f1ConicSector (s8ExpInvP0 μ) := by
  have hf := s8ExpInvP0_formal μ
  refine ⟨hf.2.2.1, hf.1, hf.2.1, fun r => hf.2.2.2 r, fun K hK hKU => ?_⟩
  by_cases hKne : K.Nonempty
  · have hcont : ContinuousOn (fun q : F1PhasePt => ‖q.2 0‖) K :=
      (((continuous_apply 0).comp continuous_snd).continuousOn).norm
    obtain ⟨q0, hq0K, hq0min⟩ := hK.exists_isMinOn hKne hcont
    have hmpos : 0 < ‖q0.2 0‖ := norm_pos_iff.mpr (hKU hq0K)
    refine ⟨1, (‖μ‖ + 1) / ‖q0.2 0‖, zero_le_one, by positivity, fun r q hq => ?_⟩
    have hqle : ‖q0.2 0‖ ≤ ‖q.2 0‖ := hq0min hq
    have hqpos : 0 < ‖q.2 0‖ := lt_of_lt_of_le hmpos hqle
    change ‖s8ExpInvP0 μ (0 - (r : ℤ)) q.1 q.2‖ ≤ _
    unfold s8ExpInvP0
    rw [ite_eq_right (by omega : ¬ (0 < (0 : ℤ) - (r : ℤ))),
      show (-((0 : ℤ) - (r : ℤ))).toNat = r by omega]
    rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
    have hfact_ge : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
    have h1 : ‖μ‖ ^ r / ((r.factorial : ℝ) * ‖q.2 0‖ ^ r) ≤ ‖μ‖ ^ r / ‖q0.2 0‖ ^ r := by
      refine div_le_div₀ (pow_nonneg (norm_nonneg μ) r) le_rfl (pow_pos hmpos r) ?_
      calc
        ‖q0.2 0‖ ^ r = 1 * ‖q0.2 0‖ ^ r := (one_mul _).symm
        _ ≤ (r.factorial : ℝ) * ‖q.2 0‖ ^ r :=
          mul_le_mul hfact_ge (pow_le_pow_left₀ hmpos.le hqle r) (pow_nonneg hmpos.le r) (by positivity)
    have h2 : ‖μ‖ ^ r / ‖q0.2 0‖ ^ r ≤ ((‖μ‖ + 1) / ‖q0.2 0‖) ^ r := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg μ) (by linarith) r)
        (pow_nonneg hmpos.le r)
    have h3 : ((‖μ‖ + 1) / ‖q0.2 0‖) ^ r ≤ 1 * ((‖μ‖ + 1) / ‖q0.2 0‖) ^ r * (r.factorial : ℝ) := by
      rw [one_mul]
      exact le_mul_of_one_le_right (by positivity) hfact_ge
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨1, 1, zero_le_one, one_pos, fun _ _ hq => by simp [hKne] at hq⟩

private theorem s8ExpInvP0_adjoint (μ : ℂ) :
    f1ZEqOn f1ConicSector (f1ZAdjoint 0 (s8ExpInvP0 μ)) (s8ExpInvP0 (-μ)) := by
  intro d q hq
  unfold f1ZAdjoint f1OfDrop
  by_cases hd : d ≤ 0
  · rw [ite_eq_left hd]
    set k := (0 - d).toNat
    have h0 : ∀ r ∈ Finset.range (k + 1), r ≠ k →
        f1MultiSum (k - r) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (f1IterY α (f1NegMom (f1Piece (f1ToDrop 0 (s8ExpInvP0 μ)) r))) q) = 0 := by
      intro r hr hne
      have hrlt : r < k := by have := Finset.mem_range.mp hr; omega
      unfold f1MultiSum
      refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
      dsimp only
      set α : Fin 3 → ℕ := ![a0, a1, k - r - a0 - a1]
      have hlen : 1 ≤ α 0 + α 1 + α 2 := by
        have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1
        simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
      have hY0 : f1IterY α (f1NegMom (f1Piece (f1ToDrop 0 (s8ExpInvP0 μ)) r)) = fun _ => 0 := by
        have hdy : ∀ j : Fin 3, f1DY j (f1NegMom (f1Piece (f1ToDrop 0 (s8ExpInvP0 μ)) r)) = fun _ => 0 := by
          intro j; ext z
          change fderiv ℂ (fun w : F1PhasePt => s8ExpInvP0 μ (0 - (r : ℤ)) w.1 (-w.2)) z (Pi.single j 1, 0) = 0
          have hdep : (fun w : F1PhasePt => s8ExpInvP0 μ (0 - (r : ℤ)) w.1 (-w.2)) =
              (fun p : F1Coord => s8ExpInvP0 μ (0 - (r : ℤ)) 0 (-p)) ∘ Prod.snd := rfl
          by_cases hzs : z.2 0 = 0
          · by_cases hdiff : DifferentiableAt ℂ (fun w : F1PhasePt => s8ExpInvP0 μ (0 - (r : ℤ)) w.1 (-w.2)) z
            · have hL : HasDerivAt (fun t : ℂ => z + t • s8DirY j) (s8DirY j) 0 := by
                let M' : ℂ →L[ℂ] F1PhasePt := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (s8DirY j)
                have hM := ((M'.hasFDerivAt (x := (0 : ℂ))).const_add z).hasDerivAt
                have h1 : (fun t : ℂ => z + M' t) = fun t => z + t • s8DirY j := funext fun t => by simp [M']
                have h2 : M' 1 = s8DirY j := by simp [M']
                rwa [h1, h2] at hM
              have hz0 : z + (0 : ℂ) • s8DirY j = z := by simp
              have hc := (hz0.symm ▸ hdiff.hasFDerivAt).comp_hasDerivAt 0 hL
              rw [hz0] at hc
              change HasDerivAt (fun t : ℂ => s8ExpInvP0 μ (0 - (r : ℤ)) (z + t • s8DirY j).1 (-(z + t • s8DirY j).2)) _ 0 at hc
              have hconst : (fun t : ℂ => s8ExpInvP0 μ (0 - (r : ℤ)) (z + t • s8DirY j).1 (-(z + t • s8DirY j).2)) =
                  fun _ => s8ExpInvP0 μ (0 - (r : ℤ)) z.1 (-z.2) := by
                ext t; simp [s8DirY, s8ExpInvP0]
              rw [hconst] at hc
              exact hc.unique (hasDerivAt_const 0 _)
            · rw [fderiv_zero_of_not_differentiableAt hdiff]; rfl
          · have hdiff : DifferentiableAt ℂ (fun p : F1Coord => s8ExpInvP0 μ (0 - (r : ℤ)) 0 (-p)) z.2 := by
              have hana := (s8ExpInvP0_formal μ).2.2.2 r
              let L : F1Coord →L[ℂ] F1PhasePt :=
                (0 : F1Coord →L[ℂ] F1Coord).prod (-(ContinuousLinearMap.id ℂ F1Coord))
              have heq : (fun p : F1Coord => s8ExpInvP0 μ (0 - (r : ℤ)) 0 (-p)) =
                  f1ZPiece (s8ExpInvP0 μ) (0 - (r : ℤ)) ∘ L := by
                ext p; simp [L, f1ZPiece, s8ExpInvP0]
              rw [heq]
              have hL0 : L z.2 = (0, -z.2) := by simp [L]
              have h0neg : L z.2 ∈ f1ConicSector := by
                rw [hL0]; change -(z.2 0) ≠ 0; exact neg_ne_zero.mpr hzs
              exact ((hana.1 (L z.2) h0neg).comp (L.analyticAt z.2)).differentiableAt
            have hcomp := hdiff.hasFDerivAt.comp z (ContinuousLinearMap.snd ℂ F1Coord F1Coord).hasFDerivAt
            rw [hdep, hcomp.fderiv]; simp
        have hstep : ∀ (j : Fin 3) (n : ℕ), 1 ≤ n →
            (f1DY j)^[n] (f1NegMom (f1Piece (f1ToDrop 0 (s8ExpInvP0 μ)) r)) = fun _ => 0 := by
          intro j n hn
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
          ext z; rw [Function.iterate_succ_apply, hdy j]
          exact s8DirD_iter_zero (s8DirY j) m isOpen_univ z trivial
        unfold f1IterY
        by_cases h0 : 1 ≤ α 0
        · rw [hstep 0 (α 0) h0]
          have h1 : (f1DY 1)^[α 1] (fun _ => (0 : ℂ)) = fun _ => 0 :=
            funext fun z => s8DirD_iter_zero (s8DirY 1) (α 1) isOpen_univ z trivial
          rw [h1]; ext z; exact s8DirD_iter_zero (s8DirY 2) (α 2) isOpen_univ z trivial
        · have h0z : α 0 = 0 := by omega
          rw [h0z, Function.iterate_zero_apply]
          by_cases h1 : 1 ≤ α 1
          · rw [hstep 1 (α 1) h1]
            ext z; exact s8DirD_iter_zero (s8DirY 2) (α 2) isOpen_univ z trivial
          · have h1z : α 1 = 0 := by omega
            rw [h1z, Function.iterate_zero_apply, hstep 2 (α 2) (by omega)]
      rw [hY0, s8IterP_zero _ isOpen_univ q trivial, mul_zero]
    have hsumk : f1DropAdjoint (f1ToDrop 0 (s8ExpInvP0 μ)) k q.1 q.2 =
        f1MultiSum (k - k) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (f1IterY α (f1NegMom (f1Piece (f1ToDrop 0 (s8ExpInvP0 μ)) k))) q) := by
      unfold f1DropAdjoint
      exact Finset.sum_eq_single k h0 (by simp)
    rw [hsumk]
    have hms0 : f1MultiSum (k - k) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (f1IterY α (f1NegMom (f1Piece (f1ToDrop 0 (s8ExpInvP0 μ)) k))) q) =
        s8ExpInvP0 μ (0 - (k : ℤ)) q.1 (-q.2) := by
      simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1NegMom, f1Piece, f1ToDrop]
    rw [hms0]
    unfold s8ExpInvP0
    have hnotpos : ¬ (0 < d) := by omega
    have hnotpos2 : ¬ (0 < (0 : ℤ) - (k : ℤ)) := by omega
    rw [ite_eq_right hnotpos2, ite_eq_right hnotpos,
      show (-((0 : ℤ) - (k : ℤ))).toNat = k by omega,
      show (-d).toNat = k by omega]
    change μ ^ k / ((k.factorial : ℂ) * (-q.2 0) ^ k) = (-μ) ^ k / ((k.factorial : ℂ) * (q.2 0) ^ k)
    rw [neg_pow (q.2 0) k, neg_pow μ k]
    have h2 : ((k.factorial : ℂ)) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have h3 : (q.2 0) ^ k ≠ 0 := pow_ne_zero k hq
    have hsq2 : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    field_simp [h2, h3]
    rw [hsq2, mul_one]
  · rw [ite_eq_right hd]
    unfold s8ExpInvP0
    rw [ite_eq_left (by omega)]

private theorem s8ExpInvP0_prod (μ ν : ℂ) :
    f1ZEqOn f1ConicSector (f1ZProd 0 0 (s8ExpInvP0 μ) (s8ExpInvP0 ν)) (s8ExpInvP0 (μ + ν)) := by
  intro d q hq
  unfold f1ZProd f1OfDrop
  by_cases hd : d ≤ 0 + 0
  · rw [ite_eq_left hd]
    set k := (0 + 0 - d).toNat
    unfold f1DropProd
    have hα0 : ∀ r ∈ Finset.range (k + 1), ∀ s ∈ Finset.range (k + 1 - r),
        f1MultiSum (k - r - s) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (f1Piece (f1ToDrop 0 (s8ExpInvP0 μ)) r) q *
          f1IterY α (f1Piece (f1ToDrop 0 (s8ExpInvP0 ν)) s) q) =
        if r + s = k then
          s8ExpInvP0 μ (0 - (r : ℤ)) q.1 q.2 * s8ExpInvP0 ν (0 - (s : ℤ)) q.1 q.2
        else 0 := by
      intro r hr s hs
      by_cases hrs : r + s = k
      · rw [ite_eq_left hrs, show k - r - s = 0 by omega]
        simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop]
      · rw [ite_eq_right hrs]
        have hpos : 1 ≤ k - r - s := by
          have := Finset.mem_range.mp hr; have := Finset.mem_range.mp hs; omega
        unfold f1MultiSum
        refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
        dsimp only
        set α : Fin 3 → ℕ := ![a0, a1, k - r - s - a0 - a1]
        have hlen : 1 ≤ α 0 + α 1 + α 2 := by
          have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1
          simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
        have hdy : ∀ j : Fin 3, f1DY j (f1Piece (f1ToDrop 0 (s8ExpInvP0 ν)) s) = fun _ => 0 := by
          intro j; ext z
          change fderiv ℂ (fun w : F1PhasePt => s8ExpInvP0 ν (0 - (s : ℤ)) w.1 w.2) z (Pi.single j 1, 0) = 0
          by_cases hdiff : DifferentiableAt ℂ (fun w : F1PhasePt => s8ExpInvP0 ν (0 - (s : ℤ)) w.1 w.2) z
          · have hL : HasDerivAt (fun t : ℂ => z + t • s8DirY j) (s8DirY j) 0 := by
              let M' : ℂ →L[ℂ] F1PhasePt := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (s8DirY j)
              have hM := ((M'.hasFDerivAt (x := (0 : ℂ))).const_add z).hasDerivAt
              have h1 : (fun t : ℂ => z + M' t) = fun t => z + t • s8DirY j := funext fun t => by simp [M']
              have h2 : M' 1 = s8DirY j := by simp [M']
              rwa [h1, h2] at hM
            have hz0 : z + (0 : ℂ) • s8DirY j = z := by simp
            have hc := (hz0.symm ▸ hdiff.hasFDerivAt).comp_hasDerivAt 0 hL
            rw [hz0] at hc
            change HasDerivAt (fun t : ℂ => s8ExpInvP0 ν (0 - (s : ℤ)) (z + t • s8DirY j).1 (z + t • s8DirY j).2) _ 0 at hc
            have hconst : (fun t : ℂ => s8ExpInvP0 ν (0 - (s : ℤ)) (z + t • s8DirY j).1 (z + t • s8DirY j).2) =
                fun _ => s8ExpInvP0 ν (0 - (s : ℤ)) z.1 z.2 := by
              ext t; simp [s8DirY, s8ExpInvP0]
            rw [hconst] at hc
            exact hc.unique (hasDerivAt_const 0 _)
          · rw [fderiv_zero_of_not_differentiableAt hdiff]; rfl
        have hstep : ∀ (j : Fin 3) (n : ℕ), 1 ≤ n →
            (f1DY j)^[n] (f1Piece (f1ToDrop 0 (s8ExpInvP0 ν)) s) = fun _ => 0 := by
          intro j n hn
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
          ext z; rw [Function.iterate_succ_apply, hdy j]
          exact s8DirD_iter_zero (s8DirY j) m isOpen_univ z trivial
        have hY0 : f1IterY α (f1Piece (f1ToDrop 0 (s8ExpInvP0 ν)) s) q = 0 := by
          unfold f1IterY
          by_cases h0 : 1 ≤ α 0
          · rw [hstep 0 (α 0) h0]
            have h1 : (f1DY 1)^[α 1] (fun _ => (0 : ℂ)) = fun _ => 0 :=
              funext fun z => s8DirD_iter_zero (s8DirY 1) (α 1) isOpen_univ z trivial
            rw [h1]; exact s8DirD_iter_zero (s8DirY 2) (α 2) isOpen_univ q trivial
          · have h0z : α 0 = 0 := by omega
            rw [h0z, Function.iterate_zero_apply]
            by_cases h1 : 1 ≤ α 1
            · rw [hstep 1 (α 1) h1]
              exact s8DirD_iter_zero (s8DirY 2) (α 2) isOpen_univ q trivial
            · have h1z : α 1 = 0 := by omega
              rw [h1z, Function.iterate_zero_apply, hstep 2 (α 2) (by omega)]
        rw [hY0, mul_zero]
    have hsum_eq : (∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (k + 1 - r),
        f1MultiSum (k - r - s) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (f1Piece (f1ToDrop 0 (s8ExpInvP0 μ)) r) (q.1, q.2) *
          f1IterY α (f1Piece (f1ToDrop 0 (s8ExpInvP0 ν)) s) (q.1, q.2))) =
        ∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (k + 1 - r),
          if r + s = k then s8ExpInvP0 μ (0 - (r : ℤ)) q.1 q.2 * s8ExpInvP0 ν (0 - (s : ℤ)) q.1 q.2 else 0 :=
      Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs => hα0 r hr s hs
    rw [hsum_eq]
    have hcoll : (∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (k + 1 - r),
          if r + s = k then s8ExpInvP0 μ (0 - (r : ℤ)) q.1 q.2 * s8ExpInvP0 ν (0 - (s : ℤ)) q.1 q.2 else 0) =
        ∑ r ∈ Finset.range (k + 1),
          s8ExpInvP0 μ (0 - (r : ℤ)) q.1 q.2 * s8ExpInvP0 ν (0 - ((k - r : ℕ) : ℤ)) q.1 q.2 := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [Finset.sum_eq_single (k - r)]
      · rw [ite_eq_left (by omega)]
      · intro s _ hne; rw [ite_eq_right (by omega)]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hcoll]
    have hbin : (∑ r ∈ Finset.range (k + 1),
          (μ ^ r / ((r.factorial : ℂ) * (q.2 0) ^ r)) *
          (ν ^ (k - r) / (((k - r).factorial : ℂ) * (q.2 0) ^ (k - r)))) =
        (μ + ν) ^ k / ((k.factorial : ℂ) * (q.2 0) ^ k) := by
      have hfk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      have hpk : (q.2 0) ^ k ≠ 0 := pow_ne_zero k hq
      rw [add_pow, Finset.sum_div]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hfr : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
      have hfkr : ((k - r).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k - r)
      have hpr : (q.2 0) ^ r ≠ 0 := pow_ne_zero r hq
      have hpkr : (q.2 0) ^ (k - r) ≠ 0 := pow_ne_zero (k - r) hq
      have hpow : (q.2 0) ^ r * (q.2 0) ^ (k - r) = (q.2 0) ^ k := by
        rw [← pow_add, Nat.add_sub_of_le hrk]
      have hch : (k.choose r : ℂ) * (r.factorial : ℂ) * ((k - r).factorial : ℂ) = (k.factorial : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrk
      field_simp [hfk, hpk, hfr, hfkr, hpr, hpkr]
      rw [← hch, ← hpow]
      ring
    have hL : (∑ r ∈ Finset.range (k + 1),
          s8ExpInvP0 μ (0 - (r : ℤ)) q.1 q.2 * s8ExpInvP0 ν (0 - ((k - r : ℕ) : ℤ)) q.1 q.2) =
        ∑ r ∈ Finset.range (k + 1),
          (μ ^ r / ((r.factorial : ℂ) * (q.2 0) ^ r)) *
          (ν ^ (k - r) / (((k - r).factorial : ℂ) * (q.2 0) ^ (k - r))) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold s8ExpInvP0
      rw [ite_eq_right (by omega : ¬ (0 < (0 : ℤ) - (r : ℤ))),
        ite_eq_right (by omega : ¬ (0 < (0 : ℤ) - ((k - r : ℕ) : ℤ))),
        show (-((0 : ℤ) - (r : ℤ))).toNat = r by omega,
        show (-((0 : ℤ) - ((k - r : ℕ) : ℤ))).toNat = k - r by omega]
    rw [hL, hbin]
    unfold s8ExpInvP0
    rw [ite_eq_right (by omega : ¬ (0 < d)), show (-d).toNat = k by omega]
  · rw [ite_eq_right hd]
    unfold s8ExpInvP0
    rw [ite_eq_left (by omega)]

private theorem s8ExpInvP0_zero_eq_one :
    f1ZEqOn f1ConicSector (s8ExpInvP0 0) f1ZOne := by
  intro d q _
  unfold s8ExpInvP0 f1ZOne f1OfDrop f1DropOne
  by_cases hd : 0 < d
  · rw [ite_eq_left hd, ite_eq_right (by omega)]
  · rw [ite_eq_right hd, ite_eq_left (by omega)]
    by_cases h0 : d = 0
    · subst h0; simp
    · have hne : (-d).toNat ≠ 0 := by omega
      have hne2 : (0 - d).toNat ≠ 0 := by omega
      rw [ite_eq_right hne2, zero_pow hne, zero_div]


/-! ### Part 7b: Formal-Analytic Truncation Bridge -/

private def s8Trunc (m : ℤ) (K : ℕ) (P : F1ZSym) : F1ZSym :=
  fun d y p => if d ≤ m ∧ (m - d).toNat ≤ K then P d y p else 0

private theorem s8Trunc_eq (m : ℤ) (K : ℕ) (P : F1ZSym) (d : ℤ) (q : F1PhasePt)
    (h1 : d ≤ m) (h2 : (m - d).toNat ≤ K) :
    s8Trunc m K P d q.1 q.2 = P d q.1 q.2 := by
  unfold s8Trunc; rw [ite_eq_left ⟨h1, h2⟩]

private theorem s8Trunc_ana (m : ℤ) (K : ℕ) (V : Set F1PhasePt) (A : F1ZSym)
    (hA : f1ZIsFormalAnalytic m V A) :
    f1ZIsAnalytic m V (s8Trunc m K A) := by
  rcases hA with ⟨hV, hVc, _, hAna⟩
  refine ⟨fun d hd q _ => by unfold s8Trunc; rw [ite_eq_right (fun h => by omega)],
    hV, hVc, fun r => ?_, fun C hC hCV => ?_⟩
  · by_cases hrK : r ≤ K
    · have hEq : f1Piece (f1ToDrop m (s8Trunc m K A)) r = f1ZPiece A (m - r) := by
        ext q; unfold f1Piece f1ToDrop s8Trunc f1ZPiece
        rw [ite_eq_left ⟨by omega, by omega⟩]
      rw [hEq]; exact hAna r
    · have hEq : f1Piece (f1ToDrop m (s8Trunc m K A)) r = fun _ => 0 := by
        ext q; unfold f1Piece f1ToDrop s8Trunc
        rw [ite_eq_right (fun h => hrK (by omega))]
      rw [hEq]; exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩
  · have hbd : ∀ r : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ q ∈ C, ‖A (m - r) q.1 q.2‖ ≤ M := by
      intro r
      by_cases hCne : C.Nonempty
      · have hcont : ContinuousOn (fun q => ‖f1ZPiece A (m - r) q‖) C :=
          ((hAna r).1.continuousOn.mono hCV).norm
        obtain ⟨q0, hq0C, hq0max⟩ := hC.exists_isMaxOn hCne hcont
        exact ⟨‖f1ZPiece A (m - r) q0‖, norm_nonneg _, fun q hq => hq0max hq⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hCne
        exact ⟨0, le_rfl, fun _ hq => by simp [hCne] at hq⟩
    choose Mfun hMfun_nn hMfun_b using hbd
    let Mtot : ℝ := ∑ r ∈ Finset.range (K + 1), Mfun r
    have hMnn : 0 ≤ Mtot := Finset.sum_nonneg fun j _ => hMfun_nn j
    refine ⟨Mtot, 1, hMnn, one_pos, fun r q hq => ?_⟩
    unfold f1ToDrop s8Trunc
    by_cases hrK : r ≤ K
    · have hmem : r ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hrK)
      rw [ite_eq_left ⟨by omega, by omega⟩]
      have h1 : ‖A (m - r) q.1 q.2‖ ≤ Mfun r := hMfun_b r q hq
      have h2 : Mfun r ≤ Mtot := Finset.single_le_sum (fun j _ => hMfun_nn j) hmem
      have h3 : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
      calc
        ‖A (m - r) q.1 q.2‖ ≤ Mtot := h1.trans h2
        _ ≤ Mtot * 1 ^ r * (r.factorial : ℝ) := by
          rw [one_pow, mul_one]; exact le_mul_of_one_le_right hMnn h3
    · rw [ite_eq_right (fun h => hrK (by omega)), norm_zero]; positivity

private theorem s8Prod_trunc (m n : ℤ) (K : ℕ) {V : Set F1PhasePt} (hV : IsOpen V)
    (P Q : F1ZSym) (d : ℤ) (q : F1PhasePt) (hq : q ∈ V) (hd : d ≤ m + n) (hK : (m + n - d).toNat ≤ K) :
    f1ZProd m n (s8Trunc m K P) (s8Trunc n K Q) d q.1 q.2 = f1ZProd m n P Q d q.1 q.2 := by
  unfold f1ZProd f1OfDrop
  rw [ite_eq_left hd, ite_eq_left hd]
  unfold f1DropProd
  refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs => ?_
  have hrK : r ≤ K := by have := Finset.mem_range.mp hr; omega
  have hsK : s ≤ K := by have := Finset.mem_range.mp hs; omega
  unfold f1MultiSum
  refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
  dsimp only [Prod.mk.eta]
  have hPeq : Set.EqOn (f1Piece (f1ToDrop m (s8Trunc m K P)) r) (f1Piece (f1ToDrop m P) r) V :=
    fun z _ => s8Trunc_eq m K P (m - r) z (by omega) (by omega)
  have hQeq : Set.EqOn (f1Piece (f1ToDrop n (s8Trunc n K Q)) s) (f1Piece (f1ToDrop n Q) s) V :=
    fun z _ => s8Trunc_eq n K Q (n - s) z (by omega) (by omega)
  rw [s8IterP_congr _ hV hPeq hq, s8IterY_congr _ hV hQeq hq]

private theorem s8Adj_trunc (m : ℤ) (K : ℕ) {V : Set F1PhasePt} (hV : IsOpen V)
    (P : F1ZSym) (d : ℤ) (q : F1PhasePt) (hq : q ∈ V) (hd : d ≤ m) (hK : (m - d).toNat ≤ K) :
    f1ZAdjoint m (s8Trunc m K P) d q.1 q.2 = f1ZAdjoint m P d q.1 q.2 := by
  unfold f1ZAdjoint f1OfDrop
  rw [ite_eq_left hd, ite_eq_left hd]
  unfold f1DropAdjoint
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrK : r ≤ K := by have := Finset.mem_range.mp hr; omega
  unfold f1MultiSum
  refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
  dsimp only [Prod.mk.eta]
  have hPeq : Set.EqOn (f1NegMom (f1Piece (f1ToDrop m (s8Trunc m K P)) r))
      (f1NegMom (f1Piece (f1ToDrop m P) r)) V :=
    fun z _ => s8Trunc_eq m K P (m - r) (z.1, -z.2) (by omega) (by omega)
  rw [s8IterP_congr _ hV (s8IterY_congr _ hV hPeq) hq]

private theorem s8Formal_of_analytic {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) : f1ZIsFormalAnalytic m U P :=
  ⟨hP.2.1, hP.2.2.1, hP.1, hP.2.2.2.1⟩

private theorem s8Formal_zero (m : ℤ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) :
    f1ZIsFormalAnalytic m U f1ZZero :=
  ⟨hU, hUc, fun _ _ _ _ => rfl, fun _ => ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp [f1ZPiece, f1ZZero]⟩⟩

private theorem s8Formal_one {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) :
    f1ZIsFormalAnalytic 0 U f1ZOne := by
  refine ⟨hU, hUc, fun d hd _ _ => by unfold f1ZOne f1OfDrop; rw [ite_eq_right (by omega)], fun r => ?_⟩
  cases r with
  | zero =>
    have hEq : f1ZPiece f1ZOne (0 - (0 : ℕ)) = fun _ => 1 := by ext z; simp [f1ZPiece, f1ZOne, f1OfDrop, f1DropOne]
    rw [hEq]; exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩
  | succ r =>
    have hEq : f1ZPiece f1ZOne (0 - ((r + 1 : ℕ) : ℤ)) = fun _ => 0 := by
      ext z; unfold f1ZPiece f1ZOne f1OfDrop f1DropOne
      rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    rw [hEq]; exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩

private theorem s8Formal_congr {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsFormalAnalytic m U P) (hEq : f1ZEqOn U P Q) : f1ZIsFormalAnalytic m U Q := by
  rcases hP with ⟨hU, hUc, hfil, hAna⟩
  refine ⟨hU, hUc, fun d hd q hq => (hEq d q hq).symm.trans (hfil d hd q hq), fun r => ?_⟩
  refine ⟨fun q hq => ((hAna r).1 q hq).congr
      (Filter.eventually_of_mem (hU.mem_nhds hq) fun z hz => hEq (m - r) z hz),
    fun q hq c hc => ?_⟩
  change Q (m - r) q.1 (c • q.2) = c ^ (m - r) * Q (m - r) q.1 q.2
  rw [← hEq (m - r) (q.1, c • q.2) (hUc q hq c hc), ← hEq (m - r) q hq]
  exact (hAna r).2 q hq c hc

private theorem s8Formal_mono {m : ℤ} {V U : Set F1PhasePt} {P : F1ZSym}
    (hVU : V ⊆ U) (hV : IsOpen V) (hVc : f1IsConic V) (hP : f1ZIsFormalAnalytic m U P) :
    f1ZIsFormalAnalytic m V P :=
  ⟨hV, hVc, fun d hd q hq => hP.2.2.1 d hd q (hVU hq),
    fun r => ⟨(hP.2.2.2 r).1.mono hVU, fun q hq c hc => (hP.2.2.2 r).2 q (hVU hq) c hc⟩⟩

private theorem s8Formal_prod_formal (hF1 : T_f_1_local_model_v1) {m n : ℤ} {U : Set F1PhasePt}
    {P Q : F1ZSym} (hP : f1ZIsFormalAnalytic m U P) (hQ : f1ZIsFormalAnalytic n U Q) :
    f1ZIsFormalAnalytic (m + n) U (f1ZProd m n P Q) := by
  rcases hF1 with ⟨_, _, _, _, _, _, _, _, _, _, h6, _⟩
  have hProdAna := h6.2.2.2.2.2.2.2.1
  have hU := hP.1; have hUc := hP.2.1
  refine ⟨hU, hUc, fun d hd _ _ => by unfold f1ZProd f1OfDrop; rw [ite_eq_right (by omega)], fun r => ?_⟩
  have hT := hProdAna U m n _ _ (s8Trunc_ana m r U P hP) (s8Trunc_ana n r U Q hQ)
  have hEq : Set.EqOn (f1ZPiece (f1ZProd m n (s8Trunc m r P) (s8Trunc n r Q)) (m + n - r))
      (f1ZPiece (f1ZProd m n P Q) (m + n - r)) U :=
    fun z hz => s8Prod_trunc m n r hU P Q (m + n - r) z hz (by omega) (by omega)
  refine ⟨fun q hq => ((hT.2.2.2.1 r).1 q hq).congr
      (Filter.eventually_of_mem (hU.mem_nhds hq) fun z hz => hEq hz),
    fun q hq c hc => ?_⟩
  rw [← hEq (hUc q hq c hc), ← hEq hq]
  exact (hT.2.2.2.1 r).2 q hq c hc

private theorem s8Formal_adj_formal (hF1 : T_f_1_local_model_v1) {m : ℤ} {U : Set F1PhasePt}
    {P : F1ZSym} (hP : f1ZIsFormalAnalytic m U P) :
    f1ZIsFormalAnalytic m U (f1ZAdjoint m P) := by
  rcases hF1 with ⟨_, _, _, _, _, _, _, _, _, _, h6, _⟩
  have hAdjAna := h6.2.2.2.2.2.2.2.2.1
  have hU := hP.1; have hUc := hP.2.1
  refine ⟨hU, hUc, fun d hd _ _ => by unfold f1ZAdjoint f1OfDrop; rw [ite_eq_right (by omega)], fun r => ?_⟩
  have hT := hAdjAna U m _ (s8Trunc_ana m r U P hP)
  have hEq : Set.EqOn (f1ZPiece (f1ZAdjoint m (s8Trunc m r P)) (m - r))
      (f1ZPiece (f1ZAdjoint m P) (m - r)) U :=
    fun z hz => s8Adj_trunc m r hU P (m - r) z hz (by omega) (by omega)
  refine ⟨fun q hq => ((hT.2.2.2.1 r).1 q hq).congr
      (Filter.eventually_of_mem (hU.mem_nhds hq) fun z hz => hEq hz),
    fun q hq c hc => ?_⟩
  rw [← hEq (hUc q hq c hc), ← hEq hq]
  exact (hT.2.2.2.1 r).2 q hq c hc

private theorem s8Formal_prod_assoc (hF1 : T_f_1_local_model_v1) {m n l : ℤ} {U : Set F1PhasePt}
    {P Q R : F1ZSym} (hP : f1ZIsFormalAnalytic m U P) (hQ : f1ZIsFormalAnalytic n U Q)
    (hR : f1ZIsFormalAnalytic l U R) :
    f1ZEqOn U (f1ZProd (m + n) l (f1ZProd m n P Q) R)
      (f1ZProd m (n + l) P (f1ZProd n l Q R)) := by
  rcases hF1 with ⟨_, _, _, _, _, _, _, _, _, _, _, h7⟩
  have hCongr := h7.1; have hAssoc := h7.2.2.1
  have hU := hP.1
  intro d q hq
  by_cases hd : d ≤ m + n + l
  · set K := (m + n + l - d).toNat
    have h1 := hAssoc U m n l (s8Trunc m K P) (s8Trunc n K Q) (s8Trunc l K R)
      (s8Trunc_ana m K U P hP) (s8Trunc_ana n K U Q hQ) (s8Trunc_ana l K U R hR) d q hq
    have hL1 : f1ZProd (m + n) l (f1ZProd m n (s8Trunc m K P) (s8Trunc n K Q)) (s8Trunc l K R) d q.1 q.2 =
        f1ZProd (m + n) l (f1ZProd m n P Q) R d q.1 q.2 := by
      have hPQ : ∀ r, r ≤ K → Set.EqOn (f1Piece (f1ToDrop (m + n) (f1ZProd m n (s8Trunc m K P) (s8Trunc n K Q))) r)
          (f1Piece (f1ToDrop (m + n) (f1ZProd m n P Q)) r) U :=
        fun r hr z hz => s8Prod_trunc m n K hU P Q (m + n - r) z hz (by omega) (by omega)
      have hReq : ∀ s, s ≤ K → Set.EqOn (f1Piece (f1ToDrop l (s8Trunc l K R)) s)
          (f1Piece (f1ToDrop l R) s) U :=
        fun s hs z _ => s8Trunc_eq l K R (l - s) z (by omega) (by omega)
      rw [s8ZProd_apply_of_le (m + n) l _ _ hd, s8ZProd_apply_of_le (m + n) l _ _ hd]; unfold f1DropProd
      refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs => ?_
      have hrK : r ≤ K := by have := Finset.mem_range.mp hr; omega
      have hsK : s ≤ K := by have := Finset.mem_range.mp hs; omega
      unfold f1MultiSum
      refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
      dsimp only [Prod.mk.eta]
      rw [s8IterP_congr _ hU (hPQ r hrK) hq, s8IterY_congr _ hU (hReq s hsK) hq]
    have hR1 : f1ZProd m (n + l) (s8Trunc m K P) (f1ZProd n l (s8Trunc n K Q) (s8Trunc l K R)) d q.1 q.2 =
        f1ZProd m (n + l) P (f1ZProd n l Q R) d q.1 q.2 := by
      have hPeq : ∀ r, r ≤ K → Set.EqOn (f1Piece (f1ToDrop m (s8Trunc m K P)) r)
          (f1Piece (f1ToDrop m P) r) U :=
        fun r hr z _ => s8Trunc_eq m K P (m - r) z (by omega) (by omega)
      have hQR : ∀ s, s ≤ K → Set.EqOn (f1Piece (f1ToDrop (n + l) (f1ZProd n l (s8Trunc n K Q) (s8Trunc l K R))) s)
          (f1Piece (f1ToDrop (n + l) (f1ZProd n l Q R)) s) U :=
        fun s hs z hz => s8Prod_trunc n l K hU Q R (n + l - s) z hz (by omega) (by omega)
      have hd' : d ≤ m + (n + l) := by omega
      rw [s8ZProd_apply_of_le m (n + l) _ _ hd', s8ZProd_apply_of_le m (n + l) _ _ hd']; unfold f1DropProd
      refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs => ?_
      have hrK : r ≤ K := by have := Finset.mem_range.mp hr; omega
      have hsK : s ≤ K := by have := Finset.mem_range.mp hs; omega
      unfold f1MultiSum
      refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
      dsimp only [Prod.mk.eta]
      rw [s8IterP_congr _ hU (hPeq r hrK) hq, s8IterY_congr _ hU (hQR s hsK) hq]
    exact (hL1.symm.trans h1).trans hR1
  · unfold f1ZProd f1OfDrop; rw [ite_eq_right hd, ite_eq_right (by omega)]

private theorem s8Formal_prod_unitL (hF1 : T_f_1_local_model_v1) {m : ℤ} {U : Set F1PhasePt}
    {P : F1ZSym} (hP : f1ZIsFormalAnalytic m U P) :
    f1ZEqOn U (f1ZProd 0 m f1ZOne P) P := by
  rcases hF1 with ⟨_, _, _, _, _, _, _, _, _, _, _, h7⟩
  have hUnitL := h7.2.2.2.1
  intro d q hq
  by_cases hd : d ≤ m
  · set K := (m - d).toNat
    have h1 := hUnitL U m (s8Trunc m K P) (s8Trunc_ana m K U P hP) d q hq
    have h2 : f1ZProd 0 m (s8Trunc 0 K f1ZOne) (s8Trunc m K P) d q.1 q.2 =
        f1ZProd 0 m f1ZOne P d q.1 q.2 := s8Prod_trunc 0 m K hP.1 f1ZOne P d q hq (by omega) (by omega)
    have h1eq : f1ZProd 0 m (s8Trunc 0 K f1ZOne) (s8Trunc m K P) d q.1 q.2 =
        f1ZProd 0 m f1ZOne (s8Trunc m K P) d q.1 q.2 := by
      refine h7.1 U hP.1 0 m _ _ _ _ (fun e z _ => ?_) (fun _ _ _ => rfl) d q hq
      unfold s8Trunc f1ZOne f1OfDrop f1DropOne
      by_cases he : e = 0
      · subst he; simp
      · by_cases he0 : e ≤ 0
        · rw [ite_eq_left he0, ite_eq_right (by omega : (0 - e).toNat ≠ 0)]; split_ifs <;> rfl
        · rw [ite_eq_right he0, ite_eq_right (fun h => he0 h.1)]
    exact (h2.symm.trans (h1eq.trans h1)).trans (s8Trunc_eq m K P d q hd le_rfl)
  · unfold f1ZProd f1OfDrop; rw [ite_eq_right (by omega), hP.2.2.1 d (by omega) q hq]

private theorem s8Formal_prod_unitR (hF1 : T_f_1_local_model_v1) {m : ℤ} {U : Set F1PhasePt}
    {P : F1ZSym} (hP : f1ZIsFormalAnalytic m U P) :
    f1ZEqOn U (f1ZProd m 0 P f1ZOne) P := by
  rcases hF1 with ⟨_, _, _, _, _, _, _, _, _, _, _, h7⟩
  have hUnitR := h7.2.2.2.2.1
  intro d q hq
  by_cases hd : d ≤ m
  · set K := (m - d).toNat
    have h1 := hUnitR U m (s8Trunc m K P) (s8Trunc_ana m K U P hP) d q hq
    have h2 : f1ZProd m 0 (s8Trunc m K P) (s8Trunc 0 K f1ZOne) d q.1 q.2 =
        f1ZProd m 0 P f1ZOne d q.1 q.2 := s8Prod_trunc m 0 K hP.1 P f1ZOne d q hq (by omega) (by omega)
    have h1eq : f1ZProd m 0 (s8Trunc m K P) (s8Trunc 0 K f1ZOne) d q.1 q.2 =
        f1ZProd m 0 (s8Trunc m K P) f1ZOne d q.1 q.2 := by
      refine h7.1 U hP.1 m 0 _ _ _ _ (fun _ _ _ => rfl) (fun e z _ => ?_) d q hq
      unfold s8Trunc f1ZOne f1OfDrop f1DropOne
      by_cases he : e = 0
      · subst he; simp
      · by_cases he0 : e ≤ 0
        · rw [ite_eq_left he0, ite_eq_right (by omega : (0 - e).toNat ≠ 0)]; split_ifs <;> rfl
        · rw [ite_eq_right he0, ite_eq_right (fun h => he0 h.1)]
    exact (h2.symm.trans (h1eq.trans h1)).trans (s8Trunc_eq m K P d q hd le_rfl)
  · unfold f1ZProd f1OfDrop; rw [ite_eq_right (by omega), hP.2.2.1 d (by omega) q hq]

private theorem s8Formal_adj_prod (hF1 : T_f_1_local_model_v1) {m n : ℤ} {U : Set F1PhasePt}
    {P Q : F1ZSym} (hP : f1ZIsFormalAnalytic m U P) (hQ : f1ZIsFormalAnalytic n U Q) :
    f1ZEqOn U (f1ZAdjoint (m + n) (f1ZProd m n P Q))
      (f1ZProd n m (f1ZAdjoint n Q) (f1ZAdjoint m P)) := by
  rcases hF1 with ⟨_, _, _, _, _, _, _, _, _, _, _, h7⟩
  have hAdjProd := h7.2.2.2.2.2.2.2.2.2.2.2.1
  have hU := hP.1; have hUc := hP.2.1
  intro d q hq
  by_cases hd : d ≤ m + n
  · set K := (m + n - d).toNat
    have h1 := hAdjProd U m n (s8Trunc m K P) (s8Trunc n K Q)
      (s8Trunc_ana m K U P hP) (s8Trunc_ana n K U Q hQ) d q hq
    have hL : f1ZAdjoint (m + n) (f1ZProd m n (s8Trunc m K P) (s8Trunc n K Q)) d q.1 q.2 =
        f1ZAdjoint (m + n) (f1ZProd m n P Q) d q.1 q.2 := by
      rw [s8ZAdjoint_apply_of_le (m + n) _ hd, s8ZAdjoint_apply_of_le (m + n) _ hd]; unfold f1DropAdjoint
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrK : r ≤ K := by have := Finset.mem_range.mp hr; omega
      unfold f1MultiSum
      refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
      dsimp only [Prod.mk.eta]
      have hPQ : Set.EqOn (f1NegMom (f1Piece (f1ToDrop (m + n) (f1ZProd m n (s8Trunc m K P) (s8Trunc n K Q))) r))
          (f1NegMom (f1Piece (f1ToDrop (m + n) (f1ZProd m n P Q)) r)) U := fun z hz => by
        have hzneg : (z.1, -z.2) ∈ U := by
          have := hUc z hz (-1) (by norm_num); simpa using this
        exact s8Prod_trunc m n K hU P Q (m + n - r) (z.1, -z.2) hzneg (by omega) (by omega)
      rw [s8IterP_congr _ hU (s8IterY_congr _ hU hPQ) hq]
    have hR : f1ZProd n m (f1ZAdjoint n (s8Trunc n K Q)) (f1ZAdjoint m (s8Trunc m K P)) d q.1 q.2 =
        f1ZProd n m (f1ZAdjoint n Q) (f1ZAdjoint m P) d q.1 q.2 := by
      have hd' : d ≤ n + m := by omega
      rw [s8ZProd_apply_of_le n m _ _ hd', s8ZProd_apply_of_le n m _ _ hd']; unfold f1DropProd
      refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs => ?_
      have hrK : r ≤ K := by have := Finset.mem_range.mp hr; omega
      have hsK : s ≤ K := by have := Finset.mem_range.mp hs; omega
      unfold f1MultiSum
      refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
      dsimp only [Prod.mk.eta]
      have hQeq : Set.EqOn (f1Piece (f1ToDrop n (f1ZAdjoint n (s8Trunc n K Q))) r)
          (f1Piece (f1ToDrop n (f1ZAdjoint n Q)) r) U :=
        fun z hz => s8Adj_trunc n K hU Q (n - r) z hz (by omega) (by omega)
      have hPeq : Set.EqOn (f1Piece (f1ToDrop m (f1ZAdjoint m (s8Trunc m K P))) s)
          (f1Piece (f1ToDrop m (f1ZAdjoint m P)) s) U :=
        fun z hz => s8Adj_trunc m K hU P (m - s) z hz (by omega) (by omega)
      rw [s8IterP_congr _ hU hQeq hq, s8IterY_congr _ hU hPeq hq]
    exact (hL.symm.trans h1).trans hR
  · unfold f1ZAdjoint f1ZProd f1OfDrop; rw [ite_eq_right hd, ite_eq_right (by omega)]

private theorem s8Formal_adj_invol (hF1 : T_f_1_local_model_v1) {m : ℤ} {U : Set F1PhasePt}
    {P : F1ZSym} (hP : f1ZIsFormalAnalytic m U P) :
    f1ZEqOn U (f1ZAdjoint m (f1ZAdjoint m P)) P := by
  rcases hF1 with ⟨_, _, h2, _, _, _, _, _, _, _, _, _⟩
  have hU := hP.1; have hUc := hP.2.1
  intro d q hq
  by_cases hd : d ≤ m
  · set K := (m - d).toNat
    have hT := s8Trunc_ana m K U P hP
    have hDrop := (h2 U m m (f1ToDrop m (s8Trunc m K P)) (f1ToDrop m (s8Trunc m K P)) hT.2 hT.2).2.2.1 K q hq
    have hL : f1ZAdjoint m (f1ZAdjoint m (s8Trunc m K P)) d q.1 q.2 =
        f1ZAdjoint m (f1ZAdjoint m P) d q.1 q.2 := by
      rw [s8ZAdjoint_apply_of_le m _ hd, s8ZAdjoint_apply_of_le m _ hd]; unfold f1DropAdjoint
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrK : r ≤ K := by have := Finset.mem_range.mp hr; omega
      unfold f1MultiSum
      refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
      dsimp only [Prod.mk.eta]
      have hEq : Set.EqOn (f1NegMom (f1Piece (f1ToDrop m (f1ZAdjoint m (s8Trunc m K P))) r))
          (f1NegMom (f1Piece (f1ToDrop m (f1ZAdjoint m P)) r)) U := fun z hz => by
        have hzneg : (z.1, -z.2) ∈ U := by have := hUc z hz (-1) (by norm_num); simpa using this
        exact s8Adj_trunc m K hU P (m - r) (z.1, -z.2) hzneg (by omega) (by omega)
      rw [s8IterP_congr _ hU (s8IterY_congr _ hU hEq) hq]
    have hM : f1ZAdjoint m (f1ZAdjoint m (s8Trunc m K P)) d q.1 q.2 =
        s8Trunc m K P d q.1 q.2 := by
      have h1 : f1ZAdjoint m (f1ZAdjoint m (s8Trunc m K P)) d q.1 q.2 =
          f1DropAdjoint (f1DropAdjoint (f1ToDrop m (s8Trunc m K P))) K q.1 q.2 := by
        rw [s8ZAdjoint_apply_of_le m _ hd]
        have hTo : f1ToDrop m (f1ZAdjoint m (s8Trunc m K P)) =
            f1DropAdjoint (f1ToDrop m (s8Trunc m K P)) := by
          ext r y p; unfold f1ToDrop f1ZAdjoint f1OfDrop; rw [ite_eq_left (by omega)]
          have : (m - (m - (r : ℤ))).toNat = r := by omega
          rw [this]
          rfl
        rw [hTo]
      rw [h1, hDrop]; unfold f1ToDrop
      have : m - (K : ℤ) = d := by omega
      rw [this]
    exact (hL.symm.trans hM).trans (s8Trunc_eq m K P d q hd le_rfl)
  · unfold f1ZAdjoint f1OfDrop; rw [ite_eq_right hd, hP.2.2.1 d (by omega) q hq]

private theorem s8ZProd_principal (m n : ℤ) (P Q : F1ZSym) (q : F1PhasePt) :
    f1Principal (m + n) (f1ZProd m n P Q) q = f1Principal m P q * f1Principal n Q q := by
  simp [f1Principal, f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY,
    f1Piece, f1ToDrop]

private theorem s8Conj_mul (hF1 : T_f_1_local_model_v1) {V : Set F1PhasePt}
    {P Pn A B : F1ZSym} {m n : ℤ}
    (hP : f1ZIsFormalAnalytic 0 V P) (hPn : f1ZIsFormalAnalytic 0 V Pn)
    (hA : f1ZIsFormalAnalytic m V A) (hB : f1ZIsFormalAnalytic n V B)
    (hPnP : f1ZEqOn V (f1ZProd 0 0 Pn P) f1ZOne) :
    f1ZEqOn V
      (f1ZProd (m + n) 0 (f1ZProd 0 (m + n) P (f1ZProd m n A B)) Pn)
      (f1ZProd m n (f1ZProd m 0 (f1ZProd 0 m P A) Pn) (f1ZProd n 0 (f1ZProd 0 n P B) Pn)) := by
  have hCongr := hF1.2.2.2.2.2.2.2.2.2.2.2.1
  have hV : IsOpen V := hP.1
  have hPA : f1ZIsFormalAnalytic m V (f1ZProd 0 m P A) := by
    simpa [zero_add] using s8Formal_prod_formal hF1 hP hA
  have hPB : f1ZIsFormalAnalytic n V (f1ZProd 0 n P B) := by
    simpa [zero_add] using s8Formal_prod_formal hF1 hP hB
  have hPBa : f1ZIsFormalAnalytic n V (f1ZProd n 0 (f1ZProd 0 n P B) Pn) := by
    simpa [add_zero] using s8Formal_prod_formal hF1 hPB hPn
  have hmid : f1ZEqOn V
      (f1ZProd 0 n Pn (f1ZProd n 0 (f1ZProd 0 n P B) Pn))
      (f1ZProd n 0 B Pn) := fun e z hz => by
    have h1 : f1ZProd 0 n Pn (f1ZProd n 0 (f1ZProd 0 n P B) Pn) e z.1 z.2 =
        f1ZProd n 0 (f1ZProd 0 n Pn (f1ZProd 0 n P B)) Pn e z.1 z.2 := by
      have ha := (s8Formal_prod_assoc hF1 hPn hPB hPn e z hz).symm
      simpa [zero_add, add_zero] using ha
    have h2 : f1ZEqOn V (f1ZProd 0 n Pn (f1ZProd 0 n P B)) (f1ZProd 0 n (f1ZProd 0 0 Pn P) B) := fun e' z' hz' => by
      have ha := (s8Formal_prod_assoc hF1 hPn hP hB e' z' hz').symm
      simpa [zero_add] using ha
    have h3 : f1ZEqOn V (f1ZProd 0 n (f1ZProd 0 0 Pn P) B) (f1ZProd 0 n f1ZOne B) :=
      hCongr V hV 0 n _ _ _ _ hPnP (fun _ _ _ => rfl)
    have h4 : f1ZEqOn V (f1ZProd 0 n Pn (f1ZProd 0 n P B)) B := fun e' z' hz' =>
      ((h2 e' z' hz').trans (h3 e' z' hz')).trans (s8Formal_prod_unitL hF1 hB e' z' hz')
    exact h1.trans (hCongr V hV n 0 _ _ _ _ h4 (fun _ _ _ => rfl) e z hz)
  intro d q hq
  symm
  have s1 : f1ZProd m n (f1ZProd m 0 (f1ZProd 0 m P A) Pn) (f1ZProd n 0 (f1ZProd 0 n P B) Pn) d q.1 q.2 =
      f1ZProd m n (f1ZProd 0 m P A) (f1ZProd 0 n Pn (f1ZProd n 0 (f1ZProd 0 n P B) Pn)) d q.1 q.2 := by
    have ha := s8Formal_prod_assoc hF1 hPA hPn hPBa d q hq
    simpa [add_zero, zero_add] using ha
  have s2 : f1ZProd m n (f1ZProd 0 m P A) (f1ZProd 0 n Pn (f1ZProd n 0 (f1ZProd 0 n P B) Pn)) d q.1 q.2 =
      f1ZProd m n (f1ZProd 0 m P A) (f1ZProd n 0 B Pn) d q.1 q.2 :=
    hCongr V hV m n _ _ _ _ (fun _ _ _ => rfl) hmid d q hq
  have s3 : f1ZProd m n (f1ZProd 0 m P A) (f1ZProd n 0 B Pn) d q.1 q.2 =
      f1ZProd (m + n) 0 (f1ZProd m n (f1ZProd 0 m P A) B) Pn d q.1 q.2 := by
    have ha := (s8Formal_prod_assoc hF1 hPA hB hPn d q hq).symm
    simpa [add_zero] using ha
  have s4 : f1ZEqOn V (f1ZProd m n (f1ZProd 0 m P A) B) (f1ZProd 0 (m + n) P (f1ZProd m n A B)) := fun e z hz => by
    have ha := s8Formal_prod_assoc hF1 hP hA hB e z hz
    simpa [zero_add] using ha
  exact ((s1.trans s2).trans s3).trans (hCongr V hV (m + n) 0 _ _ _ _ s4 (fun _ _ _ => rfl) d q hq)

private theorem s8Conj_adj (hF1 : T_f_1_local_model_v1) {V : Set F1PhasePt}
    {P Pn A : F1ZSym} {m : ℤ}
    (hP : f1ZIsFormalAnalytic 0 V P) (hPn : f1ZIsFormalAnalytic 0 V Pn)
    (hA : f1ZIsFormalAnalytic m V A)
    (hPadj : f1ZEqOn V (f1ZAdjoint 0 P) Pn)
    (hPnadj : f1ZEqOn V (f1ZAdjoint 0 Pn) P) :
    f1ZEqOn V
      (f1ZProd m 0 (f1ZProd 0 m P (f1ZAdjoint m A)) Pn)
      (f1ZAdjoint m (f1ZProd m 0 (f1ZProd 0 m P A) Pn)) := by
  have hCongr := hF1.2.2.2.2.2.2.2.2.2.2.2.1
  have hV : IsOpen V := hP.1
  have hAa := s8Formal_adj_formal hF1 hA
  have hPA : f1ZIsFormalAnalytic m V (f1ZProd 0 m P A) := by
    simpa [zero_add] using s8Formal_prod_formal hF1 hP hA
  intro d q hq
  symm
  have s1 : f1ZAdjoint m (f1ZProd m 0 (f1ZProd 0 m P A) Pn) d q.1 q.2 =
      f1ZProd 0 m (f1ZAdjoint 0 Pn) (f1ZAdjoint m (f1ZProd 0 m P A)) d q.1 q.2 := by
    have ha := s8Formal_adj_prod hF1 hPA hPn d q hq
    simpa [add_zero] using ha
  have s2 : f1ZEqOn V (f1ZAdjoint m (f1ZProd 0 m P A)) (f1ZProd m 0 (f1ZAdjoint m A) Pn) := fun e z hz => by
    have ha := s8Formal_adj_prod hF1 hP hA e z hz
    have ha' : f1ZAdjoint m (f1ZProd 0 m P A) e z.1 z.2 = f1ZProd m 0 (f1ZAdjoint m A) (f1ZAdjoint 0 P) e z.1 z.2 := by
      simpa [zero_add] using ha
    exact ha'.trans (hCongr V hV m 0 _ _ _ _ (fun _ _ _ => rfl) hPadj e z hz)
  have s3 : f1ZProd 0 m P (f1ZProd m 0 (f1ZAdjoint m A) Pn) d q.1 q.2 =
      f1ZProd m 0 (f1ZProd 0 m P (f1ZAdjoint m A)) Pn d q.1 q.2 := by
    have ha := (s8Formal_prod_assoc hF1 hP hAa hPn d q hq).symm
    simpa [zero_add] using ha
  exact (s1.trans (hCongr V hV 0 m _ _ _ _ hPnadj s2 d q hq)).trans s3

/-! ### Part 7c: Clause (6) Concrete Nontrivial Holomorphic Family Witness `ψ_μ = Ad(exp(μ / p₀))` -/

private theorem s8Clause6 (hF1 : T_f_1_local_model_v1) :
    ∃ (ψ : ℂ → F1ZSym → F1ZSym),
      (∀ μ : ℂ, ∀ V : Set F1PhasePt, V ⊆ f1ConicSector → IsOpen V → f1IsConic V →
        f1IsStructuredLocalAuto V (ψ μ)) ∧
      (∀ i : Fin 3, f4FamilyIsAnalytic 0 (Set.univ : Set ℂ) f1ConicSector
        (fun μ => f4CoordDiff ψ μ i)) ∧
      ∃ q ∈ f1ConicSector,
        f4CoordDiff ψ 1 0 (-2) q.1 q.2 ≠ 0 ∧
        f1EulerInnerUnit (f4CoordDiff ψ 1) (-1) q.1 q.2 ≠ 0 := by
  classical
  rcases hF1 with ⟨hF1_1a, hF1_1b, hF1_2, hF1_3a, hF1_3b, hF1_4a, hF1_4b, hF1_4c, hF1_4d, hF1_5, hF1_6, hF1_7⟩
  have hF1_full : T_f_1_local_model_v1 :=
    ⟨hF1_1a, hF1_1b, hF1_2, hF1_3a, hF1_3b, hF1_4a, hF1_4b, hF1_4c, hF1_4d, hF1_5, hF1_6, hF1_7⟩
  have hOrd := hF1_5.1
  have hCongr := hF1_7.1
  have hAdjCongr := hF1_7.2.1
  -- Define germ submodule `W q hq : Submodule ℂ F1ZSym` independent of `μ`:
  let isGerm (q : F1PhasePt) (A : F1ZSym) : Prop :=
    ∃ (m : ℤ) (U : Set F1PhasePt), IsOpen U ∧ q ∈ U ∧ U ⊆ f1ConicSector ∧
      (∀ d, m < d → ∀ z ∈ U, A d z.1 z.2 = 0) ∧
      (∀ d, d ≤ m → AnalyticOnNhd ℂ (f1ZPiece A d) U)
  let W (q : F1PhasePt) (hq : q ∈ f1ConicSector) : Submodule ℂ F1ZSym :=
    { carrier := {A | isGerm q A}
      zero_mem' := ⟨0, f1ConicSector, s8ConicSector_open, hq, subset_rfl,
        fun _ _ _ _ => rfl, fun _ _ => analyticOnNhd_const⟩
      add_mem' := by
        rintro A B ⟨m1, U1, hU1, hq1, hU1s, hA1, hA2⟩ ⟨m2, U2, hU2, hq2, _, hB1, hB2⟩
        refine ⟨max m1 m2, U1 ∩ U2, hU1.inter hU2, ⟨hq1, hq2⟩,
          Set.inter_subset_left.trans hU1s, fun d hd z hz => ?_, fun d _ => ?_⟩
        · change A d z.1 z.2 + B d z.1 z.2 = 0
          rw [hA1 d (lt_of_le_of_lt (le_max_left _ _) hd) z hz.1,
              hB1 d (lt_of_le_of_lt (le_max_right _ _) hd) z hz.2, add_zero]
        · have hAa : AnalyticOnNhd ℂ (f1ZPiece A d) (U1 ∩ U2) := by
            by_cases h1 : d ≤ m1
            · exact (hA2 d h1).mono Set.inter_subset_left
            · exact fun z hz => (show AnalyticAt ℂ (fun _ => (0 : ℂ)) z from analyticAt_const).congr
                (Filter.eventually_of_mem ((hU1.inter hU2).mem_nhds hz) fun w hw => (hA1 d (by omega) w hw.1).symm)
          have hBa : AnalyticOnNhd ℂ (f1ZPiece B d) (U1 ∩ U2) := by
            by_cases h2 : d ≤ m2
            · exact (hB2 d h2).mono Set.inter_subset_right
            · exact fun z hz => (show AnalyticAt ℂ (fun _ => (0 : ℂ)) z from analyticAt_const).congr
                (Filter.eventually_of_mem ((hU1.inter hU2).mem_nhds hz) fun w hw => (hB1 d (by omega) w hw.2).symm)
          exact fun z hz => (hAa z hz).add (hBa z hz)
      smul_mem' := by
        rintro c A ⟨m, U, hU, hqU, hUs, hA1, hA2⟩
        refine ⟨m, U, hU, hqU, hUs, fun d hd z hz => by
            change c * A d z.1 z.2 = 0; rw [hA1 d hd z hz, mul_zero],
          fun d hd z hz => analyticAt_const.mul (hA2 d hd z hz)⟩ }
  -- Helper: order-bound independence for `Ad(s8ExpInvP0 μ)` on any open `U ⊆ f1ConicSector`:
  have hAd_indep : ∀ (μ : ℂ) {q : F1PhasePt} {m1 m2 : ℤ} {U1 U2 : Set F1PhasePt} {A : F1ZSym},
      IsOpen U1 → q ∈ U1 → (∀ d, m1 < d → ∀ z ∈ U1, A d z.1 z.2 = 0) →
      IsOpen U2 → q ∈ U2 → (∀ d, m2 < d → ∀ z ∈ U2, A d z.1 z.2 = 0) →
      ∀ d : ℤ,
        f1ZProd m1 0 (f1ZProd 0 m1 (s8ExpInvP0 μ) A) (s8ExpInvP0 (-μ)) d q.1 q.2 =
        f1ZProd m2 0 (f1ZProd 0 m2 (s8ExpInvP0 μ) A) (s8ExpInvP0 (-μ)) d q.1 q.2 := by
    intro μ q m1 m2 U1 U2 A hU1 hq1 hA1 hU2 hq2 hA2 d
    let M : ℤ := max m1 m2
    have hstep : ∀ {m : ℤ} {U : Set F1PhasePt},
        IsOpen U → q ∈ U → m ≤ M → (∀ e, m < e → ∀ z ∈ U, A e z.1 z.2 = 0) →
        f1ZProd M 0 (f1ZProd 0 M (s8ExpInvP0 μ) A) (s8ExpInvP0 (-μ)) d q.1 q.2 =
        f1ZProd m 0 (f1ZProd 0 m (s8ExpInvP0 μ) A) (s8ExpInvP0 (-μ)) d q.1 q.2 := by
      intro m U hU hqU hmM hAm
      have hP0_fil : f1InFiltration 0 U (s8ExpInvP0 μ) := fun e he _ _ => by unfold s8ExpInvP0; rw [ite_eq_left he]
      have hPn_fil : f1InFiltration 0 U (s8ExpInvP0 (-μ)) := fun e he _ _ => by unfold s8ExpInvP0; rw [ite_eq_left he]
      have h1 : f1ZEqOn U (f1ZProd 0 M (s8ExpInvP0 μ) A) (f1ZProd 0 m (s8ExpInvP0 μ) A) :=
        hOrd U hU 0 0 m M le_rfl hmM (s8ExpInvP0 μ) A hP0_fil hAm
      have h2 : f1InFiltration m U (f1ZProd 0 m (s8ExpInvP0 μ) A) := fun e he _ _ => by
        unfold f1ZProd f1OfDrop; rw [ite_eq_right (by omega)]
      exact (hCongr U hU M 0 _ _ _ _ h1 (fun _ _ _ => rfl) d q hqU).trans
        (hOrd U hU m M 0 0 hmM le_rfl _ _ h2 hPn_fil d q hqU)
    exact (hstep hU1 hq1 (le_max_left _ _) hA1).symm.trans (hstep hU2 hq2 (le_max_right _ _) hA2)
  -- Linearity of `Ad(s8ExpInvP0 μ)` on analytic germs:
  have hAd_add : ∀ (μ : ℂ) {U : Set F1PhasePt}, IsOpen U → U ⊆ f1ConicSector →
      ∀ {m : ℤ} {A B : F1ZSym},
      (∀ d, d ≤ m → AnalyticOnNhd ℂ (f1ZPiece A d) U) →
      (∀ d, d ≤ m → AnalyticOnNhd ℂ (f1ZPiece B d) U) →
      ∀ d : ℤ, ∀ q ∈ U,
        f1ZProd m 0 (f1ZProd 0 m (s8ExpInvP0 μ) (A + B)) (s8ExpInvP0 (-μ)) d q.1 q.2 =
        f1ZProd m 0 (f1ZProd 0 m (s8ExpInvP0 μ) A) (s8ExpInvP0 (-μ)) d q.1 q.2 +
        f1ZProd m 0 (f1ZProd 0 m (s8ExpInvP0 μ) B) (s8ExpInvP0 (-μ)) d q.1 q.2 := by
    intro μ U hU hUs m A B hA hB d q hq
    have hP_f := s8ExpInvP0_formal μ
    have hPA_ana : ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece (f1ToDrop m (f1ZProd 0 m (s8ExpInvP0 μ) A)) r) U := by
      intro r
      have hEq : f1Piece (f1ToDrop m (f1ZProd 0 m (s8ExpInvP0 μ) A)) r =
          fun z => f1DropProd (f1ToDrop 0 (s8ExpInvP0 μ)) (f1ToDrop m A) r z.1 z.2 := by
        ext z; unfold f1Piece f1ToDrop f1ZProd f1OfDrop
        rw [ite_eq_left (by omega), show (0 + m - (m - (r : ℤ))).toNat = r by omega]
        rfl
      rw [hEq]; unfold f1DropProd f1MultiSum
      intro z hz
      refine Finset.analyticAt_fun_sum _ fun a _ => Finset.analyticAt_fun_sum _ fun b _ =>
        Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ => ?_
      exact (analyticAt_const.mul (s8IterP_analyticOnNhd _ ((hP_f.2.2.2 a).1.mono hUs) z hz)).mul
        (s8IterY_analyticOnNhd _ (hA (m - b) (by omega)) z hz)
    have hPB_ana : ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece (f1ToDrop m (f1ZProd 0 m (s8ExpInvP0 μ) B)) r) U := by
      intro r
      have hEq : f1Piece (f1ToDrop m (f1ZProd 0 m (s8ExpInvP0 μ) B)) r =
          fun z => f1DropProd (f1ToDrop 0 (s8ExpInvP0 μ)) (f1ToDrop m B) r z.1 z.2 := by
        ext z; unfold f1Piece f1ToDrop f1ZProd f1OfDrop
        rw [ite_eq_left (by omega), show (0 + m - (m - (r : ℤ))).toNat = r by omega]
        rfl
      rw [hEq]; unfold f1DropProd f1MultiSum
      intro z hz
      refine Finset.analyticAt_fun_sum _ fun a _ => Finset.analyticAt_fun_sum _ fun b _ =>
        Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ => ?_
      exact (analyticAt_const.mul (s8IterP_analyticOnNhd _ ((hP_f.2.2.2 a).1.mono hUs) z hz)).mul
        (s8IterY_analyticOnNhd _ (hB (m - b) (by omega)) z hz)
    have hPAB : f1ZEqOn U (f1ZProd 0 m (s8ExpInvP0 μ) (A + B))
        (f1ZAdd (f1ZProd 0 m (s8ExpInvP0 μ) A) (f1ZProd 0 m (s8ExpInvP0 μ) B)) := by
      have hAddR := hF1_7.2.2.2.2.2.2.1 0 m U hU (s8ExpInvP0 μ) A B
        (fun s => hA (m - s) (by omega)) (fun s => hB (m - s) (by omega))
      exact hAddR
    rw [hCongr U hU m 0 _ _ _ _ hPAB (fun _ _ _ => rfl) d q hq]
    exact hF1_7.2.2.2.2.2.1 m 0 U hU _ _ (s8ExpInvP0 (-μ)) hPA_ana hPB_ana d q hq
  have hAd_smul : ∀ (μ : ℂ) {U : Set F1PhasePt}, IsOpen U → U ⊆ f1ConicSector →
      ∀ {m : ℤ} (c : ℂ) {A : F1ZSym},
      (∀ d, d ≤ m → AnalyticOnNhd ℂ (f1ZPiece A d) U) →
      ∀ d : ℤ, ∀ q ∈ U,
        f1ZProd m 0 (f1ZProd 0 m (s8ExpInvP0 μ) (c • A)) (s8ExpInvP0 (-μ)) d q.1 q.2 =
        c * f1ZProd m 0 (f1ZProd 0 m (s8ExpInvP0 μ) A) (s8ExpInvP0 (-μ)) d q.1 q.2 := by
    intro μ U hU hUs m c A hA d q hq
    have hP_f := s8ExpInvP0_formal μ
    have hPA_ana : ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece (f1ToDrop m (f1ZProd 0 m (s8ExpInvP0 μ) A)) r) U := by
      intro r
      have hEq : f1Piece (f1ToDrop m (f1ZProd 0 m (s8ExpInvP0 μ) A)) r =
          fun z => f1DropProd (f1ToDrop 0 (s8ExpInvP0 μ)) (f1ToDrop m A) r z.1 z.2 := by
        ext z; unfold f1Piece f1ToDrop f1ZProd f1OfDrop
        rw [ite_eq_left (by omega), show (0 + m - (m - (r : ℤ))).toNat = r by omega]
        rfl
      rw [hEq]; unfold f1DropProd f1MultiSum
      intro z hz
      refine Finset.analyticAt_fun_sum _ fun a _ => Finset.analyticAt_fun_sum _ fun b _ =>
        Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ => ?_
      exact (analyticAt_const.mul (s8IterP_analyticOnNhd _ ((hP_f.2.2.2 a).1.mono hUs) z hz)).mul
        (s8IterY_analyticOnNhd _ (hA (m - b) (by omega)) z hz)
    have hPcA : f1ZEqOn U (f1ZProd 0 m (s8ExpInvP0 μ) (c • A)) (f1ZSmul c (f1ZProd 0 m (s8ExpInvP0 μ) A)) :=
      hF1_7.2.2.2.2.2.2.2.2.1 0 m U hU c (s8ExpInvP0 μ) A (fun s => hA (m - s) (by omega))
    rw [hCongr U hU m 0 _ _ _ _ hPcA (fun _ _ _ => rfl) d q hq]
    exact hF1_7.2.2.2.2.2.2.2.1 m 0 U hU c _ (s8ExpInvP0 (-μ)) hPA_ana d q hq
  -- Linear extension `L μ q hq : F1ZSym →ₗ[ℂ] (ℤ → ℂ)` via `Submodule.exists_isCompl`:
  have hex_ext : ∀ (μ : ℂ) (q : F1PhasePt), q ∈ f1ConicSector →
      ∃ L : F1ZSym →ₗ[ℂ] (ℤ → ℂ),
        ∀ (A : F1ZSym) (m : ℤ) (U : Set F1PhasePt),
          IsOpen U → q ∈ U → U ⊆ f1ConicSector →
          (∀ d, m < d → ∀ z ∈ U, A d z.1 z.2 = 0) →
          (∀ d, d ≤ m → AnalyticOnNhd ℂ (f1ZPiece A d) U) →
          ∀ d : ℤ, L A d = f1ZProd m 0 (f1ZProd 0 m (s8ExpInvP0 μ) A) (s8ExpInvP0 (-μ)) d q.1 q.2 := by
    intro μ q hq
    let L0 : W q hq →ₗ[ℂ] (ℤ → ℂ) :=
      { toFun := fun x d =>
          let m := Classical.choose x.2
          f1ZProd m 0 (f1ZProd 0 m (s8ExpInvP0 μ) x.1) (s8ExpInvP0 (-μ)) d q.1 q.2
        map_add' := by
          intro x y; ext d
          rcases Classical.choose_spec x.2 with ⟨Ux, hUx, hqx, hUxs, hAx1, hAx2⟩
          rcases Classical.choose_spec y.2 with ⟨Uy, hUy, hqy, hUys, hAy1, hAy2⟩
          rcases Classical.choose_spec (x + y).2 with ⟨Uxy, hUxy, hqxy, _, hAxy1, _⟩
          let mx := Classical.choose x.2; let my := Classical.choose y.2; let M := max mx my
          let U0 := Ux ∩ Uy
          have hU0 : IsOpen U0 := hUx.inter hUy
          have hq0 : q ∈ U0 := ⟨hqx, hqy⟩
          have hU0s : U0 ⊆ f1ConicSector := Set.inter_subset_left.trans hUxs
          have hAx_M1 : ∀ e, M < e → ∀ z ∈ U0, x.1 e z.1 z.2 = 0 := fun e he z hz =>
            hAx1 e (lt_of_le_of_lt (le_max_left _ _) he) z hz.1
          have hAy_M1 : ∀ e, M < e → ∀ z ∈ U0, y.1 e z.1 z.2 = 0 := fun e he z hz =>
            hAy1 e (lt_of_le_of_lt (le_max_right _ _) he) z hz.2
          have hAxy_M1 : ∀ e, M < e → ∀ z ∈ U0, (x.1 + y.1) e z.1 z.2 = 0 := fun e he z hz => by
            change x.1 e z.1 z.2 + y.1 e z.1 z.2 = 0; rw [hAx_M1 e he z hz, hAy_M1 e he z hz, add_zero]
          have hAx_M2 : ∀ e, e ≤ M → AnalyticOnNhd ℂ (f1ZPiece x.1 e) U0 := fun e _ => by
            by_cases h1 : e ≤ mx
            · exact (hAx2 e h1).mono Set.inter_subset_left
            · exact fun z hz => (show AnalyticAt ℂ (fun _ => (0 : ℂ)) z from analyticAt_const).congr
                (Filter.eventually_of_mem (hU0.mem_nhds hz) fun w hw => (hAx1 e (by omega) w hw.1).symm)
          have hAy_M2 : ∀ e, e ≤ M → AnalyticOnNhd ℂ (f1ZPiece y.1 e) U0 := fun e _ => by
            by_cases h2 : e ≤ my
            · exact (hAy2 e h2).mono Set.inter_subset_right
            · exact fun z hz => (show AnalyticAt ℂ (fun _ => (0 : ℂ)) z from analyticAt_const).congr
                (Filter.eventually_of_mem (hU0.mem_nhds hz) fun w hw => (hAy1 e (by omega) w hw.2).symm)
          calc
            f1ZProd (Classical.choose (x + y).2) 0
                (f1ZProd 0 (Classical.choose (x + y).2) (s8ExpInvP0 μ) (x.1 + y.1)) (s8ExpInvP0 (-μ)) d q.1 q.2
                = f1ZProd M 0 (f1ZProd 0 M (s8ExpInvP0 μ) (x.1 + y.1)) (s8ExpInvP0 (-μ)) d q.1 q.2 :=
                  hAd_indep μ hUxy hqxy hAxy1 hU0 hq0 hAxy_M1 d
            _ = f1ZProd M 0 (f1ZProd 0 M (s8ExpInvP0 μ) x.1) (s8ExpInvP0 (-μ)) d q.1 q.2 +
                f1ZProd M 0 (f1ZProd 0 M (s8ExpInvP0 μ) y.1) (s8ExpInvP0 (-μ)) d q.1 q.2 :=
                  hAd_add μ hU0 hU0s hAx_M2 hAy_M2 d q hq0
            _ = f1ZProd mx 0 (f1ZProd 0 mx (s8ExpInvP0 μ) x.1) (s8ExpInvP0 (-μ)) d q.1 q.2 +
                f1ZProd my 0 (f1ZProd 0 my (s8ExpInvP0 μ) y.1) (s8ExpInvP0 (-μ)) d q.1 q.2 := by
                  rw [hAd_indep μ hU0 hq0 hAx_M1 hUx hqx hAx1 d, hAd_indep μ hU0 hq0 hAy_M1 hUy hqy hAy1 d]
        map_smul' := by
          intro c x; ext d
          rcases Classical.choose_spec x.2 with ⟨Ux, hUx, hqx, hUxs, hAx1, hAx2⟩
          rcases Classical.choose_spec (c • x).2 with ⟨Ucx, hUcx, hqcx, _, hAcx1, _⟩
          let mx := Classical.choose x.2
          have hcx1 : ∀ e, mx < e → ∀ z ∈ Ux, (c • x.1) e z.1 z.2 = 0 := fun e he z hz => by
            change c * x.1 e z.1 z.2 = 0; rw [hAx1 e he z hz, mul_zero]
          change f1ZProd (Classical.choose (c • x).2) 0
              (f1ZProd 0 (Classical.choose (c • x).2) (s8ExpInvP0 μ) (c • x).1) (s8ExpInvP0 (-μ)) d q.1 q.2 =
            c * f1ZProd mx 0 (f1ZProd 0 mx (s8ExpInvP0 μ) x.1) (s8ExpInvP0 (-μ)) d q.1 q.2
          rw [hAd_indep μ hUcx hqcx hAcx1 hUx hqx hcx1 d]
          exact hAd_smul μ hUx hUxs c hAx2 d q hqx }
    obtain ⟨R, hR⟩ := Submodule.exists_isCompl (W q hq)
    let L : F1ZSym →ₗ[ℂ] (ℤ → ℂ) := L0.comp (Submodule.projectionOnto (W q hq) R hR)
    refine ⟨L, fun A m U hU hqU hUs hA1 hA2 d => ?_⟩
    have hmem : A ∈ W q hq := ⟨m, U, hU, hqU, hUs, hA1, hA2⟩
    have hproj : Submodule.projectionOnto (W q hq) R hR A = ⟨A, hmem⟩ :=
      Submodule.projectionOnto_apply_left hR ⟨A, hmem⟩
    change L0 (Submodule.projectionOnto (W q hq) R hR A) d = _
    rw [hproj]
    rcases Classical.choose_spec hmem with ⟨Uc, hUc, hqc, _, hAc1, _⟩
    exact hAd_indep μ hUc hqc hAc1 hU hqU hA1 d
  let ψ : ℂ → F1ZSym → F1ZSym := fun μ A d y p =>
    if h : (y, p) ∈ f1ConicSector then (Classical.choose (hex_ext μ (y, p) h)) A d else 0
  have hψ_eval : ∀ (μ : ℂ) {V : Set F1PhasePt}, V ⊆ f1ConicSector → IsOpen V → f1IsConic V →
      ∀ (m : ℤ) (A : F1ZSym), f1ZIsFormalAnalytic m V A →
      f1ZEqOn V (ψ μ A) (f1ZProd m 0 (f1ZProd 0 m (s8ExpInvP0 μ) A) (s8ExpInvP0 (-μ))) := by
    intro μ V hVs hV _ m A hA d q hq
    have hqsec : q ∈ f1ConicSector := hVs hq
    have hspec := Classical.choose_spec (hex_ext μ q hqsec)
    have hA_ana : ∀ e, e ≤ m → AnalyticOnNhd ℂ (f1ZPiece A e) V := fun e he => by
      set r : ℕ := (m - e).toNat
      have her : e = m - (r : ℤ) := by omega
      rw [her]; exact (hA.2.2.2 r).1
    change (if h : q ∈ f1ConicSector then (Classical.choose (hex_ext μ q h)) A d else 0) = _
    rw [dite_eq_left hqsec]
    exact hspec A m V hV hq hVs hA.2.2.1 hA_ana d
  -- Explicit formula for `f4CoordDiff ψ μ i` on `f1ConicSector`:
  let Δ0 (μ : ℂ) : F1ZSym := f1OfDrop (-2) (f1DropQ0 fun q => -μ / (q.2 0) ^ 2)
  have hDiff_explicit : ∀ (μ : ℂ) (i : Fin 3),
      f1ZEqOn f1ConicSector (f4CoordDiff ψ μ i) (if i = 0 then Δ0 μ else f1ZZero) := by
    intro μ i
    have hP_f := s8ExpInvP0_formal μ
    have hPn_f := s8ExpInvP0_formal (-μ)
    have hY_f := s8ZCoordY_formal i s8ConicSector_open s8ConicSector_conic
    have hΔ0_f : f1ZIsFormalAnalytic (-2) f1ConicSector (Δ0 μ) := by
      refine ⟨s8ConicSector_open, s8ConicSector_conic,
        fun d hd _ _ => by unfold Δ0 f1OfDrop; rw [ite_eq_right (by omega)], fun r => ?_⟩
      cases r with
      | zero =>
        have hEq : f1ZPiece (Δ0 μ) (-2 - (0 : ℕ)) = fun q => -μ / (q.2 0) ^ 2 := by
          ext q; simp [f1ZPiece, Δ0, f1OfDrop, f1DropQ0]
        rw [hEq]
        refine ⟨fun q hq => ?_, fun q hq c hc => ?_⟩
        · have hp0 : AnalyticAt ℂ (fun z : F1PhasePt => z.2 0) q :=
            ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).comp
              (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
          exact analyticAt_const.div (hp0.pow 2) (pow_ne_zero 2 hq)
        · simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
          have hpow : c ^ ((-2 : ℤ) - (0 : ℕ)) = (c ^ 2)⁻¹ := by
            rw [Nat.cast_zero, sub_zero, zpow_neg]; norm_cast
          rw [hpow]; field_simp [pow_ne_zero 2 hc]
      | succ r =>
        have hEq : f1ZPiece (Δ0 μ) (-2 - ((r + 1 : ℕ) : ℤ)) = fun _ => 0 := by
          ext q; unfold f1ZPiece Δ0 f1OfDrop f1DropQ0
          rw [ite_eq_left (by omega), ite_eq_right (by omega)]
        rw [hEq]; exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩
    have hΔi_f : f1ZIsFormalAnalytic (-2) f1ConicSector (if i = 0 then Δ0 μ else f1ZZero) := by
      split_ifs
      · exact hΔ0_f
      · exact s8Formal_zero (-2) s8ConicSector_open s8ConicSector_conic
    have hΔi_f0 : f1ZIsFormalAnalytic 0 f1ConicSector (if i = 0 then Δ0 μ else f1ZZero) := by
      refine ⟨s8ConicSector_open, s8ConicSector_conic, fun d hd q hq => hΔi_f.2.2.1 d (by omega) q hq, fun r => ?_⟩
      by_cases hr2 : r < 2
      · have h0 : Set.EqOn (f1ZPiece (if i = 0 then Δ0 μ else f1ZZero) (0 - (r : ℤ))) (fun _ => 0) f1ConicSector :=
          fun z hz => hΔi_f.2.2.1 (0 - (r : ℤ)) (by omega) z hz
        refine ⟨fun q hq => analyticAt_const.congr
            (Filter.eventually_of_mem (s8ConicSector_open.mem_nhds hq) fun z hz => (h0 hz).symm),
          fun q hq c hc => ?_⟩
        rw [h0 (s8ConicSector_conic q hq c hc), h0 hq, mul_zero]
      · have hEq : (0 : ℤ) - (r : ℤ) = (-2 : ℤ) - ((r - 2 : ℕ) : ℤ) := by omega
        rw [hEq]; exact hΔi_f.2.2.2 (r - 2)
    have hComm_eq : f1ZEqOn f1ConicSector (f1ZComm 0 0 (s8ExpInvP0 μ) (f1ZCoordY i))
        (f1ZProd (-2) 0 (if i = 0 then Δ0 μ else f1ZZero) (s8ExpInvP0 μ)) := by
      have hcomm_calc : ∀ (r : ℕ), ∀ q ∈ f1ConicSector,
          f1DP i (f1ZPiece (s8ExpInvP0 μ) (0 - (r : ℤ))) q =
            if i = 0 then
              if r = 0 then 0 else (-μ / (q.2 0) ^ 2) * s8ExpInvP0 μ (0 - ((r - 1 : ℕ) : ℤ)) q.1 q.2
            else 0 := by
        intro r q hq
        have hEq : f1ZPiece (s8ExpInvP0 μ) (0 - (r : ℤ)) =
            fun z => (μ ^ r / (r.factorial : ℂ)) * (z.2 0) ^ (-(r : ℤ)) := by
          ext z; unfold f1ZPiece s8ExpInvP0
          rw [ite_eq_right (by omega : ¬ (0 < (0 : ℤ) - (r : ℤ))),
            show (-((0 : ℤ) - (r : ℤ))).toNat = r by omega, zpow_neg, zpow_natCast]; ring
        rw [hEq]
        change fderiv ℂ (fun z : F1PhasePt => (μ ^ r / (r.factorial : ℂ)) * (z.2 0) ^ (-(r : ℤ))) q (0, Pi.single i 1) = _
        have hL : HasDerivAt (fun t : ℂ => q + t • s8DirP i) (s8DirP i) 0 := by
          let M' : ℂ →L[ℂ] F1PhasePt := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (s8DirP i)
          have hM := ((M'.hasFDerivAt (x := (0 : ℂ))).const_add q).hasDerivAt
          have h1 : (fun t : ℂ => q + M' t) = fun t => q + t • s8DirP i := funext fun t => by simp [M']
          have h2 : M' 1 = s8DirP i := by simp [M']
          rwa [h1, h2] at hM
        have hana : DifferentiableAt ℂ (fun z : F1PhasePt => (μ ^ r / (r.factorial : ℂ)) * (z.2 0) ^ (-(r : ℤ))) q := by
          rw [← hEq]; exact ((hP_f.2.2.2 r).1 q hq).differentiableAt
        have hq0 : q + (0 : ℂ) • s8DirP i = q := by simp
        have hc := (hq0.symm ▸ hana.hasFDerivAt).comp_hasDerivAt 0 hL
        rw [hq0] at hc
        change (fderiv ℂ (fun z : F1PhasePt => (μ ^ r / (r.factorial : ℂ)) * (z.2 0) ^ (-(r : ℤ))) q) (s8DirP i) = _
        rw [← hc.deriv]
        change deriv (fun t : ℂ => (μ ^ r / (r.factorial : ℂ)) * ((q + t • s8DirP i).2 0) ^ (-(r : ℤ))) 0 = _
        by_cases hi0 : i = 0
        · subst hi0; rw [ite_eq_left rfl]
          have hline : (fun t : ℂ => (μ ^ r / (r.factorial : ℂ)) * ((q + t • s8DirP 0).2 0) ^ (-(r : ℤ))) =
              fun t : ℂ => (μ ^ r / (r.factorial : ℂ)) * (q.2 0 + t) ^ (-(r : ℤ)) := by ext t; simp [s8DirP]
          rw [hline]
          have hd1 : HasDerivAt (fun t : ℂ => q.2 0 + t) 1 0 := by
            simpa using (hasDerivAt_id (0 : ℂ)).const_add (q.2 0)
          have hq0ne : q.2 0 + 0 ≠ 0 := by rw [add_zero]; exact hq
          have hd2 := (hasDerivAt_zpow (-(r : ℤ)) (q.2 0 + 0) (Or.inl hq0ne)).comp 0 hd1
          change deriv (fun y : ℂ => (μ ^ r / (r.factorial : ℂ)) * ((fun x : ℂ => x ^ (-(r : ℤ))) ∘ HAdd.hAdd (q.2 0)) y) 0 = _
          rw [(hd2.const_mul (μ ^ r / (r.factorial : ℂ))).deriv]
          cases r with
          | zero => simp
          | succ r =>
            rw [ite_eq_right (Nat.succ_ne_zero r), Nat.add_sub_cancel]
            unfold s8ExpInvP0
            rw [ite_eq_right (by omega : ¬ (0 < (0 : ℤ) - ((r : ℕ) : ℤ))),
              show (-((0 : ℤ) - ((r : ℕ) : ℤ))).toNat = r by omega]
            have hq2 : q.2 0 ≠ 0 := hq
            have hfr : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
            have hr1 : ((r : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
            have hz : (q.2 0) ^ (-((r + 1 : ℕ) : ℤ) - 1) = ((q.2 0) ^ (r + 2))⁻¹ := by
              rw [show -((r + 1 : ℕ) : ℤ) - 1 = -((r + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
            simp only [add_zero, mul_one, Nat.factorial_succ, hz]
            push_cast
            rw [pow_succ, pow_succ, pow_succ]
            field_simp [hq2, hfr, hr1]
        · rw [ite_eq_right hi0]
          have hline : (fun t : ℂ => (μ ^ r / (r.factorial : ℂ)) * ((q + t • s8DirP i).2 0) ^ (-(r : ℤ))) =
              fun _ => (μ ^ r / (r.factorial : ℂ)) * (q.2 0) ^ (-(r : ℤ)) := by
            ext t; simp [s8DirP, Pi.single_eq_of_ne (Ne.symm hi0)]
          rw [hline, deriv_const]
      intro d q hq
      by_cases hd0 : 0 ≤ d
      · have hL : f1ZComm 0 0 (s8ExpInvP0 μ) (f1ZCoordY i) d q.1 q.2 = 0 :=
          (hF1_5.2.2.1 f1ConicSector 0 0 (s8ExpInvP0 μ) (f1ZCoordY i)).1 d (by omega) q hq
        have hR : f1ZProd (-2) 0 (if i = 0 then Δ0 μ else f1ZZero) (s8ExpInvP0 μ) d q.1 q.2 = 0 := by
          unfold f1ZProd f1OfDrop; rw [ite_eq_right (by omega)]
        rw [hL, hR]
      · set r := (-d).toNat
        have hr1 : 1 ≤ r := by omega
        have hdr : d = -((r - 1 + 1 : ℕ) : ℤ) := by omega
        have hC : f1ZComm 0 0 (s8ExpInvP0 μ) (f1ZCoordY i) (-((r - 1 + 1 : ℕ) : ℤ)) q.1 q.2 =
            f1DP i (f1ZPiece (s8ExpInvP0 μ) (0 - ((r - 1 : ℕ) : ℤ))) q := by
          unfold f1ZComm f1ZSub f1ZProd f1OfDrop
          rw [ite_eq_left (by omega : -((r - 1 + 1 : ℕ) : ℤ) ≤ 0 + 0),
            ite_eq_left (by omega : -((r - 1 + 1 : ℕ) : ℤ) ≤ 0 + 0),
            show (0 + 0 - -((r - 1 + 1 : ℕ) : ℤ)).toNat = r - 1 + 1 by omega]
          set m := r - 1
          have h1 : f1DropProd (f1ToDrop 0 (f1ZCoordY i)) (f1ToDrop 0 (s8ExpInvP0 μ)) (m + 1) q.1 q.2 =
              q.1 i * s8ExpInvP0 μ (0 - ((m + 1 : ℕ) : ℤ)) q.1 q.2 := by
            unfold f1DropProd
            rw [Finset.sum_eq_single 0]
            · simp only [Nat.sub_zero]
              rw [Finset.sum_eq_single (m + 1)]
              · simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
              · intro s hs hne; unfold f1MultiSum
                refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
                dsimp only [Prod.mk.eta]
                set α : Fin 3 → ℕ := ![a0, a1, m + 1 - s - a0 - a1]
                have hlen : 1 ≤ α 0 + α 1 + α 2 := by
                  have := Finset.mem_range.mp hs; have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1
                  simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
                have hP0 : f1IterP α (f1Piece (f1ToDrop 0 (f1ZCoordY i)) 0) q = 0 := by
                  have hEq : f1Piece (f1ToDrop 0 (f1ZCoordY i)) 0 = fun z => z.1 i := by
                    ext z; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
                  rw [hEq]
                  have hdp0 : ∀ j : Fin 3, f1DP j (fun z => z.1 i) = fun _ => 0 := fun j => funext fun z => by
                    let L : F1PhasePt →L[ℂ] ℂ :=
                      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
                        (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
                    change fderiv ℂ (fun w => L w) z (0, Pi.single j 1) = 0; rw [L.fderiv]; rfl
                  have hst : ∀ (j : Fin 3) (n : ℕ), 1 ≤ n → (f1DP j)^[n] (fun z => z.1 i) = fun _ => 0 := by
                    intro j n hn; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
                    ext z; rw [Function.iterate_succ_apply, hdp0 j]
                    exact s8DirD_iter_zero (s8DirP j) k isOpen_univ z trivial
                  unfold f1IterP
                  by_cases h0 : 1 ≤ α 0
                  · rw [hst 0 (α 0) h0]
                    have hb : (f1DP 1)^[α 1] (fun _ => (0 : ℂ)) = fun _ => 0 :=
                      funext fun z => s8DirD_iter_zero (s8DirP 1) (α 1) isOpen_univ z trivial
                    rw [hb]; exact s8DirD_iter_zero (s8DirP 2) (α 2) isOpen_univ q trivial
                  · rw [show α 0 = 0 by omega, Function.iterate_zero_apply]
                    by_cases h1' : 1 ≤ α 1
                    · rw [hst 1 (α 1) h1']; exact s8DirD_iter_zero (s8DirP 2) (α 2) isOpen_univ q trivial
                    · rw [show α 1 = 0 by omega, Function.iterate_zero_apply, hst 2 (α 2) (by omega)]
                rw [hP0, mul_zero, zero_mul]
              · simp
            · intro k _ hk; refine Finset.sum_eq_zero fun s _ => ?_; unfold f1MultiSum
              refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
              dsimp only [Prod.mk.eta]
              have hEq : f1Piece (f1ToDrop 0 (f1ZCoordY i)) k = fun _ => 0 := by
                ext z; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, hk]
              rw [hEq, s8IterP_zero _ isOpen_univ q trivial, mul_zero, zero_mul]
            · simp
          have h2 : f1DropProd (f1ToDrop 0 (s8ExpInvP0 μ)) (f1ToDrop 0 (f1ZCoordY i)) (m + 1) q.1 q.2 =
              s8ExpInvP0 μ (0 - ((m + 1 : ℕ) : ℤ)) q.1 q.2 * q.1 i +
              f1DP i (f1ZPiece (s8ExpInvP0 μ) (0 - (m : ℤ))) q := by
            unfold f1DropProd
            have hinner_s : ∀ k ∈ Finset.range (m + 2),
                (∑ s ∈ Finset.range (m + 2 - k), f1MultiSum (m + 1 - k - s) fun α =>
                  ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop 0 (s8ExpInvP0 μ)) k) q *
                    f1IterY α (f1Piece (f1ToDrop 0 (f1ZCoordY i)) s) q) =
                f1MultiSum (m + 1 - k) fun α =>
                  ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop 0 (s8ExpInvP0 μ)) k) q *
                    f1IterY α (fun z => z.1 i) q := by
              intro k hk
              rw [Finset.sum_eq_single 0]
              · simp only [Nat.sub_zero]
                have hEq : f1Piece (f1ToDrop 0 (f1ZCoordY i)) 0 = fun z => z.1 i := by
                  ext z; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
                rw [hEq]
              · intro s _ hs
                have hEq : f1Piece (f1ToDrop 0 (f1ZCoordY i)) s = fun _ => 0 := by
                  ext z; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, hs]
                rw [hEq]; unfold f1MultiSum
                refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
                dsimp only
                rw [s8IterY_zero _ isOpen_univ q trivial, mul_zero]
              · intro hnot; exact absurd (Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)) hnot
            rw [Finset.sum_congr rfl hinner_s, Finset.sum_range_succ, Finset.sum_range_succ]
            have hlin : ∀ j : Fin 3, f1DY j (fun z => z.1 i) = fun _ => if j = i then 1 else 0 := fun j => funext fun z => by
              let L : F1PhasePt →L[ℂ] ℂ :=
                (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).comp
                  (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
              change fderiv ℂ (fun w => L w) z (Pi.single j 1, 0) = _
              rw [L.fderiv]; change Pi.single (M := fun _ : Fin 3 => ℂ) j (1 : ℂ) i = _
              by_cases hji : j = i; · subst hji; simp
              · simp [hji]
            have hYc : ∀ (j : Fin 3) (n : ℕ) (c : ℂ), 1 ≤ n → (f1DY j)^[n] (fun _ => c) = fun _ => 0 := by
              intro j n c hn; obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
              ext z; rw [Function.iterate_succ_apply]
              have hc : f1DY j (fun _ => c) = fun _ => 0 := funext fun w => s8DirD_const (s8DirY j) c w
              rw [hc]; exact s8DirD_iter_zero (s8DirY j) u isOpen_univ z trivial
            have hY0_ge2 : ∀ (α : Fin 3 → ℕ), 2 ≤ α 0 + α 1 + α 2 → f1IterY α (fun z => z.1 i) q = 0 := by
              intro α hge; unfold f1IterY
              by_cases h0 : 2 ≤ α 0
              · obtain ⟨u, hu⟩ : ∃ u, α 0 = u + 2 := ⟨α 0 - 2, by omega⟩
                rw [hu, Function.iterate_succ_apply, hlin 0, hYc 0 (u + 1) _ (by omega)]
                have h1' : (f1DY 1)^[α 1] (fun _ => (0 : ℂ)) = fun _ => 0 :=
                  funext fun z => s8DirD_iter_zero (s8DirY 1) (α 1) isOpen_univ z trivial
                rw [h1']; exact s8DirD_iter_zero (s8DirY 2) (α 2) isOpen_univ q trivial
              · by_cases h01 : α 0 = 1
                · rw [h01, Function.iterate_one, hlin 0]
                  by_cases h1' : 1 ≤ α 1
                  · rw [hYc 1 (α 1) _ h1']; exact s8DirD_iter_zero (s8DirY 2) (α 2) isOpen_univ q trivial
                  · rw [show α 1 = 0 by omega, Function.iterate_zero_apply, hYc 2 (α 2) _ (by omega)]
                · rw [show α 0 = 0 by omega, Function.iterate_zero_apply]
                  by_cases h1' : 2 ≤ α 1
                  · obtain ⟨u, hu⟩ : ∃ u, α 1 = u + 2 := ⟨α 1 - 2, by omega⟩
                    rw [hu, Function.iterate_succ_apply, hlin 1, hYc 1 (u + 1) _ (by omega)]
                    exact s8DirD_iter_zero (s8DirY 2) (α 2) isOpen_univ q trivial
                  · by_cases h11 : α 1 = 1
                    · rw [h11, Function.iterate_one, hlin 1, hYc 2 (α 2) _ (by omega)]
                    · rw [show α 1 = 0 by omega, Function.iterate_zero_apply]
                      obtain ⟨u, hu⟩ : ∃ u, α 2 = u + 2 := ⟨α 2 - 2, by omega⟩
                      rw [hu, Function.iterate_succ_apply, hlin 2, hYc 2 (u + 1) _ (by omega)]
            have hbelow : ∑ k ∈ Finset.range m, f1MultiSum (m + 1 - k) (fun α =>
                  ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop 0 (s8ExpInvP0 μ)) k) q *
                    f1IterY α (fun z => z.1 i) q) = 0 := by
              refine Finset.sum_eq_zero fun k hk => ?_
              have hkm : k < m := Finset.mem_range.mp hk; unfold f1MultiSum
              refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
              dsimp only
              have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1
              rw [hY0_ge2 ![a0, a1, m + 1 - k - a0 - a1] (by simp; omega), mul_zero]
            have hlast : f1MultiSum (m + 1 - (m + 1)) (fun α =>
                  ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop 0 (s8ExpInvP0 μ)) (m + 1)) q *
                    f1IterY α (fun z => z.1 i) q) = s8ExpInvP0 μ (0 - ((m + 1 : ℕ) : ℤ)) q.1 q.2 * q.1 i := by
              simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop]
            have hmid : f1MultiSum (m + 1 - m) (fun α =>
                  ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop 0 (s8ExpInvP0 μ)) m) q *
                    f1IterY α (fun z => z.1 i) q) = f1DP i (f1ZPiece (s8ExpInvP0 μ) (0 - (m : ℤ))) q := by
              rw [show m + 1 - m = 1 by omega]; unfold f1MultiSum
              have hsum3 : ∀ g : (Fin 3 → ℕ) → ℂ,
                  (∑ a0 ∈ Finset.range (1 + 1), ∑ a1 ∈ Finset.range (1 + 1 - a0), g ![a0, a1, 1 - a0 - a1]) =
                    g ![0, 0, 1] + g ![0, 1, 0] + g ![1, 0, 0] := fun g => by simp [Finset.sum_range_succ]
              dsimp only
              rw [hsum3 (fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop 0 (s8ExpInvP0 μ)) m) q *
                f1IterY α (fun z => z.1 i) q)]
              have hpc : f1Piece (f1ToDrop 0 (s8ExpInvP0 μ)) m = f1ZPiece (s8ExpInvP0 μ) (0 - (m : ℤ)) := rfl
              rw [hpc]
              simp only [f1MultiFact, f1IterP, f1IterY, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val, Nat.factorial_zero, Nat.factorial_one, mul_one, one_mul, Nat.cast_one,
                inv_one, Function.iterate_zero_apply, Function.iterate_one, hlin]
              fin_cases i <;> simp
            rw [hbelow, zero_add, hmid, hlast]; ring
          rw [h2, h1]; ring
        rw [hdr, hC, hcomm_calc (r - 1) q hq]
        by_cases hi0 : i = 0
        · subst hi0; rw [ite_eq_left rfl, ite_eq_left rfl]
          unfold f1ZProd f1OfDrop
          by_cases hr1' : r = 1
          · rw [hr1']; simp only [Nat.sub_self, ↓reduceIte]
            rw [ite_eq_right (by omega : ¬ ((-((0 + 1 : ℕ) : ℤ)) ≤ -2 + 0))]
          · rw [ite_eq_right (by omega : r - 1 ≠ 0),
              ite_eq_left (by omega : (-((r - 1 + 1 : ℕ) : ℤ)) ≤ -2 + 0),
              show (-2 + 0 - -((r - 1 + 1 : ℕ) : ℤ)).toNat = r - 2 by omega]
            unfold f1DropProd
            rw [Finset.sum_eq_single 0]
            · simp only [Nat.sub_zero]
              rw [Finset.sum_eq_single (r - 2)]
              · simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop, Δ0, f1OfDrop, f1DropQ0,
                  show r - 1 - 1 = r - 2 by omega]
              · intro s hs hne; unfold f1MultiSum
                refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
                dsimp only [Prod.mk.eta]
                set α : Fin 3 → ℕ := ![a0, a1, r - 2 - s - a0 - a1]
                have hlen : 1 ≤ α 0 + α 1 + α 2 := by
                  have := Finset.mem_range.mp hs; have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1
                  simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
                have hdy : ∀ j : Fin 3, f1DY j (f1Piece (f1ToDrop 0 (s8ExpInvP0 μ)) s) = fun _ => 0 := by
                  intro j; ext z
                  change fderiv ℂ (fun w : F1PhasePt => s8ExpInvP0 μ (0 - (s : ℤ)) w.1 w.2) z (Pi.single j 1, 0) = 0
                  by_cases hdiff : DifferentiableAt ℂ (fun w : F1PhasePt => s8ExpInvP0 μ (0 - (s : ℤ)) w.1 w.2) z
                  · have hL : HasDerivAt (fun t : ℂ => z + t • s8DirY j) (s8DirY j) 0 := by
                      let M' : ℂ →L[ℂ] F1PhasePt := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (s8DirY j)
                      have hM := ((M'.hasFDerivAt (x := (0 : ℂ))).const_add z).hasDerivAt
                      have h1 : (fun t : ℂ => z + M' t) = fun t => z + t • s8DirY j := funext fun t => by simp [M']
                      have h2 : M' 1 = s8DirY j := by simp [M']
                      rwa [h1, h2] at hM
                    have hz0 : z + (0 : ℂ) • s8DirY j = z := by simp
                    have hc := (hz0.symm ▸ hdiff.hasFDerivAt).comp_hasDerivAt 0 hL
                    rw [hz0] at hc
                    change HasDerivAt (fun t : ℂ => s8ExpInvP0 μ (0 - (s : ℤ)) (z + t • s8DirY j).1 (z + t • s8DirY j).2) _ 0 at hc
                    have hconst : (fun t : ℂ => s8ExpInvP0 μ (0 - (s : ℤ)) (z + t • s8DirY j).1 (z + t • s8DirY j).2) =
                        fun _ => s8ExpInvP0 μ (0 - (s : ℤ)) z.1 z.2 := by ext t; simp [s8DirY, s8ExpInvP0]
                    rw [hconst] at hc; exact hc.unique (hasDerivAt_const 0 _)
                  · rw [fderiv_zero_of_not_differentiableAt hdiff]; rfl
                have hst : ∀ (j : Fin 3) (n : ℕ), 1 ≤ n → (f1DY j)^[n] (f1Piece (f1ToDrop 0 (s8ExpInvP0 μ)) s) = fun _ => 0 := by
                  intro j n hn; obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
                  ext z; rw [Function.iterate_succ_apply, hdy j]; exact s8DirD_iter_zero (s8DirY j) u isOpen_univ z trivial
                have hY0 : f1IterY α (f1Piece (f1ToDrop 0 (s8ExpInvP0 μ)) s) q = 0 := by
                  unfold f1IterY
                  by_cases h0 : 1 ≤ α 0
                  · rw [hst 0 (α 0) h0]
                    have hb : (f1DY 1)^[α 1] (fun _ => (0 : ℂ)) = fun _ => 0 :=
                      funext fun z => s8DirD_iter_zero (s8DirY 1) (α 1) isOpen_univ z trivial
                    rw [hb]; exact s8DirD_iter_zero (s8DirY 2) (α 2) isOpen_univ q trivial
                  · rw [show α 0 = 0 by omega, Function.iterate_zero_apply]
                    by_cases h1' : 1 ≤ α 1
                    · rw [hst 1 (α 1) h1']; exact s8DirD_iter_zero (s8DirY 2) (α 2) isOpen_univ q trivial
                    · rw [show α 1 = 0 by omega, Function.iterate_zero_apply, hst 2 (α 2) (by omega)]
                rw [hY0, mul_zero]
              · simp
            · intro l' _ hl'; refine Finset.sum_eq_zero fun s _ => ?_; unfold f1MultiSum
              refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
              dsimp only [Prod.mk.eta]
              have hEq : f1Piece (f1ToDrop (-2) (Δ0 μ)) l' = fun _ => 0 := by
                ext z; simp [f1Piece, f1ToDrop, Δ0, f1OfDrop, f1DropQ0, hl']
              rw [hEq, s8IterP_zero _ isOpen_univ q trivial, mul_zero, zero_mul]
            · simp
        · rw [ite_eq_right hi0, ite_eq_right hi0]
          unfold f1ZProd f1OfDrop
          by_cases hd2 : (-((r - 1 + 1 : ℕ) : ℤ)) ≤ -2 + 0
          · rw [ite_eq_left hd2]; unfold f1DropProd; symm
            refine Finset.sum_eq_zero fun l' _ => Finset.sum_eq_zero fun s _ => ?_; unfold f1MultiSum
            refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
            dsimp only [Prod.mk.eta]
            have h0 : f1Piece (f1ToDrop (-2) f1ZZero) l' = fun _ => 0 := rfl
            rw [h0, s8IterP_zero _ isOpen_univ q trivial, mul_zero, zero_mul]
          · rw [ite_eq_right hd2]
    have hPPn : f1ZEqOn f1ConicSector (f1ZProd 0 0 (s8ExpInvP0 μ) (s8ExpInvP0 (-μ))) f1ZOne :=
      fun d q hq => (s8ExpInvP0_prod μ (-μ) d q hq).trans (by rw [add_neg_cancel]; exact s8ExpInvP0_zero_eq_one d q hq)
    have hPy_eq : f1ZEqOn f1ConicSector (f1ZProd 0 0 (s8ExpInvP0 μ) (f1ZCoordY i))
        (f1ZAdd (f1ZProd 0 0 (f1ZCoordY i) (s8ExpInvP0 μ))
          (f1ZProd 0 0 (if i = 0 then Δ0 μ else f1ZZero) (s8ExpInvP0 μ))) := by
      intro d q hq
      have hc := hComm_eq d q hq
      unfold f1ZComm f1ZSub at hc
      have hord' := hOrd f1ConicSector s8ConicSector_open (-2) 0 0 0 (by omega) le_rfl _ _
        hΔi_f.2.2.1 hP_f.2.2.1 d q hq
      unfold f1ZAdd; rw [hord']; linear_combination hc
    intro d q hq
    unfold f4CoordDiff f1ZSub
    rw [hψ_eval μ subset_rfl s8ConicSector_open s8ConicSector_conic 0 (f1ZCoordY i) hY_f d q hq]
    rw [hCongr f1ConicSector s8ConicSector_open 0 0 _ _ _ _ hPy_eq (fun _ _ _ => rfl) d q hq]
    have hYP_f := s8Formal_prod_formal hF1_full hY_f hP_f
    have hΔP_f := s8Formal_prod_formal hF1_full hΔi_f0 hP_f
    rw [hF1_7.2.2.2.2.2.1 0 0 f1ConicSector s8ConicSector_open
      (f1ZProd 0 0 (f1ZCoordY i) (s8ExpInvP0 μ))
      (f1ZProd 0 0 (if i = 0 then Δ0 μ else f1ZZero) (s8ExpInvP0 μ))
      (s8ExpInvP0 (-μ))
      (fun r => (hYP_f.2.2.2 r).1) (fun r => (hΔP_f.2.2.2 r).1) d q hq]
    unfold f1ZAdd
    have h3 : f1ZEqOn f1ConicSector
        (f1ZProd 0 0 (f1ZProd 0 0 (f1ZCoordY i) (s8ExpInvP0 μ)) (s8ExpInvP0 (-μ))) (f1ZCoordY i) :=
      fun e z hz =>
        ((s8Formal_prod_assoc hF1_full hY_f hP_f hPn_f e z hz).trans
        (hCongr f1ConicSector s8ConicSector_open 0 0 _ _ _ _ (fun _ _ _ => rfl) hPPn e z hz)).trans
        (s8Formal_prod_unitR hF1_full hY_f e z hz)
    have h4 : f1ZEqOn f1ConicSector
        (f1ZProd 0 0 (f1ZProd 0 0 (if i = 0 then Δ0 μ else f1ZZero) (s8ExpInvP0 μ)) (s8ExpInvP0 (-μ)))
        (if i = 0 then Δ0 μ else f1ZZero) :=
      fun e z hz =>
        ((s8Formal_prod_assoc hF1_full hΔi_f0 hP_f hPn_f e z hz).trans
        (hCongr f1ConicSector s8ConicSector_open 0 0 _ _ _ _ (fun _ _ _ => rfl) hPPn e z hz)).trans
        (s8Formal_prod_unitR hF1_full hΔi_f0 e z hz)
    rw [h3 d q hq, h4 d q hq]; ring
  refine ⟨ψ, ?_, ?_, ?_⟩
  · -- (1) `f1IsStructuredLocalAuto V (ψ μ)` for every open conic `V ⊆ f1ConicSector`:
    intro μ V hVs hV hVc
    have hPV := s8Formal_mono hVs hV hVc (s8ExpInvP0_formal μ)
    have hPnV := s8Formal_mono hVs hV hVc (s8ExpInvP0_formal (-μ))
    have hPPn_V : f1ZEqOn V (f1ZProd 0 0 (s8ExpInvP0 μ) (s8ExpInvP0 (-μ))) f1ZOne :=
      fun d q hq => (s8ExpInvP0_prod μ (-μ) d q (hVs hq)).trans
        (by rw [add_neg_cancel]; exact s8ExpInvP0_zero_eq_one d q (hVs hq))
    have hPnP_V : f1ZEqOn V (f1ZProd 0 0 (s8ExpInvP0 (-μ)) (s8ExpInvP0 μ)) f1ZOne :=
      fun d q hq => (s8ExpInvP0_prod (-μ) μ d q (hVs hq)).trans
        (by rw [neg_add_cancel]; exact s8ExpInvP0_zero_eq_one d q (hVs hq))
    have hPadj_V : f1ZEqOn V (f1ZAdjoint 0 (s8ExpInvP0 μ)) (s8ExpInvP0 (-μ)) :=
      fun d q hq => s8ExpInvP0_adjoint μ d q (hVs hq)
    have hPnadj_V : f1ZEqOn V (f1ZAdjoint 0 (s8ExpInvP0 (-μ))) (s8ExpInvP0 μ) := by
      intro d q hq; simpa using s8ExpInvP0_adjoint (-μ) d q (hVs hq)
    refine ⟨hV, hVc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Locality on V:
      intro A B hAB d q hq
      have hqsec : q ∈ f1ConicSector := hVs hq
      have hspec := Classical.choose_spec (hex_ext μ q hqsec)
      let L := Classical.choose (hex_ext μ q hqsec)
      have hdiff0 : L (A - B) d = 0 := by
        have h1 := hspec (A - B) 0 V hV hq hVs
          (fun e _ z hz => sub_eq_zero.mpr (hAB e z hz))
          (fun e _ => fun z hz => (show AnalyticAt ℂ (fun _ => (0 : ℂ)) z from analyticAt_const).congr
            (Filter.eventually_of_mem (hV.mem_nhds hz) fun w hw => (sub_eq_zero.mpr (hAB e w hw)).symm)) d
        rw [h1]
        have hz0 : f1ZEqOn V (A - B) f1ZZero := fun e' z' hz' => sub_eq_zero.mpr (hAB e' z' hz')
        have hz1 : f1ZEqOn V (f1ZProd 0 0 (s8ExpInvP0 μ) (A - B)) f1ZZero := fun e z hz => by
          rw [hCongr V hV 0 0 _ _ _ _ (fun _ _ _ => rfl) hz0 e z hz]
          have hsm : f1ZZero = f1ZSmul 0 f1ZZero := by ext a b c; simp [f1ZZero, f1ZSmul]
          rw [hsm, hF1_7.2.2.2.2.2.2.2.2.1 0 0 V hV 0 _ _ (fun _ => analyticOnNhd_const) e z hz]; simp [f1ZSmul]
        rw [hCongr V hV 0 0 _ _ _ _ hz1 (fun _ _ _ => rfl) d q hq]
        have hsm : f1ZZero = f1ZSmul 0 f1ZZero := by ext a b c; simp [f1ZZero, f1ZSmul]
        rw [hsm, hF1_7.2.2.2.2.2.2.2.1 0 0 V hV 0 _ _ (fun _ => analyticOnNhd_const) d q hq]; simp [f1ZSmul]
      change (if h : q ∈ f1ConicSector then L A d else 0) = if h : q ∈ f1ConicSector then L B d else 0
      rw [dite_eq_left hqsec, dite_eq_left hqsec]
      have hsub : L (A - B) d = L A d - L B d := by rw [map_sub]; rfl
      exact sub_eq_zero.mp (hsub.symm.trans hdiff0)
    · -- Unitality:
      intro d q hq
      rw [hψ_eval μ hVs hV hVc 0 f1ZOne (s8Formal_one hV hVc) d q hq,
        hCongr V hV 0 0 _ _ _ _ (s8Formal_prod_unitR hF1_full hPV) (fun _ _ _ => rfl) d q hq, hPPn_V d q hq]
    · -- Additivity:
      intro A B d q hq
      have hqsec : q ∈ f1ConicSector := hVs hq
      change (if h : q ∈ f1ConicSector then (Classical.choose (hex_ext μ q h)) (A + B) d else 0) =
        (if h : q ∈ f1ConicSector then (Classical.choose (hex_ext μ q h)) A d else 0) +
        (if h : q ∈ f1ConicSector then (Classical.choose (hex_ext μ q h)) B d else 0)
      rw [dite_eq_left hqsec, dite_eq_left hqsec, dite_eq_left hqsec, map_add]; rfl
    · -- Scalar multiplication:
      intro c A d q hq
      have hqsec : q ∈ f1ConicSector := hVs hq
      change (if h : q ∈ f1ConicSector then (Classical.choose (hex_ext μ q h)) (c • A) d else 0) =
        c * (if h : q ∈ f1ConicSector then (Classical.choose (hex_ext μ q h)) A d else 0)
      rw [dite_eq_left hqsec, dite_eq_left hqsec, map_smul]; rfl
    · -- Filtration + principal symbol:
      intro m A hA
      have hAd : f1ZIsFormalAnalytic m V (f1ZProd m 0 (f1ZProd 0 m (s8ExpInvP0 μ) A) (s8ExpInvP0 (-μ))) := by
        have := s8Formal_prod_formal hF1_full (s8Formal_prod_formal hF1_full hPV hA) hPnV
        simpa [zero_add, add_zero] using this
      refine ⟨s8Formal_congr hAd (fun e z hz => (hψ_eval μ hVs hV hVc m A hA e z hz).symm), fun q hq => ?_⟩
      change ψ μ A m q.1 q.2 = A m q.1 q.2
      rw [hψ_eval μ hVs hV hVc m A hA m q hq]
      have hp1 := s8ZProd_principal m 0 (f1ZProd 0 m (s8ExpInvP0 μ) A) (s8ExpInvP0 (-μ)) q
      have hp2 := s8ZProd_principal 0 m (s8ExpInvP0 μ) A q
      simp only [add_zero, zero_add] at hp1 hp2
      change f1Principal m (f1ZProd m 0 (f1ZProd 0 m (s8ExpInvP0 μ) A) (s8ExpInvP0 (-μ))) q = f1Principal m A q
      rw [hp1, hp2]
      have hP0 : f1Principal 0 (s8ExpInvP0 μ) q = 1 := by simp [f1Principal, s8ExpInvP0]
      have hPn0 : f1Principal 0 (s8ExpInvP0 (-μ)) q = 1 := by simp [f1Principal, s8ExpInvP0]
      rw [hP0, hPn0]; ring
    · -- Multiplicativity:
      intro m n A B hA hB d q hq
      have hAB := s8Formal_prod_formal hF1_full hA hB
      rw [hψ_eval μ hVs hV hVc (m + n) (f1ZProd m n A B) hAB d q hq,
        hCongr V hV m n _ _ _ _ (hψ_eval μ hVs hV hVc m A hA) (hψ_eval μ hVs hV hVc n B hB) d q hq]
      exact s8Conj_mul hF1_full hPV hPnV hA hB hPnP_V d q hq
    · -- Adjoint preservation:
      intro m A hA d q hq
      have hAa := s8Formal_adj_formal hF1_full hA
      rw [hψ_eval μ hVs hV hVc m (f1ZAdjoint m A) hAa d q hq,
        hAdjCongr V hV hVc m _ _ (hψ_eval μ hVs hV hVc m A hA) d q hq]
      exact s8Conj_adj hF1_full hPV hPnV hA hPadj_V hPnadj_V d q hq
  · -- (2) `∀ i : Fin 3, f4FamilyIsAnalytic 0 Set.univ f1ConicSector (fun μ => f4CoordDiff ψ μ i)`:
    intro i
    refine ⟨⟨isOpen_univ, s8ConicSector_open, s8ConicSector_conic, ?_, ?_⟩, ?_⟩
    · intro μ _ d hd q hq
      dsimp only
      rw [hDiff_explicit μ i d q hq]
      split_ifs
      · unfold Δ0 f1OfDrop; rw [ite_eq_right (by omega)]
      · rfl
    · intro r
      by_cases hi0 : i = 0
      · subst hi0
        by_cases hr2 : r = 2
        · subst hr2
          have hEq : Set.EqOn (fun x : ℂ × F1PhasePt => f4CoordDiff ψ x.1 0 (0 - (2 : ℕ)) x.2.1 x.2.2)
              (fun x : ℂ × F1PhasePt => -x.1 / (x.2.2 0) ^ 2) (Set.univ ×ˢ f1ConicSector) := fun x hx => by
            have h1 := hDiff_explicit x.1 0 (0 - (2 : ℕ)) x.2 hx.2
            simp [Δ0, f1OfDrop, f1DropQ0] at h1; exact h1
          refine ⟨fun x hx => ?_, fun μ _ q hq c hc => ?_⟩
          · have hana : AnalyticAt ℂ (fun x : ℂ × F1PhasePt => -x.1 / (x.2.2 0) ^ 2) x := by
              have hfst : AnalyticAt ℂ (fun x : ℂ × F1PhasePt => x.1) x :=
                (ContinuousLinearMap.fst ℂ ℂ F1PhasePt).analyticAt x
              have hp0 : AnalyticAt ℂ (fun x : ℂ × F1PhasePt => x.2.2 0) x :=
                (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).comp
                  (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).comp
                  (ContinuousLinearMap.snd ℂ ℂ F1PhasePt)).analyticAt x
              exact hfst.neg.div (hp0.pow 2) (pow_ne_zero 2 hx.2)
            exact hana.congr (Filter.eventually_of_mem ((isOpen_univ.prod s8ConicSector_open).mem_nhds hx)
              fun z hz => (hEq hz).symm)
          · have h1 := hEq (x := (μ, (q.1, c • q.2))) ⟨trivial, s8ConicSector_conic q hq c hc⟩
            have h2 := hEq (x := (μ, q)) ⟨trivial, hq⟩
            dsimp only at h1 h2
            change f4CoordDiff ψ μ 0 (0 - (2 : ℕ)) q.1 (c • q.2) =
              c ^ ((0 : ℤ) - (2 : ℕ)) * f4CoordDiff ψ μ 0 (0 - (2 : ℕ)) q.1 q.2
            rw [h1, h2]
            simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
            have hpow : c ^ ((0 : ℤ) - (2 : ℕ)) = (c ^ 2)⁻¹ := by
              rw [zero_sub, zpow_neg]; norm_cast
            rw [hpow]; field_simp [pow_ne_zero 2 hc]
        · have hEq : Set.EqOn (fun x : ℂ × F1PhasePt => f4CoordDiff ψ x.1 0 (0 - (r : ℕ)) x.2.1 x.2.2)
              (fun _ => 0) (Set.univ ×ˢ f1ConicSector) := fun x hx => by
            dsimp only
            rw [hDiff_explicit x.1 0 (0 - (r : ℕ)) x.2 hx.2, ite_eq_left rfl]
            unfold Δ0 f1OfDrop f1DropQ0
            by_cases hle : (0 : ℤ) - (r : ℕ) ≤ -2
            · rw [ite_eq_left hle, ite_eq_right (by omega : (-2 - ((0 : ℤ) - (r : ℕ))).toNat ≠ 0)]
            · rw [ite_eq_right hle]
          refine ⟨fun x hx => analyticAt_const.congr
              (Filter.eventually_of_mem ((isOpen_univ.prod s8ConicSector_open).mem_nhds hx) fun z hz => (hEq hz).symm),
            fun μ _ q hq c hc => ?_⟩
          have h1 := hEq (x := (μ, (q.1, c • q.2))) ⟨trivial, s8ConicSector_conic q hq c hc⟩
          have h2 := hEq (x := (μ, q)) ⟨trivial, hq⟩
          dsimp only at h1 h2
          change f4CoordDiff ψ μ 0 (0 - (r : ℕ)) q.1 (c • q.2) =
            c ^ ((0 : ℤ) - (r : ℕ)) * f4CoordDiff ψ μ 0 (0 - (r : ℕ)) q.1 q.2
          rw [h1, h2, mul_zero]
      · have hEq : Set.EqOn (fun x : ℂ × F1PhasePt => f4CoordDiff ψ x.1 i (0 - (r : ℕ)) x.2.1 x.2.2)
            (fun _ => 0) (Set.univ ×ˢ f1ConicSector) := fun x hx => by
          dsimp only
          rw [hDiff_explicit x.1 i (0 - (r : ℕ)) x.2 hx.2, ite_eq_right hi0]; rfl
        refine ⟨fun x hx => analyticAt_const.congr
            (Filter.eventually_of_mem ((isOpen_univ.prod s8ConicSector_open).mem_nhds hx) fun z hz => (hEq hz).symm),
          fun μ _ q hq c hc => ?_⟩
        have h1 := hEq (x := (μ, (q.1, c • q.2))) ⟨trivial, s8ConicSector_conic q hq c hc⟩
        have h2 := hEq (x := (μ, q)) ⟨trivial, hq⟩
        dsimp only at h1 h2
        change f4CoordDiff ψ μ i (0 - (r : ℕ)) q.1 (c • q.2) =
          c ^ ((0 : ℤ) - (r : ℕ)) * f4CoordDiff ψ μ i (0 - (r : ℕ)) q.1 q.2
        rw [h1, h2, mul_zero]
    · -- Uniform Gevrey-1 on compact `S × K`:
      intro S K hS _ hK hKU
      by_cases hne : (S ×ˢ K).Nonempty
      · have hcont : ContinuousOn (fun x : ℂ × F1PhasePt => ‖-x.1 / (x.2.2 0) ^ 2‖) (S ×ˢ K) :=
          (continuousOn_fst.neg.div
            ((((continuous_apply 0).comp continuous_snd).comp continuous_snd).continuousOn.pow 2)
            fun x hx => pow_ne_zero 2 (hKU hx.2)).norm
        obtain ⟨x0, _, hx0max⟩ := (hS.prod hK).exists_isMaxOn hne hcont
        refine ⟨‖-x0.1 / (x0.2.2 0) ^ 2‖, 1, norm_nonneg _, one_pos,
          fun μ hμ => ⟨norm_nonneg _, one_pos, fun r q hq => ?_⟩⟩
        unfold f1ToDrop
        dsimp only
        rw [hDiff_explicit μ i (0 - (r : ℕ)) q (hKU hq)]
        by_cases hi0 : i = 0
        · subst hi0; rw [ite_eq_left rfl]
          by_cases hr2 : r = 2
          · subst hr2
            have hval : Δ0 μ (0 - (2 : ℕ)) q.1 q.2 = -μ / (q.2 0) ^ 2 := by simp [Δ0, f1OfDrop, f1DropQ0]
            rw [hval]
            have hle : ‖-μ / (q.2 0) ^ 2‖ ≤ ‖-x0.1 / (x0.2.2 0) ^ 2‖ := hx0max (Set.mk_mem_prod hμ hq)
            have h1 : (1 : ℝ) ≤ ((2 : ℕ).factorial : ℝ) := by norm_num
            calc
              ‖-μ / (q.2 0) ^ 2‖ ≤ ‖-x0.1 / (x0.2.2 0) ^ 2‖ := hle
              _ ≤ ‖-x0.1 / (x0.2.2 0) ^ 2‖ * 1 ^ 2 * ((2 : ℕ).factorial : ℝ) := by
                rw [one_pow, mul_one]; exact le_mul_of_one_le_right (norm_nonneg _) h1
          · have hval : Δ0 μ (0 - (r : ℕ)) q.1 q.2 = 0 := by
              unfold Δ0 f1OfDrop f1DropQ0
              by_cases hle : (0 : ℤ) - (r : ℕ) ≤ -2
              · rw [ite_eq_left hle, ite_eq_right (by omega : (-2 - ((0 : ℤ) - (r : ℕ))).toNat ≠ 0)]
              · rw [ite_eq_right hle]
            rw [hval, norm_zero]; positivity
        · rw [ite_eq_right hi0]; unfold f1ZZero; rw [norm_zero]; positivity
      · refine ⟨0, 1, le_rfl, one_pos, fun μ hμ => ⟨le_rfl, one_pos, fun _ q hq => ?_⟩⟩
        exact absurd ⟨(μ, q), hμ, hq⟩ hne
  · -- (3) Nontriviality at `q0 := (0, ![1, 0, 0]) ∈ f1ConicSector`:
    let q0 : F1PhasePt := (0, ![1, 0, 0])
    have hq0 : q0 ∈ f1ConicSector := by simp [f1ConicSector, q0]
    refine ⟨q0, hq0, ?_, ?_⟩
    · rw [hDiff_explicit 1 0 (-2) q0 hq0]
      simp [Δ0, f1OfDrop, f1DropQ0, q0]
    · -- Compute `f1EulerInnerUnit (f4CoordDiff ψ 1) (-1) q0.1 q0.2 = 1 ≠ 0` directly from `f1EulerPrefix`:
      have h1 : f1EulerInnerUnit (f4CoordDiff ψ 1) (-1) q0.1 q0.2 =
          -(∑ i : Fin 3, q0.2 i * f4CoordDiff ψ 1 i (-2) q0.1 q0.2) := by
        unfold f1EulerInnerUnit f1OfDrop f1EulerInnerDrop
        rw [ite_eq_left (by omega : (-1 : ℤ) ≤ 0), show (0 - (-1 : ℤ)).toNat = 1 by omega]
        conv_lhs => unfold f1EulerPrefix
        dsimp only
        simp only [Nat.not_le.mpr (Nat.zero_lt_one), ↓reduceIte, Nat.cast_zero, zero_add, inv_one, neg_one_mul]
        apply congrArg Neg.neg
        refine Finset.sum_congr rfl fun i _ => ?_
        apply congrArg (fun w : ℂ => q0.2 i * w)
        simp [f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop, f1EulerPrefix, f1DropOne]
      rw [h1]
      have hsum : ∑ i : Fin 3, q0.2 i * f4CoordDiff ψ 1 i (-2) q0.1 q0.2 = -1 := by
        rw [Fin.sum_univ_three]
        rw [hDiff_explicit 1 0 (-2) q0 hq0, hDiff_explicit 1 1 (-2) q0 hq0, hDiff_explicit 1 2 (-2) q0 hq0]
        simp [Δ0, f1OfDrop, f1DropQ0, f1ZZero, q0]
      rw [hsum]; norm_num

/-! ### Part 8: Clause (4), Clause (5b), and Final Theorem `S_f_8_relative_normalized_inner_v1_v1` -/

private theorem s8Clause4 (hF1 : T_f_1_local_model_v1) (hF3 : T_f_3_fixed_quantization_and_sky_points_v1)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Ω_μ : Set E) (U : Set F1PhasePt) (ψ : E → F1ZSym → F1ZSym)
    (hΩ : IsOpen Ω_μ) (hU : IsOpen U) (hUc : f1IsConic U) (hUs : U ⊆ f1ConicSector)
    (hψ : ∀ μ ∈ Ω_μ, ∀ V : Set F1PhasePt, V ⊆ U → IsOpen V → f1IsConic V →
      f1IsStructuredLocalAuto V (ψ μ))
    (hΔ : ∀ i : Fin 3, f4FamilyIsAnalytic 0 Ω_μ U (fun μ => f4CoordDiff ψ μ i)) :
    let P : E → F1ZSym := fun μ => f1EulerInnerUnit (f4CoordDiff ψ μ)
    f4FamilyIsAnalytic 0 Ω_μ U P ∧
    f4FamilyIsAnalytic 0 Ω_μ U (fun μ => f1ZAdjoint 0 (P μ)) ∧
    (∀ μ ∈ Ω_μ,
      f1FirstUnitClass U (P μ) ∧
      f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 (P μ)) (P μ)) f1ZOne ∧
      f1ZEqOn U (f1ZProd 0 0 (P μ) (f1ZAdjoint 0 (P μ))) f1ZOne ∧
      f1ZEqOn U (f1ZAdjoint 0 (P μ)) (f1NormUnitInv (P μ)) ∧
      (∀ m : ℤ, ∀ A : F1ZSym, f1ZIsFormalAnalytic m U A →
        f1ZEqOn U (ψ μ A) (f1ZProd m 0 (f1ZProd 0 m (P μ) A) (f1ZAdjoint 0 (P μ)))) ∧
      (∀ P' : F1ZSym, f1ZIsFormalAnalytic 0 U P' → f1FirstUnitClass U P' →
        (∀ i : Fin 3,
          f1ZEqOn U (ψ μ (f1ZCoordY i))
            (f1ZProd 0 0 (f1ZProd 0 0 P' (f1ZCoordY i)) (f1NormUnitInv P'))) →
        f1ZEqOn U P' (P μ))) ∧
    (∀ (Ω' : Set E) (V : Set F1PhasePt) (ψ' : E → F1ZSym → F1ZSym),
      Ω' ⊆ Ω_μ → IsOpen V → V ⊆ U →
      (∀ μ ∈ Ω', ∀ i : Fin 3, f1ZEqOn V (ψ' μ (f1ZCoordY i)) (ψ μ (f1ZCoordY i))) →
      ∀ μ ∈ Ω', f1ZEqOn V (f1EulerInnerUnit (f4CoordDiff ψ' μ)) (P μ)) ∧
    (∀ (N : ℕ) (a0 : ℂ) (r_a : ℝ) (γ : ℂ → E),
      0 < r_a → AnalyticOnNhd ℂ γ (Metric.ball a0 r_a) →
      (∀ a ∈ Metric.ball a0 r_a, γ a ∈ Ω_μ) →
      f1JetEqOn N U
        (f4ParamJet N a0 (fun a => P (γ a)))
        (f4JetEulerInnerUnit N (fun i => f4ParamJet N a0 (fun a => f4CoordDiff ψ (γ a) i)))) := by
  intro P
  rcases hF1 with ⟨hF1_1a, hF1_1b, hF1_2, hF1_3a, hF1_3b, hF1_4a, hF1_4b, hF1_4c, hF1_4d, hF1_5, hF1_6, hF1_7⟩
  have hF1_full : T_f_1_local_model_v1 :=
    ⟨hF1_1a, hF1_1b, hF1_2, hF1_3a, hF1_3b, hF1_4a, hF1_4b, hF1_4c, hF1_4d, hF1_5, hF1_6, hF1_7⟩
  -- Step 1: `f4CoordDiff ψ μ i` has order ≤ -2 formally & jointly on `Ω_μ × U`.
  have hΔ_formal : ∀ i : Fin 3, f4FamilyIsFormalAnalytic (-2) Ω_μ U (fun μ => f4CoordDiff ψ μ i) := by
    intro i
    refine ⟨hΩ, hU, hUc, fun μ hμ => (s8Clause1 hF1_full U (ψ μ) (hψ μ hμ U subset_rfl hU hUc) i).1.2.2.1, fun r => ?_⟩
    have hEq : (-2 : ℤ) - (r : ℤ) = (0 : ℤ) - ((r + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [hEq]
    exact (hΔ i).1.2.2.2.2 (r + 2)
  have hP_formal : f4FamilyIsFormalAnalytic 0 Ω_μ U P :=
    s8EulerInner_joint_formal hΩ hU hUc hΔ_formal
  -- Step 2: Uniform Gevrey-1 bounds for `P` on all compact `S × K ⊆ Ω_μ × U`.
  have hP_ana : f4FamilyIsAnalytic 0 Ω_μ U P := by
    refine ⟨hP_formal, fun S K hS hSΩ hK hKU => ?_⟩
    obtain ⟨ρ, K', hρ, hK', hK'U, hthick⟩ := s8Compact_polydisc_buffer hU hK hKU
    set δ : ℝ := ρ / 2
    set rP : ℝ := ρ / 2
    have hδ : 0 < δ := half_pos hρ
    have hrP : 0 < rP := half_pos hρ
    have hsubK' : f4Thicken (f4Thicken K δ 0) 0 rP ⊆ K' := by
      intro z ⟨w, ⟨q, hqK, hw1, hw2⟩, hz1, hz2⟩
      apply hthick
      refine ⟨q, hqK, ?_, ?_⟩
      · rw [Metric.mem_closedBall] at hw1 hz1 ⊢
        dsimp only [δ, rP] at hw1 hz1 ⊢
        exact (dist_triangle z.1 w.1 q.1).trans (by linarith)
      · rw [Metric.mem_closedBall] at hw2 hz2 ⊢
        dsimp only [δ, rP] at hw2 hz2 ⊢
        exact (dist_triangle z.2 w.2 q.2).trans (by linarith)
    have hsub1 : f4Thicken K δ 0 ⊆ K' := fun z ⟨q, hqK, hz1, hz2⟩ =>
      hthick ⟨q, hqK,
        Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hz1).trans (by dsimp only [δ]; linarith)),
        Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hz2).trans (by linarith))⟩
    obtain ⟨M0, A0, hM0, hA0, hG0⟩ := (hΔ 0).2 S K' hS hSΩ hK' hK'U
    obtain ⟨M1, A1, hM1, hA1, hG1⟩ := (hΔ 1).2 S K' hS hSΩ hK' hK'U
    obtain ⟨M2, A2, hM2, hA2, hG2⟩ := (hΔ 2).2 S K' hS hSΩ hK' hK'U
    let M : ℝ := max M0 (max M1 M2)
    let A : ℝ := max A0 (max A1 A2)
    have hMnn : 0 ≤ M := le_trans hM0 (le_max_left _ _)
    have hApos : 0 < A := lt_of_lt_of_le hA0 (le_max_left _ _)
    have hRp_ex : ∃ R_p : ℝ, 0 ≤ R_p ∧ ∀ z ∈ K', ∀ i : Fin 3, ‖z.2 i‖ ≤ R_p := by
      by_cases hne : K'.Nonempty
      · obtain ⟨z0, _, hz0max⟩ := hK'.exists_isMaxOn hne continuous_norm.continuousOn
        refine ⟨‖z0‖, norm_nonneg _, fun z hz i => ?_⟩
        exact (norm_le_pi_norm z.2 i).trans ((le_max_right ‖z.1‖ ‖z.2‖).trans (hz0max hz))
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨0, le_rfl, fun _ hz => by simp [hne] at hz⟩
    obtain ⟨R_p, hRp_nn, hRp_bd⟩ := hRp_ex
    have hΔ_bd : ∀ μ ∈ S, ∀ i : Fin 3, ∀ l' : ℕ, ∀ z ∈ f4Thicken (f4Thicken K δ 0) 0 rP,
        ‖f4CoordDiff ψ μ i (-((l' + 2 : ℕ) : ℤ)) z.1 z.2‖ ≤ M * A ^ (l' + 2) * ((l' + 2).factorial : ℝ) := by
      intro μ hμ i l' z hz
      have hz' : z ∈ K' := hsubK' hz
      have hdeg : (-((l' + 2 : ℕ) : ℤ)) = (0 : ℤ) - ((l' + 2 : ℕ) : ℤ) := by omega
      rw [hdeg]
      fin_cases i
      · exact ((hG0 μ hμ).2.2 (l' + 2) z hz').trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hA0.le (le_max_left _ _) _) (pow_nonneg hA0.le _) hMnn)
            (Nat.cast_nonneg _))
      · exact ((hG1 μ hμ).2.2 (l' + 2) z hz').trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
              (pow_le_pow_left₀ hA1.le ((le_max_left _ _).trans (le_max_right _ _)) _) (pow_nonneg hA1.le _) hMnn)
            (Nat.cast_nonneg _))
      · exact ((hG2 μ hμ).2.2 (l' + 2) z hz').trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
              (pow_le_pow_left₀ hA2.le ((le_max_right _ _).trans (le_max_right _ _)) _) (pow_nonneg hA2.le _) hMnn)
            (Nat.cast_nonneg _))
    have hΔ_ana_pt : ∀ μ ∈ S, ∀ i : Fin 3, ∀ l' : ℕ,
        AnalyticOnNhd ℂ (f1ZPiece (f4CoordDiff ψ μ i) (-((l' + 2 : ℕ) : ℤ))) U := by
      intro μ hμ i l' q hq
      have hdeg : (-((l' + 2 : ℕ) : ℤ)) = (-2 : ℤ) - (l' : ℤ) := by push_cast; ring
      rw [hdeg]
      have hjoint := (hΔ_formal i).2.2.2.2 l' |>.1 (μ, q) ⟨hSΩ hμ, hq⟩
      have hsec : AnalyticAt ℂ (fun z : F1PhasePt => (μ, z)) q :=
        analyticAt_const.prod analyticAt_id
      exact hjoint.comp hsec
    have hbd3 := s8Clause3a E S U K (fun μ => f4CoordDiff ψ μ) δ rP M A R_p hU hδ hrP hMnn hApos hRp_nn
      (hsubK'.trans hK'U) hΔ_ana_pt hΔ_bd (fun z hz i => hRp_bd z (hsub1 hz) i)
    let M_1 : ℝ := 3 * M * R_p
    let C_c : ℝ := 3 / rP
    let D : ℝ := max 1 (max A (Real.exp 1 * C_c / δ))
    have hD1 : 1 ≤ D := le_max_left _ _
    have hM1nn : 0 ≤ M_1 := by positivity
    refine ⟨1, 4 * D * (1 + 4 * M_1 * D), zero_le_one, by positivity,
      fun μ hμ => ⟨zero_le_one, by positivity, fun r q hq => ?_⟩⟩
    have heq : f1ToDrop 0 (P μ) r q.1 q.2 = f1EulerInnerDrop (f4CoordDiff ψ μ) r q.1 q.2 := by
      unfold f1ToDrop P f1EulerInnerUnit f1OfDrop
      rw [ite_eq_left (by omega), show (0 - (0 - (r : ℤ))).toNat = r by omega]
    dsimp only
    rw [heq]
    have hle := hbd3 μ hμ q hq r
    unfold f4RelInnerBound at hle
    linarith [show 1 * (4 * D * (1 + 4 * M_1 * D)) ^ r * (r.factorial : ℝ) =
      (r.factorial : ℝ) * (4 * D * (1 + 4 * M_1 * D)) ^ r by ring]
  -- Step 3: Joint holomorphy & uniform Gevrey-1 for `f1ZAdjoint 0 (P μ)`.
  have hPadj_ana : f4FamilyIsAnalytic 0 Ω_μ U (fun μ => f1ZAdjoint 0 (P μ)) := by
    have hPadj_formal : f4FamilyIsFormalAnalytic 0 Ω_μ U (fun μ => f1ZAdjoint 0 (P μ)) := by
      refine ⟨hΩ, hU, hUc, fun μ _ d hd _ _ => by unfold f1ZAdjoint f1OfDrop; dsimp only; rw [ite_eq_right (by omega)], fun r => ?_⟩
      refine ⟨?_, fun μ hμ => ?_⟩
      · have hEq : (fun x : E × F1PhasePt => f1ZAdjoint 0 (P x.1) (0 - (r : ℤ)) x.2.1 x.2.2) =
            fun x => f1DropAdjoint (f1ToDrop 0 (P x.1)) r x.2.1 x.2.2 := by
          ext x; unfold f1ZAdjoint f1OfDrop
          rw [ite_eq_left (by omega), show (0 - (0 - (r : ℤ))).toNat = r by omega]
        rw [hEq]; unfold f1DropAdjoint f1MultiSum
        intro x hx
        refine Finset.analyticAt_fun_sum _ fun s _ =>
          Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ => ?_
        have hneg_ana : AnalyticOnNhd ℂ (fun w : E × F1PhasePt =>
            f1NegMom (f1Piece (f1ToDrop 0 (P w.1)) s) w.2) (Ω_μ ×ˢ U) := by
          intro w hw
          let Lneg : E × F1PhasePt →L[ℂ] E × F1PhasePt :=
            ContinuousLinearMap.prodMap (ContinuousLinearMap.id ℂ E)
              (ContinuousLinearMap.prodMap (ContinuousLinearMap.id ℂ F1Coord) (-ContinuousLinearMap.id ℂ F1Coord))
          have hLw : Lneg w = (w.1, (w.2.1, -w.2.2)) := rfl
          have hP_s := (hP_formal.2.2.2.2 s).1 (Lneg w)
            (by rw [hLw]; exact ⟨hw.1, by have := hUc w.2 hw.2 (-1) (by norm_num); simpa using this⟩)
          exact (show AnalyticAt ℂ ((fun y : E × F1PhasePt => P y.1 (0 - (s : ℤ)) y.2.1 y.2.2) ∘ Lneg) w from
            hP_s.comp (Lneg.analyticAt w))
        exact analyticAt_const.mul
          (s8JointIterP_analyticOnNhd _ hΩ hU (s8JointIterY_analyticOnNhd _ hΩ hU hneg_ana) x hx)
      · have hPf_μ : f1ZIsFormalAnalytic 0 U (P μ) :=
          ⟨hU, hUc, hP_formal.2.2.2.1 μ hμ, fun k =>
            ⟨fun q hq => ((hP_formal.2.2.2.2 k).1 (μ, q) ⟨hμ, hq⟩).comp (analyticAt_const.prod analyticAt_id),
             (hP_formal.2.2.2.2 k).2 μ hμ⟩⟩
        exact ((s8Formal_adj_formal hF1_full hPf_μ).2.2.2 r).2
    refine ⟨hPadj_formal, fun S K hS hSΩ hK hKU => ?_⟩
    let flip : F1PhasePt → F1PhasePt := fun z => (z.1, -z.2)
    have hflip_cont : Continuous flip := continuous_fst.prodMk continuous_snd.neg
    have hflip_U : ∀ z ∈ U, flip z ∈ U := fun z hz => by
      have := hUc z hz (-1) (by norm_num); simpa [flip] using this
    let K_sym : Set F1PhasePt := K ∪ flip '' K
    have hK_sym : IsCompact K_sym := hK.union (hK.image hflip_cont)
    have hK_sym_U : K_sym ⊆ U := Set.union_subset hKU (by rintro _ ⟨z, hz, rfl⟩; exact hflip_U z (hKU hz))
    obtain ⟨ρ, K', hρ, hK', hK'U, hthick⟩ := s8Compact_polydisc_buffer hU hK_sym hK_sym_U
    let K_1 : Set F1PhasePt := K' ∪ flip '' K'
    have hK1_comp : IsCompact K_1 := hK'.union (hK'.image hflip_cont)
    have hK1_U : K_1 ⊆ U := Set.union_subset hK'U (by rintro _ ⟨z, hz, rfl⟩; exact hflip_U z (hK'U hz))
    have hK1_sym : ∀ z ∈ K_1, (z.1, -z.2) ∈ K_1 := by
      rintro z (hz | ⟨w, hw, rfl⟩)
      · exact Or.inr ⟨z, hz, rfl⟩
      · exact Or.inl (by simp [flip, hw])
    have hth1 : f4Thicken K ρ ρ ⊆ K_1 := fun z ⟨q, hqK, h1, h2⟩ =>
      Or.inl (hthick ⟨q, Or.inl hqK, h1, h2⟩)
    obtain ⟨M_0, A_0, hGev⟩ := hP_ana.2 S K_1 hS hSΩ hK1_comp hK1_U
    have hP_pt : ∀ μ ∈ S, ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece (f1ToDrop 0 (P μ)) r) U := fun μ hμ r q hq =>
      ((hP_formal.2.2.2.2 r).1 (μ, q) ⟨hSΩ hμ, hq⟩).comp (analyticAt_const.prod analyticAt_id)
    have hAdjGev := s8Clause3b E S U K K_1 (fun μ => f1ToDrop 0 (P μ)) ρ ρ M_0 A_0
      hU hUc hρ hρ hth1 hK1_U hK1_sym hP_pt hGev
    refine ⟨M_0, A_0 + 3 / (ρ * ρ), hAdjGev.1, hAdjGev.2.1,
      fun μ hμ => ⟨hAdjGev.1, hAdjGev.2.1, fun r q hq => ?_⟩⟩
    have hEq : f1ToDrop 0 (f1ZAdjoint 0 (P μ)) r q.1 q.2 = f1DropAdjoint (f1ToDrop 0 (P μ)) r q.1 q.2 := by
      unfold f1ToDrop f1ZAdjoint f1OfDrop
      rw [ite_eq_left (by omega), show (0 - (0 - (r : ℤ))).toNat = r by omega]
      rfl
    dsimp only
    rw [hEq]; exact (hAdjGev.2.2 μ hμ).2.2 r q hq
  -- Step 4: Fixed-parameter identification with `T_f_3` clause (2).
  have h4b : ∀ μ ∈ Ω_μ,
      f1FirstUnitClass U (P μ) ∧
      f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 (P μ)) (P μ)) f1ZOne ∧
      f1ZEqOn U (f1ZProd 0 0 (P μ) (f1ZAdjoint 0 (P μ))) f1ZOne ∧
      f1ZEqOn U (f1ZAdjoint 0 (P μ)) (f1NormUnitInv (P μ)) ∧
      (∀ m : ℤ, ∀ A : F1ZSym, f1ZIsFormalAnalytic m U A →
        f1ZEqOn U (ψ μ A) (f1ZProd m 0 (f1ZProd 0 m (P μ) A) (f1ZAdjoint 0 (P μ)))) ∧
      (∀ P' : F1ZSym, f1ZIsFormalAnalytic 0 U P' → f1FirstUnitClass U P' →
        (∀ i : Fin 3,
          f1ZEqOn U (ψ μ (f1ZCoordY i))
            (f1ZProd 0 0 (f1ZProd 0 0 P' (f1ZCoordY i)) (f1NormUnitInv P'))) →
        f1ZEqOn U P' (P μ)) := by
    intro μ hμ
    obtain ⟨P0, hP0_f, hP0_1, hP0_adjL, hP0_adjR, hP0_inv, hP0_Ad, hP0_uniq, _⟩ :=
      hF3.2.2.1 U (ψ μ) hU hUc hUs (hψ μ hμ)
    have hP0a_f := s8Formal_adj_formal hF1_full hP0_f
    have hΔ_f : ∀ i : Fin 3, f1ZIsFormalAnalytic (-2) U (f4CoordDiff ψ μ i) :=
      fun i => (s8Clause1 hF1_full U (ψ μ) (hψ μ hμ U subset_rfl hU hUc) i).1
    have hcomm : ∀ i : Fin 3,
        f1ZEqOn U (f1ZComm 0 0 P0 (f1ZCoordY i)) (f1ZProd (-2) 0 (f4CoordDiff ψ μ i) P0) := by
      intro i d q hq
      have hYi_f := s8ZCoordY_formal i hU hUc
      have hψYi_f : f1ZIsFormalAnalytic 0 U (ψ μ (f1ZCoordY i)) :=
        ((hψ μ hμ U subset_rfl hU hUc).2.2.2.2.2.2.1 0 (f1ZCoordY i) hYi_f).1
      have hψYi_Ad := hP0_Ad 0 (f1ZCoordY i) hYi_f
      have hψYi_P0 : f1ZEqOn U (f1ZProd 0 0 (ψ μ (f1ZCoordY i)) P0) (f1ZProd 0 0 P0 (f1ZCoordY i)) := by
        intro e z hz
        calc
          f1ZProd 0 0 (ψ μ (f1ZCoordY i)) P0 e z.1 z.2
              = f1ZProd 0 0 (f1ZProd 0 0 (f1ZProd 0 0 P0 (f1ZCoordY i)) (f1ZAdjoint 0 P0)) P0 e z.1 z.2 :=
                hF1_7.1 U hU 0 0 _ _ _ _ hψYi_Ad (fun _ _ _ => rfl) e z hz
          _ = f1ZProd 0 0 (f1ZProd 0 0 P0 (f1ZCoordY i)) (f1ZProd 0 0 (f1ZAdjoint 0 P0) P0) e z.1 z.2 :=
                s8Formal_prod_assoc hF1_full (s8Formal_prod_formal hF1_full hP0_f hYi_f) hP0a_f hP0_f e z hz
          _ = f1ZProd 0 0 (f1ZProd 0 0 P0 (f1ZCoordY i)) f1ZOne e z.1 z.2 :=
                hF1_7.1 U hU 0 0 _ _ _ _ (fun _ _ _ => rfl) hP0_adjL e z hz
          _ = f1ZProd 0 0 P0 (f1ZCoordY i) e z.1 z.2 :=
                s8Formal_prod_unitR hF1_full (s8Formal_prod_formal hF1_full hP0_f hYi_f) e z hz
      have hord' := hF1_5.1 U hU (-2) 0 0 0 (by omega) le_rfl (f4CoordDiff ψ μ i) P0
        (hΔ_f i).2.2.1 hP0_f.2.2.1 d q hq
      rw [← hord']
      have hsub : f4CoordDiff ψ μ i = f1ZAdd (ψ μ (f1ZCoordY i)) (f1ZSmul (-1) (f1ZCoordY i)) := by
        ext a b c; unfold f4CoordDiff f1ZSub f1ZAdd f1ZSmul; ring
      rw [hsub, hF1_7.2.2.2.2.2.1 0 0 U hU (ψ μ (f1ZCoordY i)) (f1ZSmul (-1) (f1ZCoordY i)) P0
        (fun r => (hψYi_f.2.2.2 r).1)
        (fun r z hz => analyticAt_const.mul ((hYi_f.2.2.2 r).1 z hz)) d q hq]
      unfold f1ZAdd f1ZComm f1ZSub
      rw [hψYi_P0 d q hq, hF1_7.2.2.2.2.2.2.2.1 0 0 U hU (-1) (f1ZCoordY i) P0 (fun r => (hYi_f.2.2.2 r).1) d q hq]
      unfold f1ZSmul; ring
    have hEqP : f1ZEqOn U P0 (P μ) :=
      s8Euler_eq_of_coord_comm hF1_full hP0_f hP0_1 hΔ_f hcomm
    have hEqPa : f1ZEqOn U (f1ZAdjoint 0 P0) (f1ZAdjoint 0 (P μ)) :=
      hF1_7.2.1 U hU hUc 0 P0 (P μ) hEqP
    have hP_f : f1ZIsFormalAnalytic 0 U (P μ) := s8Formal_congr hP0_f hEqP
    have hP_1 : f1FirstUnitClass U (P μ) :=
      ⟨fun d hd q hq => (hEqP d q hq).symm.trans (hP0_1.1 d hd q hq),
       fun q hq => (hEqP 0 q hq).symm.trans (hP0_1.2 q hq)⟩
    have hP_adjL : f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 (P μ)) (P μ)) f1ZOne := fun d q hq =>
      (hF1_7.1 U hU 0 0 _ _ _ _ (fun e z hz => (hEqPa e z hz).symm)
        (fun e z hz => (hEqP e z hz).symm) d q hq).trans (hP0_adjL d q hq)
    have hP_adjR : f1ZEqOn U (f1ZProd 0 0 (P μ) (f1ZAdjoint 0 (P μ))) f1ZOne := fun d q hq =>
      (hF1_7.1 U hU 0 0 _ _ _ _ (fun e z hz => (hEqP e z hz).symm)
        (fun e z hz => (hEqPa e z hz).symm) d q hq).trans (hP0_adjR d q hq)
    have hInv := hF3.1 U (P μ) hP_f hP_1
    have hP_inv : f1ZEqOn U (f1ZAdjoint 0 (P μ)) (f1NormUnitInv (P μ)) := by
      have hPa_f := s8Formal_adj_formal hF1_full hP_f
      intro d q hq
      calc
        f1ZAdjoint 0 (P μ) d q.1 q.2
            = f1ZProd 0 0 (f1ZAdjoint 0 (P μ)) f1ZOne d q.1 q.2 := (s8Formal_prod_unitR hF1_full hPa_f d q hq).symm
        _ = f1ZProd 0 0 (f1ZAdjoint 0 (P μ)) (f1ZProd 0 0 (P μ) (f1NormUnitInv (P μ))) d q.1 q.2 :=
              hF1_7.1 U hU 0 0 _ _ _ _ (fun _ _ _ => rfl) (fun e z hz => (hInv.2.2.1 e z hz).symm) d q hq
        _ = f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 (P μ)) (P μ)) (f1NormUnitInv (P μ)) d q.1 q.2 :=
              (s8Formal_prod_assoc hF1_full hPa_f hP_f hInv.1 d q hq).symm
        _ = f1ZProd 0 0 f1ZOne (f1NormUnitInv (P μ)) d q.1 q.2 :=
              hF1_7.1 U hU 0 0 _ _ _ _ hP_adjL (fun _ _ _ => rfl) d q hq
        _ = f1NormUnitInv (P μ) d q.1 q.2 := s8Formal_prod_unitL hF1_full hInv.1 d q hq
    refine ⟨hP_1, hP_adjL, hP_adjR, hP_inv, ?_, ?_⟩
    · intro m A hA d q hq
      exact (hP0_Ad m A hA d q hq).trans
        (hF1_7.1 U hU m 0 _ _ _ _ (hF1_7.1 U hU 0 m _ _ _ _ hEqP (fun _ _ _ => rfl)) hEqPa d q hq)
    · intro P' hP'_f hP'_1 hconj d q hq
      exact (hP0_uniq P' hP'_f hP'_1 hconj d q hq).trans (hEqP d q hq)
  -- Step 5: Restriction commutation (4c).
  have h4c : ∀ (Ω' : Set E) (V : Set F1PhasePt) (ψ' : E → F1ZSym → F1ZSym),
      Ω' ⊆ Ω_μ → IsOpen V → V ⊆ U →
      (∀ μ ∈ Ω', ∀ i : Fin 3, f1ZEqOn V (ψ' μ (f1ZCoordY i)) (ψ μ (f1ZCoordY i))) →
      ∀ μ ∈ Ω', f1ZEqOn V (f1EulerInnerUnit (f4CoordDiff ψ' μ)) (P μ) := by
    intro Ω' V ψ' _ hV _ hagree μ hμ
    have hΔeq : ∀ i : Fin 3, f1ZEqOn V (f4CoordDiff ψ' μ i) (f4CoordDiff ψ μ i) := fun i d q hq => by
      unfold f4CoordDiff f1ZSub; rw [hagree μ hμ i d q hq]
    have hpref_eq : ∀ (r k : ℕ), ∀ q ∈ V,
        f1EulerPrefix (f4CoordDiff ψ' μ) r k q.1 q.2 = f1EulerPrefix (f4CoordDiff ψ μ) r k q.1 q.2 := by
      intro r
      induction r with
      | zero => intro _ _ _; rfl
      | succ r ih =>
        intro k q hq
        conv_lhs => unfold f1EulerPrefix
        conv_rhs => unfold f1EulerPrefix
        dsimp only
        by_cases hkr : k ≤ r
        · rw [ite_eq_left hkr, ite_eq_left hkr]; exact ih k q hq
        · rw [ite_eq_right hkr, ite_eq_right hkr]
          by_cases hkeq : k = r + 1
          · rw [ite_eq_left hkeq, ite_eq_left hkeq]
            apply congrArg (fun w : ℂ => -((r + 1 : ℂ))⁻¹ * w)
            refine Finset.sum_congr rfl fun i _ => ?_
            apply congrArg (fun w : ℂ => q.2 i * w)
            unfold f1DropProd
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            unfold f1MultiSum
            refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
            dsimp only [Prod.mk.eta]
            have h1 : Set.EqOn (f1Piece (f1ToDrop (-2) (f4CoordDiff ψ' μ i)) a)
                (f1Piece (f1ToDrop (-2) (f4CoordDiff ψ μ i)) a) V :=
              fun z hz => hΔeq i (-2 - (a : ℤ)) z hz
            have h2 : Set.EqOn (f1Piece (f1EulerPrefix (f4CoordDiff ψ' μ) r) b)
                (f1Piece (f1EulerPrefix (f4CoordDiff ψ μ) r) b) V :=
              fun z hz => ih b z hz
            rw [s8IterP_congr _ hV h1 hq, s8IterY_congr _ hV h2 hq]
          · rw [ite_eq_right hkeq, ite_eq_right hkeq]
    intro d q hq
    dsimp only [P]
    unfold f1EulerInnerUnit f1EulerInnerDrop f1OfDrop
    by_cases hd : d ≤ 0
    · rw [ite_eq_left hd, ite_eq_left hd]; exact hpref_eq (0 - d).toNat (0 - d).toNat q hq
    · rw [ite_eq_right hd, ite_eq_right hd]
  -- Step 6: Finite parameter jet commutation (4d).
  have h4d : ∀ (N : ℕ) (a0 : ℂ) (r_a : ℝ) (γ : ℂ → E),
      0 < r_a → AnalyticOnNhd ℂ γ (Metric.ball a0 r_a) →
      (∀ a ∈ Metric.ball a0 r_a, γ a ∈ Ω_μ) →
      f1JetEqOn N U
        (f4ParamJet N a0 (fun a => P (γ a)))
        (f4JetEulerInnerUnit N (fun i => f4ParamJet N a0 (fun a => f4CoordDiff ψ (γ a) i))) := by
    intro N a0 r_a γ hra hγ hγΩ
    have hΔ_slice : ∀ i : Fin 3,
        f4FamilyIsFormalAnalytic (-2) (Metric.ball a0 r_a) U (fun a => f4CoordDiff ψ (γ a) i) := by
      intro i
      refine ⟨Metric.isOpen_ball, hU, hUc, fun a ha => (hΔ_formal i).2.2.2.1 (γ a) (hγΩ a ha), fun r => ?_⟩
      refine ⟨fun x hx => ?_, fun a ha => ((hΔ_formal i).2.2.2.2 r).2 (γ a) (hγΩ a ha)⟩
      have hpair : AnalyticAt ℂ (fun z : ℂ × F1PhasePt => (γ z.1, z.2)) x :=
        ((hγ x.1 hx.1).comp ((ContinuousLinearMap.fst ℂ ℂ F1PhasePt).analyticAt x)).prod
          ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).analyticAt x)
      exact (((hΔ_formal i).2.2.2.2 r).1 (γ x.1, x.2) ⟨hγΩ x.1 hx.1, hx.2⟩).comp
        (f := fun z : ℂ × F1PhasePt => (γ z.1, z.2)) hpair
    exact s8ParamJet_euler hra hU hUc N (fun a => f4CoordDiff ψ (γ a)) hΔ_slice
  exact ⟨hP_ana, hPadj_ana, h4b, h4c, h4d⟩

private theorem s8Clause5b (hF3 : T_f_3_fixed_quantization_and_sky_points_v1)
    (ι : Type) (Ω₁ Ω₂ : Set ι) (U₁ U₂ : Set F1PhasePt)
    (ψ : ι → F1ZSym → F1ZSym) (P₁ P₂ : ι → F1ZSym)
    (_ : IsOpen (U₁ ∩ U₂)) (_ : f1IsConic (U₁ ∩ U₂))
    (h : ∀ μ ∈ Ω₁ ∩ Ω₂,
      f1ZIsFormalAnalytic 0 (U₁ ∩ U₂) (P₁ μ) ∧ f1FirstUnitClass (U₁ ∩ U₂) (P₁ μ) ∧
      f1ZIsFormalAnalytic 0 (U₁ ∩ U₂) (P₂ μ) ∧ f1FirstUnitClass (U₁ ∩ U₂) (P₂ μ) ∧
      ∀ i : Fin 3,
        f1ZEqOn (U₁ ∩ U₂) (ψ μ (f1ZCoordY i))
          (f1ZProd 0 0 (f1ZProd 0 0 (P₁ μ) (f1ZCoordY i)) (f1NormUnitInv (P₁ μ))) ∧
        f1ZEqOn (U₁ ∩ U₂) (ψ μ (f1ZCoordY i))
          (f1ZProd 0 0 (f1ZProd 0 0 (P₂ μ) (f1ZCoordY i)) (f1NormUnitInv (P₂ μ)))) :
    ∀ μ ∈ Ω₁ ∩ Ω₂, f1ZEqOn (U₁ ∩ U₂) (P₁ μ) (P₂ μ) := by
  intro μ hμ
  obtain ⟨h1f, h1u, h2f, h2u, hconj⟩ := h μ hμ
  exact hF3.2.1 (U₁ ∩ U₂) (P₁ μ) (P₂ μ) h1f h1u h2f h2u fun i d q hq =>
    ((hconj i).1 d q hq).symm.trans ((hconj i).2 d q hq)

/-! ### Part 9: Clause (7) Analytic-Sheaf Companion via Lower-Cutoff Formal Extension -/

private def s8LowTrunc (N : ℤ) (P : F1ZSym) : F1ZSym :=
  fun d y p => if N ≤ d then P d y p else 0

private theorem s8LowTrunc_ana (hF1 : T_f_1_local_model_v1) {m : ℤ} {V : Set F1PhasePt} {A : F1ZSym}
    (hA : f1ZIsFormalAnalytic m V A) (N : ℤ) :
    f1ZIsAnalytic m V (s8LowTrunc N A) := by
  have hF1_6 := hF1.2.2.2.2.2.2.2.2.2.2.1
  by_cases hmN : m < N
  · refine hF1_6.2.2.2.2.2.2.2.2.2.1 V m f1ZZero (s8LowTrunc N A) (hF1_6.1 V hA.1 hA.2.1 m) ?_
    intro d q hq
    unfold f1ZZero s8LowTrunc
    by_cases hNd : N ≤ d
    · rw [ite_eq_left hNd]; exact (hA.2.2.1 d (by omega) q hq).symm
    · rw [ite_eq_right hNd]
  · have htr := s8Trunc_ana m (m - N).toNat V A hA
    refine hF1_6.2.2.2.2.2.2.2.2.2.1 V m (s8Trunc m (m - N).toNat A) (s8LowTrunc N A) htr ?_
    intro d q hq
    unfold s8Trunc s8LowTrunc
    by_cases hdm : d ≤ m
    · by_cases hNd : N ≤ d
      · rw [ite_eq_left ⟨hdm, by omega⟩, ite_eq_left hNd]
      · rw [ite_eq_right (fun h => hNd (by omega)), ite_eq_right hNd]
    · rw [ite_eq_right (fun h => hdm h.1)]
      by_cases hNd : N ≤ d
      · rw [ite_eq_left hNd]; exact (hA.2.2.1 d (by omega) q hq).symm
      · rw [ite_eq_right hNd]

private theorem s8LowTrunc_sub_ana (hF1 : T_f_1_local_model_v1) {m : ℤ} {V : Set F1PhasePt} {A : F1ZSym}
    (hA : f1ZIsFormalAnalytic m V A) {N N' : ℤ} (hNN' : N ≤ N') :
    f1ZIsAnalytic (N' - 1) V (f1ZSub (s8LowTrunc N A) (s8LowTrunc N' A)) := by
  let R : F1ZSym := f1ZSub (s8LowTrunc N A) (s8LowTrunc N' A)
  have hR_formal : f1ZIsFormalAnalytic (N' - 1) V R := by
    refine ⟨hA.1, hA.2.1, ?_, ?_⟩
    · intro d hd q _
      unfold R f1ZSub s8LowTrunc
      rw [ite_eq_left (by omega : N ≤ d), ite_eq_left (by omega : N' ≤ d), sub_self]
    · intro r
      set e : ℤ := N' - 1 - (r : ℤ)
      by_cases hNe : N ≤ e
      · by_cases hem : e ≤ m
        · have hEq : f1ZPiece R e = f1ZPiece A (m - ((m - e).toNat : ℤ)) := by
            ext z; unfold f1ZPiece R f1ZSub s8LowTrunc
            rw [ite_eq_left hNe, ite_eq_right (by omega : ¬ (N' ≤ e)), sub_zero,
              show m - ((m - e).toNat : ℤ) = e by omega]
          rw [hEq]
          have hpiece := hA.2.2.2 (m - e).toNat
          have heq_deg : m - ((m - e).toNat : ℤ) = e := by omega
          exact ⟨hpiece.1, fun q hq c hc => by simpa only [heq_deg] using hpiece.2 q hq c hc⟩
        · have hEqOn : Set.EqOn (f1ZPiece R e) (fun _ => 0) V := fun z hz => by
            unfold f1ZPiece R f1ZSub s8LowTrunc
            rw [ite_eq_left hNe, ite_eq_right (by omega : ¬ (N' ≤ e)), sub_zero]
            exact hA.2.2.1 e (by omega) z hz
          refine ⟨fun q hq => analyticAt_const.congr
              (Filter.eventually_of_mem (hA.1.mem_nhds hq) fun z hz => (hEqOn hz).symm),
            fun q hq c hc => ?_⟩
          rw [hEqOn (hA.2.1 q hq c hc), hEqOn hq, mul_zero]
      · have hEq : f1ZPiece R e = fun _ => 0 := by
          ext z; unfold f1ZPiece R f1ZSub s8LowTrunc
          rw [ite_eq_right hNe, ite_eq_right (by omega : ¬ (N' ≤ e)), sub_zero]
        rw [hEq]; exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩
  have hReq : s8LowTrunc N R = R := by
    ext d y p; unfold s8LowTrunc R f1ZSub
    by_cases hNd : N ≤ d
    · rw [ite_eq_left hNd]
    · rw [ite_eq_right hNd]; unfold s8LowTrunc; rw [ite_eq_right hNd, ite_eq_right (by omega : ¬ (N' ≤ d)), sub_zero]
  simpa only [hReq] using s8LowTrunc_ana hF1 hR_formal N

private theorem s8Analytic_sub_lowTrunc_ana {m : ℤ} {V : Set F1PhasePt} {A : F1ZSym}
    (hA : f1ZIsAnalytic m V A) {d : ℤ} (hdm : d ≤ m) :
    f1ZIsAnalytic (d - 1) V (f1ZSub A (s8LowTrunc d A)) := by
  let R : F1ZSym := f1ZSub A (s8LowTrunc d A)
  let s0 : ℕ := (m - (d - 1)).toNat
  have hR_piece : ∀ r' : ℕ, f1Piece (f1ToDrop (d - 1) R) r' = f1Piece (f1ToDrop m A) (s0 + r') := by
    intro r'; ext q; unfold f1Piece f1ToDrop R f1ZSub s8LowTrunc
    rw [ite_eq_right (by omega : ¬ (d ≤ d - 1 - (r' : ℤ))), sub_zero,
      show m - ((s0 + r' : ℕ) : ℤ) = d - 1 - (r' : ℤ) by omega]
  refine ⟨?_, hA.2.1, hA.2.2.1, ?_, ?_⟩
  · intro e he q _
    unfold f1ZSub s8LowTrunc
    rw [ite_eq_left (by omega : d ≤ e), sub_self]
  · intro r'
    rw [hR_piece r']
    have hp := hA.2.2.2.1 (s0 + r')
    have hdeg : m - ((s0 + r' : ℕ) : ℤ) = d - 1 - (r' : ℤ) := by omega
    exact ⟨hp.1, fun q hq c hc => by rw [← hdeg]; exact hp.2 q hq c hc⟩
  · intro K hK hKV
    obtain ⟨M, A_g, hM, hAg, hGev⟩ := hA.2.2.2.2 K hK hKV
    let A1 : ℝ := max A_g 1
    have hA1_pos : 0 < A1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hAg_le : A_g ≤ A1 := le_max_left _ _
    refine ⟨M * (2 * A1) ^ s0 * (s0.factorial : ℝ), 2 * A1, by positivity, by positivity,
      fun r' q hq => ?_⟩
    have hval : f1ToDrop (d - 1) R r' q.1 q.2 = f1ToDrop m A (s0 + r') q.1 q.2 :=
      congrFun (hR_piece r') q
    rw [hval]
    have h1 : ‖f1ToDrop m A (s0 + r') q.1 q.2‖ ≤ M * A_g ^ (s0 + r') * ((s0 + r').factorial : ℝ) :=
      hGev (s0 + r') q hq
    have h2 : M * A_g ^ (s0 + r') * ((s0 + r').factorial : ℝ) ≤
        M * A1 ^ (s0 + r') * ((s0 + r').factorial : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hAg.le hAg_le _) hM)
        (Nat.cast_nonneg _)
    have hfact_nat : (s0 + r').factorial ≤ 2 ^ (s0 + r') * s0.factorial * r'.factorial := by
      have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right s0 r')
      rw [Nat.add_sub_cancel_left] at hch
      rw [← hch]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (s8Choose_le_two_pow (s0 + r') s0))
    have hfact_real : ((s0 + r').factorial : ℝ) ≤ (2 : ℝ) ^ (s0 + r') * (s0.factorial : ℝ) * (r'.factorial : ℝ) := by
      exact_mod_cast hfact_nat
    have h3 : M * A1 ^ (s0 + r') * ((s0 + r').factorial : ℝ) ≤
        M * A1 ^ (s0 + r') * ((2 : ℝ) ^ (s0 + r') * (s0.factorial : ℝ) * (r'.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left hfact_real (by positivity)
    have hring : M * A1 ^ (s0 + r') * ((2 : ℝ) ^ (s0 + r') * (s0.factorial : ℝ) * (r'.factorial : ℝ)) =
        M * (2 * A1) ^ s0 * (s0.factorial : ℝ) * (2 * A1) ^ r' * (r'.factorial : ℝ) := by
      rw [pow_add, pow_add, mul_pow, mul_pow]; ring
    linarith

private theorem s8LocalOpMap_zero {V : Set F1PhasePt} {ψ : F1ZSym → F1ZSym}
    (hψ : f1IsLocalOpMap V V ψ id) : f1ZEqOn V (ψ f1ZZero) f1ZZero := by
  intro d q hq
  have hsm : f1ZZero = f1ZSmul 0 f1ZZero := by ext e y p; simp [f1ZZero, f1ZSmul]
  have h1 := hψ.2.2.2.1 0 f1ZZero d q hq
  rw [← hsm] at h1
  simpa [f1ZSmul, f1ZZero] using h1

private theorem s8LocalOpMap_trunc_stable (hF1 : T_f_1_local_model_v1)
    {V : Set F1PhasePt} {ψ : F1ZSym → F1ZSym}
    (hψ : f1IsLocalOpMap V V ψ id) {m : ℤ} {A : F1ZSym}
    (hA : f1ZIsFormalAnalytic m V A) {N N' d : ℤ} (hNN' : N ≤ N') (hN'd : N' ≤ d)
    {q : F1PhasePt} (hq : q ∈ V) :
    ψ (s8LowTrunc N A) d q.1 q.2 = ψ (s8LowTrunc N' A) d q.1 q.2 := by
  let R : F1ZSym := f1ZSub (s8LowTrunc N A) (s8LowTrunc N' A)
  have hsplit : s8LowTrunc N A = f1ZAdd (s8LowTrunc N' A) R := by
    ext e y p; unfold R f1ZAdd f1ZSub; ring
  have hR_ana : f1ZIsAnalytic (N' - 1) V R := s8LowTrunc_sub_ana hF1 hA hNN'
  have hψR_fil : f1InFiltration (N' - 1) V (ψ R) := (hψ.2.2.2.2.1 (N' - 1) R hR_ana).1.1
  rw [hsplit, hψ.2.2.1 (s8LowTrunc N' A) R d q hq]
  unfold f1ZAdd
  rw [hψR_fil d (by omega) q hq, add_zero]

private theorem s8LocalOpMap_ext_eq_on_analytic
    {V : Set F1PhasePt} {ψ : F1ZSym → F1ZSym}
    (hψ : f1IsLocalOpMap V V ψ id) {m : ℤ} {A : F1ZSym}
    (hA : f1ZIsAnalytic m V A) :
    f1ZEqOn V (fun d y p => ψ (s8LowTrunc d A) d y p) (ψ A) := by
  intro d q hq
  by_cases hdm : d ≤ m
  · let R : F1ZSym := f1ZSub A (s8LowTrunc d A)
    have hsplit : A = f1ZAdd (s8LowTrunc d A) R := by
      ext e y p; unfold R f1ZAdd f1ZSub; ring
    have hR_ana : f1ZIsAnalytic (d - 1) V R := s8Analytic_sub_lowTrunc_ana hA hdm
    have hψR_fil : f1InFiltration (d - 1) V (ψ R) := (hψ.2.2.2.2.1 (d - 1) R hR_ana).1.1
    have hadd := hψ.2.2.1 (s8LowTrunc d A) R d q hq
    rw [← hsplit] at hadd
    unfold f1ZAdd at hadd
    rw [hψR_fil d (by omega) q hq, add_zero] at hadd
    exact hadd.symm
  · have htr0 : f1ZEqOn V (s8LowTrunc d A) f1ZZero := fun e z hz => by
      unfold s8LowTrunc f1ZZero
      by_cases hde : d ≤ e
      · rw [ite_eq_left hde]; exact hA.1 e (by omega) z hz
      · rw [ite_eq_right hde]
    have hL : ψ (s8LowTrunc d A) d q.1 q.2 = 0 :=
      (hψ.1 _ _ htr0 d q hq).trans (s8LocalOpMap_zero hψ d q hq)
    have hR : ψ A d q.1 q.2 = 0 := (hψ.2.2.2.2.1 m A hA).1.1 d (by omega) q hq
    exact hL.trans hR.symm

private theorem s8LocalOpMap_ext_structured (hF1 : T_f_1_local_model_v1)
    {V : Set F1PhasePt} (hV : IsOpen V) (hVc : f1IsConic V)
    {ψ : F1ZSym → F1ZSym} (hψ : f1IsLocalOpMap V V ψ id) :
    f1IsStructuredLocalAuto V (fun A d y p => ψ (s8LowTrunc d A) d y p) := by
  have hF1_6 := hF1.2.2.2.2.2.2.2.2.2.2.1
  let ψe : F1ZSym → F1ZSym := fun A d y p => ψ (s8LowTrunc d A) d y p
  refine ⟨hV, hVc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Locality
    intro P Q hPQ d q hq
    exact hψ.1 (s8LowTrunc d P) (s8LowTrunc d Q)
      (fun e z hz => by unfold s8LowTrunc; by_cases hde : d ≤ e <;> simp [hde, hPQ e z hz]) d q hq
  · -- Unitality
    intro d q hq
    exact (s8LocalOpMap_ext_eq_on_analytic hψ (hF1_6.2.1 V hV hVc) d q hq).trans (hψ.2.1 d q hq)
  · -- Additivity
    intro P Q d q hq
    have hadd : s8LowTrunc d (f1ZAdd P Q) = f1ZAdd (s8LowTrunc d P) (s8LowTrunc d Q) := by
      ext e y p; unfold s8LowTrunc f1ZAdd; by_cases hde : d ≤ e <;> simp [hde]
    change ψ (s8LowTrunc d (f1ZAdd P Q)) d q.1 q.2 = _
    rw [hadd]
    exact hψ.2.2.1 (s8LowTrunc d P) (s8LowTrunc d Q) d q hq
  · -- Scalar mult
    intro c P d q hq
    have hsm : s8LowTrunc d (f1ZSmul c P) = f1ZSmul c (s8LowTrunc d P) := by
      ext e y p; unfold s8LowTrunc f1ZSmul; by_cases hde : d ≤ e <;> simp [hde]
    change ψ (s8LowTrunc d (f1ZSmul c P)) d q.1 q.2 = _
    rw [hsm]
    exact hψ.2.2.2.1 c (s8LowTrunc d P) d q hq
  · -- Filtration, formal analyticity, and principal symbol
    intro m P hP
    refine ⟨⟨hV, hVc, ?_, ?_⟩, ?_⟩
    · intro d hd q hq
      have htr0 : f1ZEqOn V (s8LowTrunc d P) f1ZZero := fun e z hz => by
        unfold s8LowTrunc f1ZZero
        by_cases hde : d ≤ e
        · rw [ite_eq_left hde]; exact hP.2.2.1 e (by omega) z hz
        · rw [ite_eq_right hde]
      exact (hψ.1 _ _ htr0 d q hq).trans (s8LocalOpMap_zero hψ d q hq)
    · intro r
      have hana := (hψ.2.2.2.2.1 m (s8LowTrunc (m - r) P) (s8LowTrunc_ana hF1 hP (m - r))).1
      exact hana.2.2.2.1 r
    · intro q hq
      have hpr := (hψ.2.2.2.2.1 m (s8LowTrunc m P) (s8LowTrunc_ana hF1 hP m)).2 q hq
      change ψ (s8LowTrunc m P) m q.1 q.2 = P m q.1 q.2
      have hpr' : ψ (s8LowTrunc m P) m q.1 q.2 = s8LowTrunc m P m q.1 q.2 := hpr
      rw [hpr']; unfold s8LowTrunc; rw [ite_eq_left le_rfl]
  · -- Multiplicativity on formal-analytic symbols
    intro m n P Q hP hQ d q hq
    by_cases hd : d ≤ m + n
    · set N : ℤ := min (d - m) (min (d - n) d)
      have hN_dm : N ≤ d - m := min_le_left _ _
      have hN_dn : N ≤ d - n := (min_le_right _ _).trans (min_le_left _ _)
      have hN_d : N ≤ d := (min_le_right _ _).trans (min_le_right _ _)
      let PN : F1ZSym := s8LowTrunc N P
      let QN : F1ZSym := s8LowTrunc N Q
      have hPN_ana : f1ZIsAnalytic m V PN := s8LowTrunc_ana hF1 hP N
      have hQN_ana : f1ZIsAnalytic n V QN := s8LowTrunc_ana hF1 hQ N
      have hPQ_tr : s8LowTrunc d (f1ZProd m n P Q) = s8LowTrunc d (f1ZProd m n PN QN) := by
        ext e y p
        unfold s8LowTrunc
        by_cases hde : d ≤ e
        · rw [ite_eq_left hde, ite_eq_left hde]
          unfold f1ZProd f1OfDrop
          by_cases hem : e ≤ m + n
          · rw [ite_eq_left hem, ite_eq_left hem]
            unfold f1DropProd
            refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
            have ha_le : a ≤ (m + n - e).toNat := by have := Finset.mem_range.mp ha; omega
            have hb_le : b ≤ (m + n - e).toNat := by have := Finset.mem_range.mp hb; omega
            have hPa : f1Piece (f1ToDrop m P) a = f1Piece (f1ToDrop m PN) a := by
              ext z; unfold f1Piece f1ToDrop PN s8LowTrunc
              rw [ite_eq_left (by omega : N ≤ m - (a : ℤ))]
            have hQb : f1Piece (f1ToDrop n Q) b = f1Piece (f1ToDrop n QN) b := by
              ext z; unfold f1Piece f1ToDrop QN s8LowTrunc
              rw [ite_eq_left (by omega : N ≤ n - (b : ℤ))]
            rw [hPa, hQb]
          · rw [ite_eq_right hem, ite_eq_right hem]
        · rw [ite_eq_right hde, ite_eq_right hde]
      have hprod_ana : f1ZIsAnalytic (m + n) V (f1ZProd m n PN QN) :=
        hF1_6.2.2.2.2.2.2.2.1 V m n PN QN hPN_ana hQN_ana
      have h1 : ψe (f1ZProd m n P Q) d q.1 q.2 = ψ (f1ZProd m n PN QN) d q.1 q.2 := by
        change ψ (s8LowTrunc d (f1ZProd m n P Q)) d q.1 q.2 = _
        rw [hPQ_tr]
        exact s8LocalOpMap_ext_eq_on_analytic hψ hprod_ana d q hq
      have h2 : ψ (f1ZProd m n PN QN) d q.1 q.2 = f1ZProd m n (ψ PN) (ψ QN) d q.1 q.2 :=
        hψ.2.2.2.2.2.1 m n PN QN hPN_ana hQN_ana d q hq
      have h3 : f1ZProd m n (ψ PN) (ψ QN) d q.1 q.2 = f1ZProd m n (ψe P) (ψe Q) d q.1 q.2 := by
        unfold f1ZProd f1OfDrop
        rw [ite_eq_left hd, ite_eq_left hd]
        unfold f1DropProd
        refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
        have ha_le : a ≤ (m + n - d).toNat := by have := Finset.mem_range.mp ha; omega
        have hb_le : b ≤ (m + n - d).toNat := by have := Finset.mem_range.mp hb; omega
        unfold f1MultiSum
        refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
        dsimp only [Prod.mk.eta]
        have hPeq : Set.EqOn (f1Piece (f1ToDrop m (ψ PN)) a) (f1Piece (f1ToDrop m (ψe P)) a) V :=
          fun z hz => s8LocalOpMap_trunc_stable hF1 hψ hP (by omega : N ≤ m - (a : ℤ)) le_rfl hz
        have hQeq : Set.EqOn (f1Piece (f1ToDrop n (ψ QN)) b) (f1Piece (f1ToDrop n (ψe Q)) b) V :=
          fun z hz => s8LocalOpMap_trunc_stable hF1 hψ hQ (by omega : N ≤ n - (b : ℤ)) le_rfl hz
        rw [s8IterP_congr _ hV hPeq hq, s8IterY_congr _ hV hQeq hq]
      exact (h1.trans h2).trans h3
    · have htr0 : f1ZEqOn V (s8LowTrunc d (f1ZProd m n P Q)) f1ZZero := fun e z _ => by
        unfold s8LowTrunc f1ZZero
        by_cases hde : d ≤ e
        · rw [ite_eq_left hde]; unfold f1ZProd f1OfDrop; rw [ite_eq_right (by omega)]
        · rw [ite_eq_right hde]
      have hL : ψe (f1ZProd m n P Q) d q.1 q.2 = 0 :=
        (hψ.1 _ _ htr0 d q hq).trans (s8LocalOpMap_zero hψ d q hq)
      have hR : f1ZProd m n (ψe P) (ψe Q) d q.1 q.2 = 0 := by
        unfold f1ZProd f1OfDrop; rw [ite_eq_right hd]
      exact hL.trans hR.symm
  · -- Adjoint preservation on formal-analytic symbols
    intro m P hP d q hq
    by_cases hd : d ≤ m
    · let Pd : F1ZSym := s8LowTrunc d P
      have hPd_ana : f1ZIsAnalytic m V Pd := s8LowTrunc_ana hF1 hP d
      have hadj_tr : s8LowTrunc d (f1ZAdjoint m P) = s8LowTrunc d (f1ZAdjoint m Pd) := by
        ext e y p
        unfold s8LowTrunc
        by_cases hde : d ≤ e
        · rw [ite_eq_left hde, ite_eq_left hde]
          unfold f1ZAdjoint f1OfDrop
          by_cases hem : e ≤ m
          · rw [ite_eq_left hem, ite_eq_left hem]
            unfold f1DropAdjoint
            refine Finset.sum_congr rfl fun s hs => ?_
            have hs_le : s ≤ (m - e).toNat := by have := Finset.mem_range.mp hs; omega
            have hPs : f1Piece (f1ToDrop m P) s = f1Piece (f1ToDrop m Pd) s := by
              ext z; unfold f1Piece f1ToDrop Pd s8LowTrunc
              rw [ite_eq_left (by omega : d ≤ m - (s : ℤ))]
            rw [hPs]
          · rw [ite_eq_right hem, ite_eq_right hem]
        · rw [ite_eq_right hde, ite_eq_right hde]
      have hadj_ana : f1ZIsAnalytic m V (f1ZAdjoint m Pd) :=
        hF1_6.2.2.2.2.2.2.2.2.1 V m Pd hPd_ana
      have h1 : ψe (f1ZAdjoint m P) d q.1 q.2 = ψ (f1ZAdjoint m Pd) d q.1 q.2 := by
        change ψ (s8LowTrunc d (f1ZAdjoint m P)) d q.1 q.2 = _
        rw [hadj_tr]
        exact s8LocalOpMap_ext_eq_on_analytic hψ hadj_ana d q hq
      have h2 : ψ (f1ZAdjoint m Pd) d q.1 q.2 = f1ZAdjoint m (ψ Pd) d q.1 q.2 :=
        hψ.2.2.2.2.2.2 m Pd hPd_ana d q hq
      have h3 : f1ZAdjoint m (ψ Pd) d q.1 q.2 = f1ZAdjoint m (ψe P) d q.1 q.2 := by
        unfold f1ZAdjoint f1OfDrop
        rw [ite_eq_left hd, ite_eq_left hd]
        unfold f1DropAdjoint
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs_le : s ≤ (m - d).toNat := by have := Finset.mem_range.mp hs; omega
        unfold f1MultiSum
        refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
        dsimp only [Prod.mk.eta]
        have hPeq : Set.EqOn (f1NegMom (f1Piece (f1ToDrop m (ψ Pd)) s))
            (f1NegMom (f1Piece (f1ToDrop m (ψe P)) s)) V := by
          intro z hz
          have hzn : (z.1, -z.2) ∈ V := by
            have := hVc z hz (-1) (by norm_num); simpa using this
          exact s8LocalOpMap_trunc_stable hF1 hψ hP (by omega : d ≤ m - (s : ℤ)) le_rfl hzn
        rw [s8IterP_congr _ hV (s8IterY_congr _ hV hPeq) hq]
      exact (h1.trans h2).trans h3
    · have htr0 : f1ZEqOn V (s8LowTrunc d (f1ZAdjoint m P)) f1ZZero := fun e z _ => by
        unfold s8LowTrunc f1ZZero
        by_cases hde : d ≤ e
        · rw [ite_eq_left hde]; unfold f1ZAdjoint f1OfDrop; rw [ite_eq_right (by omega)]
        · rw [ite_eq_right hde]
      have hL : ψe (f1ZAdjoint m P) d q.1 q.2 = 0 :=
        (hψ.1 _ _ htr0 d q hq).trans (s8LocalOpMap_zero hψ d q hq)
      have hR : f1ZAdjoint m (ψe P) d q.1 q.2 = 0 := by
        unfold f1ZAdjoint f1OfDrop; rw [ite_eq_right hd]
      exact hL.trans hR.symm

private theorem s8Family_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {F G : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) (hEq : ∀ μ ∈ Ω, f1ZEqOn U (F μ) (G μ)) :
    f4FamilyIsAnalytic m Ω U G := by
  rcases hF with ⟨⟨hΩ, hU, hUc, hfil, hAna⟩, hGev⟩
  refine ⟨⟨hΩ, hU, hUc, ?_, ?_⟩, ?_⟩
  · intro μ hμ d hd q hq
    exact (hEq μ hμ d q hq).symm.trans (hfil μ hμ d hd q hq)
  · intro r
    refine ⟨fun x hx => ((hAna r).1 x hx).congr
        (Filter.eventually_of_mem ((hΩ.prod hU).mem_nhds hx) fun z hz => hEq z.1 hz.1 (m - r) z.2 hz.2),
      fun μ hμ q hq c hc => ?_⟩
    change G μ (m - r) q.1 (c • q.2) = c ^ (m - r) * G μ (m - r) q.1 q.2
    rw [← hEq μ hμ (m - r) (q.1, c • q.2) (hUc q hq c hc), ← hEq μ hμ (m - r) q hq]
    exact (hAna r).2 μ hμ q hq c hc
  · intro S K hS hSΩ hK hKU
    obtain ⟨M, A, hM, hA, hB⟩ := hGev S K hS hSΩ hK hKU
    refine ⟨M, A, hM, hA, fun μ hμ => ⟨hM, hA, fun r q hq => ?_⟩⟩
    change ‖G μ (m - r) q.1 q.2‖ ≤ M * A ^ r * (r.factorial : ℝ)
    rw [← hEq μ (hSΩ hμ) (m - r) q (hKU hq)]
    exact (hB μ hμ).2.2 r q hq

private theorem s8Clause7 (hF1 : T_f_1_local_model_v1) (hF3 : T_f_3_fixed_quantization_and_sky_points_v1)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Ω_μ : Set E) (U : Set F1PhasePt) (ψ : E → F1ZSym → F1ZSym)
    (hΩ : IsOpen Ω_μ) (hU : IsOpen U) (hUc : f1IsConic U) (hUs : U ⊆ f1ConicSector)
    (hψ : ∀ μ ∈ Ω_μ, ∀ V : Set F1PhasePt, V ⊆ U → IsOpen V → f1IsConic V →
      f1IsLocalOpMap V V (ψ μ) id)
    (hΔ : ∀ i : Fin 3, f4FamilyIsAnalytic 0 Ω_μ U (fun μ => f4CoordDiff ψ μ i)) :
    let P : E → F1ZSym := fun μ => f1EulerInnerUnit (f4CoordDiff ψ μ)
    f4FamilyIsAnalytic 0 Ω_μ U P ∧
    f4FamilyIsAnalytic 0 Ω_μ U (fun μ => f1ZAdjoint 0 (P μ)) ∧
    (∀ μ ∈ Ω_μ,
      f1FirstUnitClass U (P μ) ∧
      f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 (P μ)) (P μ)) f1ZOne ∧
      f1ZEqOn U (f1ZProd 0 0 (P μ) (f1ZAdjoint 0 (P μ))) f1ZOne ∧
      f1ZEqOn U (f1ZAdjoint 0 (P μ)) (f1NormUnitInv (P μ)) ∧
      (∀ m : ℤ, ∀ A : F1ZSym, f1ZIsAnalytic m U A →
        f1ZEqOn U (ψ μ A) (f1ZProd m 0 (f1ZProd 0 m (P μ) A) (f1ZAdjoint 0 (P μ)))) ∧
      (∀ P' : F1ZSym, f1ZIsAnalytic 0 U P' → f1FirstUnitClass U P' →
        (∀ i : Fin 3,
          f1ZEqOn U (ψ μ (f1ZCoordY i))
            (f1ZProd 0 0 (f1ZProd 0 0 P' (f1ZCoordY i)) (f1NormUnitInv P'))) →
        f1ZEqOn U P' (P μ))) ∧
    (∀ (Ω' : Set E) (V : Set F1PhasePt) (ψ' : E → F1ZSym → F1ZSym),
      Ω' ⊆ Ω_μ → IsOpen V → V ⊆ U →
      (∀ μ ∈ Ω', ∀ i : Fin 3, f1ZEqOn V (ψ' μ (f1ZCoordY i)) (ψ μ (f1ZCoordY i))) →
      ∀ μ ∈ Ω', f1ZEqOn V (f1EulerInnerUnit (f4CoordDiff ψ' μ)) (P μ)) ∧
    (∀ (N : ℕ) (a0 : ℂ) (r_a : ℝ) (γ : ℂ → E),
      0 < r_a → AnalyticOnNhd ℂ γ (Metric.ball a0 r_a) →
      (∀ a ∈ Metric.ball a0 r_a, γ a ∈ Ω_μ) →
      f1JetEqOn N U
        (f4ParamJet N a0 (fun a => P (γ a)))
        (f4JetEulerInnerUnit N (fun i => f4ParamJet N a0 (fun a => f4CoordDiff ψ (γ a) i)))) := by
  intro P
  have hF1_7 := hF1.2.2.2.2.2.2.2.2.2.2.2
  let ψe : E → F1ZSym → F1ZSym := fun μ A d y p => ψ μ (s8LowTrunc d A) d y p
  have hψe_struct : ∀ μ ∈ Ω_μ, ∀ V : Set F1PhasePt, V ⊆ U → IsOpen V → f1IsConic V →
      f1IsStructuredLocalAuto V (ψe μ) := fun μ hμ V hVU hVo hVc =>
    s8LocalOpMap_ext_structured hF1 hVo hVc (hψ μ hμ V hVU hVo hVc)
  have hY_ana : ∀ i : Fin 3, f1ZIsAnalytic 0 U (f1ZCoordY i) := by
    intro i
    have htr : s8LowTrunc 0 (f1ZCoordY i) = f1ZCoordY i := by
      ext d y p; unfold s8LowTrunc f1ZCoordY f1OfDrop f1DropQ0
      by_cases h0d : 0 ≤ d
      · rw [ite_eq_left h0d]
      · rw [ite_eq_right h0d, ite_eq_left (by omega : d ≤ 0), ite_eq_right (by omega : (0 - d).toNat ≠ 0)]
    simpa only [htr] using s8LowTrunc_ana hF1 (s8ZCoordY_formal i hU hUc) 0
  have hψe_Y : ∀ μ ∈ Ω_μ, ∀ i : Fin 3, f1ZEqOn U (ψe μ (f1ZCoordY i)) (ψ μ (f1ZCoordY i)) :=
    fun μ hμ i => s8LocalOpMap_ext_eq_on_analytic (hψ μ hμ U subset_rfl hU hUc) (hY_ana i)
  have hΔ_eq : ∀ μ ∈ Ω_μ, ∀ i : Fin 3, f1ZEqOn U (f4CoordDiff ψ μ i) (f4CoordDiff ψe μ i) :=
    fun μ hμ i d q hq => by unfold f4CoordDiff f1ZSub; rw [hψe_Y μ hμ i d q hq]
  have hΔe : ∀ i : Fin 3, f4FamilyIsAnalytic 0 Ω_μ U (fun μ => f4CoordDiff ψe μ i) :=
    fun i => s8Family_congr (hΔ i) (fun μ hμ => hΔ_eq μ hμ i)
  obtain ⟨hPe_ana, hPeadj_ana, h4be, h4ce, _⟩ :=
    s8Clause4 hF1 hF3 E Ω_μ U ψe hΩ hU hUc hUs hψe_struct hΔe
  let Pe : E → F1ZSym := fun μ => f1EulerInnerUnit (f4CoordDiff ψe μ)
  have hP_eq : ∀ μ ∈ Ω_μ, f1ZEqOn U (Pe μ) (P μ) := fun μ hμ d q hq =>
    (h4ce Ω_μ U ψ subset_rfl hU subset_rfl (fun ν hν i e z hz => (hψe_Y ν hν i e z hz).symm) μ hμ d q hq).symm
  have hP_ana : f4FamilyIsAnalytic 0 Ω_μ U P := s8Family_congr hPe_ana hP_eq
  have hPadj_ana : f4FamilyIsAnalytic 0 Ω_μ U (fun μ => f1ZAdjoint 0 (P μ)) :=
    s8Family_congr hPeadj_ana (fun μ hμ => hF1_7.2.1 U hU hUc 0 (Pe μ) (P μ) (hP_eq μ hμ))
  have h4b : ∀ μ ∈ Ω_μ,
      f1FirstUnitClass U (P μ) ∧
      f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 (P μ)) (P μ)) f1ZOne ∧
      f1ZEqOn U (f1ZProd 0 0 (P μ) (f1ZAdjoint 0 (P μ))) f1ZOne ∧
      f1ZEqOn U (f1ZAdjoint 0 (P μ)) (f1NormUnitInv (P μ)) ∧
      (∀ m : ℤ, ∀ A : F1ZSym, f1ZIsAnalytic m U A →
        f1ZEqOn U (ψ μ A) (f1ZProd m 0 (f1ZProd 0 m (P μ) A) (f1ZAdjoint 0 (P μ)))) ∧
      (∀ P' : F1ZSym, f1ZIsAnalytic 0 U P' → f1FirstUnitClass U P' →
        (∀ i : Fin 3,
          f1ZEqOn U (ψ μ (f1ZCoordY i))
            (f1ZProd 0 0 (f1ZProd 0 0 P' (f1ZCoordY i)) (f1NormUnitInv P'))) →
        f1ZEqOn U P' (P μ)) := by
    intro μ hμ
    obtain ⟨h1e, hL_e, hR_e, hInv_e, hAd_e, hUniq_e⟩ := h4be μ hμ
    have hPeP := hP_eq μ hμ
    have hPa_eq : f1ZEqOn U (f1ZAdjoint 0 (Pe μ)) (f1ZAdjoint 0 (P μ)) :=
      hF1_7.2.1 U hU hUc 0 (Pe μ) (P μ) hPeP
    have h1 : f1FirstUnitClass U (P μ) :=
      ⟨fun d hd q hq => (hPeP d q hq).symm.trans (h1e.1 d hd q hq),
       fun q hq => (hPeP 0 q hq).symm.trans (h1e.2 q hq)⟩
    have hL : f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 (P μ)) (P μ)) f1ZOne := fun d q hq =>
      (hF1_7.1 U hU 0 0 _ _ _ _ (fun e z hz => (hPa_eq e z hz).symm)
        (fun e z hz => (hPeP e z hz).symm) d q hq).trans (hL_e d q hq)
    have hR : f1ZEqOn U (f1ZProd 0 0 (P μ) (f1ZAdjoint 0 (P μ))) f1ZOne := fun d q hq =>
      (hF1_7.1 U hU 0 0 _ _ _ _ (fun e z hz => (hPeP e z hz).symm)
        (fun e z hz => (hPa_eq e z hz).symm) d q hq).trans (hR_e d q hq)
    have hPf : f1ZIsFormalAnalytic 0 U (P μ) :=
      ⟨hU, hUc, hP_ana.1.2.2.2.1 μ hμ, fun r =>
        ⟨fun q hq => ((hP_ana.1.2.2.2.2 r).1 (μ, q) ⟨hμ, hq⟩).comp (analyticAt_const.prod analyticAt_id),
         (hP_ana.1.2.2.2.2 r).2 μ hμ⟩⟩
    have hInv_rec := hF3.1 U (P μ) hPf h1
    have hPa_f := s8Formal_adj_formal hF1 hPf
    have hInv : f1ZEqOn U (f1ZAdjoint 0 (P μ)) (f1NormUnitInv (P μ)) := by
      intro d q hq
      calc
        f1ZAdjoint 0 (P μ) d q.1 q.2
            = f1ZProd 0 0 (f1ZAdjoint 0 (P μ)) f1ZOne d q.1 q.2 := (s8Formal_prod_unitR hF1 hPa_f d q hq).symm
        _ = f1ZProd 0 0 (f1ZAdjoint 0 (P μ)) (f1ZProd 0 0 (P μ) (f1NormUnitInv (P μ))) d q.1 q.2 :=
              hF1_7.1 U hU 0 0 _ _ _ _ (fun _ _ _ => rfl) (fun e z hz => (hInv_rec.2.2.1 e z hz).symm) d q hq
        _ = f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 (P μ)) (P μ)) (f1NormUnitInv (P μ)) d q.1 q.2 :=
              (s8Formal_prod_assoc hF1 hPa_f hPf hInv_rec.1 d q hq).symm
        _ = f1ZProd 0 0 f1ZOne (f1NormUnitInv (P μ)) d q.1 q.2 :=
              hF1_7.1 U hU 0 0 _ _ _ _ hL (fun _ _ _ => rfl) d q hq
        _ = f1NormUnitInv (P μ) d q.1 q.2 := s8Formal_prod_unitL hF1 hInv_rec.1 d q hq
    refine ⟨h1, hL, hR, hInv, ?_, ?_⟩
    · intro m A hA d q hq
      have hψeq := s8LocalOpMap_ext_eq_on_analytic (hψ μ hμ U subset_rfl hU hUc) hA d q hq
      exact hψeq.symm.trans
        ((hAd_e m A (s8Formal_of_analytic hA) d q hq).trans
          (hF1_7.1 U hU m 0 _ _ _ _
            (hF1_7.1 U hU 0 m _ _ _ _ hPeP (fun _ _ _ => rfl)) hPa_eq d q hq))
    · intro P' hP' hP'1 hconj d q hq
      have hconj_e : ∀ i : Fin 3,
          f1ZEqOn U (ψe μ (f1ZCoordY i))
            (f1ZProd 0 0 (f1ZProd 0 0 P' (f1ZCoordY i)) (f1NormUnitInv P')) :=
        fun i e z hz => (hψe_Y μ hμ i e z hz).trans (hconj i e z hz)
      exact (hUniq_e P' (s8Formal_of_analytic hP') hP'1 hconj_e d q hq).trans (hPeP d q hq)
  have h4c : ∀ (Ω' : Set E) (V : Set F1PhasePt) (ψ' : E → F1ZSym → F1ZSym),
      Ω' ⊆ Ω_μ → IsOpen V → V ⊆ U →
      (∀ μ ∈ Ω', ∀ i : Fin 3, f1ZEqOn V (ψ' μ (f1ZCoordY i)) (ψ μ (f1ZCoordY i))) →
      ∀ μ ∈ Ω', f1ZEqOn V (f1EulerInnerUnit (f4CoordDiff ψ' μ)) (P μ) := by
    intro Ω' V ψ' hΩ' hV hVU hagree μ hμ d q hq
    have hagree_e : ∀ ν ∈ Ω', ∀ i : Fin 3, f1ZEqOn V (ψ' ν (f1ZCoordY i)) (ψe ν (f1ZCoordY i)) :=
      fun ν hν i e z hz => (hagree ν hν i e z hz).trans (hψe_Y ν (hΩ' hν) i e z (hVU hz)).symm
    exact (h4ce Ω' V ψ' hΩ' hV hVU hagree_e μ hμ d q hq).trans (hP_eq μ (hΩ' hμ) d q (hVU hq))
  have h4d : ∀ (N : ℕ) (a0 : ℂ) (r_a : ℝ) (γ : ℂ → E),
      0 < r_a → AnalyticOnNhd ℂ γ (Metric.ball a0 r_a) →
      (∀ a ∈ Metric.ball a0 r_a, γ a ∈ Ω_μ) →
      f1JetEqOn N U
        (f4ParamJet N a0 (fun a => P (γ a)))
        (f4JetEulerInnerUnit N (fun i => f4ParamJet N a0 (fun a => f4CoordDiff ψ (γ a) i))) := by
    intro N a0 r_a γ hra hγ hγΩ
    have hΔ_formal : ∀ i : Fin 3, f4FamilyIsFormalAnalytic (-2) Ω_μ U (fun μ => f4CoordDiff ψ μ i) := by
      intro i
      refine ⟨hΩ, hU, hUc, fun μ hμ d hd q hq =>
          (hΔ_eq μ hμ i d q hq).trans ((s8Clause1 hF1 U (ψe μ) (hψe_struct μ hμ U subset_rfl hU hUc) i).1.2.2.1 d hd q hq),
        fun r => ?_⟩
      have hEq : (-2 : ℤ) - (r : ℤ) = (0 : ℤ) - ((r + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [hEq]
      exact (hΔ i).1.2.2.2.2 (r + 2)
    have hΔ_slice : ∀ i : Fin 3,
        f4FamilyIsFormalAnalytic (-2) (Metric.ball a0 r_a) U (fun a => f4CoordDiff ψ (γ a) i) := by
      intro i
      refine ⟨Metric.isOpen_ball, hU, hUc, fun a ha => (hΔ_formal i).2.2.2.1 (γ a) (hγΩ a ha), fun r => ?_⟩
      refine ⟨fun x hx => ?_, fun a ha => ((hΔ_formal i).2.2.2.2 r).2 (γ a) (hγΩ a ha)⟩
      have hpair : AnalyticAt ℂ (fun z : ℂ × F1PhasePt => (γ z.1, z.2)) x :=
        ((hγ x.1 hx.1).comp ((ContinuousLinearMap.fst ℂ ℂ F1PhasePt).analyticAt x)).prod
          ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).analyticAt x)
      exact (((hΔ_formal i).2.2.2.2 r).1 (γ x.1, x.2) ⟨hγΩ x.1 hx.1, hx.2⟩).comp
        (f := fun z : ℂ × F1PhasePt => (γ z.1, z.2)) hpair
    exact s8ParamJet_euler hra hU hUc N (fun a => f4CoordDiff ψ (γ a)) hΔ_slice
  exact ⟨hP_ana, hPadj_ana, h4b, h4c, h4d⟩

/-- Main proof of Lemma F.8 (`T_f_8_relative_normalized_inner_v1`). -/
theorem S_f_8_relative_normalized_inner_v1_v1
    (hF1 : T_f_1_local_model_v1)
    (hF3 : T_f_3_fixed_quantization_and_sky_points_v1) :
    T_f_8_relative_normalized_inner_v1 :=
  ⟨s8Clause1 hF1,
   ⟨s8Clause2a, s8Clause2b⟩,
   ⟨s8Clause3a, s8Clause3b⟩,
   s8Clause4 hF1 hF3,
   ⟨s8Clause5a hF1, s8Clause5b hF3⟩,
   s8Clause6 hF1,
   s8Clause7 hF1 hF3⟩

end ProjectiveTwistorEinsteinGerms.Cards
