module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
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
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

/-!
# Proof of `T_f_1_local_model_v1` (`S_f_1_local_model_v1_v1`)

Constructive proof of Appendix F.1 (normal product algebra, principal commutator, formal
complex-linear adjoint, Weyl conversion, skew lift `B(H)` with uniform Gevrey-1 factorial
Cauchy bounds, positive/negative source operators, and `σ_1[B(h), B(k)] = t {h, k}`) and
Theorem F.1 (finite-amplitude coherent operator overlaps over `A_N = JetAlgebra N`, Duhamel-ODE
Baker–Campbell–Hausdorff in `A_N[t]`, triple/quadruple coherence, exact inverse orientation,
exact commutation with amplitude truncation `N + 1 → N`, and a 2-chart non-vacuity witness).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set Amplitude
open scoped Topology BigOperators

/-! ### Part A: Directional and Multiindex Partial Derivatives on `F1PhasePt` -/

private def s1DirY (i : Fin 3) : F1PhasePt := (Pi.single i 1, 0)
private def s1DirP (i : Fin 3) : F1PhasePt := (0, Pi.single i 1)
private def s1DirD (v : F1PhasePt) (f : F1PhasePt → ℂ) (q : F1PhasePt) : ℂ := fderiv ℂ f q v

private theorem s1DY_eq (i : Fin 3) (f : F1PhasePt → ℂ) : f1DY i f = s1DirD (s1DirY i) f := rfl
private theorem s1DP_eq (i : Fin 3) (f : F1PhasePt → ℂ) : f1DP i f = s1DirD (s1DirP i) f := rfl
private theorem s1DY_eq_fun (i : Fin 3) : f1DY i = s1DirD (s1DirY i) := rfl
private theorem s1DP_eq_fun (i : Fin 3) : f1DP i = s1DirD (s1DirP i) := rfl

private theorem s1DirD_analyticAt (v : F1PhasePt) {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : AnalyticAt ℂ f q) : AnalyticAt ℂ (s1DirD v f) q :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hf.fderiv

private theorem s1DirD_analyticOnNhd (v : F1PhasePt) {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (s1DirD v f) U :=
  fun q hq => s1DirD_analyticAt v (hf q hq)

private theorem s1DirD_congr (v : F1PhasePt) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn (s1DirD v f) (s1DirD v g) U := by
  intro q hq
  have hev : f =ᶠ[𝓝 q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) hev.fderiv_eq

private theorem s1DirD_comm (v w : F1PhasePt) {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : AnalyticAt ℂ f q) :
    s1DirD v (s1DirD w f) q = s1DirD w (s1DirD v f) q := by
  have hd := hf.fderiv.differentiableAt
  have hreg : ∀ᶠ z in 𝓝 q, HasFDerivAt f (fderiv ℂ f z) z :=
    hf.eventually_analyticAt.mono fun _ hz => hz.differentiableAt.hasFDerivAt
  have hev (a b : F1PhasePt) : s1DirD a (s1DirD b f) q = fderiv ℂ (fderiv ℂ f) q a b := by
    unfold s1DirD
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [hev, hev]
  exact second_derivative_symmetric_of_eventually hreg hd.hasFDerivAt v w

private theorem s1DirD_const (v : F1PhasePt) (c : ℂ) (q : F1PhasePt) :
    s1DirD v (fun _ => c) q = 0 := by
  simp [s1DirD]

private theorem s1DirD_add (v : F1PhasePt) {f g : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : DifferentiableAt ℂ f q) (hg : DifferentiableAt ℂ g q) :
    s1DirD v (fun z => f z + g z) q = s1DirD v f q + s1DirD v g q := by
  unfold s1DirD
  rw [fderiv_fun_add hf hg]
  rfl

private theorem s1DirD_smul (v : F1PhasePt) (c : ℂ) {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : DifferentiableAt ℂ f q) :
    s1DirD v (fun z => c * f z) q = c * s1DirD v f q := by
  unfold s1DirD
  rw [fderiv_const_mul hf]
  rfl

private theorem s1DirD_mul (v : F1PhasePt) {f g : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : DifferentiableAt ℂ f q) (hg : DifferentiableAt ℂ g q) :
    s1DirD v (fun z => f z * g z) q = s1DirD v f q * g q + f q * s1DirD v g q := by
  unfold s1DirD
  rw [fderiv_fun_mul hf hg]
  change (f q • fderiv ℂ g q) v + (g q • fderiv ℂ f q) v = _
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private theorem s1DirD_finset_sum {α : Type} (s : Finset α) (v : F1PhasePt)
    (F : α → F1PhasePt → ℂ) {q : F1PhasePt}
    (hF : ∀ a ∈ s, DifferentiableAt ℂ (F a) q) :
    s1DirD v (fun z => ∑ a ∈ s, F a z) q = ∑ a ∈ s, s1DirD v (F a) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [s1DirD]
  | insert a s ha ih =>
    have hFa : DifferentiableAt ℂ (F a) q := hF a (Finset.mem_insert_self a s)
    have hFs : DifferentiableAt ℂ (fun z => ∑ b ∈ s, F b z) q :=
      DifferentiableAt.fun_sum fun b hb => hF b (Finset.mem_insert_of_mem hb)
    have h1 : (fun z => ∑ b ∈ insert a s, F b z) =
        fun z => F a z + ∑ b ∈ s, F b z := funext fun z => Finset.sum_insert ha
    rw [h1, s1DirD_add v hFa hFs, ih (fun b hb => hF b (Finset.mem_insert_of_mem hb)),
      Finset.sum_insert ha]

private theorem s1DirD_iter_analyticOnNhd (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt}
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ ((s1DirD v)^[n] f) U := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact s1DirD_analyticOnNhd v ih

private theorem s1DirD_iter_congr (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn ((s1DirD v)^[n] f) ((s1DirD v)^[n] g) U := by
  induction n with
  | zero => exact hfg
  | succ n ih =>
    intro q hq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact s1DirD_congr v hU ih hq

private theorem s1DirD_iter_const (v : F1PhasePt) (n : ℕ) (c : ℂ) (q : F1PhasePt) :
    (s1DirD v)^[n] (fun _ => c) q = if n = 0 then c else 0 := by
  induction n generalizing q with
  | zero => simp
  | succ n _ =>
    rw [Function.iterate_succ_apply]
    have h0 : s1DirD v (fun _ => c) = fun _ => 0 := funext (s1DirD_const v c)
    rw [h0]
    cases n with
    | zero => simp
    | succ m =>
      have hz : ∀ k : ℕ, (s1DirD v)^[k] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk =>
          rw [Function.iterate_succ_apply', ihk]
          exact funext (s1DirD_const v 0)
      rw [hz (m + 1)]
      simp

private theorem s1DirD_iter_add (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    ∀ ⦃z : F1PhasePt⦄, z ∈ U → (s1DirD v)^[n] (fun w => f w + g w) z =
      (s1DirD v)^[n] f z + (s1DirD v)^[n] g z := by
  induction n with
  | zero => intro q _; rfl
  | succ n ih =>
    intro q hq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [s1DirD_congr v hU ih hq]
    exact s1DirD_add v
      ((s1DirD_iter_analyticOnNhd v n hf) q hq).differentiableAt
      ((s1DirD_iter_analyticOnNhd v n hg) q hq).differentiableAt

private theorem s1DirD_iter_smul (v : F1PhasePt) (n : ℕ) (c : ℂ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ ⦃z : F1PhasePt⦄, z ∈ U → (s1DirD v)^[n] (fun w => c * f w) z = c * (s1DirD v)^[n] f z := by
  induction n with
  | zero => intro q _; rfl
  | succ n ih =>
    intro q hq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [s1DirD_congr v hU ih hq]
    exact s1DirD_smul v c ((s1DirD_iter_analyticOnNhd v n hf) q hq).differentiableAt

private theorem s1DirD_iter_finset_sum {α : Type} (s : Finset α) (v : F1PhasePt) (n : ℕ)
    {U : Set F1PhasePt} (hU : IsOpen U) (F : α → F1PhasePt → ℂ)
    (hF : ∀ a ∈ s, AnalyticOnNhd ℂ (F a) U) :
    ∀ ⦃z : F1PhasePt⦄, z ∈ U → (s1DirD v)^[n] (fun w => ∑ a ∈ s, F a w) z =
      ∑ a ∈ s, (s1DirD v)^[n] (F a) z := by
  induction n with
  | zero => intro q _; rfl
  | succ n ih =>
    intro q hq
    rw [Function.iterate_succ_apply']
    rw [s1DirD_congr v hU ih hq]
    rw [s1DirD_finset_sum s v (fun a => (s1DirD v)^[n] (F a))
      (fun a ha => ((s1DirD_iter_analyticOnNhd v n (hF a ha)) q hq).differentiableAt)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Function.iterate_succ_apply']

private theorem s1DirD_comm_iter_right (v w : F1PhasePt) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    Set.EqOn (s1DirD v ((s1DirD w)^[n] f)) ((s1DirD w)^[n] (s1DirD v f)) U := by
  induction n with
  | zero => intro q _; rfl
  | succ n ih =>
    intro q hq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h1 := s1DirD_comm v w ((s1DirD_iter_analyticOnNhd w n hf) q hq)
    rw [h1]
    exact s1DirD_congr w hU ih hq

private theorem s1DirD_iter_comm (v w : F1PhasePt) (m n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    Set.EqOn ((s1DirD v)^[m] ((s1DirD w)^[n] f)) ((s1DirD w)^[n] ((s1DirD v)^[m] f)) U := by
  induction m with
  | zero => intro q _; rfl
  | succ m ih =>
    intro q hq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [s1DirD_congr v hU ih hq]
    exact s1DirD_comm_iter_right v w n hU (s1DirD_iter_analyticOnNhd v m hf) hq

private theorem s1DirD_iter_add_order (v : F1PhasePt) (m n : ℕ) (f : F1PhasePt → ℂ) :
    (s1DirD v)^[m] ((s1DirD v)^[n] f) = (s1DirD v)^[m + n] f := by
  rw [← Function.iterate_add_apply]

/-- Divided-power 1D Leibniz rule:
`(n!)⁻¹ ∂_v^n (f g) = ∑_{j=0}^n ((j!)⁻¹ ∂_v^j f) * (((n - j)!)⁻¹ ∂_v^{n - j} g)`. -/
private theorem s1DirD_iter_mul_div (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    ∀ ⦃z : F1PhasePt⦄, z ∈ U → ((n.factorial : ℂ))⁻¹ * (s1DirD v)^[n] (fun w => f w * g w) z =
      ∑ j ∈ Finset.range (n + 1),
        (((j.factorial : ℂ))⁻¹ * (s1DirD v)^[j] f z) *
        ((((n - j).factorial : ℂ))⁻¹ * (s1DirD v)^[n - j] g z) := by
  have hbinom : ∀ m : ℕ, Set.EqOn ((s1DirD v)^[m] (fun w => f w * g w))
      (fun z => ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℂ) * (s1DirD v)^[j] f z * (s1DirD v)^[m - j] g z) U := by
    intro m
    induction m with
    | zero =>
      intro q _
      simp
    | succ m ih =>
      intro q hq
      rw [Function.iterate_succ_apply', s1DirD_congr v hU ih hq]
      rw [s1DirD_finset_sum (Finset.range (m + 1)) v
        (fun j z => (m.choose j : ℂ) * (s1DirD v)^[j] f z * (s1DirD v)^[m - j] g z)
        (fun j _ =>
          ((differentiableAt_const _).mul
            ((s1DirD_iter_analyticOnNhd v j hf) q hq).differentiableAt).mul
            ((s1DirD_iter_analyticOnNhd v (m - j) hg) q hq).differentiableAt)]
      have hterm : ∀ j ∈ Finset.range (m + 1),
          s1DirD v (fun z => (m.choose j : ℂ) * (s1DirD v)^[j] f z * (s1DirD v)^[m - j] g z) q =
            (m.choose j : ℂ) * (s1DirD v)^[j + 1] f q * (s1DirD v)^[m - j] g q +
            (m.choose j : ℂ) * (s1DirD v)^[j] f q * (s1DirD v)^[m - j + 1] g q := by
        intro j _
        have hfa := ((s1DirD_iter_analyticOnNhd v j hf) q hq).differentiableAt
        have hga := ((s1DirD_iter_analyticOnNhd v (m - j) hg) q hq).differentiableAt
        have heq : (fun z => (m.choose j : ℂ) * (s1DirD v)^[j] f z * (s1DirD v)^[m - j] g z) =
            fun z => (m.choose j : ℂ) * ((s1DirD v)^[j] f z * (s1DirD v)^[m - j] g z) :=
          funext fun z => mul_assoc _ _ _
        rw [heq, s1DirD_smul v _ (hfa.fun_mul hga), s1DirD_mul v hfa hga,
          ← Function.iterate_succ_apply' (s1DirD v) j f,
          ← Function.iterate_succ_apply' (s1DirD v) (m - j) g]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hsplit : ∑ j ∈ Finset.range (m + 2),
          ((m + 1).choose j : ℂ) * (s1DirD v)^[j] f q * (s1DirD v)^[m + 1 - j] g q =
          (s1DirD v)^[0] f q * (s1DirD v)^[m + 1] g q +
          (∑ j ∈ Finset.range m,
            (((m.choose j : ℂ) + (m.choose (j + 1) : ℂ)) *
              (s1DirD v)^[j + 1] f q * (s1DirD v)^[m - j] g q)) +
          (s1DirD v)^[m + 1] f q * (s1DirD v)^[0] g q := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul,
          Nat.sub_zero, Nat.sub_self, Nat.succ_sub_succ_eq_sub]
        have hmid : ∑ k ∈ Finset.range m,
            ((m + 1).choose (k + 1) : ℂ) * (s1DirD v)^[k + 1] f q * (s1DirD v)^[m - k] g q =
            ∑ k ∈ Finset.range m,
              ((m.choose k : ℂ) + (m.choose (k + 1) : ℂ)) *
                (s1DirD v)^[k + 1] f q * (s1DirD v)^[m - k] g q := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Nat.choose_succ_succ, Nat.cast_add]
        rw [hmid]
        ring
      dsimp only
      rw [hsplit]
      have hA : ∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℂ) * (s1DirD v)^[j + 1] f q * (s1DirD v)^[m - j] g q =
          (∑ j ∈ Finset.range m,
            (m.choose j : ℂ) * (s1DirD v)^[j + 1] f q * (s1DirD v)^[m - j] g q) +
          (s1DirD v)^[m + 1] f q * (s1DirD v)^[0] g q := by
        rw [Finset.sum_range_succ]
        simp
      have hB : ∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℂ) * (s1DirD v)^[j] f q * (s1DirD v)^[m - j + 1] g q =
          (s1DirD v)^[0] f q * (s1DirD v)^[m + 1] g q +
          ∑ j ∈ Finset.range m,
            (m.choose (j + 1) : ℂ) * (s1DirD v)^[j + 1] f q * (s1DirD v)^[m - j] g q := by
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j < m := Finset.mem_range.mp hj
        have hsub : m - (j + 1) + 1 = m - j := by omega
        rw [hsub]
      rw [hA, hB]
      have hsum : ∑ j ∈ Finset.range m,
          ((m.choose j : ℂ) + (m.choose (j + 1) : ℂ)) *
            (s1DirD v)^[j + 1] f q * (s1DirD v)^[m - j] g q =
          (∑ j ∈ Finset.range m,
            (m.choose j : ℂ) * (s1DirD v)^[j + 1] f q * (s1DirD v)^[m - j] g q) +
          (∑ j ∈ Finset.range m,
            (m.choose (j + 1) : ℂ) * (s1DirD v)^[j + 1] f q * (s1DirD v)^[m - j] g q) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum]
      ring
  intro q hq
  rw [hbinom n hq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hchoose : (n.choose j : ℂ) * (j.factorial : ℂ) * ((n - j).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  have hfn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hfj : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hfnj : ((n - j).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - j)
  have hratio : ((n.factorial : ℂ))⁻¹ * (n.choose j : ℂ) =
      ((j.factorial : ℂ))⁻¹ * (((n - j).factorial : ℂ))⁻¹ := by
    field_simp [hfn, hfj, hfnj]
    linear_combination hchoose
  calc
    ((n.factorial : ℂ))⁻¹ * ((n.choose j : ℂ) * (s1DirD v)^[j] f q * (s1DirD v)^[n - j] g q)
        = (((n.factorial : ℂ))⁻¹ * (n.choose j : ℂ)) *
          ((s1DirD v)^[j] f q * (s1DirD v)^[n - j] g q) := by ring
    _ = (((j.factorial : ℂ))⁻¹ * (((n - j).factorial : ℂ))⁻¹) *
          ((s1DirD v)^[j] f q * (s1DirD v)^[n - j] g q) := by rw [hratio]
    _ = (((j.factorial : ℂ))⁻¹ * (s1DirD v)^[j] f q) *
          ((((n - j).factorial : ℂ))⁻¹ * (s1DirD v)^[n - j] g q) := by ring

/-! ### Momentum Negation & Multiindex Calculus -/

private def s1NegMomCLM : F1PhasePt →L[ℂ] F1PhasePt :=
  (ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod (-(ContinuousLinearMap.snd ℂ F1Coord F1Coord))

private theorem s1NegMom_eq (f : F1PhasePt → ℂ) : f1NegMom f = fun q => f (s1NegMomCLM q) := rfl

private theorem s1NegMom_mem {U : Set F1PhasePt} (hUc : f1IsConic U) {q : F1PhasePt}
    (hq : q ∈ U) : (q.1, -q.2) ∈ U := by
  have h := hUc q hq (-1) (by norm_num)
  simpa using h

private theorem s1NegMom_analyticOnNhd {U : Set F1PhasePt} (hUc : f1IsConic U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (f1NegMom f) U := by
  intro q hq
  have hq' : s1NegMomCLM q ∈ U := s1NegMom_mem hUc hq
  exact (hf _ hq').comp (s1NegMomCLM.analyticAt q)

private theorem s1DY_negMom (i : Fin 3) {U : Set F1PhasePt} (hUc : f1IsConic U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    Set.EqOn (f1DY i (f1NegMom f)) (f1NegMom (f1DY i f)) U := by
  intro q hq
  have hd : HasFDerivAt f (fderiv ℂ f (s1NegMomCLM q)) (s1NegMomCLM q) :=
    (hf _ (s1NegMom_mem hUc hq)).differentiableAt.hasFDerivAt
  have hcomp := hd.comp q (s1NegMomCLM.hasFDerivAt (x := q))
  have hfd := congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (s1DirY i)) hcomp.fderiv
  change fderiv ℂ (f ∘ s1NegMomCLM) q (s1DirY i) = fderiv ℂ f (s1NegMomCLM q) (s1DirY i)
  rw [hfd]
  change fderiv ℂ f (s1NegMomCLM q) (s1NegMomCLM (s1DirY i)) = _
  simp [s1NegMomCLM, s1DirY]

private theorem s1DP_negMom (i : Fin 3) {U : Set F1PhasePt} (hUc : f1IsConic U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ ⦃q : F1PhasePt⦄, q ∈ U → f1DP i (f1NegMom f) q = -f1NegMom (f1DP i f) q := by
  intro q hq
  have hd : HasFDerivAt f (fderiv ℂ f (s1NegMomCLM q)) (s1NegMomCLM q) :=
    (hf _ (s1NegMom_mem hUc hq)).differentiableAt.hasFDerivAt
  have hcomp := hd.comp q (s1NegMomCLM.hasFDerivAt (x := q))
  have hfd := congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (s1DirP i)) hcomp.fderiv
  change fderiv ℂ (f ∘ s1NegMomCLM) q (s1DirP i) = -fderiv ℂ f (s1NegMomCLM q) (s1DirP i)
  rw [hfd]
  change fderiv ℂ f (s1NegMomCLM q) (s1NegMomCLM (s1DirP i)) = _
  have hneg : s1NegMomCLM (s1DirP i) = -(s1DirP i) := by
    ext j <;> simp [s1NegMomCLM, s1DirP]
  rw [hneg, map_neg]

private theorem s1DY_iter_negMom (i : Fin 3) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    Set.EqOn ((f1DY i)^[n] (f1NegMom f)) (f1NegMom ((f1DY i)^[n] f)) U := by
  induction n with
  | zero => intro q _; rfl
  | succ n ih =>
    intro q hq
    simp only [s1DY_eq_fun] at ih ⊢
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [s1DirD_congr (s1DirY i) hU ih hq]
    exact s1DY_negMom i hUc (s1DirD_iter_analyticOnNhd (s1DirY i) n hf) hq

private theorem s1DP_iter_negMom (i : Fin 3) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ ⦃q : F1PhasePt⦄, q ∈ U → (f1DP i)^[n] (f1NegMom f) q = (-1 : ℂ) ^ n * f1NegMom ((f1DP i)^[n] f) q := by
  induction n with
  | zero => intro q _; simp
  | succ n ih =>
    intro q hq
    simp only [s1DP_eq_fun] at ih ⊢
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [s1DirD_congr (s1DirP i) hU ih hq]
    have ha : AnalyticOnNhd ℂ (f1NegMom ((s1DirD (s1DirP i))^[n] f)) U :=
      s1NegMom_analyticOnNhd hUc (s1DirD_iter_analyticOnNhd (s1DirP i) n hf)
    rw [s1DirD_smul (s1DirP i) _ (ha q hq).differentiableAt]
    have hdp := s1DP_negMom i hUc (s1DirD_iter_analyticOnNhd (s1DirP i) n hf) hq
    simp only [s1DP_eq_fun] at hdp
    rw [hdp]
    rw [pow_succ]
    ring

private theorem s1IterY_analyticOnNhd (α : Fin 3 → ℕ) {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (f1IterY α f) U :=
  s1DirD_iter_analyticOnNhd (s1DirY 2) (α 2)
    (s1DirD_iter_analyticOnNhd (s1DirY 1) (α 1) (s1DirD_iter_analyticOnNhd (s1DirY 0) (α 0) hf))

private theorem s1IterP_analyticOnNhd (α : Fin 3 → ℕ) {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (f1IterP α f) U :=
  s1DirD_iter_analyticOnNhd (s1DirP 2) (α 2)
    (s1DirD_iter_analyticOnNhd (s1DirP 1) (α 1) (s1DirD_iter_analyticOnNhd (s1DirP 0) (α 0) hf))

private theorem s1IterY_congr (α : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn (f1IterY α f) (f1IterY α g) U :=
  s1DirD_iter_congr (s1DirY 2) (α 2) hU
    (s1DirD_iter_congr (s1DirY 1) (α 1) hU (s1DirD_iter_congr (s1DirY 0) (α 0) hU hfg))

private theorem s1IterP_congr (α : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn (f1IterP α f) (f1IterP α g) U :=
  s1DirD_iter_congr (s1DirP 2) (α 2) hU
    (s1DirD_iter_congr (s1DirP 1) (α 1) hU (s1DirD_iter_congr (s1DirP 0) (α 0) hU hfg))

private theorem s1IterY_const (α : Fin 3 → ℕ) (c : ℂ) (q : F1PhasePt) :
    f1IterY α (fun _ => c) q = if α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 then c else 0 := by
  unfold f1IterY
  simp only [s1DY_eq_fun]
  have h0 : (s1DirD (s1DirY 0))^[α 0] (fun _ => c) = fun _ => if α 0 = 0 then c else 0 :=
    funext (s1DirD_iter_const (s1DirY 0) (α 0) c)
  rw [h0]
  have h1 : (s1DirD (s1DirY 1))^[α 1] (fun _ => if α 0 = 0 then c else 0) =
      fun _ => if α 1 = 0 then (if α 0 = 0 then c else 0) else 0 :=
    funext (s1DirD_iter_const (s1DirY 1) (α 1) _)
  rw [h1]
  rw [s1DirD_iter_const (s1DirY 2) (α 2)]
  by_cases h0' : α 0 = 0 <;> by_cases h1' : α 1 = 0 <;> by_cases h2' : α 2 = 0 <;>
    simp [h0', h1', h2']

private theorem s1IterP_const (α : Fin 3 → ℕ) (c : ℂ) (q : F1PhasePt) :
    f1IterP α (fun _ => c) q = if α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 then c else 0 := by
  unfold f1IterP
  simp only [s1DP_eq_fun]
  have h0 : (s1DirD (s1DirP 0))^[α 0] (fun _ => c) = fun _ => if α 0 = 0 then c else 0 :=
    funext (s1DirD_iter_const (s1DirP 0) (α 0) c)
  rw [h0]
  have h1 : (s1DirD (s1DirP 1))^[α 1] (fun _ => if α 0 = 0 then c else 0) =
      fun _ => if α 1 = 0 then (if α 0 = 0 then c else 0) else 0 :=
    funext (s1DirD_iter_const (s1DirP 1) (α 1) _)
  rw [h1]
  rw [s1DirD_iter_const (s1DirP 2) (α 2)]
  by_cases h0' : α 0 = 0 <;> by_cases h1' : α 1 = 0 <;> by_cases h2' : α 2 = 0 <;>
    simp [h0', h1', h2']

private theorem s1IterY_smul (α : Fin 3 → ℕ) (c : ℂ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ ⦃z : F1PhasePt⦄, z ∈ U → f1IterY α (fun w => c * f w) z = c * f1IterY α f z := by
  intro q hq
  unfold f1IterY
  simp only [s1DY_eq_fun]
  have h0 := s1DirD_iter_smul (s1DirY 0) (α 0) c hU hf
  have h1 := s1DirD_iter_smul (s1DirY 1) (α 1) c hU (s1DirD_iter_analyticOnNhd (s1DirY 0) (α 0) hf)
  have h2 := s1DirD_iter_smul (s1DirY 2) (α 2) c hU
    (s1DirD_iter_analyticOnNhd (s1DirY 1) (α 1) (s1DirD_iter_analyticOnNhd (s1DirY 0) (α 0) hf))
  rw [s1DirD_iter_congr (s1DirY 2) (α 2) hU (s1DirD_iter_congr (s1DirY 1) (α 1) hU h0) hq,
    s1DirD_iter_congr (s1DirY 2) (α 2) hU h1 hq, h2 hq]

private theorem s1IterP_smul (α : Fin 3 → ℕ) (c : ℂ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ ⦃z : F1PhasePt⦄, z ∈ U → f1IterP α (fun w => c * f w) z = c * f1IterP α f z := by
  intro q hq
  unfold f1IterP
  simp only [s1DP_eq_fun]
  have h0 := s1DirD_iter_smul (s1DirP 0) (α 0) c hU hf
  have h1 := s1DirD_iter_smul (s1DirP 1) (α 1) c hU (s1DirD_iter_analyticOnNhd (s1DirP 0) (α 0) hf)
  have h2 := s1DirD_iter_smul (s1DirP 2) (α 2) c hU
    (s1DirD_iter_analyticOnNhd (s1DirP 1) (α 1) (s1DirD_iter_analyticOnNhd (s1DirP 0) (α 0) hf))
  rw [s1DirD_iter_congr (s1DirP 2) (α 2) hU (s1DirD_iter_congr (s1DirP 1) (α 1) hU h0) hq,
    s1DirD_iter_congr (s1DirP 2) (α 2) hU h1 hq, h2 hq]

private theorem s1IterY_finset_sum {ι : Type} (s : Finset ι) (α : Fin 3 → ℕ)
    {U : Set F1PhasePt} (hU : IsOpen U) (F : ι → F1PhasePt → ℂ)
    (hF : ∀ a ∈ s, AnalyticOnNhd ℂ (F a) U) :
    ∀ ⦃z : F1PhasePt⦄, z ∈ U → f1IterY α (fun w => ∑ a ∈ s, F a w) z = ∑ a ∈ s, f1IterY α (F a) z := by
  intro q hq
  unfold f1IterY
  simp only [s1DY_eq_fun]
  have h0 := s1DirD_iter_finset_sum s (s1DirY 0) (α 0) hU F hF
  have h1 := s1DirD_iter_finset_sum s (s1DirY 1) (α 1) hU (fun a => (s1DirD (s1DirY 0))^[α 0] (F a))
    (fun a ha => s1DirD_iter_analyticOnNhd (s1DirY 0) (α 0) (hF a ha))
  have h2 := s1DirD_iter_finset_sum s (s1DirY 2) (α 2) hU
    (fun a => (s1DirD (s1DirY 1))^[α 1] ((s1DirD (s1DirY 0))^[α 0] (F a)))
    (fun a ha => s1DirD_iter_analyticOnNhd (s1DirY 1) (α 1) (s1DirD_iter_analyticOnNhd (s1DirY 0) (α 0) (hF a ha)))
  rw [s1DirD_iter_congr (s1DirY 2) (α 2) hU (s1DirD_iter_congr (s1DirY 1) (α 1) hU h0) hq,
    s1DirD_iter_congr (s1DirY 2) (α 2) hU h1 hq, h2 hq]

private theorem s1IterP_finset_sum {ι : Type} (s : Finset ι) (α : Fin 3 → ℕ)
    {U : Set F1PhasePt} (hU : IsOpen U) (F : ι → F1PhasePt → ℂ)
    (hF : ∀ a ∈ s, AnalyticOnNhd ℂ (F a) U) :
    ∀ ⦃z : F1PhasePt⦄, z ∈ U → f1IterP α (fun w => ∑ a ∈ s, F a w) z = ∑ a ∈ s, f1IterP α (F a) z := by
  intro q hq
  unfold f1IterP
  simp only [s1DP_eq_fun]
  have h0 := s1DirD_iter_finset_sum s (s1DirP 0) (α 0) hU F hF
  have h1 := s1DirD_iter_finset_sum s (s1DirP 1) (α 1) hU (fun a => (s1DirD (s1DirP 0))^[α 0] (F a))
    (fun a ha => s1DirD_iter_analyticOnNhd (s1DirP 0) (α 0) (hF a ha))
  have h2 := s1DirD_iter_finset_sum s (s1DirP 2) (α 2) hU
    (fun a => (s1DirD (s1DirP 1))^[α 1] ((s1DirD (s1DirP 0))^[α 0] (F a)))
    (fun a ha => s1DirD_iter_analyticOnNhd (s1DirP 1) (α 1) (s1DirD_iter_analyticOnNhd (s1DirP 0) (α 0) (hF a ha)))
  rw [s1DirD_iter_congr (s1DirP 2) (α 2) hU (s1DirD_iter_congr (s1DirP 1) (α 1) hU h0) hq,
    s1DirD_iter_congr (s1DirP 2) (α 2) hU h1 hq, h2 hq]

private theorem s1IterY_add_index (α β : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    Set.EqOn (f1IterY α (f1IterY β f)) (f1IterY (α + β) f) U := by
  unfold f1IterY
  simp only [s1DY_eq_fun]
  intro q hq
  have ha0 : AnalyticOnNhd ℂ ((s1DirD (s1DirY 0))^[β 0] f) U :=
    s1DirD_iter_analyticOnNhd (s1DirY 0) (β 0) hf
  have ha1 : AnalyticOnNhd ℂ ((s1DirD (s1DirY 1))^[β 1] ((s1DirD (s1DirY 0))^[β 0] f)) U :=
    s1DirD_iter_analyticOnNhd (s1DirY 1) (β 1) ha0
  have h1 : Set.EqOn ((s1DirD (s1DirY 0))^[α 0] ((s1DirD (s1DirY 2))^[β 2] ((s1DirD (s1DirY 1))^[β 1] ((s1DirD (s1DirY 0))^[β 0] f))))
      ((s1DirD (s1DirY 2))^[β 2] ((s1DirD (s1DirY 1))^[β 1] ((s1DirD (s1DirY 0))^[α 0 + β 0] f))) U := by
    intro z hz
    rw [s1DirD_iter_comm (s1DirY 0) (s1DirY 2) (α 0) (β 2) hU ha1 hz]
    refine s1DirD_iter_congr (s1DirY 2) (β 2) hU ?_ hz
    intro w hw
    rw [s1DirD_iter_comm (s1DirY 0) (s1DirY 1) (α 0) (β 1) hU ha0 hw]
    refine s1DirD_iter_congr (s1DirY 1) (β 1) hU ?_ hw
    intro u _
    rw [s1DirD_iter_add_order]
  have h2 : Set.EqOn ((s1DirD (s1DirY 1))^[α 1] ((s1DirD (s1DirY 2))^[β 2] ((s1DirD (s1DirY 1))^[β 1] ((s1DirD (s1DirY 0))^[α 0 + β 0] f))))
      ((s1DirD (s1DirY 2))^[β 2] ((s1DirD (s1DirY 1))^[α 1 + β 1] ((s1DirD (s1DirY 0))^[α 0 + β 0] f))) U := by
    intro z hz
    have ha0' : AnalyticOnNhd ℂ ((s1DirD (s1DirY 1))^[β 1] ((s1DirD (s1DirY 0))^[α 0 + β 0] f)) U :=
      s1DirD_iter_analyticOnNhd (s1DirY 1) (β 1) (s1DirD_iter_analyticOnNhd (s1DirY 0) (α 0 + β 0) hf)
    rw [s1DirD_iter_comm (s1DirY 1) (s1DirY 2) (α 1) (β 2) hU ha0' hz]
    refine s1DirD_iter_congr (s1DirY 2) (β 2) hU ?_ hz
    intro w _
    rw [s1DirD_iter_add_order]
  rw [s1DirD_iter_congr (s1DirY 2) (α 2) hU (s1DirD_iter_congr (s1DirY 1) (α 1) hU h1) hq,
    s1DirD_iter_congr (s1DirY 2) (α 2) hU h2 hq, s1DirD_iter_add_order]
  rfl

private theorem s1IterP_add_index (α β : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    Set.EqOn (f1IterP α (f1IterP β f)) (f1IterP (α + β) f) U := by
  unfold f1IterP
  simp only [s1DP_eq_fun]
  intro q hq
  have ha0 : AnalyticOnNhd ℂ ((s1DirD (s1DirP 0))^[β 0] f) U :=
    s1DirD_iter_analyticOnNhd (s1DirP 0) (β 0) hf
  have ha1 : AnalyticOnNhd ℂ ((s1DirD (s1DirP 1))^[β 1] ((s1DirD (s1DirP 0))^[β 0] f)) U :=
    s1DirD_iter_analyticOnNhd (s1DirP 1) (β 1) ha0
  have h1 : Set.EqOn ((s1DirD (s1DirP 0))^[α 0] ((s1DirD (s1DirP 2))^[β 2] ((s1DirD (s1DirP 1))^[β 1] ((s1DirD (s1DirP 0))^[β 0] f))))
      ((s1DirD (s1DirP 2))^[β 2] ((s1DirD (s1DirP 1))^[β 1] ((s1DirD (s1DirP 0))^[α 0 + β 0] f))) U := by
    intro z hz
    rw [s1DirD_iter_comm (s1DirP 0) (s1DirP 2) (α 0) (β 2) hU ha1 hz]
    refine s1DirD_iter_congr (s1DirP 2) (β 2) hU ?_ hz
    intro w hw
    rw [s1DirD_iter_comm (s1DirP 0) (s1DirP 1) (α 0) (β 1) hU ha0 hw]
    refine s1DirD_iter_congr (s1DirP 1) (β 1) hU ?_ hw
    intro u _
    rw [s1DirD_iter_add_order]
  have h2 : Set.EqOn ((s1DirD (s1DirP 1))^[α 1] ((s1DirD (s1DirP 2))^[β 2] ((s1DirD (s1DirP 1))^[β 1] ((s1DirD (s1DirP 0))^[α 0 + β 0] f))))
      ((s1DirD (s1DirP 2))^[β 2] ((s1DirD (s1DirP 1))^[α 1 + β 1] ((s1DirD (s1DirP 0))^[α 0 + β 0] f))) U := by
    intro z hz
    have ha0' : AnalyticOnNhd ℂ ((s1DirD (s1DirP 1))^[β 1] ((s1DirD (s1DirP 0))^[α 0 + β 0] f)) U :=
      s1DirD_iter_analyticOnNhd (s1DirP 1) (β 1) (s1DirD_iter_analyticOnNhd (s1DirP 0) (α 0 + β 0) hf)
    rw [s1DirD_iter_comm (s1DirP 1) (s1DirP 2) (α 1) (β 2) hU ha0' hz]
    refine s1DirD_iter_congr (s1DirP 2) (β 2) hU ?_ hz
    intro w _
    rw [s1DirD_iter_add_order]
  rw [s1DirD_iter_congr (s1DirP 2) (α 2) hU (s1DirD_iter_congr (s1DirP 1) (α 1) hU h1) hq,
    s1DirD_iter_congr (s1DirP 2) (α 2) hU h2 hq, s1DirD_iter_add_order]
  rfl

private theorem s1Dir_iter_comm_iterY (v : F1PhasePt) (n : ℕ) (β : Fin 3 → ℕ)
    {U : Set F1PhasePt} (hU : IsOpen U) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    Set.EqOn ((s1DirD v)^[n] (f1IterY β f)) (f1IterY β ((s1DirD v)^[n] f)) U := by
  unfold f1IterY
  simp only [s1DY_eq_fun]
  intro q hq
  have ha0 : AnalyticOnNhd ℂ ((s1DirD (s1DirY 0))^[β 0] f) U :=
    s1DirD_iter_analyticOnNhd (s1DirY 0) (β 0) hf
  have ha1 : AnalyticOnNhd ℂ ((s1DirD (s1DirY 1))^[β 1] ((s1DirD (s1DirY 0))^[β 0] f)) U :=
    s1DirD_iter_analyticOnNhd (s1DirY 1) (β 1) ha0
  rw [s1DirD_iter_comm v (s1DirY 2) n (β 2) hU ha1 hq]
  refine s1DirD_iter_congr (s1DirY 2) (β 2) hU ?_ hq
  intro z hz
  rw [s1DirD_iter_comm v (s1DirY 1) n (β 1) hU ha0 hz]
  refine s1DirD_iter_congr (s1DirY 1) (β 1) hU ?_ hz
  exact s1DirD_iter_comm v (s1DirY 0) n (β 0) hU hf

private theorem s1IterP_iterY_comm (α β : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    Set.EqOn (f1IterP α (f1IterY β f)) (f1IterY β (f1IterP α f)) U := by
  unfold f1IterP
  simp only [s1DP_eq_fun]
  intro q hq
  have h0 := s1Dir_iter_comm_iterY (s1DirP 0) (α 0) β hU hf
  have h1 := s1Dir_iter_comm_iterY (s1DirP 1) (α 1) β hU (s1DirD_iter_analyticOnNhd (s1DirP 0) (α 0) hf)
  have h2 := s1Dir_iter_comm_iterY (s1DirP 2) (α 2) β hU
    (s1DirD_iter_analyticOnNhd (s1DirP 1) (α 1) (s1DirD_iter_analyticOnNhd (s1DirP 0) (α 0) hf))
  rw [s1DirD_iter_congr (s1DirP 2) (α 2) hU (s1DirD_iter_congr (s1DirP 1) (α 1) hU h0) hq,
    s1DirD_iter_congr (s1DirP 2) (α 2) hU h1 hq, h2 hq]

private theorem s1IterY_negMom (α : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    Set.EqOn (f1IterY α (f1NegMom f)) (f1NegMom (f1IterY α f)) U := by
  unfold f1IterY
  simp only [s1DY_eq_fun]
  intro q hq
  have h0 := s1DY_iter_negMom 0 (α 0) hU hUc hf
  have h1 := s1DY_iter_negMom 1 (α 1) hU hUc (s1DirD_iter_analyticOnNhd (s1DirY 0) (α 0) hf)
  have h2 := s1DY_iter_negMom 2 (α 2) hU hUc
    (s1DirD_iter_analyticOnNhd (s1DirY 1) (α 1) (s1DirD_iter_analyticOnNhd (s1DirY 0) (α 0) hf))
  simp only [s1DY_eq_fun] at h0 h1 h2
  rw [s1DirD_iter_congr (s1DirY 2) (α 2) hU (s1DirD_iter_congr (s1DirY 1) (α 1) hU h0) hq,
    s1DirD_iter_congr (s1DirY 2) (α 2) hU h1 hq, h2 hq]

private theorem s1IterP_negMom (α : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ ⦃q : F1PhasePt⦄, q ∈ U → f1IterP α (f1NegMom f) q =
      (-1 : ℂ) ^ (α 0 + α 1 + α 2) * f1NegMom (f1IterP α f) q := by
  intro q hq
  unfold f1IterP
  simp only [s1DP_eq_fun]
  have ha0 := s1DirD_iter_analyticOnNhd (s1DirP 0) (α 0) hf
  have ha1 := s1DirD_iter_analyticOnNhd (s1DirP 1) (α 1) ha0
  have h0 := s1DP_iter_negMom 0 (α 0) hU hUc hf
  have hp1 := s1DP_iter_negMom 1 (α 1) hU hUc ha0
  have hp2 := s1DP_iter_negMom 2 (α 2) hU hUc ha1
  simp only [s1DP_eq_fun] at h0 hp1 hp2
  have h1 : ∀ ⦃z : F1PhasePt⦄, z ∈ U → (s1DirD (s1DirP 1))^[α 1] ((s1DirD (s1DirP 0))^[α 0] (f1NegMom f)) z =
      (-1 : ℂ) ^ (α 0 + α 1) * f1NegMom ((s1DirD (s1DirP 1))^[α 1] ((s1DirD (s1DirP 0))^[α 0] f)) z := by
    intro z hz
    rw [s1DirD_iter_congr (s1DirP 1) (α 1) hU h0 hz,
      s1DirD_iter_smul (s1DirP 1) (α 1) _ hU (s1NegMom_analyticOnNhd hUc ha0) hz, hp1 hz, pow_add]
    ring
  rw [s1DirD_iter_congr (s1DirP 2) (α 2) hU h1 hq,
    s1DirD_iter_smul (s1DirP 2) (α 2) _ hU (s1NegMom_analyticOnNhd hUc ha1) hq, hp2 hq, pow_add]
  ring

/-- 3D divided-power Leibniz rule for `f1IterP`. -/
private theorem s1IterP_mul_div (α : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    ∀ ⦃z : F1PhasePt⦄, z ∈ U → ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (fun w => f w * g w) z =
        ∑ b0 ∈ Finset.range (α 0 + 1),
          ∑ b1 ∈ Finset.range (α 1 + 1),
            ∑ b2 ∈ Finset.range (α 2 + 1),
              let β : Fin 3 → ℕ := ![b0, b1, b2]
              let γ : Fin 3 → ℕ := ![α 0 - b0, α 1 - b1, α 2 - b2]
              (((f1MultiFact β : ℂ))⁻¹ * f1IterP β f z) *
              (((f1MultiFact γ : ℂ))⁻¹ * f1IterP γ g z) := by
  intro q hq
  have h0 := s1DirD_iter_mul_div (s1DirP 0) (α 0) hU hf hg
  have hstep1 : ∀ ⦃z : F1PhasePt⦄, z ∈ U →
      (((α 0).factorial * (α 1).factorial : ℕ) : ℂ)⁻¹ *
        (s1DirD (s1DirP 1))^[α 1] ((s1DirD (s1DirP 0))^[α 0] (fun w => f w * g w)) z =
      ∑ b0 ∈ Finset.range (α 0 + 1), ∑ b1 ∈ Finset.range (α 1 + 1),
        ((((b0.factorial * b1.factorial : ℕ) : ℂ))⁻¹ * (s1DirD (s1DirP 1))^[b1] ((s1DirD (s1DirP 0))^[b0] f) z) *
        (((((α 0 - b0).factorial * (α 1 - b1).factorial : ℕ) : ℂ))⁻¹ *
          (s1DirD (s1DirP 1))^[α 1 - b1] ((s1DirD (s1DirP 0))^[α 0 - b0] g) z) := by
    intro z hz
    have hmul : (((α 0).factorial * (α 1).factorial : ℕ) : ℂ)⁻¹ =
        (((α 1).factorial : ℂ))⁻¹ * (((α 0).factorial : ℂ))⁻¹ := by
      push_cast; rw [mul_inv, mul_comm]
    have hsm1 := s1DirD_iter_smul (s1DirP 1) (α 1) (((α 0).factorial : ℂ))⁻¹ hU
      (s1DirD_iter_analyticOnNhd (s1DirP 0) (α 0) (hf.mul hg)) hz
    rw [hmul, mul_assoc, ← hsm1, s1DirD_iter_congr (s1DirP 1) (α 1) hU h0 hz]
    rw [s1DirD_iter_finset_sum (Finset.range (α 0 + 1)) (s1DirP 1) (α 1) hU
      (fun b0 w => (((b0.factorial : ℂ))⁻¹ * (s1DirD (s1DirP 0))^[b0] f w) *
        ((((α 0 - b0).factorial : ℂ))⁻¹ * (s1DirD (s1DirP 0))^[α 0 - b0] g w))
      (fun b0 _ =>
        ((analyticOnNhd_const.mul (s1DirD_iter_analyticOnNhd (s1DirP 0) b0 hf)).mul
          (analyticOnNhd_const.mul (s1DirD_iter_analyticOnNhd (s1DirP 0) (α 0 - b0) hg)))) hz]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b0 _ => ?_
    have hf0 : AnalyticOnNhd ℂ (fun w => ((b0.factorial : ℂ))⁻¹ * (s1DirD (s1DirP 0))^[b0] f w) U :=
      analyticOnNhd_const.mul (s1DirD_iter_analyticOnNhd (s1DirP 0) b0 hf)
    have hg0 : AnalyticOnNhd ℂ (fun w => (((α 0 - b0).factorial : ℂ))⁻¹ * (s1DirD (s1DirP 0))^[α 0 - b0] g w) U :=
      analyticOnNhd_const.mul (s1DirD_iter_analyticOnNhd (s1DirP 0) (α 0 - b0) hg)
    rw [s1DirD_iter_mul_div (s1DirP 1) (α 1) hU hf0 hg0 hz]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    rw [s1DirD_iter_smul (s1DirP 1) b1 _ hU (s1DirD_iter_analyticOnNhd (s1DirP 0) b0 hf) hz,
      s1DirD_iter_smul (s1DirP 1) (α 1 - b1) _ hU (s1DirD_iter_analyticOnNhd (s1DirP 0) (α 0 - b0) hg) hz]
    push_cast
    ring
  have hmul2 : ((f1MultiFact α : ℂ))⁻¹ =
      (((α 2).factorial : ℂ))⁻¹ * (((α 0).factorial * (α 1).factorial : ℕ) : ℂ)⁻¹ := by
    unfold f1MultiFact; push_cast; rw [mul_inv, mul_comm]
  unfold f1IterP
  simp only [s1DP_eq_fun]
  have hsm2 := s1DirD_iter_smul (s1DirP 2) (α 2) ((((α 0).factorial * (α 1).factorial : ℕ) : ℂ))⁻¹ hU
    (s1DirD_iter_analyticOnNhd (s1DirP 1) (α 1) (s1DirD_iter_analyticOnNhd (s1DirP 0) (α 0) (hf.mul hg))) hq
  rw [hmul2, mul_assoc, ← hsm2, s1DirD_iter_congr (s1DirP 2) (α 2) hU hstep1 hq]
  have hsum2 := s1DirD_iter_finset_sum (Finset.range (α 0 + 1)) (s1DirP 2) (α 2) hU
    (fun b0 z => ∑ b1 ∈ Finset.range (α 1 + 1),
      ((((b0.factorial * b1.factorial : ℕ) : ℂ))⁻¹ * (s1DirD (s1DirP 1))^[b1] ((s1DirD (s1DirP 0))^[b0] f) z) *
      (((((α 0 - b0).factorial * (α 1 - b1).factorial : ℕ) : ℂ))⁻¹ *
        (s1DirD (s1DirP 1))^[α 1 - b1] ((s1DirD (s1DirP 0))^[α 0 - b0] g) z))
    (fun b0 _ => Finset.analyticOnNhd_fun_sum _ fun b1 _ =>
      (analyticOnNhd_const.mul (s1DirD_iter_analyticOnNhd (s1DirP 1) b1 (s1DirD_iter_analyticOnNhd (s1DirP 0) b0 hf))).mul
      (analyticOnNhd_const.mul (s1DirD_iter_analyticOnNhd (s1DirP 1) (α 1 - b1) (s1DirD_iter_analyticOnNhd (s1DirP 0) (α 0 - b0) hg)))) hq
  rw [hsum2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b0 _ => ?_
  have hsum2' := s1DirD_iter_finset_sum (Finset.range (α 1 + 1)) (s1DirP 2) (α 2) hU
    (fun b1 z =>
      ((((b0.factorial * b1.factorial : ℕ) : ℂ))⁻¹ * (s1DirD (s1DirP 1))^[b1] ((s1DirD (s1DirP 0))^[b0] f) z) *
      (((((α 0 - b0).factorial * (α 1 - b1).factorial : ℕ) : ℂ))⁻¹ *
        (s1DirD (s1DirP 1))^[α 1 - b1] ((s1DirD (s1DirP 0))^[α 0 - b0] g) z))
    (fun b1 _ =>
      (analyticOnNhd_const.mul (s1DirD_iter_analyticOnNhd (s1DirP 1) b1 (s1DirD_iter_analyticOnNhd (s1DirP 0) b0 hf))).mul
      (analyticOnNhd_const.mul (s1DirD_iter_analyticOnNhd (s1DirP 1) (α 1 - b1) (s1DirD_iter_analyticOnNhd (s1DirP 0) (α 0 - b0) hg)))) hq
  rw [hsum2', Finset.mul_sum]
  refine Finset.sum_congr rfl fun b1 _ => ?_
  have hf1 : AnalyticOnNhd ℂ (fun w => (((b0.factorial * b1.factorial : ℕ) : ℂ))⁻¹ *
      (s1DirD (s1DirP 1))^[b1] ((s1DirD (s1DirP 0))^[b0] f) w) U :=
    analyticOnNhd_const.mul (s1DirD_iter_analyticOnNhd (s1DirP 1) b1 (s1DirD_iter_analyticOnNhd (s1DirP 0) b0 hf))
  have hg1 : AnalyticOnNhd ℂ (fun w => ((((α 0 - b0).factorial * (α 1 - b1).factorial : ℕ) : ℂ))⁻¹ *
      (s1DirD (s1DirP 1))^[α 1 - b1] ((s1DirD (s1DirP 0))^[α 0 - b0] g) w) U :=
    analyticOnNhd_const.mul (s1DirD_iter_analyticOnNhd (s1DirP 1) (α 1 - b1) (s1DirD_iter_analyticOnNhd (s1DirP 0) (α 0 - b0) hg))
  rw [s1DirD_iter_mul_div (s1DirP 2) (α 2) hU hf1 hg1 hq]
  refine Finset.sum_congr rfl fun b2 _ => ?_
  rw [s1DirD_iter_smul (s1DirP 2) b2 _ hU
      (s1DirD_iter_analyticOnNhd (s1DirP 1) b1 (s1DirD_iter_analyticOnNhd (s1DirP 0) b0 hf)) hq,
    s1DirD_iter_smul (s1DirP 2) (α 2 - b2) _ hU
      (s1DirD_iter_analyticOnNhd (s1DirP 1) (α 1 - b1) (s1DirD_iter_analyticOnNhd (s1DirP 0) (α 0 - b0) hg)) hq]
  simp only [f1MultiFact, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  ring

/-- 3D divided-power Leibniz rule for `f1IterY`. -/
private theorem s1IterY_mul_div (α : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    ∀ ⦃z : F1PhasePt⦄, z ∈ U → ((f1MultiFact α : ℂ))⁻¹ * f1IterY α (fun w => f w * g w) z =
        ∑ b0 ∈ Finset.range (α 0 + 1),
          ∑ b1 ∈ Finset.range (α 1 + 1),
            ∑ b2 ∈ Finset.range (α 2 + 1),
              let β : Fin 3 → ℕ := ![b0, b1, b2]
              let γ : Fin 3 → ℕ := ![α 0 - b0, α 1 - b1, α 2 - b2]
              (((f1MultiFact β : ℂ))⁻¹ * f1IterY β f z) *
              (((f1MultiFact γ : ℂ))⁻¹ * f1IterY γ g z) := by
  intro q hq
  have h0 := s1DirD_iter_mul_div (s1DirY 0) (α 0) hU hf hg
  have hstep1 : ∀ ⦃z : F1PhasePt⦄, z ∈ U →
      (((α 0).factorial * (α 1).factorial : ℕ) : ℂ)⁻¹ *
        (s1DirD (s1DirY 1))^[α 1] ((s1DirD (s1DirY 0))^[α 0] (fun w => f w * g w)) z =
      ∑ b0 ∈ Finset.range (α 0 + 1), ∑ b1 ∈ Finset.range (α 1 + 1),
        ((((b0.factorial * b1.factorial : ℕ) : ℂ))⁻¹ * (s1DirD (s1DirY 1))^[b1] ((s1DirD (s1DirY 0))^[b0] f) z) *
        (((((α 0 - b0).factorial * (α 1 - b1).factorial : ℕ) : ℂ))⁻¹ *
          (s1DirD (s1DirY 1))^[α 1 - b1] ((s1DirD (s1DirY 0))^[α 0 - b0] g) z) := by
    intro z hz
    have hmul : (((α 0).factorial * (α 1).factorial : ℕ) : ℂ)⁻¹ =
        (((α 1).factorial : ℂ))⁻¹ * (((α 0).factorial : ℂ))⁻¹ := by
      push_cast; rw [mul_inv, mul_comm]
    have hsm1 := s1DirD_iter_smul (s1DirY 1) (α 1) (((α 0).factorial : ℂ))⁻¹ hU
      (s1DirD_iter_analyticOnNhd (s1DirY 0) (α 0) (hf.mul hg)) hz
    rw [hmul, mul_assoc, ← hsm1, s1DirD_iter_congr (s1DirY 1) (α 1) hU h0 hz]
    rw [s1DirD_iter_finset_sum (Finset.range (α 0 + 1)) (s1DirY 1) (α 1) hU
      (fun b0 w => (((b0.factorial : ℂ))⁻¹ * (s1DirD (s1DirY 0))^[b0] f w) *
        ((((α 0 - b0).factorial : ℂ))⁻¹ * (s1DirD (s1DirY 0))^[α 0 - b0] g w))
      (fun b0 _ =>
        ((analyticOnNhd_const.mul (s1DirD_iter_analyticOnNhd (s1DirY 0) b0 hf)).mul
          (analyticOnNhd_const.mul (s1DirD_iter_analyticOnNhd (s1DirY 0) (α 0 - b0) hg)))) hz]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b0 _ => ?_
    have hf0 : AnalyticOnNhd ℂ (fun w => ((b0.factorial : ℂ))⁻¹ * (s1DirD (s1DirY 0))^[b0] f w) U :=
      analyticOnNhd_const.mul (s1DirD_iter_analyticOnNhd (s1DirY 0) b0 hf)
    have hg0 : AnalyticOnNhd ℂ (fun w => (((α 0 - b0).factorial : ℂ))⁻¹ * (s1DirD (s1DirY 0))^[α 0 - b0] g w) U :=
      analyticOnNhd_const.mul (s1DirD_iter_analyticOnNhd (s1DirY 0) (α 0 - b0) hg)
    rw [s1DirD_iter_mul_div (s1DirY 1) (α 1) hU hf0 hg0 hz]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    rw [s1DirD_iter_smul (s1DirY 1) b1 _ hU (s1DirD_iter_analyticOnNhd (s1DirY 0) b0 hf) hz,
      s1DirD_iter_smul (s1DirY 1) (α 1 - b1) _ hU (s1DirD_iter_analyticOnNhd (s1DirY 0) (α 0 - b0) hg) hz]
    push_cast
    ring
  have hmul2 : ((f1MultiFact α : ℂ))⁻¹ =
      (((α 2).factorial : ℂ))⁻¹ * (((α 0).factorial * (α 1).factorial : ℕ) : ℂ)⁻¹ := by
    unfold f1MultiFact; push_cast; rw [mul_inv, mul_comm]
  unfold f1IterY
  simp only [s1DY_eq_fun]
  have hsm2 := s1DirD_iter_smul (s1DirY 2) (α 2) ((((α 0).factorial * (α 1).factorial : ℕ) : ℂ))⁻¹ hU
    (s1DirD_iter_analyticOnNhd (s1DirY 1) (α 1) (s1DirD_iter_analyticOnNhd (s1DirY 0) (α 0) (hf.mul hg))) hq
  rw [hmul2, mul_assoc, ← hsm2, s1DirD_iter_congr (s1DirY 2) (α 2) hU hstep1 hq]
  have hsum2 := s1DirD_iter_finset_sum (Finset.range (α 0 + 1)) (s1DirY 2) (α 2) hU
    (fun b0 z => ∑ b1 ∈ Finset.range (α 1 + 1),
      ((((b0.factorial * b1.factorial : ℕ) : ℂ))⁻¹ * (s1DirD (s1DirY 1))^[b1] ((s1DirD (s1DirY 0))^[b0] f) z) *
      (((((α 0 - b0).factorial * (α 1 - b1).factorial : ℕ) : ℂ))⁻¹ *
        (s1DirD (s1DirY 1))^[α 1 - b1] ((s1DirD (s1DirY 0))^[α 0 - b0] g) z))
    (fun b0 _ => Finset.analyticOnNhd_fun_sum _ fun b1 _ =>
      (analyticOnNhd_const.mul (s1DirD_iter_analyticOnNhd (s1DirY 1) b1 (s1DirD_iter_analyticOnNhd (s1DirY 0) b0 hf))).mul
      (analyticOnNhd_const.mul (s1DirD_iter_analyticOnNhd (s1DirY 1) (α 1 - b1) (s1DirD_iter_analyticOnNhd (s1DirY 0) (α 0 - b0) hg)))) hq
  rw [hsum2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b0 _ => ?_
  have hsum2' := s1DirD_iter_finset_sum (Finset.range (α 1 + 1)) (s1DirY 2) (α 2) hU
    (fun b1 z =>
      ((((b0.factorial * b1.factorial : ℕ) : ℂ))⁻¹ * (s1DirD (s1DirY 1))^[b1] ((s1DirD (s1DirY 0))^[b0] f) z) *
      (((((α 0 - b0).factorial * (α 1 - b1).factorial : ℕ) : ℂ))⁻¹ *
        (s1DirD (s1DirY 1))^[α 1 - b1] ((s1DirD (s1DirY 0))^[α 0 - b0] g) z))
    (fun b1 _ =>
      (analyticOnNhd_const.mul (s1DirD_iter_analyticOnNhd (s1DirY 1) b1 (s1DirD_iter_analyticOnNhd (s1DirY 0) b0 hf))).mul
      (analyticOnNhd_const.mul (s1DirD_iter_analyticOnNhd (s1DirY 1) (α 1 - b1) (s1DirD_iter_analyticOnNhd (s1DirY 0) (α 0 - b0) hg)))) hq
  rw [hsum2', Finset.mul_sum]
  refine Finset.sum_congr rfl fun b1 _ => ?_
  have hf1 : AnalyticOnNhd ℂ (fun w => (((b0.factorial * b1.factorial : ℕ) : ℂ))⁻¹ *
      (s1DirD (s1DirY 1))^[b1] ((s1DirD (s1DirY 0))^[b0] f) w) U :=
    analyticOnNhd_const.mul (s1DirD_iter_analyticOnNhd (s1DirY 1) b1 (s1DirD_iter_analyticOnNhd (s1DirY 0) b0 hf))
  have hg1 : AnalyticOnNhd ℂ (fun w => ((((α 0 - b0).factorial * (α 1 - b1).factorial : ℕ) : ℂ))⁻¹ *
      (s1DirD (s1DirY 1))^[α 1 - b1] ((s1DirD (s1DirY 0))^[α 0 - b0] g) w) U :=
    analyticOnNhd_const.mul (s1DirD_iter_analyticOnNhd (s1DirY 1) (α 1 - b1) (s1DirD_iter_analyticOnNhd (s1DirY 0) (α 0 - b0) hg))
  rw [s1DirD_iter_mul_div (s1DirY 2) (α 2) hU hf1 hg1 hq]
  refine Finset.sum_congr rfl fun b2 _ => ?_
  rw [s1DirD_iter_smul (s1DirY 2) b2 _ hU
      (s1DirD_iter_analyticOnNhd (s1DirY 1) b1 (s1DirD_iter_analyticOnNhd (s1DirY 0) b0 hf)) hq,
    s1DirD_iter_smul (s1DirY 2) (α 2 - b2) _ hU
      (s1DirD_iter_analyticOnNhd (s1DirY 1) (α 1 - b1) (s1DirD_iter_analyticOnNhd (s1DirY 0) (α 0 - b0) hg)) hq]
  simp only [f1MultiFact, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  ring

/-! ### Part B: Homogeneity, Euler's Identity, and 6D Cauchy Derivative Bounds -/

private def s1ScaleMomCLM (c : ℂ) : F1PhasePt →L[ℂ] F1PhasePt :=
  (ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod (c • ContinuousLinearMap.snd ℂ F1Coord F1Coord)

private theorem s1DY_homog (i : Fin 3) (d : ℤ) {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hh : f1IsHomog d U f) :
    f1IsHomog d U (f1DY i f) := by
  intro q hq c hc
  have heq : (fun z => f (s1ScaleMomCLM c z)) =ᶠ[𝓝 q] fun z => c ^ d * f z := by
    filter_upwards [hU.mem_nhds hq] with z hz
    exact hh z hz c hc
  have h1 : HasFDerivAt (fun z => f (s1ScaleMomCLM c z))
      ((fderiv ℂ f (s1ScaleMomCLM c q)).comp (s1ScaleMomCLM c)) q :=
    (hf _ (hUc q hq c hc)).differentiableAt.hasFDerivAt.comp q (s1ScaleMomCLM c).hasFDerivAt
  have h2 : HasFDerivAt (fun z => c ^ d * f z) (c ^ d • fderiv ℂ f q) q :=
    (hf q hq).differentiableAt.hasFDerivAt.const_mul (c ^ d)
  have hfd : (fderiv ℂ f (s1ScaleMomCLM c q)).comp (s1ScaleMomCLM c) = c ^ d • fderiv ℂ f q := by
    rw [← h1.fderiv, heq.fderiv_eq, h2.fderiv]
  have happ := congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (s1DirY i)) hfd
  change fderiv ℂ f (q.1, c • q.2) (s1ScaleMomCLM c (s1DirY i)) = c ^ d * f1DY i f q at happ
  have hv : s1ScaleMomCLM c (s1DirY i) = s1DirY i := by
    ext j <;> simp [s1ScaleMomCLM, s1DirY]
  rw [hv] at happ
  exact happ

private theorem s1DP_homog (i : Fin 3) (d : ℤ) {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hh : f1IsHomog d U f) :
    f1IsHomog (d - 1) U (f1DP i f) := by
  intro q hq c hc
  have heq : (fun z => f (s1ScaleMomCLM c z)) =ᶠ[𝓝 q] fun z => c ^ d * f z := by
    filter_upwards [hU.mem_nhds hq] with z hz
    exact hh z hz c hc
  have h1 : HasFDerivAt (fun z => f (s1ScaleMomCLM c z))
      ((fderiv ℂ f (s1ScaleMomCLM c q)).comp (s1ScaleMomCLM c)) q :=
    (hf _ (hUc q hq c hc)).differentiableAt.hasFDerivAt.comp q (s1ScaleMomCLM c).hasFDerivAt
  have h2 : HasFDerivAt (fun z => c ^ d * f z) (c ^ d • fderiv ℂ f q) q :=
    (hf q hq).differentiableAt.hasFDerivAt.const_mul (c ^ d)
  have hfd : (fderiv ℂ f (s1ScaleMomCLM c q)).comp (s1ScaleMomCLM c) = c ^ d • fderiv ℂ f q := by
    rw [← h1.fderiv, heq.fderiv_eq, h2.fderiv]
  have happ := congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (s1DirP i)) hfd
  change fderiv ℂ f (q.1, c • q.2) (s1ScaleMomCLM c (s1DirP i)) = c ^ d * f1DP i f q at happ
  have hv : s1ScaleMomCLM c (s1DirP i) = c • s1DirP i := by
    ext j <;> simp [s1ScaleMomCLM, s1DirP]
  rw [hv, map_smul, smul_eq_mul] at happ
  change c * f1DP i f (q.1, c • q.2) = c ^ d * f1DP i f q at happ
  have hzpow : c ^ (d - 1) = c⁻¹ * c ^ d := by
    rw [zpow_sub₀ hc, zpow_one, div_eq_inv_mul]
  rw [hzpow]
  calc
    f1DP i f (q.1, c • q.2) = c⁻¹ * (c * f1DP i f (q.1, c • q.2)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    _ = c⁻¹ * (c ^ d * f1DP i f q) := by rw [happ]
    _ = c⁻¹ * c ^ d * f1DP i f q := by ring

private theorem s1IterY_homog (α : Fin 3 → ℕ) (d : ℤ) {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hh : f1IsHomog d U f) :
    f1IsHomog d U (f1IterY α f) := by
  have hiter : ∀ (i : Fin 3) (n : ℕ) (g : F1PhasePt → ℂ),
      AnalyticOnNhd ℂ g U → f1IsHomog d U g → f1IsHomog d U ((f1DY i)^[n] g) := by
    intro i n
    induction n with
    | zero => intro g _ h; exact h
    | succ n ih =>
      intro g hg hgh
      rw [Function.iterate_succ_apply']
      exact s1DY_homog i d hU hUc (s1DirD_iter_analyticOnNhd (s1DirY i) n hg) (ih g hg hgh)
  unfold f1IterY
  exact hiter 2 (α 2) _ (s1DirD_iter_analyticOnNhd (s1DirY 1) (α 1) (s1DirD_iter_analyticOnNhd (s1DirY 0) (α 0) hf))
    (hiter 1 (α 1) _ (s1DirD_iter_analyticOnNhd (s1DirY 0) (α 0) hf) (hiter 0 (α 0) f hf hh))

private theorem s1IterP_homog (α : Fin 3 → ℕ) (d : ℤ) {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hh : f1IsHomog d U f) :
    f1IsHomog (d - (α 0 + α 1 + α 2 : ℕ)) U (f1IterP α f) := by
  have hiter : ∀ (i : Fin 3) (n : ℕ) (k : ℤ) (g : F1PhasePt → ℂ),
      AnalyticOnNhd ℂ g U → f1IsHomog k U g → f1IsHomog (k - n) U ((f1DP i)^[n] g) := by
    intro i n
    induction n with
    | zero =>
      intro k g _ h
      simpa using h
    | succ n ih =>
      intro k g hg hgh
      rw [Function.iterate_succ_apply']
      have h1 := s1DP_homog i (k - n) hU hUc (s1DirD_iter_analyticOnNhd (s1DirP i) n hg) (ih k g hg hgh)
      have heq : k - (n : ℤ) - 1 = k - ((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rwa [heq] at h1
  unfold f1IterP
  have h0 := hiter 0 (α 0) d f hf hh
  have h1 := hiter 1 (α 1) (d - α 0) _ (s1DirD_iter_analyticOnNhd (s1DirP 0) (α 0) hf) h0
  have h2 := hiter 2 (α 2) (d - α 0 - α 1) _
    (s1DirD_iter_analyticOnNhd (s1DirP 1) (α 1) (s1DirD_iter_analyticOnNhd (s1DirP 0) (α 0) hf)) h1
  have heq : d - (α 0 : ℤ) - (α 1 : ℤ) - (α 2 : ℤ) = d - ((α 0 + α 1 + α 2 : ℕ) : ℤ) := by
    push_cast; ring
  rwa [heq] at h2

/-- Euler's homogeneous identity on a conic open set: `∑_i p_i ∂_{p_i} f = d * f`. -/
private theorem s1Euler_identity (d : ℤ) {U : Set F1PhasePt} (_hUc : f1IsConic U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hh : f1IsHomog d U f)
    {q : F1PhasePt} (hq : q ∈ U) :
    ∑ i : Fin 3, q.2 i * f1DP i f q = (d : ℂ) * f q := by
  let L : ℂ →L[ℂ] F1PhasePt := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (0, q.2)
  let γ : ℂ → F1PhasePt := fun c => (q.1, 0) + L c
  have hγ_eq : ∀ c : ℂ, γ c = (q.1, c • q.2) := fun c => by
    ext j <;> simp [γ, L]
  have hγ : HasDerivAt γ (0, q.2) 1 := by
    have hL : HasDerivAt γ (L 1) 1 :=
      ((L.hasFDerivAt (x := (1 : ℂ))).const_add (q.1, (0 : F1Coord))).hasDerivAt
    have hL1 : L 1 = (0, q.2) := by simp [L]
    rwa [hL1] at hL
  have hcomp : HasDerivAt (fun c : ℂ => f (γ c)) (fderiv ℂ f q (0, q.2)) 1 := by
    have hγ1 : q = γ 1 := by rw [hγ_eq 1, one_smul]
    exact (hf q hq).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 1 hγ hγ1
  have heq : (fun c : ℂ => f (γ c)) =ᶠ[𝓝 (1 : ℂ)] fun c : ℂ => c ^ d * f q := by
    filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with c hc
    rw [hγ_eq c]
    exact hh q hq c hc
  have hpow : HasDerivAt (fun c : ℂ => c ^ d * f q) ((d : ℂ) * f q) 1 := by
    have hz := hasDerivAt_zpow d (1 : ℂ) (Or.inl one_ne_zero)
    simpa only [one_zpow, mul_one] using hz.mul_const (f q)
  have hval : fderiv ℂ f q (0, q.2) = (d : ℂ) * f q := by
    rw [← hcomp.deriv, heq.deriv_eq, hpow.deriv]
  have hdecomp : (0, q.2) = ∑ i : Fin 3, q.2 i • s1DirP i := by
    ext j
    · change (0 : ℂ) = (∑ i : Fin 3, q.2 i • s1DirP i).1 j
      rw [Prod.fst_sum, Finset.sum_apply]
      exact (Finset.sum_eq_zero fun i _ => by simp [s1DirP]).symm
    · change q.2 j = (∑ i : Fin 3, q.2 i • s1DirP i).2 j
      rw [Prod.snd_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single j]
      · simp [s1DirP]
      · intro i _ hij; simp [s1DirP, Pi.single_eq_of_ne (Ne.symm hij)]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
  rw [← hval, hdecomp, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

/-- Iterated directional derivative along `v` equals 1D `iteratedDeriv` along `z ↦ q + z • v`. -/
private theorem s1DirD_iter_eq_iteratedDeriv (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt}
    (hU : IsOpen U) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ q ∈ U, (s1DirD v)^[n] f q = iteratedDeriv n (fun z : ℂ => f (q + z • v)) 0 := by
  induction n generalizing f with
  | zero =>
    intro q _
    simp
  | succ n ih =>
    intro q hq
    rw [Function.iterate_succ_apply, iteratedDeriv_succ']
    have hev : (fun z : ℂ => deriv (fun w : ℂ => f (q + w • v)) z) =ᶠ[𝓝 (0 : ℂ)]
        fun z : ℂ => s1DirD v f (q + z • v) := by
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
    exact ih (s1DirD_analyticOnNhd v hf) q hq

/-! ### 1D Cauchy Bound and 6D Polydisc Cauchy Bound -/

private theorem s1Cauchy_1D_dir (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) {q : F1PhasePt} {r M : ℝ}
    (hr : 0 < r)
    (hsub : ∀ z ∈ Metric.closedBall (0 : ℂ) r, q + z • v ∈ U)
    (hb : ∀ z ∈ Metric.closedBall (0 : ℂ) r, ‖f (q + z • v)‖ ≤ M) :
    ‖(s1DirD v)^[n] f q‖ ≤ M * (n.factorial : ℝ) / r ^ n := by
  have hq : q ∈ U := by
    have := hsub 0 (Metric.mem_closedBall_self hr.le)
    simpa using this
  have heq := s1DirD_iter_eq_iteratedDeriv v n hU hf q hq
  rw [heq]
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => f (q + z • v)) (Metric.closedBall 0 r) := by
    intro z hz
    have hL : HasDerivAt (fun w : ℂ => q + w • v) v z := by
      let M : ℂ →L[ℂ] F1PhasePt := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v
      have hM : HasDerivAt (fun w : ℂ => q + M w) (M 1) z :=
        ((M.hasFDerivAt (x := z)).const_add q).hasDerivAt
      have hMeq : (fun w : ℂ => q + M w) = fun w : ℂ => q + w • v := funext fun w => by simp [M]
      have hM1 : M 1 = v := by simp [M]
      rwa [hMeq, hM1] at hM
    exact ((hf _ (hsub z hz)).differentiableAt.hasFDerivAt.comp_hasDerivAt z hL).differentiableAt.differentiableWithinAt
  have hd : DiffContOnCl ℂ (fun z : ℂ => f (q + z • v)) (Metric.ball 0 r) :=
    hdiff.diffContOnCl_ball subset_rfl
  have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hd
    (fun z hz => hb z (Metric.sphere_subset_closedBall hz))
  simpa only [mul_div_assoc, mul_comm (n.factorial : ℝ)] using hbound

/-- 6D Polydisc Cauchy estimate for mixed multiindex derivatives `∂_p^β ∂_y^α f`. -/
private theorem s1Cauchy_6D {U : Set F1PhasePt} (hU : IsOpen U) {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) {q : F1PhasePt} {rY rP M : ℝ}
    (hrY : 0 < rY) (hrP : 0 < rP) (hM : 0 ≤ M)
    (hsub : Metric.closedBall q.1 rY ×ˢ Metric.closedBall q.2 rP ⊆ U)
    (hb : ∀ z ∈ Metric.closedBall q.1 rY ×ˢ Metric.closedBall q.2 rP, ‖f z‖ ≤ M)
    (α β : Fin 3 → ℕ) :
    ‖f1IterP β (f1IterY α f) q‖ ≤
      M * (f1MultiFact α : ℝ) * (f1MultiFact β : ℝ) /
        (rY ^ (α 0 + α 1 + α 2) * rP ^ (β 0 + β 1 + β 2)) := by
  have hstepY : ∀ (i : Fin 3) (S : Set F1PhasePt) (g : F1PhasePt → ℂ) (C : ℝ) (n : ℕ),
      AnalyticOnNhd ℂ g U →
      (∀ w ∈ S, ∀ z ∈ Metric.closedBall (0 : ℂ) rY,
        w + z • s1DirY i ∈ U ∧ ‖g (w + z • s1DirY i)‖ ≤ C) →
      ∀ w ∈ S, ‖(f1DY i)^[n] g w‖ ≤ C * (n.factorial : ℝ) / rY ^ n := fun i S g C n hg hSw w hw =>
    s1Cauchy_1D_dir (s1DirY i) n hU hg hrY (fun z hz => (hSw w hw z hz).1)
      (fun z hz => (hSw w hw z hz).2)
  have hstepP : ∀ (i : Fin 3) (S : Set F1PhasePt) (g : F1PhasePt → ℂ) (C : ℝ) (n : ℕ),
      AnalyticOnNhd ℂ g U →
      (∀ w ∈ S, ∀ z ∈ Metric.closedBall (0 : ℂ) rP,
        w + z • s1DirP i ∈ U ∧ ‖g (w + z • s1DirP i)‖ ≤ C) →
      ∀ w ∈ S, ‖(f1DP i)^[n] g w‖ ≤ C * (n.factorial : ℝ) / rP ^ n := fun i S g C n hg hSw w hw =>
    s1Cauchy_1D_dir (s1DirP i) n hU hg hrP (fun z hz => (hSw w hw z hz).1)
      (fun z hz => (hSw w hw z hz).2)
  -- Nested slices fixing coordinates one by one:
  let S0 : Set F1PhasePt := {w | w.1 0 = q.1 0 ∧ ‖w.1 1 - q.1 1‖ ≤ rY ∧ ‖w.1 2 - q.1 2‖ ≤ rY ∧
    w.2 ∈ Metric.closedBall q.2 rP}
  let S1 : Set F1PhasePt := {w | w.1 0 = q.1 0 ∧ w.1 1 = q.1 1 ∧ ‖w.1 2 - q.1 2‖ ≤ rY ∧
    w.2 ∈ Metric.closedBall q.2 rP}
  let S2 : Set F1PhasePt := {w | w.1 = q.1 ∧ w.2 ∈ Metric.closedBall q.2 rP}
  let S3 : Set F1PhasePt := {w | w.1 = q.1 ∧ w.2 0 = q.2 0 ∧ ‖w.2 1 - q.2 1‖ ≤ rP ∧
    ‖w.2 2 - q.2 2‖ ≤ rP}
  let S4 : Set F1PhasePt := {w | w.1 = q.1 ∧ w.2 0 = q.2 0 ∧ w.2 1 = q.2 1 ∧
    ‖w.2 2 - q.2 2‖ ≤ rP}
  have hmemBallY : ∀ (w : F1PhasePt),
      ‖w.1 0 - q.1 0‖ ≤ rY → ‖w.1 1 - q.1 1‖ ≤ rY → ‖w.1 2 - q.1 2‖ ≤ rY →
      w.1 ∈ Metric.closedBall q.1 rY := by
    intro w h0 h1 h2
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hrY.le]
    intro j; fin_cases j <;> simpa [Pi.sub_apply]
  have hmemBallP : ∀ (w : F1PhasePt),
      ‖w.2 0 - q.2 0‖ ≤ rP → ‖w.2 1 - q.2 1‖ ≤ rP → ‖w.2 2 - q.2 2‖ ≤ rP →
      w.2 ∈ Metric.closedBall q.2 rP := by
    intro w h0 h1 h2
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hrP.le]
    intro j; fin_cases j <;> simpa [Pi.sub_apply]
  have hY0 : ∀ w ∈ S0, ‖(f1DY 0)^[α 0] f w‖ ≤ M * ((α 0).factorial : ℝ) / rY ^ (α 0) := by
    refine hstepY 0 S0 f M (α 0) hf fun w hw z hz => ?_
    have hz' : ‖z‖ ≤ rY := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hw_mem : w + z • s1DirY 0 ∈ Metric.closedBall q.1 rY ×ˢ Metric.closedBall q.2 rP := by
      refine ⟨hmemBallY _ ?_ ?_ ?_, ?_⟩
      · simp [s1DirY, hw.1, hz']
      · simp [s1DirY, hw.2.1]
      · simp [s1DirY, hw.2.2.1]
      · simpa [s1DirY] using hw.2.2.2
    exact ⟨hsub hw_mem, hb _ hw_mem⟩
  have hY1 : ∀ w ∈ S1, ‖(f1DY 1)^[α 1] ((f1DY 0)^[α 0] f) w‖ ≤
      (M * ((α 0).factorial : ℝ) / rY ^ (α 0)) * ((α 1).factorial : ℝ) / rY ^ (α 1) := by
    refine hstepY 1 S1 _ _ (α 1) (s1DirD_iter_analyticOnNhd (s1DirY 0) (α 0) hf) fun w hw z hz => ?_
    have hz' : ‖z‖ ≤ rY := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hwS0 : w + z • s1DirY 1 ∈ S0 := by
      refine ⟨by simp [s1DirY, hw.1], by simp [s1DirY, hw.2.1, hz'],
        by simp [s1DirY, hw.2.2.1], by simpa [s1DirY] using hw.2.2.2⟩
    have hwU : w + z • s1DirY 1 ∈ U := hsub ⟨hmemBallY _ (by simp [hwS0.1, hrY.le])
      hwS0.2.1 hwS0.2.2.1, hwS0.2.2.2⟩
    exact ⟨hwU, hY0 _ hwS0⟩
  have hY2 : ∀ w ∈ S2, ‖f1IterY α f w‖ ≤
      ((M * ((α 0).factorial : ℝ) / rY ^ (α 0)) * ((α 1).factorial : ℝ) / rY ^ (α 1)) *
        ((α 2).factorial : ℝ) / rY ^ (α 2) := by
    refine hstepY 2 S2 _ _ (α 2)
      (s1DirD_iter_analyticOnNhd (s1DirY 1) (α 1) (s1DirD_iter_analyticOnNhd (s1DirY 0) (α 0) hf)) fun w hw z hz => ?_
    have hz' : ‖z‖ ≤ rY := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hwS1 : w + z • s1DirY 2 ∈ S1 := by
      refine ⟨by simp [s1DirY, hw.1], by simp [s1DirY, hw.1], by simp [s1DirY, hw.1, hz'],
        by simpa [s1DirY] using hw.2⟩
    have hwU : w + z • s1DirY 2 ∈ U := hsub ⟨hmemBallY _ (by simp [hwS1.1, hrY.le])
      (by simp [hwS1.2.1, hrY.le]) hwS1.2.2.1, hwS1.2.2.2⟩
    exact ⟨hwU, hY1 _ hwS1⟩
  have hP0 : ∀ w ∈ S3, ‖(f1DP 0)^[β 0] (f1IterY α f) w‖ ≤
      (((M * ((α 0).factorial : ℝ) / rY ^ (α 0)) * ((α 1).factorial : ℝ) / rY ^ (α 1)) *
        ((α 2).factorial : ℝ) / rY ^ (α 2)) * ((β 0).factorial : ℝ) / rP ^ (β 0) := by
    refine hstepP 0 S3 _ _ (β 0) (s1IterY_analyticOnNhd α hf) fun w hw z hz => ?_
    have hz' : ‖z‖ ≤ rP := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hwS2 : w + z • s1DirP 0 ∈ S2 := by
      refine ⟨by simpa [s1DirP] using hw.1, hmemBallP _ (by simp [s1DirP, hw.2.1, hz'])
        (by simp [s1DirP, hw.2.2.1]) (by simp [s1DirP, hw.2.2.2])⟩
    have hwU : w + z • s1DirP 0 ∈ U := hsub ⟨by rw [hwS2.1]; exact Metric.mem_closedBall_self hrY.le, hwS2.2⟩
    exact ⟨hwU, hY2 _ hwS2⟩
  have hP1 : ∀ w ∈ S4, ‖(f1DP 1)^[β 1] ((f1DP 0)^[β 0] (f1IterY α f)) w‖ ≤
      ((((M * ((α 0).factorial : ℝ) / rY ^ (α 0)) * ((α 1).factorial : ℝ) / rY ^ (α 1)) *
        ((α 2).factorial : ℝ) / rY ^ (α 2)) * ((β 0).factorial : ℝ) / rP ^ (β 0)) *
        ((β 1).factorial : ℝ) / rP ^ (β 1) := by
    refine hstepP 1 S4 _ _ (β 1)
      (s1DirD_iter_analyticOnNhd (s1DirP 0) (β 0) (s1IterY_analyticOnNhd α hf)) fun w hw z hz => ?_
    have hz' : ‖z‖ ≤ rP := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hwS3 : w + z • s1DirP 1 ∈ S3 := by
      refine ⟨by simpa [s1DirP] using hw.1, by simp [s1DirP, hw.2.1],
        by simp [s1DirP, hw.2.2.1, hz'], by simp [s1DirP, hw.2.2.2]⟩
    have hwU : w + z • s1DirP 1 ∈ U :=
      hsub ⟨by rw [hwS3.1]; exact Metric.mem_closedBall_self hrY.le,
        hmemBallP _ (by simp [hwS3.2.1, hrP.le]) hwS3.2.2.1 hwS3.2.2.2⟩
    exact ⟨hwU, hP0 _ hwS3⟩
  have hP2 : ‖f1IterP β (f1IterY α f) q‖ ≤
      (((((M * ((α 0).factorial : ℝ) / rY ^ (α 0)) * ((α 1).factorial : ℝ) / rY ^ (α 1)) *
        ((α 2).factorial : ℝ) / rY ^ (α 2)) * ((β 0).factorial : ℝ) / rP ^ (β 0)) *
        ((β 1).factorial : ℝ) / rP ^ (β 1)) * ((β 2).factorial : ℝ) / rP ^ (β 2) := by
    refine hstepP 2 {q} _ _ (β 2)
      (s1DirD_iter_analyticOnNhd (s1DirP 1) (β 1) (s1DirD_iter_analyticOnNhd (s1DirP 0) (β 0) (s1IterY_analyticOnNhd α hf)))
      (fun w hw z hz => ?_) q rfl
    have hwq : w = q := Set.mem_singleton_iff.mp hw
    rw [hwq]
    have hz' : ‖z‖ ≤ rP := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hqS4 : q + z • s1DirP 2 ∈ S4 := by
      refine ⟨by simp [s1DirP], by simp [s1DirP], by simp [s1DirP], by simp [s1DirP, hz']⟩
    have hqU : q + z • s1DirP 2 ∈ U :=
      hsub ⟨by rw [hqS4.1]; exact Metric.mem_closedBall_self hrY.le,
        hmemBallP _ (by simp [hqS4.2.1, hrP.le]) (by simp [hqS4.2.2.1, hrP.le]) hqS4.2.2.2⟩
    exact ⟨hqU, hP1 _ hqS4⟩
  have hEq : (((((M * ((α 0).factorial : ℝ) / rY ^ (α 0)) * ((α 1).factorial : ℝ) / rY ^ (α 1)) *
        ((α 2).factorial : ℝ) / rY ^ (α 2)) * ((β 0).factorial : ℝ) / rP ^ (β 0)) *
        ((β 1).factorial : ℝ) / rP ^ (β 1)) * ((β 2).factorial : ℝ) / rP ^ (β 2) =
      M * (f1MultiFact α : ℝ) * (f1MultiFact β : ℝ) /
        (rY ^ (α 0 + α 1 + α 2) * rP ^ (β 0 + β 1 + β 2)) := by
    have hY0ne : rY ≠ 0 := hrY.ne'
    have hP0ne : rP ≠ 0 := hrP.ne'
    unfold f1MultiFact
    push_cast
    rw [pow_add, pow_add, pow_add, pow_add]
    field_simp [hY0ne, hP0ne]
  have _ := hM
  linarith

/-- Compact thickening inside an open set `U ⊆ F1PhasePt`: produces uniform polydisc buffer `r > 0`
and a compact superset `K' ⊆ U` containing `closedBall q.1 r ×ˢ closedBall q.2 r` for all `q ∈ K`. -/
private theorem s1Compact_polydisc_buffer {U K : Set F1PhasePt} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (r : ℝ) (K' : Set F1PhasePt), 0 < r ∧ IsCompact K' ∧ K' ⊆ U ∧
      ∀ q ∈ K, Metric.closedBall q.1 r ×ˢ Metric.closedBall q.2 r ⊆ K' := by
  have hex : ∀ q ∈ K, ∃ r : ℝ, 0 < r ∧
      Metric.closedBall q.1 (2 * r) ×ˢ Metric.closedBall q.2 (2 * r) ⊆ U := by
    intro q hq
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU q (hKU hq)
    refine ⟨ε / 4, by linarith, fun z hz => hball ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    have hz1 : dist z.1 q.1 ≤ 2 * (ε / 4) := Metric.mem_closedBall.mp hz.1
    have hz2 : dist z.2 q.2 ≤ 2 * (ε / 4) := Metric.mem_closedBall.mp hz.2
    exact ⟨by linarith, by linarith⟩
  choose r_of hr_pos hr_sub using hex
  have hcov : K ⊆ ⋃ q : K, Metric.ball q.1.1 (r_of q.1 q.2) ×ˢ Metric.ball q.1.2 (r_of q.1 q.2) := by
    intro q hq
    exact Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hr_pos q hq), Metric.mem_ball_self (hr_pos q hq)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun q : K => Metric.ball q.1.1 (r_of q.1 q.2) ×ˢ Metric.ball q.1.2 (r_of q.1 q.2))
    (fun _ => Metric.isOpen_ball.prod Metric.isOpen_ball) hcov
  by_cases hsEmpty : s = ∅
  · refine ⟨1, ∅, one_pos, isCompact_empty, Set.empty_subset U, fun q hq => ?_⟩
    have hq' := hs hq
    simp [hsEmpty] at hq'
  · have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hsEmpty
    let rMin : ℝ := s.inf' hne (fun q => r_of q.1 q.2)
    have hrMin : 0 < rMin := (Finset.lt_inf'_iff hne).mpr fun q _ => hr_pos q.1 q.2
    let K' : Set F1PhasePt :=
      ⋃ q ∈ s, Metric.closedBall q.1.1 (2 * r_of q.1 q.2) ×ˢ Metric.closedBall q.1.2 (2 * r_of q.1 q.2)
    have hK'comp : IsCompact K' :=
      s.isCompact_biUnion fun q _ => (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    have hK'sub : K' ⊆ U := by
      intro z hz
      simp only [K', Set.mem_iUnion] at hz
      obtain ⟨q, _, hzq⟩ := hz
      exact hr_sub q.1 q.2 hzq
    refine ⟨rMin, K', hrMin, hK'comp, hK'sub, fun q hq z hz => ?_⟩
    have hqcov := hs hq
    simp only [Set.mem_iUnion] at hqcov
    obtain ⟨q₀, hq₀s, hq₀1, hq₀2⟩ := hqcov
    have hrle : rMin ≤ r_of q₀.1 q₀.2 := Finset.inf'_le (fun q : K => r_of q.1 q.2) hq₀s
    simp only [K', Set.mem_iUnion]
    refine ⟨q₀, hq₀s, ?_, ?_⟩
    · rw [Metric.mem_closedBall]
      have d1 : dist z.1 q.1 ≤ rMin := Metric.mem_closedBall.mp hz.1
      have d2 : dist q.1 q₀.1.1 < r_of q₀.1 q₀.2 := Metric.mem_ball.mp hq₀1
      linarith [dist_triangle z.1 q.1 q₀.1.1]
    · rw [Metric.mem_closedBall]
      have d1 : dist z.2 q.2 ≤ rMin := Metric.mem_closedBall.mp hz.2
      have d2 : dist q.2 q₀.1.2 < r_of q₀.1 q₀.2 := Metric.mem_ball.mp hq₀2
      linarith [dist_triangle z.2 q.2 q₀.1.2]

/-- Multiindex factorial bound `α! ≤ |α|!` and count of 3-variable multiindices `(k+1)(k+2)/2 ≤ 3^k`. -/
private theorem s1MultiFact_le_len_fact (α : Fin 3 → ℕ) :
    f1MultiFact α ≤ (α 0 + α 1 + α 2).factorial := by
  unfold f1MultiFact
  have h1 : (α 0).factorial * (α 1).factorial ≤ (α 0 + α 1).factorial :=
    Nat.factorial_mul_factorial_dvd_factorial_add (α 0) (α 1) |> Nat.le_of_dvd (Nat.factorial_pos _)
  have h2 : (α 0 + α 1).factorial * (α 2).factorial ≤ (α 0 + α 1 + α 2).factorial :=
    Nat.factorial_mul_factorial_dvd_factorial_add (α 0 + α 1) (α 2) |>
      Nat.le_of_dvd (Nat.factorial_pos _)
  exact le_trans (Nat.mul_le_mul_right _ h1) h2

private theorem s1Fact_mul_le (a b : ℕ) : a.factorial * b.factorial ≤ (a + b).factorial :=
  Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add a b)

private theorem s1MultiSum_count_le (k : ℕ) :
    ∑ a0 ∈ Finset.range (k + 1), (k + 1 - a0 : ℝ) ≤ (3 : ℝ) ^ k := by
  have hsum : ∑ a0 ∈ Finset.range (k + 1), (k + 1 - a0 : ℝ) = ((k + 1) * (k + 2) : ℝ) / 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ']
      have hterm : ∀ x ∈ Finset.range (k + 1), (((k + 1 : ℕ) : ℝ) + 1 - ((x + 1 : ℕ) : ℝ)) =
          ((k : ℝ) + 1 - (x : ℝ)) := fun x _ => by push_cast; ring
      rw [Finset.sum_congr rfl hterm, ih]
      push_cast
      ring
  rw [hsum]
  have hnat : ∀ n : ℕ, (n + 1) * (n + 2) ≤ 2 * 3 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      cases n with
      | zero => norm_num
      | succ m =>
        have h3 : (m + 3) * (m + 4) ≤ 3 * ((m + 2) * (m + 3)) := by nlinarith
        calc
          (m + 1 + 1 + 1) * (m + 1 + 1 + 2) = (m + 3) * (m + 4) := by ring
          _ ≤ 3 * ((m + 2) * (m + 3)) := h3
          _ ≤ 3 * (2 * 3 ^ (m + 1)) := Nat.mul_le_mul_left 3 (by simpa [Nat.add_assoc] using ih)
          _ = 2 * 3 ^ (m + 1 + 1) := by ring
  have hreal : ((k + 1) * (k + 2) : ℝ) ≤ 2 * (3 : ℝ) ^ k := by exact_mod_cast hnat k
  linarith

private theorem s1MultiSum_norm_le (k : ℕ) (g : (Fin 3 → ℕ) → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hg : ∀ α : Fin 3 → ℕ, α 0 + α 1 + α 2 = k → ‖g α‖ ≤ B) :
    ‖f1MultiSum k g‖ ≤ (3 : ℝ) ^ k * B := by
  unfold f1MultiSum
  calc
    ‖∑ a0 ∈ Finset.range (k + 1), ∑ a1 ∈ Finset.range (k + 1 - a0), g ![a0, a1, k - a0 - a1]‖
        ≤ ∑ a0 ∈ Finset.range (k + 1),
            ‖∑ a1 ∈ Finset.range (k + 1 - a0), g ![a0, a1, k - a0 - a1]‖ := norm_sum_le _ _
    _ ≤ ∑ a0 ∈ Finset.range (k + 1),
            ∑ a1 ∈ Finset.range (k + 1 - a0), ‖g ![a0, a1, k - a0 - a1]‖ :=
          Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ ∑ a0 ∈ Finset.range (k + 1), ∑ _a1 ∈ Finset.range (k + 1 - a0), B := by
          refine Finset.sum_le_sum fun a0 ha0 => Finset.sum_le_sum fun a1 ha1 => ?_
          have h0 : a0 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
          have h1 : a1 ≤ k - a0 := Nat.lt_succ_iff.mp (by
            have := Finset.mem_range.mp ha1; omega)
          refine hg ![a0, a1, k - a0 - a1] ?_
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          omega
    _ = (∑ a0 ∈ Finset.range (k + 1), (k + 1 - a0 : ℝ)) * B := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun a0 ha0 => ?_
          have h0 : a0 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    _ ≤ (3 : ℝ) ^ k * B := mul_le_mul_of_nonneg_right (s1MultiSum_count_le k) hB

/-! ### Part C: Normal Symbol Algebra, Formal Adjoint, Weyl Conversion, Skew Lift, and Sources -/

private theorem s1MultiSum_eq_triple (k : ℕ) (g : (Fin 3 → ℕ) → ℂ) :
    f1MultiSum k g =
      ∑ a0 ∈ Finset.range (k + 1),
        ∑ a1 ∈ Finset.range (k + 1),
          ∑ a2 ∈ Finset.range (k + 1),
            if a0 + a1 + a2 = k then g ![a0, a1, a2] else 0 := by
  unfold f1MultiSum
  refine Finset.sum_congr rfl fun a0 ha0 => ?_
  have h0 : a0 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
  have hinner : ∀ a1 ∈ Finset.range (k + 1),
      (∑ a2 ∈ Finset.range (k + 1), if a0 + a1 + a2 = k then g ![a0, a1, a2] else 0) =
        if a1 < k + 1 - a0 then g ![a0, a1, k - a0 - a1] else 0 := by
    intro a1 _
    by_cases h1 : a1 < k + 1 - a0
    · rw [ite_eq_left (h1)]
      have hmem : k - a0 - a1 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (k - a0 - a1)]
      · rw [ite_eq_left ((by omega))]
      · intro b _ hb
        rw [ite_eq_right (fun h => absurd (by omega) hb)]
      · intro hnot; exact absurd hmem hnot
    · rw [ite_eq_right (fun h => absurd h h1)]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [ite_eq_right (fun h => by omega)]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext a1
  simp only [Finset.mem_range, Finset.mem_filter]
  omega

private theorem s1MultiSum_zero (g : (Fin 3 → ℕ) → ℂ) :
    f1MultiSum 0 g = g ![0, 0, 0] := by
  simp [f1MultiSum]

private theorem s1MultiSum_one (g : (Fin 3 → ℕ) → ℂ) :
    f1MultiSum 1 g = g ![1, 0, 0] + g ![0, 1, 0] + g ![0, 0, 1] := by
  simp only [f1MultiSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  ring

private theorem s1DropProd_one_left {U : Set F1PhasePt} (P : F1DropSym) (k : ℕ)
    {q : F1PhasePt} (_hq : q ∈ U) :
    f1DropProd f1DropOne P k q.1 q.2 = P k q.1 q.2 := by
  unfold f1DropProd
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.sub_zero]
    rw [Finset.sum_eq_single k]
    · rw [Nat.sub_self, s1MultiSum_zero]
      simp [f1MultiFact, f1IterP, f1IterY, f1Piece, f1DropOne]
    · intro s hs hsk
      have hsk' : s < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) hsk
      rw [s1MultiSum_eq_triple]
      refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ =>
        Finset.sum_eq_zero fun a2 _ => ?_
      split_ifs with h
      · have hpos : ¬ (a0 = 0 ∧ a1 = 0 ∧ a2 = 0) := by omega
        have hp : f1Piece f1DropOne 0 = fun _ => (1 : ℂ) := rfl
        rw [hp, s1IterP_const]
        simp [hpos]
      · rfl
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hnot
  · intro r _ hr0
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [s1MultiSum_eq_triple]
    refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ =>
      Finset.sum_eq_zero fun a2 _ => ?_
    split_ifs
    · have hp : f1Piece f1DropOne r = fun _ => (0 : ℂ) := by
        ext z; simp [f1Piece, f1DropOne, hr0]
      rw [hp, s1IterP_const]
      split_ifs <;> ring
    · rfl
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) hnot

private theorem s1DropProd_one_right {U : Set F1PhasePt} (P : F1DropSym) (k : ℕ)
    {q : F1PhasePt} (_hq : q ∈ U) :
    f1DropProd P f1DropOne k q.1 q.2 = P k q.1 q.2 := by
  unfold f1DropProd
  rw [Finset.sum_eq_single k]
  · have hk1 : k + 1 - k = 1 := by omega
    rw [hk1]
    simp only [Finset.sum_range_one, Nat.sub_self, s1MultiSum_zero]
    simp [f1MultiFact, f1IterP, f1IterY, f1Piece, f1DropOne]
  · intro r hr hrk
    have hrk' : r < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hrk
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [s1MultiSum_eq_triple]
    refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ =>
      Finset.sum_eq_zero fun a2 _ => ?_
    split_ifs with h
    · by_cases hs0 : s = 0
      · subst hs0
        have hpos : ¬ (a0 = 0 ∧ a1 = 0 ∧ a2 = 0) := by omega
        have hq1 : f1Piece f1DropOne 0 = fun _ => (1 : ℂ) := rfl
        rw [hq1, s1IterY_const]
        simp [hpos]
      · have hq0 : f1Piece f1DropOne s = fun _ => (0 : ℂ) := by
          ext z; simp [f1Piece, f1DropOne, hs0]
        rw [hq0, s1IterY_const]
        split_ifs <;> ring
    · rfl
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hnot

/-- Normal product preserves termwise analyticity and homogeneity. -/
private theorem s1DropProd_analytic_homog {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    (m n : ℤ) {P Q : F1DropSym}
    (hP : ∀ r, AnalyticOnNhd ℂ (f1Piece P r) U ∧ f1IsHomog (m - r) U (f1Piece P r))
    (hQ : ∀ s, AnalyticOnNhd ℂ (f1Piece Q s) U ∧ f1IsHomog (n - s) U (f1Piece Q s)) :
    ∀ k, AnalyticOnNhd ℂ (f1Piece (f1DropProd P Q) k) U ∧
      f1IsHomog (m + n - k) U (f1Piece (f1DropProd P Q) k) := by
  intro k
  constructor
  · change AnalyticOnNhd ℂ (fun q : F1PhasePt =>
      ∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (k + 1 - r),
        ∑ a0 ∈ Finset.range (k - r - s + 1), ∑ a1 ∈ Finset.range (k - r - s + 1 - a0),
          ((f1MultiFact ![a0, a1, k - r - s - a0 - a1] : ℂ))⁻¹ *
            f1IterP ![a0, a1, k - r - s - a0 - a1] (f1Piece P r) q *
            f1IterY ![a0, a1, k - r - s - a0 - a1] (f1Piece Q s) q) U
    refine Finset.analyticOnNhd_fun_sum _ fun r _ => Finset.analyticOnNhd_fun_sum _ fun s _ =>
      Finset.analyticOnNhd_fun_sum _ fun a0 _ => Finset.analyticOnNhd_fun_sum _ fun a1 _ => ?_
    exact (analyticOnNhd_const.mul (s1IterP_analyticOnNhd _ (hP r).1)).mul
      (s1IterY_analyticOnNhd _ (hQ s).1)
  · intro q hq c hc
    change f1DropProd P Q k q.1 (c • q.2) = c ^ (m + n - k) * f1DropProd P Q k q.1 q.2
    unfold f1DropProd f1MultiSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a0 ha0 => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a1 ha1 => ?_
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hsr : s ≤ k - r := by have := Finset.mem_range.mp hs; omega
    have ha0' : a0 ≤ k - r - s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
    have ha1' : a1 ≤ k - r - s - a0 := by have := Finset.mem_range.mp ha1; omega
    let α : Fin 3 → ℕ := ![a0, a1, k - r - s - a0 - a1]
    have hlen : α 0 + α 1 + α 2 = k - r - s := by
      simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
    have hp := s1IterP_homog α (m - r) hU hUc (hP r).1 (hP r).2 q hq c hc
    have hqh := s1IterY_homog α (n - s) hU hUc (hQ s).1 (hQ s).2 q hq c hc
    dsimp only
    dsimp only [α] at hp hqh
    rw [hp, hqh]
    have hexp : (m - (r : ℤ) - ((α 0 + α 1 + α 2 : ℕ) : ℤ)) + (n - (s : ℤ)) = m + n - (k : ℤ) := by
      rw [hlen]
      omega
    have hz : c ^ (m - (r : ℤ) - ((α 0 + α 1 + α 2 : ℕ) : ℤ)) * c ^ (n - (s : ℤ)) =
        c ^ (m + n - (k : ℤ)) := by
      rw [← zpow_add₀ hc, hexp]
    calc
      ((f1MultiFact α : ℂ))⁻¹ * (c ^ (m - (r : ℤ) - ((α 0 + α 1 + α 2 : ℕ) : ℤ)) *
          f1IterP α (f1Piece P r) q) * (c ^ (n - (s : ℤ)) * f1IterY α (f1Piece Q s) q)
          = (c ^ (m - (r : ℤ) - ((α 0 + α 1 + α 2 : ℕ) : ℤ)) * c ^ (n - (s : ℤ))) *
            (((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece P r) q * f1IterY α (f1Piece Q s) q) := by
            ring
      _ = c ^ (m + n - (k : ℤ)) *
            (((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece P r) q * f1IterY α (f1Piece Q s) q) := by
            rw [hz]

/-- Normal product preserves Gevrey-1 analytic bounds on every compact `K ⊆ U`. -/
private theorem s1DropProd_isAnalytic {U : Set F1PhasePt} (m n : ℤ) {P Q : F1DropSym}
    (hP : f1DropIsAnalytic m U P) (hQ : f1DropIsAnalytic n U Q) :
    f1DropIsAnalytic (m + n) U (f1DropProd P Q) := by
  refine ⟨hP.1, hP.2.1, s1DropProd_analytic_homog hP.1 hP.2.1 m n hP.2.2.1 hQ.2.2.1, ?_⟩
  intro K hK hKU
  obtain ⟨ρ, K', hρ, hK', hK'U, hbuf⟩ := s1Compact_polydisc_buffer hP.1 hK hKU
  obtain ⟨MP, AP, hMP, hAP, hbP⟩ := hP.2.2.2 K' hK' hK'U
  obtain ⟨MQ, AQ, hMQ, hAQ, hbQ⟩ := hQ.2.2.2 K' hK' hK'U
  let A : ℝ := 3 * max (max AP AQ) (3 / ρ ^ 2)
  have hApos : 0 < A := by
    have : 0 < max (max AP AQ) (3 / ρ ^ 2) := lt_of_lt_of_le hAP (le_trans (le_max_left _ _) (le_max_left _ _))
    linarith
  have hAPle : AP ≤ A / 3 := by
    change AP ≤ 3 * max (max AP AQ) (3 / ρ ^ 2) / 3
    have : AP ≤ max (max AP AQ) (3 / ρ ^ 2) := le_trans (le_max_left _ _) (le_max_left _ _)
    linarith
  have hAQle : AQ ≤ A / 3 := by
    change AQ ≤ 3 * max (max AP AQ) (3 / ρ ^ 2) / 3
    have : AQ ≤ max (max AP AQ) (3 / ρ ^ 2) := le_trans (le_max_right _ _) (le_max_left _ _)
    linarith
  have hρle : 3 / ρ ^ 2 ≤ A / 3 := by
    change 3 / ρ ^ 2 ≤ 3 * max (max AP AQ) (3 / ρ ^ 2) / 3
    have : 3 / ρ ^ 2 ≤ max (max AP AQ) (3 / ρ ^ 2) := le_max_right _ _
    linarith
  refine ⟨MP * MQ, A, mul_nonneg hMP hMQ, hApos, fun k q hq => ?_⟩
  have hqsub : Metric.closedBall q.1 ρ ×ˢ Metric.closedBall q.2 ρ ⊆ U :=
    (hbuf q hq).trans hK'U
  have hterm : ∀ r s : ℕ, r + s ≤ k →
      ‖f1MultiSum (k - r - s) fun α =>
        ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece P r) q * f1IterY α (f1Piece Q s) q‖ ≤
      MP * MQ * (A / 3) ^ k * (k.factorial : ℝ) := by
    intro r s hrs
    let d := k - r - s
    have hbound_α : ∀ α : Fin 3 → ℕ, α 0 + α 1 + α 2 = d →
        ‖((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece P r) q * f1IterY α (f1Piece Q s) q‖ ≤
          MP * MQ * AP ^ r * AQ ^ s * (1 / ρ ^ 2) ^ d * (k.factorial : ℝ) := by
      intro α hα
      have hPbound : ‖f1IterP α (f1Piece P r) q‖ ≤
          (MP * AP ^ r * (r.factorial : ℝ)) * (f1MultiFact α : ℝ) / ρ ^ d := by
        have h0 := s1Cauchy_6D hP.1 (hP.2.2.1 r).1 hρ hρ (by positivity) hqsub
          (fun z hz => hbP r z (hbuf q hq hz)) ![0, 0, 0] α
        have hIter0 : f1IterY ![0, 0, 0] (f1Piece P r) = f1Piece P r := rfl
        rw [hIter0, hα] at h0
        simpa [f1MultiFact] using h0
      have hQbound : ‖f1IterY α (f1Piece Q s) q‖ ≤
          (MQ * AQ ^ s * (s.factorial : ℝ)) * (f1MultiFact α : ℝ) / ρ ^ d := by
        have h0 := s1Cauchy_6D hP.1 (hQ.2.2.1 s).1 hρ hρ (by positivity) hqsub
          (fun z hz => hbQ s z (hbuf q hq hz)) α ![0, 0, 0]
        have hIter0 : f1IterP ![0, 0, 0] (f1IterY α (f1Piece Q s)) = f1IterY α (f1Piece Q s) := rfl
        rw [hIter0, hα] at h0
        simpa [f1MultiFact] using h0
      have hα_pos : (0 : ℝ) < (f1MultiFact α : ℝ) := by
        unfold f1MultiFact
        exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
          (Nat.factorial_pos _)
      have hfact_le : (r.factorial : ℝ) * (s.factorial : ℝ) * (f1MultiFact α : ℝ) ≤
          (k.factorial : ℝ) := by
        have h1 : f1MultiFact α ≤ d.factorial := by
          rw [← hα]; exact s1MultiFact_le_len_fact α
        have h2 : r.factorial * s.factorial * d.factorial ≤ k.factorial := by
          have ha := s1Fact_mul_le r s
          have hb := s1Fact_mul_le (r + s) d
          have hsum : r + s + d = k := by omega
          rw [hsum] at hb
          exact le_trans (Nat.mul_le_mul_right _ ha) hb
        exact_mod_cast le_trans (Nat.mul_le_mul_left _ h1) h2
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
      have h1 := mul_le_mul hPbound hQbound (norm_nonneg _) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hα_pos.le)
      have hsimp : (f1MultiFact α : ℝ)⁻¹ *
          ((MP * AP ^ r * (r.factorial : ℝ)) * (f1MultiFact α : ℝ) / ρ ^ d *
            ((MQ * AQ ^ s * (s.factorial : ℝ)) * (f1MultiFact α : ℝ) / ρ ^ d)) =
          MP * MQ * AP ^ r * AQ ^ s * (1 / ρ ^ 2) ^ d *
            ((r.factorial : ℝ) * (s.factorial : ℝ) * (f1MultiFact α : ℝ)) := by
        have hαne : (f1MultiFact α : ℝ) ≠ 0 := hα_pos.ne'
        have hρne : ρ ≠ 0 := hρ.ne'
        rw [one_div, inv_pow, ← pow_mul, mul_comm 2 d, pow_mul, sq]
        field_simp [hαne, hρne]
      rw [hsimp] at h2
      rw [mul_assoc]
      exact le_trans h2 (mul_le_mul_of_nonneg_left hfact_le (by positivity))
    have hms := s1MultiSum_norm_le d _ _ (by positivity) hbound_α
    have h3d : (3 : ℝ) ^ d * (MP * MQ * AP ^ r * AQ ^ s * (1 / ρ ^ 2) ^ d * (k.factorial : ℝ)) =
        MP * MQ * (AP ^ r * AQ ^ s * (3 / ρ ^ 2) ^ d) * (k.factorial : ℝ) := by
      rw [div_pow, div_pow, one_pow]
      ring
    rw [h3d] at hms
    have hpow_le : AP ^ r * AQ ^ s * (3 / ρ ^ 2) ^ d ≤ (A / 3) ^ k := by
      have hA3 : 0 ≤ A / 3 := by linarith
      have h1 : AP ^ r ≤ (A / 3) ^ r := pow_le_pow_left₀ hAP.le hAPle r
      have h2 : AQ ^ s ≤ (A / 3) ^ s := pow_le_pow_left₀ hAQ.le hAQle s
      have h3 : (3 / ρ ^ 2) ^ d ≤ (A / 3) ^ d := pow_le_pow_left₀ (by positivity) hρle d
      have hsum : r + s + d = k := by omega
      calc
        AP ^ r * AQ ^ s * (3 / ρ ^ 2) ^ d
            ≤ (A / 3) ^ r * (A / 3) ^ s * (A / 3) ^ d :=
              mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
                (by positivity) (by positivity)
        _ = (A / 3) ^ (r + s + d) := by rw [pow_add, pow_add]
        _ = (A / 3) ^ k := by rw [hsum]
    exact le_trans hms (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hMP hMQ)) (Nat.cast_nonneg _))
  unfold f1DropProd
  calc
    ‖∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (k + 1 - r),
        f1MultiSum (k - r - s) fun α =>
          ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece P r) q * f1IterY α (f1Piece Q s) q‖
        ≤ ∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (k + 1 - r),
            ‖f1MultiSum (k - r - s) fun α =>
              ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece P r) q * f1IterY α (f1Piece Q s) q‖ :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ r ∈ Finset.range (k + 1), ∑ _s ∈ Finset.range (k + 1 - r),
          (MP * MQ * (A / 3) ^ k * (k.factorial : ℝ)) := by
          refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun s hs => ?_
          have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hsr : s ≤ k - r := by have := Finset.mem_range.mp hs; omega
          exact hterm r s (by omega)
    _ = (∑ r ∈ Finset.range (k + 1), (k + 1 - r : ℝ)) *
          (MP * MQ * (A / 3) ^ k * (k.factorial : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    _ ≤ (3 : ℝ) ^ k * (MP * MQ * (A / 3) ^ k * (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right (s1MultiSum_count_le k) (by positivity)
    _ = MP * MQ * A ^ k * (k.factorial : ℝ) := by
          rw [div_pow]
          have h3ne : (3 : ℝ) ^ k ≠ 0 := by positivity
          field_simp [h3ne]

/-- Bounded 3-index multiindex type `Fin 3 → Fin (k + 1)` for clean symmetric reindexing. -/
private abbrev S1Idx (k : ℕ) := Fin 3 → Fin (k + 1)

private def s1IdxVal {k : ℕ} (a : S1Idx k) : Fin 3 → ℕ := fun i => (a i).1

private def s1IdxLen {k : ℕ} (a : S1Idx k) : ℕ := (a 0).1 + (a 1).1 + (a 2).1

private theorem s1MultiSum_eq_fintype {k m : ℕ} (hm : m ≤ k) (g : (Fin 3 → ℕ) → ℂ) :
    f1MultiSum m g = ∑ α : S1Idx k, if s1IdxLen α = m then g (s1IdxVal α) else 0 := by
  rw [s1MultiSum_eq_triple]
  have hshrink :
      (∑ a0 ∈ Finset.range (m + 1), ∑ a1 ∈ Finset.range (m + 1), ∑ a2 ∈ Finset.range (m + 1),
        if a0 + a1 + a2 = m then g ![a0, a1, a2] else 0) =
      ∑ a0 : Fin (k + 1), ∑ a1 : Fin (k + 1), ∑ a2 : Fin (k + 1),
        if a0.1 + a1.1 + a2.1 = m then g ![a0.1, a1.1, a2.1] else 0 := by
    have hfin : ∀ F : ℕ → ℂ, (∀ a > m, F a = 0) →
        ∑ a ∈ Finset.range (m + 1), F a = ∑ a : Fin (k + 1), F a.1 := by
      intro F hF
      rw [Fin.sum_univ_eq_sum_range F (k + 1)]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun a _ ha => ?_
      have ham : a > m := by simp [Finset.mem_range] at ha; omega
      exact hF a ham
    rw [hfin _ (fun a0 ha0 => Finset.sum_eq_zero fun a1 _ => Finset.sum_eq_zero fun a2 _ =>
      ite_eq_right fun h => by omega)]
    refine Finset.sum_congr rfl fun a0 _ => ?_
    rw [hfin _ (fun a1 ha1 => Finset.sum_eq_zero fun a2 _ => ite_eq_right fun h => by omega)]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    exact hfin _ (fun a2 ha2 => ite_eq_right fun h => by omega)
  rw [hshrink]
  let e : S1Idx k ≃ (Fin (k + 1) × Fin (k + 1)) × Fin (k + 1) :=
    { toFun := fun α => ((α 0, α 1), α 2)
      invFun := fun p => ![p.1.1, p.1.2, p.2]
      left_inv := fun α => by ext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv e _ _ fun α => ?_
  have he : e α = ((α 0, α 1), α 2) := rfl
  have hval : s1IdxVal α = ![(α 0).1, (α 1).1, (α 2).1] := by
    ext i; fin_cases i <;> rfl
  rw [he, hval]; rfl

private theorem s1DropProd_eq_fintype (P Q : F1DropSym) (k : ℕ) (q : F1PhasePt) :
    f1DropProd P Q k q.1 q.2 =
      ∑ r : Fin (k + 1), ∑ s : Fin (k + 1), ∑ α : S1Idx k,
        if r.1 + s.1 + s1IdxLen α = k then
          ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹ *
            f1IterP (s1IdxVal α) (f1Piece P r.1) q *
            f1IterY (s1IdxVal α) (f1Piece Q s.1) q
        else 0 := by
  unfold f1DropProd
  rw [← Fin.sum_univ_eq_sum_range _ (k + 1)]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hrk : r.1 ≤ k := Nat.lt_succ_iff.mp r.2
  have hinner :
      (∑ s ∈ Finset.range (k + 1 - r.1),
        f1MultiSum (k - r.1 - s) fun α =>
          ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece P r.1) q * f1IterY α (f1Piece Q s) q) =
      ∑ s : Fin (k + 1),
        if r.1 + s.1 ≤ k then
          ∑ α : S1Idx k, if s1IdxLen α = k - r.1 - s.1 then
            ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹ *
              f1IterP (s1IdxVal α) (f1Piece P r.1) q *
              f1IterY (s1IdxVal α) (f1Piece Q s.1) q
          else 0
        else 0 := by
    have h1 : ∀ s ∈ Finset.range (k + 1 - r.1),
        (f1MultiSum (k - r.1 - s) fun α =>
          ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece P r.1) q * f1IterY α (f1Piece Q s) q) =
        ∑ α : S1Idx k, if s1IdxLen α = k - r.1 - s then
          ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹ *
            f1IterP (s1IdxVal α) (f1Piece P r.1) q *
            f1IterY (s1IdxVal α) (f1Piece Q s) q
        else 0 := fun s _ => s1MultiSum_eq_fintype (by omega) _
    rw [Finset.sum_congr rfl h1]
    rw [Fin.sum_univ_eq_sum_range (fun s =>
      if r.1 + s ≤ k then
        ∑ α : S1Idx k, if s1IdxLen α = k - r.1 - s then
          ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹ *
            f1IterP (s1IdxVal α) (f1Piece P r.1) q *
            f1IterY (s1IdxVal α) (f1Piece Q s) q
        else 0
      else 0) (k + 1)]
    symm
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext s; simp only [Finset.mem_range, Finset.mem_filter]; omega
  rw [hinner]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hrs : r.1 + s.1 ≤ k
  · rw [ite_eq_left (hrs)]
    refine Finset.sum_congr rfl fun α _ => ?_
    have heq : (s1IdxLen α = k - r.1 - s.1) ↔ (r.1 + s.1 + s1IdxLen α = k) := by omega
    simp only [heq]
  · rw [ite_eq_right (fun h => absurd h hrs)]
    symm
    exact Finset.sum_eq_zero fun α _ => ite_eq_right fun h => by omega

private theorem s1IterP_mul_div_fintype {k : ℕ} (δ : S1Idx k) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    {q : F1PhasePt} (hq : q ∈ U) :
    ((f1MultiFact (s1IdxVal δ) : ℂ))⁻¹ * f1IterP (s1IdxVal δ) (fun w => f w * g w) q =
      ∑ β : S1Idx k, ∑ γ : S1Idx k,
        if s1IdxVal β + s1IdxVal γ = s1IdxVal δ then
          (((f1MultiFact (s1IdxVal β) : ℂ))⁻¹ * f1IterP (s1IdxVal β) f q) *
          (((f1MultiFact (s1IdxVal γ) : ℂ))⁻¹ * f1IterP (s1IdxVal γ) g q)
        else 0 := by
  rw [s1IterP_mul_div (s1IdxVal δ) hU hf hg hq]
  have h1d : ∀ (d : Fin (k + 1)) (F : ℕ → ℕ → ℂ),
      (∑ b ∈ Finset.range (d.1 + 1), F b (d.1 - b)) =
      ∑ b : Fin (k + 1), ∑ c : Fin (k + 1), if b.1 + c.1 = d.1 then F b.1 c.1 else 0 := by
    intro d F
    have hdk : d.1 ≤ k := Nat.lt_succ_iff.mp d.2
    have hsub : ∀ b : Fin (k + 1),
        (∑ c : Fin (k + 1), if b.1 + c.1 = d.1 then F b.1 c.1 else 0) =
          if b.1 ≤ d.1 then F b.1 (d.1 - b.1) else 0 := by
      intro b
      by_cases hbd : b.1 ≤ d.1
      · rw [ite_eq_left (hbd)]
        let c₀ : Fin (k + 1) := ⟨d.1 - b.1, by omega⟩
        rw [Finset.sum_eq_single c₀]
        · rw [ite_eq_left ((by simp [c₀]; omega))]
        · intro c _ hc
          rw [ite_eq_right (fun h => absurd (Fin.ext (by simp [c₀]; omega)) hc)]
        · intro hnot; exact absurd (Finset.mem_univ c₀) hnot
      · rw [ite_eq_right (fun h => absurd h hbd)]
        exact Finset.sum_eq_zero fun c _ => ite_eq_right fun h => by omega
    simp_rw [hsub]
    rw [Fin.sum_univ_eq_sum_range (fun b => if b ≤ d.1 then F b (d.1 - b) else 0) (k + 1), ← Finset.sum_filter]
    symm
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext b; simp only [Finset.mem_range, Finset.mem_filter]; omega
  dsimp only [s1IdxVal]
  rw [h1d (δ 0) (fun b0 c0 => ∑ b1 ∈ Finset.range ((δ 1).1 + 1), ∑ b2 ∈ Finset.range ((δ 2).1 + 1),
    ((f1MultiFact ![b0, b1, b2] : ℂ))⁻¹ * f1IterP ![b0, b1, b2] f q *
      (((f1MultiFact ![c0, (δ 1).1 - b1, (δ 2).1 - b2] : ℂ))⁻¹ *
        f1IterP ![c0, (δ 1).1 - b1, (δ 2).1 - b2] g q))]
  have h1d_1 : ∀ b0 c0 : Fin (k + 1),
      (∑ b1 ∈ Finset.range ((δ 1).1 + 1), ∑ b2 ∈ Finset.range ((δ 2).1 + 1),
        ((f1MultiFact ![b0.1, b1, b2] : ℂ))⁻¹ * f1IterP ![b0.1, b1, b2] f q *
          (((f1MultiFact ![c0.1, (δ 1).1 - b1, (δ 2).1 - b2] : ℂ))⁻¹ *
            f1IterP ![c0.1, (δ 1).1 - b1, (δ 2).1 - b2] g q)) =
      ∑ b1 : Fin (k + 1), ∑ c1 : Fin (k + 1),
        if b1.1 + c1.1 = (δ 1).1 then
          ∑ b2 : Fin (k + 1), ∑ c2 : Fin (k + 1),
            if b2.1 + c2.1 = (δ 2).1 then
              ((f1MultiFact ![b0.1, b1.1, b2.1] : ℂ))⁻¹ * f1IterP ![b0.1, b1.1, b2.1] f q *
                (((f1MultiFact ![c0.1, c1.1, c2.1] : ℂ))⁻¹ *
                  f1IterP ![c0.1, c1.1, c2.1] g q)
            else 0
        else 0 := fun b0 c0 => by
    rw [h1d (δ 1) (fun b1 c1 => ∑ b2 ∈ Finset.range ((δ 2).1 + 1),
      ((f1MultiFact ![b0.1, b1, b2] : ℂ))⁻¹ * f1IterP ![b0.1, b1, b2] f q *
        (((f1MultiFact ![c0.1, c1, (δ 2).1 - b2] : ℂ))⁻¹ *
          f1IterP ![c0.1, c1, (δ 2).1 - b2] g q))]
    refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun c1 _ => ?_
    split_ifs
    · exact h1d (δ 2) (fun b2 c2 =>
        ((f1MultiFact ![b0.1, b1.1, b2] : ℂ))⁻¹ * f1IterP ![b0.1, b1.1, b2] f q *
          (((f1MultiFact ![c0.1, c1.1, c2] : ℂ))⁻¹ * f1IterP ![c0.1, c1.1, c2] g q))
    · rfl
  simp_rw [h1d_1]
  -- Match (b0,c0,b1,c1,b2,c2) with (β, γ : S1Idx k)
  let e : S1Idx k × S1Idx k ≃
      (Fin (k + 1) × Fin (k + 1)) × (Fin (k + 1) × Fin (k + 1)) × (Fin (k + 1) × Fin (k + 1)) :=
    { toFun := fun p => ((p.1 0, p.2 0), (p.1 1, p.2 1), (p.1 2, p.2 2))
      invFun := fun t => (![t.1.1, t.2.1.1, t.2.2.1], ![t.1.2, t.2.1.2, t.2.2.2])
      left_inv := fun p => by
        ext i <;> fin_cases i <;> rfl
      right_inv := fun t => by rfl }
  have hRHS :
      (∑ β : S1Idx k, ∑ γ : S1Idx k,
        if s1IdxVal β + s1IdxVal γ = s1IdxVal δ then
          (((f1MultiFact (s1IdxVal β) : ℂ))⁻¹ * f1IterP (s1IdxVal β) f q) *
          (((f1MultiFact (s1IdxVal γ) : ℂ))⁻¹ * f1IterP (s1IdxVal γ) g q)
        else 0) =
      ∑ b0 : Fin (k + 1), ∑ c0 : Fin (k + 1),
        ∑ b1 : Fin (k + 1), ∑ c1 : Fin (k + 1),
          ∑ b2 : Fin (k + 1), ∑ c2 : Fin (k + 1),
            if b0.1 + c0.1 = (δ 0).1 ∧ b1.1 + c1.1 = (δ 1).1 ∧ b2.1 + c2.1 = (δ 2).1 then
              (((f1MultiFact ![b0.1, b1.1, b2.1] : ℂ))⁻¹ * f1IterP ![b0.1, b1.1, b2.1] f q) *
              (((f1MultiFact ![c0.1, c1.1, c2.1] : ℂ))⁻¹ * f1IterP ![c0.1, c1.1, c2.1] g q)
            else 0 := by
    rw [← Fintype.sum_prod_type']
    have htr := Fintype.sum_equiv e
      (fun p : S1Idx k × S1Idx k =>
        if s1IdxVal p.1 + s1IdxVal p.2 = s1IdxVal δ then
          (((f1MultiFact (s1IdxVal p.1) : ℂ))⁻¹ * f1IterP (s1IdxVal p.1) f q) *
          (((f1MultiFact (s1IdxVal p.2) : ℂ))⁻¹ * f1IterP (s1IdxVal p.2) g q)
        else 0)
      (fun t => if t.1.1.1 + t.1.2.1 = (δ 0).1 ∧ t.2.1.1.1 + t.2.1.2.1 = (δ 1).1 ∧ t.2.2.1.1 + t.2.2.2.1 = (δ 2).1 then
          (((f1MultiFact ![t.1.1.1, t.2.1.1.1, t.2.2.1.1] : ℂ))⁻¹ * f1IterP ![t.1.1.1, t.2.1.1.1, t.2.2.1.1] f q) *
          (((f1MultiFact ![t.1.2.1, t.2.1.2.1, t.2.2.2.1] : ℂ))⁻¹ * f1IterP ![t.1.2.1, t.2.1.2.1, t.2.2.2.1] g q)
        else 0) fun p => by
      have hcond : (s1IdxVal p.1 + s1IdxVal p.2 = s1IdxVal δ) ↔
          ((p.1 0).1 + (p.2 0).1 = (δ 0).1 ∧ (p.1 1).1 + (p.2 1).1 = (δ 1).1 ∧
            (p.1 2).1 + (p.2 2).1 = (δ 2).1) := by
        constructor
        · intro h
          exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
        · intro ⟨h0, h1, h2⟩
          ext i; fin_cases i
          · exact h0
          · exact h1
          · exact h2
      have he : e p = ((p.1 0, p.2 0), (p.1 1, p.2 1), (p.1 2, p.2 2)) := rfl
      have hv1 : s1IdxVal p.1 = ![(p.1 0).1, (p.1 1).1, (p.1 2).1] := by ext i; fin_cases i <;> rfl
      have hv2 : s1IdxVal p.2 = ![(p.2 0).1, (p.2 1).1, (p.2 2).1] := by ext i; fin_cases i <;> rfl
      simp only [he, hcond]
      rw [hv1, hv2]
    rw [htr]
    simp only [Fintype.sum_prod_type]
  rw [hRHS]
  refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun c0 _ => ?_
  by_cases h0 : b0.1 + c0.1 = (δ 0).1
  · rw [ite_eq_left (h0)]
    refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun c1 _ => ?_
    by_cases h1 : b1.1 + c1.1 = (δ 1).1
    · rw [ite_eq_left (h1)]
      refine Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun c2 _ => ?_
      by_cases h2 : b2.1 + c2.1 = (δ 2).1
      · simp [h0, h1, h2]
      · simp [h0, h1, h2]
    · simp only [h0, h1, false_and, true_and, ite_false]
      symm
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => rfl
  · simp only [h0, false_and, ite_false]
    symm
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => rfl

private theorem s1IterY_mul_div_fintype {k : ℕ} (δ : S1Idx k) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    {q : F1PhasePt} (hq : q ∈ U) :
    ((f1MultiFact (s1IdxVal δ) : ℂ))⁻¹ * f1IterY (s1IdxVal δ) (fun w => f w * g w) q =
      ∑ β : S1Idx k, ∑ γ : S1Idx k,
        if s1IdxVal β + s1IdxVal γ = s1IdxVal δ then
          (((f1MultiFact (s1IdxVal β) : ℂ))⁻¹ * f1IterY (s1IdxVal β) f q) *
          (((f1MultiFact (s1IdxVal γ) : ℂ))⁻¹ * f1IterY (s1IdxVal γ) g q)
        else 0 := by
  rw [s1IterY_mul_div (s1IdxVal δ) hU hf hg hq]
  have h1d : ∀ (d : Fin (k + 1)) (F : ℕ → ℕ → ℂ),
      (∑ b ∈ Finset.range (d.1 + 1), F b (d.1 - b)) =
      ∑ b : Fin (k + 1), ∑ c : Fin (k + 1), if b.1 + c.1 = d.1 then F b.1 c.1 else 0 := by
    intro d F
    have hdk : d.1 ≤ k := Nat.lt_succ_iff.mp d.2
    have hsub : ∀ b : Fin (k + 1),
        (∑ c : Fin (k + 1), if b.1 + c.1 = d.1 then F b.1 c.1 else 0) =
          if b.1 ≤ d.1 then F b.1 (d.1 - b.1) else 0 := by
      intro b
      by_cases hbd : b.1 ≤ d.1
      · rw [ite_eq_left (hbd)]
        let c₀ : Fin (k + 1) := ⟨d.1 - b.1, by omega⟩
        rw [Finset.sum_eq_single c₀]
        · rw [ite_eq_left ((by simp [c₀]; omega))]
        · intro c _ hc
          rw [ite_eq_right (fun h => absurd (Fin.ext (by simp [c₀]; omega)) hc)]
        · intro hnot; exact absurd (Finset.mem_univ c₀) hnot
      · rw [ite_eq_right (fun h => absurd h hbd)]
        exact Finset.sum_eq_zero fun c _ => ite_eq_right fun h => by omega
    simp_rw [hsub]
    rw [Fin.sum_univ_eq_sum_range (fun b => if b ≤ d.1 then F b (d.1 - b) else 0) (k + 1), ← Finset.sum_filter]
    symm
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext b; simp only [Finset.mem_range, Finset.mem_filter]; omega
  dsimp only [s1IdxVal]
  rw [h1d (δ 0) (fun b0 c0 => ∑ b1 ∈ Finset.range ((δ 1).1 + 1), ∑ b2 ∈ Finset.range ((δ 2).1 + 1),
    ((f1MultiFact ![b0, b1, b2] : ℂ))⁻¹ * f1IterY ![b0, b1, b2] f q *
      (((f1MultiFact ![c0, (δ 1).1 - b1, (δ 2).1 - b2] : ℂ))⁻¹ *
        f1IterY ![c0, (δ 1).1 - b1, (δ 2).1 - b2] g q))]
  have h1d_1 : ∀ b0 c0 : Fin (k + 1),
      (∑ b1 ∈ Finset.range ((δ 1).1 + 1), ∑ b2 ∈ Finset.range ((δ 2).1 + 1),
        ((f1MultiFact ![b0.1, b1, b2] : ℂ))⁻¹ * f1IterY ![b0.1, b1, b2] f q *
          (((f1MultiFact ![c0.1, (δ 1).1 - b1, (δ 2).1 - b2] : ℂ))⁻¹ *
            f1IterY ![c0.1, (δ 1).1 - b1, (δ 2).1 - b2] g q)) =
      ∑ b1 : Fin (k + 1), ∑ c1 : Fin (k + 1),
        if b1.1 + c1.1 = (δ 1).1 then
          ∑ b2 : Fin (k + 1), ∑ c2 : Fin (k + 1),
            if b2.1 + c2.1 = (δ 2).1 then
              ((f1MultiFact ![b0.1, b1.1, b2.1] : ℂ))⁻¹ * f1IterY ![b0.1, b1.1, b2.1] f q *
                (((f1MultiFact ![c0.1, c1.1, c2.1] : ℂ))⁻¹ *
                  f1IterY ![c0.1, c1.1, c2.1] g q)
            else 0
        else 0 := fun b0 c0 => by
    rw [h1d (δ 1) (fun b1 c1 => ∑ b2 ∈ Finset.range ((δ 2).1 + 1),
      ((f1MultiFact ![b0.1, b1, b2] : ℂ))⁻¹ * f1IterY ![b0.1, b1, b2] f q *
        (((f1MultiFact ![c0.1, c1, (δ 2).1 - b2] : ℂ))⁻¹ *
          f1IterY ![c0.1, c1, (δ 2).1 - b2] g q))]
    refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun c1 _ => ?_
    split_ifs
    · exact h1d (δ 2) (fun b2 c2 =>
        ((f1MultiFact ![b0.1, b1.1, b2] : ℂ))⁻¹ * f1IterY ![b0.1, b1.1, b2] f q *
          (((f1MultiFact ![c0.1, c1.1, c2] : ℂ))⁻¹ * f1IterY ![c0.1, c1.1, c2] g q))
    · rfl
  simp_rw [h1d_1]
  let e : S1Idx k × S1Idx k ≃
      (Fin (k + 1) × Fin (k + 1)) × (Fin (k + 1) × Fin (k + 1)) × (Fin (k + 1) × Fin (k + 1)) :=
    { toFun := fun p => ((p.1 0, p.2 0), (p.1 1, p.2 1), (p.1 2, p.2 2))
      invFun := fun t => (![t.1.1, t.2.1.1, t.2.2.1], ![t.1.2, t.2.1.2, t.2.2.2])
      left_inv := fun p => by ext i <;> fin_cases i <;> rfl
      right_inv := fun t => by rfl }
  have hRHS :
      (∑ β : S1Idx k, ∑ γ : S1Idx k,
        if s1IdxVal β + s1IdxVal γ = s1IdxVal δ then
          (((f1MultiFact (s1IdxVal β) : ℂ))⁻¹ * f1IterY (s1IdxVal β) f q) *
          (((f1MultiFact (s1IdxVal γ) : ℂ))⁻¹ * f1IterY (s1IdxVal γ) g q)
        else 0) =
      ∑ b0 : Fin (k + 1), ∑ c0 : Fin (k + 1),
        ∑ b1 : Fin (k + 1), ∑ c1 : Fin (k + 1),
          ∑ b2 : Fin (k + 1), ∑ c2 : Fin (k + 1),
            if b0.1 + c0.1 = (δ 0).1 ∧ b1.1 + c1.1 = (δ 1).1 ∧ b2.1 + c2.1 = (δ 2).1 then
              (((f1MultiFact ![b0.1, b1.1, b2.1] : ℂ))⁻¹ * f1IterY ![b0.1, b1.1, b2.1] f q) *
              (((f1MultiFact ![c0.1, c1.1, c2.1] : ℂ))⁻¹ * f1IterY ![c0.1, c1.1, c2.1] g q)
            else 0 := by
    rw [← Fintype.sum_prod_type']
    have htr := Fintype.sum_equiv e
      (fun p : S1Idx k × S1Idx k =>
        if s1IdxVal p.1 + s1IdxVal p.2 = s1IdxVal δ then
          (((f1MultiFact (s1IdxVal p.1) : ℂ))⁻¹ * f1IterY (s1IdxVal p.1) f q) *
          (((f1MultiFact (s1IdxVal p.2) : ℂ))⁻¹ * f1IterY (s1IdxVal p.2) g q)
        else 0)
      (fun t => if t.1.1.1 + t.1.2.1 = (δ 0).1 ∧ t.2.1.1.1 + t.2.1.2.1 = (δ 1).1 ∧ t.2.2.1.1 + t.2.2.2.1 = (δ 2).1 then
          (((f1MultiFact ![t.1.1.1, t.2.1.1.1, t.2.2.1.1] : ℂ))⁻¹ * f1IterY ![t.1.1.1, t.2.1.1.1, t.2.2.1.1] f q) *
          (((f1MultiFact ![t.1.2.1, t.2.1.2.1, t.2.2.2.1] : ℂ))⁻¹ * f1IterY ![t.1.2.1, t.2.1.2.1, t.2.2.2.1] g q)
        else 0) fun p => by
      have hcond : (s1IdxVal p.1 + s1IdxVal p.2 = s1IdxVal δ) ↔
          ((p.1 0).1 + (p.2 0).1 = (δ 0).1 ∧ (p.1 1).1 + (p.2 1).1 = (δ 1).1 ∧
            (p.1 2).1 + (p.2 2).1 = (δ 2).1) := by
        constructor
        · intro h; exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
        · intro ⟨h0, h1, h2⟩; ext i; fin_cases i
          · exact h0
          · exact h1
          · exact h2
      have he : e p = ((p.1 0, p.2 0), (p.1 1, p.2 1), (p.1 2, p.2 2)) := rfl
      have hv1 : s1IdxVal p.1 = ![(p.1 0).1, (p.1 1).1, (p.1 2).1] := by ext i; fin_cases i <;> rfl
      have hv2 : s1IdxVal p.2 = ![(p.2 0).1, (p.2 1).1, (p.2 2).1] := by ext i; fin_cases i <;> rfl
      simp only [he, hcond]
      rw [hv1, hv2]
    rw [htr]
    simp only [Fintype.sum_prod_type]
  rw [hRHS]
  refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun c0 _ => ?_
  by_cases h0 : b0.1 + c0.1 = (δ 0).1
  · rw [ite_eq_left (h0)]
    refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun c1 _ => ?_
    by_cases h1 : b1.1 + c1.1 = (δ 1).1
    · rw [ite_eq_left (h1)]
      refine Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun c2 _ => ?_
      by_cases h2 : b2.1 + c2.1 = (δ 2).1
      · simp [h0, h1, h2]
      · simp [h0, h1, h2]
    · simp only [h0, h1, false_and, true_and, ite_false]
      symm
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => rfl
  · simp only [h0, false_and, ite_false]
    symm
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => rfl

/-- Collapsing an intermediate `Fin (k + 1)` sum variable `u` constrained by `u.1 = m` (when `m ≤ k`). -/
private theorem s1Sum_fin_eq {k m : ℕ} (hm : m ≤ k) (F : Fin (k + 1) → ℂ) :
    (∑ u : Fin (k + 1), if u.1 = m then F u else 0) = F ⟨m, Nat.lt_succ_of_le hm⟩ := by
  rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_of_le hm⟩]
  · simp
  · intro u _ hu; rw [ite_eq_right (fun h => absurd (Fin.ext h) hu)]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Collapsing an intermediate `S1Idx k` sum variable `δ` constrained by `s1IdxVal δ = s1IdxVal β + s1IdxVal γ`. -/
private theorem s1Sum_idx_add {k : ℕ} (β γ : S1Idx k) (hle : s1IdxLen β + s1IdxLen γ ≤ k)
    (F : S1Idx k → ℂ) :
    (∑ δ : S1Idx k, if s1IdxVal β + s1IdxVal γ = s1IdxVal δ then F δ else 0) =
      F (fun i => ⟨(β i).1 + (γ i).1, by
        have hi : (β i).1 + (γ i).1 ≤ s1IdxLen β + s1IdxLen γ := by
          fin_cases i
          · change (β 0).1 + (γ 0).1 ≤ _; unfold s1IdxLen; omega
          · change (β 1).1 + (γ 1).1 ≤ _; unfold s1IdxLen; omega
          · change (β 2).1 + (γ 2).1 ≤ _; unfold s1IdxLen; omega
        omega⟩) := by
  let δ₀ : S1Idx k := fun i => ⟨(β i).1 + (γ i).1, by
    have hi : (β i).1 + (γ i).1 ≤ s1IdxLen β + s1IdxLen γ := by
      fin_cases i
      · change (β 0).1 + (γ 0).1 ≤ _; unfold s1IdxLen; omega
      · change (β 1).1 + (γ 1).1 ≤ _; unfold s1IdxLen; omega
      · change (β 2).1 + (γ 2).1 ≤ _; unfold s1IdxLen; omega
    omega⟩
  rw [Finset.sum_eq_single δ₀]
  · rw [ite_eq_left ((by ext i; rfl))]
  · intro δ _ hδ
    rw [ite_eq_right (fun h => absurd (by ext i; exact (congrFun h i).symm) hδ)]
  · intro hnot; exact absurd (Finset.mem_univ δ₀) hnot

/-- Associativity of the normal symbol product `f1DropProd` on open `U`. -/
private theorem s1DropProd_assoc {U : Set F1PhasePt} (hU : IsOpen U) {P Q R : F1DropSym}
    (hP : ∀ r, AnalyticOnNhd ℂ (f1Piece P r) U)
    (hQ : ∀ s, AnalyticOnNhd ℂ (f1Piece Q s) U)
    (hR : ∀ t, AnalyticOnNhd ℂ (f1Piece R t) U) (k : ℕ) {q : F1PhasePt} (hq : q ∈ U) :
    f1DropProd (f1DropProd P Q) R k q.1 q.2 = f1DropProd P (f1DropProd Q R) k q.1 q.2 := by
  let T : Fin (k + 1) → Fin (k + 1) → Fin (k + 1) → S1Idx k → S1Idx k → S1Idx k → ℂ :=
    fun r s t α β γ =>
      ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹ * ((f1MultiFact (s1IdxVal β) : ℂ))⁻¹ *
        ((f1MultiFact (s1IdxVal γ) : ℂ))⁻¹ *
        f1IterP (s1IdxVal α + s1IdxVal β) (f1Piece P r.1) q *
        f1IterP (s1IdxVal γ) (f1IterY (s1IdxVal α) (f1Piece Q s.1)) q *
        f1IterY (s1IdxVal β + s1IdxVal γ) (f1Piece R t.1) q
  let Sbig : ℂ :=
    ∑ r : Fin (k + 1), ∑ s : Fin (k + 1), ∑ t : Fin (k + 1),
      ∑ α : S1Idx k, ∑ β : S1Idx k, ∑ γ : S1Idx k,
        if r.1 + s.1 + t.1 + s1IdxLen α + s1IdxLen β + s1IdxLen γ = k then
          T r s t α β γ
        else 0
  have hLHS : f1DropProd (f1DropProd P Q) R k q.1 q.2 = Sbig := by
    rw [s1DropProd_eq_fintype]
    have hstep : ∀ u t : Fin (k + 1), ∀ δ : S1Idx k,
        (if u.1 + t.1 + s1IdxLen δ = k then
          ((f1MultiFact (s1IdxVal δ) : ℂ))⁻¹ *
            f1IterP (s1IdxVal δ) (f1Piece (f1DropProd P Q) u.1) q *
            f1IterY (s1IdxVal δ) (f1Piece R t.1) q
        else 0) =
        ∑ r : Fin (k + 1), ∑ s : Fin (k + 1), ∑ α : S1Idx k, ∑ β : S1Idx k, ∑ γ : S1Idx k,
          if u.1 + t.1 + s1IdxLen δ = k ∧ r.1 + s.1 + s1IdxLen α = u.1 ∧
              s1IdxVal β + s1IdxVal γ = s1IdxVal δ then
            T r s t α β γ
          else 0 := by
      intro u t δ
      by_cases hu : u.1 + t.1 + s1IdxLen δ = k
      · rw [ite_eq_left (hu)]
        have hPQ : Set.EqOn (f1Piece (f1DropProd P Q) u.1)
            (fun z => ∑ r : Fin (k + 1), ∑ s : Fin (k + 1), ∑ α : S1Idx k,
              if r.1 + s.1 + s1IdxLen α = u.1 then
                ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹ *
                  f1IterP (s1IdxVal α) (f1Piece P r.1) z *
                  f1IterY (s1IdxVal α) (f1Piece Q s.1) z
              else 0) U := by
          intro z _
          change f1DropProd P Q u.1 z.1 z.2 = _
          rw [s1DropProd_eq_fintype]
          have hfin : ∀ F : ℕ → ℂ, (∀ a > u.1, F a = 0) →
              ∑ a : Fin (u.1 + 1), F a.1 = ∑ a : Fin (k + 1), F a.1 := by
            intro F hF
            rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
            refine Finset.sum_subset (Finset.range_mono (by omega)) fun a _ ha => ?_
            exact hF a (by simp [Finset.mem_range] at ha; omega)
          have hidx : ∀ (m : ℕ), m ≤ u.1 → ∀ (G : (Fin 3 → ℕ) → ℂ),
              (∑ α : S1Idx u.1, if s1IdxLen α = m then G (s1IdxVal α) else 0) =
              ∑ α : S1Idx k, if s1IdxLen α = m then G (s1IdxVal α) else 0 := by
            intro m hm G
            rw [← s1MultiSum_eq_fintype (k := u.1) hm G, s1MultiSum_eq_fintype (k := k) (by omega) G]
          rw [hfin (fun r => ∑ s : Fin (u.1 + 1), ∑ α : S1Idx u.1,
              if r + s.1 + s1IdxLen α = u.1 then
                ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹ *
                  f1IterP (s1IdxVal α) (f1Piece P r) z *
                  f1IterY (s1IdxVal α) (f1Piece Q s.1) z
              else 0) (fun r hr => Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun α _ =>
            ite_eq_right fun h => by omega)]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hfin (fun s => ∑ α : S1Idx u.1,
              if r.1 + s + s1IdxLen α = u.1 then
                ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹ *
                  f1IterP (s1IdxVal α) (f1Piece P r.1) z *
                  f1IterY (s1IdxVal α) (f1Piece Q s) z
              else 0) (fun s hs => Finset.sum_eq_zero fun α _ => ite_eq_right fun h => by omega)]
          refine Finset.sum_congr rfl fun s _ => ?_
          by_cases hrs : r.1 + s.1 ≤ u.1
          · have h1 : ∀ α : S1Idx u.1,
                (r.1 + s.1 + s1IdxLen α = u.1) ↔ (s1IdxLen α = u.1 - r.1 - s.1) := by intro α; omega
            have h2 : ∀ α : S1Idx k,
                (r.1 + s.1 + s1IdxLen α = u.1) ↔ (s1IdxLen α = u.1 - r.1 - s.1) := by intro α; omega
            simp_rw [h1, h2]
            exact hidx (u.1 - r.1 - s.1) (by omega) (fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece P r.1) z * f1IterY α (f1Piece Q s.1) z)
          · rw [Finset.sum_eq_zero fun α _ => ite_eq_right fun h => by omega,
                Finset.sum_eq_zero fun α _ => ite_eq_right fun h => by omega]
        rw [s1IterP_congr (s1IdxVal δ) hU hPQ hq]
        have hana : ∀ r s : Fin (k + 1), ∀ α : S1Idx k,
            AnalyticOnNhd ℂ (fun z =>
              if r.1 + s.1 + s1IdxLen α = u.1 then
                ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹ *
                  f1IterP (s1IdxVal α) (f1Piece P r.1) z *
                  f1IterY (s1IdxVal α) (f1Piece Q s.1) z
              else 0) U := by
          intro r s α
          split_ifs
          · exact (analyticOnNhd_const.mul (s1IterP_analyticOnNhd _ (hP r.1))).mul
              (s1IterY_analyticOnNhd _ (hQ s.1))
          · exact analyticOnNhd_const
        rw [s1IterP_finset_sum Finset.univ (s1IdxVal δ) hU _ (fun r _ =>
          Finset.analyticOnNhd_fun_sum _ fun s _ => Finset.analyticOnNhd_fun_sum _ fun α _ => hana r s α) hq]
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [s1IterP_finset_sum Finset.univ (s1IdxVal δ) hU _ (fun s _ =>
          Finset.analyticOnNhd_fun_sum _ fun α _ => hana r s α) hq]
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [s1IterP_finset_sum Finset.univ (s1IdxVal δ) hU _ (fun α _ => hana r s α) hq]
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        by_cases hα : r.1 + s.1 + s1IdxLen α = u.1
        · simp only [hα, hu, true_and, ite_true]
          have hsm : (fun z => ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹ *
              f1IterP (s1IdxVal α) (f1Piece P r.1) z * f1IterY (s1IdxVal α) (f1Piece Q s.1) z) =
              fun z => ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹ *
                (f1IterP (s1IdxVal α) (f1Piece P r.1) z * f1IterY (s1IdxVal α) (f1Piece Q s.1) z) :=
            funext fun z => mul_assoc _ _ _
          rw [hsm, s1IterP_smul (s1IdxVal δ) _ hU
            ((s1IterP_analyticOnNhd _ (hP r.1)).mul (s1IterY_analyticOnNhd _ (hQ s.1))) hq]
          have hrew : ((f1MultiFact (s1IdxVal δ) : ℂ))⁻¹ *
              (((f1MultiFact (s1IdxVal α) : ℂ))⁻¹ *
                f1IterP (s1IdxVal δ) (fun z =>
                  f1IterP (s1IdxVal α) (f1Piece P r.1) z *
                  f1IterY (s1IdxVal α) (f1Piece Q s.1) z) q) *
              f1IterY (s1IdxVal δ) (f1Piece R t.1) q =
              ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹ *
              (((f1MultiFact (s1IdxVal δ) : ℂ))⁻¹ *
                f1IterP (s1IdxVal δ) (fun z =>
                  f1IterP (s1IdxVal α) (f1Piece P r.1) z *
                  f1IterY (s1IdxVal α) (f1Piece Q s.1) z) q) *
              f1IterY (s1IdxVal δ) (f1Piece R t.1) q := by ring
          rw [hrew, s1IterP_mul_div_fintype δ hU (s1IterP_analyticOnNhd _ (hP r.1))
            (s1IterY_analyticOnNhd _ (hQ s.1)) hq]
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => ?_
          split_ifs with hbc
          · rw [s1IterP_add_index (s1IdxVal β) (s1IdxVal α) hU (hP r.1) hq,
              add_comm (s1IdxVal β) (s1IdxVal α), ← hbc]
            simp only [T]
            ring
          · ring
        · simp only [hα, hu, true_and, false_and, ite_false]
          rw [s1IterP_const]
          simp
      · simp only [hu, false_and, ite_false]
        symm
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => rfl
    simp_rw [hstep]
    -- Bring (r, s, t, α, β, γ) outside and collapse (u, δ)
    calc
      (∑ u : Fin (k + 1), ∑ t : Fin (k + 1), ∑ δ : S1Idx k,
        ∑ r : Fin (k + 1), ∑ s : Fin (k + 1), ∑ α : S1Idx k, ∑ β : S1Idx k, ∑ γ : S1Idx k,
          if u.1 + t.1 + s1IdxLen δ = k ∧ r.1 + s.1 + s1IdxLen α = u.1 ∧
              s1IdxVal β + s1IdxVal γ = s1IdxVal δ then
            T r s t α β γ
          else 0)
          = ∑ r : Fin (k + 1), ∑ s : Fin (k + 1), ∑ t : Fin (k + 1),
              ∑ α : S1Idx k, ∑ β : S1Idx k, ∑ γ : S1Idx k,
                ∑ u : Fin (k + 1), ∑ δ : S1Idx k,
                  if u.1 + t.1 + s1IdxLen δ = k ∧ r.1 + s.1 + s1IdxLen α = u.1 ∧
                      s1IdxVal β + s1IdxVal γ = s1IdxVal δ then
                    T r s t α β γ
                  else 0 := by
            simp_rw [← Fintype.sum_prod_type']
            let e : (Fin (k + 1) × Fin (k + 1) × S1Idx k ×
                Fin (k + 1) × Fin (k + 1) × S1Idx k × S1Idx k × S1Idx k) ≃
                (Fin (k + 1) × Fin (k + 1) × Fin (k + 1) × S1Idx k × S1Idx k × S1Idx k ×
                  Fin (k + 1) × S1Idx k) :=
              { toFun := fun (u, t, δ, r, s, α, β, γ) => (r, s, t, α, β, γ, u, δ)
                invFun := fun (r, s, t, α, β, γ, u, δ) => (u, t, δ, r, s, α, β, γ)
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = Sbig := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
              Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun α _ =>
                Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => ?_
            by_cases hsum : r.1 + s.1 + t.1 + s1IdxLen α + s1IdxLen β + s1IdxLen γ = k
            · rw [ite_eq_left (hsum)]
              have hlen_bc : s1IdxLen β + s1IdxLen γ ≤ k := by omega
              have hru : r.1 + s.1 + s1IdxLen α ≤ k := by omega
              have hcond : ∀ (u : Fin (k + 1)) (δ : S1Idx k),
                  (u.1 + t.1 + s1IdxLen δ = k ∧ r.1 + s.1 + s1IdxLen α = u.1 ∧
                    s1IdxVal β + s1IdxVal γ = s1IdxVal δ) ↔
                  (u.1 = r.1 + s.1 + s1IdxLen α ∧ s1IdxVal β + s1IdxVal γ = s1IdxVal δ) := by
                intro u δ
                constructor
                · intro ⟨_, h2, h3⟩; exact ⟨h2.symm, h3⟩
                · intro ⟨h1, h2⟩
                  have hdlen : s1IdxLen δ = s1IdxLen β + s1IdxLen γ := by
                    have c0 : (β 0).1 + (γ 0).1 = (δ 0).1 := congrFun h2 0
                    have c1 : (β 1).1 + (γ 1).1 = (δ 1).1 := congrFun h2 1
                    have c2 : (β 2).1 + (γ 2).1 = (δ 2).1 := congrFun h2 2
                    unfold s1IdxLen; omega
                  exact ⟨by omega, h1.symm, h2⟩
              simp_rw [hcond]
              have h1 : ∀ u : Fin (k + 1),
                  (∑ δ : S1Idx k,
                    if u.1 = r.1 + s.1 + s1IdxLen α ∧ s1IdxVal β + s1IdxVal γ = s1IdxVal δ then
                      T r s t α β γ
                    else 0) =
                  if u.1 = r.1 + s.1 + s1IdxLen α then T r s t α β γ else 0 := by
                intro u
                by_cases hu' : u.1 = r.1 + s.1 + s1IdxLen α
                · simp only [hu', true_and, ite_true]
                  exact s1Sum_idx_add β γ hlen_bc (fun _ => T r s t α β γ)
                · simp only [hu', false_and, ite_false, Finset.sum_const_zero]
              simp_rw [h1]
              exact s1Sum_fin_eq hru (fun _ => T r s t α β γ)
            · rw [ite_eq_right (fun h => absurd h hsum)]
              refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun δ _ => ?_
              exact ite_eq_right fun ⟨h1, h2, h3⟩ => by
                have hdlen : s1IdxLen δ = s1IdxLen β + s1IdxLen γ := by
                  have c0 : (β 0).1 + (γ 0).1 = (δ 0).1 := congrFun h3 0
                  have c1 : (β 1).1 + (γ 1).1 = (δ 1).1 := congrFun h3 1
                  have c2 : (β 2).1 + (γ 2).1 = (δ 2).1 := congrFun h3 2
                  unfold s1IdxLen; omega
                exact hsum (by omega)
  have hRHS : f1DropProd P (f1DropProd Q R) k q.1 q.2 = Sbig := by
    rw [s1DropProd_eq_fintype]
    have hstep : ∀ r v : Fin (k + 1), ∀ δ : S1Idx k,
        (if r.1 + v.1 + s1IdxLen δ = k then
          ((f1MultiFact (s1IdxVal δ) : ℂ))⁻¹ *
            f1IterP (s1IdxVal δ) (f1Piece P r.1) q *
            f1IterY (s1IdxVal δ) (f1Piece (f1DropProd Q R) v.1) q
        else 0) =
        ∑ s : Fin (k + 1), ∑ t : Fin (k + 1), ∑ α : S1Idx k, ∑ β : S1Idx k, ∑ γ : S1Idx k,
          if r.1 + v.1 + s1IdxLen δ = k ∧ s.1 + t.1 + s1IdxLen γ = v.1 ∧
              s1IdxVal α + s1IdxVal β = s1IdxVal δ then
            T r s t α β γ
          else 0 := by
      intro r v δ
      by_cases hv : r.1 + v.1 + s1IdxLen δ = k
      · rw [ite_eq_left (hv)]
        have hQR : Set.EqOn (f1Piece (f1DropProd Q R) v.1)
            (fun z => ∑ s : Fin (k + 1), ∑ t : Fin (k + 1), ∑ γ : S1Idx k,
              if s.1 + t.1 + s1IdxLen γ = v.1 then
                ((f1MultiFact (s1IdxVal γ) : ℂ))⁻¹ *
                  f1IterP (s1IdxVal γ) (f1Piece Q s.1) z *
                  f1IterY (s1IdxVal γ) (f1Piece R t.1) z
              else 0) U := by
          intro z _
          change f1DropProd Q R v.1 z.1 z.2 = _
          rw [s1DropProd_eq_fintype]
          have hfin : ∀ F : ℕ → ℂ, (∀ a > v.1, F a = 0) →
              ∑ a : Fin (v.1 + 1), F a.1 = ∑ a : Fin (k + 1), F a.1 := by
            intro F hF
            rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
            refine Finset.sum_subset (Finset.range_mono (by omega)) fun a _ ha => ?_
            exact hF a (by simp [Finset.mem_range] at ha; omega)
          have hidx : ∀ (m : ℕ), m ≤ v.1 → ∀ (G : (Fin 3 → ℕ) → ℂ),
              (∑ γ : S1Idx v.1, if s1IdxLen γ = m then G (s1IdxVal γ) else 0) =
              ∑ γ : S1Idx k, if s1IdxLen γ = m then G (s1IdxVal γ) else 0 := by
            intro m hm G
            rw [← s1MultiSum_eq_fintype (k := v.1) hm G, s1MultiSum_eq_fintype (k := k) (by omega) G]
          rw [hfin (fun s => ∑ t : Fin (v.1 + 1), ∑ γ : S1Idx v.1,
              if s + t.1 + s1IdxLen γ = v.1 then
                ((f1MultiFact (s1IdxVal γ) : ℂ))⁻¹ *
                  f1IterP (s1IdxVal γ) (f1Piece Q s) z *
                  f1IterY (s1IdxVal γ) (f1Piece R t.1) z
              else 0) (fun s hs => Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun γ _ =>
            ite_eq_right fun h => by omega)]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [hfin (fun t => ∑ γ : S1Idx v.1,
              if s.1 + t + s1IdxLen γ = v.1 then
                ((f1MultiFact (s1IdxVal γ) : ℂ))⁻¹ *
                  f1IterP (s1IdxVal γ) (f1Piece Q s.1) z *
                  f1IterY (s1IdxVal γ) (f1Piece R t) z
              else 0) (fun t ht => Finset.sum_eq_zero fun γ _ => ite_eq_right fun h => by omega)]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases hst : s.1 + t.1 ≤ v.1
          · have h1 : ∀ γ : S1Idx v.1,
                (s.1 + t.1 + s1IdxLen γ = v.1) ↔ (s1IdxLen γ = v.1 - s.1 - t.1) := by intro γ; omega
            have h2 : ∀ γ : S1Idx k,
                (s.1 + t.1 + s1IdxLen γ = v.1) ↔ (s1IdxLen γ = v.1 - s.1 - t.1) := by intro γ; omega
            simp_rw [h1, h2]
            exact hidx (v.1 - s.1 - t.1) (by omega) (fun γ => ((f1MultiFact γ : ℂ))⁻¹ * f1IterP γ (f1Piece Q s.1) z * f1IterY γ (f1Piece R t.1) z)
          · rw [Finset.sum_eq_zero fun γ _ => ite_eq_right fun h => by omega,
                Finset.sum_eq_zero fun γ _ => ite_eq_right fun h => by omega]
        rw [s1IterY_congr (s1IdxVal δ) hU hQR hq]
        have hana : ∀ s t : Fin (k + 1), ∀ γ : S1Idx k,
            AnalyticOnNhd ℂ (fun z =>
              if s.1 + t.1 + s1IdxLen γ = v.1 then
                ((f1MultiFact (s1IdxVal γ) : ℂ))⁻¹ *
                  f1IterP (s1IdxVal γ) (f1Piece Q s.1) z *
                  f1IterY (s1IdxVal γ) (f1Piece R t.1) z
              else 0) U := by
          intro s t γ
          split_ifs
          · exact (analyticOnNhd_const.mul (s1IterP_analyticOnNhd _ (hQ s.1))).mul
              (s1IterY_analyticOnNhd _ (hR t.1))
          · exact analyticOnNhd_const
        rw [s1IterY_finset_sum Finset.univ (s1IdxVal δ) hU _ (fun s _ =>
          Finset.analyticOnNhd_fun_sum _ fun t _ => Finset.analyticOnNhd_fun_sum _ fun γ _ => hana s t γ) hq]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [s1IterY_finset_sum Finset.univ (s1IdxVal δ) hU _ (fun t _ =>
          Finset.analyticOnNhd_fun_sum _ fun γ _ => hana s t γ) hq]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [s1IterY_finset_sum Finset.univ (s1IdxVal δ) hU _ (fun γ _ => hana s t γ) hq]
        rw [Finset.mul_sum]
        -- Reorder (γ, α, β) to (α, β, γ)
        have hperm : ∀ G : S1Idx k → S1Idx k → S1Idx k → ℂ,
            (∑ γ : S1Idx k, ∑ α : S1Idx k, ∑ β : S1Idx k, G α β γ) =
            ∑ α : S1Idx k, ∑ β : S1Idx k, ∑ γ : S1Idx k, G α β γ := by
          intro G
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
        rw [← hperm]
        refine Finset.sum_congr rfl fun γ _ => ?_
        by_cases hγ : s.1 + t.1 + s1IdxLen γ = v.1
        · simp only [hγ, hv, true_and, ite_true]
          have hsm : (fun z => ((f1MultiFact (s1IdxVal γ) : ℂ))⁻¹ *
              f1IterP (s1IdxVal γ) (f1Piece Q s.1) z * f1IterY (s1IdxVal γ) (f1Piece R t.1) z) =
              fun z => ((f1MultiFact (s1IdxVal γ) : ℂ))⁻¹ *
                (f1IterP (s1IdxVal γ) (f1Piece Q s.1) z * f1IterY (s1IdxVal γ) (f1Piece R t.1) z) :=
            funext fun z => mul_assoc _ _ _
          rw [hsm, s1IterY_smul (s1IdxVal δ) _ hU
            ((s1IterP_analyticOnNhd _ (hQ s.1)).mul (s1IterY_analyticOnNhd _ (hR t.1))) hq]
          have hrew : ((f1MultiFact (s1IdxVal δ) : ℂ))⁻¹ *
              f1IterP (s1IdxVal δ) (f1Piece P r.1) q *
              (((f1MultiFact (s1IdxVal γ) : ℂ))⁻¹ *
                f1IterY (s1IdxVal δ) (fun z =>
                  f1IterP (s1IdxVal γ) (f1Piece Q s.1) z *
                  f1IterY (s1IdxVal γ) (f1Piece R t.1) z) q) =
              ((f1MultiFact (s1IdxVal γ) : ℂ))⁻¹ * f1IterP (s1IdxVal δ) (f1Piece P r.1) q *
              (((f1MultiFact (s1IdxVal δ) : ℂ))⁻¹ *
                f1IterY (s1IdxVal δ) (fun z =>
                  f1IterP (s1IdxVal γ) (f1Piece Q s.1) z *
                  f1IterY (s1IdxVal γ) (f1Piece R t.1) z) q) := by ring
          rw [hrew, s1IterY_mul_div_fintype δ hU (s1IterP_analyticOnNhd _ (hQ s.1))
            (s1IterY_analyticOnNhd _ (hR t.1)) hq]
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
          split_ifs with hab
          · rw [s1IterY_add_index (s1IdxVal β) (s1IdxVal γ) hU (hR t.1) hq,
              ← s1IterP_iterY_comm (s1IdxVal γ) (s1IdxVal α) hU (hQ s.1) hq, ← hab]
            simp only [T]
            ring
          · ring
        · simp only [hγ, hv, true_and, false_and, ite_false]
          rw [s1IterY_const]
          simp
      · simp only [hv, false_and, ite_false]
        symm
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => rfl
    simp_rw [hstep]
    calc
      (∑ r : Fin (k + 1), ∑ v : Fin (k + 1), ∑ δ : S1Idx k,
        ∑ s : Fin (k + 1), ∑ t : Fin (k + 1), ∑ α : S1Idx k, ∑ β : S1Idx k, ∑ γ : S1Idx k,
          if r.1 + v.1 + s1IdxLen δ = k ∧ s.1 + t.1 + s1IdxLen γ = v.1 ∧
              s1IdxVal α + s1IdxVal β = s1IdxVal δ then
            T r s t α β γ
          else 0)
          = ∑ r : Fin (k + 1), ∑ s : Fin (k + 1), ∑ t : Fin (k + 1),
              ∑ α : S1Idx k, ∑ β : S1Idx k, ∑ γ : S1Idx k,
                ∑ v : Fin (k + 1), ∑ δ : S1Idx k,
                  if r.1 + v.1 + s1IdxLen δ = k ∧ s.1 + t.1 + s1IdxLen γ = v.1 ∧
                      s1IdxVal α + s1IdxVal β = s1IdxVal δ then
                    T r s t α β γ
                  else 0 := by
            simp_rw [← Fintype.sum_prod_type']
            let e : (Fin (k + 1) × Fin (k + 1) × S1Idx k ×
                Fin (k + 1) × Fin (k + 1) × S1Idx k × S1Idx k × S1Idx k) ≃
                (Fin (k + 1) × Fin (k + 1) × Fin (k + 1) × S1Idx k × S1Idx k × S1Idx k ×
                  Fin (k + 1) × S1Idx k) :=
              { toFun := fun (r, v, δ, s, t, α, β, γ) => (r, s, t, α, β, γ, v, δ)
                invFun := fun (r, s, t, α, β, γ, v, δ) => (r, v, δ, s, t, α, β, γ)
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = Sbig := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
              Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun α _ =>
                Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => ?_
            by_cases hsum : r.1 + s.1 + t.1 + s1IdxLen α + s1IdxLen β + s1IdxLen γ = k
            · rw [ite_eq_left (hsum)]
              have hlen_ab : s1IdxLen α + s1IdxLen β ≤ k := by omega
              have hsv : s.1 + t.1 + s1IdxLen γ ≤ k := by omega
              have hcond : ∀ (v : Fin (k + 1)) (δ : S1Idx k),
                  (r.1 + v.1 + s1IdxLen δ = k ∧ s.1 + t.1 + s1IdxLen γ = v.1 ∧
                    s1IdxVal α + s1IdxVal β = s1IdxVal δ) ↔
                  (v.1 = s.1 + t.1 + s1IdxLen γ ∧ s1IdxVal α + s1IdxVal β = s1IdxVal δ) := by
                intro v δ
                constructor
                · intro ⟨_, h2, h3⟩; exact ⟨h2.symm, h3⟩
                · intro ⟨h1, h2⟩
                  have hdlen : s1IdxLen δ = s1IdxLen α + s1IdxLen β := by
                    have c0 : (α 0).1 + (β 0).1 = (δ 0).1 := congrFun h2 0
                    have c1 : (α 1).1 + (β 1).1 = (δ 1).1 := congrFun h2 1
                    have c2 : (α 2).1 + (β 2).1 = (δ 2).1 := congrFun h2 2
                    unfold s1IdxLen; omega
                  exact ⟨by omega, h1.symm, h2⟩
              simp_rw [hcond]
              have h1 : ∀ v : Fin (k + 1),
                  (∑ δ : S1Idx k,
                    if v.1 = s.1 + t.1 + s1IdxLen γ ∧ s1IdxVal α + s1IdxVal β = s1IdxVal δ then
                      T r s t α β γ
                    else 0) =
                  if v.1 = s.1 + t.1 + s1IdxLen γ then T r s t α β γ else 0 := by
                intro v
                by_cases hv' : v.1 = s.1 + t.1 + s1IdxLen γ
                · simp only [hv', true_and, ite_true]
                  exact s1Sum_idx_add α β hlen_ab (fun _ => T r s t α β γ)
                · simp only [hv', false_and, ite_false, Finset.sum_const_zero]
              simp_rw [h1]
              exact s1Sum_fin_eq hsv (fun _ => T r s t α β γ)
            · rw [ite_eq_right (fun h => absurd h hsum)]
              refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun δ _ => ?_
              exact ite_eq_right fun ⟨h1, h2, h3⟩ => by
                have hdlen : s1IdxLen δ = s1IdxLen α + s1IdxLen β := by
                  have c0 : (α 0).1 + (β 0).1 = (δ 0).1 := congrFun h3 0
                  have c1 : (α 1).1 + (β 1).1 = (δ 1).1 := congrFun h3 1
                  have c2 : (α 2).1 + (β 2).1 = (δ 2).1 := congrFun h3 2
                  unfold s1IdxLen; omega
                exact hsum (by omega)
  exact hLHS.trans hRHS.symm

/-! ### Weyl Conversion Composition, Formal Adjoint Properties, and Product Reversal -/

private theorem s1DropWeylConv_eq_fintype (c : ℂ) (P : F1DropSym) (k : ℕ) (q : F1PhasePt) :
    f1DropWeylConv c P k q.1 q.2 =
      ∑ r : Fin (k + 1), ∑ α : S1Idx k,
        if r.1 + s1IdxLen α = k then
          (c ^ s1IdxLen α * ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹) *
            f1IterP (s1IdxVal α) (f1IterY (s1IdxVal α) (f1Piece P r.1)) q
        else 0 := by
  unfold f1DropWeylConv
  rw [← Fin.sum_univ_eq_sum_range _ (k + 1)]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hrk : r.1 ≤ k := Nat.lt_succ_iff.mp r.2
  rw [s1MultiSum_eq_fintype (k := k) (by omega)]
  refine Finset.sum_congr rfl fun α _ => ?_
  by_cases h : s1IdxLen α = k - r.1
  · have h' : r.1 + s1IdxLen α = k := by omega
    rw [ite_eq_left (h), ite_eq_left (h'), h]
  · have h' : ¬ (r.1 + s1IdxLen α = k) := by omega
    rw [ite_eq_right (fun hh => absurd hh h), ite_eq_right (fun hh => absurd hh h')]

private theorem s1DropWeylConv_zero (P : F1DropSym) (k : ℕ) (q : F1PhasePt) :
    f1DropWeylConv 0 P k q.1 q.2 = P k q.1 q.2 := by
  rw [s1DropWeylConv_eq_fintype]
  let r₀ : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  let α₀ : S1Idx k := fun _ => ⟨0, Nat.succ_pos k⟩
  rw [Finset.sum_eq_single r₀]
  · rw [Finset.sum_eq_single α₀]
    · simp [r₀, α₀, s1IdxLen, s1IdxVal, f1MultiFact, f1IterP, f1IterY, f1Piece]
    · intro α _ hα
      split_ifs with h
      · exfalso; apply hα; ext i
        have hi : (α i).1 = 0 := by
          unfold s1IdxLen at h; simp only [r₀] at h
          fin_cases i
          · change (α 0).1 = 0; omega
          · change (α 1).1 = 0; omega
          · change (α 2).1 = 0; omega
        exact hi
      · rfl
    · intro hnot; exact absurd (Finset.mem_univ α₀) hnot
  · intro r _ hr
    refine Finset.sum_eq_zero fun α _ => ?_
    split_ifs with h
    · have hlen : s1IdxLen α ≠ 0 := by
        intro hz
        apply hr; exact Fin.ext (by simp [r₀]; omega)
      rw [zero_pow hlen, zero_mul, zero_mul]
    · rfl
  · intro hnot; exact absurd (Finset.mem_univ r₀) hnot

private theorem s1DropWeylConv_analytic_homog (c : ℂ) {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) (m : ℤ) {P : F1DropSym}
    (hP : ∀ r, AnalyticOnNhd ℂ (f1Piece P r) U ∧ f1IsHomog (m - r) U (f1Piece P r)) :
    ∀ k, AnalyticOnNhd ℂ (f1Piece (f1DropWeylConv c P) k) U ∧
      f1IsHomog (m - k) U (f1Piece (f1DropWeylConv c P) k) := by
  intro k
  constructor
  · change AnalyticOnNhd ℂ (fun q : F1PhasePt =>
      ∑ r ∈ Finset.range (k + 1),
        ∑ a0 ∈ Finset.range (k - r + 1), ∑ a1 ∈ Finset.range (k - r + 1 - a0),
          (c ^ (k - r) * ((f1MultiFact ![a0, a1, k - r - a0 - a1] : ℂ))⁻¹) *
            f1IterP ![a0, a1, k - r - a0 - a1]
              (f1IterY ![a0, a1, k - r - a0 - a1] (f1Piece P r)) q) U
    refine Finset.analyticOnNhd_fun_sum _ fun r _ => Finset.analyticOnNhd_fun_sum _ fun a0 _ => Finset.analyticOnNhd_fun_sum _ fun a1 _ => ?_
    exact analyticOnNhd_const.mul (s1IterP_analyticOnNhd _ (s1IterY_analyticOnNhd _ (hP r).1))
  · intro q hq s hs
    change f1DropWeylConv c P k q.1 (s • q.2) = s ^ (m - k) * f1DropWeylConv c P k q.1 q.2
    rw [s1DropWeylConv_eq_fintype c P k (q.1, s • q.2), s1DropWeylConv_eq_fintype c P k q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs with h
    · have hy := s1IterY_homog (s1IdxVal α) (m - r.1) hU hUc (hP r.1).1 (hP r.1).2
      have hp := s1IterP_homog (s1IdxVal α) (m - r.1) hU hUc
        (s1IterY_analyticOnNhd _ (hP r.1).1) hy q hq s hs
      have hexp : m - (r.1 : ℤ) - ((s1IdxVal α 0 + s1IdxVal α 1 + s1IdxVal α 2 : ℕ) : ℤ) =
          m - (k : ℤ) := by
        change m - (r.1 : ℤ) - ((s1IdxLen α : ℕ) : ℤ) = m - (k : ℤ)
        omega
      rw [hp, hexp]
      ring
    · ring

private theorem s1Binom_div_sum (c d : ℂ) (n : ℕ) :
    (∑ a ∈ Finset.range (n + 1),
      (c ^ a * ((a.factorial : ℂ))⁻¹) * (d ^ (n - a) * (((n - a).factorial : ℂ))⁻¹)) =
    (c + d) ^ n * ((n.factorial : ℂ))⁻¹ := by
  have hfn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hch : (n.choose a : ℂ) * (a.factorial : ℂ) * ((n - a).factorial : ℂ) = (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial han
  have hfa : (a.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
  have hfna : ((n - a).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - a)
  field_simp [hfn, hfa, hfna]
  linear_combination (c ^ a * d ^ (n - a)) * hch.symm

/-- Composition law `exp(c ∑ ∂_y ∂_p) ∘ exp(d ∑ ∂_y ∂_p) = exp((c + d) ∑ ∂_y ∂_p)` on open `U`. -/
private theorem s1DropWeylConv_comp (c d : ℂ) {U : Set F1PhasePt} (hU : IsOpen U) {P : F1DropSym}
    (hP : ∀ r, AnalyticOnNhd ℂ (f1Piece P r) U) (k : ℕ) {q : F1PhasePt} (hq : q ∈ U) :
    f1DropWeylConv c (f1DropWeylConv d P) k q.1 q.2 = f1DropWeylConv (c + d) P k q.1 q.2 := by
  rw [s1DropWeylConv_eq_fintype, s1DropWeylConv_eq_fintype]
  have hinner : ∀ u : Fin (k + 1), ∀ α : S1Idx k,
      (if u.1 + s1IdxLen α = k then
        (c ^ s1IdxLen α * ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹) *
          f1IterP (s1IdxVal α) (f1IterY (s1IdxVal α) (f1Piece (f1DropWeylConv d P) u.1)) q
      else 0) =
      ∑ r : Fin (k + 1), ∑ β : S1Idx k,
        if u.1 + s1IdxLen α = k ∧ r.1 + s1IdxLen β = u.1 then
          (c ^ s1IdxLen α * ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹) *
          (d ^ s1IdxLen β * ((f1MultiFact (s1IdxVal β) : ℂ))⁻¹) *
          f1IterP (s1IdxVal α + s1IdxVal β) (f1IterY (s1IdxVal α + s1IdxVal β) (f1Piece P r.1)) q
        else 0 := by
    intro u α
    by_cases hu : u.1 + s1IdxLen α = k
    · rw [ite_eq_left (hu)]
      have hW : Set.EqOn (f1Piece (f1DropWeylConv d P) u.1)
          (fun z => ∑ r : Fin (k + 1), ∑ β : S1Idx k,
            if r.1 + s1IdxLen β = u.1 then
              (d ^ s1IdxLen β * ((f1MultiFact (s1IdxVal β) : ℂ))⁻¹) *
                f1IterP (s1IdxVal β) (f1IterY (s1IdxVal β) (f1Piece P r.1)) z
            else 0) U := by
        intro z _
        change f1DropWeylConv d P u.1 z.1 z.2 = _
        rw [s1DropWeylConv_eq_fintype]
        have hfin : ∀ F : ℕ → ℂ, (∀ a > u.1, F a = 0) →
            ∑ a : Fin (u.1 + 1), F a.1 = ∑ a : Fin (k + 1), F a.1 := by
          intro F hF
          rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun a _ ha => ?_
          exact hF a (by simp [Finset.mem_range] at ha; omega)
        rw [hfin (fun r => ∑ β : S1Idx u.1,
            if r + s1IdxLen β = u.1 then
              (d ^ s1IdxLen β * ((f1MultiFact (s1IdxVal β) : ℂ))⁻¹) *
                f1IterP (s1IdxVal β) (f1IterY (s1IdxVal β) (f1Piece P r)) z
            else 0) (fun r hr => Finset.sum_eq_zero fun β _ => ite_eq_right fun h => by omega)]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hru : r.1 ≤ u.1
        · have h1 : ∀ β : S1Idx u.1, (r.1 + s1IdxLen β = u.1) ↔ (s1IdxLen β = u.1 - r.1) :=
            fun _ => by omega
          have h2 : ∀ β : S1Idx k, (r.1 + s1IdxLen β = u.1) ↔ (s1IdxLen β = u.1 - r.1) :=
            fun _ => by omega
          simp_rw [h1, h2]
          have h3 := s1MultiSum_eq_fintype (k := u.1) (m := u.1 - r.1) (by omega)
            (fun γ => (d ^ (γ 0 + γ 1 + γ 2) * ((f1MultiFact γ : ℂ))⁻¹) *
              f1IterP γ (f1IterY γ (f1Piece P r.1)) z)
          have h4 := s1MultiSum_eq_fintype (k := k) (m := u.1 - r.1) (by omega)
            (fun γ => (d ^ (γ 0 + γ 1 + γ 2) * ((f1MultiFact γ : ℂ))⁻¹) *
              f1IterP γ (f1IterY γ (f1Piece P r.1)) z)
          exact h3.symm.trans h4
        · rw [Finset.sum_eq_zero fun β _ => ite_eq_right fun h => by omega,
              Finset.sum_eq_zero fun β _ => ite_eq_right fun h => by omega]
      rw [s1IterP_congr _ hU (s1IterY_congr _ hU hW) hq]
      have hana : ∀ r : Fin (k + 1), ∀ β : S1Idx k,
          AnalyticOnNhd ℂ (fun z =>
            if r.1 + s1IdxLen β = u.1 then
              (d ^ s1IdxLen β * ((f1MultiFact (s1IdxVal β) : ℂ))⁻¹) *
                f1IterP (s1IdxVal β) (f1IterY (s1IdxVal β) (f1Piece P r.1)) z
            else 0) U := by
        intro r β
        split_ifs
        · exact analyticOnNhd_const.mul (s1IterP_analyticOnNhd _ (s1IterY_analyticOnNhd _ (hP r.1)))
        · exact analyticOnNhd_const
      rw [s1IterP_congr _ hU (s1IterY_finset_sum Finset.univ _ hU _ (fun r _ =>
        Finset.analyticOnNhd_fun_sum _ fun β _ => hana r β)) hq]
      rw [s1IterP_finset_sum Finset.univ _ hU _ (fun r _ =>
        s1IterY_analyticOnNhd _ (Finset.analyticOnNhd_fun_sum _ fun β _ => hana r β)) hq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [s1IterP_congr _ hU (s1IterY_finset_sum Finset.univ _ hU _ (fun β _ => hana r β)) hq]
      rw [s1IterP_finset_sum Finset.univ _ hU _ (fun β _ => s1IterY_analyticOnNhd _ (hana r β)) hq,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      by_cases hβ : r.1 + s1IdxLen β = u.1
      · simp only [hu, hβ, true_and, ite_true]
        rw [s1IterP_congr _ hU (s1IterY_smul _ _ hU
            (s1IterP_analyticOnNhd _ (s1IterY_analyticOnNhd _ (hP r.1)))) hq]
        rw [s1IterP_smul _ _ hU
            (s1IterY_analyticOnNhd _ (s1IterP_analyticOnNhd _ (s1IterY_analyticOnNhd _ (hP r.1)))) hq]
        have hswap : Set.EqOn
            (f1IterY (s1IdxVal α) (f1IterP (s1IdxVal β) (f1IterY (s1IdxVal β) (f1Piece P r.1))))
            (f1IterP (s1IdxVal β) (f1IterY (s1IdxVal α + s1IdxVal β) (f1Piece P r.1))) U := by
          intro z hz
          rw [← s1IterP_iterY_comm (s1IdxVal β) (s1IdxVal α) hU (s1IterY_analyticOnNhd _ (hP r.1)) hz]
          exact s1IterP_congr _ hU (s1IterY_add_index (s1IdxVal α) (s1IdxVal β) hU (hP r.1)) hz
        rw [s1IterP_congr _ hU hswap hq,
          s1IterP_add_index (s1IdxVal α) (s1IdxVal β) hU (s1IterY_analyticOnNhd _ (hP r.1)) hq]
        ring
      · simp only [hu, hβ, true_and, ite_false]
        have hz : f1IterY (s1IdxVal α) (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by
          ext z; rw [s1IterY_const]; split_ifs <;> rfl
        rw [hz, s1IterP_const]
        simp
    · simp only [hu, false_and, ite_false]
      symm
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => rfl
  simp_rw [hinner]
  -- Swap (u, α) inside (r, β), collapse u, and group (α, β) by γ = α + β
  have hreord :
      (∑ u : Fin (k + 1), ∑ α : S1Idx k, ∑ r : Fin (k + 1), ∑ β : S1Idx k,
        if u.1 + s1IdxLen α = k ∧ r.1 + s1IdxLen β = u.1 then
          (c ^ s1IdxLen α * ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹) *
          (d ^ s1IdxLen β * ((f1MultiFact (s1IdxVal β) : ℂ))⁻¹) *
          f1IterP (s1IdxVal α + s1IdxVal β) (f1IterY (s1IdxVal α + s1IdxVal β) (f1Piece P r.1)) q
        else 0) =
      ∑ r : Fin (k + 1), ∑ α : S1Idx k, ∑ β : S1Idx k,
        if r.1 + s1IdxLen α + s1IdxLen β = k then
          (c ^ s1IdxLen α * ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹) *
          (d ^ s1IdxLen β * ((f1MultiFact (s1IdxVal β) : ℂ))⁻¹) *
          f1IterP (s1IdxVal α + s1IdxVal β) (f1IterY (s1IdxVal α + s1IdxVal β) (f1Piece P r.1)) q
        else 0 := by
    calc
      _ = ∑ r : Fin (k + 1), ∑ α : S1Idx k, ∑ β : S1Idx k, ∑ u : Fin (k + 1),
            if u.1 + s1IdxLen α = k ∧ r.1 + s1IdxLen β = u.1 then
              (c ^ s1IdxLen α * ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹) *
              (d ^ s1IdxLen β * ((f1MultiFact (s1IdxVal β) : ℂ))⁻¹) *
              f1IterP (s1IdxVal α + s1IdxVal β) (f1IterY (s1IdxVal α + s1IdxVal β) (f1Piece P r.1)) q
            else 0 := by
          simp_rw [← Fintype.sum_prod_type']
          let e : (Fin (k + 1) × S1Idx k × Fin (k + 1) × S1Idx k) ≃
              (Fin (k + 1) × S1Idx k × S1Idx k × Fin (k + 1)) :=
            { toFun := fun (u, α, r, β) => (r, α, β, u)
              invFun := fun (r, α, β, u) => (u, α, r, β)
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = _ := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun α _ =>
            Finset.sum_congr rfl fun β _ => ?_
          by_cases h : r.1 + s1IdxLen α + s1IdxLen β = k
          · rw [ite_eq_left (h)]
            have hcond : ∀ u : Fin (k + 1),
                (u.1 + s1IdxLen α = k ∧ r.1 + s1IdxLen β = u.1) ↔ (u.1 = r.1 + s1IdxLen β) := by
              intro u; omega
            simp_rw [hcond]
            exact s1Sum_fin_eq (by omega) (fun _ => _)
          · rw [ite_eq_right (fun hh => absurd hh h)]
            exact Finset.sum_eq_zero fun u _ => ite_eq_right fun ⟨h1, h2⟩ => h (by omega)
  rw [hreord]
  refine Finset.sum_congr rfl fun r _ => ?_
  -- Group (α, β) by γ = α + β using s1Sum_idx_add in reverse
  have hgroup :
      (∑ α : S1Idx k, ∑ β : S1Idx k,
        if r.1 + s1IdxLen α + s1IdxLen β = k then
          (c ^ s1IdxLen α * ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹) *
          (d ^ s1IdxLen β * ((f1MultiFact (s1IdxVal β) : ℂ))⁻¹) *
          f1IterP (s1IdxVal α + s1IdxVal β) (f1IterY (s1IdxVal α + s1IdxVal β) (f1Piece P r.1)) q
        else 0) =
      ∑ γ : S1Idx k,
        if r.1 + s1IdxLen γ = k then
          (∑ α : S1Idx k, ∑ β : S1Idx k,
            if s1IdxVal α + s1IdxVal β = s1IdxVal γ then
              (c ^ s1IdxLen α * ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹) *
              (d ^ s1IdxLen β * ((f1MultiFact (s1IdxVal β) : ℂ))⁻¹)
            else 0) *
          f1IterP (s1IdxVal γ) (f1IterY (s1IdxVal γ) (f1Piece P r.1)) q
        else 0 := by
    calc
      _ = ∑ α : S1Idx k, ∑ β : S1Idx k, ∑ γ : S1Idx k,
            if r.1 + s1IdxLen γ = k ∧ s1IdxVal α + s1IdxVal β = s1IdxVal γ then
              (c ^ s1IdxLen α * ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹) *
              (d ^ s1IdxLen β * ((f1MultiFact (s1IdxVal β) : ℂ))⁻¹) *
              f1IterP (s1IdxVal γ) (f1IterY (s1IdxVal γ) (f1Piece P r.1)) q
            else 0 := by
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
          by_cases h : r.1 + s1IdxLen α + s1IdxLen β = k
          · rw [ite_eq_left (h)]
            have hcond : ∀ γ : S1Idx k,
                (r.1 + s1IdxLen γ = k ∧ s1IdxVal α + s1IdxVal β = s1IdxVal γ) ↔
                (s1IdxVal α + s1IdxVal β = s1IdxVal γ) := by
              intro γ
              constructor
              · exact And.right
              · intro heq
                have hg : s1IdxLen γ = s1IdxLen α + s1IdxLen β := by
                  have c0 : (α 0).1 + (β 0).1 = (γ 0).1 := congrFun heq 0
                  have c1 : (α 1).1 + (β 1).1 = (γ 1).1 := congrFun heq 1
                  have c2 : (α 2).1 + (β 2).1 = (γ 2).1 := congrFun heq 2
                  unfold s1IdxLen; omega
                exact ⟨by omega, heq⟩
            simp_rw [hcond]
            symm
            rw [s1Sum_idx_add α β (by omega)]
            rfl
          · rw [ite_eq_right (fun hh => absurd hh h)]
            symm
            refine Finset.sum_eq_zero fun γ _ => ite_eq_right fun ⟨h1, h2⟩ => ?_
            have hg : s1IdxLen γ = s1IdxLen α + s1IdxLen β := by
              have c0 : (α 0).1 + (β 0).1 = (γ 0).1 := congrFun h2 0
              have c1 : (α 1).1 + (β 1).1 = (γ 1).1 := congrFun h2 1
              have c2 : (α 2).1 + (β 2).1 = (γ 2).1 := congrFun h2 2
              unfold s1IdxLen; omega
            exact h (by omega)
      _ = ∑ γ : S1Idx k, ∑ α : S1Idx k, ∑ β : S1Idx k,
            if r.1 + s1IdxLen γ = k ∧ s1IdxVal α + s1IdxVal β = s1IdxVal γ then
              (c ^ s1IdxLen α * ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹) *
              (d ^ s1IdxLen β * ((f1MultiFact (s1IdxVal β) : ℂ))⁻¹) *
              f1IterP (s1IdxVal γ) (f1IterY (s1IdxVal γ) (f1Piece P r.1)) q
            else 0 := by
          simp_rw [← Fintype.sum_prod_type']
          let e : (S1Idx k × S1Idx k × S1Idx k) ≃ (S1Idx k × S1Idx k × S1Idx k) :=
            { toFun := fun (α, β, γ) => (γ, α, β)
              invFun := fun (γ, α, β) => (α, β, γ)
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = _ := by
          refine Finset.sum_congr rfl fun γ _ => ?_
          by_cases hγ : r.1 + s1IdxLen γ = k
          · simp only [hγ, true_and, ite_true, Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
            split_ifs <;> ring
          · simp only [hγ, false_and, ite_false, Finset.sum_const_zero]
  rw [hgroup]
  refine Finset.sum_congr rfl fun γ _ => ?_
  split_ifs with hγ
  · congr 1
    -- Factor the (α, β) sum over the 3 coordinates and apply s1Binom_div_sum
    have h1d : ∀ (g : Fin (k + 1)),
        (∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
          if a.1 + b.1 = g.1 then
            (c ^ a.1 * ((a.1.factorial : ℂ))⁻¹) * (d ^ b.1 * ((b.1.factorial : ℂ))⁻¹)
          else 0) =
        (c + d) ^ g.1 * ((g.1.factorial : ℂ))⁻¹ := by
      intro g
      rw [← s1Binom_div_sum c d g.1]
      have hsub : ∀ a : Fin (k + 1),
          (∑ b : Fin (k + 1),
            if a.1 + b.1 = g.1 then
              (c ^ a.1 * ((a.1.factorial : ℂ))⁻¹) * (d ^ b.1 * ((b.1.factorial : ℂ))⁻¹)
            else 0) =
          if a.1 ≤ g.1 then
            (c ^ a.1 * ((a.1.factorial : ℂ))⁻¹) * (d ^ (g.1 - a.1) * (((g.1 - a.1).factorial : ℂ))⁻¹)
          else 0 := by
        intro a
        by_cases hag : a.1 ≤ g.1
        · rw [ite_eq_left (hag)]
          let b₀ : Fin (k + 1) := ⟨g.1 - a.1, by omega⟩
          rw [Finset.sum_eq_single b₀]
          · rw [ite_eq_left ((by simp [b₀]; omega))]
          · intro b _ hb
            rw [ite_eq_right (fun h => absurd (Fin.ext (by simp [b₀]; omega)) hb)]
          · intro hnot; exact absurd (Finset.mem_univ b₀) hnot
        · rw [ite_eq_right (fun h => absurd h hag)]
          exact Finset.sum_eq_zero fun b _ => ite_eq_right fun h => by omega
      simp_rw [hsub]
      rw [Fin.sum_univ_eq_sum_range (fun a => if a ≤ g.1 then
        (c ^ a * ((a.factorial : ℂ))⁻¹) * (d ^ (g.1 - a) * (((g.1 - a).factorial : ℂ))⁻¹) else 0) (k + 1),
        ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext a; simp only [Finset.mem_range, Finset.mem_filter]; omega
    let e : S1Idx k × S1Idx k ≃
        (Fin (k + 1) × Fin (k + 1)) × (Fin (k + 1) × Fin (k + 1)) × (Fin (k + 1) × Fin (k + 1)) :=
      { toFun := fun p => ((p.1 0, p.2 0), (p.1 1, p.2 1), (p.1 2, p.2 2))
        invFun := fun t => (![t.1.1, t.2.1.1, t.2.2.1], ![t.1.2, t.2.1.2, t.2.2.2])
        left_inv := fun p => by ext i <;> fin_cases i <;> rfl
        right_inv := fun _ => rfl }
    have hsplit :
        (∑ α : S1Idx k, ∑ β : S1Idx k,
          if s1IdxVal α + s1IdxVal β = s1IdxVal γ then
            (c ^ s1IdxLen α * ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹) *
            (d ^ s1IdxLen β * ((f1MultiFact (s1IdxVal β) : ℂ))⁻¹)
          else 0) =
        (∑ a0 : Fin (k + 1), ∑ b0 : Fin (k + 1),
          if a0.1 + b0.1 = (γ 0).1 then
            (c ^ a0.1 * ((a0.1.factorial : ℂ))⁻¹) * (d ^ b0.1 * ((b0.1.factorial : ℂ))⁻¹)
          else 0) *
        (∑ a1 : Fin (k + 1), ∑ b1 : Fin (k + 1),
          if a1.1 + b1.1 = (γ 1).1 then
            (c ^ a1.1 * ((a1.1.factorial : ℂ))⁻¹) * (d ^ b1.1 * ((b1.1.factorial : ℂ))⁻¹)
          else 0) *
        (∑ a2 : Fin (k + 1), ∑ b2 : Fin (k + 1),
          if a2.1 + b2.1 = (γ 2).1 then
            (c ^ a2.1 * ((a2.1.factorial : ℂ))⁻¹) * (d ^ b2.1 * ((b2.1.factorial : ℂ))⁻¹)
          else 0) := by
      rw [← Fintype.sum_prod_type']
      have htr := Fintype.sum_equiv e
        (fun p : S1Idx k × S1Idx k =>
          if s1IdxVal p.1 + s1IdxVal p.2 = s1IdxVal γ then
            (c ^ s1IdxLen p.1 * ((f1MultiFact (s1IdxVal p.1) : ℂ))⁻¹) *
            (d ^ s1IdxLen p.2 * ((f1MultiFact (s1IdxVal p.2) : ℂ))⁻¹)
          else 0)
        (fun t =>
          (if t.1.1.1 + t.1.2.1 = (γ 0).1 then
            (c ^ t.1.1.1 * ((t.1.1.1.factorial : ℂ))⁻¹) * (d ^ t.1.2.1 * ((t.1.2.1.factorial : ℂ))⁻¹)
          else 0) *
          (if t.2.1.1.1 + t.2.1.2.1 = (γ 1).1 then
            (c ^ t.2.1.1.1 * ((t.2.1.1.1.factorial : ℂ))⁻¹) * (d ^ t.2.1.2.1 * ((t.2.1.2.1.factorial : ℂ))⁻¹)
          else 0) *
          (if t.2.2.1.1 + t.2.2.2.1 = (γ 2).1 then
            (c ^ t.2.2.1.1 * ((t.2.2.1.1.factorial : ℂ))⁻¹) * (d ^ t.2.2.2.1 * ((t.2.2.2.1.factorial : ℂ))⁻¹)
          else 0)) fun p => by
        have hcond : (s1IdxVal p.1 + s1IdxVal p.2 = s1IdxVal γ) ↔
            ((p.1 0).1 + (p.2 0).1 = (γ 0).1 ∧ (p.1 1).1 + (p.2 1).1 = (γ 1).1 ∧
              (p.1 2).1 + (p.2 2).1 = (γ 2).1) := by
          constructor
          · intro h; exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
          · intro ⟨h0, h1, h2⟩; ext i; fin_cases i
            · exact h0
            · exact h1
            · exact h2
        have hfac :
            (c ^ s1IdxLen p.1 * ((f1MultiFact (s1IdxVal p.1) : ℂ))⁻¹) *
            (d ^ s1IdxLen p.2 * ((f1MultiFact (s1IdxVal p.2) : ℂ))⁻¹) =
            ((c ^ (p.1 0).1 * (((p.1 0).1.factorial : ℂ))⁻¹) *
              (d ^ (p.2 0).1 * (((p.2 0).1.factorial : ℂ))⁻¹)) *
            ((c ^ (p.1 1).1 * (((p.1 1).1.factorial : ℂ))⁻¹) *
              (d ^ (p.2 1).1 * (((p.2 1).1.factorial : ℂ))⁻¹)) *
            ((c ^ (p.1 2).1 * (((p.1 2).1.factorial : ℂ))⁻¹) *
              (d ^ (p.2 2).1 * (((p.2 2).1.factorial : ℂ))⁻¹)) := by
          unfold s1IdxLen f1MultiFact s1IdxVal
          push_cast
          rw [pow_add, pow_add, pow_add, pow_add, mul_inv, mul_inv, mul_inv, mul_inv]
          ring
        have he : e p = ((p.1 0, p.2 0), (p.1 1, p.2 1), (p.1 2, p.2 2)) := rfl
        rw [he]
        simp only [hcond]
        rw [hfac]
        by_cases h0 : (p.1 0).1 + (p.2 0).1 = (γ 0).1 <;>
          by_cases h1 : (p.1 1).1 + (p.2 1).1 = (γ 1).1 <;>
          by_cases h2 : (p.1 2).1 + (p.2 2).1 = (γ 2).1 <;>
          simp [h0, h1, h2]
      rw [htr]
      simp only [Fintype.sum_prod_type]
      symm
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a0 _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b0 _ => ?_
      conv_lhs => arg 1; rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      conv_lhs => arg 1; rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a2 _ => ?_
      rw [Finset.mul_sum]
    rw [hsplit, h1d (γ 0), h1d (γ 1), h1d (γ 2)]
    unfold s1IdxLen f1MultiFact s1IdxVal
    push_cast
    rw [pow_add, pow_add, mul_inv, mul_inv]
    ring
  · rfl

/-- Relation between `f1DropAdjoint` and `f1DropWeylConv 1 ∘ negMom`. -/
private def s1DropNegMom (P : F1DropSym) : F1DropSym :=
  fun r y p => P r y (-p)

private theorem s1DropAdjoint_eq_weylConv (P : F1DropSym) :
    f1DropAdjoint P = f1DropWeylConv 1 (s1DropNegMom P) := by
  ext k y p
  unfold f1DropAdjoint f1DropWeylConv f1MultiSum
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a0 _ =>
    Finset.sum_congr rfl fun a1 _ => ?_
  dsimp only
  have hfun : f1NegMom (f1Piece P r) = f1Piece (s1DropNegMom P) r := rfl
  rw [hfun]
  simp

private theorem s1DropNegMom_weylConv (c : ℂ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {P : F1DropSym} (hP : ∀ r, AnalyticOnNhd ℂ (f1Piece P r) U) (k : ℕ) {q : F1PhasePt} (hq : q ∈ U) :
    s1DropNegMom (f1DropWeylConv c P) k q.1 q.2 =
      f1DropWeylConv (-c) (s1DropNegMom P) k q.1 q.2 := by
  change f1DropWeylConv c P k q.1 (-q.2) = f1DropWeylConv (-c) (s1DropNegMom P) k q.1 q.2
  rw [s1DropWeylConv_eq_fintype c P k (q.1, -q.2), s1DropWeylConv_eq_fintype (-c) (s1DropNegMom P) k q]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun α _ => ?_
  split_ifs with h
  · have hy := s1IterY_negMom (s1IdxVal α) hU hUc (hP r.1)
    have hp := s1IterP_negMom (s1IdxVal α) hU hUc (s1IterY_analyticOnNhd (s1IdxVal α) (hP r.1)) hq
    have hpiece : f1Piece (s1DropNegMom P) r.1 = f1NegMom (f1Piece P r.1) := rfl
    rw [hpiece, s1IterP_congr _ hU hy hq, hp]
    change (c ^ s1IdxLen α * ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹) *
        f1NegMom (f1IterP (s1IdxVal α) (f1IterY (s1IdxVal α) (f1Piece P r.1))) q =
      ((-c) ^ s1IdxLen α * ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹) *
        ((-1 : ℂ) ^ s1IdxLen α *
          f1NegMom (f1IterP (s1IdxVal α) (f1IterY (s1IdxVal α) (f1Piece P r.1))) q)
    rw [neg_eq_neg_one_mul, mul_pow]
    have hneg1 : (-1 : ℂ) ^ s1IdxLen α * (-1 : ℂ) ^ s1IdxLen α = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination (c ^ s1IdxLen α * ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹ *
      f1NegMom (f1IterP (s1IdxVal α) (f1IterY (s1IdxVal α) (f1Piece P r.1))) q) * hneg1.symm
  · rfl

private theorem s1DropAdjoint_invol {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {P : F1DropSym} (hP : ∀ r, AnalyticOnNhd ℂ (f1Piece P r) U) (k : ℕ) {q : F1PhasePt} (hq : q ∈ U) :
    f1DropAdjoint (f1DropAdjoint P) k q.1 q.2 = P k q.1 q.2 := by
  rw [s1DropAdjoint_eq_weylConv, s1DropAdjoint_eq_weylConv]
  have hPneg : ∀ r, AnalyticOnNhd ℂ (f1Piece (s1DropNegMom P) r) U := fun r =>
    s1NegMom_analyticOnNhd hUc (hP r)
  have hcongr : ∀ r, Set.EqOn (f1Piece (s1DropNegMom (f1DropWeylConv 1 (s1DropNegMom P))) r)
      (f1Piece (f1DropWeylConv (-1) (s1DropNegMom (s1DropNegMom P))) r) U := fun r z hz =>
    s1DropNegMom_weylConv 1 hU hUc hPneg r hz
  have hnn : s1DropNegMom (s1DropNegMom P) = P := by
    ext r y p; simp [s1DropNegMom]
  have hstep : f1DropWeylConv 1 (s1DropNegMom (f1DropWeylConv 1 (s1DropNegMom P))) k q.1 q.2 =
      f1DropWeylConv 1 (f1DropWeylConv (-1) P) k q.1 q.2 := by
    rw [s1DropWeylConv_eq_fintype, s1DropWeylConv_eq_fintype]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun α _ => ?_
    split_ifs
    · congr 1
      exact s1IterP_congr _ hU (s1IterY_congr _ hU fun _ hz => by
        have h1 := hcongr r.1 hz
        rwa [hnn] at h1) hq
    · rfl
  rw [hstep, s1DropWeylConv_comp 1 (-1) hU hP k hq]
  have h0 : (1 : ℂ) + (-1 : ℂ) = 0 := by ring
  rw [h0, s1DropWeylConv_zero]

private theorem s1Weyl_adjoint_eq_negMom {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {P : F1DropSym} (hP : ∀ r, AnalyticOnNhd ℂ (f1Piece P r) U) (k : ℕ) {q : F1PhasePt} (hq : q ∈ U) :
    f1NormalToWeyl (f1DropAdjoint (f1WeylToNormal P)) k q.1 q.2 = P k q.1 (-q.2) := by
  unfold f1NormalToWeyl f1WeylToNormal
  rw [s1DropAdjoint_eq_weylConv]
  have hPneg : ∀ r, AnalyticOnNhd ℂ (f1Piece (s1DropNegMom P) r) U := fun r =>
    s1NegMom_analyticOnNhd hUc (hP r)
  have hcongr : ∀ r, Set.EqOn (f1Piece (s1DropNegMom (f1DropWeylConv (1 / 2) P)) r)
      (f1Piece (f1DropWeylConv (-(1 / 2)) (s1DropNegMom P)) r) U := fun r z hz =>
    s1DropNegMom_weylConv (1 / 2) hU hUc hP r hz
  have hstep1 : ∀ r, Set.EqOn
      (f1Piece (f1DropWeylConv 1 (s1DropNegMom (f1DropWeylConv (1 / 2) P))) r)
      (f1Piece (f1DropWeylConv 1 (f1DropWeylConv (-(1 / 2)) (s1DropNegMom P))) r) U := by
    intro r z hz
    change f1DropWeylConv 1 (s1DropNegMom (f1DropWeylConv (1 / 2) P)) r z.1 z.2 =
      f1DropWeylConv 1 (f1DropWeylConv (-(1 / 2)) (s1DropNegMom P)) r z.1 z.2
    rw [s1DropWeylConv_eq_fintype, s1DropWeylConv_eq_fintype]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun α _ => ?_
    split_ifs
    · congr 1; exact s1IterP_congr _ hU (s1IterY_congr _ hU (hcongr s.1)) hz
    · rfl
  have hstep2 : f1DropWeylConv (-(1 / 2)) (f1DropWeylConv 1 (s1DropNegMom (f1DropWeylConv (1 / 2) P))) k q.1 q.2 =
      f1DropWeylConv (-(1 / 2)) (f1DropWeylConv (1 + -(1 / 2)) (s1DropNegMom P)) k q.1 q.2 := by
    rw [s1DropWeylConv_eq_fintype, s1DropWeylConv_eq_fintype]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun α _ => ?_
    split_ifs
    · congr 1
      refine s1IterP_congr _ hU (s1IterY_congr _ hU (fun z hz => ?_)) hq
      exact (hstep1 r.1 hz).trans (s1DropWeylConv_comp 1 (-(1 / 2)) hU hPneg r.1 hz)
    · rfl
  rw [hstep2, s1DropWeylConv_comp (-(1 / 2)) (1 + -(1 / 2)) hU hPneg k hq]
  have h0 : -(1 / 2 : ℂ) + (1 + -(1 / 2)) = 0 := by ring
  rw [h0, s1DropWeylConv_zero]
  rfl

/-- Formal adjoint preserves analyticity, homogeneity, and Gevrey-1 bounds on conic open `U`. -/
private theorem s1DropAdjoint_isAnalytic {U : Set F1PhasePt} (m : ℤ) {P : F1DropSym}
    (hP : f1DropIsAnalytic m U P) : f1DropIsAnalytic m U (f1DropAdjoint P) := by
  rw [s1DropAdjoint_eq_weylConv]
  have hPneg : ∀ r, AnalyticOnNhd ℂ (f1Piece (s1DropNegMom P) r) U ∧
      f1IsHomog (m - r) U (f1Piece (s1DropNegMom P) r) := by
    intro r
    refine ⟨s1NegMom_analyticOnNhd hP.2.1 (hP.2.2.1 r).1, fun q hq c hc => ?_⟩
    have h1 := (hP.2.2.1 r).2 q hq (-c) (neg_ne_zero.mpr hc)
    have h2 := (hP.2.2.1 r).2 q hq (-1) (by norm_num)
    have hneg : -(c • q.2) = (-c) • q.2 := by rw [neg_smul]
    have hneg2 : -q.2 = (-1 : ℂ) • q.2 := by simp
    change P r q.1 (-(c • q.2)) = c ^ (m - r) * P r q.1 (-q.2)
    rw [hneg, hneg2]
    change f1Piece P r (q.1, (-c) • q.2) = c ^ (m - r) * f1Piece P r (q.1, (-1 : ℂ) • q.2)
    rw [h1, h2]
    have hz : (-c) ^ (m - (r : ℤ)) = c ^ (m - (r : ℤ)) * (-1 : ℂ) ^ (m - (r : ℤ)) := by
      rw [show -c = c * (-1) by ring, mul_zpow]
    rw [hz, mul_assoc]
  refine ⟨hP.1, hP.2.1, s1DropWeylConv_analytic_homog 1 hP.1 hP.2.1 m hPneg, ?_⟩
  intro K hK hKU
  obtain ⟨ρ, K', hρ, hK', hK'U, hbuf⟩ := s1Compact_polydisc_buffer hP.1 hK hKU
  let Kneg : Set F1PhasePt := s1NegMomCLM '' K'
  have hKneg : IsCompact Kneg := hK'.image s1NegMomCLM.continuous
  have hKnegU : Kneg ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact s1NegMom_mem hP.2.1 (hK'U hz)
  obtain ⟨M, A₀, hM, hA₀, hbP⟩ := hP.2.2.2 Kneg hKneg hKnegU
  let A : ℝ := 2 * max A₀ (3 / ρ ^ 2)
  have hApos : 0 < A := by
    have : 0 < max A₀ (3 / ρ ^ 2) := lt_of_lt_of_le hA₀ (le_max_left _ _)
    linarith
  refine ⟨M, A, hM, hApos, fun k q hq => ?_⟩
  have hqsub : Metric.closedBall q.1 ρ ×ˢ Metric.closedBall q.2 ρ ⊆ U := (hbuf q hq).trans hK'U
  have hterm : ∀ r : ℕ, r ≤ k →
      ‖f1MultiSum (k - r) fun α =>
        ((1 : ℂ) ^ (k - r) * ((f1MultiFact α : ℂ))⁻¹) *
          f1IterP α (f1IterY α (f1Piece (s1DropNegMom P) r)) q‖ ≤
      M * (A / 2) ^ k * (k.factorial : ℝ) := by
    intro r hrk
    let d := k - r
    have hbound_α : ∀ α : Fin 3 → ℕ, α 0 + α 1 + α 2 = d →
        ‖((1 : ℂ) ^ d * ((f1MultiFact α : ℂ))⁻¹) *
          f1IterP α (f1IterY α (f1Piece (s1DropNegMom P) r)) q‖ ≤
        M * A₀ ^ r * (1 / ρ ^ 2) ^ d * (k.factorial : ℝ) := by
      intro α hα
      have hC := s1Cauchy_6D hP.1 (hPneg r).1 hρ hρ (by positivity) hqsub
        (fun z hz => hbP r (s1NegMomCLM z) ⟨z, hbuf q hq hz, rfl⟩) α α
      rw [hα] at hC
      have hαpos : (0 : ℝ) < (f1MultiFact α : ℝ) := by
        unfold f1MultiFact
        exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
          (Nat.factorial_pos _)
      have hfact : (r.factorial : ℝ) * (f1MultiFact α : ℝ) ≤ (k.factorial : ℝ) := by
        have h1 : f1MultiFact α ≤ d.factorial := by rw [← hα]; exact s1MultiFact_le_len_fact α
        have h2 : r.factorial * d.factorial ≤ k.factorial := by
          have hmul := s1Fact_mul_le r d
          have hsum : r + d = k := by omega
          rwa [hsum] at hmul
        exact_mod_cast le_trans (Nat.mul_le_mul_left _ h1) h2
      rw [one_pow, one_mul, norm_mul, norm_inv, Complex.norm_natCast]
      have h1 := mul_le_mul_of_nonneg_left hC (inv_nonneg.mpr hαpos.le)
      have hsimp : (f1MultiFact α : ℝ)⁻¹ *
          ((M * A₀ ^ r * (r.factorial : ℝ)) * (f1MultiFact α : ℝ) * (f1MultiFact α : ℝ) /
            (ρ ^ d * ρ ^ d)) =
          M * A₀ ^ r * (1 / ρ ^ 2) ^ d * ((r.factorial : ℝ) * (f1MultiFact α : ℝ)) := by
        have hαne : (f1MultiFact α : ℝ) ≠ 0 := hαpos.ne'
        have hρne : ρ ≠ 0 := hρ.ne'
        rw [one_div, inv_pow, ← pow_mul, mul_comm 2 d, pow_mul, sq]
        field_simp [hαne, hρne]
      rw [hsimp] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left hfact (by positivity))
    have hms := s1MultiSum_norm_le d _ _ (by positivity) hbound_α
    have h3d : (3 : ℝ) ^ d * (M * A₀ ^ r * (1 / ρ ^ 2) ^ d * (k.factorial : ℝ)) =
        M * (A₀ ^ r * (3 / ρ ^ 2) ^ d) * (k.factorial : ℝ) := by
      rw [div_pow, div_pow, one_pow]; ring
    rw [h3d] at hms
    have hA₀le : A₀ ≤ A / 2 := by
      change A₀ ≤ 2 * max A₀ (3 / ρ ^ 2) / 2
      linarith [le_max_left A₀ (3 / ρ ^ 2)]
    have hρle : 3 / ρ ^ 2 ≤ A / 2 := by
      change 3 / ρ ^ 2 ≤ 2 * max A₀ (3 / ρ ^ 2) / 2
      linarith [le_max_right A₀ (3 / ρ ^ 2)]
    have hpow : A₀ ^ r * (3 / ρ ^ 2) ^ d ≤ (A / 2) ^ k := by
      have hsum : r + d = k := by omega
      calc
        A₀ ^ r * (3 / ρ ^ 2) ^ d ≤ (A / 2) ^ r * (A / 2) ^ d :=
          mul_le_mul (pow_le_pow_left₀ hA₀.le hA₀le r) (pow_le_pow_left₀ (by positivity) hρle d)
            (by positivity) (by positivity)
        _ = (A / 2) ^ (r + d) := by rw [pow_add]
        _ = (A / 2) ^ k := by rw [hsum]
    exact le_trans hms (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow hM) (Nat.cast_nonneg _))
  unfold f1DropWeylConv
  have h2k : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
    have hnat : ∀ n : ℕ, n + 1 ≤ 2 ^ n := fun n => by
      induction n with
      | zero => norm_num
      | succ n ih =>
        have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
        have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        omega
    exact_mod_cast hnat k
  calc
    ‖∑ r ∈ Finset.range (k + 1), f1MultiSum (k - r) fun α =>
        ((1 : ℂ) ^ (k - r) * ((f1MultiFact α : ℂ))⁻¹) *
          f1IterP α (f1IterY α (f1Piece (s1DropNegMom P) r)) q‖
        ≤ ∑ r ∈ Finset.range (k + 1),
            ‖f1MultiSum (k - r) fun α =>
              ((1 : ℂ) ^ (k - r) * ((f1MultiFact α : ℂ))⁻¹) *
                f1IterP α (f1IterY α (f1Piece (s1DropNegMom P) r)) q‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ Finset.range (k + 1), (M * (A / 2) ^ k * (k.factorial : ℝ)) :=
          Finset.sum_le_sum fun r hr => hterm r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
    _ = ((k + 1 : ℕ) : ℝ) * (M * (A / 2) ^ k * (k.factorial : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ k * (M * (A / 2) ^ k * (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right h2k (by positivity)
    _ = M * A ^ k * (k.factorial : ℝ) := by
          rw [div_pow]
          have h2ne : (2 : ℝ) ^ k ≠ 0 := by positivity
          field_simp [h2ne]

/-- 1D combinatorial identity underlying `(P ∘ Q)^* = Q^* ∘ P^*`, proved via Vandermonde's identity. -/
private theorem s1AdjRev1D (m1 n1 m2 n2 : ℕ) (hbal : m1 + m2 = n1 + n2) :
    ∑ α ∈ Finset.range (min m1 n2 + 1),
      (-1 : ℂ) ^ α * (((m1 + m2 - α).factorial : ℂ)) /
        ((α.factorial : ℂ) * ((m1 - α).factorial : ℂ) * (m2.factorial : ℂ) *
          (n1.factorial : ℂ) * ((n2 - α).factorial : ℂ)) =
    if m1 ≤ n1 then
      (((m1.factorial : ℂ) * ((n1 - m1).factorial : ℂ) * (n2.factorial : ℂ)))⁻¹
    else 0 := by
  have hterm : ∀ α ∈ Finset.range (min m1 n2 + 1),
      (-1 : ℂ) ^ α * (((m1 + m2 - α).factorial : ℂ)) /
        ((α.factorial : ℂ) * ((m1 - α).factorial : ℂ) * (m2.factorial : ℂ) *
          (n1.factorial : ℂ) * ((n2 - α).factorial : ℂ)) =
      ∑ a ∈ Finset.range (n1 + 1),
        if a + α ≤ m1 ∧ n1 - a ≤ m2 then
          ((-1 : ℂ) ^ α / ((α.factorial : ℂ) * ((m1 - α - a).factorial : ℂ))) *
            (((a.factorial : ℂ) * ((n1 - a).factorial : ℂ) * ((m2 - (n1 - a)).factorial : ℂ)))⁻¹
        else 0 := by
    intro α hα
    have hαle : α ≤ min m1 n2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hα)
    have hα1 : α ≤ m1 := le_trans hαle (min_le_left _ _)
    have hα2 : α ≤ n2 := le_trans hαle (min_le_right _ _)
    let g1 := m1 - α
    let g2 := m2
    have hsum_g : g1 + g2 = m1 + m2 - α := by omega
    have hvd := Nat.add_choose_eq g1 g2 n1
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => g1.choose a * g2.choose b)] at hvd
    have hvdC : (((g1 + g2).choose n1 : ℕ) : ℂ) =
        ∑ a ∈ Finset.range (n1 + 1), ((g1.choose a : ℕ) : ℂ) * ((g2.choose (n1 - a) : ℕ) : ℂ) := by
      exact_mod_cast hvd
    have hn1le : n1 ≤ g1 + g2 := by omega
    have hsub_n1 : g1 + g2 - n1 = n2 - α := by omega
    have hch_lhs : (((g1 + g2).choose n1 : ℕ) : ℂ) * (n1.factorial : ℂ) * ((n2 - α).factorial : ℂ) =
        ((m1 + m2 - α).factorial : ℂ) := by
      rw [← hsub_n1, ← hsum_g]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hn1le
    have hLHS_rew : (-1 : ℂ) ^ α * (((m1 + m2 - α).factorial : ℂ)) /
          ((α.factorial : ℂ) * ((m1 - α).factorial : ℂ) * (m2.factorial : ℂ) *
            (n1.factorial : ℂ) * ((n2 - α).factorial : ℂ)) =
        ((-1 : ℂ) ^ α / ((α.factorial : ℂ) * (g1.factorial : ℂ) * (g2.factorial : ℂ))) *
          (((g1 + g2).choose n1 : ℕ) : ℂ) := by
      have hfα : (α.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero α
      have hfg1 : (g1.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero g1
      have hfg2 : (g2.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero g2
      have hfn1 : (n1.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n1
      have hfn2 : ((n2 - α).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n2 - α)
      change ((-1 : ℂ) ^ α * ((m1 + m2 - α).factorial : ℂ)) /
          ((α.factorial : ℂ) * (g1.factorial : ℂ) * (g2.factorial : ℂ) *
            (n1.factorial : ℂ) * ((n2 - α).factorial : ℂ)) = _
      rw [← hch_lhs]
      field_simp [hfα, hfg1, hfg2, hfn1, hfn2]
    rw [hLHS_rew, hvdC, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    by_cases hcond : a + α ≤ m1 ∧ n1 - a ≤ m2
    · rw [ite_eq_left (hcond)]
      have hag1 : a ≤ g1 := by omega
      have hcg2 : n1 - a ≤ g2 := hcond.2
      have hc1 : ((g1.choose a : ℕ) : ℂ) * (a.factorial : ℂ) * ((g1 - a).factorial : ℂ) =
          (g1.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hag1
      have hc2 : ((g2.choose (n1 - a) : ℕ) : ℂ) * ((n1 - a).factorial : ℂ) *
          ((g2 - (n1 - a)).factorial : ℂ) = (g2.factorial : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hcg2
      have hsubeq : g1 - a = m1 - α - a := rfl
      rw [hsubeq] at hc1
      have hfα : (α.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero α
      have hfg1 : (g1.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero g1
      have hfg2 : (g2.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero g2
      have hfa : (a.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
      have hf1 : ((m1 - α - a).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hf2 : ((n1 - a).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hf3 : ((m2 - (n1 - a)).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hr1 : ((g1.choose a : ℕ) : ℂ) / (g1.factorial : ℂ) =
          ((a.factorial : ℂ) * ((m1 - α - a).factorial : ℂ))⁻¹ := by
        field_simp [hfg1, hfa, hf1]; linear_combination hc1
      have hr2 : ((g2.choose (n1 - a) : ℕ) : ℂ) / (g2.factorial : ℂ) =
          (((n1 - a).factorial : ℂ) * ((m2 - (n1 - a)).factorial : ℂ))⁻¹ := by
        field_simp [hfg2, hf2, hf3]; linear_combination hc2
      calc
        ((-1 : ℂ) ^ α / ((α.factorial : ℂ) * (g1.factorial : ℂ) * (g2.factorial : ℂ))) *
            (((g1.choose a : ℕ) : ℂ) * ((g2.choose (n1 - a) : ℕ) : ℂ))
            = ((-1 : ℂ) ^ α / (α.factorial : ℂ)) *
              (((g1.choose a : ℕ) : ℂ) / (g1.factorial : ℂ)) *
              (((g2.choose (n1 - a) : ℕ) : ℂ) / (g2.factorial : ℂ)) := by ring
        _ = ((-1 : ℂ) ^ α / (α.factorial : ℂ)) *
              ((a.factorial : ℂ) * ((m1 - α - a).factorial : ℂ))⁻¹ *
              (((n1 - a).factorial : ℂ) * ((m2 - (n1 - a)).factorial : ℂ))⁻¹ := by rw [hr1, hr2]
        _ = ((-1 : ℂ) ^ α / ((α.factorial : ℂ) * ((m1 - α - a).factorial : ℂ))) *
              (((a.factorial : ℂ) * ((n1 - a).factorial : ℂ) *
                ((m2 - (n1 - a)).factorial : ℂ)))⁻¹ := by
              rw [mul_inv, mul_inv, mul_inv, mul_inv]; ring
    · rw [ite_eq_right (fun h => absurd h hcond)]
      by_cases h1 : a + α ≤ m1
      · have h2 : g2 < n1 - a := by omega
        rw [Nat.choose_eq_zero_of_lt h2]; simp
      · have h2 : g1 < a := by omega
        rw [Nat.choose_eq_zero_of_lt h2]; simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hinner : ∀ a ∈ Finset.range (n1 + 1),
      (∑ α ∈ Finset.range (min m1 n2 + 1),
        if a + α ≤ m1 ∧ n1 - a ≤ m2 then
          ((-1 : ℂ) ^ α / ((α.factorial : ℂ) * ((m1 - α - a).factorial : ℂ))) *
            (((a.factorial : ℂ) * ((n1 - a).factorial : ℂ) * ((m2 - (n1 - a)).factorial : ℂ)))⁻¹
        else 0) =
      if a = m1 then
        (((m1.factorial : ℂ) * ((n1 - m1).factorial : ℂ) * (n2.factorial : ℂ)))⁻¹
      else 0 := by
    intro a ha
    have han1 : a ≤ n1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    by_cases hcond : a ≤ m1 ∧ n1 - a ≤ m2
    · have hle_n2 : m1 - a ≤ n2 := by omega
      have hsub_range :
          (∑ α ∈ Finset.range (min m1 n2 + 1),
            if a + α ≤ m1 ∧ n1 - a ≤ m2 then
              ((-1 : ℂ) ^ α / ((α.factorial : ℂ) * ((m1 - α - a).factorial : ℂ))) *
                (((a.factorial : ℂ) * ((n1 - a).factorial : ℂ) * ((m2 - (n1 - a)).factorial : ℂ)))⁻¹
            else 0) =
          (∑ α ∈ Finset.range (m1 - a + 1),
            ((-1 : ℂ) ^ α * ((α.factorial : ℂ))⁻¹) *
              ((1 : ℂ) ^ (m1 - a - α) * (((m1 - a - α).factorial : ℂ))⁻¹)) *
            (((a.factorial : ℂ) * ((n1 - a).factorial : ℂ) * ((m2 - (n1 - a)).factorial : ℂ)))⁻¹ := by
        rw [← Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr ?_ (fun α _ => ?_)
        · ext α; simp only [Finset.mem_range, Finset.mem_filter]; omega
        · have hsub : m1 - α - a = m1 - a - α := by omega
          rw [hsub, one_pow, one_mul, div_eq_mul_inv, mul_inv]
          ring
      rw [hsub_range, s1Binom_div_sum (-1) 1 (m1 - a)]
      have h0 : (-1 : ℂ) + 1 = 0 := by ring
      rw [h0]
      by_cases ham1 : a = m1
      · subst ham1
        have hm2sub : m2 - (n1 - a) = n2 := by omega
        simp [hm2sub]
      · have hpos : m1 - a ≠ 0 := by omega
        rw [zero_pow hpos, zero_mul, zero_mul, ite_eq_right (fun h => absurd h ham1)]
    · have hne : a ≠ m1 := by
        intro heq; subst heq; exact hcond ⟨le_refl _, by omega⟩
      rw [ite_eq_right (fun h => absurd h hne)]
      refine Finset.sum_eq_zero fun α _ => ite_eq_right fun h => hcond ⟨by omega, h.2⟩
  rw [Finset.sum_congr rfl hinner]
  by_cases hm1 : m1 ≤ n1
  · rw [ite_eq_left (hm1), Finset.sum_eq_single m1]
    · simp
    · intro a _ ha; rw [ite_eq_right (fun h => absurd h ha)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm1)) hnot
  · rw [ite_eq_right (fun h => absurd h hm1)]
    exact Finset.sum_eq_zero fun a ha => ite_eq_right fun h =>
      hm1 (by have := Finset.mem_range.mp ha; omega)

/-- Formal adjoint reverses normal products: `(P ∘ Q)^* = Q^* ∘ P^*` on conic open `U`. -/
private theorem s1DropAdjoint_prod {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {P Q : F1DropSym} (hP : ∀ r, AnalyticOnNhd ℂ (f1Piece P r) U)
    (hQ : ∀ s, AnalyticOnNhd ℂ (f1Piece Q s) U) (k : ℕ) {q : F1PhasePt} (hq : q ∈ U) :
    f1DropAdjoint (f1DropProd P Q) k q.1 q.2 =
      f1DropProd (f1DropAdjoint Q) (f1DropAdjoint P) k q.1 q.2 := by
  let Pt : ℕ → F1PhasePt → ℂ := fun r => f1NegMom (f1Piece P r)
  let Qt : ℕ → F1PhasePt → ℂ := fun s => f1NegMom (f1Piece Q s)
  have hPt : ∀ r, AnalyticOnNhd ℂ (Pt r) U := fun r => s1NegMom_analyticOnNhd hUc (hP r)
  have hQt : ∀ s, AnalyticOnNhd ℂ (Qt s) U := fun s => s1NegMom_analyticOnNhd hUc (hQ s)
  let term : Fin (k + 1) → Fin (k + 1) → S1Idx k → S1Idx k → S1Idx k → S1Idx k → ℂ :=
    fun r s m1 n1 m2 n2 =>
      f1IterP (s1IdxVal m1) (f1IterY (s1IdxVal n1) (Pt r.1)) q *
      f1IterP (s1IdxVal m2) (f1IterY (s1IdxVal n2) (Qt s.1)) q
  let coeff1D : ℕ → ℕ → ℕ → ℕ → ℂ := fun m1 n1 m2 n2 =>
    if m1 + m2 = n1 + n2 ∧ m1 ≤ n1 then
      (((m1.factorial : ℂ) * ((n1 - m1).factorial : ℂ) * (n2.factorial : ℂ)))⁻¹
    else 0
  let Sbig : ℂ :=
    ∑ r : Fin (k + 1), ∑ s : Fin (k + 1),
      ∑ m1 : S1Idx k, ∑ n1 : S1Idx k, ∑ m2 : S1Idx k, ∑ n2 : S1Idx k,
        if r.1 + s.1 + s1IdxLen m1 + s1IdxLen m2 = k then
          coeff1D (m1 0).1 (n1 0).1 (m2 0).1 (n2 0).1 *
          coeff1D (m1 1).1 (n1 1).1 (m2 1).1 (n2 1).1 *
          coeff1D (m1 2).1 (n1 2).1 (m2 2).1 (n2 2).1 *
          term r s m1 n1 m2 n2
        else 0
  -- RHS: expand (Q^* ∘ P^*)_k directly into Sbig (with a = m1, b = n2, c = n1 - m1 = m2 - n2)
  have hRHS : f1DropProd (f1DropAdjoint Q) (f1DropAdjoint P) k q.1 q.2 = Sbig := by
    rw [s1DropProd_eq_fintype]
    have hstep : ∀ u v : Fin (k + 1), ∀ c : S1Idx k,
        (if u.1 + v.1 + s1IdxLen c = k then
          ((f1MultiFact (s1IdxVal c) : ℂ))⁻¹ *
            f1IterP (s1IdxVal c) (f1Piece (f1DropAdjoint Q) u.1) q *
            f1IterY (s1IdxVal c) (f1Piece (f1DropAdjoint P) v.1) q
        else 0) =
        ∑ r : Fin (k + 1), ∑ s : Fin (k + 1), ∑ a : S1Idx k, ∑ b : S1Idx k,
          if u.1 + v.1 + s1IdxLen c = k ∧ s.1 + s1IdxLen b = u.1 ∧ r.1 + s1IdxLen a = v.1 then
            (((f1MultiFact (s1IdxVal a) : ℂ))⁻¹ * ((f1MultiFact (s1IdxVal c) : ℂ))⁻¹ *
              ((f1MultiFact (s1IdxVal b) : ℂ))⁻¹) *
            (f1IterP (s1IdxVal a) (f1IterY (s1IdxVal a + s1IdxVal c) (Pt r.1)) q *
             f1IterP (s1IdxVal b + s1IdxVal c) (f1IterY (s1IdxVal b) (Qt s.1)) q)
          else 0 := by
      intro u v c
      by_cases huv : u.1 + v.1 + s1IdxLen c = k
      · rw [ite_eq_left (huv)]
        have hQu : Set.EqOn (f1Piece (f1DropAdjoint Q) u.1)
            (fun z => ∑ s : Fin (k + 1), ∑ b : S1Idx k,
              if s.1 + s1IdxLen b = u.1 then
                ((f1MultiFact (s1IdxVal b) : ℂ))⁻¹ *
                  f1IterP (s1IdxVal b) (f1IterY (s1IdxVal b) (Qt s.1)) z
              else 0) U := by
          intro z _
          rw [s1DropAdjoint_eq_weylConv]; change f1DropWeylConv 1 (s1DropNegMom Q) u.1 z.1 z.2 = _
          rw [s1DropWeylConv_eq_fintype]
          have hfin : ∀ F : ℕ → ℂ, (∀ x > u.1, F x = 0) →
              ∑ x : Fin (u.1 + 1), F x.1 = ∑ x : Fin (k + 1), F x.1 := by
            intro F hF
            rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
            refine Finset.sum_subset (Finset.range_mono (by omega)) fun x _ hx =>
              hF x (by simp [Finset.mem_range] at hx; omega)
          rw [hfin (fun s => ∑ b : S1Idx u.1,
              if s + s1IdxLen b = u.1 then
                ((1 : ℂ) ^ s1IdxLen b * ((f1MultiFact (s1IdxVal b) : ℂ))⁻¹) *
                  f1IterP (s1IdxVal b) (f1IterY (s1IdxVal b) (f1Piece (s1DropNegMom Q) s)) z
              else 0) (fun s hs => Finset.sum_eq_zero fun b _ => ite_eq_right fun h => by omega)]
          refine Finset.sum_congr rfl fun s _ => ?_
          by_cases hsu : s.1 ≤ u.1
          · have h1 : ∀ b : S1Idx u.1, (s.1 + s1IdxLen b = u.1) ↔ (s1IdxLen b = u.1 - s.1) :=
              fun _ => by omega
            have h2 : ∀ b : S1Idx k, (s.1 + s1IdxLen b = u.1) ↔ (s1IdxLen b = u.1 - s.1) :=
              fun _ => by omega
            simp_rw [h1, h2, one_pow, one_mul]
            exact (s1MultiSum_eq_fintype (k := u.1) (m := u.1 - s.1) (by omega)
              (fun b => ((f1MultiFact b : ℂ))⁻¹ * f1IterP b (f1IterY b (Qt s.1)) z)).symm.trans
              (s1MultiSum_eq_fintype (k := k) (m := u.1 - s.1) (by omega)
                (fun b => ((f1MultiFact b : ℂ))⁻¹ * f1IterP b (f1IterY b (Qt s.1)) z))
          · rw [Finset.sum_eq_zero fun b _ => ite_eq_right fun h => by omega,
                Finset.sum_eq_zero fun b _ => ite_eq_right fun h => by omega]
        have hPv : Set.EqOn (f1Piece (f1DropAdjoint P) v.1)
            (fun z => ∑ r : Fin (k + 1), ∑ a : S1Idx k,
              if r.1 + s1IdxLen a = v.1 then
                ((f1MultiFact (s1IdxVal a) : ℂ))⁻¹ *
                  f1IterP (s1IdxVal a) (f1IterY (s1IdxVal a) (Pt r.1)) z
              else 0) U := by
          intro z _
          rw [s1DropAdjoint_eq_weylConv]; change f1DropWeylConv 1 (s1DropNegMom P) v.1 z.1 z.2 = _
          rw [s1DropWeylConv_eq_fintype]
          have hfin : ∀ F : ℕ → ℂ, (∀ x > v.1, F x = 0) →
              ∑ x : Fin (v.1 + 1), F x.1 = ∑ x : Fin (k + 1), F x.1 := by
            intro F hF
            rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
            refine Finset.sum_subset (Finset.range_mono (by omega)) fun x _ hx =>
              hF x (by simp [Finset.mem_range] at hx; omega)
          rw [hfin (fun r => ∑ a : S1Idx v.1,
              if r + s1IdxLen a = v.1 then
                ((1 : ℂ) ^ s1IdxLen a * ((f1MultiFact (s1IdxVal a) : ℂ))⁻¹) *
                  f1IterP (s1IdxVal a) (f1IterY (s1IdxVal a) (f1Piece (s1DropNegMom P) r)) z
              else 0) (fun r hr => Finset.sum_eq_zero fun a _ => ite_eq_right fun h => by omega)]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hrv : r.1 ≤ v.1
          · have h1 : ∀ a : S1Idx v.1, (r.1 + s1IdxLen a = v.1) ↔ (s1IdxLen a = v.1 - r.1) :=
              fun _ => by omega
            have h2 : ∀ a : S1Idx k, (r.1 + s1IdxLen a = v.1) ↔ (s1IdxLen a = v.1 - r.1) :=
              fun _ => by omega
            simp_rw [h1, h2, one_pow, one_mul]
            exact (s1MultiSum_eq_fintype (k := v.1) (m := v.1 - r.1) (by omega)
              (fun a => ((f1MultiFact a : ℂ))⁻¹ * f1IterP a (f1IterY a (Pt r.1)) z)).symm.trans
              (s1MultiSum_eq_fintype (k := k) (m := v.1 - r.1) (by omega)
                (fun a => ((f1MultiFact a : ℂ))⁻¹ * f1IterP a (f1IterY a (Pt r.1)) z))
          · rw [Finset.sum_eq_zero fun a _ => ite_eq_right fun h => by omega,
                Finset.sum_eq_zero fun a _ => ite_eq_right fun h => by omega]
        rw [s1IterP_congr _ hU hQu hq, s1IterY_congr _ hU hPv hq]
        have hanaQ : ∀ s : Fin (k + 1), ∀ b : S1Idx k,
            AnalyticOnNhd ℂ (fun z => if s.1 + s1IdxLen b = u.1 then
              ((f1MultiFact (s1IdxVal b) : ℂ))⁻¹ *
                f1IterP (s1IdxVal b) (f1IterY (s1IdxVal b) (Qt s.1)) z else 0) U := by
          intro s b; split_ifs
          · exact analyticOnNhd_const.mul (s1IterP_analyticOnNhd _ (s1IterY_analyticOnNhd _ (hQt s.1)))
          · exact analyticOnNhd_const
        have hanaP : ∀ r : Fin (k + 1), ∀ a : S1Idx k,
            AnalyticOnNhd ℂ (fun z => if r.1 + s1IdxLen a = v.1 then
              ((f1MultiFact (s1IdxVal a) : ℂ))⁻¹ *
                f1IterP (s1IdxVal a) (f1IterY (s1IdxVal a) (Pt r.1)) z else 0) U := by
          intro r a; split_ifs
          · exact analyticOnNhd_const.mul (s1IterP_analyticOnNhd _ (s1IterY_analyticOnNhd _ (hPt r.1)))
          · exact analyticOnNhd_const
        rw [s1IterP_finset_sum Finset.univ _ hU _ (fun s _ => Finset.analyticOnNhd_fun_sum _ fun b _ => hanaQ s b) hq,
          s1IterY_finset_sum Finset.univ _ hU _ (fun r _ => Finset.analyticOnNhd_fun_sum _ fun a _ => hanaP r a) hq]
        have hQsum : ∀ s : Fin (k + 1),
            f1IterP (s1IdxVal c) (fun z => ∑ b : S1Idx k,
              if s.1 + s1IdxLen b = u.1 then
                ((f1MultiFact (s1IdxVal b) : ℂ))⁻¹ *
                  f1IterP (s1IdxVal b) (f1IterY (s1IdxVal b) (Qt s.1)) z else 0) q =
            ∑ b : S1Idx k, if s.1 + s1IdxLen b = u.1 then
              ((f1MultiFact (s1IdxVal b) : ℂ))⁻¹ *
                f1IterP (s1IdxVal b + s1IdxVal c) (f1IterY (s1IdxVal b) (Qt s.1)) q else 0 := by
          intro s
          rw [s1IterP_finset_sum Finset.univ _ hU _ (fun b _ => hanaQ s b) hq]
          refine Finset.sum_congr rfl fun b _ => ?_
          split_ifs
          · rw [s1IterP_smul _ _ hU (s1IterP_analyticOnNhd _ (s1IterY_analyticOnNhd _ (hQt s.1))) hq,
              s1IterP_add_index _ _ hU (s1IterY_analyticOnNhd _ (hQt s.1)) hq,
              add_comm (s1IdxVal c) (s1IdxVal b)]
          · rw [s1IterP_const]; simp
        have hPsum : ∀ r : Fin (k + 1),
            f1IterY (s1IdxVal c) (fun z => ∑ a : S1Idx k,
              if r.1 + s1IdxLen a = v.1 then
                ((f1MultiFact (s1IdxVal a) : ℂ))⁻¹ *
                  f1IterP (s1IdxVal a) (f1IterY (s1IdxVal a) (Pt r.1)) z else 0) q =
            ∑ a : S1Idx k, if r.1 + s1IdxLen a = v.1 then
              ((f1MultiFact (s1IdxVal a) : ℂ))⁻¹ *
                f1IterP (s1IdxVal a) (f1IterY (s1IdxVal a + s1IdxVal c) (Pt r.1)) q else 0 := by
          intro r
          rw [s1IterY_finset_sum Finset.univ _ hU _ (fun a _ => hanaP r a) hq]
          refine Finset.sum_congr rfl fun a _ => ?_
          split_ifs
          · rw [s1IterY_smul _ _ hU (s1IterP_analyticOnNhd _ (s1IterY_analyticOnNhd _ (hPt r.1))) hq,
              ← s1IterP_iterY_comm _ _ hU (s1IterY_analyticOnNhd _ (hPt r.1)) hq,
              s1IterP_congr _ hU (s1IterY_add_index _ _ hU (hPt r.1)) hq,
              add_comm (s1IdxVal c) (s1IdxVal a)]
          · rw [s1IterY_const]; simp
        simp_rw [hQsum, hPsum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        conv_lhs => arg 1; rw [Finset.mul_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        conv_lhs => arg 1; rw [Finset.mul_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : s.1 + s1IdxLen b = u.1 <;> by_cases ha : r.1 + s1IdxLen a = v.1
        · simp [huv, ha, hb]; ring
        · simp [huv, ha, hb]
        · simp [huv, ha, hb]
        · simp [huv, ha, hb]
      · simp only [huv, false_and, ite_false]
        symm
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => rfl
    simp_rw [hstep]
    -- Collapse (u, v) and match (a, b, c) ↔ (m1, n1, m2, n2)
    have hcoll :
        (∑ u : Fin (k + 1), ∑ v : Fin (k + 1), ∑ c : S1Idx k,
          ∑ r : Fin (k + 1), ∑ s : Fin (k + 1), ∑ a : S1Idx k, ∑ b : S1Idx k,
            if u.1 + v.1 + s1IdxLen c = k ∧ s.1 + s1IdxLen b = u.1 ∧ r.1 + s1IdxLen a = v.1 then
              (((f1MultiFact (s1IdxVal a) : ℂ))⁻¹ * ((f1MultiFact (s1IdxVal c) : ℂ))⁻¹ *
                ((f1MultiFact (s1IdxVal b) : ℂ))⁻¹) *
              (f1IterP (s1IdxVal a) (f1IterY (s1IdxVal a + s1IdxVal c) (Pt r.1)) q *
               f1IterP (s1IdxVal b + s1IdxVal c) (f1IterY (s1IdxVal b) (Qt s.1)) q)
            else 0) =
        ∑ r : Fin (k + 1), ∑ s : Fin (k + 1), ∑ a : S1Idx k, ∑ b : S1Idx k, ∑ c : S1Idx k,
          if r.1 + s.1 + s1IdxLen a + s1IdxLen b + s1IdxLen c = k then
            (((f1MultiFact (s1IdxVal a) : ℂ))⁻¹ * ((f1MultiFact (s1IdxVal c) : ℂ))⁻¹ *
              ((f1MultiFact (s1IdxVal b) : ℂ))⁻¹) *
            (f1IterP (s1IdxVal a) (f1IterY (s1IdxVal a + s1IdxVal c) (Pt r.1)) q *
             f1IterP (s1IdxVal b + s1IdxVal c) (f1IterY (s1IdxVal b) (Qt s.1)) q)
          else 0 := by
      calc
        _ = ∑ r : Fin (k + 1), ∑ s : Fin (k + 1), ∑ a : S1Idx k, ∑ b : S1Idx k, ∑ c : S1Idx k,
              ∑ u : Fin (k + 1), ∑ v : Fin (k + 1),
                if u.1 + v.1 + s1IdxLen c = k ∧ s.1 + s1IdxLen b = u.1 ∧ r.1 + s1IdxLen a = v.1 then
                  (((f1MultiFact (s1IdxVal a) : ℂ))⁻¹ * ((f1MultiFact (s1IdxVal c) : ℂ))⁻¹ *
                    ((f1MultiFact (s1IdxVal b) : ℂ))⁻¹) *
                  (f1IterP (s1IdxVal a) (f1IterY (s1IdxVal a + s1IdxVal c) (Pt r.1)) q *
                   f1IterP (s1IdxVal b + s1IdxVal c) (f1IterY (s1IdxVal b) (Qt s.1)) q)
                else 0 := by
            simp_rw [← Fintype.sum_prod_type']
            let e : (Fin (k + 1) × Fin (k + 1) × S1Idx k ×
                Fin (k + 1) × Fin (k + 1) × S1Idx k × S1Idx k) ≃
                (Fin (k + 1) × Fin (k + 1) × S1Idx k × S1Idx k × S1Idx k ×
                  Fin (k + 1) × Fin (k + 1)) :=
              { toFun := fun (u, v, c, r, s, a, b) => (r, s, a, b, c, u, v)
                invFun := fun (r, s, a, b, c, u, v) => (u, v, c, r, s, a, b)
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            exact Fintype.sum_equiv e _ _ (fun _ => rfl)
        _ = _ := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                Finset.sum_congr rfl fun c _ => ?_
            by_cases h : r.1 + s.1 + s1IdxLen a + s1IdxLen b + s1IdxLen c = k
            · rw [ite_eq_left (h)]
              have hcond : ∀ u v : Fin (k + 1),
                  (u.1 + v.1 + s1IdxLen c = k ∧ s.1 + s1IdxLen b = u.1 ∧ r.1 + s1IdxLen a = v.1) ↔
                  (u.1 = s.1 + s1IdxLen b ∧ v.1 = r.1 + s1IdxLen a) := by
                intro u v; omega
              simp_rw [hcond]
              let body : ℂ :=
                (((f1MultiFact (s1IdxVal a) : ℂ))⁻¹ * ((f1MultiFact (s1IdxVal c) : ℂ))⁻¹ *
                  ((f1MultiFact (s1IdxVal b) : ℂ))⁻¹) *
                (f1IterP (s1IdxVal a) (f1IterY (s1IdxVal a + s1IdxVal c) (Pt r.1)) q *
                 f1IterP (s1IdxVal b + s1IdxVal c) (f1IterY (s1IdxVal b) (Qt s.1)) q)
              have h1 : ∀ u : Fin (k + 1),
                  (∑ v : Fin (k + 1),
                    if u.1 = s.1 + s1IdxLen b ∧ v.1 = r.1 + s1IdxLen a then body else 0) =
                  if u.1 = s.1 + s1IdxLen b then body else 0 := by
                intro u
                by_cases hu : u.1 = s.1 + s1IdxLen b
                · simp only [hu, true_and, ite_true]
                  exact s1Sum_fin_eq (by omega) (fun _ => body)
                · simp only [hu, false_and, ite_false, Finset.sum_const_zero]
              change (∑ u : Fin (k + 1), ∑ v : Fin (k + 1),
                if u.1 = s.1 + s1IdxLen b ∧ v.1 = r.1 + s1IdxLen a then body else 0) = body
              simp_rw [h1]
              exact s1Sum_fin_eq (by omega) (fun _ => body)
            · rw [ite_eq_right (fun hh => absurd hh h)]
              exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ =>
                ite_eq_right fun ⟨h1, h2, h3⟩ => h (by omega)
    rw [hcoll]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    -- Biject (a, b, c) with r+s+|a|+|b|+|c| = k to (m1, n1, m2, n2) via m1 = a, n2 = b, n1 = a+c, m2 = b+c
    have hbij : ∀ m1 n1 m2 n2 : S1Idx k,
        (if r.1 + s.1 + s1IdxLen m1 + s1IdxLen m2 = k then
          coeff1D (m1 0).1 (n1 0).1 (m2 0).1 (n2 0).1 *
          coeff1D (m1 1).1 (n1 1).1 (m2 1).1 (n2 1).1 *
          coeff1D (m1 2).1 (n1 2).1 (m2 2).1 (n2 2).1 *
          term r s m1 n1 m2 n2
        else 0) =
        ∑ c : S1Idx k,
          if r.1 + s.1 + s1IdxLen m1 + s1IdxLen n2 + s1IdxLen c = k ∧
              s1IdxVal m1 + s1IdxVal c = s1IdxVal n1 ∧
              s1IdxVal n2 + s1IdxVal c = s1IdxVal m2 then
            (((f1MultiFact (s1IdxVal m1) : ℂ))⁻¹ * ((f1MultiFact (s1IdxVal c) : ℂ))⁻¹ *
              ((f1MultiFact (s1IdxVal n2) : ℂ))⁻¹) *
            (f1IterP (s1IdxVal m1) (f1IterY (s1IdxVal m1 + s1IdxVal c) (Pt r.1)) q *
             f1IterP (s1IdxVal n2 + s1IdxVal c) (f1IterY (s1IdxVal n2) (Qt s.1)) q)
          else 0 := by
      intro m1 n1 m2 n2
      by_cases hgood : r.1 + s.1 + s1IdxLen m1 + s1IdxLen m2 = k ∧
          (∀ i : Fin 3, (m1 i).1 + (m2 i).1 = (n1 i).1 + (n2 i).1 ∧ (m1 i).1 ≤ (n1 i).1)
      · have h0 := hgood.2 0; have h1 := hgood.2 1; have h2 := hgood.2 2
        let c₀ : S1Idx k := fun i => ⟨(n1 i).1 - (m1 i).1, by have := (n1 i).2; omega⟩
        rw [Finset.sum_eq_single c₀]
        · have hc1 : s1IdxVal m1 + s1IdxVal c₀ = s1IdxVal n1 := by
            ext i; have := hgood.2 i; simp [s1IdxVal, c₀]; omega
          have hc2 : s1IdxVal n2 + s1IdxVal c₀ = s1IdxVal m2 := by
            ext i; have := hgood.2 i; simp [s1IdxVal, c₀]; omega
          have hclen : s1IdxLen n2 + s1IdxLen c₀ = s1IdxLen m2 := by
            have e0 := congrFun hc2 0; have e1 := congrFun hc2 1; have e2 := congrFun hc2 2
            unfold s1IdxLen; simp only [s1IdxVal, Pi.add_apply] at e0 e1 e2; omega
          have hsum : r.1 + s.1 + s1IdxLen m1 + s1IdxLen n2 + s1IdxLen c₀ = k := by omega
          simp only [hgood.1, hsum, hc1, hc2, h0, h1, h2, coeff1D, and_self, ite_true, term]
          unfold f1MultiFact s1IdxVal
          simp only [c₀]
          push_cast
          rw [mul_inv, mul_inv, mul_inv, mul_inv, mul_inv, mul_inv, mul_inv, mul_inv, mul_inv,
            mul_inv, mul_inv, mul_inv]
          ring
        · intro c _ hc
          exact ite_eq_right fun ⟨_, heq1, _⟩ => hc (by
            ext i
            have hi : (m1 i).1 + (c i).1 = (n1 i).1 := congrFun heq1 i
            simp only [c₀]; omega)
        · intro hnot; exact absurd (Finset.mem_univ c₀) hnot
      · have hLHS0 :
            (if r.1 + s.1 + s1IdxLen m1 + s1IdxLen m2 = k then
              coeff1D (m1 0).1 (n1 0).1 (m2 0).1 (n2 0).1 *
              coeff1D (m1 1).1 (n1 1).1 (m2 1).1 (n2 1).1 *
              coeff1D (m1 2).1 (n1 2).1 (m2 2).1 (n2 2).1 *
              term r s m1 n1 m2 n2
            else 0) = 0 := by
          split_ifs with hlen
          · have hnotall : ¬ (∀ i : Fin 3, (m1 i).1 + (m2 i).1 = (n1 i).1 + (n2 i).1 ∧
                (m1 i).1 ≤ (n1 i).1) := fun h => hgood ⟨hlen, h⟩
            by_cases h0 : (m1 0).1 + (m2 0).1 = (n1 0).1 + (n2 0).1 ∧ (m1 0).1 ≤ (n1 0).1
            · by_cases h1 : (m1 1).1 + (m2 1).1 = (n1 1).1 + (n2 1).1 ∧ (m1 1).1 ≤ (n1 1).1
              · have h2 : ¬ ((m1 2).1 + (m2 2).1 = (n1 2).1 + (n2 2).1 ∧ (m1 2).1 ≤ (n1 2).1) :=
                  fun h2 => hnotall fun i => by
                    fin_cases i
                    · exact h0
                    · exact h1
                    · exact h2
                dsimp only [coeff1D]; rw [ite_eq_right h2]; ring
              · dsimp only [coeff1D]; rw [ite_eq_right h1]; ring
            · dsimp only [coeff1D]; rw [ite_eq_right h0]; ring
          · rfl
        rw [hLHS0]
        symm
        refine Finset.sum_eq_zero fun c _ => ite_eq_right fun ⟨h1, h2, h3⟩ => hgood ⟨?_, fun i => ?_⟩
        · have e0 : (n2 0).1 + (c 0).1 = (m2 0).1 := congrFun h3 0
          have e1 : (n2 1).1 + (c 1).1 = (m2 1).1 := congrFun h3 1
          have e2 : (n2 2).1 + (c 2).1 = (m2 2).1 := congrFun h3 2
          unfold s1IdxLen at h1 ⊢; omega
        · have e1 : (m1 i).1 + (c i).1 = (n1 i).1 := congrFun h2 i
          have e2 : (n2 i).1 + (c i).1 = (m2 i).1 := congrFun h3 i
          omega
    simp_rw [hbij]
    -- Collapse (n1, m2) in favor of (m1, n2, c)
    symm
    calc
      (∑ m1 : S1Idx k, ∑ n1 : S1Idx k, ∑ m2 : S1Idx k, ∑ n2 : S1Idx k, ∑ c : S1Idx k,
        if r.1 + s.1 + s1IdxLen m1 + s1IdxLen n2 + s1IdxLen c = k ∧
            s1IdxVal m1 + s1IdxVal c = s1IdxVal n1 ∧
            s1IdxVal n2 + s1IdxVal c = s1IdxVal m2 then
          (((f1MultiFact (s1IdxVal m1) : ℂ))⁻¹ * ((f1MultiFact (s1IdxVal c) : ℂ))⁻¹ *
            ((f1MultiFact (s1IdxVal n2) : ℂ))⁻¹) *
          (f1IterP (s1IdxVal m1) (f1IterY (s1IdxVal m1 + s1IdxVal c) (Pt r.1)) q *
           f1IterP (s1IdxVal n2 + s1IdxVal c) (f1IterY (s1IdxVal n2) (Qt s.1)) q)
        else 0)
          = ∑ a : S1Idx k, ∑ b : S1Idx k, ∑ c : S1Idx k, ∑ n1 : S1Idx k, ∑ m2 : S1Idx k,
              if r.1 + s.1 + s1IdxLen a + s1IdxLen b + s1IdxLen c = k ∧
                  s1IdxVal a + s1IdxVal c = s1IdxVal n1 ∧
                  s1IdxVal b + s1IdxVal c = s1IdxVal m2 then
                (((f1MultiFact (s1IdxVal a) : ℂ))⁻¹ * ((f1MultiFact (s1IdxVal c) : ℂ))⁻¹ *
                  ((f1MultiFact (s1IdxVal b) : ℂ))⁻¹) *
                (f1IterP (s1IdxVal a) (f1IterY (s1IdxVal a + s1IdxVal c) (Pt r.1)) q *
                 f1IterP (s1IdxVal b + s1IdxVal c) (f1IterY (s1IdxVal b) (Qt s.1)) q)
              else 0 := by
          simp_rw [← Fintype.sum_prod_type']
          let e : (S1Idx k × S1Idx k × S1Idx k × S1Idx k × S1Idx k) ≃
              (S1Idx k × S1Idx k × S1Idx k × S1Idx k × S1Idx k) :=
            { toFun := fun (m1, n1, m2, n2, c) => (m1, n2, c, n1, m2)
              invFun := fun (a, b, c, n1, m2) => (a, n1, m2, b, c)
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = _ := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => ?_
          by_cases hsum : r.1 + s.1 + s1IdxLen a + s1IdxLen b + s1IdxLen c = k
          · simp only [hsum, true_and, ite_true]
            let body : ℂ :=
              (((f1MultiFact (s1IdxVal a) : ℂ))⁻¹ * ((f1MultiFact (s1IdxVal c) : ℂ))⁻¹ *
                ((f1MultiFact (s1IdxVal b) : ℂ))⁻¹) *
              (f1IterP (s1IdxVal a) (f1IterY (s1IdxVal a + s1IdxVal c) (Pt r.1)) q *
               f1IterP (s1IdxVal b + s1IdxVal c) (f1IterY (s1IdxVal b) (Qt s.1)) q)
            have h1 : ∀ n1 : S1Idx k,
                (∑ m2 : S1Idx k,
                  if s1IdxVal a + s1IdxVal c = s1IdxVal n1 ∧ s1IdxVal b + s1IdxVal c = s1IdxVal m2
                  then body else 0) =
                if s1IdxVal a + s1IdxVal c = s1IdxVal n1 then body else 0 := by
              intro n1
              by_cases hn1 : s1IdxVal a + s1IdxVal c = s1IdxVal n1
              · simp only [hn1, true_and, ite_true]
                exact s1Sum_idx_add b c (by omega) (fun _ => body)
              · simp only [hn1, false_and, ite_false, Finset.sum_const_zero]
            change (∑ n1 : S1Idx k, ∑ m2 : S1Idx k,
              if s1IdxVal a + s1IdxVal c = s1IdxVal n1 ∧ s1IdxVal b + s1IdxVal c = s1IdxVal m2
              then body else 0) = body
            simp_rw [h1]
            exact s1Sum_idx_add a c (by omega) (fun _ => body)
          · simp only [hsum, false_and, ite_false, Finset.sum_const_zero]
  -- LHS: expand (P ∘ Q)^* into Sbig via s1AdjRev1D!
  have hLHS : f1DropAdjoint (f1DropProd P Q) k q.1 q.2 = Sbig := by
    rw [s1DropAdjoint_eq_weylConv, s1DropWeylConv_eq_fintype]
    have hstep : ∀ u : Fin (k + 1), ∀ γ : S1Idx k,
        (if u.1 + s1IdxLen γ = k then
          ((1 : ℂ) ^ s1IdxLen γ * ((f1MultiFact (s1IdxVal γ) : ℂ))⁻¹) *
            f1IterP (s1IdxVal γ) (f1IterY (s1IdxVal γ) (f1Piece (s1DropNegMom (f1DropProd P Q)) u.1)) q
        else 0) =
        ∑ r : Fin (k + 1), ∑ s : Fin (k + 1), ∑ α : S1Idx k,
          ∑ g1 : S1Idx k, ∑ g2 : S1Idx k, ∑ d1 : S1Idx k, ∑ d2 : S1Idx k,
            if u.1 + s1IdxLen γ = k ∧ r.1 + s.1 + s1IdxLen α = u.1 ∧
                s1IdxVal g1 + s1IdxVal g2 = s1IdxVal γ ∧
                s1IdxVal d1 + s1IdxVal d2 = s1IdxVal γ then
              ((-1 : ℂ) ^ s1IdxLen α * ((f1MultiFact (s1IdxVal γ) : ℂ)) /
                (((f1MultiFact (s1IdxVal α) : ℂ)) * ((f1MultiFact (s1IdxVal g1) : ℂ)) *
                  ((f1MultiFact (s1IdxVal g2) : ℂ)) * ((f1MultiFact (s1IdxVal d1) : ℂ)) *
                  ((f1MultiFact (s1IdxVal d2) : ℂ)))) *
              (f1IterP (s1IdxVal α + s1IdxVal g1) (f1IterY (s1IdxVal d1) (Pt r.1)) q *
               f1IterP (s1IdxVal g2) (f1IterY (s1IdxVal α + s1IdxVal d2) (Qt s.1)) q)
            else 0 := by
      intro u γ
      by_cases hu : u.1 + s1IdxLen γ = k
      · rw [ite_eq_left (hu), one_pow, one_mul]
        have hPQneg : Set.EqOn (f1Piece (s1DropNegMom (f1DropProd P Q)) u.1)
            (fun z => ∑ r : Fin (k + 1), ∑ s : Fin (k + 1), ∑ α : S1Idx k,
              if r.1 + s.1 + s1IdxLen α = u.1 then
                ((-1 : ℂ) ^ s1IdxLen α * ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹) *
                  (f1IterP (s1IdxVal α) (Pt r.1) z * f1IterY (s1IdxVal α) (Qt s.1) z)
              else 0) U := by
          intro z hz
          change f1DropProd P Q u.1 z.1 (-z.2) = _
          rw [s1DropProd_eq_fintype P Q u.1 (z.1, -z.2)]
          have hfin : ∀ F : ℕ → ℂ, (∀ x > u.1, F x = 0) →
              ∑ x : Fin (u.1 + 1), F x.1 = ∑ x : Fin (k + 1), F x.1 := by
            intro F hF
            rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
            refine Finset.sum_subset (Finset.range_mono (by omega)) fun x _ hx =>
              hF x (by simp [Finset.mem_range] at hx; omega)
          rw [hfin (fun r => ∑ s : Fin (u.1 + 1), ∑ α : S1Idx u.1,
              if r + s.1 + s1IdxLen α = u.1 then
                ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹ *
                  f1IterP (s1IdxVal α) (f1Piece P r) (z.1, -z.2) *
                  f1IterY (s1IdxVal α) (f1Piece Q s.1) (z.1, -z.2)
              else 0) (fun r hr => Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun α _ =>
            ite_eq_right fun h => by omega)]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hfin (fun s => ∑ α : S1Idx u.1,
              if r.1 + s + s1IdxLen α = u.1 then
                ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹ *
                  f1IterP (s1IdxVal α) (f1Piece P r.1) (z.1, -z.2) *
                  f1IterY (s1IdxVal α) (f1Piece Q s) (z.1, -z.2)
              else 0) (fun s hs => Finset.sum_eq_zero fun α _ => ite_eq_right fun h => by omega)]
          refine Finset.sum_congr rfl fun s _ => ?_
          by_cases hrs : r.1 + s.1 ≤ u.1
          · have h1 : ∀ α : S1Idx u.1,
                (r.1 + s.1 + s1IdxLen α = u.1) ↔ (s1IdxLen α = u.1 - r.1 - s.1) := fun _ => by omega
            have h2 : ∀ α : S1Idx k,
                (r.1 + s.1 + s1IdxLen α = u.1) ↔ (s1IdxLen α = u.1 - r.1 - s.1) := fun _ => by omega
            simp_rw [h1, h2]
            have hcon : ∀ α : S1Idx u.1,
                (if s1IdxLen α = u.1 - r.1 - s.1 then
                  ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹ *
                    f1IterP (s1IdxVal α) (f1Piece P r.1) (z.1, -z.2) *
                    f1IterY (s1IdxVal α) (f1Piece Q s.1) (z.1, -z.2)
                else 0) =
                if s1IdxLen α = u.1 - r.1 - s.1 then
                  ((-1 : ℂ) ^ s1IdxLen α * ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹) *
                    (f1IterP (s1IdxVal α) (Pt r.1) z * f1IterY (s1IdxVal α) (Qt s.1) z)
                else 0 := by
              intro α
              split_ifs
              · have hp := s1IterP_negMom (s1IdxVal α) hU hUc (hP r.1) hz
                have hy := s1IterY_negMom (s1IdxVal α) hU hUc (hQ s.1) hz
                change ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹ *
                    f1NegMom (f1IterP (s1IdxVal α) (f1Piece P r.1)) z *
                    f1NegMom (f1IterY (s1IdxVal α) (f1Piece Q s.1)) z = _
                rw [← hy]
                change _ = ((-1 : ℂ) ^ s1IdxLen α * ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹) *
                    (f1IterP (s1IdxVal α) (f1NegMom (f1Piece P r.1)) z *
                     f1IterY (s1IdxVal α) (f1NegMom (f1Piece Q s.1)) z)
                rw [hp]
                have hneg1 : (-1 : ℂ) ^ s1IdxLen α * (-1 : ℂ) ^ s1IdxLen α = 1 := by
                  rw [← mul_pow]; norm_num
                change _ = ((-1 : ℂ) ^ s1IdxLen α * ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹) *
                    ((-1 : ℂ) ^ s1IdxLen α * f1NegMom (f1IterP (s1IdxVal α) (f1Piece P r.1)) z *
                     f1IterY (s1IdxVal α) (f1NegMom (f1Piece Q s.1)) z)
                linear_combination (((f1MultiFact (s1IdxVal α) : ℂ))⁻¹ *
                  f1NegMom (f1IterP (s1IdxVal α) (f1Piece P r.1)) z *
                  f1IterY (s1IdxVal α) (f1NegMom (f1Piece Q s.1)) z) * hneg1.symm
              · rfl
            rw [Finset.sum_congr rfl (fun α _ => hcon α)]
            exact (s1MultiSum_eq_fintype (k := u.1) (m := u.1 - r.1 - s.1) (by omega)
              (fun α => ((-1 : ℂ) ^ (α 0 + α 1 + α 2) * ((f1MultiFact α : ℂ))⁻¹) *
                (f1IterP α (Pt r.1) z * f1IterY α (Qt s.1) z))).symm.trans
              (s1MultiSum_eq_fintype (k := k) (m := u.1 - r.1 - s.1) (by omega)
                (fun α => ((-1 : ℂ) ^ (α 0 + α 1 + α 2) * ((f1MultiFact α : ℂ))⁻¹) *
                  (f1IterP α (Pt r.1) z * f1IterY α (Qt s.1) z)))
          · rw [Finset.sum_eq_zero fun α _ => ite_eq_right fun h => by omega,
                Finset.sum_eq_zero fun α _ => ite_eq_right fun h => by omega]
        rw [s1IterP_congr _ hU (s1IterY_congr _ hU hPQneg) hq]
        have hana : ∀ r s : Fin (k + 1), ∀ α : S1Idx k,
            AnalyticOnNhd ℂ (fun z =>
              if r.1 + s.1 + s1IdxLen α = u.1 then
                ((-1 : ℂ) ^ s1IdxLen α * ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹) *
                  (f1IterP (s1IdxVal α) (Pt r.1) z * f1IterY (s1IdxVal α) (Qt s.1) z)
              else 0) U := by
          intro r s α; split_ifs
          · exact analyticOnNhd_const.mul ((s1IterP_analyticOnNhd _ (hPt r.1)).mul (s1IterY_analyticOnNhd _ (hQt s.1)))
          · exact analyticOnNhd_const
        rw [s1IterP_congr _ hU (s1IterY_finset_sum Finset.univ _ hU _ (fun r _ =>
          Finset.analyticOnNhd_fun_sum _ fun s _ => Finset.analyticOnNhd_fun_sum _ fun α _ => hana r s α)) hq]
        rw [s1IterP_finset_sum Finset.univ _ hU _ (fun r _ =>
          s1IterY_analyticOnNhd _ (Finset.analyticOnNhd_fun_sum _ fun s _ => Finset.analyticOnNhd_fun_sum _ fun α _ => hana r s α)) hq,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [s1IterP_congr _ hU (s1IterY_finset_sum Finset.univ _ hU _ (fun s _ =>
          Finset.analyticOnNhd_fun_sum _ fun α _ => hana r s α)) hq]
        rw [s1IterP_finset_sum Finset.univ _ hU _ (fun s _ =>
          s1IterY_analyticOnNhd _ (Finset.analyticOnNhd_fun_sum _ fun α _ => hana r s α)) hq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [s1IterP_congr _ hU (s1IterY_finset_sum Finset.univ _ hU _ (fun α _ => hana r s α)) hq]
        rw [s1IterP_finset_sum Finset.univ _ hU _ (fun α _ => s1IterY_analyticOnNhd _ (hana r s α)) hq,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        by_cases hα : r.1 + s.1 + s1IdxLen α = u.1
        · simp only [hu, hα, true_and, ite_true]
          rw [s1IterP_congr _ hU (s1IterY_smul _ _ hU
              ((s1IterP_analyticOnNhd _ (hPt r.1)).mul (s1IterY_analyticOnNhd _ (hQt s.1)))) hq]
          rw [s1IterP_smul _ _ hU (s1IterY_analyticOnNhd _
              ((s1IterP_analyticOnNhd _ (hPt r.1)).mul (s1IterY_analyticOnNhd _ (hQt s.1)))) hq]
          have hγne : (f1MultiFact (s1IdxVal γ) : ℂ) ≠ 0 := by
            unfold f1MultiFact
            exact_mod_cast Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
              (Nat.factorial_ne_zero _)
          -- Rewrite ∂_p^γ ∂_y^γ (A B) via divided-power Leibniz rules for both ∂_y^γ and ∂_p^γ
          have hY_leib : Set.EqOn
              (f1IterY (s1IdxVal γ) (fun w => f1IterP (s1IdxVal α) (Pt r.1) w * f1IterY (s1IdxVal α) (Qt s.1) w))
              (fun z => (f1MultiFact (s1IdxVal γ) : ℂ) *
                ∑ d1 : S1Idx k, ∑ d2 : S1Idx k,
                  if s1IdxVal d1 + s1IdxVal d2 = s1IdxVal γ then
                    (((f1MultiFact (s1IdxVal d1) : ℂ))⁻¹ * f1IterY (s1IdxVal d1) (f1IterP (s1IdxVal α) (Pt r.1)) z) *
                    (((f1MultiFact (s1IdxVal d2) : ℂ))⁻¹ * f1IterY (s1IdxVal d2) (f1IterY (s1IdxVal α) (Qt s.1)) z)
                  else 0) U := by
            intro z hz
            have hdiv := s1IterY_mul_div_fintype γ hU (s1IterP_analyticOnNhd (s1IdxVal α) (hPt r.1))
              (s1IterY_analyticOnNhd (s1IdxVal α) (hQt s.1)) hz
            dsimp only
            rw [← hdiv, ← mul_assoc, mul_inv_cancel₀ hγne, one_mul]
          rw [s1IterP_congr _ hU hY_leib hq]
          have hanaD : ∀ d1 d2 : S1Idx k, AnalyticOnNhd ℂ (fun z =>
              if s1IdxVal d1 + s1IdxVal d2 = s1IdxVal γ then
                (((f1MultiFact (s1IdxVal d1) : ℂ))⁻¹ * f1IterY (s1IdxVal d1) (f1IterP (s1IdxVal α) (Pt r.1)) z) *
                (((f1MultiFact (s1IdxVal d2) : ℂ))⁻¹ * f1IterY (s1IdxVal d2) (f1IterY (s1IdxVal α) (Qt s.1)) z)
              else 0) U := by
            intro d1 d2; split_ifs
            · exact (analyticOnNhd_const.mul (s1IterY_analyticOnNhd _ (s1IterP_analyticOnNhd _ (hPt r.1)))).mul
                (analyticOnNhd_const.mul (s1IterY_analyticOnNhd _ (s1IterY_analyticOnNhd _ (hQt s.1))))
            · exact analyticOnNhd_const
          rw [s1IterP_smul _ _ hU (Finset.analyticOnNhd_fun_sum _ fun d1 _ => Finset.analyticOnNhd_fun_sum _ fun d2 _ => hanaD d1 d2) hq]
          rw [s1IterP_finset_sum Finset.univ _ hU _ (fun d1 _ => Finset.analyticOnNhd_fun_sum _ fun d2 _ => hanaD d1 d2) hq]
          have hstepP : ∀ d1 : S1Idx k,
              ((f1MultiFact (s1IdxVal γ) : ℂ))⁻¹ *
                f1IterP (s1IdxVal γ) (fun z => ∑ d2 : S1Idx k,
                  if s1IdxVal d1 + s1IdxVal d2 = s1IdxVal γ then
                    (((f1MultiFact (s1IdxVal d1) : ℂ))⁻¹ * f1IterY (s1IdxVal d1) (f1IterP (s1IdxVal α) (Pt r.1)) z) *
                    (((f1MultiFact (s1IdxVal d2) : ℂ))⁻¹ * f1IterY (s1IdxVal d2) (f1IterY (s1IdxVal α) (Qt s.1)) z)
                  else 0) q =
              ∑ d2 : S1Idx k, ∑ g1 : S1Idx k, ∑ g2 : S1Idx k,
                if s1IdxVal g1 + s1IdxVal g2 = s1IdxVal γ ∧ s1IdxVal d1 + s1IdxVal d2 = s1IdxVal γ then
                  (((f1MultiFact (s1IdxVal g1) : ℂ))⁻¹ * ((f1MultiFact (s1IdxVal g2) : ℂ))⁻¹ *
                    ((f1MultiFact (s1IdxVal d1) : ℂ))⁻¹ * ((f1MultiFact (s1IdxVal d2) : ℂ))⁻¹) *
                  (f1IterP (s1IdxVal α + s1IdxVal g1) (f1IterY (s1IdxVal d1) (Pt r.1)) q *
                   f1IterP (s1IdxVal g2) (f1IterY (s1IdxVal α + s1IdxVal d2) (Qt s.1)) q)
                else 0 := by
            intro d1
            rw [s1IterP_finset_sum Finset.univ _ hU _ (fun d2 _ => hanaD d1 d2) hq, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d2 _ => ?_
            by_cases hd : s1IdxVal d1 + s1IdxVal d2 = s1IdxVal γ
            · simp only [hd, and_true, ite_true]
              have hA1 : AnalyticOnNhd ℂ (fun z => ((f1MultiFact (s1IdxVal d1) : ℂ))⁻¹ *
                  f1IterY (s1IdxVal d1) (f1IterP (s1IdxVal α) (Pt r.1)) z) U :=
                analyticOnNhd_const.mul (s1IterY_analyticOnNhd _ (s1IterP_analyticOnNhd _ (hPt r.1)))
              have hA2 : AnalyticOnNhd ℂ (fun z => ((f1MultiFact (s1IdxVal d2) : ℂ))⁻¹ *
                  f1IterY (s1IdxVal d2) (f1IterY (s1IdxVal α) (Qt s.1)) z) U :=
                analyticOnNhd_const.mul (s1IterY_analyticOnNhd _ (s1IterY_analyticOnNhd _ (hQt s.1)))
              rw [s1IterP_mul_div_fintype γ hU hA1 hA2 hq]
              refine Finset.sum_congr rfl fun g1 _ => Finset.sum_congr rfl fun g2 _ => ?_
              split_ifs
              · rw [s1IterP_smul _ _ hU (s1IterY_analyticOnNhd _ (s1IterP_analyticOnNhd _ (hPt r.1))) hq,
                  s1IterP_smul _ _ hU (s1IterY_analyticOnNhd _ (s1IterY_analyticOnNhd _ (hQt s.1))) hq]
                have hP' : f1IterP (s1IdxVal g1) (f1IterY (s1IdxVal d1) (f1IterP (s1IdxVal α) (Pt r.1))) q =
                    f1IterP (s1IdxVal α + s1IdxVal g1) (f1IterY (s1IdxVal d1) (Pt r.1)) q := by
                  rw [s1IterP_congr _ hU (fun z hz => (s1IterP_iterY_comm _ _ hU (hPt r.1) hz).symm) hq,
                    s1IterP_add_index _ _ hU (s1IterY_analyticOnNhd _ (hPt r.1)) hq, add_comm]
                have hQ' : f1IterP (s1IdxVal g2) (f1IterY (s1IdxVal d2) (f1IterY (s1IdxVal α) (Qt s.1))) q =
                    f1IterP (s1IdxVal g2) (f1IterY (s1IdxVal α + s1IdxVal d2) (Qt s.1)) q := by
                  rw [s1IterP_congr _ hU (s1IterY_add_index _ _ hU (hQt s.1)) hq, add_comm]
                rw [hP', hQ']
                ring
              · rfl
            · simp only [hd, and_false, ite_false]
              rw [s1IterP_const]; simp
          let G (d1 : S1Idx k) : F1PhasePt → ℂ := fun z =>
            ∑ d2 : S1Idx k,
              if s1IdxVal d1 + s1IdxVal d2 = s1IdxVal γ then
                (((f1MultiFact (s1IdxVal d1) : ℂ))⁻¹ * f1IterY (s1IdxVal d1) (f1IterP (s1IdxVal α) (Pt r.1)) z) *
                (((f1MultiFact (s1IdxVal d2) : ℂ))⁻¹ * f1IterY (s1IdxVal d2) (f1IterY (s1IdxVal α) (Qt s.1)) z)
              else 0
          have hrew : ((f1MultiFact (s1IdxVal γ) : ℂ))⁻¹ *
              (((-1 : ℂ) ^ s1IdxLen α * ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹) *
                ((f1MultiFact (s1IdxVal γ) : ℂ) * ∑ d1 : S1Idx k, f1IterP (s1IdxVal γ) (G d1) q)) =
              ((-1 : ℂ) ^ s1IdxLen α * ((f1MultiFact (s1IdxVal γ) : ℂ)) *
                ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹) *
              ∑ d1 : S1Idx k, (((f1MultiFact (s1IdxVal γ) : ℂ))⁻¹ * f1IterP (s1IdxVal γ) (G d1) q) := by
            rw [← Finset.mul_sum]; field_simp [hγne]
          change ((f1MultiFact (s1IdxVal γ) : ℂ))⁻¹ *
              (((-1 : ℂ) ^ s1IdxLen α * ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹) *
                ((f1MultiFact (s1IdxVal γ) : ℂ) * ∑ d1 : S1Idx k, f1IterP (s1IdxVal γ) (G d1) q)) = _
          rw [hrew]
          have hstepP' : ∀ d1 : S1Idx k,
              ((f1MultiFact (s1IdxVal γ) : ℂ))⁻¹ * f1IterP (s1IdxVal γ) (G d1) q =
              ∑ d2 : S1Idx k, ∑ g1 : S1Idx k, ∑ g2 : S1Idx k,
                if s1IdxVal g1 + s1IdxVal g2 = s1IdxVal γ ∧ s1IdxVal d1 + s1IdxVal d2 = s1IdxVal γ then
                  ((f1MultiFact (s1IdxVal g1) : ℂ))⁻¹ * ((f1MultiFact (s1IdxVal g2) : ℂ))⁻¹ *
                    ((f1MultiFact (s1IdxVal d1) : ℂ))⁻¹ * ((f1MultiFact (s1IdxVal d2) : ℂ))⁻¹ *
                    (f1IterP (s1IdxVal α + s1IdxVal g1) (f1IterY (s1IdxVal d1) (Pt r.1)) q *
                      f1IterP (s1IdxVal g2) (f1IterY (s1IdxVal α + s1IdxVal d2) (Qt s.1)) q)
                else 0 := hstepP
          simp_rw [hstepP']
          simp only [Finset.mul_sum]
          -- Reorder (d1, d2, g1, g2) to (g1, g2, d1, d2)
          simp_rw [← Fintype.sum_prod_type']
          let e : (S1Idx k × S1Idx k × S1Idx k × S1Idx k) ≃
              (S1Idx k × S1Idx k × S1Idx k × S1Idx k) :=
            { toFun := fun (d1, d2, g1, g2) => (g1, g2, d1, d2)
              invFun := fun (g1, g2, d1, d2) => (d1, d2, g1, g2)
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          refine Fintype.sum_equiv e _ _ fun (d1, d2, g1, g2) => ?_
          simp only [e, Equiv.coe_fn_mk]
          split_ifs
          · ring
          · ring
        · simp only [hu, hα, true_and, false_and, ite_false]
          have hz : f1IterY (s1IdxVal γ) (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by
            ext z; rw [s1IterY_const]; split_ifs <;> rfl
          rw [hz, s1IterP_const]; simp
      · simp only [hu, false_and, ite_false]
        symm
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => rfl
    simp_rw [hstep]
    -- Collapse u and γ, reindex by m1 = α + g1, n1 = d1, m2 = g2, n2 = α + d2, and apply s1AdjRev1D!
    have hcoll :
        (∑ u : Fin (k + 1), ∑ γ : S1Idx k,
          ∑ r : Fin (k + 1), ∑ s : Fin (k + 1), ∑ α : S1Idx k,
            ∑ g1 : S1Idx k, ∑ g2 : S1Idx k, ∑ d1 : S1Idx k, ∑ d2 : S1Idx k,
              if u.1 + s1IdxLen γ = k ∧ r.1 + s.1 + s1IdxLen α = u.1 ∧
                  s1IdxVal g1 + s1IdxVal g2 = s1IdxVal γ ∧
                  s1IdxVal d1 + s1IdxVal d2 = s1IdxVal γ then
                ((-1 : ℂ) ^ s1IdxLen α * ((f1MultiFact (s1IdxVal γ) : ℂ)) /
                  (((f1MultiFact (s1IdxVal α) : ℂ)) * ((f1MultiFact (s1IdxVal g1) : ℂ)) *
                    ((f1MultiFact (s1IdxVal g2) : ℂ)) * ((f1MultiFact (s1IdxVal d1) : ℂ)) *
                    ((f1MultiFact (s1IdxVal d2) : ℂ)))) *
                (f1IterP (s1IdxVal α + s1IdxVal g1) (f1IterY (s1IdxVal d1) (Pt r.1)) q *
                 f1IterP (s1IdxVal g2) (f1IterY (s1IdxVal α + s1IdxVal d2) (Qt s.1)) q)
              else 0) =
        ∑ r : Fin (k + 1), ∑ s : Fin (k + 1),
          ∑ m1 : S1Idx k, ∑ n1 : S1Idx k, ∑ m2 : S1Idx k, ∑ n2 : S1Idx k,
            if r.1 + s.1 + s1IdxLen m1 + s1IdxLen m2 = k then
              (∑ α : S1Idx k,
                if (∀ i : Fin 3, (α i).1 ≤ min (m1 i).1 (n2 i).1 ∧
                    (m1 i).1 + (m2 i).1 = (n1 i).1 + (n2 i).1) then
                  ((-1 : ℂ) ^ s1IdxLen α *
                    (((m1 0).1 + (m2 0).1 - (α 0).1).factorial *
                     ((m1 1).1 + (m2 1).1 - (α 1).1).factorial *
                     ((m1 2).1 + (m2 2).1 - (α 2).1).factorial : ℂ)) /
                  ((f1MultiFact (s1IdxVal α) : ℂ) *
                    (((m1 0).1 - (α 0).1).factorial * ((m1 1).1 - (α 1).1).factorial *
                      ((m1 2).1 - (α 2).1).factorial : ℂ) *
                    (f1MultiFact (s1IdxVal m2) : ℂ) * (f1MultiFact (s1IdxVal n1) : ℂ) *
                    (((n2 0).1 - (α 0).1).factorial * ((n2 1).1 - (α 1).1).factorial *
                      ((n2 2).1 - (α 2).1).factorial : ℂ))
                else 0) * term r s m1 n1 m2 n2
            else 0 := by
      -- First collapse (u, γ) into the inner sum over (r, s, α, g1, g2, d1, d2)
      have hstep1 :
          (∑ u : Fin (k + 1), ∑ γ : S1Idx k,
            ∑ r : Fin (k + 1), ∑ s : Fin (k + 1), ∑ α : S1Idx k,
              ∑ g1 : S1Idx k, ∑ g2 : S1Idx k, ∑ d1 : S1Idx k, ∑ d2 : S1Idx k,
                if u.1 + s1IdxLen γ = k ∧ r.1 + s.1 + s1IdxLen α = u.1 ∧
                    s1IdxVal g1 + s1IdxVal g2 = s1IdxVal γ ∧
                    s1IdxVal d1 + s1IdxVal d2 = s1IdxVal γ then
                  ((-1 : ℂ) ^ s1IdxLen α * ((f1MultiFact (s1IdxVal γ) : ℂ)) /
                    (((f1MultiFact (s1IdxVal α) : ℂ)) * ((f1MultiFact (s1IdxVal g1) : ℂ)) *
                      ((f1MultiFact (s1IdxVal g2) : ℂ)) * ((f1MultiFact (s1IdxVal d1) : ℂ)) *
                      ((f1MultiFact (s1IdxVal d2) : ℂ)))) *
                  (f1IterP (s1IdxVal α + s1IdxVal g1) (f1IterY (s1IdxVal d1) (Pt r.1)) q *
                   f1IterP (s1IdxVal g2) (f1IterY (s1IdxVal α + s1IdxVal d2) (Qt s.1)) q)
                else 0) =
          ∑ r : Fin (k + 1), ∑ s : Fin (k + 1), ∑ α : S1Idx k,
            ∑ g1 : S1Idx k, ∑ g2 : S1Idx k, ∑ d1 : S1Idx k, ∑ d2 : S1Idx k,
              if r.1 + s.1 + s1IdxLen α + s1IdxLen g1 + s1IdxLen g2 = k ∧
                  s1IdxVal g1 + s1IdxVal g2 = s1IdxVal d1 + s1IdxVal d2 then
                ((-1 : ℂ) ^ s1IdxLen α * ((f1MultiFact (s1IdxVal g1 + s1IdxVal g2) : ℂ)) /
                  (((f1MultiFact (s1IdxVal α) : ℂ)) * ((f1MultiFact (s1IdxVal g1) : ℂ)) *
                    ((f1MultiFact (s1IdxVal g2) : ℂ)) * ((f1MultiFact (s1IdxVal d1) : ℂ)) *
                    ((f1MultiFact (s1IdxVal d2) : ℂ)))) *
                (f1IterP (s1IdxVal α + s1IdxVal g1) (f1IterY (s1IdxVal d1) (Pt r.1)) q *
                 f1IterP (s1IdxVal g2) (f1IterY (s1IdxVal α + s1IdxVal d2) (Qt s.1)) q)
              else 0 := by
        calc
          _ = ∑ r : Fin (k + 1), ∑ s : Fin (k + 1), ∑ α : S1Idx k,
                ∑ g1 : S1Idx k, ∑ g2 : S1Idx k, ∑ d1 : S1Idx k, ∑ d2 : S1Idx k,
                  ∑ u : Fin (k + 1), ∑ γ : S1Idx k,
                    if u.1 + s1IdxLen γ = k ∧ r.1 + s.1 + s1IdxLen α = u.1 ∧
                        s1IdxVal g1 + s1IdxVal g2 = s1IdxVal γ ∧
                        s1IdxVal d1 + s1IdxVal d2 = s1IdxVal γ then
                      ((-1 : ℂ) ^ s1IdxLen α * ((f1MultiFact (s1IdxVal γ) : ℂ)) /
                        (((f1MultiFact (s1IdxVal α) : ℂ)) * ((f1MultiFact (s1IdxVal g1) : ℂ)) *
                          ((f1MultiFact (s1IdxVal g2) : ℂ)) * ((f1MultiFact (s1IdxVal d1) : ℂ)) *
                          ((f1MultiFact (s1IdxVal d2) : ℂ)))) *
                      (f1IterP (s1IdxVal α + s1IdxVal g1) (f1IterY (s1IdxVal d1) (Pt r.1)) q *
                       f1IterP (s1IdxVal g2) (f1IterY (s1IdxVal α + s1IdxVal d2) (Qt s.1)) q)
                    else 0 := by
              simp_rw [← Fintype.sum_prod_type']
              let e : (Fin (k + 1) × S1Idx k ×
                  Fin (k + 1) × Fin (k + 1) × S1Idx k × S1Idx k × S1Idx k × S1Idx k × S1Idx k) ≃
                  (Fin (k + 1) × Fin (k + 1) × S1Idx k × S1Idx k × S1Idx k × S1Idx k × S1Idx k ×
                    Fin (k + 1) × S1Idx k) :=
                { toFun := fun (u, γ, r, s, α, g1, g2, d1, d2) => (r, s, α, g1, g2, d1, d2, u, γ)
                  invFun := fun (r, s, α, g1, g2, d1, d2, u, γ) => (u, γ, r, s, α, g1, g2, d1, d2)
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
              exact Fintype.sum_equiv e _ _ (fun _ => rfl)
          _ = _ := by
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
                Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun g1 _ =>
                  Finset.sum_congr rfl fun g2 _ => Finset.sum_congr rfl fun d1 _ =>
                    Finset.sum_congr rfl fun d2 _ => ?_
              by_cases h : r.1 + s.1 + s1IdxLen α + s1IdxLen g1 + s1IdxLen g2 = k ∧
                  s1IdxVal g1 + s1IdxVal g2 = s1IdxVal d1 + s1IdxVal d2
              · rw [ite_eq_left (h)]
                have hcond : ∀ (u : Fin (k + 1)) (γ : S1Idx k),
                    (u.1 + s1IdxLen γ = k ∧ r.1 + s.1 + s1IdxLen α = u.1 ∧
                      s1IdxVal g1 + s1IdxVal g2 = s1IdxVal γ ∧
                      s1IdxVal d1 + s1IdxVal d2 = s1IdxVal γ) ↔
                    (u.1 = r.1 + s.1 + s1IdxLen α ∧ s1IdxVal g1 + s1IdxVal g2 = s1IdxVal γ) := by
                  intro u γ
                  constructor
                  · intro ⟨_, h2, h3, _⟩; exact ⟨h2.symm, h3⟩
                  · intro ⟨h1, h2⟩
                    have hglen : s1IdxLen γ = s1IdxLen g1 + s1IdxLen g2 := by
                      have c0 := congrFun h2 0; have c1 := congrFun h2 1; have c2 := congrFun h2 2
                      unfold s1IdxLen; simp only [s1IdxVal, Pi.add_apply] at c0 c1 c2; omega
                    exact ⟨by omega, h1.symm, h2, h.2.symm.trans h2⟩
                have hrepl : ∀ (u : Fin (k + 1)) (γ : S1Idx k),
                    (if u.1 + s1IdxLen γ = k ∧ r.1 + s.1 + s1IdxLen α = u.1 ∧
                        s1IdxVal g1 + s1IdxVal g2 = s1IdxVal γ ∧
                        s1IdxVal d1 + s1IdxVal d2 = s1IdxVal γ then
                      ((-1 : ℂ) ^ s1IdxLen α * ((f1MultiFact (s1IdxVal γ) : ℂ)) /
                        (((f1MultiFact (s1IdxVal α) : ℂ)) * ((f1MultiFact (s1IdxVal g1) : ℂ)) *
                          ((f1MultiFact (s1IdxVal g2) : ℂ)) * ((f1MultiFact (s1IdxVal d1) : ℂ)) *
                          ((f1MultiFact (s1IdxVal d2) : ℂ)))) *
                      (f1IterP (s1IdxVal α + s1IdxVal g1) (f1IterY (s1IdxVal d1) (Pt r.1)) q *
                       f1IterP (s1IdxVal g2) (f1IterY (s1IdxVal α + s1IdxVal d2) (Qt s.1)) q)
                    else 0) =
                    if u.1 = r.1 + s.1 + s1IdxLen α ∧ s1IdxVal g1 + s1IdxVal g2 = s1IdxVal γ then
                      ((-1 : ℂ) ^ s1IdxLen α * ((f1MultiFact (s1IdxVal g1 + s1IdxVal g2) : ℂ)) /
                        (((f1MultiFact (s1IdxVal α) : ℂ)) * ((f1MultiFact (s1IdxVal g1) : ℂ)) *
                          ((f1MultiFact (s1IdxVal g2) : ℂ)) * ((f1MultiFact (s1IdxVal d1) : ℂ)) *
                          ((f1MultiFact (s1IdxVal d2) : ℂ)))) *
                      (f1IterP (s1IdxVal α + s1IdxVal g1) (f1IterY (s1IdxVal d1) (Pt r.1)) q *
                       f1IterP (s1IdxVal g2) (f1IterY (s1IdxVal α + s1IdxVal d2) (Qt s.1)) q)
                    else 0 := by
                  intro u γ
                  simp only [hcond u γ]
                  split_ifs with hc
                  · rw [← hc.2]
                  · rfl
                simp_rw [hrepl]
                let body : ℂ :=
                  ((-1 : ℂ) ^ s1IdxLen α * ((f1MultiFact (s1IdxVal g1 + s1IdxVal g2) : ℂ)) /
                    (((f1MultiFact (s1IdxVal α) : ℂ)) * ((f1MultiFact (s1IdxVal g1) : ℂ)) *
                      ((f1MultiFact (s1IdxVal g2) : ℂ)) * ((f1MultiFact (s1IdxVal d1) : ℂ)) *
                      ((f1MultiFact (s1IdxVal d2) : ℂ)))) *
                  (f1IterP (s1IdxVal α + s1IdxVal g1) (f1IterY (s1IdxVal d1) (Pt r.1)) q *
                   f1IterP (s1IdxVal g2) (f1IterY (s1IdxVal α + s1IdxVal d2) (Qt s.1)) q)
                have h1 : ∀ u : Fin (k + 1),
                    (∑ γ : S1Idx k,
                      if u.1 = r.1 + s.1 + s1IdxLen α ∧ s1IdxVal g1 + s1IdxVal g2 = s1IdxVal γ then
                        body else 0) =
                    if u.1 = r.1 + s.1 + s1IdxLen α then body else 0 := by
                  intro u
                  by_cases hu : u.1 = r.1 + s.1 + s1IdxLen α
                  · simp only [hu, true_and, ite_true]
                    exact s1Sum_idx_add g1 g2 (by omega) (fun _ => body)
                  · simp only [hu, false_and, ite_false, Finset.sum_const_zero]
                change (∑ u : Fin (k + 1), ∑ γ : S1Idx k,
                  if u.1 = r.1 + s.1 + s1IdxLen α ∧ s1IdxVal g1 + s1IdxVal g2 = s1IdxVal γ then
                    body else 0) = body
                simp_rw [h1]
                exact s1Sum_fin_eq (by omega) (fun _ => body)
              · rw [ite_eq_right (fun hh => absurd hh h)]
                refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun γ _ =>
                  ite_eq_right fun ⟨h1, h2, h3, h4⟩ => h ⟨?_, h3.trans h4.symm⟩
                have hglen : s1IdxLen γ = s1IdxLen g1 + s1IdxLen g2 := by
                  have c0 := congrFun h3 0; have c1 := congrFun h3 1; have c2 := congrFun h3 2
                  unfold s1IdxLen; simp only [s1IdxVal, Pi.add_apply] at c0 c1 c2; omega
                omega
      rw [hstep1]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      -- Reindex (g1, g2, d1, d2) by m1 = α + g1, n1 = d1, m2 = g2, n2 = α + d2
      symm
      calc
        _ = ∑ m1 : S1Idx k, ∑ n1 : S1Idx k, ∑ m2 : S1Idx k, ∑ n2 : S1Idx k, ∑ α : S1Idx k,
              ∑ g1 : S1Idx k, ∑ d2 : S1Idx k,
                if r.1 + s.1 + s1IdxLen α + s1IdxLen g1 + s1IdxLen m2 = k ∧
                    s1IdxVal g1 + s1IdxVal m2 = s1IdxVal n1 + s1IdxVal d2 ∧
                    s1IdxVal α + s1IdxVal g1 = s1IdxVal m1 ∧
                    s1IdxVal α + s1IdxVal d2 = s1IdxVal n2 then
                  ((-1 : ℂ) ^ s1IdxLen α * ((f1MultiFact (s1IdxVal g1 + s1IdxVal m2) : ℂ)) /
                    (((f1MultiFact (s1IdxVal α) : ℂ)) * ((f1MultiFact (s1IdxVal g1) : ℂ)) *
                      ((f1MultiFact (s1IdxVal m2) : ℂ)) * ((f1MultiFact (s1IdxVal n1) : ℂ)) *
                      ((f1MultiFact (s1IdxVal d2) : ℂ)))) *
                  (f1IterP (s1IdxVal α + s1IdxVal g1) (f1IterY (s1IdxVal n1) (Pt r.1)) q *
                   f1IterP (s1IdxVal m2) (f1IterY (s1IdxVal α + s1IdxVal d2) (Qt s.1)) q)
                else 0 := by
            refine Finset.sum_congr rfl fun m1 _ => Finset.sum_congr rfl fun n1 _ =>
              Finset.sum_congr rfl fun m2 _ => Finset.sum_congr rfl fun n2 _ => ?_
            by_cases hlen : r.1 + s.1 + s1IdxLen m1 + s1IdxLen m2 = k
            · simp only [hlen, ite_true, Finset.sum_mul]
              refine Finset.sum_congr rfl fun α _ => ?_
              by_cases hcond : ∀ i : Fin 3, (α i).1 ≤ min (m1 i).1 (n2 i).1 ∧
                  (m1 i).1 + (m2 i).1 = (n1 i).1 + (n2 i).1
              · rw [ite_eq_left (hcond)]
                let g1₀ : S1Idx k := fun i => ⟨(m1 i).1 - (α i).1, by have := (m1 i).2; omega⟩
                let d2₀ : S1Idx k := fun i => ⟨(n2 i).1 - (α i).1, by have := (n2 i).2; omega⟩
                symm
                rw [Finset.sum_eq_single g1₀]
                · rw [Finset.sum_eq_single d2₀]
                  · have hg1 : s1IdxVal α + s1IdxVal g1₀ = s1IdxVal m1 := by
                      ext i; have := (hcond i).1; simp [s1IdxVal, g1₀]; omega
                    have hd2 : s1IdxVal α + s1IdxVal d2₀ = s1IdxVal n2 := by
                      ext i; have := (hcond i).1; simp [s1IdxVal, d2₀]; omega
                    have hbal : s1IdxVal g1₀ + s1IdxVal m2 = s1IdxVal n1 + s1IdxVal d2₀ := by
                      ext i; have := hcond i; simp [s1IdxVal, g1₀, d2₀]; omega
                    have hglen : s1IdxLen α + s1IdxLen g1₀ = s1IdxLen m1 := by
                      have c0 := congrFun hg1 0; have c1 := congrFun hg1 1; have c2 := congrFun hg1 2
                      unfold s1IdxLen; simp only [s1IdxVal, Pi.add_apply] at c0 c1 c2; omega
                    have hsum : r.1 + s.1 + s1IdxLen α + s1IdxLen g1₀ + s1IdxLen m2 = k := by omega
                    rw [ite_eq_left (⟨hsum, hbal, hg1, hd2⟩), hg1, hd2]
                    have hmf : (f1MultiFact (s1IdxVal g1₀ + s1IdxVal m2) : ℂ) =
                        (((m1 0).1 + (m2 0).1 - (α 0).1).factorial *
                         ((m1 1).1 + (m2 1).1 - (α 1).1).factorial *
                         ((m1 2).1 + (m2 2).1 - (α 2).1).factorial : ℂ) := by
                      unfold f1MultiFact s1IdxVal
                      have e0 : (m1 0).1 - (α 0).1 + (m2 0).1 = (m1 0).1 + (m2 0).1 - (α 0).1 := by
                        have := (hcond 0).1; omega
                      have e1 : (m1 1).1 - (α 1).1 + (m2 1).1 = (m1 1).1 + (m2 1).1 - (α 1).1 := by
                        have := (hcond 1).1; omega
                      have e2 : (m1 2).1 - (α 2).1 + (m2 2).1 = (m1 2).1 + (m2 2).1 - (α 2).1 := by
                        have := (hcond 2).1; omega
                      simp only [g1₀, Pi.add_apply, e0, e1, e2]
                      push_cast; rfl
                    rw [hmf]
                    simp only [term, f1MultiFact, s1IdxVal, g1₀, d2₀]
                    push_cast; rfl
                  · intro d2 _ hd2
                    exact ite_eq_right fun ⟨_, _, _, heq⟩ => hd2 (by
                      ext i; have hi : (α i).1 + (d2 i).1 = (n2 i).1 := congrFun heq i
                      simp only [d2₀]; omega)
                  · intro hnot; exact absurd (Finset.mem_univ d2₀) hnot
                · intro g1 _ hg1
                  exact Finset.sum_eq_zero fun d2 _ => ite_eq_right fun ⟨_, _, heq, _⟩ => hg1 (by
                    ext i; have hi : (α i).1 + (g1 i).1 = (m1 i).1 := congrFun heq i
                    simp only [g1₀]; omega)
                · intro hnot; exact absurd (Finset.mem_univ g1₀) hnot
              · rw [ite_eq_right (fun h => absurd h hcond), zero_mul]
                symm
                refine Finset.sum_eq_zero fun g1 _ => Finset.sum_eq_zero fun d2 _ =>
                  ite_eq_right fun ⟨_, hbal, hg1, hd2⟩ => hcond fun i => ?_
                have c1 : (α i).1 + (g1 i).1 = (m1 i).1 := congrFun hg1 i
                have c2 : (α i).1 + (d2 i).1 = (n2 i).1 := congrFun hd2 i
                have c3 : (g1 i).1 + (m2 i).1 = (n1 i).1 + (d2 i).1 := congrFun hbal i
                omega
            · simp only [hlen, ite_false]
              symm
              refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun g1 _ =>
                Finset.sum_eq_zero fun d2 _ => ite_eq_right fun ⟨h1, _, hg1, _⟩ => hlen ?_
              have c0 := congrFun hg1 0; have c1 := congrFun hg1 1; have c2 := congrFun hg1 2
              unfold s1IdxLen at h1 ⊢; simp only [s1IdxVal, Pi.add_apply] at c0 c1 c2; omega
        _ = ∑ α : S1Idx k, ∑ g1 : S1Idx k, ∑ g2 : S1Idx k, ∑ d1 : S1Idx k, ∑ d2 : S1Idx k,
              ∑ m1 : S1Idx k, ∑ n2 : S1Idx k,
                if r.1 + s.1 + s1IdxLen α + s1IdxLen g1 + s1IdxLen g2 = k ∧
                    s1IdxVal g1 + s1IdxVal g2 = s1IdxVal d1 + s1IdxVal d2 ∧
                    s1IdxVal α + s1IdxVal g1 = s1IdxVal m1 ∧
                    s1IdxVal α + s1IdxVal d2 = s1IdxVal n2 then
                  ((-1 : ℂ) ^ s1IdxLen α * ((f1MultiFact (s1IdxVal g1 + s1IdxVal g2) : ℂ)) /
                    (((f1MultiFact (s1IdxVal α) : ℂ)) * ((f1MultiFact (s1IdxVal g1) : ℂ)) *
                      ((f1MultiFact (s1IdxVal g2) : ℂ)) * ((f1MultiFact (s1IdxVal d1) : ℂ)) *
                      ((f1MultiFact (s1IdxVal d2) : ℂ)))) *
                  (f1IterP (s1IdxVal α + s1IdxVal g1) (f1IterY (s1IdxVal d1) (Pt r.1)) q *
                   f1IterP (s1IdxVal g2) (f1IterY (s1IdxVal α + s1IdxVal d2) (Qt s.1)) q)
                else 0 := by
            simp_rw [← Fintype.sum_prod_type']
            let e : (S1Idx k × S1Idx k × S1Idx k × S1Idx k × S1Idx k × S1Idx k × S1Idx k) ≃
                (S1Idx k × S1Idx k × S1Idx k × S1Idx k × S1Idx k × S1Idx k × S1Idx k) :=
              { toFun := fun (m1, n1, m2, n2, α, g1, d2) => (α, g1, m2, n1, d2, m1, n2)
                invFun := fun (α, g1, g2, d1, d2, m1, n2) => (m1, d1, g2, n2, α, g1, d2)
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            exact Fintype.sum_equiv e _ _ (fun _ => rfl)
        _ = _ := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun g1 _ =>
              Finset.sum_congr rfl fun g2 _ => Finset.sum_congr rfl fun d1 _ =>
                Finset.sum_congr rfl fun d2 _ => ?_
            by_cases h : r.1 + s.1 + s1IdxLen α + s1IdxLen g1 + s1IdxLen g2 = k ∧
                s1IdxVal g1 + s1IdxVal g2 = s1IdxVal d1 + s1IdxVal d2
            · simp only [h.1, h.2, true_and, ite_true]
              have hlen_ad2 : s1IdxLen α + s1IdxLen d2 ≤ k := by
                have c0 := congrFun h.2 0; have c1 := congrFun h.2 1; have c2 := congrFun h.2 2
                unfold s1IdxLen at h ⊢; simp only [s1IdxVal, Pi.add_apply] at c0 c1 c2; omega
              let body : ℂ :=
                ((-1 : ℂ) ^ s1IdxLen α * ((f1MultiFact (s1IdxVal d1 + s1IdxVal d2) : ℂ)) /
                  (((f1MultiFact (s1IdxVal α) : ℂ)) * ((f1MultiFact (s1IdxVal g1) : ℂ)) *
                    ((f1MultiFact (s1IdxVal g2) : ℂ)) * ((f1MultiFact (s1IdxVal d1) : ℂ)) *
                    ((f1MultiFact (s1IdxVal d2) : ℂ)))) *
                (f1IterP (s1IdxVal α + s1IdxVal g1) (f1IterY (s1IdxVal d1) (Pt r.1)) q *
                 f1IterP (s1IdxVal g2) (f1IterY (s1IdxVal α + s1IdxVal d2) (Qt s.1)) q)
              have h1 : ∀ m1 : S1Idx k,
                  (∑ n2 : S1Idx k,
                    if s1IdxVal α + s1IdxVal g1 = s1IdxVal m1 ∧ s1IdxVal α + s1IdxVal d2 = s1IdxVal n2
                    then body else 0) =
                  if s1IdxVal α + s1IdxVal g1 = s1IdxVal m1 then body else 0 := by
                intro m1
                by_cases hm1 : s1IdxVal α + s1IdxVal g1 = s1IdxVal m1
                · simp only [hm1, true_and, ite_true]
                  exact s1Sum_idx_add α d2 hlen_ad2 (fun _ => body)
                · simp only [hm1, false_and, ite_false, Finset.sum_const_zero]
              change (∑ m1 : S1Idx k, ∑ n2 : S1Idx k,
                if s1IdxVal α + s1IdxVal g1 = s1IdxVal m1 ∧ s1IdxVal α + s1IdxVal d2 = s1IdxVal n2
                then body else 0) = body
              simp_rw [h1]
              exact s1Sum_idx_add α g1 (by omega) (fun _ => body)
            · have hnot : ¬ (r.1 + s.1 + s1IdxLen α + s1IdxLen g1 + s1IdxLen g2 = k ∧
                  s1IdxVal g1 + s1IdxVal g2 = s1IdxVal d1 + s1IdxVal d2) := h
              rw [ite_eq_right (fun hh => absurd hh hnot)]
              exact Finset.sum_eq_zero fun m1 _ => Finset.sum_eq_zero fun n2 _ =>
                ite_eq_right fun ⟨h1, h2, _, _⟩ => hnot ⟨h1, h2⟩
    rw [hcoll]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun m1 _ => Finset.sum_congr rfl fun n1 _ =>
        Finset.sum_congr rfl fun m2 _ => Finset.sum_congr rfl fun n2 _ => ?_
    split_ifs with hlen
    · congr 1
      -- Factor the α sum across the 3 coordinates and apply s1AdjRev1D!
      by_cases hbal : ∀ i : Fin 3, (m1 i).1 + (m2 i).1 = (n1 i).1 + (n2 i).1
      · let f1d : Fin 3 → ℕ → ℂ := fun i a =>
          if a ≤ min (m1 i).1 (n2 i).1 then
            (-1 : ℂ) ^ a * ((((m1 i).1 + (m2 i).1 - a).factorial : ℂ)) /
              ((a.factorial : ℂ) * (((m1 i).1 - a).factorial : ℂ) * ((m2 i).1.factorial : ℂ) *
                ((n1 i).1.factorial : ℂ) * (((n2 i).1 - a).factorial : ℂ))
          else 0
        have hsum1d : ∀ i : Fin 3,
            (∑ a : Fin (k + 1), f1d i a.1) = coeff1D (m1 i).1 (n1 i).1 (m2 i).1 (n2 i).1 := by
          intro i
          have hmin : min (m1 i).1 (n2 i).1 ≤ k := le_trans (min_le_left _ _) (Nat.lt_succ_iff.mp (m1 i).2)
          have hrew : (∑ a : Fin (k + 1), f1d i a.1) =
              ∑ a ∈ Finset.range (min (m1 i).1 (n2 i).1 + 1),
                (-1 : ℂ) ^ a * ((((m1 i).1 + (m2 i).1 - a).factorial : ℂ)) /
                  ((a.factorial : ℂ) * (((m1 i).1 - a).factorial : ℂ) * ((m2 i).1.factorial : ℂ) *
                    ((n1 i).1.factorial : ℂ) * (((n2 i).1 - a).factorial : ℂ)) := by
            rw [Fin.sum_univ_eq_sum_range]
            simp only [f1d, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext a; simp only [Finset.mem_range, Finset.mem_filter]; omega
          rw [hrew, s1AdjRev1D _ _ _ _ (hbal i)]
          simp only [coeff1D, hbal i, true_and]
        let e : S1Idx k ≃ Fin (k + 1) × Fin (k + 1) × Fin (k + 1) :=
          { toFun := fun α => (α 0, α 1, α 2)
            invFun := fun p => ![p.1, p.2.1, p.2.2]
            left_inv := fun α => by ext i; fin_cases i <;> rfl
            right_inv := fun _ => rfl }
        rw [← hsum1d 0, ← hsum1d 1, ← hsum1d 2]
        have htr := Fintype.sum_equiv e
          (fun α : S1Idx k =>
            if (∀ i : Fin 3, (α i).1 ≤ min (m1 i).1 (n2 i).1 ∧
                (m1 i).1 + (m2 i).1 = (n1 i).1 + (n2 i).1) then
              ((-1 : ℂ) ^ s1IdxLen α *
                (((m1 0).1 + (m2 0).1 - (α 0).1).factorial *
                 ((m1 1).1 + (m2 1).1 - (α 1).1).factorial *
                 ((m1 2).1 + (m2 2).1 - (α 2).1).factorial : ℂ)) /
              ((f1MultiFact (s1IdxVal α) : ℂ) *
                (((m1 0).1 - (α 0).1).factorial * ((m1 1).1 - (α 1).1).factorial *
                  ((m1 2).1 - (α 2).1).factorial : ℂ) *
                (f1MultiFact (s1IdxVal m2) : ℂ) * (f1MultiFact (s1IdxVal n1) : ℂ) *
                (((n2 0).1 - (α 0).1).factorial * ((n2 1).1 - (α 1).1).factorial *
                  ((n2 2).1 - (α 2).1).factorial : ℂ))
            else 0)
          (fun t => f1d 0 t.1.1 * f1d 1 t.2.1.1 * f1d 2 t.2.2.1) fun α => by
          have he : e α = (α 0, α 1, α 2) := rfl
          rw [he]
          have hcond : (∀ i : Fin 3, (α i).1 ≤ min (m1 i).1 (n2 i).1 ∧
              (m1 i).1 + (m2 i).1 = (n1 i).1 + (n2 i).1) ↔
              ((α 0).1 ≤ min (m1 0).1 (n2 0).1 ∧ (α 1).1 ≤ min (m1 1).1 (n2 1).1 ∧
                (α 2).1 ≤ min (m1 2).1 (n2 2).1) := by
            constructor
            · intro h; exact ⟨(h 0).1, (h 1).1, (h 2).1⟩
            · intro ⟨h0, h1, h2⟩ i; fin_cases i
              · exact ⟨h0, hbal 0⟩
              · exact ⟨h1, hbal 1⟩
              · exact ⟨h2, hbal 2⟩
          simp only [hcond]
          by_cases h0 : (α 0).1 ≤ min (m1 0).1 (n2 0).1
          · by_cases h1 : (α 1).1 ≤ min (m1 1).1 (n2 1).1
            · by_cases h2 : (α 2).1 ≤ min (m1 2).1 (n2 2).1
              · simp only [h0, h1, h2, and_self, ite_true, f1d, s1IdxLen, f1MultiFact, s1IdxVal]
                push_cast
                rw [pow_add, pow_add]
                ring
              · have hf2 : f1d 2 (α 2).1 = 0 := ite_eq_right h2
                rw [ite_eq_right (fun h => h2 h.2.2), hf2]; ring
            · have hf1 : f1d 1 (α 1).1 = 0 := ite_eq_right h1
              rw [ite_eq_right (fun h => h1 h.2.1), hf1]; ring
          · have hf0 : f1d 0 (α 0).1 = 0 := ite_eq_right h0
            rw [ite_eq_right (fun h => h0 h.1), hf0]; ring
        rw [htr]
        simp only [Fintype.sum_prod_type]
        symm
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a0 _ => ?_
        conv_lhs => arg 1; rw [Finset.mul_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [Finset.mul_sum]
      · rw [Finset.sum_eq_zero fun α _ => ite_eq_right fun h => hbal fun i => (h i).2]
        by_cases h0 : (m1 0).1 + (m2 0).1 = (n1 0).1 + (n2 0).1
        · by_cases h1 : (m1 1).1 + (m2 1).1 = (n1 1).1 + (n2 1).1
          · have h2 : (m1 2).1 + (m2 2).1 ≠ (n1 2).1 + (n2 2).1 :=
              fun h2 => hbal fun i => by
                fin_cases i
                · exact h0
                · exact h1
                · exact h2
            have hc2 : coeff1D (m1 2).1 (n1 2).1 (m2 2).1 (n2 2).1 = 0 :=
              ite_eq_right (fun hc => h2 hc.1)
            rw [hc2]; ring
          · have hc1 : coeff1D (m1 1).1 (n1 1).1 (m2 1).1 (n2 1).1 = 0 :=
              ite_eq_right (fun hc => h1 hc.1)
            rw [hc1]; ring
        · have hc0 : coeff1D (m1 0).1 (n1 0).1 (m2 0).1 (n2 0).1 = 0 :=
            ite_eq_right (fun hc => h0 hc.1)
          rw [hc0]; ring
    · rfl
  exact hLHS.trans hRHS.symm

/-! ### Order-Bound Independence, Principal Commutator, Skew Lift, and Source Operators -/

private theorem s1DropAdjoint_one (k : ℕ) (q : F1PhasePt) :
    f1DropAdjoint f1DropOne k q.1 q.2 = f1DropOne k q.1 q.2 := by
  rw [s1DropAdjoint_eq_weylConv, s1DropWeylConv_eq_fintype]
  cases k with
  | zero =>
    simp [f1DropOne, s1DropNegMom, s1IdxLen, s1IdxVal, f1MultiFact, f1IterP, f1IterY, f1Piece]
  | succ k =>
    have h1 : f1DropOne (k + 1) q.1 q.2 = 0 := by simp [f1DropOne]
    rw [h1]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun α _ => ?_
    split_ifs with h
    · by_cases hr0 : r.1 = 0
      · have hpos : ¬ (s1IdxVal α 0 = 0 ∧ s1IdxVal α 1 = 0 ∧ s1IdxVal α 2 = 0) := by
          unfold s1IdxLen s1IdxVal at *; omega
        have hp : f1Piece (s1DropNegMom f1DropOne) r.1 = fun _ => (1 : ℂ) := by
          ext z; simp [f1Piece, s1DropNegMom, f1DropOne, hr0]
        rw [hp]
        have hy : f1IterY (s1IdxVal α) (fun _ : F1PhasePt => (1 : ℂ)) = fun _ => 0 := by
          ext z; rw [s1IterY_const]; simp [hpos]
        rw [hy, s1IterP_const]; simp
      · have hp : f1Piece (s1DropNegMom f1DropOne) r.1 = fun _ => (0 : ℂ) := by
          ext z; simp [f1Piece, s1DropNegMom, f1DropOne, hr0]
        rw [hp]
        have hy : f1IterY (s1IdxVal α) (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by
          ext z; rw [s1IterY_const]; split_ifs <;> rfl
        rw [hy, s1IterP_const]; simp
    · rfl

private theorem s1DropAdjoint_principal {U : Set F1PhasePt} (m : ℤ) {P : F1DropSym}
    (hP : f1DropIsAnalytic m U P) {q : F1PhasePt} (hq : q ∈ U) :
    f1DropAdjoint P 0 q.1 q.2 = (-1 : ℂ) ^ m * P 0 q.1 q.2 := by
  have hh := (hP.2.2.1 0).2 q hq (-1) (by norm_num)
  have hneg : (q.1, (-1 : ℂ) • q.2) = (q.1, -q.2) := by simp
  rw [hneg] at hh
  have h0 : f1DropAdjoint P 0 q.1 q.2 = P 0 q.1 (-q.2) := by
    unfold f1DropAdjoint f1MultiSum
    simp [f1MultiFact, f1IterP, f1IterY, f1NegMom, f1Piece]
  rw [h0]
  simpa [f1Piece] using hh

private theorem s1ZProd_order_indep {U : Set F1PhasePt} (hU : IsOpen U) {m m' n n' : ℤ}
    (hm : m ≤ m') (hn : n ≤ n') {P Q : F1ZSym}
    (hPm : f1InFiltration m U P) (hQn : f1InFiltration n U Q) :
    f1ZEqOn U (f1ZProd m' n' P Q) (f1ZProd m n P Q) := by
  intro d q hq
  unfold f1ZProd f1OfDrop
  by_cases hd : d ≤ m + n
  · have hd' : d ≤ m' + n' := by omega
    rw [ite_eq_left (hd'), ite_eq_left (hd)]
    rw [s1DropProd_eq_fintype, s1DropProd_eq_fintype]
    let k := (m + n - d).toNat
    let k' := (m' + n' - d).toNat
    let dm : ℕ := (m' - m).toNat
    let dn : ℕ := (n' - n).toNat
    have hkk : k' = k + dm + dn := by omega
    -- Every nonzero term in k' has r ≥ dm and s ≥ dn; reindex r = r0 + dm, s = s0 + dn
    have hzeroP : ∀ r : ℕ, r < dm → Set.EqOn (f1Piece (f1ToDrop m' P) r) (fun _ => 0) U := by
      intro r hr z hz
      exact hPm (m' - r) (by omega) z hz
    have hzeroQ : ∀ s : ℕ, s < dn → Set.EqOn (f1Piece (f1ToDrop n' Q) s) (fun _ => 0) U := by
      intro s hs z hz
      exact hQn (n' - s) (by omega) z hz
    have hLHS :
        (∑ r : Fin (k' + 1), ∑ s : Fin (k' + 1), ∑ α : S1Idx k',
          if r.1 + s.1 + s1IdxLen α = k' then
            ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹ *
              f1IterP (s1IdxVal α) (f1Piece (f1ToDrop m' P) r.1) q *
              f1IterY (s1IdxVal α) (f1Piece (f1ToDrop n' Q) s.1) q
          else 0) =
        ∑ r : Fin (k + 1), ∑ s : Fin (k + 1), ∑ α : S1Idx k',
          if r.1 + s.1 + s1IdxLen α = k then
            ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹ *
              f1IterP (s1IdxVal α) (f1Piece (f1ToDrop m P) r.1) q *
              f1IterY (s1IdxVal α) (f1Piece (f1ToDrop n Q) s.1) q
          else 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun r => ∑ s : Fin (k' + 1), ∑ α : S1Idx k',
        if r + s.1 + s1IdxLen α = k' then
          ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹ *
            f1IterP (s1IdxVal α) (f1Piece (f1ToDrop m' P) r) q *
            f1IterY (s1IdxVal α) (f1Piece (f1ToDrop n' Q) s.1) q
        else 0) (k' + 1)]
      have hsplit_r : ∀ F : ℕ → ℂ, (∀ r < dm, F r = 0) → (∀ r > k + dm, F r = 0) →
          ∑ r ∈ Finset.range (k' + 1), F r = ∑ r ∈ Finset.range (k + 1), F (r + dm) := by
        intro F hlo hhi
        have hsub : ∑ r ∈ Finset.range (k' + 1), F r = ∑ r ∈ Finset.Ico dm (k + dm + 1), F r := by
          symm
          refine Finset.sum_subset (fun r hr => Finset.mem_range.mpr (by
            have := Finset.mem_Ico.mp hr; omega)) fun r hr hnot => ?_
          have hlt : r < k' + 1 := Finset.mem_range.mp hr
          rw [Finset.mem_Ico] at hnot
          by_cases h1 : r < dm
          · exact hlo r h1
          · exact hhi r (by omega)
        rw [hsub]
        refine Finset.sum_bij (fun r _ => r - dm) (fun r hr => Finset.mem_range.mpr (by
          have := Finset.mem_Ico.mp hr; omega)) (fun r1 hr1 r2 hr2 heq => by
          have := Finset.mem_Ico.mp hr1; have := Finset.mem_Ico.mp hr2; omega)
          (fun r hr => ⟨r + dm, Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hr; omega), by omega⟩)
          (fun r hr => by have := Finset.mem_Ico.mp hr; congr 1; omega)
      rw [hsplit_r _ (fun r hr => Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun α _ => by
        split_ifs
        · rw [s1IterP_congr _ hU (hzeroP r hr) hq, s1IterP_const]; simp
        · rfl) (fun r hr => Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun α _ => by
        split_ifs with h
        · have hs : s.1 < dn := by omega
          rw [s1IterY_congr _ hU (hzeroQ s.1 hs) hq, s1IterY_const]; simp
        · rfl)]
      rw [← Fin.sum_univ_eq_sum_range (fun r => ∑ s : Fin (k' + 1), ∑ α : S1Idx k',
        if r + dm + s.1 + s1IdxLen α = k' then
          ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹ *
            f1IterP (s1IdxVal α) (f1Piece (f1ToDrop m' P) (r + dm)) q *
            f1IterY (s1IdxVal α) (f1Piece (f1ToDrop n' Q) s.1) q
        else 0) (k + 1)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fin.sum_univ_eq_sum_range (fun s => ∑ α : S1Idx k',
        if r.1 + dm + s + s1IdxLen α = k' then
          ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹ *
            f1IterP (s1IdxVal α) (f1Piece (f1ToDrop m' P) (r.1 + dm)) q *
            f1IterY (s1IdxVal α) (f1Piece (f1ToDrop n' Q) s) q
        else 0) (k' + 1)]
      have hsplit_s : ∀ F : ℕ → ℂ, (∀ s < dn, F s = 0) → (∀ s > k + dn, F s = 0) →
          ∑ s ∈ Finset.range (k' + 1), F s = ∑ s ∈ Finset.range (k + 1), F (s + dn) := by
        intro F hlo hhi
        have hsub : ∑ s ∈ Finset.range (k' + 1), F s = ∑ s ∈ Finset.Ico dn (k + dn + 1), F s := by
          symm
          refine Finset.sum_subset (fun s hs => Finset.mem_range.mpr (by
            have := Finset.mem_Ico.mp hs; omega)) fun s hs hnot => ?_
          rw [Finset.mem_Ico] at hnot
          by_cases h1 : s < dn
          · exact hlo s h1
          · exact hhi s (by have := Finset.mem_range.mp hs; omega)
        rw [hsub]
        refine Finset.sum_bij (fun s _ => s - dn) (fun s hs => Finset.mem_range.mpr (by
          have := Finset.mem_Ico.mp hs; omega)) (fun s1 hs1 s2 hs2 heq => by
          have := Finset.mem_Ico.mp hs1; have := Finset.mem_Ico.mp hs2; omega)
          (fun s hs => ⟨s + dn, Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hs; omega), by omega⟩)
          (fun s hs => by have := Finset.mem_Ico.mp hs; congr 1; omega)
      rw [hsplit_s _ (fun s hs => Finset.sum_eq_zero fun α _ => by
        split_ifs
        · rw [s1IterY_congr _ hU (hzeroQ s hs) hq, s1IterY_const]; simp
        · rfl) (fun s hs => Finset.sum_eq_zero fun α _ => by
        split_ifs with h; exfalso; omega; rfl)]
      rw [← Fin.sum_univ_eq_sum_range (fun s => ∑ α : S1Idx k',
        if r.1 + dm + (s + dn) + s1IdxLen α = k' then
          ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹ *
            f1IterP (s1IdxVal α) (f1Piece (f1ToDrop m' P) (r.1 + dm)) q *
            f1IterY (s1IdxVal α) (f1Piece (f1ToDrop n' Q) (s + dn)) q
        else 0) (k + 1)]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun α _ => ?_
      have hcond : (r.1 + dm + (s.1 + dn) + s1IdxLen α = k') ↔ (r.1 + s.1 + s1IdxLen α = k) := by omega
      have hPeq : f1Piece (f1ToDrop m' P) (r.1 + dm) = f1Piece (f1ToDrop m P) r.1 := by
        ext z; unfold f1Piece f1ToDrop; congr 1; omega
      have hQeq : f1Piece (f1ToDrop n' Q) (s.1 + dn) = f1Piece (f1ToDrop n Q) s.1 := by
        ext z; unfold f1Piece f1ToDrop; congr 1; omega
      simp only [hcond, hPeq, hQeq]
    rw [hLHS]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    by_cases hrs : r.1 + s.1 ≤ k
    · have h1 : ∀ α : S1Idx k', (r.1 + s.1 + s1IdxLen α = k) ↔ (s1IdxLen α = k - r.1 - s.1) :=
        fun _ => by omega
      have h2 : ∀ α : S1Idx k, (r.1 + s.1 + s1IdxLen α = k) ↔ (s1IdxLen α = k - r.1 - s.1) :=
        fun _ => by omega
      change _ = ∑ α : S1Idx k, if r.1 + s.1 + s1IdxLen α = k then _ else 0
      simp_rw [h1, h2]
      exact (s1MultiSum_eq_fintype (k := k') (m := k - r.1 - s.1) (by omega)
        (fun α => ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (f1Piece (f1ToDrop m P) r.1) q * f1IterY α (f1Piece (f1ToDrop n Q) s.1) q)).symm.trans
        (s1MultiSum_eq_fintype (k := k) (m := k - r.1 - s.1) (by omega)
          (fun α => ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (f1Piece (f1ToDrop m P) r.1) q * f1IterY α (f1Piece (f1ToDrop n Q) s.1) q))
    · rw [Finset.sum_eq_zero fun α _ => ite_eq_right fun h => by omega,
          Finset.sum_eq_zero fun α _ => ite_eq_right fun h => by omega]
  · rw [ite_eq_right (fun h => absurd h hd)]
    split_ifs with hd'
    · rw [s1DropProd_eq_fintype]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
        Finset.sum_eq_zero fun α _ => ?_
      split_ifs with h
      · by_cases h1 : (m' : ℤ) - r.1 > m
        · have hz : Set.EqOn (f1Piece (f1ToDrop m' P) r.1) (fun _ => 0) U := fun z hz => hPm _ h1 z hz
          rw [s1IterP_congr _ hU hz hq, s1IterP_const]; simp
        · have h2 : (n' : ℤ) - s.1 > n := by omega
          have hz : Set.EqOn (f1Piece (f1ToDrop n' Q) s.1) (fun _ => 0) U := fun z hz => hQn _ h2 z hz
          rw [s1IterY_congr _ hU hz hq, s1IterY_const]; simp
      · rfl
    · rfl

private theorem s1ZAdjoint_order_indep {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {m m' : ℤ} (hm : m ≤ m') {P : F1ZSym} (hPm : f1InFiltration m U P) :
    f1ZEqOn U (f1ZAdjoint m' P) (f1ZAdjoint m P) := by
  intro d q hq
  unfold f1ZAdjoint f1OfDrop
  by_cases hd : d ≤ m
  · have hd' : d ≤ m' := le_trans hd hm
    rw [ite_eq_left (hd'), ite_eq_left (hd)]
    rw [s1DropAdjoint_eq_weylConv, s1DropAdjoint_eq_weylConv, s1DropWeylConv_eq_fintype,
      s1DropWeylConv_eq_fintype]
    let k := (m - d).toNat
    let k' := (m' - d).toNat
    let dm := (m' - m).toNat
    have hkk : k' = k + dm := by omega
    have hzeroP : ∀ r : ℕ, r < dm → Set.EqOn (f1Piece (s1DropNegMom (f1ToDrop m' P)) r) (fun _ => 0) U := by
      intro r hr z hz
      exact hPm (m' - r) (by omega) (z.1, -z.2) (s1NegMom_mem hUc hz)
    have hLHS :
        (∑ r : Fin (k' + 1), ∑ α : S1Idx k',
          if r.1 + s1IdxLen α = k' then
            ((1 : ℂ) ^ s1IdxLen α * ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹) *
              f1IterP (s1IdxVal α) (f1IterY (s1IdxVal α) (f1Piece (s1DropNegMom (f1ToDrop m' P)) r.1)) q
          else 0) =
        ∑ r : Fin (k + 1), ∑ α : S1Idx k',
          if r.1 + s1IdxLen α = k then
            ((1 : ℂ) ^ s1IdxLen α * ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹) *
              f1IterP (s1IdxVal α) (f1IterY (s1IdxVal α) (f1Piece (s1DropNegMom (f1ToDrop m P)) r.1)) q
          else 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun r => ∑ α : S1Idx k',
        if r + s1IdxLen α = k' then
          ((1 : ℂ) ^ s1IdxLen α * ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹) *
            f1IterP (s1IdxVal α) (f1IterY (s1IdxVal α) (f1Piece (s1DropNegMom (f1ToDrop m' P)) r)) q
        else 0) (k' + 1)]
      have hsub :
          (∑ r ∈ Finset.range (k' + 1), ∑ α : S1Idx k',
            if r + s1IdxLen α = k' then
              ((1 : ℂ) ^ s1IdxLen α * ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹) *
                f1IterP (s1IdxVal α) (f1IterY (s1IdxVal α) (f1Piece (s1DropNegMom (f1ToDrop m' P)) r)) q
            else 0) =
          ∑ r ∈ Finset.Ico dm (k' + 1), ∑ α : S1Idx k',
            if r + s1IdxLen α = k' then
              ((1 : ℂ) ^ s1IdxLen α * ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹) *
                f1IterP (s1IdxVal α) (f1IterY (s1IdxVal α) (f1Piece (s1DropNegMom (f1ToDrop m' P)) r)) q
            else 0 := by
        symm
        refine Finset.sum_subset (fun r hr => Finset.mem_range.mpr (Finset.mem_Ico.mp hr).2)
          fun r hr hnot => ?_
        have hrdm : r < dm := by
          have := Finset.mem_range.mp hr; rw [Finset.mem_Ico] at hnot; omega
        refine Finset.sum_eq_zero fun α _ => ?_
        split_ifs
        · rw [s1IterP_congr _ hU (s1IterY_congr _ hU (hzeroP r hrdm)) hq]
          have hy : f1IterY (s1IdxVal α) (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by
            ext z; rw [s1IterY_const]; split_ifs <;> rfl
          rw [hy, s1IterP_const]; simp
        · rfl
      rw [hsub]
      rw [Fin.sum_univ_eq_sum_range (fun r => ∑ α : S1Idx k',
        if r + s1IdxLen α = k then
          ((1 : ℂ) ^ s1IdxLen α * ((f1MultiFact (s1IdxVal α) : ℂ))⁻¹) *
            f1IterP (s1IdxVal α) (f1IterY (s1IdxVal α) (f1Piece (s1DropNegMom (f1ToDrop m P)) r)) q
        else 0) (k + 1)]
      refine Finset.sum_bij (fun r _ => r - dm)
        (fun r hr => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hr; omega))
        (fun r1 hr1 r2 hr2 heq => by have := Finset.mem_Ico.mp hr1; have := Finset.mem_Ico.mp hr2; omega)
        (fun r hr => ⟨r + dm, Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hr; omega), by omega⟩)
        (fun r hr => ?_)
      have hdm : dm ≤ r := (Finset.mem_Ico.mp hr).1
      refine Finset.sum_congr rfl fun α _ => ?_
      have hcond : (r + s1IdxLen α = k') ↔ (r - dm + s1IdxLen α = k) := by omega
      have hPeq : f1Piece (s1DropNegMom (f1ToDrop m' P)) r =
          f1Piece (s1DropNegMom (f1ToDrop m P)) (r - dm) := by
        ext z; unfold f1Piece s1DropNegMom f1ToDrop; congr 1; omega
      simp only [hcond, hPeq]
    rw [hLHS]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hrk : r.1 ≤ k := Nat.lt_succ_iff.mp r.2
    have h1 : ∀ α : S1Idx k', (r.1 + s1IdxLen α = k) ↔ (s1IdxLen α = k - r.1) := fun _ => by omega
    have h2 : ∀ α : S1Idx k, (r.1 + s1IdxLen α = k) ↔ (s1IdxLen α = k - r.1) := fun _ => by omega
    change _ = ∑ α : S1Idx k, if r.1 + s1IdxLen α = k then _ else 0
    simp_rw [h1, h2]
    exact (s1MultiSum_eq_fintype (k := k') (m := k - r.1) (by omega)
      (fun α => ((1 : ℂ) ^ (α 0 + α 1 + α 2) * ((f1MultiFact α : ℂ))⁻¹) *
        f1IterP α (f1IterY α (f1Piece (s1DropNegMom (f1ToDrop m P)) r.1)) q)).symm.trans
      (s1MultiSum_eq_fintype (k := k) (m := k - r.1) (by omega)
        (fun α => ((1 : ℂ) ^ (α 0 + α 1 + α 2) * ((f1MultiFact α : ℂ))⁻¹) *
          f1IterP α (f1IterY α (f1Piece (s1DropNegMom (f1ToDrop m P)) r.1)) q))
  · rw [ite_eq_right (fun h => absurd h hd)]
    split_ifs with hd'
    · rw [s1DropAdjoint_eq_weylConv, s1DropWeylConv_eq_fintype]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun α _ => ?_
      split_ifs with h
      · have hgt : m < m' - (r.1 : ℤ) := by omega
        have hz : Set.EqOn (f1Piece (s1DropNegMom (f1ToDrop m' P)) r.1) (fun _ => 0) U :=
          fun z hz => hPm _ hgt (z.1, -z.2) (s1NegMom_mem hUc hz)
        rw [s1IterP_congr _ hU (s1IterY_congr _ hU hz) hq]
        have hy : f1IterY (s1IdxVal α) (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by
          ext z; rw [s1IterY_const]; split_ifs <;> rfl
        rw [hy, s1IterP_const]; simp
      · rfl
    · rfl

private theorem s1ZComm_principal {U : Set F1PhasePt} (m n : ℤ) (P Q : F1ZSym) :
    f1InFiltration (m + n - 1) U (f1ZComm m n P Q) ∧
    ∀ q ∈ U, f1Principal (m + n - 1) (f1ZComm m n P Q) q =
      f1Poisson (f1Principal m P) (f1Principal n Q) q := by
  constructor
  · intro d hd q _
    unfold f1ZComm f1ZSub f1ZProd f1OfDrop
    by_cases hdm : d = m + n
    · subst hdm
      simp only [le_refl, ite_true, sub_self, Int.toNat_zero, add_comm n m]
      unfold f1DropProd f1MultiSum
      simp [f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop]
      rw [mul_comm]
      exact sub_self _
    · have hgt : ¬ (d ≤ m + n) := by omega
      have hgt' : ¬ (d ≤ n + m) := by omega
      simp [hgt, hgt']
  · intro q _
    unfold f1Principal f1ZComm f1ZSub f1ZProd f1OfDrop
    have hle1 : m + n - 1 ≤ m + n := by omega
    have hle2 : m + n - 1 ≤ n + m := by omega
    have hto1 : (m + n - (m + n - 1)).toNat = 1 := by omega
    have hto2 : (n + m - (m + n - 1)).toNat = 1 := by omega
    rw [ite_eq_left (hle1), ite_eq_left (hle2), hto1, hto2]
    unfold f1DropProd
    have hP0 : f1Piece (f1ToDrop m P) 0 = fun z => P m z.1 z.2 :=
      funext fun z => by simp [f1Piece, f1ToDrop]
    have hQ0 : f1Piece (f1ToDrop n Q) 0 = fun z => Q n z.1 z.2 :=
      funext fun z => by simp [f1Piece, f1ToDrop]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.sub_self,
      s1MultiSum_zero, s1MultiSum_one, f1MultiFact,
      Nat.factorial_zero, Nat.factorial_one, mul_one, one_mul, Nat.cast_one, inv_one,
      f1IterP, f1IterY, Function.iterate_zero, Function.iterate_one, id_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hP0, hQ0]
    simp only [f1Piece, f1ToDrop, Nat.cast_one]
    unfold f1Poisson
    rw [Fin.sum_univ_three]
    ring

/-! ### Skew Order-One Lift `B(H)` and Uniform Factorial Cauchy Bound -/

private theorem s1SkewLift_eq_zero_and_neg {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {H : F1PhasePt → ℂ} (hH : AnalyticOnNhd ℂ H U) (hHh : f1IsHomog 1 U H) :
    f1DropIsAnalytic 1 U (f1SkewLift H) ∧
    (∀ q ∈ U, f1SkewLift H 0 q.1 q.2 = H q) ∧
    (∀ k, ∀ q ∈ U, f1DropAdjoint (f1SkewLift H) k q.1 q.2 = -f1SkewLift H k q.1 q.2) := by
  have hQ0 : f1DropIsAnalytic 1 U (f1DropQ0 H) := by
    refine ⟨hU, hUc, fun r => ?_, fun K hK hKU => ?_⟩
    · cases r with
      | zero => simpa [f1Piece, f1DropQ0] using ⟨hH, hHh⟩
      | succ r =>
        refine ⟨analyticOnNhd_const, fun q _ c _ => ?_⟩
        simp [f1Piece, f1DropQ0]
    · have hcont : ContinuousOn (fun z => ‖H z‖) K :=
        (hH.continuousOn.mono hKU).norm
      by_cases hKne : K.Nonempty
      · obtain ⟨q₀, _, hmax⟩ := hK.exists_isMaxOn hKne hcont
        refine ⟨‖H q₀‖, 1, norm_nonneg _, one_pos, fun r q hq => ?_⟩
        cases r with
        | zero =>
          simp only [f1DropQ0, ite_true, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
          exact hmax hq
        | succ r =>
          simp only [f1DropQ0, Nat.succ_ne_zero, ite_false, norm_zero]
          positivity
      · rw [Set.not_nonempty_iff_eq_empty] at hKne
        refine ⟨0, 1, le_refl _, one_pos, fun r q hq => by simp [hKne] at hq⟩
  have hQ0adj : f1DropIsAnalytic 1 U (f1DropAdjoint (f1DropQ0 H)) :=
    s1DropAdjoint_isAnalytic 1 hQ0
  refine ⟨⟨hU, hUc, fun r => ?_, fun K hK hKU => ?_⟩, ?_, ?_⟩
  · refine ⟨analyticOnNhd_const.mul ((hQ0.2.2.1 r).1.sub (hQ0adj.2.2.1 r).1), fun q hq c hc => ?_⟩
    change (1 / 2 : ℂ) * (f1Piece (f1DropQ0 H) r (q.1, c • q.2) -
        f1Piece (f1DropAdjoint (f1DropQ0 H)) r (q.1, c • q.2)) =
      c ^ (1 - (r : ℤ)) * ((1 / 2 : ℂ) * (f1Piece (f1DropQ0 H) r q -
        f1Piece (f1DropAdjoint (f1DropQ0 H)) r q))
    rw [(hQ0.2.2.1 r).2 q hq c hc, (hQ0adj.2.2.1 r).2 q hq c hc]
    ring
  · obtain ⟨M1, A1, hM1, hA1, hb1⟩ := hQ0.2.2.2 K hK hKU
    obtain ⟨M2, A2, hM2, hA2, hb2⟩ := hQ0adj.2.2.2 K hK hKU
    refine ⟨(M1 + M2) / 2, max A1 A2, by linarith, lt_of_lt_of_le hA1 (le_max_left _ _),
      fun r q hq => ?_⟩
    unfold f1SkewLift
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    have h1 : ‖f1DropQ0 H r q.1 q.2 - f1DropAdjoint (f1DropQ0 H) r q.1 q.2‖ ≤
        ‖f1DropQ0 H r q.1 q.2‖ + ‖f1DropAdjoint (f1DropQ0 H) r q.1 q.2‖ := norm_sub_le _ _
    have h2 : M1 * A1 ^ r * (r.factorial : ℝ) ≤ M1 * (max A1 A2) ^ r * (r.factorial : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hA1.le (le_max_left _ _) r) hM1) (Nat.cast_nonneg _)
    have h3 : M2 * A2 ^ r * (r.factorial : ℝ) ≤ M2 * (max A1 A2) ^ r * (r.factorial : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hA2.le (le_max_right _ _) r) hM2) (Nat.cast_nonneg _)
    have hb1' := le_trans (hb1 r q hq) h2
    have hb2' := le_trans (hb2 r q hq) h3
    linarith
  · intro q hq
    unfold f1SkewLift
    rw [s1DropAdjoint_principal 1 hQ0 hq]
    simp only [f1DropQ0, ite_true, zpow_one]
    ring
  · intro k q hq
    have hlin : ∀ (A B : F1DropSym),
        (∀ r, AnalyticOnNhd ℂ (f1Piece A r) U) → (∀ r, AnalyticOnNhd ℂ (f1Piece B r) U) →
        f1DropAdjoint (fun r y p => (1 / 2 : ℂ) * (A r y p - B r y p)) k q.1 q.2 =
          (1 / 2 : ℂ) * (f1DropAdjoint A k q.1 q.2 - f1DropAdjoint B k q.1 q.2) := by
      intro A B hA hB
      rw [s1DropAdjoint_eq_weylConv, s1DropAdjoint_eq_weylConv, s1DropAdjoint_eq_weylConv,
        s1DropWeylConv_eq_fintype, s1DropWeylConv_eq_fintype, s1DropWeylConv_eq_fintype]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      split_ifs
      · have hAn := s1NegMom_analyticOnNhd hUc (hA r.1)
        have hBn := s1NegMom_analyticOnNhd hUc (hB r.1)
        have hsub : f1Piece (s1DropNegMom fun r y p => (1 / 2 : ℂ) * (A r y p - B r y p)) r.1 =
            fun z => (1 / 2 : ℂ) * (f1Piece (s1DropNegMom A) r.1 z + (-1 : ℂ) * f1Piece (s1DropNegMom B) r.1 z) := by
          ext z; simp [f1Piece, s1DropNegMom]; ring
        rw [hsub]
        have haddY : Set.EqOn
            (f1IterY (s1IdxVal α) (fun z => f1Piece (s1DropNegMom A) r.1 z + (-1 : ℂ) * f1Piece (s1DropNegMom B) r.1 z))
            (fun z => f1IterY (s1IdxVal α) (f1Piece (s1DropNegMom A) r.1) z +
              (-1 : ℂ) * f1IterY (s1IdxVal α) (f1Piece (s1DropNegMom B) r.1) z) U := by
          intro z hz
          have hpair : (fun w => f1Piece (s1DropNegMom A) r.1 w + (-1 : ℂ) * f1Piece (s1DropNegMom B) r.1 w) =
              fun w => ∑ b : Bool, if b then f1Piece (s1DropNegMom A) r.1 w
                else (-1 : ℂ) * f1Piece (s1DropNegMom B) r.1 w := by
            ext w; simp
          rw [hpair, s1IterY_finset_sum Finset.univ _ hU _ (fun b _ => by
            cases b; exact analyticOnNhd_const.mul hBn; exact hAn) hz]
          simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
          have hBeq : f1Piece (s1DropNegMom B) r.1 = f1NegMom (f1Piece B r.1) := rfl
          rw [hBeq, s1IterY_smul _ _ hU hBn hz]
        have haddP : f1IterP (s1IdxVal α)
            (fun z => f1IterY (s1IdxVal α) (f1Piece (s1DropNegMom A) r.1) z +
              (-1 : ℂ) * f1IterY (s1IdxVal α) (f1Piece (s1DropNegMom B) r.1) z) q =
            f1IterP (s1IdxVal α) (f1IterY (s1IdxVal α) (f1Piece (s1DropNegMom A) r.1)) q +
              (-1 : ℂ) * f1IterP (s1IdxVal α) (f1IterY (s1IdxVal α) (f1Piece (s1DropNegMom B) r.1)) q := by
          have hpair : (fun w => f1IterY (s1IdxVal α) (f1Piece (s1DropNegMom A) r.1) w +
                (-1 : ℂ) * f1IterY (s1IdxVal α) (f1Piece (s1DropNegMom B) r.1) w) =
              fun w => ∑ b : Bool, if b then f1IterY (s1IdxVal α) (f1Piece (s1DropNegMom A) r.1) w
                else (-1 : ℂ) * f1IterY (s1IdxVal α) (f1Piece (s1DropNegMom B) r.1) w := by
            ext w; simp
          rw [hpair, s1IterP_finset_sum Finset.univ _ hU _ (fun b _ => by
            cases b; exact analyticOnNhd_const.mul (s1IterY_analyticOnNhd _ hBn)
            exact s1IterY_analyticOnNhd _ hAn) hq]
          simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
          have hBeq : f1Piece (s1DropNegMom B) r.1 = f1NegMom (f1Piece B r.1) := rfl
          rw [hBeq, s1IterP_smul _ _ hU (s1IterY_analyticOnNhd _ hBn) hq]
        have hABn : AnalyticOnNhd ℂ
            (fun z => f1Piece (s1DropNegMom A) r.1 z + (-1 : ℂ) * f1Piece (s1DropNegMom B) r.1 z) U :=
          hAn.add (analyticOnNhd_const.mul hBn)
        rw [s1IterP_congr _ hU (s1IterY_smul _ _ hU hABn) hq,
          s1IterP_smul _ _ hU (s1IterY_analyticOnNhd _ hABn) hq,
          s1IterP_congr _ hU haddY hq, haddP]
        ring
      · ring
    unfold f1SkewLift
    rw [hlin (f1DropQ0 H) (f1DropAdjoint (f1DropQ0 H)) (fun r => (hQ0.2.2.1 r).1)
        (fun r => (hQ0adj.2.2.1 r).1),
      s1DropAdjoint_invol hU hUc (fun r => (hQ0.2.2.1 r).1) k hq]
    ring

/-- Uniform Gevrey-1 factorial Cauchy bound for `B(H_μ)` (`eq:gg-op-adjoint-bound`). -/
private theorem s1SkewLift_uniform_cauchy {ι : Type} {S : Set ι} {U K : Set F1PhasePt}
    {H : ι → F1PhasePt → ℂ} {rY rP M : ℝ}
    (hU : IsOpen U) (hUc : f1IsConic U) (hrY : 0 < rY) (hrP : 0 < rP) (hM : 0 ≤ M)
    (hH : ∀ μ ∈ S, AnalyticOnNhd ℂ (H μ) U ∧ f1IsHomog 1 U (H μ))
    (hsub : ∀ q ∈ K, Metric.closedBall q.1 rY ×ˢ Metric.closedBall q.2 rP ⊆ U)
    (hb : ∀ μ ∈ S, ∀ q ∈ K, ∀ z ∈ Metric.closedBall q.1 rY ×ˢ Metric.closedBall q.2 rP, ‖H μ z‖ ≤ M) :
    f1DropHasUniformGevrey S K (fun μ => f1SkewLift (H μ)) M (3 / (rY * rP)) := by
  have hApos : 0 < 3 / (rY * rP) := by positivity
  refine ⟨hM, hApos, fun μ hμ => ⟨hM, hApos, fun k q hq => ?_⟩⟩
  have hqU : q ∈ U := hsub q hq ⟨Metric.mem_closedBall_self hrY.le, Metric.mem_closedBall_self hrP.le⟩
  cases k with
  | zero =>
    have h0 := (s1SkewLift_eq_zero_and_neg hU hUc (hH μ hμ).1 (hH μ hμ).2).2.1 q hqU
    dsimp only
    rw [h0, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, mul_one]
    exact hb μ hμ q hq q ⟨Metric.mem_closedBall_self hrY.le, Metric.mem_closedBall_self hrP.le⟩
  | succ k =>
    dsimp only
    unfold f1SkewLift
    have hQ0 : f1DropQ0 (H μ) (k + 1) q.1 q.2 = 0 := by simp [f1DropQ0]
    rw [hQ0, zero_sub, mul_neg, norm_neg, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    -- Expand (Q_0(H)^*)_{k+1} = f1MultiSum (k+1) (fun α => (α!)⁻¹ ∂_p^α ∂_y^α [H(y, -p)])
    have hadj : f1DropAdjoint (f1DropQ0 (H μ)) (k + 1) q.1 q.2 =
        f1MultiSum (k + 1) fun α =>
          ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1IterY α (f1NegMom (H μ))) q := by
      unfold f1DropAdjoint
      rw [Finset.sum_eq_single 0]
      · have h0 : f1Piece (f1DropQ0 (H μ)) 0 = H μ := rfl
        rw [Nat.sub_zero, h0]
      · intro r _ hr0
        rw [s1MultiSum_eq_triple]
        refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ =>
          Finset.sum_eq_zero fun a2 _ => ?_
        split_ifs
        · have hp : f1NegMom (f1Piece (f1DropQ0 (H μ)) r) = fun _ => 0 := by
            ext z; simp [f1NegMom, f1Piece, f1DropQ0, hr0]
          rw [hp]
          have hy : f1IterY ![a0, a1, a2] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by
            ext z; rw [s1IterY_const]; split_ifs <;> rfl
          rw [hy, s1IterP_const]; split_ifs <;> ring
        · rfl
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hnot
    -- On U, f1NegMom (H μ) = -H μ by homogeneity of degree 1!
    have hnegH : Set.EqOn (f1NegMom (H μ)) (fun z => (-1 : ℂ) * H μ z) U := by
      intro z hz
      have hh := (hH μ hμ).2 z hz (-1) (by norm_num)
      have hsm : (z.1, (-1 : ℂ) • z.2) = (z.1, -z.2) := by simp
      rw [hsm, zpow_one] at hh
      exact hh
    have hbound_α : ∀ α : Fin 3 → ℕ, α 0 + α 1 + α 2 = k + 1 →
        ‖((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1IterY α (f1NegMom (H μ))) q‖ ≤
          M * (1 / (rY * rP)) ^ (k + 1) * (((k + 1).factorial : ℝ)) := by
      intro α hα
      rw [s1IterP_congr α hU (s1IterY_congr α hU hnegH) hqU,
        s1IterP_congr α hU (s1IterY_smul α (-1) hU (hH μ hμ).1) hqU,
        s1IterP_smul α (-1) hU (s1IterY_analyticOnNhd α (hH μ hμ).1) hqU]
      rw [norm_mul, norm_mul, norm_neg, norm_one, one_mul, norm_inv, Complex.norm_natCast]
      have hC := s1Cauchy_6D hU (hH μ hμ).1 hrY hrP hM (hsub q hq) (hb μ hμ q hq) α α
      rw [hα] at hC
      have hαpos : (0 : ℝ) < (f1MultiFact α : ℝ) := by
        unfold f1MultiFact
        exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
          (Nat.factorial_pos _)
      have hfact : (f1MultiFact α : ℝ) ≤ ((k + 1).factorial : ℝ) := by
        rw [← hα]; exact_mod_cast s1MultiFact_le_len_fact α
      have h1 := mul_le_mul_of_nonneg_left hC (inv_nonneg.mpr hαpos.le)
      have hsimp : (f1MultiFact α : ℝ)⁻¹ *
          (M * (f1MultiFact α : ℝ) * (f1MultiFact α : ℝ) / (rY ^ (k + 1) * rP ^ (k + 1))) =
          M * (1 / (rY * rP)) ^ (k + 1) * (f1MultiFact α : ℝ) := by
        have hαne : (f1MultiFact α : ℝ) ≠ 0 := hαpos.ne'
        have hYne : rY ≠ 0 := hrY.ne'
        have hPne : rP ≠ 0 := hrP.ne'
        rw [one_div, inv_pow, mul_pow]
        field_simp [hαne, hYne, hPne]
      rw [hsimp] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left hfact (by positivity))
    rw [hadj]
    have hms := s1MultiSum_norm_le (k + 1) _ _ (by positivity) hbound_α
    have hrew : (3 : ℝ) ^ (k + 1) * (M * (1 / (rY * rP)) ^ (k + 1) * (((k + 1).factorial : ℝ))) =
        M * (3 / (rY * rP)) ^ (k + 1) * (((k + 1).factorial : ℝ)) := by
      rw [div_pow, div_pow, one_pow]
      ring
    rw [hrew] at hms
    have hnn : 0 ≤ M * (3 / (rY * rP)) ^ (k + 1) * (((k + 1).factorial : ℝ)) := by positivity
    linarith

/-! ### Positive & Negative Source Symbols and Skew Commutator `σ_1[B(h), B(k)] = t {h, k}` -/

private theorem s1PosSource_props {V : Set F1Coord} {F : F1Coord → ℂ}
    (hV : IsOpen V) (hF : AnalyticOnNhd ℂ F V) :
    let U : Set F1PhasePt := {q ∈ f1ConicSector | q.1 ∈ V}
    f1IsHomog 1 U (f1PosSourceSym F) ∧
    (∀ q ∈ U, f1PosSourceSym F q = f1HomLift (p9PosLift F) q) ∧
    f1DropIsAnalytic 1 U (f1SkewLift (f1PosSourceSym F)) ∧
    (∀ q ∈ U, f1SkewLift (f1PosSourceSym F) 0 q.1 q.2 = f1PosSourceSym F q) ∧
    (∀ k, ∀ q ∈ U,
      f1DropAdjoint (f1SkewLift (f1PosSourceSym F)) k q.1 q.2 =
        -f1SkewLift (f1PosSourceSym F) k q.1 q.2) := by
  intro U
  have hUopen : IsOpen U :=
    (isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)).inter (hV.preimage continuous_fst)
  have hUconic : f1IsConic U := fun q hq c hc =>
    ⟨by simpa [f1ConicSector, mul_eq_zero] using ⟨hc, hq.1⟩, hq.2⟩
  have hHom : f1IsHomog 1 U (f1PosSourceSym F) := fun q _ c _ => by
    unfold f1PosSourceSym; simp only [Pi.smul_apply, smul_eq_mul, zpow_one]; ring
  have hAna : AnalyticOnNhd ℂ (f1PosSourceSym F) U := by
    intro q hq
    have hd0 : AnalyticAt ℂ (p9BaseD 0 F) q.1 := by
      change AnalyticAt ℂ (fun y => (ContinuousLinearMap.apply ℂ ℂ (Pi.single 0 (1 : ℂ) : P9Base)) (fderiv ℂ F y)) q.1
      exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single 0 (1 : ℂ) : P9Base)).analyticAt _).comp (hF q.1 hq.2).fderiv
    have hd1 : AnalyticAt ℂ (p9BaseD 1 F) q.1 := by
      change AnalyticAt ℂ (fun y => (ContinuousLinearMap.apply ℂ ℂ (Pi.single 1 (1 : ℂ) : P9Base)) (fderiv ℂ F y)) q.1
      exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single 1 (1 : ℂ) : P9Base)).analyticAt _).comp (hF q.1 hq.2).fderiv
    have hp0 : AnalyticAt ℂ (fun z : F1PhasePt => z.2 0) q :=
      ((ContinuousLinearMap.proj (R := ℂ) 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
    have hp1 : AnalyticAt ℂ (fun z : F1PhasePt => z.2 1) q :=
      ((ContinuousLinearMap.proj (R := ℂ) 1).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
    have hfst : AnalyticAt ℂ (fun z : F1PhasePt => z.1) q :=
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord).analyticAt q
    exact (hp0.mul (hd1.comp hfst)).sub (hp1.mul (hd0.comp hfst))
  have hEq : ∀ q ∈ U, f1PosSourceSym F q = f1HomLift (p9PosLift F) q := by
    intro q hq
    have hp0 : q.2 0 ≠ 0 := hq.1
    have hchart : p9PosChart (f1PhaseToContact q) = q.1 := by
      ext i; fin_cases i <;> rfl
    unfold f1PosSourceSym f1HomLift p9PosLift
    rw [hchart]
    simp only [f1PhaseToContact, Matrix.cons_val]
    field_simp [hp0]
  obtain ⟨h1, h2, h3⟩ := s1SkewLift_eq_zero_and_neg hUopen hUconic hAna hHom
  exact ⟨hHom, hEq, h1, h2, h3⟩

private theorem s1NegSourceMode_props (Uarr : ℕ → ℕ → ℕ → ℂ) (r a j : ℕ)
    (ha : a ≤ r) (hj : j ≤ r + 4) :
    let S : Set F1PhasePt := {q | q.2 0 ≠ 0 ∧ q.2 1 ≠ 0}
    f1IsHomog 1 S (f1NegSourceMode Uarr r a j) ∧
    ∀ q ∈ S, f1NegSourceMode Uarr r a j q = f1HomLift (p9NegLift (f1NegDualMode Uarr r a j)) q := by
  intro S
  have hHom : f1IsHomog 1 S (f1NegSourceMode Uarr r a j) := by
    intro q hq c hc
    have hp0 : q.2 0 ≠ 0 := hq.1
    have hp1 : q.2 1 ≠ 0 := hq.2
    have hK : f1EulerK (q.1, c • q.2) = c * f1EulerK q := by
      unfold f1EulerK; simp only [Pi.smul_apply, smul_eq_mul]; ring
    unfold f1NegSourceMode
    simp only [Pi.smul_apply, smul_eq_mul, hK, zpow_one]
    have hpow_den : (c * q.2 0) ^ (r + 1 - a) * (c * q.2 1) ^ (a + 1) =
        c ^ (r + 2) * ((q.2 0) ^ (r + 1 - a) * (q.2 1) ^ (a + 1)) := by
      have hexp : (r + 1 - a) + (a + 1) = r + 2 := by omega
      rw [mul_pow, mul_pow, ← hexp, pow_add]; ring
    have hterm1 : (if j = 0 then (0 : ℂ) else (j : ℂ) * (-(c * f1EulerK q)) ^ (r + 4 - j) * (c * q.2 2) ^ (j - 1)) =
        c ^ (r + 3) * (if j = 0 then (0 : ℂ) else (j : ℂ) * (-f1EulerK q) ^ (r + 4 - j) * (q.2 2) ^ (j - 1)) := by
      split_ifs with hj0
      · ring
      · have hneg : -(c * f1EulerK q) = c * (-f1EulerK q) := by ring
        have hexp : (r + 4 - j) + (j - 1) = r + 3 := by omega
        rw [hneg, mul_pow, mul_pow, ← hexp, pow_add]; ring
    have hterm2 : (if r + 4 ≤ j then (0 : ℂ)
          else q.1 2 * ((r + 4 - j : ℕ) : ℂ) * (-(c * f1EulerK q)) ^ (r + 3 - j) * (c * q.2 2) ^ j) =
        c ^ (r + 3) * (if r + 4 ≤ j then (0 : ℂ)
          else q.1 2 * ((r + 4 - j : ℕ) : ℂ) * (-f1EulerK q) ^ (r + 3 - j) * (q.2 2) ^ j) := by
      split_ifs with hj4
      · ring
      · have hneg : -(c * f1EulerK q) = c * (-f1EulerK q) := by ring
        have hc3 : c ^ (r + 3 - j) * c ^ j = c ^ (r + 3) := by
          rw [← pow_add]; congr 1; omega
        rw [hneg, mul_pow, mul_pow]
        linear_combination (q.1 2 * ((r + 4 - j : ℕ) : ℂ) * (-f1EulerK q) ^ (r + 3 - j) * q.2 2 ^ j) * hc3
    rw [hterm1, hterm2]
    have hcr : c ^ (r + 3) = c * c ^ (r + 2) := by rw [pow_succ']
    have hc2 : c ^ (r + 2) ≠ 0 := pow_ne_zero _ hc
    have hden_rew : (((r + 4 - j).factorial : ℂ) * (j.factorial : ℂ) *
        (c * q.2 0) ^ (r + 1 - a) * (c * q.2 1) ^ (a + 1)) =
        c ^ (r + 2) * (((r + 4 - j).factorial : ℂ) * (j.factorial : ℂ) *
          (q.2 0) ^ (r + 1 - a) * (q.2 1) ^ (a + 1)) := by
      calc
        _ = ((r + 4 - j).factorial : ℂ) * (j.factorial : ℂ) *
              ((c * q.2 0) ^ (r + 1 - a) * (c * q.2 1) ^ (a + 1)) := by ring
        _ = ((r + 4 - j).factorial : ℂ) * (j.factorial : ℂ) *
              (c ^ (r + 2) * ((q.2 0) ^ (r + 1 - a) * (q.2 1) ^ (a + 1))) := by rw [hpow_den]
        _ = _ := by ring
    rw [hden_rew, hcr]
    field_simp [hc2]
  have hDual : ∀ q ∈ S,
      f1NegSourceMode Uarr r a j q = f1HomLift (p9NegLift (f1NegDualMode Uarr r a j)) q := by
    intro q hq
    have hp0 : q.2 0 ≠ 0 := hq.1
    have hp1 : q.2 1 ≠ 0 := hq.2
    let C0 : ℂ := ((-1 : ℂ) ^ r * Uarr r a j) / (((r + 4 - j).factorial : ℂ) * (j.factorial : ℂ))
    -- Compute p9BaseD 0 and p9BaseD 1 of f1NegDualMode at y = p9NegChart (f1PhaseToContact q)
    let y : P9Base := p9NegChart (f1PhaseToContact q)
    have hy0 : y 0 = -f1EulerK q / q.2 0 := by
      simp only [y, p9NegChart, f1PhaseToContact, f1EulerK, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      field_simp [hp0]; ring
    have hy1 : y 1 = q.2 2 / q.2 0 := by
      simp only [y, p9NegChart, f1PhaseToContact, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hy2 : y 2 = q.2 1 / q.2 0 := by
      simp only [y, p9NegChart, f1PhaseToContact, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hy2ne : y 2 ≠ 0 := by rw [hy2]; exact div_ne_zero hp1 hp0
    have hD0 : p9BaseD 0 (f1NegDualMode Uarr r a j) y =
        C0 * (if r + 4 ≤ j then 0 else ((r + 4 - j : ℕ) : ℂ) * (y 0) ^ (r + 3 - j)) *
          (y 1) ^ j / (y 2) ^ (a + 1) := by
      have hf : f1NegDualMode Uarr r a j = fun w : P9Base =>
          (C0 * (w 0) ^ (r + 4 - j) * (w 1) ^ j) * ((w 2) ^ (a + 1))⁻¹ := by
        ext w; unfold f1NegDualMode; rw [div_eq_mul_inv]
      unfold p9BaseD
      rw [hf]
      have h0 : HasFDerivAt (fun w : P9Base => w 0) (ContinuousLinearMap.proj (R := ℂ) 0) y :=
        hasFDerivAt_apply 0 y
      have h1 : HasFDerivAt (fun w : P9Base => w 1) (ContinuousLinearMap.proj (R := ℂ) 1) y :=
        hasFDerivAt_apply 1 y
      have h2 : HasFDerivAt (fun w : P9Base => w 2) (ContinuousLinearMap.proj (R := ℂ) 2) y :=
        hasFDerivAt_apply 2 y
      have h0p : HasFDerivAt (fun w : P9Base => w 0 ^ (r + 4 - j)) _ y :=
        (hasDerivAt_pow (r + 4 - j) (y 0)).hasFDerivAt.comp y h0
      have h1p : HasFDerivAt (fun w : P9Base => w 1 ^ j) _ y :=
        (hasDerivAt_pow j (y 1)).hasFDerivAt.comp y h1
      have hpow2 : ∀ m : ℕ, HasFDerivAt (fun w : P9Base => w 2 ^ m)
          ((ContinuousLinearMap.toSpanSingleton ℂ ((m : ℂ) * y 2 ^ (m - 1))).comp
            (ContinuousLinearMap.proj (R := ℂ) 2)) y := fun m =>
        (hasDerivAt_pow m (y 2)).hasFDerivAt.comp y h2
      have h2p := hpow2 (a + 1)
      have hinv : HasFDerivAt (fun w : P9Base => ((w 2) ^ (a + 1))⁻¹) _ y :=
        (hasDerivAt_inv (pow_ne_zero (a + 1) hy2ne)).hasFDerivAt.comp y h2p
      have hprod := ((h0p.const_mul C0).fun_mul h1p).fun_mul hinv
      have hfd := congrArg (fun L : P9Base →L[ℂ] ℂ => L (Pi.single 0 1)) hprod.fderiv
      rw [hfd]
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide),
        Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide),
        smul_eq_mul, mul_zero, zero_mul,
        ContinuousLinearMap.toSpanSingleton_apply]
      by_cases hj4 : r + 4 ≤ j
      · have hz : r + 4 - j = 0 := by omega
        simp [hj4, hz]
      · have hsub : r + 4 - j - 1 = r + 3 - j := by omega
        rw [ite_eq_right (fun h => absurd h hj4), hsub, div_eq_mul_inv]
        ring
    have hD1 : p9BaseD 1 (f1NegDualMode Uarr r a j) y =
        C0 * (y 0) ^ (r + 4 - j) * (if j = 0 then 0 else (j : ℂ) * (y 1) ^ (j - 1)) /
          (y 2) ^ (a + 1) := by
      have hf : f1NegDualMode Uarr r a j = fun w : P9Base =>
          (C0 * (w 0) ^ (r + 4 - j) * (w 1) ^ j) * ((w 2) ^ (a + 1))⁻¹ := by
        ext w; unfold f1NegDualMode; rw [div_eq_mul_inv]
      unfold p9BaseD
      rw [hf]
      have h0 : HasFDerivAt (fun w : P9Base => w 0) (ContinuousLinearMap.proj (R := ℂ) 0) y :=
        hasFDerivAt_apply 0 y
      have h1 : HasFDerivAt (fun w : P9Base => w 1) (ContinuousLinearMap.proj (R := ℂ) 1) y :=
        hasFDerivAt_apply 1 y
      have h2 : HasFDerivAt (fun w : P9Base => w 2) (ContinuousLinearMap.proj (R := ℂ) 2) y :=
        hasFDerivAt_apply 2 y
      have h0p : HasFDerivAt (fun w : P9Base => w 0 ^ (r + 4 - j)) _ y :=
        (hasDerivAt_pow (r + 4 - j) (y 0)).hasFDerivAt.comp y h0
      have h1p : HasFDerivAt (fun w : P9Base => w 1 ^ j) _ y :=
        (hasDerivAt_pow j (y 1)).hasFDerivAt.comp y h1
      have hpow2 : ∀ m : ℕ, HasFDerivAt (fun w : P9Base => w 2 ^ m)
          ((ContinuousLinearMap.toSpanSingleton ℂ ((m : ℂ) * y 2 ^ (m - 1))).comp
            (ContinuousLinearMap.proj (R := ℂ) 2)) y := fun m =>
        (hasDerivAt_pow m (y 2)).hasFDerivAt.comp y h2
      have h2p := hpow2 (a + 1)
      have hinv : HasFDerivAt (fun w : P9Base => ((w 2) ^ (a + 1))⁻¹) _ y :=
        (hasDerivAt_inv (pow_ne_zero (a + 1) hy2ne)).hasFDerivAt.comp y h2p
      have hprod := ((h0p.const_mul C0).fun_mul h1p).fun_mul hinv
      have hfd := congrArg (fun L : P9Base →L[ℂ] ℂ => L (Pi.single 1 1)) hprod.fderiv
      rw [hfd]
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (show (0 : Fin 3) ≠ 1 by decide),
        Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 1 by decide),
        smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add,
        ContinuousLinearMap.toSpanSingleton_apply]
      by_cases hj0 : j = 0
      · simp [hj0]
      · rw [ite_eq_right (fun h => absurd h hj0), div_eq_mul_inv]
        ring
    unfold f1HomLift p9NegLift f1NegSourceMode
    have hζ : f1PhaseToContact q 4 = q.1 2 := rfl
    rw [hζ]
    change _ = q.2 0 * (-p9BaseD 1 (f1NegDualMode Uarr r a j) y +
        q.1 2 * p9BaseD 0 (f1NegDualMode Uarr r a j) y)
    rw [hD0, hD1, hy0, hy1, hy2]
    have ht1 : q.2 0 * (C0 * (-f1EulerK q / q.2 0) ^ (r + 4 - j) *
        (if j = 0 then (0 : ℂ) else (j : ℂ) * (q.2 2 / q.2 0) ^ (j - 1)) /
        (q.2 1 / q.2 0) ^ (a + 1)) =
        C0 / ((q.2 0) ^ (r + 1 - a) * (q.2 1) ^ (a + 1)) *
        (if j = 0 then 0 else (j : ℂ) * (-f1EulerK q) ^ (r + 4 - j) * (q.2 2) ^ (j - 1)) := by
      split_ifs with hj0
      · simp
      · rw [div_pow, div_pow, div_pow]
        have he1 : q.2 0 ^ (r + 4 - j) * q.2 0 ^ (j - 1) = q.2 0 ^ (r + 3) := by
          rw [← pow_add]; congr 1; omega
        have he2 : q.2 0 ^ (r + 1 - a) * q.2 0 ^ (a + 1) * q.2 0 = q.2 0 ^ (r + 3) := by
          rw [← pow_add, ← pow_succ]; congr 1; omega
        have hp0a : q.2 0 ^ (a + 1) ≠ 0 := pow_ne_zero _ hp0
        have hp0b : q.2 0 ^ (r + 4 - j) ≠ 0 := pow_ne_zero _ hp0
        have hp0c : q.2 0 ^ (j - 1) ≠ 0 := pow_ne_zero _ hp0
        have hp0d : q.2 0 ^ (r + 1 - a) ≠ 0 := pow_ne_zero _ hp0
        have hp1a : q.2 1 ^ (a + 1) ≠ 0 := pow_ne_zero _ hp1
        calc
          q.2 0 * (C0 * ((-f1EulerK q) ^ (r + 4 - j) / q.2 0 ^ (r + 4 - j)) *
              ((j : ℂ) * (q.2 2 ^ (j - 1) / q.2 0 ^ (j - 1))) / (q.2 1 ^ (a + 1) / q.2 0 ^ (a + 1)))
              = C0 * (j : ℂ) * (-f1EulerK q) ^ (r + 4 - j) * q.2 2 ^ (j - 1) *
                (q.2 0 ^ (a + 1) * q.2 0) /
                (q.2 1 ^ (a + 1) * (q.2 0 ^ (r + 4 - j) * q.2 0 ^ (j - 1))) := by
            field_simp [hp0, hp0a, hp0b, hp0c, hp1a]
          _ = C0 * (j : ℂ) * (-f1EulerK q) ^ (r + 4 - j) * q.2 2 ^ (j - 1) *
                (q.2 0 ^ (a + 1) * q.2 0) /
                (q.2 1 ^ (a + 1) * (q.2 0 ^ (r + 1 - a) * q.2 0 ^ (a + 1) * q.2 0)) := by
            rw [he1, ← he2]
          _ = C0 / (q.2 0 ^ (r + 1 - a) * q.2 1 ^ (a + 1)) *
                ((j : ℂ) * (-f1EulerK q) ^ (r + 4 - j) * q.2 2 ^ (j - 1)) := by
            field_simp [hp0, hp0a, hp0d, hp1a]
    have ht2 : q.2 0 * (q.1 2 * (C0 *
        (if r + 4 ≤ j then (0 : ℂ) else ((r + 4 - j : ℕ) : ℂ) * (-f1EulerK q / q.2 0) ^ (r + 3 - j)) *
        (q.2 2 / q.2 0) ^ j / (q.2 1 / q.2 0) ^ (a + 1))) =
        C0 / ((q.2 0) ^ (r + 1 - a) * (q.2 1) ^ (a + 1)) *
        (if r + 4 ≤ j then 0
          else q.1 2 * ((r + 4 - j : ℕ) : ℂ) * (-f1EulerK q) ^ (r + 3 - j) * (q.2 2) ^ j) := by
      split_ifs with hj4
      · simp
      · rw [div_pow, div_pow, div_pow]
        have he1 : q.2 0 ^ (r + 3 - j) * q.2 0 ^ j = q.2 0 ^ (r + 3) := by
          rw [← pow_add]; congr 1; omega
        have he2 : q.2 0 ^ (r + 1 - a) * q.2 0 ^ (a + 1) * q.2 0 = q.2 0 ^ (r + 3) := by
          rw [← pow_add, ← pow_succ]; congr 1; omega
        have hp0a : q.2 0 ^ (a + 1) ≠ 0 := pow_ne_zero _ hp0
        have hp0b : q.2 0 ^ (r + 3 - j) ≠ 0 := pow_ne_zero _ hp0
        have hp0c : q.2 0 ^ j ≠ 0 := pow_ne_zero _ hp0
        have hp0d : q.2 0 ^ (r + 1 - a) ≠ 0 := pow_ne_zero _ hp0
        have hp1a : q.2 1 ^ (a + 1) ≠ 0 := pow_ne_zero _ hp1
        calc
          q.2 0 * (q.1 2 * (C0 * (((r + 4 - j : ℕ) : ℂ) * ((-f1EulerK q) ^ (r + 3 - j) / q.2 0 ^ (r + 3 - j))) *
              (q.2 2 ^ j / q.2 0 ^ j) / (q.2 1 ^ (a + 1) / q.2 0 ^ (a + 1))))
              = C0 * q.1 2 * ((r + 4 - j : ℕ) : ℂ) * (-f1EulerK q) ^ (r + 3 - j) * q.2 2 ^ j *
                (q.2 0 ^ (a + 1) * q.2 0) /
                (q.2 1 ^ (a + 1) * (q.2 0 ^ (r + 3 - j) * q.2 0 ^ j)) := by
            field_simp [hp0, hp0a, hp0b, hp0c, hp1a]
          _ = C0 * q.1 2 * ((r + 4 - j : ℕ) : ℂ) * (-f1EulerK q) ^ (r + 3 - j) * q.2 2 ^ j *
                (q.2 0 ^ (a + 1) * q.2 0) /
                (q.2 1 ^ (a + 1) * (q.2 0 ^ (r + 1 - a) * q.2 0 ^ (a + 1) * q.2 0)) := by
            rw [he1, ← he2]
          _ = C0 / (q.2 0 ^ (r + 1 - a) * q.2 1 ^ (a + 1)) *
                (q.1 2 * ((r + 4 - j : ℕ) : ℂ) * (-f1EulerK q) ^ (r + 3 - j) * q.2 2 ^ j) := by
            field_simp [hp0, hp0a, hp0d, hp1a]
    have hCeq : ((-1 : ℂ) ^ r * Uarr r a j) /
        (((r + 4 - j).factorial : ℂ) * (j.factorial : ℂ) *
          (q.2 0) ^ (r + 1 - a) * (q.2 1) ^ (a + 1)) =
        C0 / ((q.2 0) ^ (r + 1 - a) * (q.2 1) ^ (a + 1)) := by
      simp only [C0, div_div, mul_assoc]
    rw [hCeq]
    linear_combination ht1 - ht2
  exact ⟨hHom, hDual⟩

private theorem s1NegExample_props :
    let Uex : ℕ → ℕ → ℕ → ℂ := fun r a j => if r = 0 ∧ a = 0 ∧ j = 0 then 24 else 0
    let S : Set F1PhasePt := {q | q.2 0 ≠ 0 ∧ q.2 1 ≠ 0}
    (∀ q ∈ S, f1NegSourcePartialSum Uex 0 q = f1NegExampleSym q) ∧
    f1DropIsAnalytic 1 S (f1SkewLift f1NegExampleSym) ∧
    (∀ q ∈ S, f1SkewLift f1NegExampleSym 0 q.1 q.2 = f1NegExampleSym q) ∧
    (∀ k, ∀ q ∈ S,
      f1DropAdjoint (f1SkewLift f1NegExampleSym) k q.1 q.2 =
        -f1SkewLift f1NegExampleSym k q.1 q.2) := by
  intro Uex S
  have hSopen : IsOpen S :=
    (isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)).inter
      (isOpen_ne.preimage ((continuous_apply 1).comp continuous_snd))
  have hSconic : f1IsConic S := fun q hq c hc =>
    ⟨by simpa [mul_eq_zero] using ⟨hc, hq.1⟩, by simpa [mul_eq_zero] using ⟨hc, hq.2⟩⟩
  have hEq : ∀ q ∈ S, f1NegSourcePartialSum Uex 0 q = f1NegExampleSym q := by
    intro q hq
    unfold f1NegSourcePartialSum
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
    rw [Finset.sum_eq_single 0]
    · unfold f1NegSourceMode f1NegExampleSym
      simp only [Uex, and_self, ite_true, pow_zero, one_mul, Nat.sub_zero,
        show (4 : ℕ).factorial = 24 from rfl, Nat.factorial_zero, mul_one, pow_one,
        show ¬ (4 ≤ 0) by decide, ite_false, neg_zero, zero_add]
      have hp0 : q.2 0 ≠ 0 := hq.1
      have hp1 : q.2 1 ≠ 0 := hq.2
      field_simp [hp0, hp1]; ring
    · intro j _ hj0
      simp [f1NegSourceMode, Uex, hj0]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by decide)) hnot
  have hHom : f1IsHomog 1 S f1NegExampleSym := by
    intro q hq c hc
    have hK : f1EulerK (q.1, c • q.2) = c * f1EulerK q := by
      unfold f1EulerK; simp only [Pi.smul_apply, smul_eq_mul]; ring
    unfold f1NegExampleSym
    simp only [Pi.smul_apply, smul_eq_mul, hK, zpow_one]
    have hp0 : q.2 0 ≠ 0 := hq.1
    have hp1 : q.2 1 ≠ 0 := hq.2
    field_simp [hc, hp0, hp1]
  have hAna : AnalyticOnNhd ℂ f1NegExampleSym S := by
    intro q hq
    have hy : ∀ i : Fin 3, AnalyticAt ℂ (fun z : F1PhasePt => z.1 i) q := fun i =>
      ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
    have hp : ∀ i : Fin 3, AnalyticAt ℂ (fun z : F1PhasePt => z.2 i) q := fun i =>
      ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
    have hK : AnalyticAt ℂ f1EulerK q :=
      (((hy 0).mul (hp 0)).add ((hy 1).mul (hp 1))).add ((hy 2).mul (hp 2))
    exact (((analyticAt_const.mul (hy 2)).mul (hK.pow 3)).div ((hp 0).mul (hp 1))
      (mul_ne_zero hq.1 hq.2))
  obtain ⟨h1, h2, h3⟩ := s1SkewLift_eq_zero_and_neg hSopen hSconic hAna hHom
  exact ⟨hEq, h1, h2, h3⟩

/-- Exact Poisson bracket identity `{t h, t k}_can = t {h, k}` on `p₀ ≠ 0`. -/
private theorem s1Poisson_homLift {V : Set P9Pt} {h k : P9Pt → ℂ}
    (hV : IsOpen V) (hh : AnalyticOnNhd ℂ h V) (hk : AnalyticOnNhd ℂ k V)
    {q : F1PhasePt} (hq0 : q.2 0 ≠ 0) (hqV : f1PhaseToContact q ∈ V) :
    f1Poisson (f1HomLift h) (f1HomLift k) q = f1HomLift (p9Bracket h k) q := by
  have hpart : ∀ (f : P9Pt → ℂ), AnalyticAt ℂ f (f1PhaseToContact q) →
      f1DY 0 (f1HomLift f) q = q.2 0 * p9D 0 f (f1PhaseToContact q) ∧
      f1DY 1 (f1HomLift f) q = q.2 0 * p9D 1 f (f1PhaseToContact q) ∧
      f1DY 2 (f1HomLift f) q = q.2 0 * p9D 4 f (f1PhaseToContact q) ∧
      f1DP 0 (f1HomLift f) q = f (f1PhaseToContact q) -
        (q.2 1 / q.2 0) * p9D 2 f (f1PhaseToContact q) -
        (q.2 2 / q.2 0) * p9D 3 f (f1PhaseToContact q) ∧
      f1DP 1 (f1HomLift f) q = p9D 2 f (f1PhaseToContact q) ∧
      f1DP 2 (f1HomLift f) q = p9D 3 f (f1PhaseToContact q) := by
    intro f hf
    have hcomp_deriv : ∀ (v : F1PhasePt),
        HasFDerivAt f1PhaseToContact (fderiv ℂ f1PhaseToContact q) q →
        fderiv ℂ f1PhaseToContact q v =
          ![v.1 0, v.1 1, (v.2 1 * q.2 0 - q.2 1 * v.2 0) / q.2 0 ^ 2,
            (v.2 2 * q.2 0 - q.2 2 * v.2 0) / q.2 0 ^ 2, v.1 2] := by
      intro v hφ
      have hcoord : ∀ j : Fin 5, fderiv ℂ f1PhaseToContact q v j =
          fderiv ℂ (fun z => f1PhaseToContact z j) q v := by
        intro j
        have hproj := (ContinuousLinearMap.proj (R := ℂ) j).hasFDerivAt.comp q hφ
        exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) hproj.fderiv.symm
      ext j
      rw [hcoord j]
      have hy : ∀ i : Fin 3, HasFDerivAt (fun z : F1PhasePt => z.1 i)
          ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) q :=
        fun i => ((ContinuousLinearMap.proj (R := ℂ) i).comp
          (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt
      have hp : ∀ i : Fin 3, HasFDerivAt (fun z : F1PhasePt => z.2 i)
          ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) q :=
        fun i => ((ContinuousLinearMap.proj (R := ℂ) i).comp
          (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt
      fin_cases j
      · change fderiv ℂ (fun z : F1PhasePt => z.1 0) q v = v.1 0
        rw [(hy 0).fderiv]; rfl
      · change fderiv ℂ (fun z : F1PhasePt => z.1 1) q v = v.1 1
        rw [(hy 1).fderiv]; rfl
      · change fderiv ℂ (fun z : F1PhasePt => z.2 1 / z.2 0) q v =
            (v.2 1 * q.2 0 - q.2 1 * v.2 0) / q.2 0 ^ 2
        have hdiv : (fun z : F1PhasePt => z.2 1 / z.2 0) = fun z => z.2 1 * (z.2 0)⁻¹ :=
          funext fun z => div_eq_mul_inv _ _
        rw [hdiv]
        have hinv : HasFDerivAt (fun z : F1PhasePt => (z.2 0)⁻¹) _ q :=
          (hasDerivAt_inv hq0).hasFDerivAt.comp q (hp 0)
        have hd := (hp 1).fun_mul hinv
        rw [hd.fderiv]
        simp only [add_apply, smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          ContinuousLinearMap.coe_snd', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
        field_simp; ring
      · change fderiv ℂ (fun z : F1PhasePt => z.2 2 / z.2 0) q v =
            (v.2 2 * q.2 0 - q.2 2 * v.2 0) / q.2 0 ^ 2
        have hdiv : (fun z : F1PhasePt => z.2 2 / z.2 0) = fun z => z.2 2 * (z.2 0)⁻¹ :=
          funext fun z => div_eq_mul_inv _ _
        rw [hdiv]
        have hinv : HasFDerivAt (fun z : F1PhasePt => (z.2 0)⁻¹) _ q :=
          (hasDerivAt_inv hq0).hasFDerivAt.comp q (hp 0)
        have hd := (hp 2).fun_mul hinv
        rw [hd.fderiv]
        simp only [add_apply, smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          ContinuousLinearMap.coe_snd', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
        field_simp; ring
      · change fderiv ℂ (fun z : F1PhasePt => z.1 2) q v = v.1 2
        rw [(hy 2).fderiv]; rfl
    have hφ : DifferentiableAt ℂ f1PhaseToContact q := by
      rw [differentiableAt_pi]
      intro j
      have hy : ∀ i : Fin 3, DifferentiableAt ℂ (fun z : F1PhasePt => z.1 i) q := fun i =>
        ((ContinuousLinearMap.proj (R := ℂ) i).comp
          (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).differentiableAt
      have hp : ∀ i : Fin 3, DifferentiableAt ℂ (fun z : F1PhasePt => z.2 i) q := fun i =>
        ((ContinuousLinearMap.proj (R := ℂ) i).comp
          (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).differentiableAt
      fin_cases j
      · exact hy 0
      · exact hy 1
      · change DifferentiableAt ℂ (fun z : F1PhasePt => z.2 1 / z.2 0) q
        rw [show (fun z : F1PhasePt => z.2 1 / z.2 0) = fun z => z.2 1 * (z.2 0)⁻¹ from
          funext fun _ => div_eq_mul_inv _ _]
        exact (hp 1).mul ((hp 0).inv hq0)
      · change DifferentiableAt ℂ (fun z : F1PhasePt => z.2 2 / z.2 0) q
        rw [show (fun z : F1PhasePt => z.2 2 / z.2 0) = fun z => z.2 2 * (z.2 0)⁻¹ from
          funext fun _ => div_eq_mul_inv _ _]
        exact (hp 2).mul ((hp 0).inv hq0)
      · exact hy 2
    have hLift : ∀ v : F1PhasePt, fderiv ℂ (f1HomLift f) q v =
        v.2 0 * f (f1PhaseToContact q) +
        q.2 0 * fderiv ℂ f (f1PhaseToContact q) (fderiv ℂ f1PhaseToContact q v) := by
      intro v
      have hp0 : HasFDerivAt (fun z : F1PhasePt => z.2 0)
          ((ContinuousLinearMap.proj (R := ℂ) 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) q :=
        ((ContinuousLinearMap.proj (R := ℂ) 0).comp
          (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt
      have hfc : HasFDerivAt (fun z : F1PhasePt => f (f1PhaseToContact z))
          ((fderiv ℂ f (f1PhaseToContact q)).comp (fderiv ℂ f1PhaseToContact q)) q :=
        hf.differentiableAt.hasFDerivAt.comp q hφ.hasFDerivAt
      have hmul := hp0.fun_mul hfc
      rw [show f1HomLift f = fun z => z.2 0 * f (f1PhaseToContact z) from rfl, hmul.fderiv]
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      ring
    have heval : ∀ (w : P9Pt), fderiv ℂ f (f1PhaseToContact q) w =
        w 0 * p9D 0 f (f1PhaseToContact q) + w 1 * p9D 1 f (f1PhaseToContact q) +
        w 2 * p9D 2 f (f1PhaseToContact q) + w 3 * p9D 3 f (f1PhaseToContact q) +
        w 4 * p9D 4 f (f1PhaseToContact q) := by
      intro w
      have hw : w = ∑ j : Fin 5, w j • Pi.single j (1 : ℂ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw]
      rw [map_sum, Fin.sum_univ_five]
      simp only [map_smul, smul_eq_mul, p9D]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change fderiv ℂ (f1HomLift f) q (s1DirY 0) = _
      rw [hLift, hcomp_deriv _ hφ.hasFDerivAt, heval]
      simp [s1DirY]
    · change fderiv ℂ (f1HomLift f) q (s1DirY 1) = _
      rw [hLift, hcomp_deriv _ hφ.hasFDerivAt, heval]
      simp [s1DirY]
    · change fderiv ℂ (f1HomLift f) q (s1DirY 2) = _
      rw [hLift, hcomp_deriv _ hφ.hasFDerivAt, heval]
      simp [s1DirY]
    · change fderiv ℂ (f1HomLift f) q (s1DirP 0) = _
      rw [hLift, hcomp_deriv _ hφ.hasFDerivAt, heval]
      simp only [s1DirP, Pi.single_eq_same,
        Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide),
        Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide),
        Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_mul, zero_sub, zero_add, one_mul, mul_one]
      field_simp [hq0]; ring
    · change fderiv ℂ (f1HomLift f) q (s1DirP 1) = _
      rw [hLift, hcomp_deriv _ hφ.hasFDerivAt, heval]
      simp only [s1DirP, Pi.single_eq_same,
        Pi.single_eq_of_ne (show (0 : Fin 3) ≠ 1 by decide),
        Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 1 by decide),
        Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_mul, mul_zero, sub_zero, one_mul, zero_add, add_zero]
      field_simp [hq0]; ring
    · change fderiv ℂ (f1HomLift f) q (s1DirP 2) = _
      rw [hLift, hcomp_deriv _ hφ.hasFDerivAt, heval]
      simp only [s1DirP, Pi.single_eq_same,
        Pi.single_eq_of_ne (show (0 : Fin 3) ≠ 2 by decide),
        Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 2 by decide),
        Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_mul, mul_zero, sub_zero, one_mul, zero_add, add_zero]
      field_simp [hq0]; ring
  obtain ⟨hh0, hh1, hh2, hhp0, hhp1, hhp2⟩ := hpart h (hh _ hqV)
  obtain ⟨hk0, hk1, hk2, hkp0, hkp1, hkp2⟩ := hpart k (hk _ hqV)
  unfold f1Poisson
  rw [Fin.sum_univ_three, hh0, hh1, hh2, hhp0, hhp1, hhp2, hk0, hk1, hk2, hkp0, hkp1, hkp2]
  unfold f1HomLift p9Bracket p9ContactField
  simp only [f1PhaseToContact, Matrix.cons_val]
  have _ := hV
  ring

/-! ### Part D: Finite-Amplitude Algebra over `A_N = JetAlgebra N`, Duhamel BCH, and Theorem F.1 -/


private theorem s1ZIsAnalytic_zero {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) (m : ℤ) :
    f1ZIsAnalytic m U f1ZZero := by
  refine ⟨fun _ _ _ _ => rfl, hU, hUc, fun r => ⟨analyticOnNhd_const, fun _ _ _ _ => by simp [f1Piece, f1ToDrop, f1ZZero]⟩,
    fun _ _ _ => ⟨0, 1, le_refl _, one_pos, fun _ _ _ => by simp [f1ToDrop, f1ZZero]⟩⟩

private theorem s1ZIsAnalytic_one {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) :
    f1ZIsAnalytic 0 U f1ZOne := by
  refine ⟨fun d hd q _ => by simp [f1ZOne, f1OfDrop, show ¬ (d ≤ 0) by omega], hU, hUc, fun r => ?_,
    fun _ _ _ => ⟨1, 1, zero_le_one, one_pos, fun r q _ => ?_⟩⟩
  · cases r with
    | zero =>
      refine ⟨analyticOnNhd_const, fun q _ c _ => ?_⟩
      simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
    | succ r =>
      have h0 : f1Piece (f1ToDrop 0 f1ZOne) (r + 1) = fun _ => 0 := by
        ext z; simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
      rw [h0]
      exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
  · cases r with
    | zero => simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
    | succ r => simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]

private theorem s1ZIsAnalytic_of_le {U : Set F1PhasePt} {m m' : ℤ} (hm : m ≤ m') {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) : f1ZIsAnalytic m' U P := by
  let dm := (m' - m).toNat
  refine ⟨fun d hd q hq => hP.1 d (by omega) q hq, hP.2.1, hP.2.2.1, fun r => ?_, fun K hK hKU => ?_⟩
  · by_cases hr : r < dm
    · have hz : Set.EqOn (f1Piece (f1ToDrop m' P) r) (fun _ => 0) U := fun q hq =>
        hP.1 (m' - r) (by omega) q hq
      refine ⟨fun q hq => (show AnalyticAt ℂ (fun _ => (0 : ℂ)) q from analyticAt_const).congr
          (Filter.eventually_of_mem (hP.2.1.mem_nhds hq) fun z hz' => (hz hz').symm),
        fun q hq c hc => by rw [hz (hP.2.2.1 q hq c hc), hz hq, mul_zero]⟩
    · have hEq : f1Piece (f1ToDrop m' P) r = f1Piece (f1ToDrop m P) (r - dm) := by
        ext z; unfold f1Piece f1ToDrop; congr 1; omega
      have hdeg : (m' : ℤ) - (r : ℤ) = m - ((r - dm : ℕ) : ℤ) := by omega
      rw [hEq, hdeg]
      exact hP.2.2.2.1 (r - dm)
  · obtain ⟨M, A, hM, hA, hb⟩ := hP.2.2.2.2 K hK hKU
    refine ⟨M, max A 1, hM, lt_of_lt_of_le one_pos (le_max_right _ _), fun r q hq => ?_⟩
    by_cases hr : r < dm
    · have hz : f1ToDrop m' P r q.1 q.2 = 0 := hP.1 (m' - r) (by omega) q (hKU hq)
      rw [hz, norm_zero]; positivity
    · have hEq : f1ToDrop m' P r q.1 q.2 = f1ToDrop m P (r - dm) q.1 q.2 := by
        unfold f1ToDrop; congr 1; omega
      rw [hEq]
      have h1 := hb (r - dm) q hq
      have hA1 : A ^ (r - dm) ≤ (max A 1) ^ r := by
        calc
          A ^ (r - dm) ≤ (max A 1) ^ (r - dm) := pow_le_pow_left₀ hA.le (le_max_left _ _) _
          _ ≤ (max A 1) ^ r := pow_le_pow_right₀ (le_max_right _ _) (Nat.sub_le r dm)
      have hf : ((r - dm).factorial : ℝ) ≤ (r.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.sub_le r dm)
      exact le_trans h1 (mul_le_mul (mul_le_mul_of_nonneg_left hA1 hM) hf (Nat.cast_nonneg _) (by positivity))

private theorem s1ZIsAnalytic_add {U : Set F1PhasePt} {m : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic m U Q) : f1ZIsAnalytic m U (f1ZAdd P Q) := by
  refine ⟨fun d hd q hq => by simp [f1ZAdd, hP.1 d hd q hq, hQ.1 d hd q hq], hP.2.1, hP.2.2.1,
    fun r => ⟨(hP.2.2.2.1 r).1.add (hQ.2.2.2.1 r).1, fun q hq c hc => by
      change P (m - r) q.1 (c • q.2) + Q (m - r) q.1 (c • q.2) =
        c ^ (m - r) * (P (m - r) q.1 q.2 + Q (m - r) q.1 q.2)
      have h1 : P (m - r) q.1 (c • q.2) = c ^ (m - r) * P (m - r) q.1 q.2 := (hP.2.2.2.1 r).2 q hq c hc
      have h2 : Q (m - r) q.1 (c • q.2) = c ^ (m - r) * Q (m - r) q.1 q.2 := (hQ.2.2.2.1 r).2 q hq c hc
      rw [h1, h2]; ring⟩,
    fun K hK hKU => ?_⟩
  obtain ⟨M1, A1, hM1, hA1, hb1⟩ := hP.2.2.2.2 K hK hKU
  obtain ⟨M2, A2, hM2, hA2, hb2⟩ := hQ.2.2.2.2 K hK hKU
  refine ⟨M1 + M2, max A1 A2, by linarith, lt_of_lt_of_le hA1 (le_max_left _ _), fun r q hq => ?_⟩
  have h1 := le_trans (hb1 r q hq) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA1.le (le_max_left A1 A2) r) hM1) (Nat.cast_nonneg _))
  have h2 := le_trans (hb2 r q hq) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA2.le (le_max_right A1 A2) r) hM2) (Nat.cast_nonneg _))
  calc
    ‖f1ToDrop m (f1ZAdd P Q) r q.1 q.2‖
        ≤ ‖f1ToDrop m P r q.1 q.2‖ + ‖f1ToDrop m Q r q.1 q.2‖ := norm_add_le _ _
    _ ≤ (M1 + M2) * (max A1 A2) ^ r * (r.factorial : ℝ) := by linarith

private theorem s1ZIsAnalytic_smul {U : Set F1PhasePt} {m : ℤ} (c : ℂ) {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) : f1ZIsAnalytic m U (f1ZSmul c P) := by
  refine ⟨fun d hd q hq => by simp [f1ZSmul, hP.1 d hd q hq], hP.2.1, hP.2.2.1,
    fun r => ⟨analyticOnNhd_const.mul (hP.2.2.2.1 r).1, fun q hq s hs => by
      change c * P (m - r) q.1 (s • q.2) = s ^ (m - r) * (c * P (m - r) q.1 q.2)
      have h1 : P (m - r) q.1 (s • q.2) = s ^ (m - r) * P (m - r) q.1 q.2 := (hP.2.2.2.1 r).2 q hq s hs
      rw [h1]; ring⟩,
    fun K hK hKU => ?_⟩
  obtain ⟨M, A, hM, hA, hb⟩ := hP.2.2.2.2 K hK hKU
  refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg _) hM, hA, fun r q hq => ?_⟩
  change ‖c * f1ToDrop m P r q.1 q.2‖ ≤ _
  rw [norm_mul, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using hb r q hq) (norm_nonneg _)

private theorem s1ZIsAnalytic_sub {U : Set F1PhasePt} {m : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic m U Q) : f1ZIsAnalytic m U (f1ZSub P Q) := by
  have heq : f1ZSub P Q = f1ZAdd P (f1ZSmul (-1) Q) := by
    ext d y p; simp [f1ZSub, f1ZAdd, f1ZSmul]; ring
  rw [heq]; exact s1ZIsAnalytic_add hP (s1ZIsAnalytic_smul (-1) hQ)

private theorem s1ZIsAnalytic_finset_sum {α : Type} (s : Finset α) {U : Set F1PhasePt}
    (hU : IsOpen U) (hUc : f1IsConic U) (m : ℤ) (F : α → F1ZSym)
    (hF : ∀ a ∈ s, f1ZIsAnalytic m U (F a)) :
    f1ZIsAnalytic m U (fun d y p => ∑ a ∈ s, F a d y p) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact s1ZIsAnalytic_zero hU hUc m
  | insert a s ha ih =>
    have heq : (fun d y p => ∑ b ∈ insert a s, F b d y p) =
        f1ZAdd (F a) (fun d y p => ∑ b ∈ s, F b d y p) := by
      ext d y p; exact Finset.sum_insert ha
    rw [heq]
    exact s1ZIsAnalytic_add (hF a (Finset.mem_insert_self a s))
      (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))

private theorem s1ZIsAnalytic_prod {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZIsAnalytic (m + n) U (f1ZProd m n P Q) := by
  have hdp := s1DropProd_isAnalytic m n hP.2 hQ.2
  have hto : f1ToDrop (m + n) (f1ZProd m n P Q) = f1DropProd (f1ToDrop m P) (f1ToDrop n Q) := by
    ext r y p; unfold f1ToDrop f1ZProd f1OfDrop
    simp only [sub_le_self_iff, Nat.cast_nonneg, ite_true, sub_sub_cancel, Int.toNat_natCast]; rfl
  refine ⟨fun d hd q _ => by unfold f1ZProd f1OfDrop; rw [ite_eq_right (fun h => by omega)], ?_⟩
  rwa [hto]

private theorem s1ZIsAnalytic_adjoint {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) : f1ZIsAnalytic m U (f1ZAdjoint m P) := by
  have hda := s1DropAdjoint_isAnalytic m hP.2
  have hto : f1ToDrop m (f1ZAdjoint m P) = f1DropAdjoint (f1ToDrop m P) := by
    ext r y p; unfold f1ToDrop f1ZAdjoint f1OfDrop
    simp only [sub_le_self_iff, Nat.cast_nonneg, ite_true, sub_sub_cancel, Int.toNat_natCast]; rfl
  refine ⟨fun d hd q _ => by unfold f1ZAdjoint f1OfDrop; rw [ite_eq_right (fun h => by omega)], ?_⟩
  rwa [hto]

private theorem s1ZIsAnalytic_congr {U : Set F1PhasePt} {m : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hPQ : f1ZEqOn U P Q) : f1ZIsAnalytic m U Q := by
  refine ⟨fun d hd q hq => (hPQ d q hq).symm.trans (hP.1 d hd q hq), hP.2.1, hP.2.2.1,
    fun r => ⟨fun q hq => ((hP.2.2.2.1 r).1 q hq).congr
        (Filter.eventually_of_mem (hP.2.1.mem_nhds hq) fun z hz => hPQ (m - r) z hz),
      fun q hq c hc => by
        change Q (m - r) q.1 (c • q.2) = c ^ (m - r) * Q (m - r) q.1 q.2
        rw [← hPQ (m - r) (q.1, c • q.2) (hP.2.2.1 q hq c hc), ← hPQ (m - r) q hq]
        exact (hP.2.2.2.1 r).2 q hq c hc⟩,
    fun K hK hKU => ?_⟩
  obtain ⟨M, A, hM, hA, hb⟩ := hP.2.2.2.2 K hK hKU
  refine ⟨M, A, hM, hA, fun r q hq => ?_⟩
  change ‖Q (m - r) q.1 q.2‖ ≤ _
  rw [← hPQ (m - r) q (hKU hq)]
  exact hb r q hq

private theorem s1ZIsAnalytic_comm {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZIsAnalytic (m + n - 1) U (f1ZComm m n P Q) := by
  have h1 := s1ZIsAnalytic_prod hP hQ
  have h2 := s1ZIsAnalytic_prod hQ hP
  have h2' : f1ZIsAnalytic (m + n) U (f1ZProd n m Q P) := by rwa [add_comm n m] at h2
  have hsub := s1ZIsAnalytic_sub h1 h2'
  have hfil := (s1ZComm_principal (U := U) m n P Q).1
  refine ⟨hfil, hsub.2.1, hsub.2.2.1, fun r => ?_, fun K hK hKU => ?_⟩
  · have heq : f1Piece (f1ToDrop (m + n - 1) (f1ZComm m n P Q)) r =
        f1Piece (f1ToDrop (m + n) (f1ZComm m n P Q)) (r + 1) := by
      ext z; unfold f1Piece f1ToDrop; congr 1; omega
    have hdeg : m + n - 1 - (r : ℤ) = m + n - ((r + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [heq, hdeg]
    exact hsub.2.2.2.1 (r + 1)
  · obtain ⟨M, A, hM, hA, hb⟩ := hsub.2.2.2.2 K hK hKU
    refine ⟨M * A, 2 * A, by positivity, by positivity, fun r q hq => ?_⟩
    have heq : f1ToDrop (m + n - 1) (f1ZComm m n P Q) r q.1 q.2 =
        f1ToDrop (m + n) (f1ZComm m n P Q) (r + 1) q.1 q.2 := by
      unfold f1ToDrop; congr 1; omega
    rw [heq]
    have h1' := hb (r + 1) q hq
    have hfact : ((r + 1).factorial : ℝ) ≤ (2 : ℝ) ^ r * (r.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hnat : ∀ n : ℕ, n + 1 ≤ 2 ^ n := fun n => by
        induction n with
        | zero => norm_num
        | succ n ih =>
          have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
          have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
          omega
      have h2r : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast hnat r
      exact mul_le_mul_of_nonneg_right h2r (Nat.cast_nonneg _)
    calc
      ‖f1ToDrop (m + n) (f1ZComm m n P Q) (r + 1) q.1 q.2‖
          ≤ M * A ^ (r + 1) * ((r + 1).factorial : ℝ) := h1'
      _ ≤ M * A ^ (r + 1) * ((2 : ℝ) ^ r * (r.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hfact (by positivity)
      _ = M * A * (2 * A) ^ r * (r.factorial : ℝ) := by rw [pow_succ, mul_pow]; ring

private theorem s1ZProd_congr {U : Set F1PhasePt} (hU : IsOpen U) (m n : ℤ) {P P' Q Q' : F1ZSym}
    (hP : f1ZEqOn U P P') (hQ : f1ZEqOn U Q Q') :
    f1ZEqOn U (f1ZProd m n P Q) (f1ZProd m n P' Q') := by
  intro d q hq
  unfold f1ZProd f1OfDrop
  split_ifs with hd
  · rw [s1DropProd_eq_fintype, s1DropProd_eq_fintype]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun α _ => ?_
    split_ifs
    · have hPr : Set.EqOn (f1Piece (f1ToDrop m P) r.1) (f1Piece (f1ToDrop m P') r.1) U :=
        fun z hz => hP (m - r.1) z hz
      have hQs : Set.EqOn (f1Piece (f1ToDrop n Q) s.1) (f1Piece (f1ToDrop n Q') s.1) U :=
        fun z hz => hQ (n - s.1) z hz
      rw [s1IterP_congr _ hU hPr hq, s1IterY_congr _ hU hQs hq]
    · rfl
  · rfl

private theorem s1ZAdjoint_congr {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) (m : ℤ)
    {P P' : F1ZSym} (hP : f1ZEqOn U P P') : f1ZEqOn U (f1ZAdjoint m P) (f1ZAdjoint m P') := by
  intro d q hq
  unfold f1ZAdjoint f1OfDrop
  split_ifs with hd
  · rw [s1DropAdjoint_eq_weylConv, s1DropAdjoint_eq_weylConv,
      s1DropWeylConv_eq_fintype, s1DropWeylConv_eq_fintype]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun α _ => ?_
    split_ifs
    · congr 1
      refine s1IterP_congr _ hU (s1IterY_congr _ hU fun z hz => ?_) hq
      exact hP (m - r.1) (z.1, -z.2) (s1NegMom_mem hUc hz)
    · rfl
  · rfl

private theorem s1ZProd_assoc {U : Set F1PhasePt} {m n l : ℤ} {P Q R : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) (hR : f1ZIsAnalytic l U R) :
    f1ZEqOn U (f1ZProd (m + n) l (f1ZProd m n P Q) R)
      (f1ZProd m (n + l) P (f1ZProd n l Q R)) := by
  intro d q hq
  unfold f1ZProd
  have htoPQ : f1ToDrop (m + n) (f1OfDrop (m + n) (f1DropProd (f1ToDrop m P) (f1ToDrop n Q))) =
      f1DropProd (f1ToDrop m P) (f1ToDrop n Q) := by
    ext r y p; unfold f1ToDrop f1OfDrop
    simp only [sub_le_self_iff, Nat.cast_nonneg, ite_true, sub_sub_cancel, Int.toNat_natCast]
  have htoQR : f1ToDrop (n + l) (f1OfDrop (n + l) (f1DropProd (f1ToDrop n Q) (f1ToDrop l R))) =
      f1DropProd (f1ToDrop n Q) (f1ToDrop l R) := by
    ext r y p; unfold f1ToDrop f1OfDrop
    simp only [sub_le_self_iff, Nat.cast_nonneg, ite_true, sub_sub_cancel, Int.toNat_natCast]
  rw [htoPQ, htoQR, add_assoc m n l]
  unfold f1OfDrop
  split_ifs with hd
  · exact s1DropProd_assoc hP.2.1 (fun r => (hP.2.2.2.1 r).1) (fun s => (hQ.2.2.2.1 s).1)
      (fun t => (hR.2.2.2.1 t).1) _ hq
  · rfl

private theorem s1ZProd_one_left {U : Set F1PhasePt} (m : ℤ) {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) : f1ZEqOn U (f1ZProd 0 m f1ZOne P) P := by
  intro d q hq
  unfold f1ZProd f1OfDrop
  rw [zero_add]
  by_cases hd : d ≤ m
  · rw [ite_eq_left (hd)]
    have hto1 : f1ToDrop 0 f1ZOne = f1DropOne := by
      ext r y p; unfold f1ToDrop f1ZOne f1OfDrop
      simp only [sub_le_self_iff, Nat.cast_nonneg, ite_true, sub_sub_cancel, Int.toNat_natCast]
    rw [hto1, s1DropProd_one_left (f1ToDrop m P) _ hq]
    unfold f1ToDrop; congr 1; omega
  · rw [ite_eq_right (fun h => absurd h hd)]
    exact (hP.1 d (by omega) q hq).symm

private theorem s1ZProd_one_right {U : Set F1PhasePt} (m : ℤ) {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) : f1ZEqOn U (f1ZProd m 0 P f1ZOne) P := by
  intro d q hq
  unfold f1ZProd f1OfDrop
  rw [add_zero]
  by_cases hd : d ≤ m
  · rw [ite_eq_left (hd)]
    have hto1 : f1ToDrop 0 f1ZOne = f1DropOne := by
      ext r y p; unfold f1ToDrop f1ZOne f1OfDrop
      simp only [sub_le_self_iff, Nat.cast_nonneg, ite_true, sub_sub_cancel, Int.toNat_natCast]
    rw [hto1, s1DropProd_one_right (f1ToDrop m P) _ hq]
    unfold f1ToDrop; congr 1; omega
  · rw [ite_eq_right (fun h => absurd h hd)]
    exact (hP.1 d (by omega) q hq).symm

private theorem s1ZProd_add_left (m n : ℤ) {U : Set F1PhasePt} (hU : IsOpen U) {P1 P2 Q : F1ZSym}
    (hP1 : ∀ r, AnalyticOnNhd ℂ (f1Piece (f1ToDrop m P1) r) U)
    (hP2 : ∀ r, AnalyticOnNhd ℂ (f1Piece (f1ToDrop m P2) r) U) :
    f1ZEqOn U (f1ZProd m n (f1ZAdd P1 P2) Q) (f1ZAdd (f1ZProd m n P1 Q) (f1ZProd m n P2 Q)) := by
  intro d q hq
  change f1ZProd m n (f1ZAdd P1 P2) Q d q.1 q.2 = f1ZProd m n P1 Q d q.1 q.2 + f1ZProd m n P2 Q d q.1 q.2
  unfold f1ZProd f1OfDrop
  split_ifs with hd
  · rw [s1DropProd_eq_fintype, s1DropProd_eq_fintype, s1DropProd_eq_fintype,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs
    · have hpair : f1Piece (f1ToDrop m (f1ZAdd P1 P2)) r.1 = fun z =>
          ∑ b : Bool, if b then f1Piece (f1ToDrop m P1) r.1 z else f1Piece (f1ToDrop m P2) r.1 z := by
        ext z; simp [f1Piece, f1ToDrop, f1ZAdd]
      rw [hpair, s1IterP_finset_sum Finset.univ _ hU _ (fun b _ => by
        cases b; exact hP2 r.1; exact hP1 r.1) hq]
      simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false]; ring
    · ring
  · ring

private theorem s1ZProd_add_right (m n : ℤ) {U : Set F1PhasePt} (hU : IsOpen U) {P Q1 Q2 : F1ZSym}
    (hQ1 : ∀ s, AnalyticOnNhd ℂ (f1Piece (f1ToDrop n Q1) s) U)
    (hQ2 : ∀ s, AnalyticOnNhd ℂ (f1Piece (f1ToDrop n Q2) s) U) :
    f1ZEqOn U (f1ZProd m n P (f1ZAdd Q1 Q2)) (f1ZAdd (f1ZProd m n P Q1) (f1ZProd m n P Q2)) := by
  intro d q hq
  change f1ZProd m n P (f1ZAdd Q1 Q2) d q.1 q.2 = f1ZProd m n P Q1 d q.1 q.2 + f1ZProd m n P Q2 d q.1 q.2
  unfold f1ZProd f1OfDrop
  split_ifs with hd
  · rw [s1DropProd_eq_fintype, s1DropProd_eq_fintype, s1DropProd_eq_fintype,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs
    · have hpair : f1Piece (f1ToDrop n (f1ZAdd Q1 Q2)) s.1 = fun z =>
          ∑ b : Bool, if b then f1Piece (f1ToDrop n Q1) s.1 z else f1Piece (f1ToDrop n Q2) s.1 z := by
        ext z; simp [f1Piece, f1ToDrop, f1ZAdd]
      rw [hpair, s1IterY_finset_sum Finset.univ _ hU _ (fun b _ => by
        cases b; exact hQ2 s.1; exact hQ1 s.1) hq]
      simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false]; ring
    · ring
  · ring

private theorem s1ZProd_smul_left (m n : ℤ) {U : Set F1PhasePt} (hU : IsOpen U) (c : ℂ) {P Q : F1ZSym}
    (hP : ∀ r, AnalyticOnNhd ℂ (f1Piece (f1ToDrop m P) r) U) :
    f1ZEqOn U (f1ZProd m n (f1ZSmul c P) Q) (f1ZSmul c (f1ZProd m n P Q)) := by
  intro d q hq
  change f1ZProd m n (f1ZSmul c P) Q d q.1 q.2 = c * f1ZProd m n P Q d q.1 q.2
  unfold f1ZProd f1OfDrop
  split_ifs with hd
  · rw [s1DropProd_eq_fintype, s1DropProd_eq_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs
    · rw [show f1Piece (f1ToDrop m (f1ZSmul c P)) r.1 = fun z => c * f1Piece (f1ToDrop m P) r.1 z from rfl,
        s1IterP_smul _ c hU (hP r.1) hq]
      ring
    · ring
  · ring

private theorem s1ZProd_smul_right (m n : ℤ) {U : Set F1PhasePt} (hU : IsOpen U) (c : ℂ) {P Q : F1ZSym}
    (hQ : ∀ s, AnalyticOnNhd ℂ (f1Piece (f1ToDrop n Q) s) U) :
    f1ZEqOn U (f1ZProd m n P (f1ZSmul c Q)) (f1ZSmul c (f1ZProd m n P Q)) := by
  intro d q hq
  change f1ZProd m n P (f1ZSmul c Q) d q.1 q.2 = c * f1ZProd m n P Q d q.1 q.2
  unfold f1ZProd f1OfDrop
  split_ifs with hd
  · rw [s1DropProd_eq_fintype, s1DropProd_eq_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs
    · rw [show f1Piece (f1ToDrop n (f1ZSmul c Q)) s.1 = fun z => c * f1Piece (f1ToDrop n Q) s.1 z from rfl,
        s1IterY_smul _ c hU (hQ s.1) hq]
      ring
    · ring
  · ring

private theorem s1ZProd_finset_sum_left {ι : Type} (s : Finset ι) (m n : ℤ) {U : Set F1PhasePt}
    (hU : IsOpen U) (hUc : f1IsConic U) (F : ι → F1ZSym) (Q : F1ZSym)
    (hF : ∀ a ∈ s, f1ZIsAnalytic m U (F a)) :
    f1ZEqOn U (f1ZProd m n (fun d y p => ∑ a ∈ s, F a d y p) Q)
      (fun d y p => ∑ a ∈ s, f1ZProd m n (F a) Q d y p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro d q hq
    have hz : f1ZProd m n f1ZZero Q d q.1 q.2 = 0 := by
      have := s1ZProd_smul_left m n hU 0 (P := f1ZZero) (Q := Q)
        (fun r => (s1ZIsAnalytic_zero hU hUc m).2.2.2.1 r |>.1) d q hq
      have h0 : f1ZSmul 0 f1ZZero = f1ZZero := by ext a b c; simp [f1ZSmul, f1ZZero]
      rw [h0] at this; simpa [f1ZSmul] using this
    simp only [Finset.sum_empty]; exact hz
  | insert a s ha ih =>
    intro d q hq
    have hsum : (fun d y p => ∑ b ∈ insert a s, F b d y p) =
        f1ZAdd (F a) (fun d y p => ∑ b ∈ s, F b d y p) := by
      ext d' y' p'; exact Finset.sum_insert ha
    have hFa := hF a (Finset.mem_insert_self a s)
    have hFs := s1ZIsAnalytic_finset_sum s hU hUc m F fun b hb => hF b (Finset.mem_insert_of_mem hb)
    rw [hsum, s1ZProd_add_left m n hU (fun r => (hFa.2.2.2.1 r).1) (fun r => (hFs.2.2.2.1 r).1) d q hq]
    simp only [f1ZAdd, Finset.sum_insert ha]
    rw [ih (fun b hb => hF b (Finset.mem_insert_of_mem hb)) d q hq]

private theorem s1ZProd_finset_sum_right {ι : Type} (s : Finset ι) (m n : ℤ) {U : Set F1PhasePt}
    (hU : IsOpen U) (hUc : f1IsConic U) (P : F1ZSym) (G : ι → F1ZSym)
    (hG : ∀ a ∈ s, f1ZIsAnalytic n U (G a)) :
    f1ZEqOn U (f1ZProd m n P (fun d y p => ∑ a ∈ s, G a d y p))
      (fun d y p => ∑ a ∈ s, f1ZProd m n P (G a) d y p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro d q hq
    have hz : f1ZProd m n P f1ZZero d q.1 q.2 = 0 := by
      have := s1ZProd_smul_right m n hU 0 (P := P) (Q := f1ZZero)
        (fun r => (s1ZIsAnalytic_zero hU hUc n).2.2.2.1 r |>.1) d q hq
      have h0 : f1ZSmul 0 f1ZZero = f1ZZero := by ext a b c; simp [f1ZSmul, f1ZZero]
      rw [h0] at this; simpa [f1ZSmul] using this
    simp only [Finset.sum_empty]; exact hz
  | insert a s ha ih =>
    intro d q hq
    have hsum : (fun d y p => ∑ b ∈ insert a s, G b d y p) =
        f1ZAdd (G a) (fun d y p => ∑ b ∈ s, G b d y p) := by
      ext d' y' p'; exact Finset.sum_insert ha
    have hGa := hG a (Finset.mem_insert_self a s)
    have hGs := s1ZIsAnalytic_finset_sum s hU hUc n G fun b hb => hG b (Finset.mem_insert_of_mem hb)
    rw [hsum, s1ZProd_add_right m n hU (fun r => (hGa.2.2.2.1 r).1) (fun r => (hGs.2.2.2.1 r).1) d q hq]
    simp only [f1ZAdd, Finset.sum_insert ha]
    rw [ih (fun b hb => hG b (Finset.mem_insert_of_mem hb)) d q hq]

private theorem s1ZAdjoint_prod {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZEqOn U (f1ZAdjoint (m + n) (f1ZProd m n P Q))
      (f1ZProd n m (f1ZAdjoint n Q) (f1ZAdjoint m P)) := by
  intro d q hq
  unfold f1ZAdjoint f1ZProd
  have htoPQ : f1ToDrop (m + n) (f1OfDrop (m + n) (f1DropProd (f1ToDrop m P) (f1ToDrop n Q))) =
      f1DropProd (f1ToDrop m P) (f1ToDrop n Q) := by
    ext r y p; unfold f1ToDrop f1OfDrop
    simp only [sub_le_self_iff, Nat.cast_nonneg, ite_true, sub_sub_cancel, Int.toNat_natCast]
  have htoP : f1ToDrop m (f1OfDrop m (f1DropAdjoint (f1ToDrop m P))) = f1DropAdjoint (f1ToDrop m P) := by
    ext r y p; unfold f1ToDrop f1OfDrop
    simp only [sub_le_self_iff, Nat.cast_nonneg, ite_true, sub_sub_cancel, Int.toNat_natCast]
  have htoQ : f1ToDrop n (f1OfDrop n (f1DropAdjoint (f1ToDrop n Q))) = f1DropAdjoint (f1ToDrop n Q) := by
    ext r y p; unfold f1ToDrop f1OfDrop
    simp only [sub_le_self_iff, Nat.cast_nonneg, ite_true, sub_sub_cancel, Int.toNat_natCast]
  rw [htoPQ, htoP, htoQ, add_comm n m]
  unfold f1OfDrop
  split_ifs with hd
  · exact s1DropAdjoint_prod hP.2.1 hP.2.2.1 (fun r => (hP.2.2.2.1 r).1)
      (fun s => (hQ.2.2.2.1 s).1) _ hq
  · rfl

private theorem s1ZAdjoint_add (m : ℤ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {P Q : F1ZSym} (hP : ∀ r, AnalyticOnNhd ℂ (f1Piece (f1ToDrop m P) r) U)
    (hQ : ∀ r, AnalyticOnNhd ℂ (f1Piece (f1ToDrop m Q) r) U) :
    f1ZEqOn U (f1ZAdjoint m (f1ZAdd P Q)) (f1ZAdd (f1ZAdjoint m P) (f1ZAdjoint m Q)) := by
  intro d q hq
  change f1ZAdjoint m (f1ZAdd P Q) d q.1 q.2 = f1ZAdjoint m P d q.1 q.2 + f1ZAdjoint m Q d q.1 q.2
  unfold f1ZAdjoint f1OfDrop
  split_ifs with hd
  · rw [s1DropAdjoint_eq_weylConv, s1DropAdjoint_eq_weylConv, s1DropAdjoint_eq_weylConv,
      s1DropWeylConv_eq_fintype, s1DropWeylConv_eq_fintype, s1DropWeylConv_eq_fintype,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs
    · have hPn := s1NegMom_analyticOnNhd hUc (hP r.1)
      have hQn := s1NegMom_analyticOnNhd hUc (hQ r.1)
      have hpair : f1Piece (s1DropNegMom (f1ToDrop m (f1ZAdd P Q))) r.1 = fun z =>
          ∑ b : Bool, if b then f1Piece (s1DropNegMom (f1ToDrop m P)) r.1 z
            else f1Piece (s1DropNegMom (f1ToDrop m Q)) r.1 z := by
        ext z; simp [f1Piece, s1DropNegMom, f1ToDrop, f1ZAdd]
      rw [hpair, s1IterP_congr _ hU (s1IterY_finset_sum Finset.univ _ hU _ (fun b _ => by
        cases b; exact hQn; exact hPn)) hq,
        s1IterP_finset_sum Finset.univ _ hU _ (fun b _ => s1IterY_analyticOnNhd _ (by
        cases b; exact hQn; exact hPn)) hq]
      simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false]; ring
    · ring
  · ring

private theorem s1ZAdjoint_smul (m : ℤ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    (c : ℂ) {P : F1ZSym} (hP : ∀ r, AnalyticOnNhd ℂ (f1Piece (f1ToDrop m P) r) U) :
    f1ZEqOn U (f1ZAdjoint m (f1ZSmul c P)) (f1ZSmul c (f1ZAdjoint m P)) := by
  intro d q hq
  change f1ZAdjoint m (f1ZSmul c P) d q.1 q.2 = c * f1ZAdjoint m P d q.1 q.2
  unfold f1ZAdjoint f1OfDrop
  split_ifs with hd
  · rw [s1DropAdjoint_eq_weylConv, s1DropAdjoint_eq_weylConv,
      s1DropWeylConv_eq_fintype, s1DropWeylConv_eq_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs
    · have hPn : AnalyticOnNhd ℂ (f1Piece (s1DropNegMom (f1ToDrop m P)) r.1) U :=
        s1NegMom_analyticOnNhd hUc (hP r.1)
      rw [show f1Piece (s1DropNegMom (f1ToDrop m (f1ZSmul c P))) r.1 =
          fun z => c * f1Piece (s1DropNegMom (f1ToDrop m P)) r.1 z from rfl,
        s1IterP_congr _ hU (s1IterY_smul _ c hU hPn) hq,
        s1IterP_smul _ c hU (s1IterY_analyticOnNhd _ hPn) hq]
      ring
    · ring
  · ring


/-! ### Main Theorem Assembly (`S_f_1_local_model_v1_v1`) -/

theorem S_f_1_local_model_v1_v1 : T_f_1_local_model_v1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) Normal symbol product: unitality, associativity, analytic closure
    intro U m n l P Q R hP hQ hR
    refine ⟨fun k q hq => s1DropProd_one_left P k hq,
      fun k q hq => s1DropProd_one_right P k hq,
      fun k q hq => s1DropProd_assoc hP.1 (fun r => (hP.2.2.1 r).1)
        (fun r => (hQ.2.2.1 r).1) (fun r => (hR.2.2.1 r).1) k hq,
      s1DropProd_isAnalytic m n hP hQ⟩
  · -- (1b) Order-bound independence and principal commutator
    intro U m m' n n' P Q hmm' hnn' hP hQ
    exact ⟨s1ZProd_order_indep hP.2.1 hmm' hnn' hP.1 hQ.1,
      s1ZAdjoint_order_indep hP.2.1 hP.2.2.1 hmm' hP.1,
      (s1ZComm_principal m n P Q).1,
      (s1ZComm_principal m n P Q).2⟩
  · -- (2) Formal complex-linear adjoint and Weyl conversion
    intro U m n P Q hP hQ
    refine ⟨s1DropAdjoint_isAnalytic m hP,
      fun k q _ => s1DropAdjoint_one k q,
      fun k q hq => s1DropAdjoint_invol hP.1 hP.2.1 (fun r => (hP.2.2.1 r).1) k hq,
      fun k q hq => s1DropAdjoint_prod hP.1 hP.2.1 (fun r => (hP.2.2.1 r).1)
        (fun r => (hQ.2.2.1 r).1) k hq,
      fun q hq => s1DropAdjoint_principal m hP hq,
      fun k q hq => ?_,
      fun k q hq => ?_,
      fun k q hq => s1Weyl_adjoint_eq_negMom hP.1 hP.2.1 (fun r => (hP.2.2.1 r).1) k hq⟩
    · unfold f1NormalToWeyl f1WeylToNormal
      rw [s1DropWeylConv_comp (-(1 / 2)) (1 / 2) hP.1 (fun r => (hP.2.2.1 r).1) k hq,
        neg_add_cancel, s1DropWeylConv_zero]
    · unfold f1WeylToNormal f1NormalToWeyl
      rw [s1DropWeylConv_comp (1 / 2) (-(1 / 2)) hP.1 (fun r => (hP.2.2.1 r).1) k hq,
        add_neg_cancel, s1DropWeylConv_zero]
  · -- (3a) Skew order-one lift B(H)
    intro U H hU hUc hH hHhom
    exact s1SkewLift_eq_zero_and_neg hU hUc hH hHhom
  · -- (3b) Uniform Gevrey-1 factorial Cauchy bound for B(H)
    intro ι S U K H rY rP M hU hUc hrY hrP hM hH hsub hb
    exact s1SkewLift_uniform_cauchy hU hUc hrY hrP hM hH hsub hb
  · -- (4a) Positive source operator
    intro V F hV hF
    exact s1PosSource_props hV hF
  · -- (4b) General negative source mode
    intro Uarr r a j ha hj
    exact s1NegSourceMode_props Uarr r a j ha hj
  · -- (4c) Negative source example F_{-6} = 24 / ζ
    exact s1NegExample_props
  · -- (4d) Skew commutator σ_1[B(h), B(k)] = t {h, k}
    intro V h k hV hh hk q hq hqV
    have hU : IsOpen {z ∈ f1ConicSector | f1PhaseToContact z ∈ V} := by
      have hsec : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
      have hcont : ContinuousOn f1PhaseToContact f1ConicSector := by
        refine continuousOn_pi.mpr fun j => ?_
        fin_cases j
        · exact ((continuous_apply 0).comp continuous_fst).continuousOn
        · exact ((continuous_apply 1).comp continuous_fst).continuousOn
        · exact ((continuous_apply 1).comp continuous_snd).continuousOn.div
            ((continuous_apply 0).comp continuous_snd).continuousOn (fun z hz => hz)
        · exact ((continuous_apply 2).comp continuous_snd).continuousOn.div
            ((continuous_apply 0).comp continuous_snd).continuousOn (fun z hz => hz)
        · exact ((continuous_apply 2).comp continuous_fst).continuousOn
      exact hcont.isOpen_inter_preimage hsec hV
    have hUc : f1IsConic {z ∈ f1ConicSector | f1PhaseToContact z ∈ V} := by
      intro z hz c hc
      refine ⟨mul_ne_zero hc hz.1, ?_⟩
      have heq : f1PhaseToContact (z.1, c • z.2) = f1PhaseToContact z := by
        ext j; fin_cases j <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]
      rw [heq]; exact hz.2
    have hLiftAna : ∀ {f : P9Pt → ℂ}, AnalyticOnNhd ℂ f V →
        AnalyticOnNhd ℂ (f1HomLift f) {z ∈ f1ConicSector | f1PhaseToContact z ∈ V} := by
      intro f hf z hz
      have hφ : AnalyticAt ℂ f1PhaseToContact z := by
        have hterm : ∀ j : Fin 5, AnalyticAt ℂ (fun w : F1PhasePt => f1PhaseToContact w j) z →
            AnalyticAt ℂ (fun w : F1PhasePt => f1PhaseToContact w j • (Pi.single j (1 : ℂ) : P9Pt)) z :=
          fun j hj => ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ)
            (Pi.single j (1 : ℂ) : P9Pt)).analyticAt _).comp hj
        have hy : ∀ l : Fin 3, AnalyticAt ℂ (fun w : F1PhasePt => w.1 l) z := fun l =>
          ((ContinuousLinearMap.proj (R := ℂ) l).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt z
        have hp : ∀ l : Fin 3, AnalyticAt ℂ (fun w : F1PhasePt => w.2 l) z := fun l =>
          ((ContinuousLinearMap.proj (R := ℂ) l).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt z
        have hsum : AnalyticAt ℂ (fun w : F1PhasePt =>
            f1PhaseToContact w 0 • (Pi.single 0 (1 : ℂ) : P9Pt) +
            (f1PhaseToContact w 1 • (Pi.single 1 (1 : ℂ) : P9Pt) +
            (f1PhaseToContact w 2 • (Pi.single 2 (1 : ℂ) : P9Pt) +
            (f1PhaseToContact w 3 • (Pi.single 3 (1 : ℂ) : P9Pt) +
            f1PhaseToContact w 4 • (Pi.single 4 (1 : ℂ) : P9Pt))))) z :=
          (hterm 0 (hy 0)).add ((hterm 1 (hy 1)).add ((hterm 2 ((hp 1).div (hp 0) hz.1)).add
            ((hterm 3 ((hp 2).div (hp 0) hz.1)).add (hterm 4 (hy 2)))))
        have heq : (fun w : F1PhasePt =>
            f1PhaseToContact w 0 • (Pi.single 0 (1 : ℂ) : P9Pt) +
            (f1PhaseToContact w 1 • (Pi.single 1 (1 : ℂ) : P9Pt) +
            (f1PhaseToContact w 2 • (Pi.single 2 (1 : ℂ) : P9Pt) +
            (f1PhaseToContact w 3 • (Pi.single 3 (1 : ℂ) : P9Pt) +
            f1PhaseToContact w 4 • (Pi.single 4 (1 : ℂ) : P9Pt))))) = f1PhaseToContact := by
          ext w j; fin_cases j <;> simp
        rwa [heq] at hsum
      have hp0 : AnalyticAt ℂ (fun w : F1PhasePt => w.2 0) z :=
        ((ContinuousLinearMap.proj (R := ℂ) 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt z
      exact hp0.mul ((hf _ hz.2).comp hφ)
    have hLiftHom : ∀ (f : P9Pt → ℂ), f1IsHomog 1 {z ∈ f1ConicSector | f1PhaseToContact z ∈ V} (f1HomLift f) := by
      intro f z hz c hc
      have heq : f1PhaseToContact (z.1, c • z.2) = f1PhaseToContact z := by
        ext j; fin_cases j <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]
      unfold f1HomLift; simp only [Pi.smul_apply, smul_eq_mul, heq, zpow_one]; ring
    have hSkH := s1SkewLift_eq_zero_and_neg hU hUc (hLiftAna hh) (hLiftHom h)
    have hSkK := s1SkewLift_eq_zero_and_neg hU hUc (hLiftAna hk) (hLiftHom k)
    have hqmem : q ∈ {z ∈ f1ConicSector | f1PhaseToContact z ∈ V} := ⟨hq, hqV⟩
    have hEqH : Set.EqOn (f1Principal 1 (f1OfDrop 1 (f1SkewLift (f1HomLift h)))) (f1HomLift h)
        {z ∈ f1ConicSector | f1PhaseToContact z ∈ V} := by
      intro z hz; unfold f1Principal f1OfDrop
      simp only [le_refl, ite_true, sub_self, Int.toNat_zero]
      exact hSkH.2.1 z hz
    have hEqK : Set.EqOn (f1Principal 1 (f1OfDrop 1 (f1SkewLift (f1HomLift k)))) (f1HomLift k)
        {z ∈ f1ConicSector | f1PhaseToContact z ∈ V} := by
      intro z hz; unfold f1Principal f1OfDrop
      simp only [le_refl, ite_true, sub_self, Int.toNat_zero]
      exact hSkK.2.1 z hz
    have hcomm := (s1ZComm_principal (U := {z ∈ f1ConicSector | f1PhaseToContact z ∈ V}) 1 1
      (f1OfDrop 1 (f1SkewLift (f1HomLift h))) (f1OfDrop 1 (f1SkewLift (f1HomLift k)))).2 q hqmem
    simp only [show (1 : ℤ) + 1 - 1 = 1 from rfl] at hcomm
    rw [hcomm]
    have hpois_eq : f1Poisson (f1Principal 1 (f1OfDrop 1 (f1SkewLift (f1HomLift h))))
        (f1Principal 1 (f1OfDrop 1 (f1SkewLift (f1HomLift k)))) q =
        f1Poisson (f1HomLift h) (f1HomLift k) q := by
      unfold f1Poisson
      refine Finset.sum_congr rfl fun idx _ => ?_
      simp only [s1DY_eq_fun, s1DP_eq_fun]
      rw [s1DirD_congr (s1DirP idx) hU hEqH hqmem, s1DirD_congr (s1DirY idx) hU hEqK hqmem,
        s1DirD_congr (s1DirY idx) hU hEqH hqmem, s1DirD_congr (s1DirP idx) hU hEqK hqmem]
    rw [hpois_eq]
    exact s1Poisson_homLift hV hh hk hq hqV
  · -- (5) General filtration order-independence, commutator principal symbol, Euler identity, 1* = 1
    exact ⟨fun U hU m m' n n' hm hn P Q hP hQ => s1ZProd_order_indep hU hm hn hP hQ,
      fun U hU hUc m m' hm P hP => s1ZAdjoint_order_indep hU hUc hm hP,
      fun U m n P Q => s1ZComm_principal (U := U) m n P Q,
      fun d U hUc f hf hh q hq => s1Euler_identity d hUc hf hh hq,
      fun k q => s1DropAdjoint_one k q⟩
  · -- (6) `f1ZIsAnalytic` closure laws
    exact ⟨fun U hU hUc m => s1ZIsAnalytic_zero hU hUc m,
      fun U hU hUc => s1ZIsAnalytic_one hU hUc,
      fun U m m' hm P hP => s1ZIsAnalytic_of_le hm hP,
      fun U m P Q hP hQ => s1ZIsAnalytic_add hP hQ,
      fun U m c P hP => s1ZIsAnalytic_smul c hP,
      fun U m P Q hP hQ => s1ZIsAnalytic_sub hP hQ,
      fun α s U hU hUc m F hF => s1ZIsAnalytic_finset_sum s hU hUc m F hF,
      fun U m n P Q hP hQ => s1ZIsAnalytic_prod hP hQ,
      fun U m P hP => s1ZIsAnalytic_adjoint hP,
      fun U m P Q hP hPQ => s1ZIsAnalytic_congr hP hPQ,
      fun U m n P Q hP hQ => s1ZIsAnalytic_comm hP hQ⟩
  · -- (7) `f1ZProd` and `f1ZAdjoint` algebraic laws
    exact ⟨fun U hU m n P P' Q Q' hP hQ => s1ZProd_congr hU m n hP hQ,
      fun U hU hUc m P P' hP => s1ZAdjoint_congr hU hUc m hP,
      fun U m n l P Q R hP hQ hR => s1ZProd_assoc hP hQ hR,
      fun U m P hP => s1ZProd_one_left m hP,
      fun U m P hP => s1ZProd_one_right m hP,
      fun m n U hU P1 P2 Q hP1 hP2 => s1ZProd_add_left m n hU hP1 hP2,
      fun m n U hU P Q1 Q2 hQ1 hQ2 => s1ZProd_add_right m n hU hQ1 hQ2,
      fun m n U hU c P Q hP => s1ZProd_smul_left m n hU c hP,
      fun m n U hU c P Q hQ => s1ZProd_smul_right m n hU c hQ,
      fun ι s m n U hU hUc F Q hF => s1ZProd_finset_sum_left s m n hU hUc F Q hF,
      fun ι s m n U hU hUc P G hG => s1ZProd_finset_sum_right s m n hU hUc P G hG,
      fun U m n P Q hP hQ => s1ZAdjoint_prod hP hQ,
      fun m U hU hUc P Q hP hQ => s1ZAdjoint_add m hU hUc hP hQ,
      fun m U hU hUc c P hP => s1ZAdjoint_smul m hU hUc c hP⟩

end ProjectiveTwistorEinsteinGerms.Cards
