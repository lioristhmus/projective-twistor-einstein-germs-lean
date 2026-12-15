module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_jet_bch_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_2_first_unit_torsor_and_moyal_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_7_fund_unit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_7_jet_equiv_v1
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
# Proof of `T_f_7_jet_equiv_v1` (`S_f_7_jet_equiv_v1_v1`)

Stage-1 proof of the normalized filtered inner equivalence `W_N`, `Ad(W_N)` principal/`𝒰₁`
invariance, and the Leibniz-ODE parameter-jet overlap identity.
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


private theorem s7ParamJet_ZProd (hFU : T_f_7_fund_unit_v1) {a0 : ℂ} {r_a : ℝ} (hr : 0 < r_a) {U : Set F1PhasePt}
    (hU : IsOpen U) (N : ℕ) (m n : ℤ) (F G : ℂ → F1ZSym)
    (hF : f4FamilyIsFormalAnalytic m (Metric.ball a0 r_a) U F)
    (hG : f4FamilyIsFormalAnalytic n (Metric.ball a0 r_a) U G) :
    f1JetEqOn N U (f4ParamJet N a0 (fun a => f1ZProd m n (F a) (G a)))
      (f1JetProd N m n (f4ParamJet N a0 F) (f4ParamJet N a0 G)) :=
  hFU.2.1 a0 r_a U N m n F G hr hU hF hG

private theorem s7ParamJet_ZAdjoint (hFU : T_f_7_fund_unit_v1) {a0 : ℂ} {r_a : ℝ} (hr : 0 < r_a) {U : Set F1PhasePt}
    (hU : IsOpen U) (hUc : f1IsConic U) (N : ℕ) (m : ℤ) (F : ℂ → F1ZSym)
    (hF : f4FamilyIsFormalAnalytic m (Metric.ball a0 r_a) U F) :
    f1JetEqOn N U (f4ParamJet N a0 (fun a => f1ZAdjoint m (F a)))
      (f1JetAdjoint N m (f4ParamJet N a0 F)) :=
  hFU.2.2.1 a0 r_a U N m F hr hU hUc hF

private theorem s7ParamJet_formalAnalytic (hFU : T_f_7_fund_unit_v1) {a0 : ℂ} {r_a : ℝ} (hr : 0 < r_a) {U : Set F1PhasePt}
    (N : ℕ) {m : ℤ} {F : ℂ → F1ZSym}
    (hF : f4FamilyIsFormalAnalytic m (Metric.ball a0 r_a) U F) :
    ∀ k ≤ N, f1ZIsFormalAnalytic m U (f1JetCoeff N k (f4ParamJet N a0 F)) :=
  hFU.2.2.2.1 a0 r_a U N m F hr hF

private theorem s7TaylorCoeff_isAnalytic (hFU : T_f_7_fund_unit_v1) {R_a : ℝ} (hRa : 0 < R_a) {U : Set F1PhasePt}
    {m : ℤ} {B : ℂ → F1ZSym}
    (hB : f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a) U B) (k : ℕ) :
    f1ZIsAnalytic m U (fun d y p => ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => B a d y p) 0) :=
  hFU.2.2.2.2.1 R_a U m B hRa hB k

private theorem s7FundUnit_ad_eq_coeffs (hFU : T_f_7_fund_unit_v1)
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
  obtain ⟨g, hg0, hgsucc, _, hgeq⟩ := hFU.2.2.2.2.2.2 N U m b P hU hUc hb hbskew hP
  have hge : ∀ r : ℕ, g r = s7FundAdCoeff b m P r := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      cases r with
      | zero => rw [s7FundAdCoeff]; exact hg0
      | succ r =>
        rw [hgsucc r, s7FundAdCoeff_succ]
        ext d y p; unfold f1ZSmul
        exact congrArg ((((r + 1 : ℕ) : ℂ))⁻¹ * ·) (Finset.sum_congr rfl fun j hj => by
          have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact congrFun (congrFun (congrFun (congrArg (f1ZComm 1 m (b j)) (ih (r - j) (by omega))) d) y) p)
  have hfun : g = s7FundAdCoeff b m P := funext hge
  rwa [← hfun]

/-! ### Part C: Clause (4) — Normalized Filtered Inner Equivalence `W_N`, Conjugation, Triple Change Law, and Invariance -/

/-- Helper: `f1ZCoordY s` is analytic of order `0` on any open conic set `U`. -/
private theorem s7CoordY_isAnalytic {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) (s : Fin 3) :
    f1ZIsAnalytic 0 U (f1ZCoordY s) := by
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

/-- Helper: `f1ZProd m n f1ZZero Q = 0` and `f1ZProd m n P f1ZZero = 0`. -/
private theorem s7ZProd_zero_left (m n : ℤ) (Q : F1ZSym) (d : ℤ) (q : F1PhasePt) :
    f1ZProd m n f1ZZero Q d q.1 q.2 = 0 := by
  unfold f1ZProd f1OfDrop
  by_cases hd : d ≤ m + n
  · rw [ite_eq_left hd]; unfold f1DropProd f1MultiSum
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
      Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
    dsimp only; have hz : f1Piece (f1ToDrop m f1ZZero) r = fun _ => 0 := rfl
    rw [hz, s7IterP_zero _ isOpen_univ (q.1, q.2) trivial, mul_zero, zero_mul]
  · rw [ite_eq_right hd]

private theorem s7ZProd_zero_right (m n : ℤ) (P : F1ZSym) (d : ℤ) (q : F1PhasePt) :
    f1ZProd m n P f1ZZero d q.1 q.2 = 0 := by
  unfold f1ZProd f1OfDrop
  by_cases hd : d ≤ m + n
  · rw [ite_eq_left hd]; unfold f1DropProd f1MultiSum
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
      Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
    dsimp only; have hz : f1Piece (f1ToDrop n f1ZZero) s = fun _ => 0 := rfl
    rw [hz, s7IterY_zero _ isOpen_univ (q.1, q.2) trivial, mul_zero]
  · rw [ite_eq_right hd]

/-- Helper: `f1JetExp N` respects `f1JetEqOn N U`. -/
private theorem s7JetExp_congr (hBCH : T_f_1_jet_bch_v1) {N : ℕ} {U : Set F1PhasePt} (hU : IsOpen U)
    {A B : F1JetSym N} (hAB : f1JetEqOn N U A B) :
    f1JetEqOn N U (f1JetExp N A) (f1JetExp N B) := by
  have hPow : ∀ j : ℕ, f1JetEqOn N U (f1JetPow N 1 A j) (f1JetPow N 1 B j) := by
    intro j; induction j with
    | zero => intro _ _ _; rfl
    | succ j ih => exact hBCH.1.1 N U hU 1 (j * 1) A B _ _ hAB ih
  intro d q hq
  unfold f1JetExp
  refine Finset.sum_congr rfl fun j _ => ?_; rw [hPow j d q hq]

/-- Core Proposition F.7 Part (4a) engine: if `U_an = exp(X_an)` and `U_old = exp(B_old)` with
skew `X_an, B_old ∈ ε F_1 ⊗ A_N` induce the same classical contact action on `y_0, y_1, y_2`,
then `W = U_an ∘ exp(-B_old)` lies in `1 + F_{-1} ⊗ A_N` and is unitary at order `0`. -/
private theorem s7EquivUnit_neg1 (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1)
    {N : ℕ} {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {U_an X_an B_old : F1JetSym N}
    (hX_A : ∀ r ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N r X_an))
    (hX_id : f1JetInIdeal N U X_an)
    (hX_skew : f1JetEqOn N U (f1JetAdjoint N 1 X_an) (f1JetNeg N X_an))
    (hX_exp : f1JetEqOn N U (f1JetExp N X_an) U_an)
    (hB_A : ∀ r ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N r B_old))
    (hB_id : f1JetInIdeal N U B_old)
    (hB_skew : f1JetEqOn N U (f1JetAdjoint N 1 B_old) (f1JetNeg N B_old))
    (hSame : ∀ s : Fin 3, ∀ q ∈ U,
      let Ys : F1JetSym N := f1JetOfCoeffs N fun k => if k = 0 then f1ZCoordY s else f1ZZero
      f1JetPrincipal N 0 (f1JetAd N (N : ℤ) 0 U_an (f1JetAdjoint N (N : ℤ) U_an) Ys) q =
        f1JetPrincipal N 0
          (f1JetAd N (N : ℤ) 0 (f1JetExp N B_old) (f1JetExp N (f1JetNeg N B_old)) Ys) q) :
    let W : F1JetSym N := f4FiniteEquivUnit N U_an B_old
    (∀ r ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N r W)) ∧
    f1JetIsNormalizedUnit N U W ∧
    f1JetIsUnitary N 0 U W ∧
    f1JetEqOn N U (f1JetProd N 0 (N : ℤ) W (f1JetExp N B_old)) U_an ∧
    f1JetEqOn N U (f1JetProd N (N : ℤ) 0 (f1JetExp N (f1JetNeg N B_old)) (f1JetAdjoint N 0 W))
      (f1JetAdjoint N (N : ℤ) U_an) := by
  intro W
  have h1b := hF1.2.1
  have hF1_2 := hF1.2.2.1
  have h5 := hF1.2.2.2.2.2.2.2.2.2.1
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hZP := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hNegB_A : ∀ r ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N r (f1JetNeg N B_old)) := fun r hr => by
    have hEq : f1JetCoeff N r (f1JetNeg N B_old) = f1ZSmul (-1) (f1JetCoeff N r B_old) := by
      ext e y p; rw [s7JetCoeff_neg]; unfold f1ZSmul; ring
    rw [hEq]; exact hZA.2.2.2.2.1 U 1 (-1) _ (hB_A r hr)
  have hNegB_id : f1JetInIdeal N U (f1JetNeg N B_old) := fun d q hq => by rw [s7JetCoeff_neg, hB_id d q hq, neg_zero]
  have hNegX_A : ∀ r ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N r (f1JetNeg N X_an)) := fun r hr => by
    have hEq : f1JetCoeff N r (f1JetNeg N X_an) = f1ZSmul (-1) (f1JetCoeff N r X_an) := by
      ext e y p; rw [s7JetCoeff_neg]; unfold f1ZSmul; ring
    rw [hEq]; exact hZA.2.2.2.2.1 U 1 (-1) _ (hX_A r hr)
  have hNegX_id : f1JetInIdeal N U (f1JetNeg N X_an) := fun d q hq => by rw [s7JetCoeff_neg, hX_id d q hq, neg_zero]
  have hE_X := hBCH.2.1.2.2.1 N U hU hUc X_an hX_A hX_id
  have hE_nX := hBCH.2.1.2.2.1 N U hU hUc (f1JetNeg N X_an) hNegX_A hNegX_id
  have hE_B := hBCH.2.1.2.2.1 N U hU hUc B_old hB_A hB_id
  have hE_nB := hBCH.2.1.2.2.1 N U hU hUc (f1JetNeg N B_old) hNegB_A hNegB_id
  have hUan_A : ∀ r ≤ N, f1ZIsAnalytic (N : ℤ) U (f1JetCoeff N r U_an) := fun r hr =>
    hZA.2.2.2.2.2.2.2.2.2.1 U (N : ℤ) _ _ (hE_X r hr) ((s7JetEqOn_iff_coeff N U _ _).mp hX_exp r hr)
  -- BCH: `∃ Z ∈ ε F_1 ⊗ A_N` with `exp Z = exp X_an ∘ exp(-B_old) = W`:
  obtain ⟨Z, hZ_A, hZ_id, hZ_exp0⟩ := hBCH.2.2.1.2.1 N U hU hUc X_an (f1JetNeg N B_old) hX_A hX_id hNegB_A hNegB_id
  have hZ_exp : f1JetEqOn N U (f1JetExp N Z) W := fun d q hq => by
    rw [hZ_exp0 d q hq]; exact hBCH.1.1 N U hU (N : ℤ) (N : ℤ) _ U_an _ _ hX_exp (fun _ _ _ => rfl) d q hq
  -- Skew-adjointness `Z^* = -Z`:
  have hNegZ_A : ∀ r ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N r (f1JetNeg N Z)) := fun r hr => by
    have hEq : f1JetCoeff N r (f1JetNeg N Z) = f1ZSmul (-1) (f1JetCoeff N r Z) := by
      ext e y p; rw [s7JetCoeff_neg]; unfold f1ZSmul; ring
    rw [hEq]; exact hZA.2.2.2.2.1 U 1 (-1) _ (hZ_A r hr)
  have hNegZ_id : f1JetInIdeal N U (f1JetNeg N Z) := fun d q hq => by rw [s7JetCoeff_neg, hZ_id d q hq, neg_zero]
  have hE_Z := hBCH.2.1.2.2.1 N U hU hUc Z hZ_A hZ_id
  have hE_nZ := hBCH.2.1.2.2.1 N U hU hUc (f1JetNeg N Z) hNegZ_A hNegZ_id
  have hExpB_adj : f1JetEqOn N U (f1JetAdjoint N (N : ℤ) (f1JetExp N B_old)) (f1JetExp N (f1JetNeg N B_old)) := fun d q hq => by
    rw [hBCH.2.1.2.2.2.2.2 N U hU hUc B_old hB_A hB_id d q hq, s7JetExp_congr hBCH hU hB_skew d q hq]
  have hExpnB_adj : f1JetEqOn N U (f1JetAdjoint N (N : ℤ) (f1JetExp N (f1JetNeg N B_old))) (f1JetExp N B_old) := by
    have hsk : f1JetEqOn N U (f1JetAdjoint N 1 (f1JetNeg N B_old)) B_old := by
      rw [s7JetEqOn_iff_coeff]; intro k hk d q hq
      unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs N k hk]
      have h1 : f1ZEqOn U (f1JetCoeff N k (f1JetNeg N B_old)) (f1ZSmul (-1) (f1JetCoeff N k B_old)) := fun e z _ => by
        rw [s7JetCoeff_neg]; unfold f1ZSmul; ring
      rw [hZP.2.1 U hU hUc 1 _ _ h1 d q hq,
        hZP.2.2.2.2.2.2.2.2.2.2.2.2.2 1 U hU hUc (-1) _ (fun l => ((hB_A k hk).2.2.2.1 l).1) d q hq]
      have h2 := (s7JetEqOn_iff_coeff N U _ _).mp hB_skew k hk d q hq
      unfold f1JetAdjoint at h2; rw [s7JetCoeff_ofCoeffs N k hk, s7JetCoeff_neg] at h2
      unfold f1ZSmul; rw [h2]; ring
    intro d q hq
    rw [hBCH.2.1.2.2.2.2.2 N U hU hUc (f1JetNeg N B_old) hNegB_A hNegB_id d q hq, s7JetExp_congr hBCH hU hsk d q hq]
  have hExpX_adj : f1JetEqOn N U (f1JetAdjoint N (N : ℤ) (f1JetExp N X_an)) (f1JetExp N (f1JetNeg N X_an)) := fun d q hq => by
    rw [hBCH.2.1.2.2.2.2.2 N U hU hUc X_an hX_A hX_id d q hq, s7JetExp_congr hBCH hU hX_skew d q hq]
  have hZ_skew : f1JetEqOn N U (f1JetAdjoint N 1 Z) (f1JetNeg N Z) := by
    have hAdjZ_A := hBCH.1.2.2.2.2.2.2.2.2.1 N 1 U Z hZ_A
    have hAdjZ_id : f1JetInIdeal N U (f1JetAdjoint N 1 Z) := fun d q hq => by
      unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs N 0 (Nat.zero_le N),
        hZP.2.1 U hU hUc 1 _ f1ZZero hZ_id d q hq]
      unfold f1ZAdjoint f1OfDrop f1ZZero
      by_cases hd : d ≤ 1
      · rw [ite_eq_left hd]; unfold f1DropAdjoint f1MultiSum
        refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
        dsimp only; have hz : f1NegMom (f1Piece (f1ToDrop 1 (fun _ _ _ => 0)) r) = fun _ => 0 := rfl
        rw [hz, show f1IterY ![a0, a1, (1 - d).toNat - r - a0 - a1] (fun _ => (0 : ℂ)) = fun _ => 0 from
            funext fun w => s7IterY_zero _ isOpen_univ w trivial,
          s7IterP_zero _ isOpen_univ (q.1, q.2) trivial, mul_zero]
      · rw [ite_eq_right hd]
    -- Show `exp(Z^*) = exp(Z)^* = exp(B_old) ∘ exp(-X_an) = exp(-Z)`:
    have hExpZ_adj_prod : f1JetEqOn N U (f1JetProd N (N : ℤ) (N : ℤ) (f1JetExp N (f1JetAdjoint N 1 Z)) (f1JetExp N Z)) (f1JetOne N) := by
      have h1 : f1JetEqOn N U (f1JetExp N (f1JetAdjoint N 1 Z))
          (f1JetProd N (N : ℤ) (N : ℤ) (f1JetExp N B_old) (f1JetExp N (f1JetNeg N X_an))) := fun d q hq => by
        rw [← hBCH.2.1.2.2.2.2.2 N U hU hUc Z hZ_A hZ_id d q hq]
        have hEqAdj : f1JetEqOn N U (f1JetAdjoint N (N : ℤ) (f1JetExp N Z))
            (f1JetAdjoint N (N : ℤ) (f1JetProd N (N : ℤ) (N : ℤ) (f1JetExp N X_an) (f1JetExp N (f1JetNeg N B_old)))) := by
          rw [s7JetEqOn_iff_coeff]; intro k hk e z hz
          unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs N k hk, s7JetCoeff_ofCoeffs N k hk]
          exact hZP.2.1 U hU hUc (N : ℤ) _ _ ((s7JetEqOn_iff_coeff N U _ _).mp hZ_exp0 k hk) e z hz
        rw [hEqAdj d q hq]
        have hProdA := hBCH.1.2.2.2.2.2.2.2.1 N (N : ℤ) (N : ℤ) U hU hUc _ _ hE_X hE_nB
        have hEqOrd : f1JetEqOn N U
            (f1JetAdjoint N (N : ℤ) (f1JetProd N (N : ℤ) (N : ℤ) (f1JetExp N X_an) (f1JetExp N (f1JetNeg N B_old))))
            (f1JetAdjoint N ((N : ℤ) + (N : ℤ)) (f1JetProd N (N : ℤ) (N : ℤ) (f1JetExp N X_an) (f1JetExp N (f1JetNeg N B_old)))) := by
          rw [s7JetEqOn_iff_coeff]; intro k hk e z hz
          unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs N k hk, s7JetCoeff_ofCoeffs N k hk]
          have hCA : f1ZIsAnalytic (N : ℤ) U (f1JetCoeff N k (f1JetProd N (N : ℤ) (N : ℤ) (f1JetExp N X_an) (f1JetExp N (f1JetNeg N B_old)))) :=
            hZA.2.2.2.2.2.2.2.2.2.1 U (N : ℤ) _ _ (hE_Z k hk) ((s7JetEqOn_iff_coeff N U _ _).mp hZ_exp0 k hk)
          exact ((h1b U (N : ℤ) ((N : ℤ) + (N : ℤ)) 0 0 _ f1ZOne (by omega) le_rfl hCA (hZA.2.1 U hU hUc)).2.1 e z hz).symm
        rw [hEqOrd d q hq, hBCH.1.2.2.2.2.2.2.1 N U hU hUc (N : ℤ) (N : ℤ) _ _ hE_X hE_nB d q hq,
          hBCH.1.1 N U hU (N : ℤ) (N : ℤ) _ _ _ _ hExpnB_adj hExpX_adj d q hq]
      have hP1A : ∀ r ≤ N, f1ZIsAnalytic (N : ℤ) U (f1JetCoeff N r (f1JetProd N (N : ℤ) (N : ℤ) (f1JetExp N B_old) (f1JetExp N (f1JetNeg N X_an)))) :=
        fun r hr => hZA.2.2.2.2.2.2.2.2.2.1 U (N : ℤ) _ _ (hBCH.2.1.2.2.1 N U hU hUc _ hAdjZ_A hAdjZ_id r hr)
          ((s7JetEqOn_iff_coeff N U _ _).mp h1 r hr)
      intro d q hq
      rw [hBCH.1.1 N U hU (N : ℤ) (N : ℤ) _ _ _ _ h1 hZ_exp0 d q hq,
        ← hBCH.1.2.1 N U hU (N : ℤ) ((N : ℤ) + (N : ℤ)) (N : ℤ) ((N : ℤ) + (N : ℤ)) (by omega) (by omega) _ _ hP1A
          (fun r hr => hZA.2.2.2.2.2.2.2.2.2.1 U (N : ℤ) _ _ (hE_Z r hr) ((s7JetEqOn_iff_coeff N U _ _).mp hZ_exp0 r hr)) d q hq,
        hBCH.1.2.2.1 N U hU hUc (N : ℤ) (N : ℤ) ((N : ℤ) + (N : ℤ)) _ _ _ hE_B hE_nX
          (hBCH.1.2.2.2.2.2.2.2.1 N (N : ℤ) (N : ℤ) U hU hUc _ _ hE_X hE_nB) d q hq,
        hBCH.1.1 N U hU (N : ℤ) ((N : ℤ) + ((N : ℤ) + (N : ℤ))) _ _ _ _ (fun _ _ _ => rfl)
          (fun e z hz => (hBCH.1.2.2.1 N U hU hUc (N : ℤ) (N : ℤ) (N : ℤ) _ _ _ hE_nX hE_X hE_nB e z hz).symm) d q hq]
      have hMid : f1JetEqOn N U (f1JetProd N ((N : ℤ) + (N : ℤ)) (N : ℤ) (f1JetProd N (N : ℤ) (N : ℤ) (f1JetExp N (f1JetNeg N X_an)) (f1JetExp N X_an)) (f1JetExp N (f1JetNeg N B_old)))
          (f1JetExp N (f1JetNeg N B_old)) := fun e z hz => by
        rw [hBCH.1.1 N U hU _ _ _ (f1JetOne N) _ _ (hBCH.2.1.2.2.2.2.1 N U hU hUc X_an hX_A hX_id) (fun _ _ _ => rfl) e z hz,
          hBCH.1.2.1 N U hU 0 ((N : ℤ) + (N : ℤ)) (N : ℤ) (N : ℤ) (by omega) le_rfl (f1JetOne N) _
            (hBCH.1.2.2.2.2.2.2.2.2.2.1 N U hU hUc) hE_nB e z hz,
          hBCH.1.2.2.2.1 N U hU hUc (N : ℤ) _ hE_nB e z hz]
      rw [show (N : ℤ) + ((N : ℤ) + (N : ℤ)) = ((N : ℤ) + (N : ℤ)) + (N : ℤ) by ring,
        hBCH.1.1 N U hU (N : ℤ) _ _ _ _ _ (fun _ _ _ => rfl) hMid d q hq,
        hBCH.1.2.1 N U hU (N : ℤ) (N : ℤ) (N : ℤ) _ le_rfl (by omega) _ _ hE_B hE_nB d q hq,
        hBCH.2.1.2.2.2.1 N U hU hUc B_old hB_A hB_id d q hq]
    have hExp_eq : f1JetEqOn N U (f1JetExp N (f1JetAdjoint N 1 Z)) (f1JetExp N (f1JetNeg N Z)) := fun d q hq => by
      have hEA := hBCH.2.1.2.2.1 N U hU hUc _ hAdjZ_A hAdjZ_id
      rw [← hBCH.1.2.2.2.2.1 N U hU hUc (N : ℤ) _ hEA d q hq,
        ← hBCH.1.2.1 N U hU (N : ℤ) (N : ℤ) 0 ((N : ℤ) + (N : ℤ)) le_rfl (by omega) _ (f1JetOne N) hEA
          (hBCH.1.2.2.2.2.2.2.2.2.2.1 N U hU hUc) d q hq,
        hBCH.1.1 N U hU (N : ℤ) ((N : ℤ) + (N : ℤ)) _ _ (f1JetOne N) _ (fun _ _ _ => rfl)
          (fun e z hz => (hBCH.2.1.2.2.2.1 N U hU hUc Z hZ_A hZ_id e z hz).symm) d q hq,
        ← hBCH.1.2.2.1 N U hU hUc (N : ℤ) (N : ℤ) (N : ℤ) _ (f1JetExp N Z) (f1JetExp N (f1JetNeg N Z)) hEA hE_Z hE_nZ d q hq,
        hBCH.1.1 N U hU ((N : ℤ) + (N : ℤ)) (N : ℤ) _ (f1JetOne N) _ _ hExpZ_adj_prod (fun _ _ _ => rfl) d q hq,
        hBCH.1.2.1 N U hU 0 ((N : ℤ) + (N : ℤ)) (N : ℤ) (N : ℤ) (by omega) le_rfl (f1JetOne N) _
          (hBCH.1.2.2.2.2.2.2.2.2.2.1 N U hU hUc) hE_nZ d q hq,
        hBCH.1.2.2.2.1 N U hU hUc (N : ℤ) _ hE_nZ d q hq]
    exact hBCH.2.2.1.2.2 N U hU hUc _ _ hAdjZ_A hAdjZ_id hNegZ_A hNegZ_id hExp_eq
  -- Show `Z ∈ ε F_{-1} ⊗ A_N` by strong induction on `k ≤ N` using `hSame` + `f1JetPoissonStep` + Euler + skewness!
  have hZ_fil_neg1 : ∀ k ≤ N, f1InFiltration (-1) U (f1JetCoeff N k Z) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      cases k with
      | zero => intro d _ q hq; exact hZ_id d q hq
      | succ r =>
        -- First show `f1Principal 1 (f1JetCoeff N (r + 1) Z) = 0` on `U` via `f1DP s = 0` + Euler!
        have hDP0 : ∀ s : Fin 3, ∀ q ∈ U, f1DP s (f1Principal 1 (f1JetCoeff N (r + 1) Z)) q = 0 := by
          intro s q hq
          let Ys : F1JetSym N := f1JetOfCoeffs N fun j => if j = 0 then f1ZCoordY s else f1ZZero
          have hYs_A : ∀ j ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N j Ys) := fun j hj => by
            have hEq : f1JetCoeff N j Ys = if j = 0 then f1ZCoordY s else f1ZZero := by
              ext e y p; unfold Ys; rw [s7JetCoeff_ofCoeffs N j hj]
            rw [hEq]; split_ifs
            · exact s7CoordY_isAnalytic hU hUc s
            · exact hZA.1 U hU hUc 0
          let Y_old : F1JetSym N := f1JetAd N (N : ℤ) 0 (f1JetExp N B_old) (f1JetExp N (f1JetNeg N B_old)) Ys
          have hYold_ad := hBCH.2.2.1.1 N 0 U hU hUc B_old Ys hB_A hB_id hYs_A
          have hYold_A : ∀ j ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N j Y_old) := by
            have hSumA := hBCH.1.2.2.2.2.2.2.2.2.2.2 ℕ (Finset.range (N + 1)) N 0 U hU hUc
              (fun j d y p => ((j.factorial : ℂ))⁻¹ • (fun X => f1JetSub N (f1JetProd N 1 0 B_old X) (f1JetProd N 0 1 X B_old))^[j] Ys d y p)
              (fun j _ a ha => by
                have hEq : f1JetCoeff N a (fun d y p => ((j.factorial : ℂ))⁻¹ • (fun X => f1JetSub N (f1JetProd N 1 0 B_old X) (f1JetProd N 0 1 X B_old))^[j] Ys d y p) =
                    f1ZSmul ((j.factorial : ℂ))⁻¹ (f1JetCoeff N a ((fun X => f1JetSub N (f1JetProd N 1 0 B_old X) (f1JetProd N 0 1 X B_old))^[j] Ys)) := by
                  ext e y p; exact s7JetCoeff_smul N a _ _ e y p
                rw [hEq]; exact hZA.2.2.2.2.1 U 0 _ _ ((hYold_ad.1 j).1 a ha))
            exact fun j hj => hZA.2.2.2.2.2.2.2.2.2.1 U 0 _ _ (hSumA j hj)
              (fun e z hz => ((s7JetEqOn_iff_coeff N U _ _).mp hYold_ad.2 j hj e z hz).symm)
          -- `Y_old_0 = y_s` on `U`:
          have hYold_0 : f1ZEqOn U (f1JetCoeff N 0 Y_old) (f1ZCoordY s) := fun e z hz => by
            rw [(s7JetEqOn_iff_coeff N U _ _).mp hYold_ad.2 0 (Nat.zero_le N) e z hz, s7JetCoeff_finset_sum]
            rw [Finset.sum_eq_single 0]
            · change f1JetCoeff N 0 (f1JetSmul N _ _) e z.1 z.2 = _
              rw [s7JetCoeff_smul]; simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, Function.iterate_zero_apply]
              unfold Ys; rw [s7JetCoeff_ofCoeffs N 0 (Nat.zero_le N), ite_eq_left rfl]
            · intro j _ hj0
              change f1JetCoeff N 0 (f1JetSmul N _ _) e z.1 z.2 = 0
              rw [s7JetCoeff_smul, (hYold_ad.1 j).2.1 0 (Nat.pos_of_ne_zero hj0) (Nat.zero_le N) e z hz]; simp [f1ZZero]
            · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) hnot
          -- `Ad(exp Z)(Y_old) = Ad(U_an)(Ys)` on `U`:
          have hAdZ_eq : f1JetEqOn N U (f1JetAd N (N : ℤ) 0 (f1JetExp N Z) (f1JetExp N (f1JetNeg N Z)) Y_old)
              (f1JetAd N (N : ℤ) 0 U_an (f1JetAdjoint N (N : ℤ) U_an) Ys) := by
            have hW_E : f1JetEqOn N U (f1JetProd N (N : ℤ) (N : ℤ) (f1JetExp N Z) (f1JetExp N B_old)) U_an := fun e z hz => by
              rw [hBCH.1.1 N U hU (N : ℤ) (N : ℤ) _ _ _ _ hZ_exp0 (fun _ _ _ => rfl) e z hz,
                ← hBCH.1.2.1 N U hU (N : ℤ) ((N : ℤ) + (N : ℤ)) (N : ℤ) (N : ℤ) (by omega) le_rfl _ _
                  (fun a ha => hZA.2.2.2.2.2.2.2.2.2.1 U (N : ℤ) _ _ (hE_Z a ha) ((s7JetEqOn_iff_coeff N U _ _).mp hZ_exp0 a ha)) hE_B e z hz,
                hBCH.1.2.2.1 N U hU hUc (N : ℤ) (N : ℤ) (N : ℤ) _ _ _ hE_X hE_nB hE_B e z hz,
                hBCH.1.1 N U hU (N : ℤ) ((N : ℤ) + (N : ℤ)) _ _ _ (f1JetOne N) (fun _ _ _ => rfl)
                  (hBCH.2.1.2.2.2.2.1 N U hU hUc B_old hB_A hB_id) e z hz,
                hBCH.1.2.1 N U hU (N : ℤ) (N : ℤ) 0 ((N : ℤ) + (N : ℤ)) le_rfl (by omega) _ (f1JetOne N) hE_X
                  (hBCH.1.2.2.2.2.2.2.2.2.2.1 N U hU hUc) e z hz,
                hBCH.1.2.2.2.2.1 N U hU hUc (N : ℤ) _ hE_X e z hz, hX_exp e z hz]
            have hW_E_adj : f1JetEqOn N U (f1JetProd N (N : ℤ) (N : ℤ) (f1JetExp N (f1JetNeg N B_old)) (f1JetExp N (f1JetNeg N Z)))
                (f1JetAdjoint N (N : ℤ) U_an) := fun e z hz => by
              have hEq1 : f1JetEqOn N U (f1JetAdjoint N (N : ℤ) U_an) (f1JetAdjoint N (N : ℤ) (f1JetProd N (N : ℤ) (N : ℤ) (f1JetExp N Z) (f1JetExp N B_old))) := by
                rw [s7JetEqOn_iff_coeff]; intro a ha e' z' hz'
                unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs N a ha, s7JetCoeff_ofCoeffs N a ha]
                exact hZP.2.1 U hU hUc (N : ℤ) _ _ (fun e'' z'' hz'' => ((s7JetEqOn_iff_coeff N U _ _).mp hW_E a ha e'' z'' hz'').symm) e' z' hz'
              have hEqOrd : f1JetEqOn N U (f1JetAdjoint N (N : ℤ) (f1JetProd N (N : ℤ) (N : ℤ) (f1JetExp N Z) (f1JetExp N B_old)))
                  (f1JetAdjoint N ((N : ℤ) + (N : ℤ)) (f1JetProd N (N : ℤ) (N : ℤ) (f1JetExp N Z) (f1JetExp N B_old))) := by
                rw [s7JetEqOn_iff_coeff]; intro a ha e' z' hz'
                unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs N a ha, s7JetCoeff_ofCoeffs N a ha]
                have hCA : f1ZIsAnalytic (N : ℤ) U (f1JetCoeff N a (f1JetProd N (N : ℤ) (N : ℤ) (f1JetExp N Z) (f1JetExp N B_old))) :=
                  hZA.2.2.2.2.2.2.2.2.2.1 U (N : ℤ) _ _ (hUan_A a ha) (fun e'' z'' hz'' => ((s7JetEqOn_iff_coeff N U _ _).mp hW_E a ha e'' z'' hz'').symm)
                exact ((h1b U (N : ℤ) ((N : ℤ) + (N : ℤ)) 0 0 _ f1ZOne (by omega) le_rfl hCA (hZA.2.1 U hU hUc)).2.1 e' z' hz').symm
              have hExpZ_adj : f1JetEqOn N U (f1JetAdjoint N (N : ℤ) (f1JetExp N Z)) (f1JetExp N (f1JetNeg N Z)) := fun e' z' hz' => by
                rw [hBCH.2.1.2.2.2.2.2 N U hU hUc Z hZ_A hZ_id e' z' hz', s7JetExp_congr hBCH hU hZ_skew e' z' hz']
              rw [hEq1 e z hz, hEqOrd e z hz, hBCH.1.2.2.2.2.2.2.1 N U hU hUc (N : ℤ) (N : ℤ) _ _ hE_Z hE_B e z hz,
                hBCH.1.1 N U hU (N : ℤ) (N : ℤ) _ _ _ _ hExpB_adj hExpZ_adj e z hz]
            have hEBY_A := hBCH.1.2.2.2.2.2.2.2.1 N (N : ℤ) 0 U hU hUc _ Ys hE_B hYs_A
            have hYold_NA := hBCH.1.2.2.2.2.2.2.2.1 N ((N : ℤ) + 0) (N : ℤ) U hU hUc _ _ hEBY_A hE_nB
            intro e z hz
            unfold f1JetAd
            have hL1 : f1JetEqOn N U (f1JetProd N ((N : ℤ) + 0) (N : ℤ) (f1JetProd N (N : ℤ) 0 (f1JetExp N Z) Y_old) (f1JetExp N (f1JetNeg N Z)))
                (f1JetProd N ((N : ℤ) + ((N : ℤ) + 0 + (N : ℤ))) (N : ℤ)
                  (f1JetProd N (N : ℤ) ((N : ℤ) + 0 + (N : ℤ)) (f1JetExp N Z) Y_old) (f1JetExp N (f1JetNeg N Z))) := fun e' z' hz' => by
              rw [← hBCH.1.2.1 N U hU ((N : ℤ) + 0) ((N : ℤ) + ((N : ℤ) + 0 + (N : ℤ))) (N : ℤ) (N : ℤ) (by omega) le_rfl
                (f1JetProd N (N : ℤ) 0 (f1JetExp N Z) Y_old) _ (hBCH.1.2.2.2.2.2.2.2.1 N (N : ℤ) 0 U hU hUc _ _ hE_Z hYold_A) hE_nZ e' z' hz']
              exact hBCH.1.1 N U hU _ (N : ℤ) _ _ _ _
                (fun e'' z'' hz'' => (hBCH.1.2.1 N U hU (N : ℤ) (N : ℤ) 0 ((N : ℤ) + 0 + (N : ℤ)) le_rfl (by omega) _ Y_old hE_Z hYold_A e'' z'' hz'').symm)
                (fun _ _ _ => rfl) e' z' hz'
            rw [hL1 e z hz,
              hBCH.1.2.2.1 N U hU hUc (N : ℤ) ((N : ℤ) + 0 + (N : ℤ)) (N : ℤ) _ Y_old _ hE_Z hYold_NA hE_nZ e z hz]
            dsimp only [Y_old, f1JetAd]
            rw [hBCH.1.1 N U hU (N : ℤ) ((N : ℤ) + 0 + (N : ℤ) + (N : ℤ)) _ _ _ _ (fun _ _ _ => rfl)
                (fun e' z' hz' => hBCH.1.2.2.1 N U hU hUc ((N : ℤ) + 0) (N : ℤ) (N : ℤ) _ _ _ hEBY_A hE_nB hE_nZ e' z' hz') e z hz,
              show ((N : ℤ) + 0 + (N : ℤ) + (N : ℤ)) = ((N : ℤ) + 0) + ((N : ℤ) + (N : ℤ)) by ring,
              ← hBCH.1.2.2.1 N U hU hUc (N : ℤ) ((N : ℤ) + 0) ((N : ℤ) + (N : ℤ)) _ _ _ hE_Z hEBY_A
                (hBCH.1.2.2.2.2.2.2.2.1 N (N : ℤ) (N : ℤ) U hU hUc _ _ hE_nB hE_nZ) e z hz,
              hBCH.1.1 N U hU ((N : ℤ) + ((N : ℤ) + 0)) ((N : ℤ) + (N : ℤ)) _ _ _ _
                (fun e' z' hz' => (hBCH.1.2.2.1 N U hU hUc (N : ℤ) (N : ℤ) 0 _ _ Ys hE_Z hE_B hYs_A e' z' hz').symm)
                (fun _ _ _ => rfl) e z hz,
              show ((N : ℤ) + ((N : ℤ) + 0)) = ((N : ℤ) + (N : ℤ)) + 0 by ring]
            have hL2 : f1JetEqOn N U (f1JetProd N ((N : ℤ) + (N : ℤ)) 0 (f1JetProd N (N : ℤ) (N : ℤ) (f1JetExp N Z) (f1JetExp N B_old)) Ys)
                (f1JetProd N (N : ℤ) 0 U_an Ys) := fun e' z' hz' => by
              rw [hBCH.1.1 N U hU ((N : ℤ) + (N : ℤ)) 0 _ U_an Ys Ys hW_E (fun _ _ _ => rfl) e' z' hz']
              exact hBCH.1.2.1 N U hU (N : ℤ) ((N : ℤ) + (N : ℤ)) 0 0 (by omega) le_rfl U_an Ys hUan_A hYs_A e' z' hz'
            rw [hBCH.1.1 N U hU (((N : ℤ) + (N : ℤ)) + 0) ((N : ℤ) + (N : ℤ)) _ (f1JetProd N (N : ℤ) 0 U_an Ys) _ (f1JetAdjoint N (N : ℤ) U_an)
                hL2 hW_E_adj e z hz]
            exact hBCH.1.2.1 N U hU ((N : ℤ) + 0) (((N : ℤ) + (N : ℤ)) + 0) (N : ℤ) ((N : ℤ) + (N : ℤ)) (by omega) (by omega)
              _ _ (hBCH.1.2.2.2.2.2.2.2.1 N (N : ℤ) 0 U hU hUc U_an Ys hUan_A hYs_A)
              (hBCH.1.2.2.2.2.2.2.2.2.1 N (N : ℤ) U U_an hUan_A) e z hz
          -- Hence `f1JetPrincipal N 0 (Ad(exp Z)(Y_old)) q = f1JetPrincipal N 0 Y_old q`!
          have hPr_eq : f1JetPrincipal N 0 (f1JetAd N (N : ℤ) 0 (f1JetExp N Z) (f1JetExp N (f1JetNeg N Z)) Y_old) q =
              f1JetPrincipal N 0 Y_old q := by
            unfold f1JetPrincipal; rw [hAdZ_eq 0 q hq]; exact hSame s q hq
          have hAdZ_exp := hBCH.2.2.1.1 N 0 U hU hUc Z Y_old hZ_A hZ_id hYold_A
          have hPr_sum : f1JetPrincipal N 0 (f1JetAd N (N : ℤ) 0 (f1JetExp N Z) (f1JetExp N (f1JetNeg N Z)) Y_old) q =
              ∑ l ∈ Finset.range (N + 1), ((l.factorial : ℂ))⁻¹ •
                ((f1JetPoissonStep N (f1JetPrincipal N 1 Z))^[l] (f1JetPrincipal N 0 Y_old) q) := by
            unfold f1JetPrincipal; rw [hAdZ_exp.2 0 q hq]
            refine Finset.sum_congr rfl fun l _ => ?_
            congr 1; exact (hAdZ_exp.1 l).2.2 q hq
          rw [hPr_sum] at hPr_eq
          -- Vanishing of `(f1JetPoissonStep N H)^[l] f` at coeffs `< l * (r + 1)`:
          let H : F1PhasePt → Amplitude.JetAlgebra N := f1JetPrincipal N 1 Z
          let f : F1PhasePt → Amplitude.JetAlgebra N := f1JetPrincipal N 0 Y_old
          have hH0 : ∀ j < r + 1, ∀ z ∈ U, (Amplitude.coefficientPolynomial N (H z)).coeff j = 0 := fun j hj z hz => by
            exact ih j hj (by omega) 1 (by omega) z hz
          have hStep_vanish : ∀ l : ℕ, 1 ≤ l → ∀ a < l * (r + 1), a ≤ N → ∀ z ∈ U,
              (Amplitude.coefficientPolynomial N ((f1JetPoissonStep N H)^[l] f z)).coeff a = 0 := by
            intro l
            induction l with
            | zero => intro h; omega
            | succ l ihl =>
              intro _ a ha haN z hz
              rw [Function.iterate_succ_apply']
              set g : F1PhasePt → Amplitude.JetAlgebra N := (f1JetPoissonStep N H)^[l] f
              unfold f1JetPoissonStep
              rw [s7CoeffPoly_sum_param N, Polynomial.finsetSum_coeff, Finset.sum_eq_single a]
              · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
                refine Finset.sum_eq_zero fun j hj => ?_
                have hja : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                by_cases hjlt : j < r + 1
                · have hEq0 : Set.EqOn (fun w => (Amplitude.coefficientPolynomial N (H w)).coeff j) (fun _ => 0) U :=
                    fun w hw => hH0 j hjlt w hw
                  unfold f1Poisson
                  refine Finset.sum_eq_zero fun i _ => ?_
                  have hdp : f1DP i (fun w => (Amplitude.coefficientPolynomial N (H w)).coeff j) z = 0 := by
                    unfold f1DP
                    rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) (Filter.eventually_of_mem (hU.mem_nhds hz) hEq0)]
                    simp
                  have hdy : f1DY i (fun w => (Amplitude.coefficientPolynomial N (H w)).coeff j) z = 0 := by
                    unfold f1DY
                    rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) (Filter.eventually_of_mem (hU.mem_nhds hz) hEq0)]
                    simp
                  rw [hdp, hdy]; ring
                · have hl1 : 1 ≤ l := by
                    rcases l with _ | l
                    · simp only [Nat.zero_add, one_mul] at ha; omega
                    · exact Nat.succ_pos l
                  have hmul : (l + 1) * (r + 1) = l * (r + 1) + (r + 1) := Nat.succ_mul l (r + 1)
                  have hEq0 : Set.EqOn (fun w => (Amplitude.coefficientPolynomial N (g w)).coeff (a - j)) (fun _ => 0) U :=
                    fun w hw => ihl hl1 (a - j) (by omega) (by omega) w hw
                  unfold f1Poisson
                  refine Finset.sum_eq_zero fun i _ => ?_
                  have hdp : f1DP i (fun w => (Amplitude.coefficientPolynomial N (g w)).coeff (a - j)) z = 0 := by
                    unfold f1DP
                    rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) (Filter.eventually_of_mem (hU.mem_nhds hz) hEq0)]
                    simp
                  have hdy : f1DY i (fun w => (Amplitude.coefficientPolynomial N (g w)).coeff (a - j)) z = 0 := by
                    unfold f1DY
                    rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) (Filter.eventually_of_mem (hU.mem_nhds hz) hEq0)]
                    simp
                  rw [hdp, hdy]; ring
              · intro b _ hba; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hba)]
              · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le haN)) hnot
          -- Take coeff `r + 1` of `hPr_eq`:
          have hc := congrArg (fun x : Amplitude.JetAlgebra N => (Amplitude.coefficientPolynomial N x).coeff (r + 1)) hPr_eq
          rw [map_sum, Polynomial.finsetSum_coeff] at hc
          have hNpos : 1 ≤ N := by omega
          rw [show N + 1 = (N - 1) + 2 by omega, Finset.sum_range_succ', Finset.sum_range_succ'] at hc
          have hhi : (∑ l ∈ Finset.range (N - 1),
              (Amplitude.coefficientPolynomial N (((((l + 1 + 1 : ℕ).factorial : ℂ))⁻¹ •
                (f1JetPoissonStep N H)^[l + 1 + 1] f q))).coeff (r + 1)) = 0 := by
            refine Finset.sum_eq_zero fun l _ => ?_
            rw [map_smul, Polynomial.coeff_smul, smul_eq_mul,
              hStep_vanish (l + 1 + 1) (by omega) (r + 1) (by nlinarith) hk q hq, mul_zero]
          rw [hhi, zero_add] at hc
          have h0t : (Amplitude.coefficientPolynomial N ((((0 : ℕ).factorial : ℂ))⁻¹ •
              (f1JetPoissonStep N H)^[0] f q)).coeff (r + 1) = (Amplitude.coefficientPolynomial N (f q)).coeff (r + 1) := by
            simp
          rw [h0t] at hc
          have h1eq : (Amplitude.coefficientPolynomial N ((((1 : ℕ).factorial : ℂ))⁻¹ •
              (f1JetPoissonStep N H)^[1] f q)).coeff (r + 1) = 0 := add_right_cancel (hc.trans (zero_add _).symm)
          simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, Function.iterate_one] at h1eq
          unfold f1JetPoissonStep at h1eq
          rw [s7CoeffPoly_sum_param N, Polynomial.finsetSum_coeff, Finset.sum_eq_single (r + 1)] at h1eq
          · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, Finset.sum_eq_single (r + 1)] at h1eq
            · rw [Nat.sub_self] at h1eq
              -- `f1Poisson (H_{r+1}) (f_0) q = f1DP s (f1Principal 1 Z_{r+1}) q`:
              have hEqH : (fun w => (Amplitude.coefficientPolynomial N (H w)).coeff (r + 1)) = f1Principal 1 (f1JetCoeff N (r + 1) Z) := rfl
              have hEqf0 : Set.EqOn (fun w => (Amplitude.coefficientPolynomial N (f w)).coeff 0) (fun w => w.1 s) U := fun w hw => by
                change f1JetCoeff N 0 Y_old 0 w.1 w.2 = w.1 s
                rw [hYold_0 0 w hw]; unfold f1ZCoordY f1OfDrop f1DropQ0; simp
              have hdp_f : ∀ i : Fin 3, f1DP i (fun w => (Amplitude.coefficientPolynomial N (f w)).coeff 0) q = 0 := fun i => by
                unfold f1DP
                rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) (Filter.eventually_of_mem (hU.mem_nhds hq) hEqf0)]
                let L : F1PhasePt →L[ℂ] ℂ := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) s).comp
                  (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
                change fderiv ℂ (fun w => L w) q (0, Pi.single i 1) = 0; rw [L.fderiv]; simp [L]
              have hdy_f : ∀ i : Fin 3, f1DY i (fun w => (Amplitude.coefficientPolynomial N (f w)).coeff 0) q = if i = s then 1 else 0 := fun i => by
                unfold f1DY
                rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) (Filter.eventually_of_mem (hU.mem_nhds hq) hEqf0)]
                let L : F1PhasePt →L[ℂ] ℂ := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) s).comp
                  (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
                change fderiv ℂ (fun w => L w) q (Pi.single i 1, 0) = _; rw [L.fderiv]
                by_cases his : i = s <;> simp [L, his]
              rw [hEqH] at h1eq; unfold f1Poisson at h1eq
              simp only [hdp_f, hdy_f, mul_zero, sub_zero, mul_ite, mul_one] at h1eq
              rw [Finset.sum_ite_eq' Finset.univ s, ite_eq_left (Finset.mem_univ s)] at h1eq
              exact h1eq
            · intro j hj hne
              have hjlt : j < r + 1 := by have := Finset.mem_range.mp hj; omega
              have hEq0 : Set.EqOn (fun w => (Amplitude.coefficientPolynomial N (H w)).coeff j) (fun _ => 0) U :=
                fun w hw => hH0 j hjlt w hw
              unfold f1Poisson; refine Finset.sum_eq_zero fun i _ => ?_
              have hdp : f1DP i (fun w => (Amplitude.coefficientPolynomial N (H w)).coeff j) q = 0 := by
                unfold f1DP
                rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) (Filter.eventually_of_mem (hU.mem_nhds hq) hEq0)]
                simp
              have hdy : f1DY i (fun w => (Amplitude.coefficientPolynomial N (H w)).coeff j) q = 0 := by
                unfold f1DY
                rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) (Filter.eventually_of_mem (hU.mem_nhds hq) hEq0)]
                simp
              rw [hdp, hdy]; ring
            · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self (r + 1))) hnot
          · intro b _ hba; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hba)]
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
        -- Euler (`d = 1`) kills degree `1` piece:
        have hFil0 : f1InFiltration 0 U (f1JetCoeff N (r + 1) Z) := by
          intro d hd q hq
          by_cases hd1 : d = 1
          · subst hd1
            have hPrEq : f1Piece (f1ToDrop 1 (f1JetCoeff N (r + 1) Z)) 0 = f1Principal 1 (f1JetCoeff N (r + 1) Z) := by
              ext w; simp [f1Piece, f1ToDrop, f1Principal]
            have hH1 : f1IsHomog 1 U (f1Piece (f1ToDrop 1 (f1JetCoeff N (r + 1) Z)) 0) := by
              simpa only [Nat.cast_zero, sub_zero] using ((hZ_A (r + 1) hk).2.2.2.1 0).2
            have hEuler := h5.2.2.2.1 1 U hUc (f1Principal 1 (f1JetCoeff N (r + 1) Z))
              (hPrEq ▸ ((hZ_A (r + 1) hk).2.2.2.1 0).1) (hPrEq ▸ hH1) q hq
            simp only [hDP0 _ q hq, mul_zero, Finset.sum_const_zero, Int.cast_one, one_mul] at hEuler
            exact hEuler.symm
          · exact (hZ_A (r + 1) hk).1 d (by omega) q hq
        -- Skewness (`(-1)^0 = 1`) kills degree `0` piece:
        have hZr_A0 : f1ZIsAnalytic 0 U (f1JetCoeff N (r + 1) Z) :=
          s7ZIsAnalytic_of_filtration zero_le_one (hZ_A (r + 1) hk) hFil0
        intro d hd q hq
        by_cases hd0 : d = 0
        · subst hd0
          have hsk1 := (s7JetEqOn_iff_coeff N U _ _).mp hZ_skew (r + 1) hk 0 q hq
          unfold f1JetAdjoint at hsk1; rw [s7JetCoeff_ofCoeffs N (r + 1) hk, s7JetCoeff_neg] at hsk1
          rw [(h1b U 0 1 0 0 (f1JetCoeff N (r + 1) Z) f1ZOne zero_le_one le_rfl hZr_A0 (hZA.2.1 U hU hUc)).2.1 0 q hq] at hsk1
          have hAdj0 : f1ZAdjoint 0 (f1JetCoeff N (r + 1) Z) 0 q.1 q.2 = f1JetCoeff N (r + 1) Z 0 q.1 q.2 := by
            unfold f1ZAdjoint f1OfDrop; rw [ite_eq_left le_rfl, show (0 - 0 : ℤ).toNat = 0 by rfl]
            have h0 := (hF1_2 U 0 0 (f1ToDrop 0 (f1JetCoeff N (r + 1) Z)) (f1ToDrop 0 (f1JetCoeff N (r + 1) Z))
              hZr_A0.2 hZr_A0.2).2.2.2.2.1 q hq
            simpa [f1ToDrop] using h0
          rw [hAdj0] at hsk1
          have h2 : (2 : ℂ) * f1JetCoeff N (r + 1) Z 0 q.1 q.2 = 0 := by linear_combination hsk1
          exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
        · exact hFil0 d (by omega) q hq
  -- Upgrade `Z` to `f1ZIsAnalytic (-1) U`, deduce every `Z^j` (`j ≥ 1`) is `f1ZIsAnalytic (-1) U`, hence `W ∈ 1 + F_{-1} ⊗ A_N`!
  have hZ_A_neg1 : ∀ r ≤ N, f1ZIsAnalytic (-1) U (f1JetCoeff N r Z) := fun r hr =>
    s7ZIsAnalytic_of_filtration (by omega : (-1 : ℤ) ≤ 1) (hZ_A r hr) (hZ_fil_neg1 r hr)
  have hZpow_neg1 : ∀ j : ℕ, 1 ≤ j → ∀ r ≤ N, f1ZIsAnalytic (-1) U (f1JetCoeff N r (f1JetPow N 1 Z j)) := by
    intro j hj
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hj
    clear hj
    rw [Nat.add_comm]
    induction j' with
    | zero =>
      intro r hr
      exact hZA.2.2.2.2.2.2.2.2.2.1 U (-1) _ _ (hZ_A_neg1 r hr)
        (fun e z hz => ((s7JetEqOn_iff_coeff N U _ _).mp (hBCH.1.2.2.2.2.1 N U hU hUc 1 Z hZ_A) r hr e z hz).symm)
    | succ j' ihj =>
      have hEq : f1JetEqOn N U (f1JetPow N 1 Z (j' + 1 + 1)) (f1JetProd N (-1) (-1) Z (f1JetPow N 1 Z (j' + 1))) :=
        hBCH.1.2.1 N U hU (-1) 1 (-1) (((j' + 1 : ℕ) : ℤ) * 1) (by omega) (by omega) Z _ hZ_A_neg1 ihj
      have hPA := hBCH.1.2.2.2.2.2.2.2.1 N (-1) (-1) U hU hUc Z _ hZ_A_neg1 ihj
      intro r hr
      exact hZA.2.2.2.2.2.2.2.2.2.1 U (-1) _ _ (hZA.2.2.1 U (-1 + -1) (-1) (by omega) _ (hPA r hr))
        (fun e z hz => ((s7JetEqOn_iff_coeff N U _ _).mp hEq r hr e z hz).symm)
  -- `W = exp Z` has `f1ZIsAnalytic 0`, `f1JetIsNormalizedUnit`, and `f1JetIsUnitary N 0`:
  have hExpZ_A0 : ∀ r ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N r (f1JetExp N Z)) := by
    refine hBCH.1.2.2.2.2.2.2.2.2.2.2 ℕ (Finset.range (N + 1)) N 0 U hU hUc _ fun j _ r hr => ?_
    have hEq : f1JetCoeff N r (fun d y p => ((j.factorial : ℂ))⁻¹ • f1JetPow N 1 Z j d y p) =
        f1ZSmul ((j.factorial : ℂ))⁻¹ (f1JetCoeff N r (f1JetPow N 1 Z j)) := by ext e y p; exact s7JetCoeff_smul N r _ _ e y p
    rw [hEq]; refine hZA.2.2.2.2.1 U 0 _ _ ?_
    cases j with
    | zero => exact hBCH.1.2.2.2.2.2.2.2.2.2.1 N U hU hUc r hr
    | succ j => exact hZA.2.2.1 U (-1) 0 (by omega) _ (hZpow_neg1 (j + 1) (Nat.succ_pos j) r hr)
  have hW_A0 : ∀ r ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N r W) := fun r hr =>
    hZA.2.2.2.2.2.2.2.2.2.1 U 0 _ _ (hExpZ_A0 r hr) ((s7JetEqOn_iff_coeff N U _ _).mp hZ_exp r hr)
  have hW_norm : f1JetIsNormalizedUnit N U W := by
    refine ⟨fun d hd q hq => ?_, fun q hq => ?_⟩
    · rw [s7JetCoeff_zero_iff]; intro k hk; exact (hW_A0 k hk).1 d hd q hq
    · rw [← hZ_exp 0 q hq]; unfold f1JetExp
      rw [Finset.sum_eq_single 0]
      · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, f1JetPow, f1JetOne, f1JetOfCoeffs]
        rw [Finset.sum_eq_single 0]
        · simp [f1ZOne, f1OfDrop, f1DropOne]
        · intro k _ hk0; simp [hk0, f1ZZero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) hnot
      · intro j _ hj0
        have h0 : f1JetPow N 1 Z j 0 q.1 q.2 = 0 := by
          rw [s7JetCoeff_zero_iff]; intro k hk
          exact (hZpow_neg1 j (Nat.pos_of_ne_zero hj0) k hk).1 0 (by omega) q hq
        rw [h0, smul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) hnot
  have hW_adj_eq : f1JetEqOn N U (f1JetAdjoint N 0 W) (f1JetExp N (f1JetNeg N Z)) := by
    have h1 : f1JetEqOn N U (f1JetAdjoint N 0 W) (f1JetAdjoint N (N : ℤ) (f1JetExp N Z)) := by
      rw [s7JetEqOn_iff_coeff]; intro k hk d q hq
      unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs N k hk, s7JetCoeff_ofCoeffs N k hk]
      rw [← (h1b U 0 (N : ℤ) 0 0 _ f1ZOne (by omega) le_rfl (hW_A0 k hk) (hZA.2.1 U hU hUc)).2.1 d q hq]
      exact hZP.2.1 U hU hUc (N : ℤ) _ _ (fun e z hz => ((s7JetEqOn_iff_coeff N U _ _).mp hZ_exp k hk e z hz).symm) d q hq
    intro d q hq
    rw [h1 d q hq, hBCH.2.1.2.2.2.2.2 N U hU hUc Z hZ_A hZ_id d q hq, s7JetExp_congr hBCH hU hZ_skew d q hq]
  have hW_unit : f1JetIsUnitary N 0 U W := by
    have hWadj_A0 := hBCH.1.2.2.2.2.2.2.2.2.1 N 0 U W hW_A0
    refine ⟨fun d q hq => ?_, fun d q hq => ?_⟩
    · rw [← hBCH.1.2.1 N U hU 0 (N : ℤ) 0 (N : ℤ) (by omega) (by omega) _ W hWadj_A0 hW_A0 d q hq,
        hBCH.1.1 N U hU (N : ℤ) (N : ℤ) _ _ W _ hW_adj_eq (fun e z hz => (hZ_exp e z hz).symm) d q hq,
        hBCH.2.1.2.2.2.2.1 N U hU hUc Z hZ_A hZ_id d q hq]
    · rw [← hBCH.1.2.1 N U hU 0 (N : ℤ) 0 (N : ℤ) (by omega) (by omega) W _ hW_A0 hWadj_A0 d q hq,
        hBCH.1.1 N U hU (N : ℤ) (N : ℤ) W _ _ _ (fun e z hz => (hZ_exp e z hz).symm) hW_adj_eq d q hq,
        hBCH.2.1.2.2.2.1 N U hU hUc Z hZ_A hZ_id d q hq]
  have hW_mul : f1JetEqOn N U (f1JetProd N 0 (N : ℤ) W (f1JetExp N B_old)) U_an := fun d q hq => by
    rw [← hBCH.1.2.1 N U hU 0 (N : ℤ) (N : ℤ) (N : ℤ) (by omega) le_rfl W _ hW_A0 hE_B d q hq,
      hBCH.1.1 N U hU (N : ℤ) (N : ℤ) W _ _ _ (fun e z hz => (hZ_exp e z hz).symm) (fun _ _ _ => rfl) d q hq,
      hBCH.1.1 N U hU (N : ℤ) (N : ℤ) _ _ _ _ hZ_exp0 (fun _ _ _ => rfl) d q hq,
      ← hBCH.1.2.1 N U hU (N : ℤ) ((N : ℤ) + (N : ℤ)) (N : ℤ) (N : ℤ) (by omega) le_rfl _ _
        (fun a ha => hZA.2.2.2.2.2.2.2.2.2.1 U (N : ℤ) _ _ (hE_Z a ha) ((s7JetEqOn_iff_coeff N U _ _).mp hZ_exp0 a ha)) hE_B d q hq,
      hBCH.1.2.2.1 N U hU hUc (N : ℤ) (N : ℤ) (N : ℤ) _ _ _ hE_X hE_nB hE_B d q hq,
      hBCH.1.1 N U hU (N : ℤ) ((N : ℤ) + (N : ℤ)) _ _ _ (f1JetOne N) (fun _ _ _ => rfl)
        (hBCH.2.1.2.2.2.2.1 N U hU hUc B_old hB_A hB_id) d q hq,
      hBCH.1.2.1 N U hU (N : ℤ) (N : ℤ) 0 ((N : ℤ) + (N : ℤ)) le_rfl (by omega) _ (f1JetOne N) hE_X
        (hBCH.1.2.2.2.2.2.2.2.2.2.1 N U hU hUc) d q hq,
      hBCH.1.2.2.2.2.1 N U hU hUc (N : ℤ) _ hE_X d q hq, hX_exp d q hq]
  have hW_mul_adj : f1JetEqOn N U (f1JetProd N (N : ℤ) 0 (f1JetExp N (f1JetNeg N B_old)) (f1JetAdjoint N 0 W))
      (f1JetAdjoint N (N : ℤ) U_an) := fun d q hq => by
    have hWadj_A0 := hBCH.1.2.2.2.2.2.2.2.2.1 N 0 U W hW_A0
    have hEq1 : f1JetEqOn N U (f1JetAdjoint N (N : ℤ) U_an)
        (f1JetAdjoint N (N : ℤ) (f1JetProd N 0 (N : ℤ) W (f1JetExp N B_old))) := by
      rw [s7JetEqOn_iff_coeff]; intro a ha e z hz
      unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs N a ha, s7JetCoeff_ofCoeffs N a ha]
      exact hZP.2.1 U hU hUc (N : ℤ) _ _ (fun e' z' hz' => ((s7JetEqOn_iff_coeff N U _ _).mp hW_mul a ha e' z' hz').symm) e z hz
    have hEq2 := hBCH.1.2.2.2.2.2.2.1 N U hU hUc 0 (N : ℤ) W (f1JetExp N B_old) hW_A0 hE_B d q hq
    rw [zero_add] at hEq2
    rw [hEq1 d q hq, hEq2,
      hBCH.1.1 N U hU (N : ℤ) 0 _ _ _ _ hExpB_adj (fun _ _ _ => rfl) d q hq]
  exact ⟨hW_A0, hW_norm, hW_unit, hW_mul, hW_mul_adj⟩

/-- Any unitary normalized order-0 unit `W ∈ 1 + F_{-1} ⊗ A_N` acts trivially modulo `F_{-2} ⊗ A_N`
on any `Q ∈ F_0 ⊗ A_N`, and trivially on the principal symbol of any `Q ∈ F_m ⊗ A_N`. -/
private theorem s7Ad_normUnit_invariance (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1)
    (hF2 : T_f_2_first_unit_torsor_and_moyal_v1)
    {N : ℕ} {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {W : F1JetSym N}
    (hW_A : ∀ r ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N r W))
    (hW_norm : f1JetIsNormalizedUnit N U W)
    (hW_unit : f1JetIsUnitary N 0 U W) :
    (∀ (m : ℤ) (Q : F1JetSym N), (∀ r ≤ N, f1ZIsAnalytic m U (f1JetCoeff N r Q)) →
      ∀ q ∈ U, f1JetPrincipal N m (f1JetAd N 0 m W (f1JetAdjoint N 0 W) Q) q = f1JetPrincipal N m Q q) ∧
    (∀ (Q : F1JetSym N), (∀ r ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N r Q)) →
      ∀ k ≤ N, f1ModFNeg2 U (f1JetCoeff N k (f1JetAd N 0 0 W (f1JetAdjoint N 0 W) Q)) (f1JetCoeff N k Q)) := by
  have h1b := hF1.2.1
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hZP := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hWadj_A := hBCH.1.2.2.2.2.2.2.2.2.1 N 0 U W hW_A
  -- `W_0` has `W_0 0 = 1`, and for `r ≥ 1`, `W_r ∈ F_{-1}`:
  have hW_0_one : ∀ q ∈ U, f1JetCoeff N 0 W 0 q.1 q.2 = 1 := fun q hq => by
    have h1 := (s7JetCoeff_one_iff N (W 0 q.1 q.2)).mp (hW_norm.2 q hq) 0 (Nat.zero_le N)
    simpa [f1JetCoeff] using h1
  have hW_pos_fil : ∀ r ≤ N, r ≠ 0 → f1InFiltration (-1) U (f1JetCoeff N r W) := fun r hr hr0 d hd q hq => by
    by_cases hd0 : d = 0
    · subst hd0
      have h1 := (s7JetCoeff_one_iff N (W 0 q.1 q.2)).mp (hW_norm.2 q hq) r hr
      simpa [f1JetCoeff, hr0] using h1
    · exact (hW_A r hr).1 d (by omega) q hq
  -- Also `W^*` satisfies `f1JetIsNormalizedUnit N U (f1JetAdjoint N 0 W)`:
  have hWadj_0_one : ∀ q ∈ U, f1JetCoeff N 0 (f1JetAdjoint N 0 W) 0 q.1 q.2 = 1 := fun q hq => by
    unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs N 0 (Nat.zero_le N)]
    unfold f1ZAdjoint f1OfDrop; rw [ite_eq_left le_rfl, show (0 - 0 : ℤ).toNat = 0 by rfl]
    have h0 := (hF1.2.2.1 U 0 0 (f1ToDrop 0 (f1JetCoeff N 0 W)) (f1ToDrop 0 (f1JetCoeff N 0 W))
      (hW_A 0 (Nat.zero_le N)).2 (hW_A 0 (Nat.zero_le N)).2).2.2.2.2.1 q hq
    exact (by simpa [f1ToDrop] using h0 : f1DropAdjoint (f1ToDrop 0 (f1JetCoeff N 0 W)) 0 q.1 q.2 = f1JetCoeff N 0 W 0 q.1 q.2).trans (hW_0_one q hq)
  have hWadj_pos_fil : ∀ r ≤ N, r ≠ 0 → f1InFiltration (-1) U (f1JetCoeff N r (f1JetAdjoint N 0 W)) := fun r hr hr0 d hd q hq => by
    by_cases hd0 : d = 0
    · subst hd0
      unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs N r hr]
      unfold f1ZAdjoint f1OfDrop; rw [ite_eq_left le_rfl, show (0 - 0 : ℤ).toNat = 0 by rfl]
      have h0 := (hF1.2.2.1 U 0 0 (f1ToDrop 0 (f1JetCoeff N r W)) (f1ToDrop 0 (f1JetCoeff N r W))
        (hW_A r hr).2 (hW_A r hr).2).2.2.2.2.1 q hq
      exact (by simpa [f1ToDrop] using h0 : f1DropAdjoint (f1ToDrop 0 (f1JetCoeff N r W)) 0 q.1 q.2 = f1JetCoeff N r W 0 q.1 q.2).trans (hW_pos_fil r hr hr0 0 (by omega) q hq)
    · exact (hWadj_A r hr).1 d (by omega) q hq
  constructor
  · -- Principal symbol invariance at degree `m`:
    intro m Q hQ q hq
    have hPr_eq : ∀ k ≤ N,
        (Amplitude.coefficientPolynomial N (f1JetPrincipal N m (f1JetAd N 0 m W (f1JetAdjoint N 0 W) Q) q)).coeff k =
        (Amplitude.coefficientPolynomial N (f1JetPrincipal N m Q q)).coeff k := by
      intro k hk
      change f1JetCoeff N k (f1JetAd N 0 m W (f1JetAdjoint N 0 W) Q) m q.1 q.2 = f1JetCoeff N k Q m q.1 q.2
      unfold f1JetAd f1JetProd
      rw [s7JetCoeff_ofCoeffs N k hk, Finset.sum_eq_single k]
      · have hcf : f1JetCoeff N k (f1JetOfCoeffs N fun r d y p =>
              ∑ a ∈ Finset.range (r + 1), f1ZProd 0 m (f1JetCoeff N a W) (f1JetCoeff N (r - a) Q) d y p) =
            fun d y p => ∑ a ∈ Finset.range (k + 1), f1ZProd 0 m (f1JetCoeff N a W) (f1JetCoeff N (k - a) Q) d y p := by
          ext e y p; exact s7JetCoeff_ofCoeffs N k hk _ e y p
        rw [Nat.sub_self, hcf]
        -- Degree `m` of `f1ZProd (0 + m) 0 A B = (A m) * (B 0)`:
        have hP_deg : ∀ (a b : ℤ) (X Y : F1ZSym), f1ZProd a b X Y (a + b) q.1 q.2 = X a q.1 q.2 * Y b q.1 q.2 := by
          intro a b X Y; unfold f1ZProd f1OfDrop
          rw [ite_eq_left le_rfl, show (a + b - (a + b)).toNat = 0 by omega]
          simp [f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop]
        have hR : f1ZProd (0 + m) 0 (fun d y p => ∑ a ∈ Finset.range (k + 1),
              f1ZProd 0 m (f1JetCoeff N a W) (f1JetCoeff N (k - a) Q) d y p)
            (f1JetCoeff N 0 (f1JetAdjoint N 0 W)) m q.1 q.2 =
            (∑ a ∈ Finset.range (k + 1), f1ZProd 0 m (f1JetCoeff N a W) (f1JetCoeff N (k - a) Q) m q.1 q.2) *
              f1JetCoeff N 0 (f1JetAdjoint N 0 W) 0 q.1 q.2 := by
          have h := hP_deg (0 + m) 0 (fun d y p => ∑ a ∈ Finset.range (k + 1),
              f1ZProd 0 m (f1JetCoeff N a W) (f1JetCoeff N (k - a) Q) d y p) (f1JetCoeff N 0 (f1JetAdjoint N 0 W))
          simpa only [zero_add, add_zero] using h
        rw [hR, hWadj_0_one q hq, mul_one, Finset.sum_eq_single 0]
        · rw [Nat.sub_zero]
          have h := hP_deg 0 m (f1JetCoeff N 0 W) (f1JetCoeff N k Q)
          simpa only [zero_add, hW_0_one q hq, one_mul] using h
        · intro a ha ha0
          have h := hP_deg 0 m (f1JetCoeff N a W) (f1JetCoeff N (k - a) Q)
          have haN : a ≤ N := by have := Finset.mem_range.mp ha; omega
          simpa only [zero_add, hW_pos_fil a haN ha0 0 (by omega) q hq, zero_mul] using h
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) hnot
      · intro b hb hbk
        have hbN : b ≤ N := by have := Finset.mem_range.mp hb; omega
        have hkb0 : k - b ≠ 0 := by have := Finset.mem_range.mp hb; omega
        have hP_deg : ∀ (a c : ℤ) (X Y : F1ZSym), f1ZProd a c X Y (a + c) q.1 q.2 = X a q.1 q.2 * Y c q.1 q.2 := by
          intro a c X Y; unfold f1ZProd f1OfDrop
          rw [ite_eq_left le_rfl, show (a + c - (a + c)).toNat = 0 by omega]
          simp [f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop]
        have h := hP_deg (0 + m) 0 (f1JetCoeff N b (f1JetOfCoeffs N fun r d y p =>
            ∑ a ∈ Finset.range (r + 1), f1ZProd 0 m (f1JetCoeff N a W) (f1JetCoeff N (r - a) Q) d y p))
          (f1JetCoeff N (k - b) (f1JetAdjoint N 0 W))
        simpa only [zero_add, add_zero, hWadj_pos_fil (k - b) (by omega) hkb0 0 (by omega) q hq, mul_zero] using h
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hnot
    apply sub_eq_zero.mp
    rw [s7JetCoeff_zero_iff]; intro k hk
    rw [map_sub, Polynomial.coeff_sub, hPr_eq k hk, sub_self]
  · -- `𝒰₁` (`f1ModFNeg2`) invariance on `F_0 ⊗ A_N` via `W ∘ Q - Q ∘ W ∈ F_{-2} ⊗ A_N`:
    intro Q hQ k hk
    have hComm_fil : ∀ r ≤ N, f1InFiltration (-2) U
        (f1JetCoeff N r (f1JetSub N (f1JetProd N 0 0 W Q) (f1JetProd N 0 0 Q W))) := by
      intro r hr d hd q hq
      have hsub : f1JetCoeff N r (f1JetSub N (f1JetProd N 0 0 W Q) (f1JetProd N 0 0 Q W)) d q.1 q.2 =
          ∑ a ∈ Finset.range (r + 1), f1ZComm 0 0 (f1JetCoeff N a W) (f1JetCoeff N (r - a) Q) d q.1 q.2 := by
        unfold f1JetSub f1JetCoeff; rw [map_sub, Polynomial.coeff_sub]
        change f1JetCoeff N r (f1JetProd N 0 0 W Q) d q.1 q.2 - f1JetCoeff N r (f1JetProd N 0 0 Q W) d q.1 q.2 = _
        unfold f1JetProd; rw [s7JetCoeff_ofCoeffs N r hr, s7JetCoeff_ofCoeffs N r hr]
        have hrev : (∑ a ∈ Finset.range (r + 1), f1ZProd 0 0 (f1JetCoeff N a Q) (f1JetCoeff N (r - a) W) d q.1 q.2) =
            ∑ a ∈ Finset.range (r + 1), f1ZProd 0 0 (f1JetCoeff N (r - a) Q) (f1JetCoeff N a W) d q.1 q.2 := by
          rw [← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun a ha => ?_
          have har : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          rw [Nat.add_sub_cancel, show r - (r - a) = a by omega]
        rw [hrev, ← Finset.sum_sub_distrib]; rfl
      rw [hsub]; refine Finset.sum_eq_zero fun a ha => ?_
      have har : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      by_cases ha0 : a = 0
      · subst ha0
        -- `W_0 = 1 + S` with `S = W_0 - 1 ∈ F_{-1}`:
        set S : F1ZSym := f1ZSub (f1JetCoeff N 0 W) f1ZOne
        have hW0_sub : f1ZIsAnalytic (-1) U S := by
          have hA0 := hZA.2.2.2.2.2.1 U 0 _ _ (hW_A 0 (Nat.zero_le N)) (hZA.2.1 U hU hUc)
          refine s7ZIsAnalytic_of_filtration (by omega : (-1 : ℤ) ≤ 0) hA0 fun e he z hz => ?_
          by_cases he0 : e = 0
          · subst he0; unfold S f1ZSub; rw [hW_0_one z hz]; simp [f1ZOne, f1OfDrop, f1DropOne]
          · exact hA0.1 e (by omega) z hz
        have hW0_eq : f1JetCoeff N 0 W = f1ZAdd f1ZOne S := by
          ext e y p; unfold S f1ZAdd f1ZSub; ring
        have hComm_eq : f1ZComm 0 0 (f1JetCoeff N 0 W) (f1JetCoeff N (r - 0) Q) d q.1 q.2 =
            f1ZComm (-1) 0 S (f1JetCoeff N r Q) d q.1 q.2 := by
          have hSubA0 := hZA.2.2.1 U (-1) 0 (by omega) _ hW0_sub
          rw [Nat.sub_zero, hW0_eq]; unfold f1ZComm f1ZSub
          rw [hZP.2.2.2.2.2.1 0 0 U hU f1ZOne S _ (fun l => ((hZA.2.1 U hU hUc).2.2.2.1 l).1) (fun l => (hSubA0.2.2.2.1 l).1) d q hq,
            hZP.2.2.2.2.2.2.1 0 0 U hU _ f1ZOne S (fun l => ((hZA.2.1 U hU hUc).2.2.2.1 l).1) (fun l => (hSubA0.2.2.2.1 l).1) d q hq]
          unfold f1ZAdd
          rw [hZP.2.2.2.1 U 0 _ (hQ r hr) d q hq, hZP.2.2.2.2.1 U 0 _ (hQ r hr) d q hq,
            (h1b U (-1) 0 0 0 S (f1JetCoeff N r Q) (by omega) le_rfl hW0_sub (hQ r hr)).1 d q hq,
            (h1b U 0 0 (-1) 0 (f1JetCoeff N r Q) S le_rfl (by omega) (hQ r hr) hW0_sub).1 d q hq]
          ring
        rw [hComm_eq]
        have hC := hZA.2.2.2.2.2.2.2.2.2.2 U (-1) 0 S (f1JetCoeff N r Q) hW0_sub (hQ r hr)
        exact hC.1 d (by omega) q hq
      · have hWa_neg1 : f1ZIsAnalytic (-1) U (f1JetCoeff N a W) :=
          s7ZIsAnalytic_of_filtration (by omega : (-1 : ℤ) ≤ 0) (hW_A a (by omega)) (hW_pos_fil a (by omega) ha0)
        have hComm_eq : f1ZComm 0 0 (f1JetCoeff N a W) (f1JetCoeff N (r - a) Q) d q.1 q.2 =
            f1ZComm (-1) 0 (f1JetCoeff N a W) (f1JetCoeff N (r - a) Q) d q.1 q.2 := by
          unfold f1ZComm f1ZSub
          rw [(h1b U (-1) 0 0 0 _ _ (by omega) le_rfl hWa_neg1 (hQ (r - a) (by omega))).1 d q hq,
            (h1b U 0 0 (-1) 0 _ _ le_rfl (by omega) (hQ (r - a) (by omega)) hWa_neg1).1 d q hq]
        rw [hComm_eq]
        have hC := hZA.2.2.2.2.2.2.2.2.2.2 U (-1) 0 _ _ hWa_neg1 (hQ (r - a) (by omega))
        exact hC.1 d (by omega) q hq
    -- `(Ad(W) Q - Q)_k = ((W ∘ Q - Q ∘ W) ∘ W^*)_k ∈ F_{-2}` by `hF2.1`!
    have hDiff_eq : f1JetEqOn N U (f1JetSub N (f1JetAd N 0 0 W (f1JetAdjoint N 0 W) Q) Q)
        (f1JetProd N 0 0 (f1JetSub N (f1JetProd N 0 0 W Q) (f1JetProd N 0 0 Q W)) (f1JetAdjoint N 0 W)) := by
      have hWQ_A := hBCH.1.2.2.2.2.2.2.2.1 N 0 0 U hU hUc W Q hW_A hQ
      have hQW_A := hBCH.1.2.2.2.2.2.2.2.1 N 0 0 U hU hUc Q W hQ hW_A
      have hQWW : f1JetEqOn N U (f1JetProd N 0 0 (f1JetProd N 0 0 Q W) (f1JetAdjoint N 0 W)) Q := fun d q hq => by
        have hAssoc := hBCH.1.2.2.1 N U hU hUc 0 0 0 Q W (f1JetAdjoint N 0 W) hQ hW_A hWadj_A d q hq
        rw [add_zero] at hAssoc
        rw [hAssoc,
          hBCH.1.1 N U hU 0 0 Q Q _ (f1JetOne N) (fun _ _ _ => rfl) hW_unit.2 d q hq,
          hBCH.1.2.2.2.2.1 N U hU hUc 0 Q hQ d q hq]
      rw [s7JetEqOn_iff_coeff]; intro r hr d q hq
      unfold f1JetSub f1JetCoeff; rw [map_sub, Polynomial.coeff_sub]
      set P1 : F1JetSym N := f1JetProd N 0 0 W Q
      set P2 : F1JetSym N := f1JetProd N 0 0 Q W
      change f1JetCoeff N r (f1JetProd N (0 + 0) 0 P1 (f1JetAdjoint N 0 W)) d q.1 q.2 - f1JetCoeff N r Q d q.1 q.2 =
        f1JetCoeff N r (f1JetProd N 0 0 (f1JetSub N P1 P2) (f1JetAdjoint N 0 W)) d q.1 q.2
      rw [add_zero, ← (s7JetEqOn_iff_coeff N U _ _).mp hQWW r hr d q hq]
      unfold f1JetProd; rw [s7JetCoeff_ofCoeffs N r hr, s7JetCoeff_ofCoeffs N r hr, s7JetCoeff_ofCoeffs N r hr,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have har : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hSubEq : f1JetCoeff N a (f1JetSub N P1 P2) =
          f1ZAdd (f1JetCoeff N a P1) (f1ZSmul (-1) (f1JetCoeff N a P2)) := by
        ext e y p; unfold f1JetSub f1JetCoeff f1ZAdd f1ZSmul; rw [map_sub, Polynomial.coeff_sub]; ring
      rw [hSubEq, hZP.2.2.2.2.2.1 0 0 U hU _ _ _ (fun l => ((hWQ_A a (by omega)).2.2.2.1 l).1)
          (fun l => ((hZA.2.2.2.2.1 U 0 (-1) _ (hQW_A a (by omega))).2.2.2.1 l).1) d q hq]
      unfold f1ZAdd
      rw [hZP.2.2.2.2.2.2.2.1 0 0 U hU (-1) _ _ (fun l => ((hQW_A a (by omega)).2.2.2.1 l).1) d q hq]
      unfold f1ZSmul; ring
    have hDiff_fil : ∀ d : ℤ, -2 < d → ∀ q ∈ U,
        f1JetCoeff N k (f1JetSub N (f1JetAd N 0 0 W (f1JetAdjoint N 0 W) Q) Q) d q.1 q.2 = 0 := by
      intro d hd q hq
      rw [(s7JetEqOn_iff_coeff N U _ _).mp hDiff_eq k hk d q hq]
      unfold f1JetProd; rw [s7JetCoeff_ofCoeffs N k hk]
      refine Finset.sum_eq_zero fun a ha => ?_
      have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      exact (hF2.1 U _ _ hU hUc (hWadj_A (k - a) (by omega)).1 (hComm_fil a (by omega))).2 d hd q hq
    refine ⟨fun q hq => sub_eq_zero.mp ?_, fun q hq => sub_eq_zero.mp ?_⟩
    · simpa [f1JetSub, f1JetCoeff, map_sub, Polynomial.coeff_sub] using hDiff_fil 0 (by omega) q hq
    · simpa [f1JetSub, f1JetCoeff, map_sub, Polynomial.coeff_sub] using hDiff_fil (-1) (by omega) q hq


/-- Left and right unitality of `f1ZProd` on arbitrary symbols in filtration `m` (no Gevrey bound needed). -/
private theorem s7ZProd_one_left_formal {U : Set F1PhasePt} (hU : IsOpen U) {m : ℤ} {Q : F1ZSym}
    (hQ : f1InFiltration m U Q) : f1ZEqOn U (f1ZProd 0 m f1ZOne Q) Q := by
  intro d q hq
  unfold f1ZProd f1OfDrop
  by_cases hdm : d ≤ 0 + m
  · rw [ite_eq_left hdm]
    set r := (0 + m - d).toNat
    unfold f1DropProd
    rw [Finset.sum_eq_single 0]
    · rw [Nat.sub_zero, Finset.sum_eq_single r]
      · rw [Nat.sub_zero, Nat.sub_self]; simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
        congr 1; omega
      · intro b hb hbr
        have hblt : b < r := by have := Finset.mem_range.mp hb; omega
        unfold f1MultiSum
        refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
        have ha0' := Finset.mem_range.mp ha0; have ha1' := Finset.mem_range.mp ha1
        set α : Fin 3 → ℕ := ![a0, a1, r - 0 - b - a0 - a1]
        have hpos : 1 ≤ α 0 + α 1 + α 2 := by simp [α]; omega
        have hP0 : f1IterP α (f1Piece (f1ToDrop 0 f1ZOne) 0) q = 0 := by
          have hEq1 : Set.EqOn (f1Piece (f1ToDrop 0 f1ZOne) 0) (fun _ => (1 : ℂ)) U := fun _ _ => by
            simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
          rw [s7IterP_congr α hU hEq1 hq]
          unfold f1IterP; simp only [s7DP_eq]
          by_cases h0 : 0 < α 0
          · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α 0 ≠ 0)
            have hc : (s7DirD (s7DirP 0))^[α 0] (fun _ => (1 : ℂ)) = fun _ => 0 := by
              ext w; rw [hk, Function.iterate_succ_apply]
              have h1 : s7DirD (s7DirP 0) (fun _ => (1 : ℂ)) = fun _ => 0 := funext fun u => s7DirD_const _ 1 u
              rw [h1]; exact s7DirD_iter_zero _ k isOpen_univ w trivial
            rw [hc]
            have h2 : (s7DirD (s7DirP 1))^[α 1] (fun _ => (0 : ℂ)) = fun _ => 0 :=
              funext fun u => s7DirD_iter_zero _ _ isOpen_univ u trivial
            rw [h2]; exact s7DirD_iter_zero _ _ isOpen_univ q trivial
          · rw [show α 0 = 0 by omega, Function.iterate_zero_apply]
            by_cases h1 : 0 < α 1
            · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α 1 ≠ 0)
              have hc : (s7DirD (s7DirP 1))^[α 1] (fun _ => (1 : ℂ)) = fun _ => 0 := by
                ext w; rw [hk, Function.iterate_succ_apply]
                have h1' : s7DirD (s7DirP 1) (fun _ => (1 : ℂ)) = fun _ => 0 := funext fun u => s7DirD_const _ 1 u
                rw [h1']; exact s7DirD_iter_zero _ k isOpen_univ w trivial
              rw [hc]; exact s7DirD_iter_zero _ _ isOpen_univ q trivial
            · rw [show α 1 = 0 by omega, Function.iterate_zero_apply]
              obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α 2 ≠ 0)
              rw [hk, Function.iterate_succ_apply]
              have h2' : s7DirD (s7DirP 2) (fun _ => (1 : ℂ)) = fun _ => 0 := funext fun u => s7DirD_const _ 1 u
              rw [h2']; exact s7DirD_iter_zero _ k isOpen_univ q trivial
        dsimp only; rw [show (q.1, q.2) = q from rfl, hP0, mul_zero, zero_mul]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) hnot
    · intro a _ ha0
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
      have hEq0 : Set.EqOn (f1Piece (f1ToDrop 0 f1ZOne) a) (fun _ => 0) U := fun _ _ => by
        unfold f1Piece f1ToDrop f1ZOne f1OfDrop f1DropOne
        rw [ite_eq_left (by omega : 0 - (a : ℤ) ≤ 0), ite_eq_right (by omega)]
      dsimp only
      rw [show (q.1, q.2) = q from rfl, s7IterP_congr _ hU hEq0 hq, s7IterP_zero _ hU q hq, mul_zero, zero_mul]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos r)) hnot
  · rw [ite_eq_right hdm]; exact (hQ d (by omega) q hq).symm

private theorem s7ZProd_one_right_formal {U : Set F1PhasePt} (hU : IsOpen U) {m : ℤ} {P : F1ZSym}
    (hP : f1InFiltration m U P) : f1ZEqOn U (f1ZProd m 0 P f1ZOne) P := by
  intro d q hq
  unfold f1ZProd f1OfDrop
  by_cases hdm : d ≤ m + 0
  · rw [ite_eq_left hdm]
    set r := (m + 0 - d).toNat
    unfold f1DropProd
    rw [Finset.sum_eq_single r]
    · rw [Nat.sub_self, show r + 1 - r = 1 by omega, Finset.sum_range_one, Nat.sub_zero]
      simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
      congr 1; omega
    · intro a ha har
      have halt : a < r := by have := Finset.mem_range.mp ha; omega
      refine Finset.sum_eq_zero fun b hb => ?_
      by_cases hb0 : b = 0
      · subst hb0
        unfold f1MultiSum
        refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
        have ha0' := Finset.mem_range.mp ha0; have ha1' := Finset.mem_range.mp ha1
        set α : Fin 3 → ℕ := ![a0, a1, r - a - 0 - a0 - a1]
        have hpos : 1 ≤ α 0 + α 1 + α 2 := by simp [α]; omega
        have hY0 : f1IterY α (f1Piece (f1ToDrop 0 f1ZOne) 0) q = 0 := by
          have hEq1 : Set.EqOn (f1Piece (f1ToDrop 0 f1ZOne) 0) (fun _ => (1 : ℂ)) U := fun _ _ => by
            simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
          rw [s7IterY_congr α hU hEq1 hq]
          unfold f1IterY; simp only [s7DY_eq]
          by_cases h0 : 0 < α 0
          · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α 0 ≠ 0)
            have hc : (s7DirD (s7DirY 0))^[α 0] (fun _ => (1 : ℂ)) = fun _ => 0 := by
              ext w; rw [hk, Function.iterate_succ_apply]
              have h1 : s7DirD (s7DirY 0) (fun _ => (1 : ℂ)) = fun _ => 0 := funext fun u => s7DirD_const _ 1 u
              rw [h1]; exact s7DirD_iter_zero _ k isOpen_univ w trivial
            rw [hc]
            have h2 : (s7DirD (s7DirY 1))^[α 1] (fun _ => (0 : ℂ)) = fun _ => 0 :=
              funext fun u => s7DirD_iter_zero _ _ isOpen_univ u trivial
            rw [h2]; exact s7DirD_iter_zero _ _ isOpen_univ q trivial
          · rw [show α 0 = 0 by omega, Function.iterate_zero_apply]
            by_cases h1 : 0 < α 1
            · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α 1 ≠ 0)
              have hc : (s7DirD (s7DirY 1))^[α 1] (fun _ => (1 : ℂ)) = fun _ => 0 := by
                ext w; rw [hk, Function.iterate_succ_apply]
                have h1' : s7DirD (s7DirY 1) (fun _ => (1 : ℂ)) = fun _ => 0 := funext fun u => s7DirD_const _ 1 u
                rw [h1']; exact s7DirD_iter_zero _ k isOpen_univ w trivial
              rw [hc]; exact s7DirD_iter_zero _ _ isOpen_univ q trivial
            · rw [show α 1 = 0 by omega, Function.iterate_zero_apply]
              obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α 2 ≠ 0)
              rw [hk, Function.iterate_succ_apply]
              have h2' : s7DirD (s7DirY 2) (fun _ => (1 : ℂ)) = fun _ => 0 := funext fun u => s7DirD_const _ 1 u
              rw [h2']; exact s7DirD_iter_zero _ k isOpen_univ q trivial
        dsimp only; rw [show (q.1, q.2) = q from rfl, hY0, mul_zero]
      · unfold f1MultiSum
        refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
        have hEq0 : Set.EqOn (f1Piece (f1ToDrop 0 f1ZOne) b) (fun _ => 0) U := fun _ _ => by
          unfold f1Piece f1ToDrop f1ZOne f1OfDrop f1DropOne
          rw [ite_eq_left (by omega : 0 - (b : ℤ) ≤ 0), ite_eq_right (by omega)]
        dsimp only; rw [show (q.1, q.2) = q from rfl, s7IterY_congr _ hU hEq0 hq, s7IterY_zero _ hU q hq, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) hnot
  · rw [ite_eq_right hdm]; exact (hP d (by omega) q hq).symm

private theorem s7FundAdCoeff_congr (hF1 : T_f_1_local_model_v1) {U : Set F1PhasePt} (hU : IsOpen U)
    {b : ℕ → F1ZSym} {m : ℤ} {X Y : F1ZSym} (hXY : f1ZEqOn U X Y) :
    ∀ s : ℕ, f1ZEqOn U (s7FundAdCoeff b m X s) (s7FundAdCoeff b m Y s) := by
  have hZP := hF1.2.2.2.2.2.2.2.2.2.2.2
  intro s
  induction s using Nat.strong_induction_on with
  | h s ihs =>
    cases s with
    | zero => intro d q hq; unfold s7FundAdCoeff; exact hXY d q hq
    | succ s =>
      intro d q hq; unfold s7FundAdCoeff f1ZSmul; dsimp only
      refine congrArg (fun x => (((s + 1 : ℕ) : ℂ))⁻¹ * x) (Finset.sum_congr rfl fun j hj => ?_)
      have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      unfold f1ZComm f1ZSub
      rw [hZP.1 U hU 1 m (b j) (b j) _ _ (fun _ _ _ => rfl) (ihs (s - j) (by omega)) d q hq,
        hZP.1 U hU m 1 _ _ (b j) (b j) (ihs (s - j) (by omega)) (fun _ _ _ => rfl) d q hq]

private theorem s7FundAdCoeff_smul (hF1 : T_f_1_local_model_v1) {U : Set F1PhasePt}
    (hU : IsOpen U) (hUc : f1IsConic U) {b : ℕ → F1ZSym} (hb : ∀ k, f1ZIsAnalytic 1 U (b k))
    {m : ℤ} (c : ℂ) {X : F1ZSym} (hX : f1ZIsAnalytic m U X) :
    ∀ s : ℕ, f1ZEqOn U (s7FundAdCoeff b m (f1ZSmul c X) s) (f1ZSmul c (s7FundAdCoeff b m X s)) := by
  have hZP := hF1.2.2.2.2.2.2.2.2.2.2.2
  intro s
  induction s using Nat.strong_induction_on with
  | h s ihs =>
    cases s with
    | zero => intro d q _; unfold s7FundAdCoeff; rfl
    | succ s =>
      intro d q hq; unfold s7FundAdCoeff
      change (((s + 1 : ℕ) : ℂ))⁻¹ * (∑ j ∈ Finset.range (s + 1),
          f1ZComm 1 m (b j) (s7FundAdCoeff b m (f1ZSmul c X) (s - j)) d q.1 q.2) =
        c * ((((s + 1 : ℕ) : ℂ))⁻¹ * ∑ j ∈ Finset.range (s + 1),
          f1ZComm 1 m (b j) (s7FundAdCoeff b m X (s - j)) d q.1 q.2)
      rw [mul_left_comm]; congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hX_s := s7FundAdCoeff_analytic hF1 hU hUc hb hX (s - j)
      have hc_eq := ihs (s - j) (by omega)
      unfold f1ZComm f1ZSub
      rw [hZP.1 U hU 1 m (b j) (b j) _ _ (fun _ _ _ => rfl) hc_eq d q hq,
        hZP.1 U hU m 1 _ _ (b j) (b j) hc_eq (fun _ _ _ => rfl) d q hq,
        hZP.2.2.2.2.2.2.2.2.1 1 m U hU c (b j) _ (fun l => (hX_s.2.2.2.1 l).1) d q hq,
        hZP.2.2.2.2.2.2.2.1 m 1 U hU c _ (b j) (fun l => (hX_s.2.2.2.1 l).1) d q hq]
      unfold f1ZSmul; ring

private theorem s7Family_deriv {R_a : ℝ} {m : ℤ} {D_src : Set F1PhasePt} {Q : ℂ → F1ZSym}
    (hDsrc : IsOpen D_src) (hQ : f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a) D_src Q) :
    f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a) D_src (fun a e y p => deriv (fun τ => Q τ e y p) a) := by
  let Q' : ℂ → F1ZSym := fun a e y p => deriv (fun τ => Q τ e y p) a
  have hQ'_fa : f4FamilyIsFormalAnalytic m (Metric.ball (0 : ℂ) R_a) D_src Q' := by
    refine ⟨Metric.isOpen_ball, hDsrc, hQ.1.2.2.1, fun a ha e he q hq => ?_, fun l => ⟨?_, fun a ha => ?_⟩⟩
    · have hev : (fun τ => Q τ e q.1 q.2) =ᶠ[𝓝 a] fun _ => 0 :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ha) fun τ hτ => hQ.1.2.2.2.1 τ hτ e he q hq
      unfold Q'; rw [hev.deriv_eq]; simp
    · exact s7JointDeriv_analyticOnNhd Metric.isOpen_ball hDsrc (hQ.1.2.2.2.2 l).1
    · intro q hq lam hlam
      have heq : (fun τ => Q τ (m - (l : ℤ)) q.1 (lam • q.2)) =ᶠ[𝓝 a]
          fun τ => lam ^ (m - (l : ℤ)) * Q τ (m - (l : ℤ)) q.1 q.2 :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ha) fun τ hτ =>
          (hQ.1.2.2.2.2 l).2 τ hτ q hq lam hlam
      unfold Q' f1ZPiece; dsimp only; rw [heq.deriv_eq]; exact deriv_const_mul_field _
  refine ⟨hQ'_fa, fun S K hS hSsub hK hKsub => ?_⟩
  by_cases hSne : S.Nonempty
  · obtain ⟨s0, hs0S, hs0max⟩ := hS.exists_isMaxOn hSne continuous_norm.continuousOn
    have hs0lt : ‖s0‖ < R_a := by simpa [Metric.mem_ball, dist_zero_right] using hSsub hs0S
    let ρ : ℝ := (R_a - ‖s0‖) / 2
    have hρ : 0 < ρ := by dsimp only [ρ]; linarith
    let S' : Set ℂ := Metric.closedBall (0 : ℂ) (‖s0‖ + ρ)
    have hS'comp : IsCompact S' := isCompact_closedBall _ _
    have hS'sub : S' ⊆ Metric.ball (0 : ℂ) R_a := by
      intro z hz
      have hzn : ‖z‖ ≤ ‖s0‖ + ρ := by simpa [S', Metric.mem_closedBall, dist_zero_right] using hz
      rw [Metric.mem_ball, dist_zero_right]; dsimp only [ρ] at hzn ⊢; linarith
    obtain ⟨M, A, hM, hA, hGev⟩ := hQ.2 S' K hS'comp hS'sub hK hKsub
    refine ⟨M / ρ, A, by positivity, hA, fun a ha => ⟨by positivity, hA, fun r q hq => ?_⟩⟩
    have hball : Metric.closedBall a ρ ⊆ S' := by
      intro z hz
      have hza : ‖z - a‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have ha_le : ‖a‖ ≤ ‖s0‖ := hs0max ha
      have hz_le : ‖z‖ ≤ ‖s0‖ + ρ := by
        calc ‖z‖ = ‖(z - a) + a‖ := by ring_nf
          _ ≤ ‖z - a‖ + ‖a‖ := norm_add_le _ _
          _ ≤ ρ + ‖s0‖ := add_le_add hza ha_le
          _ = ‖s0‖ + ρ := add_comm _ _
      simpa [S', Metric.mem_closedBall, dist_zero_right] using hz_le
    let f : ℂ → ℂ := fun τ => Q τ (m - (r : ℤ)) q.1 q.2
    have hdiff : DifferentiableOn ℂ f (Metric.closedBall a ρ) := by
      intro z hz
      have hana : AnalyticAt ℂ f z :=
        ((hQ.1.2.2.2.2 r).1 (z, q) ⟨hS'sub (hball hz), hKsub hq⟩).comp
          (f := fun τ : ℂ => (τ, q)) (analyticAt_id.prod analyticAt_const)
      exact hana.differentiableAt.differentiableWithinAt
    have hd : DiffContOnCl ℂ f (Metric.ball a ρ) := hdiff.diffContOnCl_ball subset_rfl
    have hb : ∀ z ∈ Metric.sphere a ρ, ‖f z‖ ≤ M * A ^ r * (r.factorial : ℝ) := fun z hz =>
      (hGev z (hball (Metric.sphere_subset_closedBall hz))).2.2 r q hq
    have hbd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1 hρ hd hb
    simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_mul, pow_one] at hbd
    change ‖deriv f a‖ ≤ M / ρ * A ^ r * (r.factorial : ℝ)
    calc ‖deriv f a‖ ≤ M * A ^ r * (r.factorial : ℝ) / ρ := hbd
      _ = M / ρ * A ^ r * (r.factorial : ℝ) := by ring
  · refine ⟨0, 1, le_rfl, one_pos, fun a ha => absurd ⟨a, ha⟩ hSne⟩

/-- Leibniz-rule jet identity for an `a`-dependent analytic family `Q(a)` transported by `φ_an`:
`f4ParamJet N 0 (fun a => φ_an a m (Q a)) = Ad(U_an)(f1JetExtend N φ0 (f4ParamJet N 0 Q))`. -/
private theorem s7ParamJet_leibniz_overlap (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1) (hFU : T_f_7_fund_unit_v1)
    {N : ℕ} {R_a : ℝ} (hRa : 0 < R_a)
    {D_src D_tgt : Set F1PhasePt} (hDsrc : IsOpen D_src) (hDtgt : IsOpen D_tgt) (hDctgt : f1IsConic D_tgt)
    {φ0 : F1ZSym → F1ZSym} {E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hφ0 : f1IsLocalOpMap D_src D_tgt φ0 E0)
    {B : ℂ → F1ZSym}
    (hB : f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_a) D_tgt B)
    (hBskew : ∀ a ∈ Metric.ball (0 : ℂ) R_a, f1ZEqOn D_tgt (f1ZAdjoint 1 (B a)) (f1ZSmul (-1) (B a)))
    {φ_an : ℂ → ℤ → F1ZSym → F1ZSym} {m : ℤ}
    (hLeib : ∀ Q : ℂ → F1ZSym,
      f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a) D_src Q →
      f4FamilyIsFormalAnalytic m (Metric.ball (0 : ℂ) R_a) D_tgt (fun a => φ_an a m (Q a)) ∧
      f1ZEqOn D_tgt (φ_an 0 m (Q 0)) (φ0 (Q 0)) ∧
      (∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ d : ℤ, d ≤ m → ∀ q ∈ D_tgt,
        HasDerivAt (fun τ => φ_an τ m (Q τ) d q.1 q.2)
          (f1ZComm 1 m (B a) (φ_an a m (Q a)) d q.1 q.2 +
            φ_an a m (fun e y p => deriv (fun τ => Q τ e y p) a) d q.1 q.2) a))
    {Q : ℂ → F1ZSym}
    (hQ_FA : f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a) D_src Q) :
    let b : ℕ → F1ZSym := fun k d y p =>
      ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => B a d y p) 0
    let U1 : F1JetSym N := f4FiniteFundUnit N b
    f1JetEqOn N D_tgt (f4ParamJet N 0 (fun a => φ_an a m (Q a)))
      (f1JetAd N (N : ℤ) m U1 (f1JetAdjoint N (N : ℤ) U1)
        (f1JetExtend N φ0 (f4ParamJet N 0 Q))) := by
  intro b U1
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hZP := hF1.2.2.2.2.2.2.2.2.2.2.2
  have ha0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R_a := Metric.mem_ball_self hRa
  have hb_A : ∀ k : ℕ, f1ZIsAnalytic 1 D_tgt (b k) :=
    fun k => s7TaylorCoeff_isAnalytic hFU hRa hB k
  have hb_skew : ∀ k : ℕ, f1ZEqOn D_tgt (f1ZAdjoint 1 (b k)) (f1ZSmul (-1) (b k)) := by
    intro k d q hq
    have hEq := (s7JetEqOn_iff_coeff k D_tgt _ _).mp
      (fun d' q' hq' => (s7ParamJet_ZAdjoint hFU hRa hDtgt hDctgt k 1 B hB.1 d' q' hq').symm.trans
        (s7ParamJet_congr hRa k (fun a ha => hBskew a ha) d' q' hq')) k le_rfl d q hq
    have hbk : f1JetCoeff k k (f4ParamJet k 0 B) = b k := by
      ext e y p; unfold f4ParamJet b; rw [s7JetCoeff_ofCoeffs k k le_rfl]
    unfold f1JetAdjoint at hEq
    rw [s7JetCoeff_ofCoeffs k k le_rfl, hbk] at hEq
    unfold f4ParamJet at hEq
    rw [s7JetCoeff_ofCoeffs k k le_rfl] at hEq
    rw [hEq]; unfold f1ZSmul b
    have hB_ana0 : AnalyticAt ℂ (fun a => B a d q.1 q.2) 0 := by
      by_cases hd1 : d ≤ 1
      · have h1 := ((hB.1.2.2.2.2 (1 - d).toNat).1 (0, q) ⟨ha0, hq⟩).comp
          (f := fun τ : ℂ => (τ, q)) (analyticAt_id.prod analyticAt_const)
        have hd_eq : 1 - ((1 - d).toNat : ℤ) = d := by omega
        simpa only [Function.comp_def, hd_eq] using h1
      · exact analyticAt_const.congr
          (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ha0) fun τ hτ => (hB.1.2.2.2.1 τ hτ d (by omega) q hq).symm)
    have hsm : iteratedDeriv k (fun a => (-1 : ℂ) * B a d q.1 q.2) 0 =
        (-1 : ℂ) * iteratedDeriv k (fun a => B a d q.1 q.2) 0 :=
      iteratedDeriv_const_mul (-1) (hB_ana0.contDiffAt.of_le le_top)
    rw [hsm]; ring
  -- Helper: `Ad(U1)(f1JetExtend N φ0 (f4ParamJet N 0 Q))` has `k`-th coeff `∑_{a=0}^k s7FundAdCoeff b m (φ0 Q_a) (k - a)`:
  have hAd_sum : ∀ (P : F1JetSym N), (∀ a ≤ N, f1ZIsAnalytic m D_tgt (f1JetCoeff N a P)) →
      ∀ k ≤ N, f1ZEqOn D_tgt
        (f1JetCoeff N k (f1JetAd N (N : ℤ) m U1 (f1JetAdjoint N (N : ℤ) U1) P))
        (fun d y p => ∑ a ∈ Finset.range (k + 1), s7FundAdCoeff b m (f1JetCoeff N a P) (k - a) d y p) := by
    intro P hP
    have hU1_A : ∀ r ≤ N, f1ZIsAnalytic (N : ℤ) D_tgt (f1JetCoeff N r U1) := fun r hr => by
      have hEq : f1JetCoeff N r U1 = f1ZSmul ((1 : ℂ) ^ r) (f4FiniteFundCoeff b r) := by
        ext e y p; unfold U1 f4FiniteFundUnit f4FiniteFundUnitAt; rw [s7JetCoeff_ofCoeffs N r hr]
      rw [hEq, one_pow]
      exact hZA.2.2.2.2.1 D_tgt (N : ℤ) 1 _
        (hZA.2.2.1 D_tgt (r : ℤ) (N : ℤ) (by omega) _ (s7FundCoeff_analytic hF1 hDtgt hDctgt hb_A r))
    have hU1adj_A := hBCH.1.2.2.2.2.2.2.2.2.1 N (N : ℤ) D_tgt U1 hU1_A
    -- Decompose `P = ∑_{a=0}^N ε^a • const (P_a)`:
    have hP_decomp : f1JetEqOn N D_tgt P
        (fun d y p => ∑ a ∈ Finset.range (N + 1),
          (Amplitude.parameter N) ^ a * (f1JetOfCoeffs N fun j => if j = 0 then f1JetCoeff N a P else f1ZZero) d y p) := by
      rw [s7JetEqOn_iff_coeff]; intro k hk d q hq
      have hTerm : ∀ a : ℕ,
          (Amplitude.parameter N) ^ a * (f1JetOfCoeffs N fun j => if j = 0 then f1JetCoeff N a P else f1ZZero) d q.1 q.2 =
          (f1JetCoeff N a P d q.1 q.2) • (Amplitude.parameter N) ^ a := by
        intro a; unfold f1JetOfCoeffs
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj0; simp [hj0, f1ZZero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) hnot
      rw [s7JetCoeff_finset_sum]
      rw [Finset.sum_eq_single k]
      · change f1JetCoeff N k P d q.1 q.2 =
            (Amplitude.coefficientPolynomial N ((Amplitude.parameter N) ^ k *
              (f1JetOfCoeffs N fun j => if j = 0 then f1JetCoeff N k P else f1ZZero) d q.1 q.2)).coeff k
        rw [hTerm k]
        have h2 : (f1JetCoeff N k P d q.1 q.2) • (Amplitude.parameter N) ^ k =
            ∑ j ∈ Finset.range (N + 1), (if j = k then f1JetCoeff N k P d q.1 q.2 else 0) • (Amplitude.parameter N) ^ j := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; simp [hjk]
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
        rw [h2, s7CoeffPoly_sum_param N, Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
        · simp [f1JetCoeff]
        · intro b _ hbk; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hbk)]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
      · intro a ha hak
        have haN : a ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        change (Amplitude.coefficientPolynomial N ((Amplitude.parameter N) ^ a *
            (f1JetOfCoeffs N fun j => if j = 0 then f1JetCoeff N a P else f1ZZero) d q.1 q.2)).coeff k = 0
        rw [hTerm a]
        have h2 : (f1JetCoeff N a P d q.1 q.2) • (Amplitude.parameter N) ^ a =
            ∑ j ∈ Finset.range (N + 1), (if j = a then f1JetCoeff N a P d q.1 q.2 else 0) • (Amplitude.parameter N) ^ j := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro j _ hja; simp [hja]
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le haN)) hnot
        rw [h2, s7CoeffPoly_sum_param N, Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
        · simp [Ne.symm hak]
        · intro b _ hbk; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hbk)]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
    -- Linearity of `Ad(U1)` on each `P_a` shifted by `ε^a`:
    intro k hk d q hq
    unfold f1JetAd f1JetProd
    rw [s7JetCoeff_ofCoeffs N k hk]
    have hLin : (∑ b1 ∈ Finset.range (k + 1),
        f1ZProd ((N : ℤ) + m) (N : ℤ)
          (f1JetCoeff N b1 (f1JetOfCoeffs N fun r d' y' p' =>
            ∑ a ∈ Finset.range (r + 1), f1ZProd (N : ℤ) m (f1JetCoeff N a U1) (f1JetCoeff N (r - a) P) d' y' p'))
          (f1JetCoeff N (k - b1) (f1JetAdjoint N (N : ℤ) U1)) d q.1 q.2) =
        ∑ a ∈ Finset.range (k + 1),
          f1JetCoeff N (k - a) (f1JetAd N (N : ℤ) m U1 (f1JetAdjoint N (N : ℤ) U1)
            (f1JetOfCoeffs N fun j => if j = 0 then f1JetCoeff N a P else f1ZZero)) d q.1 q.2 := by
      have hStep1 : ∀ b1 ∈ Finset.range (k + 1),
          f1ZProd ((N : ℤ) + m) (N : ℤ)
            (f1JetCoeff N b1 (f1JetOfCoeffs N fun r d' y' p' =>
              ∑ a ∈ Finset.range (r + 1), f1ZProd (N : ℤ) m (f1JetCoeff N a U1) (f1JetCoeff N (r - a) P) d' y' p'))
            (f1JetCoeff N (k - b1) (f1JetAdjoint N (N : ℤ) U1)) d q.1 q.2 =
          ∑ a ∈ Finset.range (b1 + 1),
            f1ZProd ((N : ℤ) + m) (N : ℤ)
              (f1ZProd (N : ℤ) m (f1JetCoeff N (b1 - a) U1) (f1JetCoeff N a P))
              (f1JetCoeff N (k - b1) (f1JetAdjoint N (N : ℤ) U1)) d q.1 q.2 := by
        intro b1 hb1
        have hb1k : b1 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb1)
        have hEqB : f1JetCoeff N b1 (f1JetOfCoeffs N fun r d' y' p' =>
              ∑ a ∈ Finset.range (r + 1), f1ZProd (N : ℤ) m (f1JetCoeff N a U1) (f1JetCoeff N (r - a) P) d' y' p') =
            fun d' y' p' => ∑ a ∈ Finset.range (b1 + 1),
              f1ZProd (N : ℤ) m (f1JetCoeff N (b1 - a) U1) (f1JetCoeff N a P) d' y' p' := by
          ext d' y' p'; rw [s7JetCoeff_ofCoeffs N b1 (by omega), ← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun a ha => ?_
          have hab1 : a ≤ b1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          rw [Nat.add_sub_cancel, show b1 - (b1 - a) = a by omega]
        rw [hEqB]
        exact hZP.2.2.2.2.2.2.2.2.2.1 ℕ (Finset.range (b1 + 1)) ((N : ℤ) + m) (N : ℤ) D_tgt hDtgt hDctgt
          (fun a => f1ZProd (N : ℤ) m (f1JetCoeff N (b1 - a) U1) (f1JetCoeff N a P))
          (f1JetCoeff N (k - b1) (f1JetAdjoint N (N : ℤ) U1))
          (fun a ha => hZA.2.2.2.2.2.2.2.1 D_tgt (N : ℤ) m _ _ (hU1_A (b1 - a) (by omega))
            (hP a (by have := Finset.mem_range.mp ha; omega))) d q hq
      rw [Finset.sum_congr rfl hStep1]
      -- Swap `∑_{b1=0}^k ∑_{a=0}^{b1}` with `∑_{a=0}^k ∑_{b1=a}^k` and shift `s = b1 - a`:
      have hSwap : (∑ b1 ∈ Finset.range (k + 1), ∑ a ∈ Finset.range (b1 + 1),
            f1ZProd ((N : ℤ) + m) (N : ℤ) (f1ZProd (N : ℤ) m (f1JetCoeff N (b1 - a) U1) (f1JetCoeff N a P))
              (f1JetCoeff N (k - b1) (f1JetAdjoint N (N : ℤ) U1)) d q.1 q.2) =
          ∑ a ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (k - a + 1),
            f1ZProd ((N : ℤ) + m) (N : ℤ) (f1ZProd (N : ℤ) m (f1JetCoeff N s U1) (f1JetCoeff N a P))
              (f1JetCoeff N (k - a - s) (f1JetAdjoint N (N : ℤ) U1)) d q.1 q.2 := by
        have hLHS_f : (∑ b1 ∈ Finset.range (k + 1), ∑ a ∈ Finset.range (b1 + 1),
              f1ZProd ((N : ℤ) + m) (N : ℤ) (f1ZProd (N : ℤ) m (f1JetCoeff N (b1 - a) U1) (f1JetCoeff N a P))
                (f1JetCoeff N (k - b1) (f1JetAdjoint N (N : ℤ) U1)) d q.1 q.2) =
            ∑ b1 ∈ Finset.range (k + 1), ∑ a ∈ Finset.range (k + 1),
              if a ≤ b1 then f1ZProd ((N : ℤ) + m) (N : ℤ) (f1ZProd (N : ℤ) m (f1JetCoeff N (b1 - a) U1) (f1JetCoeff N a P))
                (f1JetCoeff N (k - b1) (f1JetAdjoint N (N : ℤ) U1)) d q.1 q.2 else 0 := by
          refine Finset.sum_congr rfl fun b1 hb1 => ?_
          have hb1k : b1 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb1)
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (by ext a; simp; omega) fun _ _ => rfl
        rw [hLHS_f, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun b1 _ => b1 - a) ?_ ?_ ?_ ?_
        · intro b1 hb1; simp only [Finset.mem_filter, Finset.mem_range] at hb1 ⊢; omega
        · intro b1 hb1 b2 hb2 hEq; simp only [Finset.mem_filter, Finset.mem_range] at hb1 hb2; omega
        · intro s hs; refine ⟨s + a, ?_, by omega⟩; simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢; omega
        · intro b1 hb1; simp only [Finset.mem_filter, Finset.mem_range] at hb1
          rw [show k - a - (b1 - a) = k - b1 by omega]
      rw [hSwap]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      unfold f1JetAd f1JetProd
      rw [s7JetCoeff_ofCoeffs N (k - a) (by omega)]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hska : s ≤ k - a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hInner : f1JetCoeff N s (f1JetOfCoeffs N fun r d' y' p' =>
            ∑ j ∈ Finset.range (r + 1),
              f1ZProd (N : ℤ) m (f1JetCoeff N j U1)
                (f1JetCoeff N (r - j) (f1JetOfCoeffs N fun i => if i = 0 then f1JetCoeff N a P else f1ZZero)) d' y' p') =
          f1ZProd (N : ℤ) m (f1JetCoeff N s U1) (f1JetCoeff N a P) := by
        ext d' y' p'; rw [s7JetCoeff_ofCoeffs N s (by omega), Finset.sum_eq_single s]
        · have hc0 : f1JetCoeff N 0 (f1JetOfCoeffs N fun i => if i = 0 then f1JetCoeff N a P else f1ZZero) = f1JetCoeff N a P := by
            ext e y p; rw [s7JetCoeff_ofCoeffs N 0 (Nat.zero_le N), ite_eq_left rfl]
          rw [Nat.sub_self, hc0]
        · intro j hj hjs
          have hjs' : s - j ≠ 0 := by have := Finset.mem_range.mp hj; omega
          have hcj : f1JetCoeff N (s - j) (f1JetOfCoeffs N fun i => if i = 0 then f1JetCoeff N a P else f1ZZero) = f1ZZero := by
            ext e y p; rw [s7JetCoeff_ofCoeffs N (s - j) (by omega), ite_eq_right hjs']
          rw [hcj]
          exact s7ZProd_zero_right (N : ℤ) m _ d' (y', p')
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self s)) hnot
      rw [hInner]
    rw [hLin]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hAd := (s7JetEqOn_iff_coeff N D_tgt _ _).mp
      (s7FundUnit_ad_eq_coeffs hFU hDtgt hDctgt hb_A hb_skew (hP a (by omega))) (k - a) (by omega) d q hq
    rw [hAd, s7JetCoeff_ofCoeffs N (k - a) (by omega)]
  -- Prove by strong induction on `k ≤ N` quantified over all Gevrey-1 analytic `Q`:
  have hMain : ∀ k : ℕ, k ≤ N →
      ∀ (Q : ℂ → F1ZSym),
        f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a) D_src Q →
        (∀ a ≤ k, f1ZIsAnalytic m D_src (f1JetCoeff N a (f4ParamJet N 0 Q))) →
        f1ZEqOn D_tgt
          (f1JetCoeff N k (f4ParamJet N 0 (fun a => φ_an a m (Q a))))
          (fun d y p => ∑ a ∈ Finset.range (k + 1),
            s7FundAdCoeff b m (φ0 (f1JetCoeff N a (f4ParamJet N 0 Q))) (k - a) d y p) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk Q hQ_fa hQ_a
      cases k with
      | zero =>
        intro d q hq; dsimp only
        rw [Finset.sum_range_one, Nat.sub_zero]
        have hQ0 : f1JetCoeff N 0 (f4ParamJet N 0 Q) = Q 0 := by
          ext e y p; unfold f4ParamJet; rw [s7JetCoeff_ofCoeffs N 0 (Nat.zero_le N)]; simp
        rw [hQ0]; unfold f4ParamJet s7FundAdCoeff
        rw [s7JetCoeff_ofCoeffs N 0 (Nat.zero_le N)]
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero]
        exact (hLeib Q hQ_fa).2.1 d q hq
      | succ r =>
        have hφQ := hLeib Q hQ_fa
        let Q' : ℂ → F1ZSym := fun a e y p => deriv (fun τ => Q τ e y p) a
        have hQ'_fa : f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a) D_src Q' :=
          s7Family_deriv hDsrc hQ_fa
        have hQ'_coeff : ∀ a ≤ r, f1JetCoeff N a (f4ParamJet N 0 Q') =
            f1ZSmul ((a + 1 : ℕ) : ℂ) (f1JetCoeff N (a + 1) (f4ParamJet N 0 Q)) := by
          intro a ha; ext e y p; unfold f4ParamJet f1ZSmul Q'
          rw [s7JetCoeff_ofCoeffs N a (by omega), s7JetCoeff_ofCoeffs N (a + 1) (by omega),
            ← iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, mul_inv]
          have hne : ((a + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a)
          field_simp [hne]
        have hQ'_a : ∀ a ≤ r, f1ZIsAnalytic m D_src (f1JetCoeff N a (f4ParamJet N 0 Q')) := fun a ha => by
          rw [hQ'_coeff a ha]; exact hZA.2.2.2.2.1 D_src m _ _ (hQ_a (a + 1) (by omega))
        -- Apply IH at `r` to `Q'` and at `s ≤ r` to `Q`:
        have ihQ' := ih r (Nat.lt_succ_self r) (by omega) Q' hQ'_fa hQ'_a
        have ihQ : ∀ s ≤ r, f1ZEqOn D_tgt
            (f1JetCoeff N s (f4ParamJet N 0 (fun a => φ_an a m (Q a))))
            (fun d y p => ∑ a ∈ Finset.range (s + 1),
              s7FundAdCoeff b m (φ0 (f1JetCoeff N a (f4ParamJet N 0 Q))) (s - a) d y p) :=
          fun s hs => ih s (by omega) (by omega) Q hQ_fa (fun a ha => hQ_a a (by omega))
        -- Also compute `((r + 1) : ℂ) * A_{r+1} = ∑_{l=0}^r [b_l, A_{r-l}] + (φ_an · (Q' ·))_r`:
        let A : ℂ → F1ZSym := fun a => φ_an a m (Q a)
        let A' : ℂ → F1ZSym := fun a => φ_an a m (Q' a)
        have hA'_fa := (hLeib Q' hQ'_fa).1
        have hODE_coeff : ∀ d : ℤ, ∀ q ∈ D_tgt,
            ((r + 1 : ℕ) : ℂ) * f1JetCoeff N (r + 1) (f4ParamJet N 0 A) d q.1 q.2 =
            (∑ l ∈ Finset.range (r + 1),
              f1ZComm 1 m (b l) (f1JetCoeff N (r - l) (f4ParamJet N 0 A)) d q.1 q.2) +
            f1JetCoeff N r (f4ParamJet N 0 A') d q.1 q.2 := by
          intro d q hq
          by_cases hdm : d ≤ m
          · have hder_eq : (fun a => deriv (fun τ => A τ d q.1 q.2) a) =ᶠ[𝓝 0]
                fun a => f1ZComm 1 m (B a) (A a) d q.1 q.2 + A' a d q.1 q.2 :=
              Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ha0) fun a ha =>
                (hφQ.2.2 a ha d hdm q hq).deriv
            have hLHS : ((r + 1 : ℕ) : ℂ) * f1JetCoeff N (r + 1) (f4ParamJet N 0 A) d q.1 q.2 =
                ((r.factorial : ℂ))⁻¹ * iteratedDeriv r (fun a => deriv (fun τ => A τ d q.1 q.2) a) 0 := by
              unfold f4ParamJet; rw [s7JetCoeff_ofCoeffs N (r + 1) hk, ← iteratedDeriv_succ',
                Nat.factorial_succ, Nat.cast_mul, mul_inv]
              have hne : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
              field_simp [hne]
            rw [hLHS, hder_eq.iteratedDeriv_eq r]
            have hC_ana : AnalyticAt ℂ (fun a => f1ZComm 1 m (B a) (A a) d q.1 q.2) 0 := by
              have hB_l := hB.1.2.2.2.2; have hA_l := hφQ.1.2.2.2.2
              have hP1 : AnalyticAt ℂ (fun a => f1ZProd 1 m (B a) (A a) d q.1 q.2) 0 := by
                unfold f1ZProd f1OfDrop; simp only [show d ≤ 1 + m by omega, ↓reduceIte]
                unfold f1DropProd f1MultiSum
                refine Finset.analyticAt_fun_sum _ fun a1 _ => Finset.analyticAt_fun_sum _ fun b1 _ =>
                  Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a2 _ => ?_
                set α : Fin 3 → ℕ := ![a0, a2, (1 + m - d).toNat - a1 - b1 - a0 - a2]
                have h1 := (s7JointIterP_analyticOnNhd α Metric.isOpen_ball hDtgt (hB_l a1).1 (0, q) ⟨ha0, hq⟩).comp
                  (f := fun τ : ℂ => (τ, q)) (analyticAt_id.prod analyticAt_const)
                have h2 := (s7JointIterY_analyticOnNhd α Metric.isOpen_ball hDtgt (hA_l b1).1 (0, q) ⟨ha0, hq⟩).comp
                  (f := fun τ : ℂ => (τ, q)) (analyticAt_id.prod analyticAt_const)
                exact (analyticAt_const.mul h1).mul h2
              have hP2 : AnalyticAt ℂ (fun a => f1ZProd m 1 (A a) (B a) d q.1 q.2) 0 := by
                unfold f1ZProd f1OfDrop; simp only [show d ≤ m + 1 by omega, ↓reduceIte]
                unfold f1DropProd f1MultiSum
                refine Finset.analyticAt_fun_sum _ fun a1 _ => Finset.analyticAt_fun_sum _ fun b1 _ =>
                  Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a2 _ => ?_
                set α : Fin 3 → ℕ := ![a0, a2, (m + 1 - d).toNat - a1 - b1 - a0 - a2]
                have h1 := (s7JointIterP_analyticOnNhd α Metric.isOpen_ball hDtgt (hA_l a1).1 (0, q) ⟨ha0, hq⟩).comp
                  (f := fun τ : ℂ => (τ, q)) (analyticAt_id.prod analyticAt_const)
                have h2 := (s7JointIterY_analyticOnNhd α Metric.isOpen_ball hDtgt (hB_l b1).1 (0, q) ⟨ha0, hq⟩).comp
                  (f := fun τ : ℂ => (τ, q)) (analyticAt_id.prod analyticAt_const)
                exact (analyticAt_const.mul h1).mul h2
              exact hP1.sub hP2
            have hA'_ana : AnalyticAt ℂ (fun a => A' a d q.1 q.2) 0 := by
              have h1 := ((hA'_fa.2.2.2.2 (m - d).toNat).1 (0, q) ⟨ha0, hq⟩).comp
                (f := fun τ : ℂ => (τ, q)) (analyticAt_id.prod analyticAt_const)
              have hmd : m - ((m - d).toNat : ℤ) = d := by omega
              simpa only [Function.comp_def, hmd] using h1
            rw [iteratedDeriv_fun_add (hC_ana.contDiffAt.of_le le_top) (hA'_ana.contDiffAt.of_le le_top), mul_add]
            congr 1
            · -- Commutator jet = `∑_{l=0}^r [b_l, A_{r-l}]`:
              have hBA := (s7JetEqOn_iff_coeff N D_tgt _ _).mp
                (s7ParamJet_ZProd hFU hRa hDtgt N 1 m B A hB.1 hφQ.1) r (by omega) d q hq
              have hAB := (s7JetEqOn_iff_coeff N D_tgt _ _).mp
                (s7ParamJet_ZProd hFU hRa hDtgt N m 1 A B hφQ.1 hB.1) r (by omega) d q hq
              have hB1 : AnalyticAt ℂ (fun a => f1ZProd 1 m (B a) (A a) d q.1 q.2) 0 := by
                unfold f1ZProd f1OfDrop; simp only [show d ≤ 1 + m by omega, ↓reduceIte]
                unfold f1DropProd f1MultiSum
                refine Finset.analyticAt_fun_sum _ fun a1 _ => Finset.analyticAt_fun_sum _ fun b1 _ =>
                  Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a2 _ => ?_
                set α : Fin 3 → ℕ := ![a0, a2, (1 + m - d).toNat - a1 - b1 - a0 - a2]
                have h1 := (s7JointIterP_analyticOnNhd α Metric.isOpen_ball hDtgt (hB.1.2.2.2.2 a1).1 (0, q) ⟨ha0, hq⟩).comp
                  (f := fun τ : ℂ => (τ, q)) (analyticAt_id.prod analyticAt_const)
                have h2 := (s7JointIterY_analyticOnNhd α Metric.isOpen_ball hDtgt (hφQ.1.2.2.2.2 b1).1 (0, q) ⟨ha0, hq⟩).comp
                  (f := fun τ : ℂ => (τ, q)) (analyticAt_id.prod analyticAt_const)
                exact (analyticAt_const.mul h1).mul h2
              have hB2 : AnalyticAt ℂ (fun a => f1ZProd m 1 (A a) (B a) d q.1 q.2) 0 := by
                unfold f1ZProd f1OfDrop; simp only [show d ≤ m + 1 by omega, ↓reduceIte]
                unfold f1DropProd f1MultiSum
                refine Finset.analyticAt_fun_sum _ fun a1 _ => Finset.analyticAt_fun_sum _ fun b1 _ =>
                  Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a2 _ => ?_
                set α : Fin 3 → ℕ := ![a0, a2, (m + 1 - d).toNat - a1 - b1 - a0 - a2]
                have h1 := (s7JointIterP_analyticOnNhd α Metric.isOpen_ball hDtgt (hφQ.1.2.2.2.2 a1).1 (0, q) ⟨ha0, hq⟩).comp
                  (f := fun τ : ℂ => (τ, q)) (analyticAt_id.prod analyticAt_const)
                have h2 := (s7JointIterY_analyticOnNhd α Metric.isOpen_ball hDtgt (hB.1.2.2.2.2 b1).1 (0, q) ⟨ha0, hq⟩).comp
                  (f := fun τ : ℂ => (τ, q)) (analyticAt_id.prod analyticAt_const)
                exact (analyticAt_const.mul h1).mul h2
              unfold f1ZComm f1ZSub
              rw [iteratedDeriv_fun_sub (hB1.contDiffAt.of_le le_top) (hB2.contDiffAt.of_le le_top), mul_sub]
              have hBA' : ((r.factorial : ℂ))⁻¹ * iteratedDeriv r (fun a => f1ZProd 1 m (B a) (A a) d q.1 q.2) 0 =
                  ∑ l ∈ Finset.range (r + 1), f1ZProd 1 m (f1JetCoeff N l (f4ParamJet N 0 B)) (f1JetCoeff N (r - l) (f4ParamJet N 0 A)) d q.1 q.2 := by
                rw [← s7JetCoeff_ofCoeffs N r (by omega : r ≤ N) (fun k d y p => ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => f1ZProd 1 m (B a) (A a) d y p) 0) d q.1 q.2]
                exact hBA.trans (s7JetCoeff_ofCoeffs N r (by omega : r ≤ N) _ d q.1 q.2)
              have hAB' : ((r.factorial : ℂ))⁻¹ * iteratedDeriv r (fun a => f1ZProd m 1 (A a) (B a) d q.1 q.2) 0 =
                  ∑ l ∈ Finset.range (r + 1), f1ZProd m 1 (f1JetCoeff N l (f4ParamJet N 0 A)) (f1JetCoeff N (r - l) (f4ParamJet N 0 B)) d q.1 q.2 := by
                rw [← s7JetCoeff_ofCoeffs N r (by omega : r ≤ N) (fun k d y p => ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => f1ZProd m 1 (A a) (B a) d y p) 0) d q.1 q.2]
                exact hAB.trans (s7JetCoeff_ofCoeffs N r (by omega : r ≤ N) _ d q.1 q.2)
              rw [hBA', hAB']
              have hAB_rev : (∑ l ∈ Finset.range (r + 1),
                    f1ZProd m 1 (f1JetCoeff N l (f4ParamJet N 0 A)) (f1JetCoeff N (r - l) (f4ParamJet N 0 B)) d q.1 q.2) =
                  ∑ l ∈ Finset.range (r + 1),
                    f1ZProd m 1 (f1JetCoeff N (r - l) (f4ParamJet N 0 A)) (b l) d q.1 q.2 := by
                rw [← Finset.sum_range_reflect]
                refine Finset.sum_congr rfl fun l hl => ?_
                have hlr : l ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
                rw [Nat.add_sub_cancel, show r - (r - l) = l by omega]
                have hb_eq : f1JetCoeff N l (f4ParamJet N 0 B) = b l := by
                  ext e y p; unfold f4ParamJet b; rw [s7JetCoeff_ofCoeffs N l (by omega)]
                rw [hb_eq]
              have hBA_b : (∑ l ∈ Finset.range (r + 1),
                    f1ZProd 1 m (f1JetCoeff N l (f4ParamJet N 0 B)) (f1JetCoeff N (r - l) (f4ParamJet N 0 A)) d q.1 q.2) =
                  ∑ l ∈ Finset.range (r + 1),
                    f1ZProd 1 m (b l) (f1JetCoeff N (r - l) (f4ParamJet N 0 A)) d q.1 q.2 :=
                Finset.sum_congr rfl fun l hl => by
                  have hlr : l ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
                  have hb_eq : f1JetCoeff N l (f4ParamJet N 0 B) = b l := by
                    ext e y p; unfold f4ParamJet b; rw [s7JetCoeff_ofCoeffs N l (by omega)]
                  rw [hb_eq]
              rw [hBA_b, hAB_rev, ← Finset.sum_sub_distrib]
            · unfold f4ParamJet; rw [s7JetCoeff_ofCoeffs N r (by omega)]
          · have h0A : f1JetCoeff N (r + 1) (f4ParamJet N 0 A) d q.1 q.2 = 0 :=
              (s7ParamJet_formalAnalytic hFU hRa N hφQ.1 (r + 1) hk).2.2.1 d (by omega) q hq
            have h0A' : f1JetCoeff N r (f4ParamJet N 0 A') d q.1 q.2 = 0 :=
              (s7ParamJet_formalAnalytic hFU hRa N hA'_fa r (by omega)).2.2.1 d (by omega) q hq
            have h0C : ∀ l ∈ Finset.range (r + 1),
                f1ZComm 1 m (b l) (f1JetCoeff N (r - l) (f4ParamJet N 0 A)) d q.1 q.2 = 0 := fun l _ =>
              (hF1.2.2.2.2.2.2.2.2.2.1.2.2.1 D_tgt 1 m (b l) _).1 d (by omega) q hq
            rw [h0A, mul_zero, Finset.sum_eq_zero h0C, h0A', add_zero]
        -- Combine `hODE_coeff`, `ihQ`, `ihQ'` and check `(r + 1) * LHS = (r + 1) * RHS`!
        intro d q hq
        have hne : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
        apply mul_left_cancel₀ hne
        rw [hODE_coeff d q hq]
        -- Expand `∑_{l=0}^r [b_l, A_{r-l}]` via `ihQ` + linearity of `f1ZComm`:
        have hComm_term : (∑ l ∈ Finset.range (r + 1),
              f1ZComm 1 m (b l) (f1JetCoeff N (r - l) (f4ParamJet N 0 A)) d q.1 q.2) =
            ∑ a ∈ Finset.range (r + 1),
              (((r + 1 - a : ℕ) : ℂ) * s7FundAdCoeff b m (φ0 (f1JetCoeff N a (f4ParamJet N 0 Q))) (r + 1 - a) d q.1 q.2) := by
          have h1 : ∀ l ∈ Finset.range (r + 1),
              f1ZComm 1 m (b l) (f1JetCoeff N (r - l) (f4ParamJet N 0 A)) d q.1 q.2 =
              ∑ a ∈ Finset.range (r - l + 1),
                f1ZComm 1 m (b l) (s7FundAdCoeff b m (φ0 (f1JetCoeff N a (f4ParamJet N 0 Q))) (r - l - a)) d q.1 q.2 := by
            intro l hl
            have hlr : l ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
            unfold f1ZComm f1ZSub
            rw [hZP.1 D_tgt hDtgt 1 m (b l) (b l) _ _ (fun _ _ _ => rfl) (ihQ (r - l) (by omega)) d q hq,
              hZP.1 D_tgt hDtgt m 1 _ _ (b l) (b l) (ihQ (r - l) (by omega)) (fun _ _ _ => rfl) d q hq,
              hZP.2.2.2.2.2.2.2.2.2.2.1 ℕ (Finset.range (r - l + 1)) 1 m D_tgt hDtgt hDctgt (b l) _
                (fun a ha => s7FundAdCoeff_analytic hF1 hDtgt hDctgt hb_A
                  ((hφ0.2.2.2.2.1 m _ (hQ_a a (by have := Finset.mem_range.mp ha; omega))).1) _) d q hq,
              hZP.2.2.2.2.2.2.2.2.2.1 ℕ (Finset.range (r - l + 1)) m 1 D_tgt hDtgt hDctgt _ (b l)
                (fun a ha => s7FundAdCoeff_analytic hF1 hDtgt hDctgt hb_A
                  ((hφ0.2.2.2.2.1 m _ (hQ_a a (by have := Finset.mem_range.mp ha; omega))).1) _) d q hq,
              ← Finset.sum_sub_distrib]
          rw [Finset.sum_congr rfl h1]
          have hSwap : (∑ l ∈ Finset.range (r + 1), ∑ a ∈ Finset.range (r - l + 1),
                f1ZComm 1 m (b l) (s7FundAdCoeff b m (φ0 (f1JetCoeff N a (f4ParamJet N 0 Q))) (r - l - a)) d q.1 q.2) =
              ∑ a ∈ Finset.range (r + 1), ∑ l ∈ Finset.range (r - a + 1),
                f1ZComm 1 m (b l) (s7FundAdCoeff b m (φ0 (f1JetCoeff N a (f4ParamJet N 0 Q))) (r - a - l)) d q.1 q.2 := by
            have hL : (∑ l ∈ Finset.range (r + 1), ∑ a ∈ Finset.range (r - l + 1),
                  f1ZComm 1 m (b l) (s7FundAdCoeff b m (φ0 (f1JetCoeff N a (f4ParamJet N 0 Q))) (r - l - a)) d q.1 q.2) =
                ∑ l ∈ Finset.range (r + 1), ∑ a ∈ Finset.range (r + 1),
                  if a + l ≤ r then f1ZComm 1 m (b l) (s7FundAdCoeff b m (φ0 (f1JetCoeff N a (f4ParamJet N 0 Q))) (r - l - a)) d q.1 q.2 else 0 := by
              refine Finset.sum_congr rfl fun l hl => ?_
              have hlr : l ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
              rw [← Finset.sum_filter]; refine Finset.sum_congr (by ext a; simp; omega) fun _ _ => rfl
            rw [hL, Finset.sum_comm]
            refine Finset.sum_congr rfl fun a ha => ?_
            have har : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            rw [← Finset.sum_filter]
            refine Finset.sum_congr (by ext l; simp; omega) fun l hl => ?_
            rw [show r - l - a = r - a - l by omega]
          rw [hSwap]
          refine Finset.sum_congr rfl fun a ha => ?_
          have har : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          rw [show r + 1 - a = (r - a) + 1 by omega]; conv_rhs => unfold s7FundAdCoeff f1ZSmul
          dsimp only
          have hne' : (((r - a) + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
          rw [← mul_assoc, mul_inv_cancel₀ hne', one_mul]
        -- Expand `A'_r` via `ihQ'` + `hQ'_coeff` + `hφ0.2.2.2.1` + `s7FundAdCoeff_smul`:
        have hA'_term : f1JetCoeff N r (f4ParamJet N 0 A') d q.1 q.2 =
            ∑ a ∈ Finset.range (r + 1),
              ((a + 1 : ℕ) : ℂ) * s7FundAdCoeff b m (φ0 (f1JetCoeff N (a + 1) (f4ParamJet N 0 Q))) (r - a) d q.1 q.2 := by
          rw [ihQ' d q hq]
          refine Finset.sum_congr rfl fun a ha => ?_
          have har : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          have hφ_eq : f1ZEqOn D_tgt (φ0 (f1JetCoeff N a (f4ParamJet N 0 Q')))
              (f1ZSmul ((a + 1 : ℕ) : ℂ) (φ0 (f1JetCoeff N (a + 1) (f4ParamJet N 0 Q)))) := by
            rw [hQ'_coeff a har]; exact hφ0.2.2.2.1 _ _
          rw [s7FundAdCoeff_congr hF1 hDtgt hφ_eq (r - a) d q hq,
            s7FundAdCoeff_smul hF1 hDtgt hDctgt hb_A _ ((hφ0.2.2.2.2.1 m _ (hQ_a (a + 1) (by omega))).1) (r - a) d q hq]
          rfl
        rw [hComm_term, hA'_term]
        -- Combine `∑_{a=0}^r (r+1-a) g(a, r+1-a) + ∑_{a=0}^r (a+1) g(a+1, r-a) = (r+1) ∑_{a=0}^{r+1} g(a, r+1-a)`!
        conv_rhs =>
          rw [Finset.mul_sum, Finset.sum_range_succ, Finset.sum_range_succ',
            show r + 1 - 0 = r + 1 by omega, show r + 1 - (r + 1) = 0 by omega]
        conv_lhs => arg 1; rw [Finset.sum_range_succ', show r + 1 - 0 = r + 1 by omega]
        conv_lhs => arg 2; rw [Finset.sum_range_succ, show r - r = 0 by omega]
        have hMid : (∑ a ∈ Finset.range r,
              (((r + 1 - (a + 1) : ℕ) : ℂ) * s7FundAdCoeff b m (φ0 (f1JetCoeff N (a + 1) (f4ParamJet N 0 Q))) (r + 1 - (a + 1)) d q.1 q.2)) +
            ∑ a ∈ Finset.range r,
              (((a + 1 : ℕ) : ℂ) * s7FundAdCoeff b m (φ0 (f1JetCoeff N (a + 1) (f4ParamJet N 0 Q))) (r - a) d q.1 q.2) =
            ∑ a ∈ Finset.range r,
              (((r + 1 : ℕ) : ℂ) * s7FundAdCoeff b m (φ0 (f1JetCoeff N (a + 1) (f4ParamJet N 0 Q))) (r + 1 - (a + 1)) d q.1 q.2) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a ha => ?_
          have har : a < r := Finset.mem_range.mp ha
          rw [show r + 1 - (a + 1) = r - a by omega, ← add_mul]
          congr 1; push_cast [show a ≤ r by omega]; ring
        have hLHS_rearr :
            ((∑ a ∈ Finset.range r,
                (((r + 1 - (a + 1) : ℕ) : ℂ) * s7FundAdCoeff b m (φ0 (f1JetCoeff N (a + 1) (f4ParamJet N 0 Q))) (r + 1 - (a + 1)) d q.1 q.2)) +
              (((r + 1 : ℕ) : ℂ) * s7FundAdCoeff b m (φ0 (f1JetCoeff N 0 (f4ParamJet N 0 Q))) (r + 1) d q.1 q.2)) +
            ((∑ a ∈ Finset.range r,
                (((a + 1 : ℕ) : ℂ) * s7FundAdCoeff b m (φ0 (f1JetCoeff N (a + 1) (f4ParamJet N 0 Q))) (r - a) d q.1 q.2)) +
              (((r + 1 : ℕ) : ℂ) * s7FundAdCoeff b m (φ0 (f1JetCoeff N (r + 1) (f4ParamJet N 0 Q))) 0 d q.1 q.2)) =
            ((∑ a ∈ Finset.range r,
                (((r + 1 - (a + 1) : ℕ) : ℂ) * s7FundAdCoeff b m (φ0 (f1JetCoeff N (a + 1) (f4ParamJet N 0 Q))) (r + 1 - (a + 1)) d q.1 q.2)) +
              (∑ a ∈ Finset.range r,
                (((a + 1 : ℕ) : ℂ) * s7FundAdCoeff b m (φ0 (f1JetCoeff N (a + 1) (f4ParamJet N 0 Q))) (r - a) d q.1 q.2))) +
            (((r + 1 : ℕ) : ℂ) * s7FundAdCoeff b m (φ0 (f1JetCoeff N 0 (f4ParamJet N 0 Q))) (r + 1) d q.1 q.2) +
            (((r + 1 : ℕ) : ℂ) * s7FundAdCoeff b m (φ0 (f1JetCoeff N (r + 1) (f4ParamJet N 0 Q))) 0 d q.1 q.2) := by ring
        rw [hLHS_rearr, hMid]
  -- Derive `hQ_A` from `hQ_FA` via `s7TaylorCoeff_isAnalytic`:
  have hQ_A : ∀ k ≤ N, f1ZIsAnalytic m D_src (f1JetCoeff N k (f4ParamJet N 0 Q)) := fun k hk => by
    have hEq : f1JetCoeff N k (f4ParamJet N 0 Q) =
        fun d y p => ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => Q a d y p) 0 := by
      ext e y p; unfold f4ParamJet; rw [s7JetCoeff_ofCoeffs N k hk]
    rw [hEq]; exact s7TaylorCoeff_isAnalytic hFU hRa hQ_FA k
  -- Conclude via `hMain` + `hAd_sum`:
  have hExt_A : ∀ a ≤ N, f1ZIsAnalytic m D_tgt (f1JetCoeff N a (f1JetExtend N φ0 (f4ParamJet N 0 Q))) := by
    intro a ha; unfold f1JetExtend
    have hEq : f1JetCoeff N a (f1JetOfCoeffs N fun k => φ0 (f1JetCoeff N k (f4ParamJet N 0 Q))) =
        φ0 (f1JetCoeff N a (f4ParamJet N 0 Q)) := by ext e y p; rw [s7JetCoeff_ofCoeffs N a ha]
    rw [hEq]; exact (hφ0.2.2.2.2.1 m _ (hQ_A a ha)).1
  rw [s7JetEqOn_iff_coeff]; intro k hk d q hq
  rw [hMain k hk Q hQ_FA (fun a ha => hQ_A a (by omega)) d q hq,
    hAd_sum (f1JetExtend N φ0 (f4ParamJet N 0 Q)) hExt_A k hk d q hq]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hEq : f1JetCoeff N a (f1JetExtend N φ0 (f4ParamJet N 0 Q)) = φ0 (f1JetCoeff N a (f4ParamJet N 0 Q)) := by
    ext e y p; unfold f1JetExtend; rw [s7JetCoeff_ofCoeffs N a (by omega)]
  rw [hEq]


/-- Main theorem: `T_f_7_jet_equiv_v1`. -/
theorem S_f_7_jet_equiv_v1_v1
    (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1)
    (hF2 : T_f_2_first_unit_torsor_and_moyal_v1) (hFU : T_f_7_fund_unit_v1) :
    T_f_7_jet_equiv_v1 :=
  ⟨fun _ _ _ _ _ hU hUc hXA hXid hXsk hXexp hBA hBid hBsk hSame =>
     s7EquivUnit_neg1 hF1 hBCH hU hUc hXA hXid hXsk hXexp hBA hBid hBsk hSame,
   fun _ _ _ hU hUc hWA hWnorm hWunit =>
     s7Ad_normUnit_invariance hF1 hBCH hF2 hU hUc hWA hWnorm hWunit,
   fun _ _ _ _ _ _ _ _ _ _ hRa hDs hDt hDct hφ0 hB hBsk hLeib hQFA =>
     s7ParamJet_leibniz_overlap hF1 hBCH hFU hRa hDs hDt hDct hφ0 hB hBsk hLeib hQFA⟩

end ProjectiveTwistorEinsteinGerms.Cards
