module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_jet_bch_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_relative_normalized_inner_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_7_fund_unit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_7_jet_equiv_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_7_finite_comparison_v1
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
# Proof of Proposition F.7 (`S_f_7_finite_comparison_v1_v1`)

Stage-1 proof of `T_f_7_finite_comparison_v1` (Clauses 3–5) from `T_f_1_local_model_v1`,
`T_f_1_jet_bch_v1`, `T_f_8_relative_normalized_inner_v1`, `T_f_7_fund_unit_v1`, and `T_f_7_jet_equiv_v1`.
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


/-- Helper: `f1JetExtend N φ0` preserves `f1JetEqOn`, `f1JetProd`, `f1JetAdjoint`, and `f1ZIsAnalytic`. -/
private theorem s7JetExtend_laws {N : ℕ} {D_src D_tgt : Set F1PhasePt}
    {φ0 : F1ZSym → F1ZSym} {E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hφ0 : f1IsLocalOpMap D_src D_tgt φ0 E0) :
    (∀ P Q : F1JetSym N, f1JetEqOn N D_src P Q →
      f1JetEqOn N D_tgt (f1JetExtend N φ0 P) (f1JetExtend N φ0 Q)) ∧
    (∀ (m : ℤ) (P : F1JetSym N), (∀ r ≤ N, f1ZIsAnalytic m D_src (f1JetCoeff N r P)) →
      ∀ r ≤ N, f1ZIsAnalytic m D_tgt (f1JetCoeff N r (f1JetExtend N φ0 P))) ∧
    (∀ (m n : ℤ) (P Q : F1JetSym N),
      (∀ r ≤ N, f1ZIsAnalytic m D_src (f1JetCoeff N r P)) →
      (∀ r ≤ N, f1ZIsAnalytic n D_src (f1JetCoeff N r Q)) →
      f1JetEqOn N D_tgt (f1JetExtend N φ0 (f1JetProd N m n P Q))
        (f1JetProd N m n (f1JetExtend N φ0 P) (f1JetExtend N φ0 Q))) ∧
    (∀ (m : ℤ) (P : F1JetSym N), (∀ r ≤ N, f1ZIsAnalytic m D_src (f1JetCoeff N r P)) →
      f1JetEqOn N D_tgt (f1JetExtend N φ0 (f1JetAdjoint N m P))
        (f1JetAdjoint N m (f1JetExtend N φ0 P))) := by
  have hAdd_sum : ∀ (s : Finset ℕ) (F : ℕ → F1ZSym),
      f1ZEqOn D_tgt (φ0 (fun d y p => ∑ a ∈ s, F a d y p))
        (fun d y p => ∑ a ∈ s, φ0 (F a) d y p) := by
    intro s F
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro d q hq
      have h0 : f1ZEqOn D_tgt (φ0 f1ZZero) f1ZZero := by
        have hsm := hφ0.2.2.2.1 0 f1ZOne
        have hz : f1ZEqOn D_src f1ZZero (f1ZSmul 0 f1ZOne) := fun _ _ _ => by simp [f1ZZero, f1ZSmul]
        intro e z hz'; rw [hφ0.1 _ _ hz e z hz', hsm e z hz']; simp [f1ZSmul, f1ZZero]
      change φ0 f1ZZero d q.1 q.2 = 0
      simpa [f1ZZero] using h0 d q hq
    | insert a s ha ih =>
      intro d q hq
      have hEq : (fun e y p => ∑ b ∈ insert a s, F b e y p) = f1ZAdd (F a) (fun e y p => ∑ b ∈ s, F b e y p) := by
        ext e y p; rw [Finset.sum_insert ha]; rfl
      rw [hEq, hφ0.2.2.1 _ _ d q hq]; dsimp only; rw [Finset.sum_insert ha]
      unfold f1ZAdd; rw [ih d q hq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P Q hPQ; rw [s7JetEqOn_iff_coeff]; intro k hk d q hq
    unfold f1JetExtend; rw [s7JetCoeff_ofCoeffs N k hk, s7JetCoeff_ofCoeffs N k hk]
    exact hφ0.1 _ _ ((s7JetEqOn_iff_coeff N D_src P Q).mp hPQ k hk) d q hq
  · intro m P hP r hr
    have hEq : f1JetCoeff N r (f1JetExtend N φ0 P) = φ0 (f1JetCoeff N r P) := by
      ext e y p; unfold f1JetExtend; rw [s7JetCoeff_ofCoeffs N r hr]
    rw [hEq]; exact (hφ0.2.2.2.2.1 m _ (hP r hr)).1
  · intro m n P Q hP hQ; rw [s7JetEqOn_iff_coeff]; intro k hk d q hq
    unfold f1JetExtend f1JetProd
    rw [s7JetCoeff_ofCoeffs N k hk, s7JetCoeff_ofCoeffs N k hk]
    have hIn : f1JetCoeff N k (f1JetOfCoeffs N fun r d' y' p' =>
          ∑ a ∈ Finset.range (r + 1), f1ZProd m n (f1JetCoeff N a P) (f1JetCoeff N (r - a) Q) d' y' p') =
        fun d' y' p' => ∑ a ∈ Finset.range (k + 1), f1ZProd m n (f1JetCoeff N a P) (f1JetCoeff N (k - a) Q) d' y' p' := by
      ext d' y' p'; rw [s7JetCoeff_ofCoeffs N k hk]
    rw [hIn, hAdd_sum (Finset.range (k + 1)) _ d q hq]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [hφ0.2.2.2.2.2.1 m n _ _ (hP a (by omega)) (hQ (k - a) (by omega)) d q hq]
    have hEa : f1JetCoeff N a (f1JetOfCoeffs N fun r => φ0 (f1JetCoeff N r P)) = φ0 (f1JetCoeff N a P) := by
      ext e y p; rw [s7JetCoeff_ofCoeffs N a (by omega)]
    have hEb : f1JetCoeff N (k - a) (f1JetOfCoeffs N fun r => φ0 (f1JetCoeff N r Q)) = φ0 (f1JetCoeff N (k - a) Q) := by
      ext e y p; rw [s7JetCoeff_ofCoeffs N (k - a) (by omega)]
    rw [hEa, hEb]
  · intro m P hP; rw [s7JetEqOn_iff_coeff]; intro k hk d q hq
    unfold f1JetExtend f1JetAdjoint
    rw [s7JetCoeff_ofCoeffs N k hk, s7JetCoeff_ofCoeffs N k hk]
    have h1 : f1JetCoeff N k (f1JetOfCoeffs N fun r => f1ZAdjoint m (f1JetCoeff N r P)) = f1ZAdjoint m (f1JetCoeff N k P) := by
      ext e y p; rw [s7JetCoeff_ofCoeffs N k hk]
    have h2 : f1JetCoeff N k (f1JetOfCoeffs N fun r => φ0 (f1JetCoeff N r P)) = φ0 (f1JetCoeff N k P) := by
      ext e y p; rw [s7JetCoeff_ofCoeffs N k hk]
    rw [h1, h2]; exact hφ0.2.2.2.2.2.2 m _ (hP k hk) d q hq

/-- Restrict `f4FamilyIsAnalytic` to an open conic subset `V ⊆ U`. -/
private theorem s7Family_restrict {m : ℤ} {D : Set ℂ} {U V : Set F1PhasePt} {B : ℂ → F1ZSym}
    (hV : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U)
    (hB : f4FamilyIsAnalytic m D U B) : f4FamilyIsAnalytic m D V B :=
  ⟨⟨hB.1.1, hV, hVc, fun a ha d hd q hq => hB.1.2.2.2.1 a ha d hd q (hVU hq),
    fun r => ⟨fun x hx => (hB.1.2.2.2.2 r).1 x ⟨hx.1, hVU hx.2⟩,
      fun a ha q hq => (hB.1.2.2.2.2 r).2 a ha q (hVU hq)⟩⟩,
   fun S K hS hSD hK hKV => hB.2 S K hS hSD hK (hKV.trans hVU)⟩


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

private theorem s7Jet_right_inv_of_left_inv (hFU : T_f_7_fund_unit_v1)
    {N : ℕ} {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {L R : F1JetSym N}
    (hL : ∀ r ≤ N, f1ZIsAnalytic (N : ℤ) U (f1JetCoeff N r L))
    (hR : ∀ r ≤ N, f1ZIsAnalytic (N : ℤ) U (f1JetCoeff N r R))
    (hR0 : f1ZEqOn U (f1JetCoeff N 0 R) f1ZOne)
    (hLR : f1JetEqOn N U (f1JetProd N (N : ℤ) (N : ℤ) L R) (f1JetOne N)) :
    f1JetEqOn N U (f1JetProd N (N : ℤ) (N : ℤ) R L) (f1JetOne N) :=
  hFU.2.2.2.2.2.1 N U L R hU hUc hL hR hR0 hLR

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

private theorem s7EquivUnit_neg1 (hJE : T_f_7_jet_equiv_v1)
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
      (f1JetAdjoint N (N : ℤ) U_an) :=
  hJE.1 N U U_an X_an B_old hU hUc hX_A hX_id hX_skew hX_exp hB_A hB_id hB_skew hSame

private theorem s7Ad_normUnit_invariance (hJE : T_f_7_jet_equiv_v1)
    {N : ℕ} {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {W : F1JetSym N}
    (hW_A : ∀ r ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N r W))
    (hW_norm : f1JetIsNormalizedUnit N U W)
    (hW_unit : f1JetIsUnitary N 0 U W) :
    (∀ (m : ℤ) (Q : F1JetSym N), (∀ r ≤ N, f1ZIsAnalytic m U (f1JetCoeff N r Q)) →
      ∀ q ∈ U, f1JetPrincipal N m (f1JetAd N 0 m W (f1JetAdjoint N 0 W) Q) q = f1JetPrincipal N m Q q) ∧
    (∀ (Q : F1JetSym N), (∀ r ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N r Q)) →
      ∀ k ≤ N, f1ModFNeg2 U (f1JetCoeff N k (f1JetAd N 0 0 W (f1JetAdjoint N 0 W) Q)) (f1JetCoeff N k Q)) :=
  hJE.2.1 N U W hU hUc hW_A hW_norm hW_unit

private theorem s7ParamJet_leibniz_overlap (hJE : T_f_7_jet_equiv_v1)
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
        (f1JetExtend N φ0 (f4ParamJet N 0 Q))) :=
  hJE.2.2 N R_a D_src D_tgt φ0 E0 B φ_an m Q hRa hDsrc hDtgt hDctgt hφ0 hB hBskew hLeib hQ_FA

/-- Clause (4): Proposition F.7 Part 2 (`4a`, `4b`, `4c`, `4d`). -/
private theorem s7Clause4 (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1)
    (hF8 : T_f_8_relative_normalized_inner_v1) (hFU : T_f_7_fund_unit_v1) (hJE : T_f_7_jet_equiv_v1) :
    ∀ (ι : Type) (N : ℕ) (R_a : ℝ)
      (U : ι → Set F1PhasePt) (O_par O : ι → ι → Set F1PhasePt)
      (O3_par O3 : ι → ι → ι → Set F1PhasePt) (O4 : ι → ι → ι → ι → Set F1PhasePt)
      (φ0 : ι → ι → F1ZSym → F1ZSym) (E0 : ι → ι → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (B_an : ι → ι → ℂ → F1ZSym)
      (φ_an : ι → ι → ℂ → ℤ → F1ZSym → F1ZSym)
      (C_an : ι → ι → ι → ℂ → F1ZSym)
      (B_old : ι → ι → F1JetSym N),
      0 < R_a → f1IsRefHalfDensityAtlas U O O3 O4 φ0 E0 →
      (∀ i, U i ⊆ f1ConicSector) →
      (∀ i j, IsOpen (O_par i j) ∧ f1IsConic (O_par i j) ∧ O_par i j ⊆ U i ∧ O i j ⊆ O_par i j) →
      (∀ i j k, IsOpen (O3_par i j k) ∧ f1IsConic (O3_par i j k) ∧
        O3_par i j k ⊆ O_par i j ∧ O3_par i j k ⊆ O_par i k ∧ O3 i j k ⊆ O3_par i j k) →
      (∀ i j, f1IsLocalOpMap (U j) (O_par i j) (φ0 i j) (E0 i j)) →
      (∀ i j k, f1IsLocalOpMap (O j k) (O3_par i j k) (φ0 i j) (E0 i j)) →
      (∀ i j k, f1IsLocalOpMap (O3_par j k i) (O3 i j k) (φ0 i j) (E0 i j)) →
      (∀ i j k m P, f1ZIsAnalytic m (O_par k i) P →
        f1ZEqOn (O3 i j k) (φ0 i j (φ0 j k P)) (φ0 i k P)) →
      (∀ i j,
        f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_a) (O_par i j) (B_an i j) ∧
        (∀ a ∈ Metric.ball (0 : ℂ) R_a,
          f1ZEqOn (O_par i j) (f1ZAdjoint 1 (B_an i j a)) (f1ZSmul (-1) (B_an i j a)))) →
      (∀ i j,
        (∀ r ≤ N, f1ZIsAnalytic 1 (O i j) (f1JetCoeff N r (B_old i j))) ∧
        f1JetInIdeal N (O i j) (B_old i j) ∧
        f1JetEqOn N (O i j) (f1JetAdjoint N 1 (B_old i j)) (f1JetNeg N (B_old i j))) →
      (∀ i j m P, f1ZIsAnalytic m (U j) P →
        f4FamilyIsFormalAnalytic m (Metric.ball (0 : ℂ) R_a) (O i j) (fun a => φ_an i j a m P) ∧
        f1ZEqOn (O i j) (φ_an i j 0 m P) (φ0 i j P) ∧
        (∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ d : ℤ, d ≤ m → ∀ q ∈ O i j,
          HasDerivAt (fun τ => φ_an i j τ m P d q.1 q.2)
            (f1ZComm 1 m (B_an i j a) (φ_an i j a m P) d q.1 q.2) a)) →
      (∀ i j m P, f1ZIsAnalytic m (O_par j i) P →
        f4FamilyIsFormalAnalytic m (Metric.ball (0 : ℂ) R_a) (O i j) (fun a => φ_an i j a m P) ∧
        f1ZEqOn (O i j) (φ_an i j 0 m P) (φ0 i j P) ∧
        (∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ d : ℤ, d ≤ m → ∀ q ∈ O i j,
          HasDerivAt (fun τ => φ_an i j τ m P d q.1 q.2)
            (f1ZComm 1 m (B_an i j a) (φ_an i j a m P) d q.1 q.2) a)) →
      (∀ i j k m P, f1ZIsAnalytic m (O j k) P →
        f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a) (O3_par i j k) (fun a => φ_an i j a m P) ∧
        f1ZEqOn (O3_par i j k) (φ_an i j 0 m P) (φ0 i j P) ∧
        (∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ d : ℤ, d ≤ m → ∀ q ∈ O3_par i j k,
          HasDerivAt (fun τ => φ_an i j τ m P d q.1 q.2)
            (f1ZComm 1 m (B_an i j a) (φ_an i j a m P) d q.1 q.2) a)) →
      (∀ i j k m (Q : ℂ → F1ZSym),
        f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a) (O3_par j k i) Q →
        f4FamilyIsFormalAnalytic m (Metric.ball (0 : ℂ) R_a) (O3 i j k)
          (fun a => φ_an i j a m (Q a)) ∧
        f1ZEqOn (O3 i j k) (φ_an i j 0 m (Q 0)) (φ0 i j (Q 0)) ∧
        (∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ d : ℤ, d ≤ m → ∀ q ∈ O3 i j k,
          HasDerivAt (fun τ => φ_an i j τ m (Q τ) d q.1 q.2)
            (f1ZComm 1 m (B_an i j a) (φ_an i j a m (Q a)) d q.1 q.2 +
              φ_an i j a m (fun e y p => deriv (fun τ => Q τ e y p) a) d q.1 q.2) a)) →
      (∀ i j k,
        f4FamilyIsFormalAnalytic 0 (Metric.ball (0 : ℂ) R_a) (O3 i j k) (C_an i j k) ∧
        f1ZEqOn (O3 i j k) (C_an i j k 0) f1ZOne ∧
        (∀ a ∈ Metric.ball (0 : ℂ) R_a,
          f1FirstUnitClass (O3 i j k) (C_an i j k a) ∧
          f1ZEqOn (O3 i j k) (f1ZProd 0 0 (f1ZAdjoint 0 (C_an i j k a)) (C_an i j k a)) f1ZOne ∧
          f1ZEqOn (O3 i j k) (f1ZProd 0 0 (C_an i j k a) (f1ZAdjoint 0 (C_an i j k a))) f1ZOne) ∧
        (∀ m P, f1ZIsAnalytic m (O_par k i) P → ∀ a ∈ Metric.ball (0 : ℂ) R_a,
          f1ZEqOn (O3 i j k) (φ_an i j a m (φ_an j k a m P))
            (f1ZProd m 0 (f1ZProd 0 m (C_an i j k a) (φ_an i k a m P))
              (f1ZAdjoint 0 (C_an i j k a))))) →
      (∀ i j (s : Fin 3), ∀ q ∈ O i j,
        let b_ij : ℕ → F1ZSym := fun k d y p =>
          ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => B_an i j a d y p) 0
        let U_ij : F1JetSym N := f4FiniteFundUnit N b_ij
        let Ys : F1JetSym N := f1JetOfCoeffs N fun k => if k = 0 then f1ZCoordY s else f1ZZero
        f1JetPrincipal N 0 (f1JetAd N N 0 U_ij (f1JetAdjoint N N U_ij) Ys) q =
          f1JetPrincipal N 0
            (f1JetAd N N 0 (f1JetExp N (B_old i j)) (f1JetExp N (f1JetNeg N (B_old i j))) Ys) q) →
      (∀ i j k,
        f1JetIsNormalizedUnit N (O3 i j k)
          (f1FiniteTripleUnit N (φ0 i j) (B_old i j) (B_old j k) (B_old i k))) →
      let b_an : ι → ι → ℕ → F1ZSym := fun i j k d y p =>
        ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => B_an i j a d y p) 0
      let U_an : ι → ι → F1JetSym N := fun i j => f4FiniteFundUnit N (b_an i j)
      let W : ι → ι → F1JetSym N := fun i j => f4FiniteEquivUnit N (U_an i j) (B_old i j)
      let φ_old : ι → ι → ℤ → F1JetSym N → F1JetSym N := fun i j =>
        f1FiniteOverlapMap N (φ0 i j) (B_old i j)
      let C_old : ι → ι → ι → F1JetSym N := fun i j k =>
        f1FiniteTripleUnit N (φ0 i j) (B_old i j) (B_old j k) (B_old i k)
      (∀ i j,
        (∀ r ≤ N, f1ZIsAnalytic 0 (O i j) (f1JetCoeff N r (W i j))) ∧
        f1JetIsNormalizedUnit N (O i j) (W i j) ∧
        f1JetIsUnitary N 0 (O i j) (W i j)) ∧
      (∀ i j m P, f1ZIsAnalytic m (U j) P →
        let P_const : F1JetSym N := f1JetOfCoeffs N fun k => if k = 0 then P else f1ZZero
        f1JetEqOn N (O i j) (f4ParamJet N 0 (fun a => φ_an i j a m P))
          (f1JetAd N 0 m (W i j) (f1JetAdjoint N 0 (W i j)) (φ_old i j m P_const))) ∧
      (∀ i j k,
        f1JetEqOn N (O3 i j k) (f4ParamJet N 0 (fun a => C_an i j k a))
          (f4FiniteTripleChange N (φ_old i j 0) (W i j) (W j k) (W i k) (C_old i j k))) ∧
      (∀ i j m P, f1ZIsAnalytic m (U j) P →
        let P_const : F1JetSym N := f1JetOfCoeffs N fun k => if k = 0 then P else f1ZZero
        ∀ q ∈ O i j,
          f1JetPrincipal N m (f4ParamJet N 0 (fun a => φ_an i j a m P)) q =
            f1JetPrincipal N m (φ_old i j m P_const) q) ∧
      (∀ i j G, f1ZIsAnalytic 0 (U j) G → f1FirstUnitClass (U j) G →
        let G_const : F1JetSym N := f1JetOfCoeffs N fun k => if k = 0 then G else f1ZZero
        ∀ k ≤ N,
          f1ModFNeg2 (O i j)
            (f1JetCoeff N k (f4ParamJet N 0 (fun a => φ_an i j a 0 G)))
            (f1JetCoeff N k (φ_old i j 0 G_const)) ∧
          f1ModFNeg2 (O i j)
            (f1JetCoeff N k (f1JetAd N 0 0 (W i j) (f1JetAdjoint N 0 (W i j)) G_const))
            (f1JetCoeff N k G_const)) := by
  intro ι N R_a U O_par O O3_par O3 O4 φ0 E0 B_an φ_an C_an B_old hRa hRef hUsec
    hOpar hO3par hφ0_Upar hφ0_O_O3par hφ0_O3par_O3 hRefCocycle_Opar hBan_par hBold
    hφU hφOpar hφO3par hφLeib hCan hSame hCold_norm b_an U_an W φ_old C_old
  have h1b := hF1.2.1
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hZP := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hCl3 := hFU.1
  have ha0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R_a := Metric.mem_ball_self hRa
  have hBan : ∀ i j,
      f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_a) (O i j) (B_an i j) ∧
      (∀ a ∈ Metric.ball (0 : ℂ) R_a,
        f1ZEqOn (O i j) (f1ZAdjoint 1 (B_an i j a)) (f1ZSmul (-1) (B_an i j a))) := fun i j =>
    ⟨s7Family_restrict (hRef.2.1 i j).1 (hRef.2.1 i j).2.1 (hOpar i j).2.2.2 (hBan_par i j).1,
     fun a ha d q hq => (hBan_par i j).2 a ha d q ((hOpar i j).2.2.2 hq)⟩
  -- Clause (3) on each `O_par i j` and `O i j`:
  have h3_ij_par : ∀ i j,
      (∀ k : ℕ, f1ZIsAnalytic 1 (O_par i j) (b_an i j k) ∧
        f1ZEqOn (O_par i j) (f1ZAdjoint 1 (b_an i j k)) (f1ZSmul (-1) (b_an i j k))) ∧
      (∀ r ≤ N, f1ZIsAnalytic (N : ℤ) (O_par i j) (f1JetCoeff N r (U_an i j))) := by
    intro i j
    have c3 := hCl3 N R_a (O_par i j) (B_an i j) hRa ((hOpar i j).2.2.1.trans (hUsec i))
      (hBan_par i j).1 (hBan_par i j).2
    exact ⟨c3.1, c3.2.1 1⟩
  have h3_ij : ∀ i j,
      (∀ k : ℕ, f1ZIsAnalytic 1 (O i j) (b_an i j k) ∧
        f1ZEqOn (O i j) (f1ZAdjoint 1 (b_an i j k)) (f1ZSmul (-1) (b_an i j k))) ∧
      (∀ r ≤ N, f1ZIsAnalytic (N : ℤ) (O i j) (f1JetCoeff N r (U_an i j))) ∧
      f1JetIsUnitary N (N : ℤ) (O i j) (U_an i j) ∧
      (∃ X_N : F1JetSym N,
        (∀ r ≤ N, f1ZIsAnalytic 1 (O i j) (f1JetCoeff N r X_N)) ∧
        f1JetInIdeal N (O i j) X_N ∧
        f1JetEqOn N (O i j) (f1JetAdjoint N 1 X_N) (f1JetNeg N X_N) ∧
        f1JetEqOn N (O i j) (f1JetExp N X_N) (U_an i j)) := by
    intro i j
    have c3 := hCl3 N R_a (O i j) (B_an i j) hRa ((hRef.2.1 i j).2.2.trans (hUsec i)) (hBan i j).1 (hBan i j).2
    exact ⟨c3.1, c3.2.1 1, c3.2.2.2.2.1 1, c3.2.2.2.2.2.1⟩
  -- Equivalence unit properties on `O i j` from `s7EquivUnit_neg1`:
  have hW_ij : ∀ i j,
      (∀ r ≤ N, f1ZIsAnalytic 0 (O i j) (f1JetCoeff N r (W i j))) ∧
      f1JetIsNormalizedUnit N (O i j) (W i j) ∧
      f1JetIsUnitary N 0 (O i j) (W i j) ∧
      f1JetEqOn N (O i j) (f1JetProd N 0 (N : ℤ) (W i j) (f1JetExp N (B_old i j))) (U_an i j) ∧
      f1JetEqOn N (O i j) (f1JetProd N (N : ℤ) 0 (f1JetExp N (f1JetNeg N (B_old i j))) (f1JetAdjoint N 0 (W i j)))
        (f1JetAdjoint N (N : ℤ) (U_an i j)) := by
    intro i j
    obtain ⟨X_N, hX_A, hX_id, hX_sk, hX_exp⟩ := (h3_ij i j).2.2.2
    exact s7EquivUnit_neg1 hJE (hRef.2.1 i j).1 (hRef.2.1 i j).2.1
      hX_A hX_id hX_sk hX_exp (hBold i j).1 (hBold i j).2.1 (hBold i j).2.2 (hSame i j)
  -- (4a):
  have h4a : ∀ i j,
      (∀ r ≤ N, f1ZIsAnalytic 0 (O i j) (f1JetCoeff N r (W i j))) ∧
      f1JetIsNormalizedUnit N (O i j) (W i j) ∧
      f1JetIsUnitary N 0 (O i j) (W i j) := fun i j => ⟨(hW_ij i j).1, (hW_ij i j).2.1, (hW_ij i j).2.2.1⟩
  -- (4b): Conjugation `f4ParamJet N 0 (φ_an i j · m P) = Ad(W i j)(φ_old i j m P_const)` on `O i j`:
  have h4b : ∀ i j m P, f1ZIsAnalytic m (U j) P →
      let P_const : F1JetSym N := f1JetOfCoeffs N fun k => if k = 0 then P else f1ZZero
      f1JetEqOn N (O i j) (f4ParamJet N 0 (fun a => φ_an i j a m P))
        (f1JetAd N 0 m (W i j) (f1JetAdjoint N 0 (W i j)) (φ_old i j m P_const)) := by
    intro i j m P hP P_const
    have hO := hRef.2.1 i j
    have c3 := hCl3 N R_a (O i j) (B_an i j) hRa (hO.2.2.trans (hUsec i)) (hBan i j).1 (hBan i j).2
    have hφP := hφU i j m P hP
    have hφ0P_A : f1ZIsAnalytic m (O i j) (φ0 i j P) := ((hRef.2.2.2.2.1 i j).2.2.2.2.1 m P hP).1
    have hJet_Uan := c3.2.2.2.2.2.2 m (φ0 i j P) (fun a => φ_an i j a m P) hφ0P_A hφP.1 hφP.2.1 hφP.2.2
    -- Identify `f1JetExtend N (φ0 i j) P_const` with `const (φ0 i j P)` on `O i j`:
    have hExtP_eq : f1JetEqOn N (O i j) (f1JetExtend N (φ0 i j) P_const)
        (f1JetOfCoeffs N fun k => if k = 0 then φ0 i j P else f1ZZero) := by
      rw [s7JetEqOn_iff_coeff]; intro k hk d q hq
      unfold f1JetExtend P_const; rw [s7JetCoeff_ofCoeffs N k hk, s7JetCoeff_ofCoeffs N k hk]
      have hCk : f1JetCoeff N k (f1JetOfCoeffs N fun r => if r = 0 then P else f1ZZero) =
          if k = 0 then P else f1ZZero := by ext e y p; rw [s7JetCoeff_ofCoeffs N k hk]
      rw [hCk]; split_ifs
      · rfl
      · have h0 : f1ZEqOn (U j) f1ZZero (f1ZSmul 0 f1ZOne) := fun _ _ _ => by simp [f1ZZero, f1ZSmul]
        rw [(hRef.2.2.2.2.1 i j).1 _ _ h0 d q hq, (hRef.2.2.2.2.1 i j).2.2.2.1 0 f1ZOne d q hq]
        simp [f1ZSmul, f1ZZero]
    -- Show `φ_old i j m P_const` is `f1ZIsAnalytic m (O i j)` via `hBCH.2.2.1`:
    have hQ0_A : ∀ r ≤ N, f1ZIsAnalytic m (O i j)
        (f1JetCoeff N r (f1JetOfCoeffs N fun k => if k = 0 then φ0 i j P else f1ZZero)) := fun r hr => by
      have hEq : f1JetCoeff N r (f1JetOfCoeffs N fun k => if k = 0 then φ0 i j P else f1ZZero) =
          if r = 0 then φ0 i j P else f1ZZero := by ext e y p; rw [s7JetCoeff_ofCoeffs N r hr]
      rw [hEq]; split_ifs
      · exact hφ0P_A
      · exact hZA.1 (O i j) hO.1 hO.2.1 m
    have hExtP_A : ∀ r ≤ N, f1ZIsAnalytic m (O i j) (f1JetCoeff N r (f1JetExtend N (φ0 i j) P_const)) :=
      fun r hr => hZA.2.2.2.2.2.2.2.2.2.1 (O i j) m _ _ (hQ0_A r hr)
        (fun e z hz => ((s7JetEqOn_iff_coeff N (O i j) _ _).mp hExtP_eq r hr e z hz).symm)
    have hAdB := hBCH.2.2.1.1 N m (O i j) hO.1 hO.2.1 (B_old i j) (f1JetExtend N (φ0 i j) P_const)
      (hBold i j).1 (hBold i j).2.1 hExtP_A
    have hφold_A : ∀ r ≤ N, f1ZIsAnalytic m (O i j) (f1JetCoeff N r (φ_old i j m P_const)) := by
      have hSumA := hBCH.1.2.2.2.2.2.2.2.2.2.2 ℕ (Finset.range (N + 1)) N m (O i j) hO.1 hO.2.1 _ fun l _ a ha => by
        have hEq : f1JetCoeff N a (fun d y p => ((l.factorial : ℂ))⁻¹ •
              (fun X => f1JetSub N (f1JetProd N 1 m (B_old i j) X) (f1JetProd N m 1 X (B_old i j)))^[l]
                (f1JetExtend N (φ0 i j) P_const) d y p) =
            f1ZSmul ((l.factorial : ℂ))⁻¹ (f1JetCoeff N a
              ((fun X => f1JetSub N (f1JetProd N 1 m (B_old i j) X) (f1JetProd N m 1 X (B_old i j)))^[l]
                (f1JetExtend N (φ0 i j) P_const))) := by ext e y p; exact s7JetCoeff_smul N a _ _ e y p
        rw [hEq]; exact hZA.2.2.2.2.1 (O i j) m _ _ ((hAdB.1 l).1 a ha)
      exact fun r hr => hZA.2.2.2.2.2.2.2.2.2.1 (O i j) m _ _ (hSumA r hr)
        (fun e z hz => ((s7JetEqOn_iff_coeff N (O i j) _ _).mp hAdB.2 r hr e z hz).symm)
    -- Reassociate `Ad(W)(Ad(exp B_old)(ExtP)) = Ad(W ∘ exp B_old)(ExtP) = Ad(U_an)(Q0)`!
    have hEB_A := hBCH.2.1.2.2.1 N (O i j) hO.1 hO.2.1 (B_old i j) (hBold i j).1 (hBold i j).2.1
    have hEnB_A := hBCH.2.1.2.2.1 N (O i j) hO.1 hO.2.1 (f1JetNeg N (B_old i j))
      (fun r hr => by
        have hEq : f1JetCoeff N r (f1JetNeg N (B_old i j)) = f1ZSmul (-1) (f1JetCoeff N r (B_old i j)) := by
          ext e y p; rw [s7JetCoeff_neg]; simp [f1ZSmul]
        rw [hEq]; exact hZA.2.2.2.2.1 (O i j) 1 _ _ ((hBold i j).1 r hr))
      (fun d q hq => by rw [s7JetCoeff_neg, (hBold i j).2.1 d q hq, neg_zero])
    have hW_A := (hW_ij i j).1
    have hWadj_A := hBCH.1.2.2.2.2.2.2.2.2.1 N 0 (O i j) (W i j) hW_A
    have hUan_A := (h3_ij i j).2.1
    have hUanAdj_A := hBCH.1.2.2.2.2.2.2.2.2.1 N (N : ℤ) (O i j) (U_an i j) hUan_A
    have hEBP_A := hBCH.1.2.2.2.2.2.2.2.1 N (N : ℤ) m (O i j) hO.1 hO.2.1 _ _ hEB_A hExtP_A
    have hφold_NA := hBCH.1.2.2.2.2.2.2.2.1 N ((N : ℤ) + m) (N : ℤ) (O i j) hO.1 hO.2.1 _ _ hEBP_A hEnB_A
    intro d q hq
    rw [hJet_Uan d q hq]
    symm
    change f1JetProd N (0 + m) 0 (f1JetProd N 0 m (W i j) (φ_old i j m P_const)) (f1JetAdjoint N 0 (W i j)) d q.1 q.2 = _
    have hL1 : f1JetEqOn N (O i j)
        (f1JetProd N (0 + m) 0 (f1JetProd N 0 m (W i j) (φ_old i j m P_const)) (f1JetAdjoint N 0 (W i j)))
        (f1JetProd N (0 + ((N : ℤ) + m + (N : ℤ))) 0
          (f1JetProd N 0 ((N : ℤ) + m + (N : ℤ)) (W i j) (φ_old i j m P_const)) (f1JetAdjoint N 0 (W i j))) := fun e z hz => by
      rw [← hBCH.1.2.1 N (O i j) hO.1 (0 + m) (0 + ((N : ℤ) + m + (N : ℤ))) 0 0 (by omega) le_rfl
        _ _ (hBCH.1.2.2.2.2.2.2.2.1 N 0 m (O i j) hO.1 hO.2.1 _ _ hW_A hφold_A) hWadj_A e z hz]
      exact hBCH.1.1 N (O i j) hO.1 _ 0 _ _ _ _
        (fun e' z' hz' => (hBCH.1.2.1 N (O i j) hO.1 0 0 m ((N : ℤ) + m + (N : ℤ)) le_rfl (by omega) _ _ hW_A hφold_A e' z' hz').symm)
        (fun _ _ _ => rfl) e z hz
    rw [hL1 d q hq,
      hBCH.1.2.2.1 N (O i j) hO.1 hO.2.1 0 ((N : ℤ) + m + (N : ℤ)) 0 (W i j) (φ_old i j m P_const) (f1JetAdjoint N 0 (W i j))
        hW_A hφold_NA hWadj_A d q hq]
    dsimp only [φ_old, f1FiniteOverlapMap, f1JetAd]
    rw [hBCH.1.1 N (O i j) hO.1 0 ((N : ℤ) + m + (N : ℤ) + 0) _ _ _ _ (fun _ _ _ => rfl)
        (fun e' z' hz' => hBCH.1.2.2.1 N (O i j) hO.1 hO.2.1 ((N : ℤ) + m) (N : ℤ) 0 _ _ _ hEBP_A hEnB_A hWadj_A e' z' hz') d q hq,
      show ((N : ℤ) + m + (N : ℤ) + 0) = ((N : ℤ) + m) + ((N : ℤ) + 0) by ring,
      ← hBCH.1.2.2.1 N (O i j) hO.1 hO.2.1 0 ((N : ℤ) + m) ((N : ℤ) + 0) _ _ _ hW_A hEBP_A
        (hBCH.1.2.2.2.2.2.2.2.1 N (N : ℤ) 0 (O i j) hO.1 hO.2.1 _ _ hEnB_A hWadj_A) d q hq,
      hBCH.1.1 N (O i j) hO.1 (0 + ((N : ℤ) + m)) ((N : ℤ) + 0) _ _ _ _
        (fun e' z' hz' => (hBCH.1.2.2.1 N (O i j) hO.1 hO.2.1 0 (N : ℤ) m _ _ _ hW_A hEB_A hExtP_A e' z' hz').symm)
        (fun _ _ _ => rfl) d q hq,
      show (0 + ((N : ℤ) + m)) = (0 + (N : ℤ)) + m by ring]
    have hStepL : f1JetEqOn N (O i j)
        (f1JetProd N (0 + (N : ℤ)) m (f1JetProd N 0 (N : ℤ) (W i j) (f1JetExp N (B_old i j))) (f1JetExtend N (φ0 i j) P_const))
        (f1JetProd N (N : ℤ) m (U_an i j) (f1JetOfCoeffs N fun k => if k = 0 then φ0 i j P else f1ZZero)) := fun e z hz => by
      rw [hBCH.1.1 N (O i j) hO.1 (0 + (N : ℤ)) m _ (U_an i j) _ _ (hW_ij i j).2.2.2.1 hExtP_eq e z hz]
      exact hBCH.1.2.1 N (O i j) hO.1 (N : ℤ) (0 + (N : ℤ)) m m (by omega) le_rfl _ _ hUan_A hQ0_A e z hz
    rw [hBCH.1.1 N (O i j) hO.1 ((0 + (N : ℤ)) + m) ((N : ℤ) + 0) _ _ _ (f1JetAdjoint N (N : ℤ) (U_an i j))
        hStepL (hW_ij i j).2.2.2.2 d q hq]
    exact hBCH.1.2.1 N (O i j) hO.1 ((N : ℤ) + m) ((0 + (N : ℤ)) + m) (N : ℤ) ((N : ℤ) + 0) (by omega) (by omega)
      _ _ (hBCH.1.2.2.2.2.2.2.2.1 N (N : ℤ) m (O i j) hO.1 hO.2.1 _ _ hUan_A hQ0_A) hUanAdj_A d q hq
  -- (4c): Exact triple change law `f4ParamJet N 0 (C_an i j k) = f4FiniteTripleChange ...` on `O3 i j k`:
  have h4c : ∀ i j k,
      f1JetEqOn N (O3 i j k) (f4ParamJet N 0 (fun a => C_an i j k a))
        (f4FiniteTripleChange N (φ_old i j 0) (W i j) (W j k) (W i k) (C_old i j k)) := by
    intro i j k
    have hO3 := hRef.2.2.1 i j k
    have hO3_open : IsOpen (O3 i j k) := hO3.1
    have hO3_conic : f1IsConic (O3 i j k) := hO3.2.1
    have hO3_ij : O3 i j k ⊆ O i j := hO3.2.2.1
    have hO3_ik : O3 i j k ⊆ O i k := hO3.2.2.2

    let L : F1JetSym N := f4ParamJet N 0 (fun a => C_an i j k a)
    let R : F1JetSym N := f4FiniteTripleChange N (φ_old i j 0) (W i j) (W j k) (W i k) (C_old i j k)
    have hRestr : ∀ {V1 V2 : Set F1PhasePt} {m : ℤ} {X : F1ZSym},
        IsOpen V1 → f1IsConic V1 → V1 ⊆ V2 → f1ZIsAnalytic m V2 X → f1ZIsAnalytic m V1 X :=
      fun hV1 hV1c hsub hX => ⟨fun d hd q hq => hX.1 d hd q (hsub hq), hV1, hV1c,
        fun r => ⟨fun q hq => (hX.2.2.2.1 r).1 q (hsub hq), fun q hq => (hX.2.2.2.1 r).2 q (hsub hq)⟩,
        fun K hK hKV => hX.2.2.2.2 K hK (hKV.trans hsub)⟩
    -- Analyticity, normalization, and unitarity of all 4 factors of `R` on `O3 i j k`:
    have hExt_jk := s7JetExtend_laws (N := N) (hRef.2.2.2.2.2.1 i j k)
    have hW_ij_A : ∀ r ≤ N, f1ZIsAnalytic 0 (O3 i j k) (f1JetCoeff N r (W i j)) :=
      fun r hr => hRestr hO3_open hO3_conic hO3_ij ((hW_ij i j).1 r hr)
    have hW_ik_A : ∀ r ≤ N, f1ZIsAnalytic 0 (O3 i j k) (f1JetCoeff N r (W i k)) :=
      fun r hr => hRestr hO3_open hO3_conic hO3_ik ((hW_ij i k).1 r hr)
    have hW_ik_adj_A := hBCH.1.2.2.2.2.2.2.2.2.1 N 0 (O3 i j k) (W i k) hW_ik_A
    have hBold_ij_A : ∀ r ≤ N, f1ZIsAnalytic 1 (O3 i j k) (f1JetCoeff N r (B_old i j)) :=
      fun r hr => hRestr hO3_open hO3_conic hO3_ij ((hBold i j).1 r hr)
    have hBold_ij_id : f1JetInIdeal N (O3 i j k) (B_old i j) := fun d q hq => (hBold i j).2.1 d q (hO3_ij hq)
    have hBold_ij_sk : f1JetEqOn N (O3 i j k) (f1JetAdjoint N 1 (B_old i j)) (f1JetNeg N (B_old i j)) :=
      fun d q hq => (hBold i j).2.2 d q (hO3_ij hq)
    have hBold_ik_A : ∀ r ≤ N, f1ZIsAnalytic 1 (O3 i j k) (f1JetCoeff N r (B_old i k)) :=
      fun r hr => hRestr hO3_open hO3_conic hO3_ik ((hBold i k).1 r hr)
    have hBold_ik_id : f1JetInIdeal N (O3 i j k) (B_old i k) := fun d q hq => (hBold i k).2.1 d q (hO3_ik hq)
    have hBold_ik_sk : f1JetEqOn N (O3 i j k) (f1JetAdjoint N 1 (B_old i k)) (f1JetNeg N (B_old i k)) :=
      fun d q hq => (hBold i k).2.2 d q (hO3_ik hq)
    have hEB_ij_A := hBCH.2.1.2.2.1 N (O3 i j k) hO3_open hO3_conic (B_old i j) hBold_ij_A hBold_ij_id
    have hEnB_ij_A := hBCH.2.1.2.2.1 N (O3 i j k) hO3_open hO3_conic (f1JetNeg N (B_old i j))
      (fun r hr => by
        have hEq : f1JetCoeff N r (f1JetNeg N (B_old i j)) = f1ZSmul (-1) (f1JetCoeff N r (B_old i j)) := by
          ext e y p; rw [s7JetCoeff_neg]; simp [f1ZSmul]
        rw [hEq]; exact hZA.2.2.2.2.1 (O3 i j k) 1 _ _ (hBold_ij_A r hr))
      (fun d q hq => by rw [s7JetCoeff_neg, hBold_ij_id d q hq, neg_zero])
    have hEnB_ik_A := hBCH.2.1.2.2.1 N (O3 i j k) hO3_open hO3_conic (f1JetNeg N (B_old i k))
      (fun r hr => by
        have hEq : f1JetCoeff N r (f1JetNeg N (B_old i k)) = f1ZSmul (-1) (f1JetCoeff N r (B_old i k)) := by
          ext e y p; rw [s7JetCoeff_neg]; simp [f1ZSmul]
        rw [hEq]; exact hZA.2.2.2.2.1 (O3 i j k) 1 _ _ (hBold_ik_A r hr))
      (fun d q hq => by rw [s7JetCoeff_neg, hBold_ik_id d q hq, neg_zero])
    have hEB_jk_A := hBCH.2.1.2.2.1 N (O j k) (hRef.2.1 j k).1 (hRef.2.1 j k).2.1 (B_old j k) (hBold j k).1 (hBold j k).2.1
    have hExtEB_jk_A := hExt_jk.2.1 (N : ℤ) (f1JetExp N (B_old j k)) hEB_jk_A
    have hExtW_jk_A := hExt_jk.2.1 0 (W j k) (hW_ij j k).1
    have hφoldW_A : ∀ r ≤ N, f1ZIsAnalytic 0 (O3 i j k) (f1JetCoeff N r (φ_old i j 0 (W j k))) := by
      have hAd := hBCH.2.2.1.1 N 0 (O3 i j k) hO3_open hO3_conic (B_old i j) (f1JetExtend N (φ0 i j) (W j k))
        hBold_ij_A hBold_ij_id hExtW_jk_A
      have hSumA := hBCH.1.2.2.2.2.2.2.2.2.2.2 ℕ (Finset.range (N + 1)) N 0 (O3 i j k) hO3_open hO3_conic _ fun l _ a ha => by
        have hEq : f1JetCoeff N a (fun d y p => ((l.factorial : ℂ))⁻¹ •
              (fun X => f1JetSub N (f1JetProd N 1 0 (B_old i j) X) (f1JetProd N 0 1 X (B_old i j)))^[l]
                (f1JetExtend N (φ0 i j) (W j k)) d y p) =
            f1ZSmul ((l.factorial : ℂ))⁻¹ (f1JetCoeff N a
              ((fun X => f1JetSub N (f1JetProd N 1 0 (B_old i j) X) (f1JetProd N 0 1 X (B_old i j)))^[l]
                (f1JetExtend N (φ0 i j) (W j k)))) := by ext e y p; exact s7JetCoeff_smul N a _ _ e y p
        rw [hEq]; exact hZA.2.2.2.2.1 (O3 i j k) 0 _ _ ((hAd.1 l).1 a ha)
      exact fun r hr => hZA.2.2.2.2.2.2.2.2.2.1 (O3 i j k) 0 _ _ (hSumA r hr)
        (fun e z hz => ((s7JetEqOn_iff_coeff N (O3 i j k) _ _).mp hAd.2 r hr e z hz).symm)
    have hCold_A : ∀ r ≤ N, f1ZIsAnalytic 0 (O3 i j k) (f1JetCoeff N r (C_old i j k)) := by
      have hNA : ∀ r ≤ N, f1ZIsAnalytic (2 * (N : ℤ) + (N : ℤ)) (O3 i j k) (f1JetCoeff N r (C_old i j k)) := by
        have hP1 := hBCH.1.2.2.2.2.2.2.2.1 N (N : ℤ) (N : ℤ) (O3 i j k) hO3_open hO3_conic _ _ hEB_ij_A hExtEB_jk_A
        have hP1' : ∀ r ≤ N, f1ZIsAnalytic (2 * (N : ℤ)) (O3 i j k)
            (f1JetCoeff N r (f1JetProd N (N : ℤ) (N : ℤ) (f1JetExp N (B_old i j)) (f1JetExtend N (φ0 i j) (f1JetExp N (B_old j k))))) :=
          fun r hr => by simpa only [two_mul] using hP1 r hr
        exact hBCH.1.2.2.2.2.2.2.2.1 N (2 * (N : ℤ)) (N : ℤ) (O3 i j k) hO3_open hO3_conic _ _ hP1' hEnB_ik_A
      exact fun r hr => s7ZIsAnalytic_of_filtration (by omega : (0 : ℤ) ≤ 2 * (N : ℤ) + (N : ℤ)) (hNA r hr)
        (fun d hd q hq => by
          have h0 := (hCold_norm i j k).1 d hd q hq
          unfold f1JetCoeff C_old; rw [h0, map_zero, Polynomial.coeff_zero])
    -- Simplify `R = U_an_ij ∘ φ0_ij(U_an_jk) ∘ U_an_ik^*` on `O3 i j k`:
    have hUan_ij_A : ∀ r ≤ N, f1ZIsAnalytic (N : ℤ) (O3 i j k) (f1JetCoeff N r (U_an i j)) :=
      fun r hr => hRestr hO3_open hO3_conic hO3_ij ((h3_ij i j).2.1 r hr)
    have hUan_ik_A : ∀ r ≤ N, f1ZIsAnalytic (N : ℤ) (O3 i j k) (f1JetCoeff N r (U_an i k)) :=
      fun r hr => hRestr hO3_open hO3_conic hO3_ik ((h3_ij i k).2.1 r hr)
    have hUan_ik_adj_A := hBCH.1.2.2.2.2.2.2.2.2.1 N (N : ℤ) (O3 i j k) (U_an i k) hUan_ik_A
    have hExtUan_jk_A := hExt_jk.2.1 (N : ℤ) (U_an j k) (h3_ij j k).2.1
    have hR_simp : f1JetEqOn N (O3 i j k) R
        (f1JetProd N ((N : ℤ) + (N : ℤ)) (N : ℤ)
          (f1JetProd N (N : ℤ) (N : ℤ) (U_an i j) (f1JetExtend N (φ0 i j) (U_an j k)))
          (f1JetAdjoint N (N : ℤ) (U_an i k))) := by
      -- Step 1: `W_ij ∘ φ_old_ij(W_jk) = U_an_ij ∘ φ0_ij(W_jk) ∘ exp(-B_old_ij)`:
      have hStep1 : f1JetEqOn N (O3 i j k)
          (f1JetProd N 0 0 (W i j) (φ_old i j 0 (W j k)))
          (f1JetProd N ((N : ℤ) + 0) (N : ℤ)
            (f1JetProd N (N : ℤ) 0 (U_an i j) (f1JetExtend N (φ0 i j) (W j k)))
            (f1JetExp N (f1JetNeg N (B_old i j)))) := fun d q hq => by
        have hEBW_A := hBCH.1.2.2.2.2.2.2.2.1 N (N : ℤ) 0 (O3 i j k) hO3_open hO3_conic _ _ hEB_ij_A hExtW_jk_A
        rw [← hBCH.1.2.1 N (O3 i j k) hO3_open 0 0 0 ((N : ℤ) + 0 + (N : ℤ)) le_rfl (by omega) _ _ hW_ij_A hφoldW_A d q hq]
        unfold φ_old f1FiniteOverlapMap f1JetAd
        rw [← hBCH.1.2.2.1 N (O3 i j k) hO3_open hO3_conic 0 ((N : ℤ) + 0) (N : ℤ) _ _ _ hW_ij_A hEBW_A hEnB_ij_A d q hq,
          hBCH.1.1 N (O3 i j k) hO3_open (0 + ((N : ℤ) + 0)) (N : ℤ) _ _ _ _
            (fun e z hz => (hBCH.1.2.2.1 N (O3 i j k) hO3_open hO3_conic 0 (N : ℤ) 0 _ _ _ hW_ij_A hEB_ij_A hExtW_jk_A e z hz).symm)
            (fun _ _ _ => rfl) d q hq,
          show (0 + ((N : ℤ) + 0)) = (0 + (N : ℤ)) + 0 by ring]
        have hL : f1JetEqOn N (O3 i j k)
            (f1JetProd N (0 + (N : ℤ)) 0 (f1JetProd N 0 (N : ℤ) (W i j) (f1JetExp N (B_old i j))) (f1JetExtend N (φ0 i j) (W j k)))
            (f1JetProd N (N : ℤ) 0 (U_an i j) (f1JetExtend N (φ0 i j) (W j k))) := fun e z hz => by
          rw [hBCH.1.1 N (O3 i j k) hO3_open (0 + (N : ℤ)) 0 _ (U_an i j) _ _
            (fun e' z' hz' => (hW_ij i j).2.2.2.1 e' z' (hO3_ij hz')) (fun _ _ _ => rfl) e z hz]
          exact hBCH.1.2.1 N (O3 i j k) hO3_open (N : ℤ) (0 + (N : ℤ)) 0 0 (by omega) le_rfl _ _ hUan_ij_A hExtW_jk_A e z hz
        rw [hBCH.1.1 N (O3 i j k) hO3_open ((0 + (N : ℤ)) + 0) (N : ℤ) _ _ _ _ hL (fun _ _ _ => rfl) d q hq]
        exact hBCH.1.2.1 N (O3 i j k) hO3_open ((N : ℤ) + 0) ((0 + (N : ℤ)) + 0) (N : ℤ) (N : ℤ) (by omega) le_rfl _ _
          (hBCH.1.2.2.2.2.2.2.2.1 N (N : ℤ) 0 (O3 i j k) hO3_open hO3_conic _ _ hUan_ij_A hExtW_jk_A) hEnB_ij_A d q hq
      -- Step 2: `(W_ij ∘ φ_old_ij(W_jk)) ∘ C_old_ijk = U_an_ij ∘ φ0_ij(U_an_jk) ∘ exp(-B_old_ik)`:
      have hStep2 : f1JetEqOn N (O3 i j k)
          (f1JetProd N 0 0 (f1JetProd N 0 0 (W i j) (φ_old i j 0 (W j k))) (C_old i j k))
          (f1JetProd N ((N : ℤ) + (N : ℤ)) (N : ℤ)
            (f1JetProd N (N : ℤ) (N : ℤ) (U_an i j) (f1JetExtend N (φ0 i j) (U_an j k)))
            (f1JetExp N (f1JetNeg N (B_old i k)))) := fun d q hq => by
        have hP0_A := hBCH.1.2.2.2.2.2.2.2.1 N 0 0 (O3 i j k) hO3_open hO3_conic _ _ hW_ij_A hφoldW_A
        have hUW_A := hBCH.1.2.2.2.2.2.2.2.1 N (N : ℤ) 0 (O3 i j k) hO3_open hO3_conic _ _ hUan_ij_A hExtW_jk_A
        have hC1_A : ∀ r ≤ N, f1ZIsAnalytic ((N : ℤ) + (N : ℤ)) (O3 i j k)
            (f1JetCoeff N r (f1JetProd N (N : ℤ) (N : ℤ) (f1JetExp N (B_old i j)) (f1JetExtend N (φ0 i j) (f1JetExp N (B_old j k))))) :=
          hBCH.1.2.2.2.2.2.2.2.1 N (N : ℤ) (N : ℤ) (O3 i j k) hO3_open hO3_conic _ _ hEB_ij_A hExtEB_jk_A
        have hCold_eq : f1JetEqOn N (O3 i j k) (C_old i j k)
            (f1JetProd N ((N : ℤ) + (N : ℤ)) (N : ℤ)
              (f1JetProd N (N : ℤ) (N : ℤ) (f1JetExp N (B_old i j)) (f1JetExtend N (φ0 i j) (f1JetExp N (B_old j k))))
              (f1JetExp N (f1JetNeg N (B_old i k)))) := fun e z hz => by
          unfold C_old f1FiniteTripleUnit; simp only [two_mul]
        have hMid1 : f1JetEqOn N (O3 i j k)
            (f1JetProd N ((N : ℤ) + (N : ℤ)) (N : ℤ)
              (f1JetProd N (N : ℤ) (N : ℤ) (f1JetExp N (f1JetNeg N (B_old i j))) (f1JetExp N (B_old i j)))
              (f1JetExtend N (φ0 i j) (f1JetExp N (B_old j k))))
            (f1JetExtend N (φ0 i j) (f1JetExp N (B_old j k))) := fun e z hz => by
          rw [hBCH.1.1 N (O3 i j k) hO3_open _ _ _ (f1JetOne N) _ _
              (hBCH.2.1.2.2.2.2.1 N (O3 i j k) hO3_open hO3_conic (B_old i j) hBold_ij_A hBold_ij_id) (fun _ _ _ => rfl) e z hz,
            hBCH.1.2.1 N (O3 i j k) hO3_open 0 ((N : ℤ) + (N : ℤ)) (N : ℤ) (N : ℤ) (by omega) le_rfl _ _
              (hBCH.1.2.2.2.2.2.2.2.2.2.1 N (O3 i j k) hO3_open hO3_conic) hExtEB_jk_A e z hz,
            hBCH.1.2.2.2.1 N (O3 i j k) hO3_open hO3_conic (N : ℤ) _ hExtEB_jk_A e z hz]
        have hInner : f1JetEqOn N (O3 i j k)
            (f1JetProd N (N : ℤ) (((N : ℤ) + (N : ℤ)) + (N : ℤ))
              (f1JetExp N (f1JetNeg N (B_old i j)))
              (f1JetProd N ((N : ℤ) + (N : ℤ)) (N : ℤ)
                (f1JetProd N (N : ℤ) (N : ℤ) (f1JetExp N (B_old i j)) (f1JetExtend N (φ0 i j) (f1JetExp N (B_old j k))))
                (f1JetExp N (f1JetNeg N (B_old i k)))))
            (f1JetProd N (N : ℤ) (N : ℤ) (f1JetExtend N (φ0 i j) (f1JetExp N (B_old j k)))
              (f1JetExp N (f1JetNeg N (B_old i k)))) := fun e z hz => by
          rw [← hBCH.1.2.2.1 N (O3 i j k) hO3_open hO3_conic (N : ℤ) ((N : ℤ) + (N : ℤ)) (N : ℤ) _ _ _ hEnB_ij_A hC1_A hEnB_ik_A e z hz,
            hBCH.1.1 N (O3 i j k) hO3_open ((N : ℤ) + ((N : ℤ) + (N : ℤ))) (N : ℤ) _ _ _ _
              (fun e' z' hz' => (hBCH.1.2.2.1 N (O3 i j k) hO3_open hO3_conic (N : ℤ) (N : ℤ) (N : ℤ) _ _ _ hEnB_ij_A hEB_ij_A hExtEB_jk_A e' z' hz').symm)
              (fun _ _ _ => rfl) e z hz,
            show (N : ℤ) + ((N : ℤ) + (N : ℤ)) = ((N : ℤ) + (N : ℤ)) + (N : ℤ) by ring,
            hBCH.1.1 N (O3 i j k) hO3_open (((N : ℤ) + (N : ℤ)) + (N : ℤ)) (N : ℤ) _ _ _ _ hMid1 (fun _ _ _ => rfl) e z hz]
          exact hBCH.1.2.1 N (O3 i j k) hO3_open (N : ℤ) _ (N : ℤ) (N : ℤ) (by omega) le_rfl _ _ hExtEB_jk_A hEnB_ik_A e z hz
        rw [← hBCH.1.2.1 N (O3 i j k) hO3_open 0 (((N : ℤ) + 0) + (N : ℤ)) 0 (((N : ℤ) + (N : ℤ)) + (N : ℤ))
            (by omega) (by omega) _ _ hP0_A hCold_A d q hq,
          hBCH.1.1 N (O3 i j k) hO3_open _ _ _ _ _ _ hStep1 hCold_eq d q hq,
          hBCH.1.2.2.1 N (O3 i j k) hO3_open hO3_conic ((N : ℤ) + 0) (N : ℤ) (((N : ℤ) + (N : ℤ)) + (N : ℤ))
            _ _ _ hUW_A hEnB_ij_A (hBCH.1.2.2.2.2.2.2.2.1 N ((N : ℤ) + (N : ℤ)) (N : ℤ) (O3 i j k) hO3_open hO3_conic _ _ hC1_A hEnB_ik_A) d q hq,
          hBCH.1.1 N (O3 i j k) hO3_open ((N : ℤ) + 0) _ _ _ _ _ (fun _ _ _ => rfl) hInner d q hq,
          hBCH.1.2.1 N (O3 i j k) hO3_open ((N : ℤ) + 0) ((N : ℤ) + 0) ((N : ℤ) + (N : ℤ)) _ le_rfl (by omega) _ _
            hUW_A (hBCH.1.2.2.2.2.2.2.2.1 N (N : ℤ) (N : ℤ) (O3 i j k) hO3_open hO3_conic _ _ hExtEB_jk_A hEnB_ik_A) d q hq,
          ← hBCH.1.2.2.1 N (O3 i j k) hO3_open hO3_conic ((N : ℤ) + 0) (N : ℤ) (N : ℤ) _ _ _ hUW_A hExtEB_jk_A hEnB_ik_A d q hq,
          hBCH.1.1 N (O3 i j k) hO3_open (((N : ℤ) + 0) + (N : ℤ)) (N : ℤ) _ _ _ _
            (fun e z hz => hBCH.1.2.2.1 N (O3 i j k) hO3_open hO3_conic (N : ℤ) 0 (N : ℤ) _ _ _ hUan_ij_A hExtW_jk_A hExtEB_jk_A e z hz)
            (fun _ _ _ => rfl) d q hq,
          show ((N : ℤ) + 0) + (N : ℤ) = (N : ℤ) + (0 + (N : ℤ)) by ring]
        have hWjk_prod : f1JetEqOn N (O3 i j k)
            (f1JetProd N 0 (N : ℤ) (f1JetExtend N (φ0 i j) (W j k)) (f1JetExtend N (φ0 i j) (f1JetExp N (B_old j k))))
            (f1JetExtend N (φ0 i j) (U_an j k)) := fun e z hz => by
          rw [← hExt_jk.2.2.1 0 (N : ℤ) (W j k) (f1JetExp N (B_old j k)) (hW_ij j k).1 hEB_jk_A e z hz]
          exact hExt_jk.1 _ _ (hW_ij j k).2.2.2.1 e z hz
        have hUjk_eq : f1JetEqOn N (O3 i j k)
            (f1JetProd N (N : ℤ) (0 + (N : ℤ)) (U_an i j)
              (f1JetProd N 0 (N : ℤ) (f1JetExtend N (φ0 i j) (W j k)) (f1JetExtend N (φ0 i j) (f1JetExp N (B_old j k)))))
            (f1JetProd N (N : ℤ) (N : ℤ) (U_an i j) (f1JetExtend N (φ0 i j) (U_an j k))) := fun e z hz => by
          rw [hBCH.1.1 N (O3 i j k) hO3_open (N : ℤ) (0 + (N : ℤ)) _ _ _ _ (fun _ _ _ => rfl) hWjk_prod e z hz]
          exact hBCH.1.2.1 N (O3 i j k) hO3_open (N : ℤ) (N : ℤ) (N : ℤ) (0 + (N : ℤ)) le_rfl (by omega) _ _
            hUan_ij_A hExtUan_jk_A e z hz
        rw [hBCH.1.1 N (O3 i j k) hO3_open _ (N : ℤ) _ _ _ _ hUjk_eq (fun _ _ _ => rfl) d q hq]
        exact hBCH.1.2.1 N (O3 i j k) hO3_open ((N : ℤ) + (N : ℤ)) _ (N : ℤ) (N : ℤ) (by omega) le_rfl _ _
          (hBCH.1.2.2.2.2.2.2.2.1 N (N : ℤ) (N : ℤ) (O3 i j k) hO3_open hO3_conic _ _ hUan_ij_A hExtUan_jk_A) hEnB_ik_A d q hq
      -- Step 3: Multiply on the right by `W_ik^*` using `exp(-B_old_ik) ∘ W_ik^* = U_an_ik^*`:
      intro d q hq
      have hP2_A := hBCH.1.2.2.2.2.2.2.2.1 N 0 0 (O3 i j k) hO3_open hO3_conic _ _
        (hBCH.1.2.2.2.2.2.2.2.1 N 0 0 (O3 i j k) hO3_open hO3_conic _ _ hW_ij_A hφoldW_A) hCold_A
      have hUU_A := hBCH.1.2.2.2.2.2.2.2.1 N (N : ℤ) (N : ℤ) (O3 i j k) hO3_open hO3_conic _ _ hUan_ij_A hExtUan_jk_A
      unfold R f4FiniteTripleChange
      rw [← hBCH.1.2.1 N (O3 i j k) hO3_open 0 (((N : ℤ) + (N : ℤ)) + (N : ℤ)) 0 0 (by omega) le_rfl _ _ hP2_A hW_ik_adj_A d q hq,
        hBCH.1.1 N (O3 i j k) hO3_open _ 0 _ _ _ _ hStep2 (fun _ _ _ => rfl) d q hq,
        hBCH.1.2.2.1 N (O3 i j k) hO3_open hO3_conic ((N : ℤ) + (N : ℤ)) (N : ℤ) 0 _ _ _ hUU_A hEnB_ik_A hW_ik_adj_A d q hq,
        hBCH.1.1 N (O3 i j k) hO3_open ((N : ℤ) + (N : ℤ)) ((N : ℤ) + 0) _ _ _ (f1JetAdjoint N (N : ℤ) (U_an i k))
          (fun _ _ _ => rfl) (fun e z hz => (hW_ij i k).2.2.2.2 e z (hO3_ik hz)) d q hq]
      exact hBCH.1.2.1 N (O3 i j k) hO3_open ((N : ℤ) + (N : ℤ)) ((N : ℤ) + (N : ℤ)) (N : ℤ) ((N : ℤ) + 0) le_rfl (by omega)
        _ _ hUU_A hUan_ik_adj_A d q hq
    -- `R` is `f1ZIsAnalytic 0 (O3 i j k)`, `f1JetIsNormalizedUnit`, `f1JetIsUnitary N 0`, and `R_0 = 1`:
    have hR_A0 : ∀ r ≤ N, f1ZIsAnalytic 0 (O3 i j k) (f1JetCoeff N r R) :=
      hBCH.1.2.2.2.2.2.2.2.1 N 0 0 (O3 i j k) hO3_open hO3_conic _ _
        (hBCH.1.2.2.2.2.2.2.2.1 N 0 0 (O3 i j k) hO3_open hO3_conic _ _
          (hBCH.1.2.2.2.2.2.2.2.1 N 0 0 (O3 i j k) hO3_open hO3_conic _ _ hW_ij_A hφoldW_A) hCold_A)
        hW_ik_adj_A
    have hR_adj_A0 := hBCH.1.2.2.2.2.2.2.2.2.1 N 0 (O3 i j k) R hR_A0
    have hR_unit : f1JetIsUnitary N 0 (O3 i j k) R := by
      -- Prove `R^* ∘ R = 1` and `R ∘ R^* = 1` via `hR_simp` (since `U_an_ij`, `φ0_ij(U_an_jk)`, `U_an_ik` are unitary at order `N`!):
      have hU_ij_u : f1JetIsUnitary N (N : ℤ) (O3 i j k) (U_an i j) :=
        ⟨fun d q hq => (h3_ij i j).2.2.1.1 d q (hO3_ij hq), fun d q hq => (h3_ij i j).2.2.1.2 d q (hO3_ij hq)⟩
      have hU_ik_u : f1JetIsUnitary N (N : ℤ) (O3 i j k) (U_an i k) :=
        ⟨fun d q hq => (h3_ij i k).2.2.1.1 d q (hO3_ik hq), fun d q hq => (h3_ij i k).2.2.1.2 d q (hO3_ik hq)⟩
      have hExtU_jk_u : f1JetIsUnitary N (N : ℤ) (O3 i j k) (f1JetExtend N (φ0 i j) (U_an j k)) := by
        have h1 : f1JetEqOn N (O3 i j k) (f1JetExtend N (φ0 i j) (f1JetOne N)) (f1JetOne N) := by
          rw [s7JetEqOn_iff_coeff]; intro a ha d q hq
          unfold f1JetExtend f1JetOne; rw [s7JetCoeff_ofCoeffs N a ha, s7JetCoeff_ofCoeffs N a ha]
          have hCa : f1JetCoeff N a (f1JetOfCoeffs N fun r => if r = 0 then f1ZOne else f1ZZero) =
              if a = 0 then f1ZOne else f1ZZero := by ext e y p; rw [s7JetCoeff_ofCoeffs N a ha]
          rw [hCa]; split_ifs
          · exact (hRef.2.2.2.2.2.1 i j k).2.1 d q hq
          · have hz : f1ZEqOn (O j k) f1ZZero (f1ZSmul 0 f1ZOne) := fun _ _ _ => by simp [f1ZZero, f1ZSmul]
            rw [(hRef.2.2.2.2.2.1 i j k).1 _ _ hz d q hq, (hRef.2.2.2.2.2.1 i j k).2.2.2.1 0 f1ZOne d q hq]
            simp [f1ZSmul, f1ZZero]
        have hUjk_adj_A := hBCH.1.2.2.2.2.2.2.2.2.1 N (N : ℤ) (O j k) (U_an j k) (h3_ij j k).2.1
        refine ⟨fun d q hq => ?_, fun d q hq => ?_⟩
        · rw [hBCH.1.1 N (O3 i j k) hO3_open (N : ℤ) (N : ℤ) _ _ _ _
              (fun e z hz => (hExt_jk.2.2.2 (N : ℤ) (U_an j k) (h3_ij j k).2.1 e z hz).symm) (fun _ _ _ => rfl) d q hq,
            ← hExt_jk.2.2.1 (N : ℤ) (N : ℤ) (f1JetAdjoint N (N : ℤ) (U_an j k)) (U_an j k) hUjk_adj_A (h3_ij j k).2.1 d q hq,
            hExt_jk.1 _ _ (h3_ij j k).2.2.1.1 d q hq, h1 d q hq]
        · rw [hBCH.1.1 N (O3 i j k) hO3_open (N : ℤ) (N : ℤ) _ _ _ _ (fun _ _ _ => rfl)
              (fun e z hz => (hExt_jk.2.2.2 (N : ℤ) (U_an j k) (h3_ij j k).2.1 e z hz).symm) d q hq,
            ← hExt_jk.2.2.1 (N : ℤ) (N : ℤ) (U_an j k) (f1JetAdjoint N (N : ℤ) (U_an j k)) (h3_ij j k).2.1 hUjk_adj_A d q hq,
            hExt_jk.1 _ _ (h3_ij j k).2.2.1.2 d q hq, h1 d q hq]
      have hUU_A := hBCH.1.2.2.2.2.2.2.2.1 N (N : ℤ) (N : ℤ) (O3 i j k) hO3_open hO3_conic _ _ hUan_ij_A hExtUan_jk_A
      have hRadj_simp : f1JetEqOn N (O3 i j k) (f1JetAdjoint N 0 R)
          (f1JetProd N (N : ℤ) ((N : ℤ) + (N : ℤ)) (U_an i k)
            (f1JetProd N (N : ℤ) (N : ℤ) (f1JetAdjoint N (N : ℤ) (f1JetExtend N (φ0 i j) (U_an j k)))
              (f1JetAdjoint N (N : ℤ) (U_an i j)))) := fun d q hq => by
        have hEqOrd : f1JetEqOn N (O3 i j k) (f1JetAdjoint N 0 R) (f1JetAdjoint N (((N : ℤ) + (N : ℤ)) + (N : ℤ)) R) := by
          rw [s7JetEqOn_iff_coeff]; intro a ha e z hz
          unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs N a ha, s7JetCoeff_ofCoeffs N a ha]
          exact ((h1b (O3 i j k) 0 (((N : ℤ) + (N : ℤ)) + (N : ℤ)) 0 0 _ f1ZOne (by omega) le_rfl (hR_A0 a ha)
            (hZA.2.1 (O3 i j k) hO3_open hO3_conic)).2.1 e z hz).symm
        have hEqCongr : f1JetEqOn N (O3 i j k) (f1JetAdjoint N (((N : ℤ) + (N : ℤ)) + (N : ℤ)) R)
            (f1JetAdjoint N (((N : ℤ) + (N : ℤ)) + (N : ℤ))
              (f1JetProd N ((N : ℤ) + (N : ℤ)) (N : ℤ)
                (f1JetProd N (N : ℤ) (N : ℤ) (U_an i j) (f1JetExtend N (φ0 i j) (U_an j k)))
                (f1JetAdjoint N (N : ℤ) (U_an i k)))) := by
          rw [s7JetEqOn_iff_coeff]; intro a ha e z hz
          unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs N a ha, s7JetCoeff_ofCoeffs N a ha]
          exact hZP.2.1 (O3 i j k) hO3_open hO3_conic _ _ _ ((s7JetEqOn_iff_coeff N (O3 i j k) _ _).mp hR_simp a ha) e z hz
        have hAdjAdj : f1JetEqOn N (O3 i j k) (f1JetAdjoint N (N : ℤ) (f1JetAdjoint N (N : ℤ) (U_an i k))) (U_an i k) := by
          rw [s7JetEqOn_iff_coeff]; intro a ha e z hz
          unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs N a ha]
          have hCa : f1JetCoeff N a (f1JetOfCoeffs N fun r => f1ZAdjoint (N : ℤ) (f1JetCoeff N r (U_an i k))) =
              f1ZAdjoint (N : ℤ) (f1JetCoeff N a (U_an i k)) := by ext e' y' p'; rw [s7JetCoeff_ofCoeffs N a ha]
          rw [hCa]
          change (if e ≤ (N : ℤ) then
              f1DropAdjoint (f1ToDrop (N : ℤ) (f1OfDrop (N : ℤ) (f1DropAdjoint (f1ToDrop (N : ℤ) (f1JetCoeff N a (U_an i k)))))) ((N : ℤ) - e).toNat z.1 z.2
            else 0) = f1JetCoeff N a (U_an i k) e z.1 z.2
          by_cases he : e ≤ (N : ℤ)
          · rw [ite_eq_left he]
            have hinv := (hF1.2.2.1 (O3 i j k) (N : ℤ) (N : ℤ) (f1ToDrop (N : ℤ) (f1JetCoeff N a (U_an i k)))
              (f1ToDrop (N : ℤ) (f1JetCoeff N a (U_an i k))) (hUan_ik_A a ha).2 (hUan_ik_A a ha).2).2.2.1 ((N : ℤ) - e).toNat z hz
            have hEqD : f1ToDrop (N : ℤ) (f1OfDrop (N : ℤ) (f1DropAdjoint (f1ToDrop (N : ℤ) (f1JetCoeff N a (U_an i k))))) =
                f1DropAdjoint (f1ToDrop (N : ℤ) (f1JetCoeff N a (U_an i k))) := by
              ext r y' p'; unfold f1ToDrop f1OfDrop; rw [ite_eq_left (by omega : (N : ℤ) - (r : ℤ) ≤ (N : ℤ)),
                show ((N : ℤ) - ((N : ℤ) - (r : ℤ))).toNat = r by omega]
            rw [hEqD, hinv]; unfold f1ToDrop; congr 1; omega
          · rw [ite_eq_right he]; exact ((hUan_ik_A a ha).1 e (by omega) z hz).symm
        rw [hEqOrd d q hq, hEqCongr d q hq,
          hBCH.1.2.2.2.2.2.2.1 N (O3 i j k) hO3_open hO3_conic ((N : ℤ) + (N : ℤ)) (N : ℤ) _ _ hUU_A hUan_ik_adj_A d q hq,
          hBCH.1.1 N (O3 i j k) hO3_open (N : ℤ) ((N : ℤ) + (N : ℤ)) _ _ _ _ hAdjAdj
            (hBCH.1.2.2.2.2.2.2.1 N (O3 i j k) hO3_open hO3_conic (N : ℤ) (N : ℤ) _ _ hUan_ij_A hExtUan_jk_A) d q hq]
      have hU_ij_adj_A := hBCH.1.2.2.2.2.2.2.2.2.1 N (N : ℤ) (O3 i j k) (U_an i j) hUan_ij_A
      have hExtU_jk_adj_A := hBCH.1.2.2.2.2.2.2.2.2.1 N (N : ℤ) (O3 i j k) _ hExtUan_jk_A
      have hUU_adj_A := hBCH.1.2.2.2.2.2.2.2.1 N (N : ℤ) (N : ℤ) (O3 i j k) hO3_open hO3_conic _ _ hExtU_jk_adj_A hU_ij_adj_A
      have hUU_unitL : f1JetEqOn N (O3 i j k)
          (f1JetProd N ((N : ℤ) + (N : ℤ)) ((N : ℤ) + (N : ℤ))
            (f1JetProd N (N : ℤ) (N : ℤ) (f1JetAdjoint N (N : ℤ) (f1JetExtend N (φ0 i j) (U_an j k)))
              (f1JetAdjoint N (N : ℤ) (U_an i j)))
            (f1JetProd N (N : ℤ) (N : ℤ) (U_an i j) (f1JetExtend N (φ0 i j) (U_an j k))))
          (f1JetOne N) := fun d q hq => by
        rw [hBCH.1.2.2.1 N (O3 i j k) hO3_open hO3_conic (N : ℤ) (N : ℤ) ((N : ℤ) + (N : ℤ)) _ _ _ hExtU_jk_adj_A hU_ij_adj_A hUU_A d q hq,
          hBCH.1.1 N (O3 i j k) hO3_open (N : ℤ) ((N : ℤ) + ((N : ℤ) + (N : ℤ))) _ _ _ _ (fun _ _ _ => rfl)
            (fun e z hz => (hBCH.1.2.2.1 N (O3 i j k) hO3_open hO3_conic (N : ℤ) (N : ℤ) (N : ℤ) _ _ _ hU_ij_adj_A hUan_ij_A hExtUan_jk_A e z hz).symm) d q hq]
        have hM : f1JetEqOn N (O3 i j k)
            (f1JetProd N ((N : ℤ) + (N : ℤ)) (N : ℤ) (f1JetProd N (N : ℤ) (N : ℤ) (f1JetAdjoint N (N : ℤ) (U_an i j)) (U_an i j))
              (f1JetExtend N (φ0 i j) (U_an j k))) (f1JetExtend N (φ0 i j) (U_an j k)) := fun e z hz => by
          rw [hBCH.1.1 N (O3 i j k) hO3_open _ _ _ (f1JetOne N) _ _ hU_ij_u.1 (fun _ _ _ => rfl) e z hz,
            hBCH.1.2.1 N (O3 i j k) hO3_open 0 _ (N : ℤ) (N : ℤ) (by omega) le_rfl _ _
              (hBCH.1.2.2.2.2.2.2.2.2.2.1 N (O3 i j k) hO3_open hO3_conic) hExtUan_jk_A e z hz,
            hBCH.1.2.2.2.1 N (O3 i j k) hO3_open hO3_conic (N : ℤ) _ hExtUan_jk_A e z hz]
        rw [show (N : ℤ) + ((N : ℤ) + (N : ℤ)) = ((N : ℤ) + (N : ℤ)) + (N : ℤ) by ring,
          hBCH.1.1 N (O3 i j k) hO3_open (N : ℤ) _ _ _ _ _ (fun _ _ _ => rfl) hM d q hq,
          hBCH.1.2.1 N (O3 i j k) hO3_open (N : ℤ) (N : ℤ) (N : ℤ) _ le_rfl (by omega) _ _ hExtU_jk_adj_A hExtUan_jk_A d q hq,
          hExtU_jk_u.1 d q hq]
      have hL_inv : f1JetEqOn N (O3 i j k) (f1JetProd N 0 0 (f1JetAdjoint N 0 R) R) (f1JetOne N) := fun d q hq => by
        rw [← hBCH.1.2.1 N (O3 i j k) hO3_open 0 ((N : ℤ) + ((N : ℤ) + (N : ℤ))) 0 (((N : ℤ) + (N : ℤ)) + (N : ℤ))
            (by omega) (by omega) _ _ hR_adj_A0 hR_A0 d q hq,
          hBCH.1.1 N (O3 i j k) hO3_open _ _ _ _ _ _ hRadj_simp hR_simp d q hq,
          hBCH.1.2.2.1 N (O3 i j k) hO3_open hO3_conic (N : ℤ) ((N : ℤ) + (N : ℤ)) (((N : ℤ) + (N : ℤ)) + (N : ℤ))
            _ _ _ hUan_ik_A hUU_adj_A (hBCH.1.2.2.2.2.2.2.2.1 N ((N : ℤ) + (N : ℤ)) (N : ℤ) (O3 i j k) hO3_open hO3_conic _ _ hUU_A hUan_ik_adj_A) d q hq,
          hBCH.1.1 N (O3 i j k) hO3_open (N : ℤ) (((N : ℤ) + (N : ℤ)) + (((N : ℤ) + (N : ℤ)) + (N : ℤ))) _ _ _ _ (fun _ _ _ => rfl)
            (fun e z hz => (hBCH.1.2.2.1 N (O3 i j k) hO3_open hO3_conic ((N : ℤ) + (N : ℤ)) ((N : ℤ) + (N : ℤ)) (N : ℤ) _ _ _ hUU_adj_A hUU_A hUan_ik_adj_A e z hz).symm) d q hq]
        have hM : f1JetEqOn N (O3 i j k)
            (f1JetProd N (((N : ℤ) + (N : ℤ)) + ((N : ℤ) + (N : ℤ))) (N : ℤ) _ (f1JetAdjoint N (N : ℤ) (U_an i k)))
            (f1JetAdjoint N (N : ℤ) (U_an i k)) := fun e z hz => by
          rw [hBCH.1.1 N (O3 i j k) hO3_open _ _ _ (f1JetOne N) _ _ hUU_unitL (fun _ _ _ => rfl) e z hz,
            hBCH.1.2.1 N (O3 i j k) hO3_open 0 _ (N : ℤ) (N : ℤ) (by omega) le_rfl _ _
              (hBCH.1.2.2.2.2.2.2.2.2.2.1 N (O3 i j k) hO3_open hO3_conic) hUan_ik_adj_A e z hz,
            hBCH.1.2.2.2.1 N (O3 i j k) hO3_open hO3_conic (N : ℤ) _ hUan_ik_adj_A e z hz]
        rw [show ((N : ℤ) + (N : ℤ)) + (((N : ℤ) + (N : ℤ)) + (N : ℤ)) = (((N : ℤ) + (N : ℤ)) + ((N : ℤ) + (N : ℤ))) + (N : ℤ) by ring,
          hBCH.1.1 N (O3 i j k) hO3_open (N : ℤ) _ _ _ _ _ (fun _ _ _ => rfl) hM d q hq,
          hBCH.1.2.1 N (O3 i j k) hO3_open (N : ℤ) (N : ℤ) (N : ℤ) _ le_rfl (by omega) _ _ hUan_ik_A hUan_ik_adj_A d q hq,
          hU_ik_u.2 d q hq]
      have hR_0_one_loc : f1ZEqOn (O3 i j k) (f1JetCoeff N 0 R) f1ZOne := by
        have hU0 : ∀ a b, f1JetCoeff N 0 (U_an a b) = f1ZOne := fun a b => by
          ext e y p; unfold U_an f4FiniteFundUnit f4FiniteFundUnitAt
          rw [s7JetCoeff_ofCoeffs N 0 (Nat.zero_le N)]; simp [f4FiniteFundCoeff, f1ZSmul]
        have hU0_adj : f1ZEqOn (O3 i j k) (f1JetCoeff N 0 (f1JetAdjoint N (N : ℤ) (U_an i k))) f1ZOne := fun d q hq => by
          unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs N 0 (Nat.zero_le N), hU0 i k]
          rw [(h1b (O3 i j k) 0 (N : ℤ) 0 0 f1ZOne f1ZOne (by omega) le_rfl
              (hZA.2.1 (O3 i j k) hO3_open hO3_conic) (hZA.2.1 (O3 i j k) hO3_open hO3_conic)).2.1 d q hq]
          exact s7ZAdjoint_one hF1 hO3_open hO3_conic d q hq
        have hExtU0 : f1ZEqOn (O3 i j k) (f1JetCoeff N 0 (f1JetExtend N (φ0 i j) (U_an j k))) f1ZOne := fun d q hq => by
          unfold f1JetExtend; rw [s7JetCoeff_ofCoeffs N 0 (Nat.zero_le N), hU0 j k]
          exact (hRef.2.2.2.2.2.1 i j k).2.1 d q hq
        intro d q hq
        rw [(s7JetEqOn_iff_coeff N (O3 i j k) _ _).mp hR_simp 0 (Nat.zero_le N) d q hq]
        unfold f1JetProd; rw [s7JetCoeff_ofCoeffs N 0 (Nat.zero_le N), Finset.sum_range_one, Nat.sub_zero]
        have hC0 : f1JetCoeff N 0 (f1JetOfCoeffs N fun k_1 d y p =>
              ∑ a ∈ Finset.range (k_1 + 1),
                f1ZProd (N : ℤ) (N : ℤ) (f1JetCoeff N a (U_an i j)) (f1JetCoeff N (k_1 - a) (f1JetExtend N (φ0 i j) (U_an j k))) d y p) =
            f1ZProd (N : ℤ) (N : ℤ) f1ZOne (f1JetCoeff N 0 (f1JetExtend N (φ0 i j) (U_an j k))) := by
          ext e y p; rw [s7JetCoeff_ofCoeffs N 0 (Nat.zero_le N), Finset.sum_range_one, Nat.sub_zero, hU0 i j]
        rw [hC0]
        have h1 : f1ZEqOn (O3 i j k)
            (f1ZProd (N : ℤ) (N : ℤ) f1ZOne (f1JetCoeff N 0 (f1JetExtend N (φ0 i j) (U_an j k)))) f1ZOne := fun e z hz => by
          rw [hZP.1 (O3 i j k) hO3_open (N : ℤ) (N : ℤ) f1ZOne f1ZOne _ f1ZOne (fun _ _ _ => rfl) hExtU0 e z hz,
            (h1b (O3 i j k) 0 (N : ℤ) 0 (N : ℤ) f1ZOne f1ZOne (by omega) (by omega)
              (hZA.2.1 (O3 i j k) hO3_open hO3_conic) (hZA.2.1 (O3 i j k) hO3_open hO3_conic)).1 e z hz,
            hZP.2.2.2.1 (O3 i j k) 0 f1ZOne (hZA.2.1 (O3 i j k) hO3_open hO3_conic) e z hz]
        rw [hZP.1 (O3 i j k) hO3_open ((N : ℤ) + (N : ℤ)) (N : ℤ) _ f1ZOne _ f1ZOne h1 hU0_adj d q hq,
          (h1b (O3 i j k) 0 ((N : ℤ) + (N : ℤ)) 0 (N : ℤ) f1ZOne f1ZOne (by omega) (by omega)
            (hZA.2.1 (O3 i j k) hO3_open hO3_conic) (hZA.2.1 (O3 i j k) hO3_open hO3_conic)).1 d q hq,
          hZP.2.2.2.1 (O3 i j k) 0 f1ZOne (hZA.2.1 (O3 i j k) hO3_open hO3_conic) d q hq]
      have hR_AN : ∀ r ≤ N, f1ZIsAnalytic (N : ℤ) (O3 i j k) (f1JetCoeff N r R) :=
        fun r hr => hZA.2.2.1 (O3 i j k) 0 (N : ℤ) (by omega) _ (hR_A0 r hr)
      have hR_adj_AN : ∀ r ≤ N, f1ZIsAnalytic (N : ℤ) (O3 i j k) (f1JetCoeff N r (f1JetAdjoint N 0 R)) :=
        fun r hr => hZA.2.2.1 (O3 i j k) 0 (N : ℤ) (by omega) _ (hR_adj_A0 r hr)
      have hL_inv_N : f1JetEqOn N (O3 i j k) (f1JetProd N (N : ℤ) (N : ℤ) (f1JetAdjoint N 0 R) R) (f1JetOne N) :=
        fun d q hq => (hBCH.1.2.1 N (O3 i j k) hO3_open 0 (N : ℤ) 0 (N : ℤ) (by omega) (by omega) _ _ hR_adj_A0 hR_A0 d q hq).trans (hL_inv d q hq)
      have hR_inv_N := s7Jet_right_inv_of_left_inv hFU hO3_open hO3_conic hR_adj_AN hR_AN hR_0_one_loc hL_inv_N
      have hR_inv : f1JetEqOn N (O3 i j k) (f1JetProd N 0 0 R (f1JetAdjoint N 0 R)) (f1JetOne N) :=
        fun d q hq => (hBCH.1.2.1 N (O3 i j k) hO3_open 0 (N : ℤ) 0 (N : ℤ) (by omega) (by omega) _ _ hR_A0 hR_adj_A0 d q hq).symm.trans (hR_inv_N d q hq)
      exact ⟨hL_inv, hR_inv⟩
    -- `R` is normalized (`R 0 = 1`) and `R_0 = 1` (at jet order `0`, since `U_an_0 = 1`):
    have hR_0_one : f1ZEqOn (O3 i j k) (f1JetCoeff N 0 R) f1ZOne := by
      have hU0 : ∀ a b, f1JetCoeff N 0 (U_an a b) = f1ZOne := fun a b => by
        ext e y p; unfold U_an f4FiniteFundUnit f4FiniteFundUnitAt
        rw [s7JetCoeff_ofCoeffs N 0 (Nat.zero_le N)]; simp [f4FiniteFundCoeff, f1ZSmul]
      have hU0_adj : f1ZEqOn (O3 i j k) (f1JetCoeff N 0 (f1JetAdjoint N (N : ℤ) (U_an i k))) f1ZOne := fun d q hq => by
        unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs N 0 (Nat.zero_le N), hU0 i k]
        rw [(h1b (O3 i j k) 0 (N : ℤ) 0 0 f1ZOne f1ZOne (by omega) le_rfl
            (hZA.2.1 (O3 i j k) hO3_open hO3_conic) (hZA.2.1 (O3 i j k) hO3_open hO3_conic)).2.1 d q hq]
        exact s7ZAdjoint_one hF1 hO3_open hO3_conic d q hq
      have hExtU0 : f1ZEqOn (O3 i j k) (f1JetCoeff N 0 (f1JetExtend N (φ0 i j) (U_an j k))) f1ZOne := fun d q hq => by
        unfold f1JetExtend; rw [s7JetCoeff_ofCoeffs N 0 (Nat.zero_le N), hU0 j k]
        exact (hRef.2.2.2.2.2.1 i j k).2.1 d q hq
      intro d q hq
      rw [(s7JetEqOn_iff_coeff N (O3 i j k) _ _).mp hR_simp 0 (Nat.zero_le N) d q hq]
      unfold f1JetProd; rw [s7JetCoeff_ofCoeffs N 0 (Nat.zero_le N), Finset.sum_range_one, Nat.sub_zero]
      have hC0 : f1JetCoeff N 0 (f1JetOfCoeffs N fun k_1 d y p =>
            ∑ a ∈ Finset.range (k_1 + 1),
              f1ZProd (N : ℤ) (N : ℤ) (f1JetCoeff N a (U_an i j)) (f1JetCoeff N (k_1 - a) (f1JetExtend N (φ0 i j) (U_an j k))) d y p) =
          f1ZProd (N : ℤ) (N : ℤ) f1ZOne (f1JetCoeff N 0 (f1JetExtend N (φ0 i j) (U_an j k))) := by
        ext e y p; rw [s7JetCoeff_ofCoeffs N 0 (Nat.zero_le N), Finset.sum_range_one, Nat.sub_zero, hU0 i j]
      rw [hC0]
      have h1 : f1ZEqOn (O3 i j k)
          (f1ZProd (N : ℤ) (N : ℤ) f1ZOne (f1JetCoeff N 0 (f1JetExtend N (φ0 i j) (U_an j k)))) f1ZOne := fun e z hz => by
        rw [hZP.1 (O3 i j k) hO3_open (N : ℤ) (N : ℤ) f1ZOne f1ZOne _ f1ZOne (fun _ _ _ => rfl) hExtU0 e z hz,
          (h1b (O3 i j k) 0 (N : ℤ) 0 (N : ℤ) f1ZOne f1ZOne (by omega) (by omega)
            (hZA.2.1 (O3 i j k) hO3_open hO3_conic) (hZA.2.1 (O3 i j k) hO3_open hO3_conic)).1 e z hz,
          hZP.2.2.2.1 (O3 i j k) 0 f1ZOne (hZA.2.1 (O3 i j k) hO3_open hO3_conic) e z hz]
      rw [hZP.1 (O3 i j k) hO3_open ((N : ℤ) + (N : ℤ)) (N : ℤ) _ f1ZOne _ f1ZOne h1 hU0_adj d q hq,
        (h1b (O3 i j k) 0 ((N : ℤ) + (N : ℤ)) 0 (N : ℤ) f1ZOne f1ZOne (by omega) (by omega)
          (hZA.2.1 (O3 i j k) hO3_open hO3_conic) (hZA.2.1 (O3 i j k) hO3_open hO3_conic)).1 d q hq,
        hZP.2.2.2.1 (O3 i j k) 0 f1ZOne (hZA.2.1 (O3 i j k) hO3_open hO3_conic) d q hq]
    have hR_pos0 : ∀ r ≤ N, r ≠ 0 → ∀ q ∈ O3 i j k, f1JetCoeff N r R 0 q.1 q.2 = 0 := by
      -- Since `W_ij`, `φ_old_ij(W_jk)`, `C_old_ijk`, `W_ik^*` all have degree-0 principal symbol `1`, `R 0 = 1`:
      have hOne_pr : ∀ (A B : F1JetSym N),
          (∀ q ∈ O3 i j k, A 0 q.1 q.2 = 1) → (∀ q ∈ O3 i j k, B 0 q.1 q.2 = 1) →
          ∀ q ∈ O3 i j k, f1JetProd N 0 0 A B 0 q.1 q.2 = 1 := by
        intro A B hA hB q hq
        rw [s7JetCoeff_one_iff]; intro a ha
        change f1JetCoeff N a (f1JetProd N 0 0 A B) 0 q.1 q.2 = _
        unfold f1JetProd; rw [s7JetCoeff_ofCoeffs N a ha]
        have hP0 : ∀ (X Y : F1ZSym), f1ZProd 0 0 X Y 0 q.1 q.2 = X 0 q.1 q.2 * Y 0 q.1 q.2 := fun X Y => by
          unfold f1ZProd f1OfDrop; rw [ite_eq_left (by omega : (0 : ℤ) ≤ 0 + 0), show (0 + 0 - 0 : ℤ).toNat = 0 by rfl]
          simp [f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop]
        have hA0 : ∀ r ≤ N, f1JetCoeff N r A 0 q.1 q.2 = if r = 0 then 1 else 0 :=
          fun r hr => (s7JetCoeff_one_iff N (A 0 q.1 q.2)).mp (hA q hq) r hr
        have hB0 : ∀ r ≤ N, f1JetCoeff N r B 0 q.1 q.2 = if r = 0 then 1 else 0 :=
          fun r hr => (s7JetCoeff_one_iff N (B 0 q.1 q.2)).mp (hB q hq) r hr
        simp_rw [hP0]
        by_cases ha0' : a = 0
        · subst ha0'; rw [Finset.sum_range_one, Nat.sub_zero, hA0 0 (Nat.zero_le N), hB0 0 (Nat.zero_le N)]; simp
        · rw [ite_eq_right ha0']; refine Finset.sum_eq_zero fun b hb => ?_
          have hba : b ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
          rw [hA0 b (by omega), hB0 (a - b) (by omega)]; split_ifs <;> [omega; simp; simp; simp]
      have hφW_0 : ∀ q ∈ O3 i j k, φ_old i j 0 (W j k) 0 q.1 q.2 = 1 := by
        intro q hq
        have hExtW0 : ∀ z ∈ O3 i j k, f1JetExtend N (φ0 i j) (W j k) 0 z.1 z.2 = 1 := fun z hz => by
          rw [s7JetCoeff_one_iff]; intro a ha
          change f1JetCoeff N a (f1JetExtend N (φ0 i j) (W j k)) 0 z.1 z.2 = _
          unfold f1JetExtend; rw [s7JetCoeff_ofCoeffs N a ha]
          have hPr := ((hRef.2.2.2.2.2.1 i j k).2.2.2.2.1 0 (f1JetCoeff N a (W j k)) ((hW_ij j k).1 a ha)).2 z hz
          change f1Principal 0 (φ0 i j (f1JetCoeff N a (W j k))) z = if a = 0 then 1 else 0
          rw [hPr]
          have hSub_fil : f1ZIsAnalytic (-1) (O j k) (f1ZSub (f1JetCoeff N a (W j k)) (f1ZSmul (if a = 0 then (1 : ℂ) else 0) f1ZOne)) := by
            have hA0 := hZA.2.2.2.2.2.1 (O j k) 0 (f1JetCoeff N a (W j k)) (f1ZSmul (if a = 0 then (1 : ℂ) else 0) f1ZOne)
              ((hW_ij j k).1 a ha)
              (hZA.2.2.2.2.1 (O j k) 0 (if a = 0 then (1 : ℂ) else 0) f1ZOne
                (hZA.2.1 (O j k) (hRef.2.1 j k).1 (hRef.2.1 j k).2.1))
            refine s7ZIsAnalytic_of_filtration (by omega : (-1 : ℤ) ≤ 0) hA0 fun e he u hu => ?_
            by_cases he0 : e = 0
            · subst he0; unfold f1ZSub f1ZSmul
              have h1 := (s7JetCoeff_one_iff N (W j k 0 u.1 u.2)).mp ((hW_ij j k).2.1.2 u hu) a ha
              change f1JetCoeff N a (W j k) 0 u.1 u.2 - _ = 0
              unfold f1JetCoeff; rw [h1]; simp [f1ZOne, f1OfDrop, f1DropOne]
            · exact hA0.1 e (by omega) u hu
          have hφSub := ((hRef.2.2.2.2.2.1 i j k).2.2.2.2.1 (-1) _ hSub_fil).1
          have hEqW : f1JetCoeff N a (W j k) =
              f1ZAdd (f1ZSmul (if a = 0 then (1 : ℂ) else 0) f1ZOne)
                (f1ZSub (f1JetCoeff N a (W j k)) (f1ZSmul (if a = 0 then (1 : ℂ) else 0) f1ZOne)) := by
            ext e y p; unfold f1ZAdd f1ZSub; ring
          have h0_res : φ0 i j (f1JetCoeff N a (W j k)) 0 z.1 z.2 = if a = 0 then 1 else 0 := by
            conv_lhs => rw [hEqW]
            rw [(hRef.2.2.2.2.2.1 i j k).2.2.1 _ _ 0 z hz]; unfold f1ZAdd
            rw [(hRef.2.2.2.2.2.1 i j k).2.2.2.1 _ f1ZOne 0 z hz, hφSub.1 0 (by omega) z hz, add_zero]
            unfold f1ZSmul; rw [(hRef.2.2.2.2.2.1 i j k).2.1 0 z hz]; simp [f1ZOne, f1OfDrop, f1DropOne]
          exact hPr.symm.trans h0_res
        have hAd := hBCH.2.2.1.1 N 0 (O3 i j k) hO3_open hO3_conic (B_old i j) (f1JetExtend N (φ0 i j) (W j k))
          hBold_ij_A hBold_ij_id hExtW_jk_A
        unfold φ_old f1FiniteOverlapMap
        rw [hAd.2 0 q hq]; dsimp only; rw [Finset.sum_eq_single 0]
        · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, Function.iterate_zero_apply]
          exact hExtW0 q hq
        · intro l _ hl0
          change ((l.factorial : ℂ))⁻¹ • f1JetPrincipal N 0
            ((fun X => f1JetSub N (f1JetProd N 1 0 (B_old i j) X) (f1JetProd N 0 1 X (B_old i j)))^[l]
              (f1JetExtend N (φ0 i j) (W j k))) q = 0
          rw [(hAd.1 l).2.2 q hq]
          obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl0
          rw [Function.iterate_succ_apply]
          have hP0 : ∀ w ∈ O3 i j k,
              f1JetPoissonStep N (f1JetPrincipal N 1 (B_old i j)) (f1JetPrincipal N 0 (f1JetExtend N (φ0 i j) (W j k))) w = 0 := by
            intro w hw
            unfold f1JetPoissonStep; refine Finset.sum_eq_zero fun a ha => ?_
            have haN : a ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            rw [show (∑ b ∈ Finset.range (a + 1), _) = (0 : ℂ) from Finset.sum_eq_zero fun b _ => ?_, zero_smul]
            have hEqc : Set.EqOn (fun u => (Amplitude.coefficientPolynomial N (f1JetPrincipal N 0 (f1JetExtend N (φ0 i j) (W j k)) u)).coeff (a - b))
                (fun _ => if a - b = 0 then 1 else 0) (O3 i j k) := fun u hu =>
              (s7JetCoeff_one_iff N (f1JetExtend N (φ0 i j) (W j k) 0 u.1 u.2)).mp (hExtW0 u hu) (a - b) (by omega)
            unfold f1Poisson; refine Finset.sum_eq_zero fun s _ => ?_
            have hdp : f1DP s (fun u => (Amplitude.coefficientPolynomial N (f1JetPrincipal N 0 (f1JetExtend N (φ0 i j) (W j k)) u)).coeff (a - b)) w = 0 := by
              unfold f1DP; rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) (Filter.eventually_of_mem (hO3_open.mem_nhds hw) hEqc)]; simp
            have hdy : f1DY s (fun u => (Amplitude.coefficientPolynomial N (f1JetPrincipal N 0 (f1JetExtend N (φ0 i j) (W j k)) u)).coeff (a - b)) w = 0 := by
              unfold f1DY; rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) (Filter.eventually_of_mem (hO3_open.mem_nhds hw) hEqc)]; simp
            rw [hdp, hdy]; ring
          have hZero_iter : ∀ n : ℕ, ∀ f : F1PhasePt → Amplitude.JetAlgebra N,
              (∀ w ∈ O3 i j k, f w = 0) → ∀ w ∈ O3 i j k,
                (f1JetPoissonStep N (f1JetPrincipal N 1 (B_old i j)))^[n] f w = 0 := by
            intro n; induction n with
            | zero => intro f hf w hw; exact hf w hw
            | succ n ihn =>
              intro f hf w hw; rw [Function.iterate_succ_apply]
              refine ihn (f1JetPoissonStep N (f1JetPrincipal N 1 (B_old i j)) f) (fun u hu => ?_) w hw
              unfold f1JetPoissonStep; refine Finset.sum_eq_zero fun a _ => ?_
              rw [show (∑ b ∈ Finset.range (a + 1), _) = (0 : ℂ) from Finset.sum_eq_zero fun b _ => ?_, zero_smul]
              have hEq0 : Set.EqOn (fun v => (Amplitude.coefficientPolynomial N (f v)).coeff (a - b)) (fun _ => 0) (O3 i j k) :=
                fun v hv => by dsimp only; rw [hf v hv, map_zero, Polynomial.coeff_zero]
              unfold f1Poisson; refine Finset.sum_eq_zero fun s _ => ?_
              have hdp : f1DP s (fun v => (Amplitude.coefficientPolynomial N (f v)).coeff (a - b)) u = 0 := by
                unfold f1DP; rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) (Filter.eventually_of_mem (hO3_open.mem_nhds hu) hEq0)]; simp
              have hdy : f1DY s (fun v => (Amplitude.coefficientPolynomial N (f v)).coeff (a - b)) u = 0 := by
                unfold f1DY; rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) (Filter.eventually_of_mem (hO3_open.mem_nhds hu) hEq0)]; simp
              rw [hdp, hdy]; ring
          rw [hZero_iter l' _ hP0 q hq, smul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) hnot
      have hWik_adj_0 : ∀ q ∈ O3 i j k, f1JetAdjoint N 0 (W i k) 0 q.1 q.2 = 1 := fun q hq => by
        rw [s7JetCoeff_one_iff]; intro a ha
        change f1JetCoeff N a (f1JetAdjoint N 0 (W i k)) 0 q.1 q.2 = _
        unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs N a ha]
        unfold f1ZAdjoint f1OfDrop; rw [ite_eq_left le_rfl, show (0 - 0 : ℤ).toNat = 0 by rfl]
        have h0 := (hF1.2.2.1 (O3 i j k) 0 0 (f1ToDrop 0 (f1JetCoeff N a (W i k))) (f1ToDrop 0 (f1JetCoeff N a (W i k)))
          (hW_ik_A a ha).2 (hW_ik_A a ha).2).2.2.2.2.1 q hq
        have h1 := (s7JetCoeff_one_iff N (W i k 0 q.1 q.2)).mp ((hW_ij i k).2.1.2 q (hO3_ik hq)) a ha
        exact (by simpa [f1ToDrop] using h0 : f1DropAdjoint (f1ToDrop 0 (f1JetCoeff N a (W i k))) 0 q.1 q.2 = f1JetCoeff N a (W i k) 0 q.1 q.2).trans h1
      have hR0 : ∀ q ∈ O3 i j k, R 0 q.1 q.2 = 1 :=
        hOne_pr _ _ (hOne_pr _ _ (hOne_pr _ _ (fun q hq => (hW_ij i j).2.1.2 q (hO3_ij hq)) hφW_0)
          (hCold_norm i j k).2) hWik_adj_0
      intro r hr hr0 q hq
      have h1 := (s7JetCoeff_one_iff N (R 0 q.1 q.2)).mp (hR0 q hq) r hr
      simpa [f1JetCoeff, hr0] using h1
    -- For each `s : Fin 3`, construct `Y_ik` (`(Y_ik)_0 = y_s`) such that `Ad(L)(Y_ik) = Ad(R)(Y_ik)` on `O3 i j k`:
    have hAd_LR : ∀ s : Fin 3, ∃ Y_ik : F1JetSym N,
        (∀ r ≤ N, f1ZIsAnalytic 0 (O3 i j k) (f1JetCoeff N r Y_ik)) ∧
        f1ZEqOn (O3 i j k) (f1JetCoeff N 0 Y_ik) (f1ZCoordY s) ∧
        f1JetEqOn N (O3 i j k) (f1JetAd N 0 0 L (f1JetAdjoint N 0 L) Y_ik)
          (f1JetAd N 0 0 R (f1JetAdjoint N 0 R) Y_ik) := by
      intro s
      let Ps : F1ZSym := φ0 k i (f1ZCoordY s)
      have hYs_Ui : f1ZIsAnalytic 0 (U i) (f1ZCoordY s) := s7CoordY_isAnalytic (hRef.1 i).1 (hRef.1 i).2 s
      have hPs_Opar : f1ZIsAnalytic 0 (O_par k i) Ps := ((hφ0_Upar k i).2.2.2.2.1 0 (f1ZCoordY s) hYs_Ui).1
      have hPs_Oki : f1ZIsAnalytic 0 (O k i) Ps :=
        hRestr (hRef.2.1 k i).1 (hRef.2.1 k i).2.1 (hOpar k i).2.2.2 hPs_Opar
      -- `Q a := φ_an j k a 0 Ps` on `O3_par j k i`:
      let Q : ℂ → F1ZSym := fun a => φ_an j k a 0 Ps
      have hQ_O3 := hφO3par j k i 0 Ps hPs_Oki
      have hO3jki := hO3par j k i
      have hQ_jet : f1JetEqOn N (O3_par j k i) (f4ParamJet N 0 Q)
          (f1JetAd N (N : ℤ) 0 (U_an j k) (f1JetAdjoint N (N : ℤ) (U_an j k))
            (f1JetOfCoeffs N fun r => if r = 0 then φ0 j k Ps else f1ZZero)) := by
        have hB_r := s7Family_restrict hO3jki.1 hO3jki.2.1 hO3jki.2.2.1 (hBan_par j k).1
        have hB_sk : ∀ a ∈ Metric.ball (0 : ℂ) R_a, f1ZEqOn (O3_par j k i) (f1ZAdjoint 1 (B_an j k a)) (f1ZSmul (-1) (B_an j k a)) :=
          fun a ha d q hq => (hBan_par j k).2 a ha d q (hO3jki.2.2.1 hq)
        have c3 := hCl3 N R_a (O3_par j k i) (B_an j k) hRa
          ((hO3jki.2.2.1.trans (hOpar j k).2.2.1).trans (hUsec j)) hB_r hB_sk
        have hφ0Ps_A := ((hφ0_O_O3par j k i).2.2.2.2.1 0 Ps hPs_Oki).1
        exact c3.2.2.2.2.2.2 0 (φ0 j k Ps) Q hφ0Ps_A hQ_O3.1.1 hQ_O3.2.1 hQ_O3.2.2
      have hQ_A : ∀ r ≤ N, f1ZIsAnalytic 0 (O3_par j k i) (f1JetCoeff N r (f4ParamJet N 0 Q)) := by
        have hb_jk_A : ∀ l, f1ZIsAnalytic 1 (O3_par j k i) (b_an j k l) :=
          fun l => hRestr hO3jki.1 hO3jki.2.1 hO3jki.2.2.1 ((h3_ij_par j k).1 l).1
        have hb_jk_sk : ∀ l, f1ZEqOn (O3_par j k i) (f1ZAdjoint 1 (b_an j k l)) (f1ZSmul (-1) (b_an j k l)) :=
          fun l d q hq => ((h3_ij_par j k).1 l).2 d q (hO3jki.2.2.1 hq)
        have hφ0Ps_A := ((hφ0_O_O3par j k i).2.2.2.2.1 0 Ps hPs_Oki).1
        have hAdEq := s7FundUnit_ad_eq_coeffs (N := N) hFU hO3jki.1 hO3jki.2.1 hb_jk_A hb_jk_sk hφ0Ps_A
        intro r hr
        have hEq : f1ZEqOn (O3_par j k i) (s7FundAdCoeff (b_an j k) 0 (φ0 j k Ps) r) (f1JetCoeff N r (f4ParamJet N 0 Q)) :=
          fun e z hz => by
            have h1 := (s7JetEqOn_iff_coeff N (O3_par j k i) _ _).mp hQ_jet r hr e z hz
            have h2 := (s7JetEqOn_iff_coeff N (O3_par j k i) _ _).mp hAdEq r hr e z hz
            rw [h1, h2, s7JetCoeff_ofCoeffs N r hr]
        exact hZA.2.2.2.2.2.2.2.2.2.1 (O3_par j k i) 0 _ _
          (s7FundAdCoeff_analytic hF1 hO3jki.1 hO3jki.2.1 hb_jk_A hφ0Ps_A r) hEq
      -- Apply `s7ParamJet_leibniz_overlap` on `O3_par j k i → O3 i j k`:
      have hφ0_4 : f1IsLocalOpMap (O3_par j k i) (O3 i j k) (φ0 i j) (E0 i j) := hφ0_O3par_O3 i j k
      have hLeib_eq := s7ParamJet_leibniz_overlap (N := N) hJE hRa hO3jki.1 hO3_open hO3_conic hφ0_4
        (s7Family_restrict hO3_open hO3_conic hO3_ij (hBan i j).1)
        (fun a ha d q hq => (hBan i j).2 a ha d q (hO3_ij hq))
        (fun Q' hQ' => hφLeib i j k 0 Q' hQ') hQ_O3.1
      -- `Y_ik := f4ParamJet N 0 (fun a => φ_an i k a 0 Ps)` on `O3 i j k ⊆ O i k` (from `O_par k i → O i k`):
      let Y_ik : F1JetSym N := f4ParamJet N 0 (fun a => φ_an i k a 0 Ps)
      have hYik_O := hφOpar i k 0 Ps hPs_Opar
      have hYik_FA : f4FamilyIsFormalAnalytic 0 (Metric.ball (0 : ℂ) R_a) (O3 i j k) (fun a => φ_an i k a 0 Ps) :=
        ⟨Metric.isOpen_ball, hO3_open, hO3_conic,
         fun a ha d hd q hq => hYik_O.1.2.2.2.1 a ha d hd q (hO3_ik hq),
         fun r => ⟨fun x hx => (hYik_O.1.2.2.2.2 r).1 x ⟨hx.1, hO3_ik hx.2⟩,
           fun a ha q hq => (hYik_O.1.2.2.2.2 r).2 a ha q (hO3_ik hq)⟩⟩
      have hYik_jet : f1JetEqOn N (O3 i j k) Y_ik
          (f1JetAd N (N : ℤ) 0 (U_an i k) (f1JetAdjoint N (N : ℤ) (U_an i k))
            (f1JetOfCoeffs N fun r => if r = 0 then f1ZCoordY s else f1ZZero)) := by
        have c3 := hCl3 N R_a (O3 i j k) (B_an i k) hRa
          ((hO3_ik.trans (hRef.2.1 i k).2.2).trans (hUsec i))
          (s7Family_restrict hO3_open hO3_conic hO3_ik (hBan i k).1)
          (fun a ha d q hq => (hBan i k).2 a ha d q (hO3_ik hq))
        have hInit : f1ZEqOn (O3 i j k) (φ_an i k 0 0 Ps) (f1ZCoordY s) := fun d q hq =>
          (hYik_O.2.1 d q (hO3_ik hq)).trans
            (hRef.2.2.2.2.2.2.2.2.2.2.1 i k 0 (f1ZCoordY s) hYs_Ui d q (hO3_ik hq))
        exact c3.2.2.2.2.2.2 0 (f1ZCoordY s) (fun a => φ_an i k a 0 Ps)
          (s7CoordY_isAnalytic hO3_open hO3_conic s) hYik_FA hInit
          (fun a ha d hd q hq => hYik_O.2.2 a ha d hd q (hO3_ik hq))
      have hYik_A : ∀ r ≤ N, f1ZIsAnalytic 0 (O3 i j k) (f1JetCoeff N r Y_ik) := by
        have hb_ik_A : ∀ l, f1ZIsAnalytic 1 (O3 i j k) (b_an i k l) :=
          fun l => hRestr hO3_open hO3_conic hO3_ik ((h3_ij i k).1 l).1
        have hb_ik_sk : ∀ l, f1ZEqOn (O3 i j k) (f1ZAdjoint 1 (b_an i k l)) (f1ZSmul (-1) (b_an i k l)) :=
          fun l d q hq => ((h3_ij i k).1 l).2 d q (hO3_ik hq)
        have hAdEq := s7FundUnit_ad_eq_coeffs (N := N) hFU hO3_open hO3_conic hb_ik_A hb_ik_sk
          (s7CoordY_isAnalytic hO3_open hO3_conic s)
        intro r hr
        have hEq : f1ZEqOn (O3 i j k) (s7FundAdCoeff (b_an i k) 0 (f1ZCoordY s) r) (f1JetCoeff N r Y_ik) :=
          fun e z hz => by
            have h1 := (s7JetEqOn_iff_coeff N (O3 i j k) _ _).mp hYik_jet r hr e z hz
            have h2 := (s7JetEqOn_iff_coeff N (O3 i j k) _ _).mp hAdEq r hr e z hz
            rw [h1, h2, s7JetCoeff_ofCoeffs N r hr]
        exact hZA.2.2.2.2.2.2.2.2.2.1 (O3 i j k) 0 _ _
          (s7FundAdCoeff_analytic hF1 hO3_open hO3_conic hb_ik_A (s7CoordY_isAnalytic hO3_open hO3_conic s) r) hEq
      have hYik_0 : f1ZEqOn (O3 i j k) (f1JetCoeff N 0 Y_ik) (f1ZCoordY s) := fun d q hq => by
        unfold Y_ik f4ParamJet; rw [s7JetCoeff_ofCoeffs N 0 (Nat.zero_le N)]
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero]
        exact (hYik_O.2.1 d q (hO3_ik hq)).trans
          (hRef.2.2.2.2.2.2.2.2.2.2.1 i k 0 (f1ZCoordY s) hYs_Ui d q (hO3_ik hq))
      -- From `hCan i j k` + `s7ParamJet_ZProd`/`ZAdjoint`, `f4ParamJet (φ_an i j (Q)) = Ad(L)(Y_ik)`:
      have hLHS_L : f1JetEqOn N (O3 i j k) (f4ParamJet N 0 (fun a => φ_an i j a 0 (Q a)))
          (f1JetAd N 0 0 L (f1JetAdjoint N 0 L) Y_ik) := by
        have hC_FA := (hCan i j k).1
        have hCadj_FA : f4FamilyIsFormalAnalytic 0 (Metric.ball (0 : ℂ) R_a) (O3 i j k)
            (fun a => f1ZAdjoint 0 (C_an i j k a)) := by
          let Lneg : ℂ × F1PhasePt →L[ℂ] ℂ × F1PhasePt :=
            (ContinuousLinearMap.fst ℂ ℂ F1PhasePt).prod
              (((ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod (-(ContinuousLinearMap.snd ℂ F1Coord F1Coord))).comp
                (ContinuousLinearMap.snd ℂ ℂ F1PhasePt))
          refine ⟨Metric.isOpen_ball, hO3_open, hO3_conic, fun a ha d hd q hq => by
            unfold f1ZAdjoint f1OfDrop; dsimp only; rw [ite_eq_right (by omega : ¬ d ≤ 0)], fun r => ⟨fun x hx => ?_, fun a ha q hq lam hlam => ?_⟩⟩
          · unfold f1ZAdjoint f1OfDrop; simp only [show (0 : ℤ) - (r : ℤ) ≤ 0 by omega, ↓reduceIte,
              show ((0 : ℤ) - ((0 : ℤ) - (r : ℤ))).toNat = r by omega]
            unfold f1DropAdjoint f1MultiSum
            refine Finset.analyticAt_fun_sum _ fun b _ => Finset.analyticAt_fun_sum _ fun a0 _ =>
              Finset.analyticAt_fun_sum _ fun a1 _ => ?_
            have hFneg : AnalyticOnNhd ℂ (fun y : ℂ × F1PhasePt => f1NegMom (fun z => C_an i j k y.1 (0 - (b : ℤ)) z.1 z.2) y.2)
                (Metric.ball 0 R_a ×ˢ O3 i j k) := fun y hy =>
              ((hC_FA.2.2.2.2 b).1 (Lneg y) ⟨hy.1, by simpa [Lneg] using hO3_conic y.2 hy.2 (-1) (by norm_num)⟩).comp (Lneg.analyticAt y)
            exact analyticAt_const.mul (s7JointIterP_analyticOnNhd _ Metric.isOpen_ball hO3_open
              (s7JointIterY_analyticOnNhd _ Metric.isOpen_ball hO3_open hFneg) x hx)
          · unfold f1ZPiece f1ZAdjoint f1OfDrop; simp only [show (0 : ℤ) - (r : ℤ) ≤ 0 by omega, ↓reduceIte,
              show ((0 : ℤ) - ((0 : ℤ) - (r : ℤ))).toNat = r by omega]
            have hC_r : ∀ b, AnalyticOnNhd ℂ (f1Piece (f1ToDrop 0 (C_an i j k a)) b) (O3 i j k) ∧
                f1IsHomog (0 - (b : ℤ)) (O3 i j k) (f1Piece (f1ToDrop 0 (C_an i j k a)) b) := fun b =>
              ⟨fun z hz => ((hC_FA.2.2.2.2 b).1 (a, z) ⟨ha, hz⟩).comp (f := fun v : F1PhasePt => (a, v)) (analyticAt_const.prod analyticAt_id),
                (hC_FA.2.2.2.2 b).2 a ha⟩
            -- Homogeneity of `f1DropAdjoint` at piece `r` (degree `0 - r`):
            have hHom_iter : ∀ (α : Fin 3 → ℕ) (d0 : ℤ) (f : F1PhasePt → ℂ),
                AnalyticOnNhd ℂ f (O3 i j k) → f1IsHomog d0 (O3 i j k) f →
                f1IsHomog (d0 - ((α 0 + α 1 + α 2 : ℕ) : ℤ)) (O3 i j k) (f1IterP α (f1IterY α f)) := by
              intro α d0 f hf hfh
              have hDY : ∀ (s0 : Fin 3) (d1 : ℤ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g (O3 i j k) → f1IsHomog d1 (O3 i j k) g →
                  f1IsHomog d1 (O3 i j k) (s7DirD (s7DirY s0) g) := by
                intro s0 d1 g hg hgh z hz c hc
                let M : F1PhasePt →L[ℂ] F1PhasePt := (ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod (c • ContinuousLinearMap.snd ℂ F1Coord F1Coord)
                have hcomp : HasFDerivAt (fun w => g (M w)) ((fderiv ℂ g (M z)).comp M) z :=
                  (hg (M z) (by simpa [M] using hO3_conic z hz c hc)).differentiableAt.hasFDerivAt.comp z M.hasFDerivAt
                have hEq : (fun w => g (M w)) =ᶠ[𝓝 z] fun w => c ^ d1 * g w :=
                  Filter.eventually_of_mem (hO3_open.mem_nhds hz) fun w hw => hgh w hw c hc
                have h2 : HasFDerivAt (fun w => g (M w)) (c ^ d1 • fderiv ℂ g z) z :=
                  ((hg z hz).differentiableAt.hasFDerivAt.const_mul (c ^ d1)).congr_of_eventuallyEq hEq
                have hfeq := hcomp.unique h2
                have hv := congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (s7DirY s0)) hfeq
                simpa [M, s7DirD, s7DirY] using hv
              have hDP : ∀ (s0 : Fin 3) (d1 : ℤ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g (O3 i j k) → f1IsHomog d1 (O3 i j k) g →
                  f1IsHomog (d1 - 1) (O3 i j k) (s7DirD (s7DirP s0) g) := by
                intro s0 d1 g hg hgh z hz c hc
                let M : F1PhasePt →L[ℂ] F1PhasePt := (ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod (c • ContinuousLinearMap.snd ℂ F1Coord F1Coord)
                have hcomp : HasFDerivAt (fun w => g (M w)) ((fderiv ℂ g (M z)).comp M) z :=
                  (hg (M z) (by simpa [M] using hO3_conic z hz c hc)).differentiableAt.hasFDerivAt.comp z M.hasFDerivAt
                have hEq : (fun w => g (M w)) =ᶠ[𝓝 z] fun w => c ^ d1 * g w :=
                  Filter.eventually_of_mem (hO3_open.mem_nhds hz) fun w hw => hgh w hw c hc
                have h2 : HasFDerivAt (fun w => g (M w)) (c ^ d1 • fderiv ℂ g z) z :=
                  ((hg z hz).differentiableAt.hasFDerivAt.const_mul (c ^ d1)).congr_of_eventuallyEq hEq
                have hfeq := hcomp.unique h2
                have hv := congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (s7DirP s0)) hfeq
                have hMv : M (s7DirP s0) = c • s7DirP s0 := by ext i <;> simp [M, s7DirP]
                simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hMv, map_smul] at hv
                have hpow : c ^ d1 = c * c ^ (d1 - 1) := by rw [zpow_sub_one₀ hc]; field_simp [hc]
                rw [hpow, mul_assoc] at hv
                exact mul_left_cancel₀ hc (by simpa [s7DirD, M] using hv)
              have hDY_it : ∀ (s0 : Fin 3) (n : ℕ) (d1 : ℤ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g (O3 i j k) → f1IsHomog d1 (O3 i j k) g →
                  f1IsHomog d1 (O3 i j k) ((s7DirD (s7DirY s0))^[n] g) := by
                intro s0 n; induction n with
                | zero => intro _ _ _ h; exact h
                | succ n ihn => intro d1 g hg hgh; rw [Function.iterate_succ_apply]; exact ihn d1 _ (s7DirD_analyticOnNhd _ hg) (hDY s0 d1 g hg hgh)
              have hDP_it : ∀ (s0 : Fin 3) (n : ℕ) (d1 : ℤ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g (O3 i j k) → f1IsHomog d1 (O3 i j k) g →
                  f1IsHomog (d1 - (n : ℤ)) (O3 i j k) ((s7DirD (s7DirP s0))^[n] g) := by
                intro s0 n; induction n with
                | zero => intro _ _ _ h; simpa using h
                | succ n ihn =>
                  intro d1 g hg hgh; rw [Function.iterate_succ_apply]
                  have h := ihn (d1 - 1) _ (s7DirD_analyticOnNhd _ hg) (hDP s0 d1 g hg hgh)
                  simpa only [show d1 - 1 - (n : ℤ) = d1 - ((n + 1 : ℕ) : ℤ) by push_cast; ring] using h
              have hgY : AnalyticOnNhd ℂ (f1IterY α f) (O3 i j k) :=
                s7DirD_iter_analyticOnNhd _ _ (s7DirD_iter_analyticOnNhd _ _ (s7DirD_iter_analyticOnNhd _ _ hf))
              have hghY : f1IsHomog d0 (O3 i j k) (f1IterY α f) :=
                hDY_it 2 (α 2) d0 _ (s7DirD_iter_analyticOnNhd _ _ (s7DirD_iter_analyticOnNhd _ _ hf))
                  (hDY_it 1 (α 1) d0 _ (s7DirD_iter_analyticOnNhd _ _ hf) (hDY_it 0 (α 0) d0 f hf hfh))
              have hres := hDP_it 2 (α 2) (d0 - (α 0 : ℤ) - (α 1 : ℤ)) _
                (s7DirD_iter_analyticOnNhd _ _ (s7DirD_iter_analyticOnNhd _ _ hgY))
                (hDP_it 1 (α 1) (d0 - (α 0 : ℤ)) _ (s7DirD_iter_analyticOnNhd _ _ hgY)
                  (hDP_it 0 (α 0) d0 _ hgY hghY))
              unfold f1IterP; simp only [s7DP_eq]
              simpa only [show d0 - (α 0 : ℤ) - (α 1 : ℤ) - (α 2 : ℤ) = d0 - ((α 0 + α 1 + α 2 : ℕ) : ℤ) by push_cast; ring] using hres
            unfold f1DropAdjoint f1MultiSum
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b hb => ?_
            have hbr : b ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a0 ha0 => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a1 ha1 => ?_
            have ha0' := Finset.mem_range.mp ha0; have ha1' := Finset.mem_range.mp ha1
            set α : Fin 3 → ℕ := ![a0, a1, r - b - a0 - a1]
            have hNeg_a : AnalyticOnNhd ℂ (f1NegMom (f1Piece (f1ToDrop 0 (C_an i j k a)) b)) (O3 i j k) := fun z hz => by
              let M : F1PhasePt →L[ℂ] F1PhasePt := (ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod (-(ContinuousLinearMap.snd ℂ F1Coord F1Coord))
              exact ((hC_r b).1 (M z) (by simpa [M] using hO3_conic z hz (-1) (by norm_num))).comp (M.analyticAt z)
            have hNeg_h : f1IsHomog (0 - (b : ℤ)) (O3 i j k) (f1NegMom (f1Piece (f1ToDrop 0 (C_an i j k a)) b)) := fun z hz c hc => by
              have h1 := (hC_r b).2 (z.1, -z.2) (by simpa using hO3_conic z hz (-1) (by norm_num)) c hc
              simpa [f1NegMom, smul_neg] using h1
            have hh := hHom_iter α (0 - (b : ℤ)) _ hNeg_a hNeg_h q hq lam hlam
            have hdeg : (0 : ℤ) - (b : ℤ) - ((α 0 + α 1 + α 2 : ℕ) : ℤ) = 0 - (r : ℤ) := by
              simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
            rw [hdeg] at hh; dsimp only; rw [show ((q.1, lam • q.2).1, (q.1, lam • q.2).2) = (q.1, lam • q.2) from rfl,
              show (q.1, q.2) = q from rfl, hh]; ring
        have hCY_FA : f4FamilyIsFormalAnalytic 0 (Metric.ball (0 : ℂ) R_a) (O3 i j k)
            (fun a => f1ZProd 0 0 (C_an i j k a) (φ_an i k a 0 Ps)) := by
          refine ⟨Metric.isOpen_ball, hO3_open, hO3_conic, fun a ha d hd q hq => by
            unfold f1ZProd f1OfDrop; dsimp only; rw [ite_eq_right (by omega : ¬ d ≤ 0 + 0)], fun r => ⟨fun x hx => ?_, fun a ha q hq lam hlam => ?_⟩⟩
          · unfold f1ZProd f1OfDrop; simp only [show (0 : ℤ) - (r : ℤ) ≤ 0 + 0 by omega, ↓reduceIte,
              show (0 + 0 - (0 - (r : ℤ))).toNat = r by omega]
            unfold f1DropProd f1MultiSum
            refine Finset.analyticAt_fun_sum _ fun a1 _ => Finset.analyticAt_fun_sum _ fun b1 _ =>
              Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a2 _ => ?_
            exact (analyticAt_const.mul (s7JointIterP_analyticOnNhd _ Metric.isOpen_ball hO3_open (hC_FA.2.2.2.2 a1).1 x hx)).mul
              (s7JointIterY_analyticOnNhd _ Metric.isOpen_ball hO3_open (hYik_FA.2.2.2.2 b1).1 x hx)
          · unfold f1ZPiece f1ZProd f1OfDrop; simp only [show (0 : ℤ) - (r : ℤ) ≤ 0 + 0 by omega, ↓reduceIte,
              show (0 + 0 - (0 - (r : ℤ))).toNat = r by omega]
            have hHom_Y : ∀ (α : Fin 3 → ℕ) (d0 : ℤ) (f : F1PhasePt → ℂ),
                AnalyticOnNhd ℂ f (O3 i j k) → f1IsHomog d0 (O3 i j k) f → f1IsHomog d0 (O3 i j k) (f1IterY α f) := by
              intro α d0 f hf hfh
              have hDY : ∀ (s0 : Fin 3) (d1 : ℤ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g (O3 i j k) → f1IsHomog d1 (O3 i j k) g →
                  f1IsHomog d1 (O3 i j k) (s7DirD (s7DirY s0) g) := by
                intro s0 d1 g hg hgh z hz c hc
                let M : F1PhasePt →L[ℂ] F1PhasePt := (ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod (c • ContinuousLinearMap.snd ℂ F1Coord F1Coord)
                have hcomp := (hg (M z) (by simpa [M] using hO3_conic z hz c hc)).differentiableAt.hasFDerivAt.comp z M.hasFDerivAt
                have h2 := ((hg z hz).differentiableAt.hasFDerivAt.const_mul (c ^ d1)).congr_of_eventuallyEq
                  (Filter.eventually_of_mem (hO3_open.mem_nhds hz) fun w hw => hgh w hw c hc)
                simpa [M, s7DirD, s7DirY] using congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (s7DirY s0)) (hcomp.unique h2)
              have hDY_it : ∀ (s0 : Fin 3) (n : ℕ) (d1 : ℤ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g (O3 i j k) → f1IsHomog d1 (O3 i j k) g →
                  f1IsHomog d1 (O3 i j k) ((s7DirD (s7DirY s0))^[n] g) := by
                intro s0 n; induction n with
                | zero => intro _ _ _ h; exact h
                | succ n ihn => intro d1 g hg hgh; rw [Function.iterate_succ_apply]; exact ihn d1 _ (s7DirD_analyticOnNhd _ hg) (hDY s0 d1 g hg hgh)
              exact hDY_it 2 (α 2) d0 _ (s7DirD_iter_analyticOnNhd _ _ (s7DirD_iter_analyticOnNhd _ _ hf))
                (hDY_it 1 (α 1) d0 _ (s7DirD_iter_analyticOnNhd _ _ hf) (hDY_it 0 (α 0) d0 f hf hfh))
            have hHom_P : ∀ (α : Fin 3 → ℕ) (d0 : ℤ) (f : F1PhasePt → ℂ),
                AnalyticOnNhd ℂ f (O3 i j k) → f1IsHomog d0 (O3 i j k) f →
                f1IsHomog (d0 - ((α 0 + α 1 + α 2 : ℕ) : ℤ)) (O3 i j k) (f1IterP α f) := by
              intro α d0 f hf hfh
              have hDP : ∀ (s0 : Fin 3) (d1 : ℤ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g (O3 i j k) → f1IsHomog d1 (O3 i j k) g →
                  f1IsHomog (d1 - 1) (O3 i j k) (s7DirD (s7DirP s0) g) := by
                intro s0 d1 g hg hgh z hz c hc
                let M : F1PhasePt →L[ℂ] F1PhasePt := (ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod (c • ContinuousLinearMap.snd ℂ F1Coord F1Coord)
                have hcomp := (hg (M z) (by simpa [M] using hO3_conic z hz c hc)).differentiableAt.hasFDerivAt.comp z M.hasFDerivAt
                have h2 := ((hg z hz).differentiableAt.hasFDerivAt.const_mul (c ^ d1)).congr_of_eventuallyEq
                  (Filter.eventually_of_mem (hO3_open.mem_nhds hz) fun w hw => hgh w hw c hc)
                have hv := congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (s7DirP s0)) (hcomp.unique h2)
                have hMv : M (s7DirP s0) = c • s7DirP s0 := by ext i <;> simp [M, s7DirP]
                simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hMv, map_smul] at hv
                have hpow : c ^ d1 = c * c ^ (d1 - 1) := by rw [zpow_sub_one₀ hc]; field_simp [hc]
                rw [hpow, mul_assoc] at hv
                exact mul_left_cancel₀ hc (by simpa [s7DirD, M] using hv)
              have hDP_it : ∀ (s0 : Fin 3) (n : ℕ) (d1 : ℤ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g (O3 i j k) → f1IsHomog d1 (O3 i j k) g →
                  f1IsHomog (d1 - (n : ℤ)) (O3 i j k) ((s7DirD (s7DirP s0))^[n] g) := by
                intro s0 n; induction n with
                | zero => intro _ _ _ h; simpa using h
                | succ n ihn =>
                  intro d1 g hg hgh; rw [Function.iterate_succ_apply]
                  have h := ihn (d1 - 1) _ (s7DirD_analyticOnNhd _ hg) (hDP s0 d1 g hg hgh)
                  simpa only [show d1 - 1 - (n : ℤ) = d1 - ((n + 1 : ℕ) : ℤ) by push_cast; ring] using h
              have hres := hDP_it 2 (α 2) (d0 - (α 0 : ℤ) - (α 1 : ℤ)) _
                (s7DirD_iter_analyticOnNhd _ _ (s7DirD_iter_analyticOnNhd _ _ hf))
                (hDP_it 1 (α 1) (d0 - (α 0 : ℤ)) _ (s7DirD_iter_analyticOnNhd _ _ hf) (hDP_it 0 (α 0) d0 f hf hfh))
              unfold f1IterP; simp only [s7DP_eq]
              simpa only [show d0 - (α 0 : ℤ) - (α 1 : ℤ) - (α 2 : ℤ) = d0 - ((α 0 + α 1 + α 2 : ℕ) : ℤ) by push_cast; ring] using hres
            unfold f1DropProd f1MultiSum
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a1 ha1 => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b1 hb1 => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a0 ha0 => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a2 ha2 => ?_
            have ha1' := Finset.mem_range.mp ha1; have hb1' := Finset.mem_range.mp hb1
            have ha0' := Finset.mem_range.mp ha0; have ha2' := Finset.mem_range.mp ha2
            set α : Fin 3 → ℕ := ![a0, a2, r - a1 - b1 - a0 - a2]
            have hP1 := hHom_P α (0 - (a1 : ℤ)) (f1Piece (f1ToDrop 0 (C_an i j k a)) a1)
              (fun z hz => ((hC_FA.2.2.2.2 a1).1 (a, z) ⟨ha, hz⟩).comp (f := fun v : F1PhasePt => (a, v)) (analyticAt_const.prod analyticAt_id))
              ((hC_FA.2.2.2.2 a1).2 a ha) q hq lam hlam
            have hY1 := hHom_Y α (0 - (b1 : ℤ)) (f1Piece (f1ToDrop 0 (φ_an i k a 0 Ps)) b1)
              (fun z hz => ((hYik_FA.2.2.2.2 b1).1 (a, z) ⟨ha, hz⟩).comp (f := fun v : F1PhasePt => (a, v)) (analyticAt_const.prod analyticAt_id))
              ((hYik_FA.2.2.2.2 b1).2 a ha) q hq lam hlam
            dsimp only; rw [show ((q.1, lam • q.2).1, (q.1, lam • q.2).2) = (q.1, lam • q.2) from rfl,
              show (q.1, q.2) = q from rfl, hP1, hY1]
            have hexp : lam ^ ((0 : ℤ) - (a1 : ℤ) - ((α 0 + α 1 + α 2 : ℕ) : ℤ)) * lam ^ ((0 : ℤ) - (b1 : ℤ)) = lam ^ ((0 : ℤ) - (r : ℤ)) := by
              rw [← zpow_add₀ hlam]; congr 1
              simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
            calc _ = ((f1MultiFact α : ℂ))⁻¹ * (lam ^ ((0 : ℤ) - (a1 : ℤ) - ((α 0 + α 1 + α 2 : ℕ) : ℤ)) * lam ^ ((0 : ℤ) - (b1 : ℤ))) *
                  f1IterP α (f1Piece (f1ToDrop 0 (C_an i j k a)) a1) q * f1IterY α (f1Piece (f1ToDrop 0 (φ_an i k a 0 Ps)) b1) q := by ring
              _ = _ := by rw [hexp]; ring
        intro d q hq
        rw [s7ParamJet_congr hRa N (fun a ha => (hCan i j k).2.2.2 0 Ps hPs_Opar a ha) d q hq,
          s7ParamJet_ZProd hFU hRa hO3_open N 0 0 _ _ hCY_FA hCadj_FA d q hq]
        unfold f1JetAd
        exact hBCH.1.1 N (O3 i j k) hO3_open 0 0 _ _ _ _
          (s7ParamJet_ZProd hFU hRa hO3_open N 0 0 _ _ hC_FA hYik_FA)
          (s7ParamJet_ZAdjoint hFU hRa hO3_open hO3_conic N 0 _ hC_FA) d q hq
      -- Also `f4ParamJet (φ_an i j (Q)) = Ad(R)(Y_ik)` on `O3 i j k` via `hLeib_eq` + `hQ_jet` + `hYik_jet` + `hR_simp`!
      have hRHS_R : f1JetEqOn N (O3 i j k) (f4ParamJet N 0 (fun a => φ_an i j a 0 (Q a)))
          (f1JetAd N 0 0 R (f1JetAdjoint N 0 R) Y_ik) := by
        have hExt4 := s7JetExtend_laws (N := N) hφ0_4
        have hUjk_A3 : ∀ r ≤ N, f1ZIsAnalytic (N : ℤ) (O3_par j k i) (f1JetCoeff N r (U_an j k)) :=
          fun r hr => hRestr hO3jki.1 hO3jki.2.1 hO3jki.2.2.1 ((h3_ij_par j k).2 r hr)
        have hUjk_adj_A3 := hBCH.1.2.2.2.2.2.2.2.2.1 N (N : ℤ) (O3_par j k i) (U_an j k) hUjk_A3
        have hφ0Ps_A3 := ((hφ0_O_O3par j k i).2.2.2.2.1 0 Ps hPs_Oki).1
        have hC0_A3 : ∀ r ≤ N, f1ZIsAnalytic 0 (O3_par j k i)
            (f1JetCoeff N r (f1JetOfCoeffs N fun a => if a = 0 then φ0 j k Ps else f1ZZero)) := fun r hr => by
          have hEq : f1JetCoeff N r (f1JetOfCoeffs N fun a => if a = 0 then φ0 j k Ps else f1ZZero) =
              if r = 0 then φ0 j k Ps else f1ZZero := by ext e y p; rw [s7JetCoeff_ofCoeffs N r hr]
          rw [hEq]; split_ifs
          · exact hφ0Ps_A3
          · exact hZA.1 (O3_par j k i) hO3jki.1 hO3jki.2.1 0
        -- `f1JetExtend N (φ0 i j) (f4ParamJet N 0 Q) = Ad(φ0_ij(U_an j k))(const y_s)` on `O3 i j k`:
        let Ys_c : F1JetSym N := f1JetOfCoeffs N fun r => if r = 0 then f1ZCoordY s else f1ZZero
        have hYs_c_A : ∀ r ≤ N, f1ZIsAnalytic 0 (O3 i j k) (f1JetCoeff N r Ys_c) := fun r hr => by
          have hEq : f1JetCoeff N r Ys_c = if r = 0 then f1ZCoordY s else f1ZZero := by
            ext e y p; unfold Ys_c; rw [s7JetCoeff_ofCoeffs N r hr]
          rw [hEq]; split_ifs
          · exact s7CoordY_isAnalytic hO3_open hO3_conic s
          · exact hZA.1 (O3 i j k) hO3_open hO3_conic 0
        have hExtC0_eq : f1JetEqOn N (O3 i j k)
            (f1JetExtend N (φ0 i j) (f1JetOfCoeffs N fun r => if r = 0 then φ0 j k Ps else f1ZZero)) Ys_c := by
          rw [s7JetEqOn_iff_coeff]; intro r hr d q hq
          unfold f1JetExtend Ys_c; rw [s7JetCoeff_ofCoeffs N r hr, s7JetCoeff_ofCoeffs N r hr]
          have hCr : f1JetCoeff N r (f1JetOfCoeffs N fun a => if a = 0 then φ0 j k Ps else f1ZZero) =
              if r = 0 then φ0 j k Ps else f1ZZero := by ext e y p; rw [s7JetCoeff_ofCoeffs N r hr]
          rw [hCr]; split_ifs
          · exact (hRefCocycle_Opar i j k 0 Ps hPs_Opar d q hq).trans
              (hRef.2.2.2.2.2.2.2.2.2.2.1 i k 0 (f1ZCoordY s) hYs_Ui d q (hO3_ik hq))
          · have hz : f1ZEqOn (O3_par j k i) f1ZZero (f1ZSmul 0 f1ZOne) := fun _ _ _ => by simp [f1ZZero, f1ZSmul]
            rw [hφ0_4.1 _ _ hz d q hq, hφ0_4.2.2.2.1 0 f1ZOne d q hq]; simp [f1ZSmul, f1ZZero]
        have hExtQ_eq : f1JetEqOn N (O3 i j k) (f1JetExtend N (φ0 i j) (f4ParamJet N 0 Q))
            (f1JetAd N (N : ℤ) 0 (f1JetExtend N (φ0 i j) (U_an j k))
              (f1JetAdjoint N (N : ℤ) (f1JetExtend N (φ0 i j) (U_an j k))) Ys_c) := fun d q hq => by
          rw [hExt4.1 _ _ hQ_jet d q hq]
          unfold f1JetAd
          rw [hExt4.2.2.1 ((N : ℤ) + 0) (N : ℤ) _ _
              (hBCH.1.2.2.2.2.2.2.2.1 N (N : ℤ) 0 (O3_par j k i) hO3jki.1 hO3jki.2.1 _ _ hUjk_A3 hC0_A3) hUjk_adj_A3 d q hq]
          refine hBCH.1.1 N (O3 i j k) hO3_open ((N : ℤ) + 0) (N : ℤ) _ _ _ _
            (fun e z hz => by
              rw [hExt4.2.2.1 (N : ℤ) 0 _ _ hUjk_A3 hC0_A3 e z hz]
              exact hBCH.1.1 N (O3 i j k) hO3_open (N : ℤ) 0 _ _ _ _ (fun _ _ _ => rfl) hExtC0_eq e z hz)
            (hExt4.2.2.2 (N : ℤ) (U_an j k) hUjk_A3) d q hq
        -- Also `Ys_c = Ad(U_an_ik^*)(Y_ik)` on `O3 i j k`:
        have hUik_u : f1JetIsUnitary N (N : ℤ) (O3 i j k) (U_an i k) :=
          ⟨fun d q hq => (h3_ij i k).2.2.1.1 d q (hO3_ik hq), fun d q hq => (h3_ij i k).2.2.1.2 d q (hO3_ik hq)⟩
        have hYs_from_Yik : f1JetEqOn N (O3 i j k) Ys_c
            (f1JetAd N (N : ℤ) 0 (f1JetAdjoint N (N : ℤ) (U_an i k)) (U_an i k) Y_ik) := fun d q hq => by
          unfold f1JetAd
          have hUY_A := hBCH.1.2.2.2.2.2.2.2.1 N (N : ℤ) 0 (O3 i j k) hO3_open hO3_conic _ _ hUan_ik_A hYs_c_A
          have hAdY_NA := hBCH.1.2.2.2.2.2.2.2.1 N ((N : ℤ) + 0) (N : ℤ) (O3 i j k) hO3_open hO3_conic _ _ hUY_A hUan_ik_adj_A
          have hStep : f1JetEqOn N (O3 i j k)
              (f1JetProd N (N : ℤ) ((N : ℤ) + 0 + (N : ℤ)) (f1JetAdjoint N (N : ℤ) (U_an i k)) Y_ik)
              (f1JetProd N (N : ℤ) ((N : ℤ) + 0 + (N : ℤ)) (f1JetAdjoint N (N : ℤ) (U_an i k))
                (f1JetProd N ((N : ℤ) + 0) (N : ℤ) (f1JetProd N (N : ℤ) 0 (U_an i k) Ys_c) (f1JetAdjoint N (N : ℤ) (U_an i k)))) :=
            hBCH.1.1 N (O3 i j k) hO3_open (N : ℤ) ((N : ℤ) + 0 + (N : ℤ)) _ _ _ _ (fun _ _ _ => rfl) hYik_jet
          symm
          rw [← hBCH.1.2.1 N (O3 i j k) hO3_open ((N : ℤ) + 0) ((N : ℤ) + ((N : ℤ) + 0 + (N : ℤ))) (N : ℤ) (N : ℤ) (by omega) le_rfl
              _ _ (hBCH.1.2.2.2.2.2.2.2.1 N (N : ℤ) 0 (O3 i j k) hO3_open hO3_conic _ _ hUan_ik_adj_A hYik_A) hUan_ik_A d q hq,
            hBCH.1.1 N (O3 i j k) hO3_open ((N : ℤ) + ((N : ℤ) + 0 + (N : ℤ))) (N : ℤ) _ _ _ _
              (fun e z hz =>
                (hBCH.1.2.1 N (O3 i j k) hO3_open (N : ℤ) (N : ℤ) 0 ((N : ℤ) + 0 + (N : ℤ)) le_rfl (by omega) _ _ hUan_ik_adj_A hYik_A e z hz).symm.trans
                  (hStep e z hz))
              (fun _ _ _ => rfl) d q hq,
            hBCH.1.2.2.1 N (O3 i j k) hO3_open hO3_conic (N : ℤ) ((N : ℤ) + 0 + (N : ℤ)) (N : ℤ) _ _ _ hUan_ik_adj_A hAdY_NA hUan_ik_A d q hq,
            hBCH.1.1 N (O3 i j k) hO3_open (N : ℤ) ((N : ℤ) + 0 + (N : ℤ) + (N : ℤ)) _ _ _ _ (fun _ _ _ => rfl)
              (hBCH.1.2.2.1 N (O3 i j k) hO3_open hO3_conic ((N : ℤ) + 0) (N : ℤ) (N : ℤ) _ _ _ hUY_A hUan_ik_adj_A hUan_ik_A) d q hq,
            show ((N : ℤ) + 0 + (N : ℤ) + (N : ℤ)) = (N : ℤ) + 0 + ((N : ℤ) + (N : ℤ)) by ring,
            ← hBCH.1.2.2.1 N (O3 i j k) hO3_open hO3_conic (N : ℤ) ((N : ℤ) + 0) ((N : ℤ) + (N : ℤ)) _ _ _
              hUan_ik_adj_A hUY_A (hBCH.1.2.2.2.2.2.2.2.1 N (N : ℤ) (N : ℤ) (O3 i j k) hO3_open hO3_conic _ _ hUan_ik_adj_A hUan_ik_A) d q hq,
            hBCH.1.1 N (O3 i j k) hO3_open ((N : ℤ) + ((N : ℤ) + 0)) ((N : ℤ) + (N : ℤ)) _ _ _ _
              (fun e z hz => (hBCH.1.2.2.1 N (O3 i j k) hO3_open hO3_conic (N : ℤ) (N : ℤ) 0 _ _ _ hUan_ik_adj_A hUan_ik_A hYs_c_A e z hz).symm)
              (fun _ _ _ => rfl) d q hq]
          have hL : f1JetEqOn N (O3 i j k)
              (f1JetProd N ((N : ℤ) + (N : ℤ)) 0 (f1JetProd N (N : ℤ) (N : ℤ) (f1JetAdjoint N (N : ℤ) (U_an i k)) (U_an i k)) Ys_c)
              Ys_c := fun e z hz => by
            rw [hBCH.1.1 N (O3 i j k) hO3_open _ 0 _ (f1JetOne N) _ _ hUik_u.1 (fun _ _ _ => rfl) e z hz,
              hBCH.1.2.1 N (O3 i j k) hO3_open 0 _ 0 0 (by omega) le_rfl _ _
                (hBCH.1.2.2.2.2.2.2.2.2.2.1 N (O3 i j k) hO3_open hO3_conic) hYs_c_A e z hz,
              hBCH.1.2.2.2.1 N (O3 i j k) hO3_open hO3_conic 0 _ hYs_c_A e z hz]
          rw [hBCH.1.1 N (O3 i j k) hO3_open _ _ _ _ _ (f1JetOne N) hL hUik_u.1 d q hq,
            hBCH.1.2.1 N (O3 i j k) hO3_open 0 _ 0 _ (by omega) (by omega) _ _ hYs_c_A
              (hBCH.1.2.2.2.2.2.2.2.2.2.1 N (O3 i j k) hO3_open hO3_conic) d q hq,
            hBCH.1.2.2.2.2.1 N (O3 i j k) hO3_open hO3_conic 0 _ hYs_c_A d q hq]
        -- Combine `Ad(U_an_ij)(Ad(φ0_ij(U_an_jk))(Ad(U_an_ik^*)(Y_ik))) = Ad(R)(Y_ik)`!
        have hU_ij_adj_A := hBCH.1.2.2.2.2.2.2.2.2.1 N (N : ℤ) (O3 i j k) (U_an i j) hUan_ij_A
        have hExtU_jk_adj_A := hBCH.1.2.2.2.2.2.2.2.2.1 N (N : ℤ) (O3 i j k) _ hExtUan_jk_A
        have hUU_A := hBCH.1.2.2.2.2.2.2.2.1 N (N : ℤ) (N : ℤ) (O3 i j k) hO3_open hO3_conic _ _ hUan_ij_A hExtUan_jk_A
        have hUU_adj_A := hBCH.1.2.2.2.2.2.2.2.1 N (N : ℤ) (N : ℤ) (O3 i j k) hO3_open hO3_conic _ _ hExtU_jk_adj_A hU_ij_adj_A
        have hRadj_simp : f1JetEqOn N (O3 i j k) (f1JetAdjoint N 0 R)
            (f1JetProd N (N : ℤ) ((N : ℤ) + (N : ℤ)) (U_an i k)
              (f1JetProd N (N : ℤ) (N : ℤ) (f1JetAdjoint N (N : ℤ) (f1JetExtend N (φ0 i j) (U_an j k)))
                (f1JetAdjoint N (N : ℤ) (U_an i j)))) := fun d q hq => by
          have hEqOrd : f1JetEqOn N (O3 i j k) (f1JetAdjoint N 0 R) (f1JetAdjoint N (((N : ℤ) + (N : ℤ)) + (N : ℤ)) R) := by
            rw [s7JetEqOn_iff_coeff]; intro a ha e z hz
            unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs N a ha, s7JetCoeff_ofCoeffs N a ha]
            exact ((h1b (O3 i j k) 0 (((N : ℤ) + (N : ℤ)) + (N : ℤ)) 0 0 _ f1ZOne (by omega) le_rfl (hR_A0 a ha)
              (hZA.2.1 (O3 i j k) hO3_open hO3_conic)).2.1 e z hz).symm
          have hEqCongr : f1JetEqOn N (O3 i j k) (f1JetAdjoint N (((N : ℤ) + (N : ℤ)) + (N : ℤ)) R)
              (f1JetAdjoint N (((N : ℤ) + (N : ℤ)) + (N : ℤ))
                (f1JetProd N ((N : ℤ) + (N : ℤ)) (N : ℤ)
                  (f1JetProd N (N : ℤ) (N : ℤ) (U_an i j) (f1JetExtend N (φ0 i j) (U_an j k)))
                  (f1JetAdjoint N (N : ℤ) (U_an i k)))) := by
            rw [s7JetEqOn_iff_coeff]; intro a ha e z hz
            unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs N a ha, s7JetCoeff_ofCoeffs N a ha]
            exact hZP.2.1 (O3 i j k) hO3_open hO3_conic _ _ _ ((s7JetEqOn_iff_coeff N (O3 i j k) _ _).mp hR_simp a ha) e z hz
          have hAdjAdj : f1JetEqOn N (O3 i j k) (f1JetAdjoint N (N : ℤ) (f1JetAdjoint N (N : ℤ) (U_an i k))) (U_an i k) := by
            rw [s7JetEqOn_iff_coeff]; intro a ha e z hz
            unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs N a ha]
            have hCa : f1JetCoeff N a (f1JetOfCoeffs N fun r => f1ZAdjoint (N : ℤ) (f1JetCoeff N r (U_an i k))) =
                f1ZAdjoint (N : ℤ) (f1JetCoeff N a (U_an i k)) := by ext e' y' p'; rw [s7JetCoeff_ofCoeffs N a ha]
            rw [hCa]; unfold f1ZAdjoint f1OfDrop
            by_cases he : e ≤ (N : ℤ)
            · rw [ite_eq_left he]
              have hinv := (hF1.2.2.1 (O3 i j k) (N : ℤ) (N : ℤ) (f1ToDrop (N : ℤ) (f1JetCoeff N a (U_an i k)))
                (f1ToDrop (N : ℤ) (f1JetCoeff N a (U_an i k))) (hUan_ik_A a ha).2 (hUan_ik_A a ha).2).2.2.1 ((N : ℤ) - e).toNat z hz
              have hEqD : f1ToDrop (N : ℤ) (f1OfDrop (N : ℤ) (f1DropAdjoint (f1ToDrop (N : ℤ) (f1JetCoeff N a (U_an i k))))) =
                  f1DropAdjoint (f1ToDrop (N : ℤ) (f1JetCoeff N a (U_an i k))) := by
                ext r y' p'; unfold f1ToDrop f1OfDrop; rw [ite_eq_left (by omega : (N : ℤ) - (r : ℤ) ≤ (N : ℤ)),
                  show ((N : ℤ) - ((N : ℤ) - (r : ℤ))).toNat = r by omega]
              change f1DropAdjoint (f1ToDrop (N : ℤ) (f1OfDrop (N : ℤ) (f1DropAdjoint (f1ToDrop (N : ℤ) (f1JetCoeff N a (U_an i k)))))) ((N : ℤ) - e).toNat z.1 z.2 = _
              rw [hEqD, hinv]; unfold f1ToDrop; congr 1; omega
            · rw [ite_eq_right he]; exact ((hUan_ik_A a ha).1 e (by omega) z hz).symm
          rw [hEqOrd d q hq, hEqCongr d q hq,
            hBCH.1.2.2.2.2.2.2.1 N (O3 i j k) hO3_open hO3_conic ((N : ℤ) + (N : ℤ)) (N : ℤ) _ _ hUU_A hUan_ik_adj_A d q hq,
            hBCH.1.1 N (O3 i j k) hO3_open (N : ℤ) ((N : ℤ) + (N : ℤ)) _ _ _ _ hAdjAdj
              (hBCH.1.2.2.2.2.2.2.1 N (O3 i j k) hO3_open hO3_conic (N : ℤ) (N : ℤ) _ _ hUan_ij_A hExtUan_jk_A) d q hq]
        -- Helper: `Ad(A)(Ad(B)(X)) = Ad(A ∘ B)(X)` for general orders `m1 m2 m3`:
        have hAd_comp : ∀ (m1 m2 m3 : ℤ) (A A' B B' X : F1JetSym N),
            0 ≤ m1 → 0 ≤ m2 →
            (∀ r ≤ N, f1ZIsAnalytic m1 (O3 i j k) (f1JetCoeff N r A)) →
            (∀ r ≤ N, f1ZIsAnalytic m1 (O3 i j k) (f1JetCoeff N r A')) →
            (∀ r ≤ N, f1ZIsAnalytic m2 (O3 i j k) (f1JetCoeff N r B)) →
            (∀ r ≤ N, f1ZIsAnalytic m2 (O3 i j k) (f1JetCoeff N r B')) →
            (∀ r ≤ N, f1ZIsAnalytic m3 (O3 i j k) (f1JetCoeff N r X)) →
            f1JetEqOn N (O3 i j k)
              (f1JetAd N m1 (m2 + m3 + m2) A A' (f1JetAd N m2 m3 B B' X))
              (f1JetAd N (m1 + m2) m3 (f1JetProd N m1 m2 A B) (f1JetProd N m2 m1 B' A') X) := by
          intro m1 m2 m3 A A' B B' X _ _ hA hA' hB hB' hX d q hq
          have hBX := hBCH.1.2.2.2.2.2.2.2.1 N m2 m3 (O3 i j k) hO3_open hO3_conic B X hB hX
          have hBXB := hBCH.1.2.2.2.2.2.2.2.1 N (m2 + m3) m2 (O3 i j k) hO3_open hO3_conic _ B' hBX hB'
          have hBA' := hBCH.1.2.2.2.2.2.2.2.1 N m2 m1 (O3 i j k) hO3_open hO3_conic B' A' hB' hA'
          unfold f1JetAd
          rw [hBCH.1.2.2.1 N (O3 i j k) hO3_open hO3_conic m1 (m2 + m3 + m2) m1 A _ A' hA hBXB hA' d q hq,
            hBCH.1.1 N (O3 i j k) hO3_open m1 (m2 + m3 + m2 + m1) A A _ _ (fun _ _ _ => rfl)
              (hBCH.1.2.2.1 N (O3 i j k) hO3_open hO3_conic (m2 + m3) m2 m1 _ B' A' hBX hB' hA') d q hq,
            show m2 + m3 + m2 + m1 = m2 + m3 + (m2 + m1) by ring,
            ← hBCH.1.2.2.1 N (O3 i j k) hO3_open hO3_conic m1 (m2 + m3) (m2 + m1) A _ _ hA hBX hBA' d q hq,
            hBCH.1.1 N (O3 i j k) hO3_open (m1 + (m2 + m3)) (m2 + m1) _ _ _ _
              (fun e z hz => (hBCH.1.2.2.1 N (O3 i j k) hO3_open hO3_conic m1 m2 m3 A B X hA hB hX e z hz).symm)
              (fun _ _ _ => rfl) d q hq,
            show m1 + (m2 + m3) = (m1 + m2) + m3 by ring,
            show m2 + m1 = m1 + m2 by ring]
        intro d q hq
        rw [hLeib_eq d q hq]
        have hExtQ_A := hExt4.2.1 0 _ hQ_A
        have hMid1 : f1JetEqOn N (O3 i j k)
            (f1JetAd N (N : ℤ) 0 (U_an i j) (f1JetAdjoint N (N : ℤ) (U_an i j)) (f1JetExtend N (φ0 i j) (f4ParamJet N 0 Q)))
            (f1JetAd N (N : ℤ) ((N : ℤ) + 0 + (N : ℤ)) (U_an i j) (f1JetAdjoint N (N : ℤ) (U_an i j))
              (f1JetAd N (N : ℤ) 0 (f1JetExtend N (φ0 i j) (U_an j k))
                (f1JetAdjoint N (N : ℤ) (f1JetExtend N (φ0 i j) (U_an j k))) Ys_c)) := fun e z hz => by
          unfold f1JetAd
          rw [← hBCH.1.2.1 N (O3 i j k) hO3_open ((N : ℤ) + 0) ((N : ℤ) + ((N : ℤ) + 0 + (N : ℤ))) (N : ℤ) (N : ℤ)
            (by omega) le_rfl _ _ (hBCH.1.2.2.2.2.2.2.2.1 N (N : ℤ) 0 (O3 i j k) hO3_open hO3_conic _ _ hUan_ij_A hExtQ_A) hU_ij_adj_A e z hz]
          refine hBCH.1.1 N (O3 i j k) hO3_open _ (N : ℤ) _ _ _ _ (fun e' z' hz' => ?_) (fun _ _ _ => rfl) e z hz
          rw [← hBCH.1.2.1 N (O3 i j k) hO3_open (N : ℤ) (N : ℤ) 0 ((N : ℤ) + 0 + (N : ℤ)) le_rfl (by omega) _ _ hUan_ij_A hExtQ_A e' z' hz']
          exact hBCH.1.1 N (O3 i j k) hO3_open (N : ℤ) _ _ _ _ _ (fun _ _ _ => rfl) hExtQ_eq e' z' hz'
        rw [hMid1 d q hq,
          hAd_comp (N : ℤ) (N : ℤ) 0 _ _ _ _ Ys_c (by omega) (by omega) hUan_ij_A hU_ij_adj_A hExtUan_jk_A hExtU_jk_adj_A hYs_c_A d q hq]
        have hMid2 : f1JetEqOn N (O3 i j k)
            (f1JetAd N ((N : ℤ) + (N : ℤ)) 0
              (f1JetProd N (N : ℤ) (N : ℤ) (U_an i j) (f1JetExtend N (φ0 i j) (U_an j k)))
              (f1JetProd N (N : ℤ) (N : ℤ) (f1JetAdjoint N (N : ℤ) (f1JetExtend N (φ0 i j) (U_an j k)))
                (f1JetAdjoint N (N : ℤ) (U_an i j))) Ys_c)
            (f1JetAd N ((N : ℤ) + (N : ℤ)) ((N : ℤ) + 0 + (N : ℤ))
              (f1JetProd N (N : ℤ) (N : ℤ) (U_an i j) (f1JetExtend N (φ0 i j) (U_an j k)))
              (f1JetProd N (N : ℤ) (N : ℤ) (f1JetAdjoint N (N : ℤ) (f1JetExtend N (φ0 i j) (U_an j k)))
                (f1JetAdjoint N (N : ℤ) (U_an i j)))
              (f1JetAd N (N : ℤ) 0 (f1JetAdjoint N (N : ℤ) (U_an i k)) (U_an i k) Y_ik)) := fun e z hz => by
          unfold f1JetAd
          rw [← hBCH.1.2.1 N (O3 i j k) hO3_open (((N : ℤ) + (N : ℤ)) + 0) (((N : ℤ) + (N : ℤ)) + ((N : ℤ) + 0 + (N : ℤ)))
            ((N : ℤ) + (N : ℤ)) ((N : ℤ) + (N : ℤ)) (by omega) le_rfl _ _
            (hBCH.1.2.2.2.2.2.2.2.1 N ((N : ℤ) + (N : ℤ)) 0 (O3 i j k) hO3_open hO3_conic _ _ hUU_A hYs_c_A) hUU_adj_A e z hz]
          refine hBCH.1.1 N (O3 i j k) hO3_open _ ((N : ℤ) + (N : ℤ)) _ _ _ _ (fun e' z' hz' => ?_) (fun _ _ _ => rfl) e z hz
          rw [← hBCH.1.2.1 N (O3 i j k) hO3_open ((N : ℤ) + (N : ℤ)) ((N : ℤ) + (N : ℤ)) 0 ((N : ℤ) + 0 + (N : ℤ))
            le_rfl (by omega) _ _ hUU_A hYs_c_A e' z' hz']
          exact hBCH.1.1 N (O3 i j k) hO3_open ((N : ℤ) + (N : ℤ)) _ _ _ _ _ (fun _ _ _ => rfl) hYs_from_Yik e' z' hz'
        rw [hMid2 d q hq,
          hAd_comp ((N : ℤ) + (N : ℤ)) (N : ℤ) 0 _ _ _ _ Y_ik (by omega) (by omega) hUU_A hUU_adj_A hUan_ik_adj_A hUan_ik_A hYik_A d q hq]
        unfold f1JetAd
        rw [hBCH.1.1 N (O3 i j k) hO3_open ((((N : ℤ) + (N : ℤ)) + (N : ℤ)) + 0) (((N : ℤ) + (N : ℤ)) + (N : ℤ))
            _ (f1JetProd N ((((N : ℤ) + (N : ℤ)) + (N : ℤ))) 0 R Y_ik) _ (f1JetAdjoint N 0 R)
            (fun e z hz => hBCH.1.1 N (O3 i j k) hO3_open _ 0 _ R Y_ik Y_ik
              (fun e' z' hz' => (hR_simp e' z' hz').symm) (fun _ _ _ => rfl) e z hz)
            (fun e z hz => (hRadj_simp e z hz).symm) d q hq]
        have hRY_ord : f1JetEqOn N (O3 i j k)
            (f1JetProd N (((N : ℤ) + (N : ℤ)) + (N : ℤ)) 0 R Y_ik) (f1JetProd N 0 0 R Y_ik) :=
          hBCH.1.2.1 N (O3 i j k) hO3_open 0 (((N : ℤ) + (N : ℤ)) + (N : ℤ)) 0 0 (by omega) le_rfl R Y_ik hR_A0 hYik_A
        rw [hBCH.1.1 N (O3 i j k) hO3_open _ _ _ _ _ _ hRY_ord (fun _ _ _ => rfl) d q hq]
        exact hBCH.1.2.1 N (O3 i j k) hO3_open (0 + 0) _ 0 _ (by omega) (by omega) _ _
          (hBCH.1.2.2.2.2.2.2.2.1 N 0 0 (O3 i j k) hO3_open hO3_conic R Y_ik hR_A0 hYik_A) hR_adj_A0 d q hq
      exact ⟨Y_ik, hYik_A, hYik_0, fun d q hq => (hLHS_L d q hq).symm.trans (hRHS_R d q hq)⟩
    -- Unitarity & formal-analyticity of `L = f4ParamJet N 0 (C_an i j k)` on `O3 i j k`:
    have hL_FA : ∀ r ≤ N, f1ZIsFormalAnalytic 0 (O3 i j k) (f1JetCoeff N r L) :=
      s7ParamJet_formalAnalytic hFU hRa N (hCan i j k).1
    have hL_0_one : f1ZEqOn (O3 i j k) (f1JetCoeff N 0 L) f1ZOne := fun d q hq => by
      unfold L f4ParamJet; rw [s7JetCoeff_ofCoeffs N 0 (Nat.zero_le N)]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero]
      exact (hCan i j k).2.1 d q hq
    have hL_pos0 : ∀ r ≤ N, r ≠ 0 → ∀ q ∈ O3 i j k, f1JetCoeff N r L 0 q.1 q.2 = 0 := by
      intro r hr hr0 q hq
      unfold L f4ParamJet; rw [s7JetCoeff_ofCoeffs N r hr]
      have hev : (fun a => C_an i j k a 0 q.1 q.2) =ᶠ[𝓝 0] fun _ => (1 : ℂ) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ha0) fun a ha => ((hCan i j k).2.2.1 a ha).1.2 q hq
      rw [hev.iteratedDeriv_eq r]
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
      rw [iteratedDeriv_succ']
      have h1 : deriv (fun _ : ℂ => (1 : ℂ)) = fun _ => 0 := funext fun _ => deriv_const _ _
      rw [h1]
      have h0 : iteratedDeriv r' (fun _ : ℂ => (0 : ℂ)) 0 = 0 := by cases r' <;> simp
      rw [h0, mul_zero]
    have hL_unitL : f1JetEqOn N (O3 i j k) (f1JetProd N 0 0 (f1JetAdjoint N 0 L) L) (f1JetOne N) := by
      have hC_FA := (hCan i j k).1
      have hCadj_FA : f4FamilyIsFormalAnalytic 0 (Metric.ball (0 : ℂ) R_a) (O3 i j k)
          (fun a => f1ZAdjoint 0 (C_an i j k a)) := by
        let Lneg : ℂ × F1PhasePt →L[ℂ] ℂ × F1PhasePt :=
          (ContinuousLinearMap.fst ℂ ℂ F1PhasePt).prod
            (((ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod (-(ContinuousLinearMap.snd ℂ F1Coord F1Coord))).comp
              (ContinuousLinearMap.snd ℂ ℂ F1PhasePt))
        refine ⟨Metric.isOpen_ball, hO3_open, hO3_conic, fun a ha d hd q hq => by
          unfold f1ZAdjoint f1OfDrop; dsimp only; rw [ite_eq_right (by omega : ¬ d ≤ 0)], fun r => ⟨fun x hx => ?_, fun a ha q hq lam hlam => ?_⟩⟩
        · unfold f1ZAdjoint f1OfDrop; simp only [show (0 : ℤ) - (r : ℤ) ≤ 0 by omega, ↓reduceIte,
            show ((0 : ℤ) - ((0 : ℤ) - (r : ℤ))).toNat = r by omega]
          unfold f1DropAdjoint f1MultiSum
          refine Finset.analyticAt_fun_sum _ fun b _ => Finset.analyticAt_fun_sum _ fun a0 _ =>
            Finset.analyticAt_fun_sum _ fun a1 _ => ?_
          have hFneg : AnalyticOnNhd ℂ (fun y : ℂ × F1PhasePt => f1NegMom (fun z => C_an i j k y.1 (0 - (b : ℤ)) z.1 z.2) y.2)
              (Metric.ball 0 R_a ×ˢ O3 i j k) := fun y hy =>
            ((hC_FA.2.2.2.2 b).1 (Lneg y) ⟨hy.1, by simpa [Lneg] using hO3_conic y.2 hy.2 (-1) (by norm_num)⟩).comp (Lneg.analyticAt y)
          exact analyticAt_const.mul (s7JointIterP_analyticOnNhd _ Metric.isOpen_ball hO3_open
            (s7JointIterY_analyticOnNhd _ Metric.isOpen_ball hO3_open hFneg) x hx)
        · -- Piece homogeneity at `a`:
          have hC_r : ∀ b, AnalyticOnNhd ℂ (f1Piece (f1ToDrop 0 (C_an i j k a)) b) (O3 i j k) ∧
              f1IsHomog (0 - (b : ℤ)) (O3 i j k) (f1Piece (f1ToDrop 0 (C_an i j k a)) b) := fun b =>
            ⟨fun z hz => ((hC_FA.2.2.2.2 b).1 (a, z) ⟨ha, hz⟩).comp (f := fun v : F1PhasePt => (a, v)) (analyticAt_const.prod analyticAt_id),
              (hC_FA.2.2.2.2 b).2 a ha⟩
          -- Use `s7ParamJet_ZAdjoint` only needs joint analyticity (`hCadj_FA.2.2.2.2` homogeneity is not used by `s7ParamJet_ZProd`! Wait — we still prove it directly):
          have hDY : ∀ (s0 : Fin 3) (d1 : ℤ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g (O3 i j k) → f1IsHomog d1 (O3 i j k) g →
              f1IsHomog d1 (O3 i j k) (s7DirD (s7DirY s0) g) := by
            intro s0 d1 g hg hgh z hz c hc
            let M : F1PhasePt →L[ℂ] F1PhasePt := (ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod (c • ContinuousLinearMap.snd ℂ F1Coord F1Coord)
            have hcomp := (hg (M z) (by simpa [M] using hO3_conic z hz c hc)).differentiableAt.hasFDerivAt.comp z M.hasFDerivAt
            have h2 := ((hg z hz).differentiableAt.hasFDerivAt.const_mul (c ^ d1)).congr_of_eventuallyEq
              (Filter.eventually_of_mem (hO3_open.mem_nhds hz) fun w hw => hgh w hw c hc)
            simpa [M, s7DirD, s7DirY] using congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (s7DirY s0)) (hcomp.unique h2)
          have hDP : ∀ (s0 : Fin 3) (d1 : ℤ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g (O3 i j k) → f1IsHomog d1 (O3 i j k) g →
              f1IsHomog (d1 - 1) (O3 i j k) (s7DirD (s7DirP s0) g) := by
            intro s0 d1 g hg hgh z hz c hc
            let M : F1PhasePt →L[ℂ] F1PhasePt := (ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod (c • ContinuousLinearMap.snd ℂ F1Coord F1Coord)
            have hcomp := (hg (M z) (by simpa [M] using hO3_conic z hz c hc)).differentiableAt.hasFDerivAt.comp z M.hasFDerivAt
            have h2 := ((hg z hz).differentiableAt.hasFDerivAt.const_mul (c ^ d1)).congr_of_eventuallyEq
              (Filter.eventually_of_mem (hO3_open.mem_nhds hz) fun w hw => hgh w hw c hc)
            have hv := congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (s7DirP s0)) (hcomp.unique h2)
            have hMv : M (s7DirP s0) = c • s7DirP s0 := by ext i <;> simp [M, s7DirP]
            simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hMv, map_smul] at hv
            have hpow : c ^ d1 = c * c ^ (d1 - 1) := by rw [zpow_sub_one₀ hc]; field_simp [hc]
            rw [hpow, mul_assoc] at hv
            exact mul_left_cancel₀ hc (by simpa [s7DirD, M] using hv)
          have hDY_it : ∀ (s0 : Fin 3) (n : ℕ) (d1 : ℤ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g (O3 i j k) → f1IsHomog d1 (O3 i j k) g →
              f1IsHomog d1 (O3 i j k) ((s7DirD (s7DirY s0))^[n] g) := by
            intro s0 n; induction n with
            | zero => intro _ _ _ h; exact h
            | succ n ihn => intro d1 g hg hgh; rw [Function.iterate_succ_apply]; exact ihn d1 _ (s7DirD_analyticOnNhd _ hg) (hDY s0 d1 g hg hgh)
          have hDP_it : ∀ (s0 : Fin 3) (n : ℕ) (d1 : ℤ) (g : F1PhasePt → ℂ), AnalyticOnNhd ℂ g (O3 i j k) → f1IsHomog d1 (O3 i j k) g →
              f1IsHomog (d1 - (n : ℤ)) (O3 i j k) ((s7DirD (s7DirP s0))^[n] g) := by
            intro s0 n; induction n with
            | zero => intro _ _ _ h; simpa using h
            | succ n ihn =>
              intro d1 g hg hgh; rw [Function.iterate_succ_apply]
              have h := ihn (d1 - 1) _ (s7DirD_analyticOnNhd _ hg) (hDP s0 d1 g hg hgh)
              simpa only [show d1 - 1 - (n : ℤ) = d1 - ((n + 1 : ℕ) : ℤ) by push_cast; ring] using h
          unfold f1ZPiece f1ZAdjoint f1OfDrop; simp only [show (0 : ℤ) - (r : ℤ) ≤ 0 by omega, ↓reduceIte,
            show ((0 : ℤ) - ((0 : ℤ) - (r : ℤ))).toNat = r by omega]
          unfold f1DropAdjoint f1MultiSum
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b hb => ?_
          have hbr : b ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a0 ha0 => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a1 ha1 => ?_
          have ha0' := Finset.mem_range.mp ha0; have ha1' := Finset.mem_range.mp ha1
          set α : Fin 3 → ℕ := ![a0, a1, r - b - a0 - a1]
          have hNeg_a : AnalyticOnNhd ℂ (f1NegMom (f1Piece (f1ToDrop 0 (C_an i j k a)) b)) (O3 i j k) := fun z hz => by
            let M : F1PhasePt →L[ℂ] F1PhasePt := (ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod (-(ContinuousLinearMap.snd ℂ F1Coord F1Coord))
            exact ((hC_r b).1 (M z) (by simpa [M] using hO3_conic z hz (-1) (by norm_num))).comp (M.analyticAt z)
          have hNeg_h : f1IsHomog (0 - (b : ℤ)) (O3 i j k) (f1NegMom (f1Piece (f1ToDrop 0 (C_an i j k a)) b)) := fun z hz c hc => by
            have h1 := (hC_r b).2 (z.1, -z.2) (by simpa using hO3_conic z hz (-1) (by norm_num)) c hc
            simpa [f1NegMom, smul_neg] using h1
          have hgY := s7DirD_iter_analyticOnNhd (s7DirY 2) (α 2) (s7DirD_iter_analyticOnNhd (s7DirY 1) (α 1) (s7DirD_iter_analyticOnNhd (s7DirY 0) (α 0) hNeg_a))
          have hghY := hDY_it 2 (α 2) (0 - (b : ℤ)) _ (s7DirD_iter_analyticOnNhd _ _ (s7DirD_iter_analyticOnNhd _ _ hNeg_a))
            (hDY_it 1 (α 1) (0 - (b : ℤ)) _ (s7DirD_iter_analyticOnNhd _ _ hNeg_a) (hDY_it 0 (α 0) (0 - (b : ℤ)) _ hNeg_a hNeg_h))
          have hh := hDP_it 2 (α 2) (0 - (b : ℤ) - (α 0 : ℤ) - (α 1 : ℤ)) _
            (s7DirD_iter_analyticOnNhd _ _ (s7DirD_iter_analyticOnNhd _ _ hgY))
            (hDP_it 1 (α 1) (0 - (b : ℤ) - (α 0 : ℤ)) _ (s7DirD_iter_analyticOnNhd _ _ hgY)
              (hDP_it 0 (α 0) (0 - (b : ℤ)) _ hgY hghY)) q hq lam hlam
          have hdeg : (0 : ℤ) - (b : ℤ) - (α 0 : ℤ) - (α 1 : ℤ) - (α 2 : ℤ) = 0 - (r : ℤ) := by
            simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
          rw [hdeg] at hh; dsimp only
          unfold f1IterP f1IterY; simp only [s7DP_eq, s7DY_eq]
          rw [show ((q.1, lam • q.2).1, (q.1, lam • q.2).2) = (q.1, lam • q.2) from rfl,
            show (q.1, q.2) = q from rfl, hh]; ring
      intro d q hq
      have h1 := s7ParamJet_ZProd hFU hRa hO3_open N 0 0 (fun a => f1ZAdjoint 0 (C_an i j k a)) (C_an i j k) hCadj_FA hC_FA d q hq
      have h2 := s7ParamJet_congr hRa N (fun a ha => ((hCan i j k).2.2.1 a ha).2.1) d q hq
      have h3 := s7ParamJet_ZAdjoint hFU hRa hO3_open hO3_conic N 0 (C_an i j k) hC_FA
      rw [← hBCH.1.1 N (O3 i j k) hO3_open 0 0 _ _ L L h3 (fun _ _ _ => rfl) d q hq, ← h1, h2, s7ParamJet_const N 0 f1ZOne]; rfl
    -- Strong induction on `a ≤ N`: `f1ZEqOn (O3 i j k) (f1JetCoeff N a L) (f1JetCoeff N a R)`!
    rw [s7JetEqOn_iff_coeff]
    intro a
    induction a using Nat.strong_induction_on with
    | h a iha =>
      intro ha
      cases a with
      | zero => exact fun d q hq => (hL_0_one d q hq).trans (hR_0_one d q hq).symm
      | succ r =>
        let Δ : F1ZSym := f1ZSub (f1JetCoeff N (r + 1) L) (f1JetCoeff N (r + 1) R)
        have hL_r := hL_FA (r + 1) ha
        have hR_r := hR_A0 (r + 1) ha
        have hΔ_FA : f1ZIsFormalAnalytic 0 (O3 i j k) Δ :=
          ⟨hO3_open, hO3_conic, fun d hd q hq => by unfold Δ f1ZSub; rw [hL_r.2.2.1 d hd q hq, hR_r.1 d hd q hq, sub_self],
           fun l => ⟨fun q hq => ((hL_r.2.2.2 l).1 q hq).sub ((hR_r.2.2.2.1 l).1 q hq),
             fun q hq lam hlam => by
               have h1 := (hL_r.2.2.2 l).2 q hq lam hlam
               have h2 := (hR_r.2.2.2.1 l).2 q hq lam hlam
               unfold f1ZPiece at h1; unfold f1Piece f1ToDrop at h2
               unfold f1ZPiece Δ f1ZSub; rw [h1, h2]; ring⟩⟩
        -- Step A: `Δ^* = -Δ` on `O3 i j k` (from `(L^* ∘ L)_{r+1} = 0 = (R^* ∘ R)_{r+1}` + IH):
        have hΔ_skew : f1ZEqOn (O3 i j k) (f1ZAdjoint 0 Δ) (f1ZSmul (-1) Δ) := by
          intro d q hq
          have hLu := (s7JetEqOn_iff_coeff N (O3 i j k) _ _).mp hL_unitL (r + 1) ha d q hq
          have hRu := (s7JetEqOn_iff_coeff N (O3 i j k) _ _).mp hR_unit.1 (r + 1) ha d q hq
          rw [s7JetCoeff_one N (r + 1) ha, ite_eq_right (Nat.succ_ne_zero r)] at hLu hRu
          unfold f1JetProd at hLu hRu
          rw [s7JetCoeff_ofCoeffs N (r + 1) ha] at hLu hRu
          have hSplit : ∀ (X : F1JetSym N),
              (∀ a' ≤ N, f1ZIsFormalAnalytic 0 (O3 i j k) (f1JetCoeff N a' X)) →
              f1ZEqOn (O3 i j k) (f1JetCoeff N 0 X) f1ZOne →
              (∑ b ∈ Finset.range (r + 1 + 1),
                f1ZProd 0 0 (f1JetCoeff N b (f1JetAdjoint N 0 X)) (f1JetCoeff N (r + 1 - b) X) d q.1 q.2) =
              f1ZAdjoint 0 (f1JetCoeff N (r + 1) X) d q.1 q.2 + f1JetCoeff N (r + 1) X d q.1 q.2 +
                ∑ b ∈ Finset.Icc 1 r,
                  f1ZProd 0 0 (f1ZAdjoint 0 (f1JetCoeff N b X)) (f1JetCoeff N (r + 1 - b) X) d q.1 q.2 := by
            intro X hX hX0
            have hAdj_c : ∀ b ≤ N, f1JetCoeff N b (f1JetAdjoint N 0 X) = f1ZAdjoint 0 (f1JetCoeff N b X) := fun b hb => by
              ext e y p; unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs N b hb]
            rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.sub_self, Nat.sub_zero,
              hAdj_c (r + 1) ha, hAdj_c 0 (Nat.zero_le N)]
            have hT_last : f1ZProd 0 0 (f1ZAdjoint 0 (f1JetCoeff N (r + 1) X)) (f1JetCoeff N 0 X) d q.1 q.2 =
                f1ZAdjoint 0 (f1JetCoeff N (r + 1) X) d q.1 q.2 := by
              rw [hZP.1 (O3 i j k) hO3_open 0 0 _ _ _ f1ZOne (fun _ _ _ => rfl) hX0 d q hq]
              exact s7ZProd_one_right_formal hO3_open (fun e he z hz => by unfold f1ZAdjoint f1OfDrop; rw [ite_eq_right (by omega : ¬ e ≤ 0)]) d q hq
            have hT_first : f1ZProd 0 0 (f1ZAdjoint 0 (f1JetCoeff N 0 X)) (f1JetCoeff N (r + 1) X) d q.1 q.2 =
                f1JetCoeff N (r + 1) X d q.1 q.2 := by
              have hA0 : f1ZEqOn (O3 i j k) (f1ZAdjoint 0 (f1JetCoeff N 0 X)) f1ZOne := fun e z hz =>
                (hZP.2.1 (O3 i j k) hO3_open hO3_conic 0 _ f1ZOne hX0 e z hz).trans
                  (s7ZAdjoint_one hF1 hO3_open hO3_conic e z hz)
              rw [hZP.1 (O3 i j k) hO3_open 0 0 _ f1ZOne _ _ hA0 (fun _ _ _ => rfl) d q hq]
              exact s7ZProd_one_left_formal hO3_open (hX (r + 1) ha).2.2.1 d q hq
            have hMid : (∑ b ∈ Finset.range r,
                  f1ZProd 0 0 (f1JetCoeff N (b + 1) (f1JetAdjoint N 0 X)) (f1JetCoeff N (r + 1 - (b + 1)) X) d q.1 q.2) =
                ∑ b ∈ Finset.Icc 1 r,
                  f1ZProd 0 0 (f1ZAdjoint 0 (f1JetCoeff N b X)) (f1JetCoeff N (r + 1 - b) X) d q.1 q.2 := by
              refine Finset.sum_bij (fun b _ => b + 1) ?_ ?_ ?_ ?_
              · intro b hb; simp only [Finset.mem_Icc, Finset.mem_range] at hb ⊢; omega
              · intro _ _ _ _ h; omega
              · intro b hb; simp only [Finset.mem_Icc] at hb; refine ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
              · intro b hb; have hbr : b < r := Finset.mem_range.mp hb; rw [hAdj_c (b + 1) (by omega)]
            rw [hT_last, hT_first, hMid]; ring
          have hR_FA : ∀ a' ≤ N, f1ZIsFormalAnalytic 0 (O3 i j k) (f1JetCoeff N a' R) := fun a' ha' =>
            ⟨hO3_open, hO3_conic, (hR_A0 a' ha').1, (hR_A0 a' ha').2.2.2.1⟩
          rw [hSplit L hL_FA hL_0_one] at hLu
          rw [hSplit R hR_FA hR_0_one] at hRu
          have hMidEq : (∑ b ∈ Finset.Icc 1 r,
                f1ZProd 0 0 (f1ZAdjoint 0 (f1JetCoeff N b L)) (f1JetCoeff N (r + 1 - b) L) d q.1 q.2) =
              ∑ b ∈ Finset.Icc 1 r,
                f1ZProd 0 0 (f1ZAdjoint 0 (f1JetCoeff N b R)) (f1JetCoeff N (r + 1 - b) R) d q.1 q.2 := by
            refine Finset.sum_congr rfl fun b hb => ?_
            have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1; have hbr : b ≤ r := (Finset.mem_Icc.mp hb).2
            exact hZP.1 (O3 i j k) hO3_open 0 0 _ _ _ _
              (hZP.2.1 (O3 i j k) hO3_open hO3_conic 0 _ _ (iha b (by omega) (by omega)))
              (iha (r + 1 - b) (by omega) (by omega)) d q hq
          have hAdj_sub : f1ZAdjoint 0 Δ d q.1 q.2 =
              f1ZAdjoint 0 (f1JetCoeff N (r + 1) L) d q.1 q.2 - f1ZAdjoint 0 (f1JetCoeff N (r + 1) R) d q.1 q.2 := by
            have hEq : Δ = f1ZAdd (f1JetCoeff N (r + 1) L) (f1ZSmul (-1) (f1JetCoeff N (r + 1) R)) := by
              ext e y p; unfold Δ f1ZSub f1ZAdd f1ZSmul; ring
            rw [hEq, hZP.2.2.2.2.2.2.2.2.2.2.2.2.1 0 (O3 i j k) hO3_open hO3_conic
              (f1JetCoeff N (r + 1) L) (f1ZSmul (-1) (f1JetCoeff N (r + 1) R))
              (fun l => show AnalyticOnNhd ℂ (f1Piece (f1ToDrop 0 (f1JetCoeff N (r + 1) L)) l) (O3 i j k) from (hL_r.2.2.2 l).1)
              (fun l => ((hZA.2.2.2.2.1 (O3 i j k) 0 (-1) _ hR_r).2.2.2.1 l).1) d q hq]
            unfold f1ZAdd
            rw [hZP.2.2.2.2.2.2.2.2.2.2.2.2.2 0 (O3 i j k) hO3_open hO3_conic (-1) _ (fun l => (hR_r.2.2.2.1 l).1) d q hq]
            unfold f1ZSmul; ring
          rw [hAdj_sub]; unfold f1ZSmul Δ f1ZSub
          rw [hMidEq] at hLu
          linear_combination hLu - hRu
        -- Step B: `[Δ, y_s] = 0` on `O3 i j k` for every `s : Fin 3` (from `(Ad(L) Y_ik)_{r+1} = (Ad(R) Y_ik)_{r+1}` + IH + `hΔ_skew`):
        have hΔ_comm : ∀ s : Fin 3, f1ZEqOn (O3 i j k) (f1ZComm 0 0 Δ (f1ZCoordY s)) f1ZZero := by
          intro s d q hq
          obtain ⟨Y_ik, hYik_A, hYik_0, hAd_eq⟩ := hAd_LR s
          have hC := (s7JetEqOn_iff_coeff N (O3 i j k) _ _).mp hAd_eq (r + 1) ha d q hq
          -- Expand `f1JetCoeff N (r + 1) (f1JetAd N 0 0 X (f1JetAdjoint N 0 X) Y_ik)` isolating `X_{r+1} ∘ y_s + y_s ∘ X_{r+1}^*`:
          have hAd_split : ∀ (X : F1JetSym N),
              (∀ a' ≤ N, f1ZIsFormalAnalytic 0 (O3 i j k) (f1JetCoeff N a' X)) →
              f1ZEqOn (O3 i j k) (f1JetCoeff N 0 X) f1ZOne →
              f1JetCoeff N (r + 1) (f1JetAd N 0 0 X (f1JetAdjoint N 0 X) Y_ik) d q.1 q.2 =
              f1ZProd 0 0 (f1JetCoeff N (r + 1) X) (f1ZCoordY s) d q.1 q.2 +
              f1ZProd 0 0 (f1ZCoordY s) (f1ZAdjoint 0 (f1JetCoeff N (r + 1) X)) d q.1 q.2 +
              (∑ a1 ∈ Finset.Icc 1 r,
                f1ZProd 0 0 (f1JetCoeff N a1 (f1JetProd N 0 0 X Y_ik))
                  (f1ZAdjoint 0 (f1JetCoeff N (r + 1 - a1) X)) d q.1 q.2) +
              (∑ b1 ∈ Finset.range (r + 1),
                f1ZProd 0 0 (f1JetCoeff N b1 X) (f1JetCoeff N (r + 1 - b1) Y_ik) d q.1 q.2) := by
            intro X hX hX0
            have hAdj_c : ∀ b ≤ N, f1JetCoeff N b (f1JetAdjoint N 0 X) = f1ZAdjoint 0 (f1JetCoeff N b X) := fun b hb => by
              ext e y p; unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs N b hb]
            have hA0 : f1ZEqOn (O3 i j k) (f1ZAdjoint 0 (f1JetCoeff N 0 X)) f1ZOne := fun e z hz =>
              (hZP.2.1 (O3 i j k) hO3_open hO3_conic 0 _ f1ZOne hX0 e z hz).trans
                (s7ZAdjoint_one hF1 hO3_open hO3_conic e z hz)
            change f1JetCoeff N (r + 1) (f1JetOfCoeffs N fun k d y p =>
              ∑ a ∈ Finset.range (k + 1),
                f1ZProd (0 + 0) 0 (f1JetCoeff N a (f1JetProd N 0 0 X Y_ik))
                  (f1JetCoeff N (k - a) (f1JetAdjoint N 0 X)) d y p) d q.1 q.2 = _
            rw [s7JetCoeff_ofCoeffs N (r + 1) ha, Finset.sum_range_succ, Finset.sum_range_succ',
              Nat.sub_self, Nat.sub_zero, hAdj_c 0 (Nat.zero_le N), hAdj_c (r + 1) ha]
            have hXY_fil : ∀ b ≤ N, f1InFiltration 0 (O3 i j k) (f1JetCoeff N b (f1JetProd N 0 0 X Y_ik)) :=
              fun b hb e he z hz => by
                unfold f1JetProd; rw [s7JetCoeff_ofCoeffs N b hb]
                refine Finset.sum_eq_zero fun j _ => ?_
                unfold f1ZProd f1OfDrop; rw [ite_eq_right (by omega : ¬ e ≤ 0 + 0)]
            have hT_last : f1ZProd (0 + 0) 0 (f1JetCoeff N (r + 1) (f1JetProd N 0 0 X Y_ik))
                (f1ZAdjoint 0 (f1JetCoeff N 0 X)) d q.1 q.2 =
                f1ZProd 0 0 (f1JetCoeff N (r + 1) X) (f1ZCoordY s) d q.1 q.2 +
                ∑ b1 ∈ Finset.range (r + 1),
                  f1ZProd 0 0 (f1JetCoeff N b1 X) (f1JetCoeff N (r + 1 - b1) Y_ik) d q.1 q.2 := by
              rw [show (0 + 0 : ℤ) = 0 from rfl,
                hZP.1 (O3 i j k) hO3_open 0 0 _ _ _ f1ZOne (fun _ _ _ => rfl) hA0 d q hq,
                s7ZProd_one_right_formal hO3_open (hXY_fil (r + 1) ha) d q hq]
              unfold f1JetProd; rw [s7JetCoeff_ofCoeffs N (r + 1) ha, Finset.sum_range_succ, Nat.sub_self,
                hZP.1 (O3 i j k) hO3_open 0 0 _ _ _ (f1ZCoordY s) (fun _ _ _ => rfl) hYik_0 d q hq, add_comm]
            have hT_first : f1ZProd (0 + 0) 0 (f1JetCoeff N 0 (f1JetProd N 0 0 X Y_ik))
                (f1ZAdjoint 0 (f1JetCoeff N (r + 1) X)) d q.1 q.2 =
                f1ZProd 0 0 (f1ZCoordY s) (f1ZAdjoint 0 (f1JetCoeff N (r + 1) X)) d q.1 q.2 := by
              have hXY0 : f1ZEqOn (O3 i j k) (f1JetCoeff N 0 (f1JetProd N 0 0 X Y_ik)) (f1ZCoordY s) := fun e z hz => by
                unfold f1JetProd; rw [s7JetCoeff_ofCoeffs N 0 (Nat.zero_le N), Finset.sum_range_one, Nat.sub_zero,
                  hZP.1 (O3 i j k) hO3_open 0 0 _ f1ZOne _ (f1ZCoordY s) hX0 hYik_0 e z hz,
                  hZP.2.2.2.1 (O3 i j k) 0 (f1ZCoordY s) (s7CoordY_isAnalytic hO3_open hO3_conic s) e z hz]
              rw [show (0 + 0 : ℤ) = 0 from rfl]
              exact hZP.1 (O3 i j k) hO3_open 0 0 _ (f1ZCoordY s) _ _ hXY0 (fun _ _ _ => rfl) d q hq
            have hMid : (∑ a1 ∈ Finset.range r,
                  f1ZProd (0 + 0) 0 (f1JetCoeff N (a1 + 1) (f1JetProd N 0 0 X Y_ik))
                    (f1JetCoeff N (r + 1 - (a1 + 1)) (f1JetAdjoint N 0 X)) d q.1 q.2) =
                ∑ a1 ∈ Finset.Icc 1 r,
                  f1ZProd 0 0 (f1JetCoeff N a1 (f1JetProd N 0 0 X Y_ik))
                    (f1ZAdjoint 0 (f1JetCoeff N (r + 1 - a1) X)) d q.1 q.2 := by
              refine Finset.sum_bij (fun a1 _ => a1 + 1) ?_ ?_ ?_ ?_
              · intro a1 ha1; simp only [Finset.mem_Icc, Finset.mem_range] at ha1 ⊢; omega
              · intro _ _ _ _ h; omega
              · intro a1 ha1; simp only [Finset.mem_Icc] at ha1; refine ⟨a1 - 1, Finset.mem_range.mpr (by omega), by omega⟩
              · intro a1 ha1; have ha1r : a1 < r := Finset.mem_range.mp ha1; rw [hAdj_c (r + 1 - (a1 + 1)) (by omega)]; rfl
            rw [hT_last, hT_first, hMid]; ring
          have hR_FA : ∀ a' ≤ N, f1ZIsFormalAnalytic 0 (O3 i j k) (f1JetCoeff N a' R) := fun a' ha' =>
            ⟨hO3_open, hO3_conic, (hR_A0 a' ha').1, (hR_A0 a' ha').2.2.2.1⟩
          rw [hAd_split L hL_FA hL_0_one, hAd_split R hR_FA hR_0_one] at hC
          have hSum1_eq : (∑ a1 ∈ Finset.Icc 1 r,
                f1ZProd 0 0 (f1JetCoeff N a1 (f1JetProd N 0 0 L Y_ik)) (f1ZAdjoint 0 (f1JetCoeff N (r + 1 - a1) L)) d q.1 q.2) =
              ∑ a1 ∈ Finset.Icc 1 r,
                f1ZProd 0 0 (f1JetCoeff N a1 (f1JetProd N 0 0 R Y_ik)) (f1ZAdjoint 0 (f1JetCoeff N (r + 1 - a1) R)) d q.1 q.2 := by
            refine Finset.sum_congr rfl fun a1 ha1 => ?_
            have ha1_1 : 1 ≤ a1 := (Finset.mem_Icc.mp ha1).1; have ha1_r : a1 ≤ r := (Finset.mem_Icc.mp ha1).2
            have hLY_eq : f1ZEqOn (O3 i j k) (f1JetCoeff N a1 (f1JetProd N 0 0 L Y_ik))
                (f1JetCoeff N a1 (f1JetProd N 0 0 R Y_ik)) := fun e z hz => by
              unfold f1JetProd; rw [s7JetCoeff_ofCoeffs N a1 (by omega), s7JetCoeff_ofCoeffs N a1 (by omega)]
              refine Finset.sum_congr rfl fun b hb => ?_
              have hba : b ≤ a1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
              exact hZP.1 (O3 i j k) hO3_open 0 0 _ _ _ _ (iha b (by omega) (by omega)) (fun _ _ _ => rfl) e z hz
            exact hZP.1 (O3 i j k) hO3_open 0 0 _ _ _ _ hLY_eq
              (hZP.2.1 (O3 i j k) hO3_open hO3_conic 0 _ _ (iha (r + 1 - a1) (by omega) (by omega))) d q hq
          have hSum2_eq : (∑ b1 ∈ Finset.range (r + 1),
                f1ZProd 0 0 (f1JetCoeff N b1 L) (f1JetCoeff N (r + 1 - b1) Y_ik) d q.1 q.2) =
              ∑ b1 ∈ Finset.range (r + 1),
                f1ZProd 0 0 (f1JetCoeff N b1 R) (f1JetCoeff N (r + 1 - b1) Y_ik) d q.1 q.2 := by
            refine Finset.sum_congr rfl fun b1 hb1 => ?_
            have hb1r : b1 < r + 1 := Finset.mem_range.mp hb1
            exact hZP.1 (O3 i j k) hO3_open 0 0 _ _ _ _ (iha b1 hb1r (by omega)) (fun _ _ _ => rfl) d q hq
          rw [hSum1_eq, hSum2_eq] at hC
          have hDiff_sum : f1ZProd 0 0 Δ (f1ZCoordY s) d q.1 q.2 + f1ZProd 0 0 (f1ZCoordY s) (f1ZAdjoint 0 Δ) d q.1 q.2 = 0 := by
            have hP_L : f1ZProd 0 0 Δ (f1ZCoordY s) d q.1 q.2 =
                f1ZProd 0 0 (f1JetCoeff N (r + 1) L) (f1ZCoordY s) d q.1 q.2 -
                f1ZProd 0 0 (f1JetCoeff N (r + 1) R) (f1ZCoordY s) d q.1 q.2 := by
              have hEq : Δ = f1ZAdd (f1JetCoeff N (r + 1) L) (f1ZSmul (-1) (f1JetCoeff N (r + 1) R)) := by
                ext e y p; unfold Δ f1ZSub f1ZAdd f1ZSmul; ring
              rw [hEq, hZP.2.2.2.2.2.1 0 0 (O3 i j k) hO3_open
                (f1JetCoeff N (r + 1) L) (f1ZSmul (-1) (f1JetCoeff N (r + 1) R)) (f1ZCoordY s)
                (fun l => show AnalyticOnNhd ℂ (f1Piece (f1ToDrop 0 (f1JetCoeff N (r + 1) L)) l) (O3 i j k) from (hL_r.2.2.2 l).1)
                (fun l => ((hZA.2.2.2.2.1 (O3 i j k) 0 (-1) _ hR_r).2.2.2.1 l).1) d q hq]
              unfold f1ZAdd
              rw [hZP.2.2.2.2.2.2.2.1 0 0 (O3 i j k) hO3_open (-1) _ _ (fun l => (hR_r.2.2.2.1 l).1) d q hq]
              unfold f1ZSmul; ring
            have hP_R : f1ZProd 0 0 (f1ZCoordY s) (f1ZAdjoint 0 Δ) d q.1 q.2 =
                f1ZProd 0 0 (f1ZCoordY s) (f1ZAdjoint 0 (f1JetCoeff N (r + 1) L)) d q.1 q.2 -
                f1ZProd 0 0 (f1ZCoordY s) (f1ZAdjoint 0 (f1JetCoeff N (r + 1) R)) d q.1 q.2 := by
              have hAdj_eq : f1ZEqOn (O3 i j k) (f1ZAdjoint 0 Δ)
                  (f1ZAdd (f1ZAdjoint 0 (f1JetCoeff N (r + 1) L)) (f1ZSmul (-1) (f1ZAdjoint 0 (f1JetCoeff N (r + 1) R)))) := by
                intro e z hz
                have hEq : Δ = f1ZAdd (f1JetCoeff N (r + 1) L) (f1ZSmul (-1) (f1JetCoeff N (r + 1) R)) := by
                  ext e' y' p'; unfold Δ f1ZSub f1ZAdd f1ZSmul; ring
                rw [hEq, hZP.2.2.2.2.2.2.2.2.2.2.2.2.1 0 (O3 i j k) hO3_open hO3_conic
                  (f1JetCoeff N (r + 1) L) (f1ZSmul (-1) (f1JetCoeff N (r + 1) R))
                  (fun l => show AnalyticOnNhd ℂ (f1Piece (f1ToDrop 0 (f1JetCoeff N (r + 1) L)) l) (O3 i j k) from (hL_r.2.2.2 l).1)
                  (fun l => ((hZA.2.2.2.2.1 (O3 i j k) 0 (-1) _ hR_r).2.2.2.1 l).1) e z hz]
                unfold f1ZAdd
                rw [hZP.2.2.2.2.2.2.2.2.2.2.2.2.2 0 (O3 i j k) hO3_open hO3_conic (-1) _ (fun l => (hR_r.2.2.2.1 l).1) e z hz]
              have hLadj_ana : ∀ l, AnalyticOnNhd ℂ (f1Piece (f1ToDrop 0 (f1ZAdjoint 0 (f1JetCoeff N (r + 1) L))) l) (O3 i j k) := by
                intro l z hz; unfold f1Piece f1ToDrop f1ZAdjoint f1OfDrop
                simp only [show (0 : ℤ) - (l : ℤ) ≤ 0 by omega, ↓reduceIte, show ((0 : ℤ) - ((0 : ℤ) - (l : ℤ))).toNat = l by omega]
                unfold f1DropAdjoint f1MultiSum
                refine Finset.analyticAt_fun_sum _ fun b _ => Finset.analyticAt_fun_sum _ fun a0 _ => Finset.analyticAt_fun_sum _ fun a1 _ => ?_
                have hNeg : AnalyticOnNhd ℂ (f1NegMom (f1Piece (f1ToDrop 0 (f1JetCoeff N (r + 1) L)) b)) (O3 i j k) := fun u hu => by
                  let M : F1PhasePt →L[ℂ] F1PhasePt := (ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod (-(ContinuousLinearMap.snd ℂ F1Coord F1Coord))
                  exact ((hL_r.2.2.2 b).1 (M u) (by simpa [M] using hO3_conic u hu (-1) (by norm_num))).comp (M.analyticAt u)
                exact analyticAt_const.mul (s7DirD_iter_analyticOnNhd _ _ (s7DirD_iter_analyticOnNhd _ _ (s7DirD_iter_analyticOnNhd _ _
                  (s7DirD_iter_analyticOnNhd _ _ (s7DirD_iter_analyticOnNhd _ _ (s7DirD_iter_analyticOnNhd _ _ hNeg))))) z hz)
              have hRadj_A := hZA.2.2.2.2.2.2.2.2.1 (O3 i j k) 0 _ hR_r
              rw [hZP.1 (O3 i j k) hO3_open 0 0 _ _ _ _ (fun _ _ _ => rfl) hAdj_eq d q hq,
                hZP.2.2.2.2.2.2.1 0 0 (O3 i j k) hO3_open _ _ _ hLadj_ana
                  (fun l => ((hZA.2.2.2.2.1 (O3 i j k) 0 (-1) _ hRadj_A).2.2.2.1 l).1) d q hq]
              unfold f1ZAdd
              rw [hZP.2.2.2.2.2.2.2.2.1 0 0 (O3 i j k) hO3_open (-1) _ _ (fun l => (hRadj_A.2.2.2.1 l).1) d q hq]
              unfold f1ZSmul; ring
            rw [hP_L, hP_R]; linear_combination hC
          -- Substitute `hΔ_skew` (`Δ^* = -Δ`):
          have hSkew_sub : f1ZProd 0 0 (f1ZCoordY s) (f1ZAdjoint 0 Δ) d q.1 q.2 = -f1ZProd 0 0 (f1ZCoordY s) Δ d q.1 q.2 := by
            rw [hZP.1 (O3 i j k) hO3_open 0 0 _ _ _ _ (fun _ _ _ => rfl) hΔ_skew d q hq,
              hZP.2.2.2.2.2.2.2.2.1 0 0 (O3 i j k) hO3_open (-1) _ _
                (fun l => show AnalyticOnNhd ℂ (f1Piece (f1ToDrop 0 Δ) l) (O3 i j k) from (hΔ_FA.2.2.2 l).1) d q hq]
            unfold f1ZSmul; ring
          unfold f1ZComm f1ZSub f1ZZero; rw [hSkew_sub] at hDiff_sum; linear_combination hDiff_sum
        -- Step C: Apply Lemma F.8 Clause 5a (centrality rigidity) to `Q := 1 + Δ`!
        let Q1 : F1ZSym := f1ZAdd f1ZOne Δ
        have hQ1_FA : f1ZIsFormalAnalytic 0 (O3 i j k) Q1 :=
          ⟨hO3_open, hO3_conic, fun d hd q hq => by unfold Q1 f1ZAdd; rw [(hZA.2.1 (O3 i j k) hO3_open hO3_conic).1 d hd q hq, hΔ_FA.2.2.1 d hd q hq, add_zero],
           fun l => ⟨fun q hq => (((hZA.2.1 (O3 i j k) hO3_open hO3_conic).2.2.2.1 l).1 q hq).add ((hΔ_FA.2.2.2 l).1 q hq),
             fun q hq lam hlam => by
               have h1 := ((hZA.2.1 (O3 i j k) hO3_open hO3_conic).2.2.2.1 l).2 q hq lam hlam
               have h2 := (hΔ_FA.2.2.2 l).2 q hq lam hlam
               unfold f1Piece f1ToDrop at h1; unfold f1ZPiece at h2
               unfold f1ZPiece Q1 f1ZAdd; rw [h1, h2]; ring⟩⟩
        have hQ1_1U : f1FirstUnitClass (O3 i j k) Q1 :=
          ⟨hQ1_FA.2.2.1, fun q hq => by
            unfold Q1 f1ZAdd Δ f1ZSub
            rw [hL_pos0 (r + 1) ha (Nat.succ_ne_zero r) q hq, hR_pos0 (r + 1) ha (Nat.succ_ne_zero r) q hq]
            simp [f1ZOne, f1OfDrop, f1DropOne]⟩
        have hQ1_comm : ∀ s : Fin 3, f1ZEqOn (O3 i j k) (f1ZComm 0 0 Q1 (f1ZCoordY s)) f1ZZero := by
          intro s d q hq
          unfold Q1 f1ZComm f1ZSub
          rw [hZP.2.2.2.2.2.1 0 0 (O3 i j k) hO3_open f1ZOne Δ _ (fun l => ((hZA.2.1 (O3 i j k) hO3_open hO3_conic).2.2.2.1 l).1)
              (fun l => (hΔ_FA.2.2.2 l).1) d q hq,
            hZP.2.2.2.2.2.2.1 0 0 (O3 i j k) hO3_open _ f1ZOne Δ (fun l => ((hZA.2.1 (O3 i j k) hO3_open hO3_conic).2.2.2.1 l).1)
              (fun l => (hΔ_FA.2.2.2 l).1) d q hq]
          unfold f1ZAdd
          rw [hZP.2.2.2.1 (O3 i j k) 0 _ (s7CoordY_isAnalytic hO3_open hO3_conic s) d q hq,
            hZP.2.2.2.2.1 (O3 i j k) 0 _ (s7CoordY_isAnalytic hO3_open hO3_conic s) d q hq]
          have hc := hΔ_comm s d q hq
          unfold f1ZComm f1ZSub f1ZZero at hc; unfold f1ZZero; linear_combination hc
        have hQ1_one := hF8.2.2.2.2.1.1 (O3 i j k) Q1 hQ1_FA hQ1_1U hQ1_comm
        intro d q hq
        have h1 := hQ1_one d q hq
        unfold Q1 f1ZAdd Δ f1ZSub at h1
        linear_combination h1
  -- (4d-1) and (4d-2): Literal invariance of principal symbols and `𝒰₁` (`f1ModFNeg2`) via `h4b` + `s7Ad_normUnit_invariance`:
  have h4d1 : ∀ i j m P, f1ZIsAnalytic m (U j) P →
      let P_const : F1JetSym N := f1JetOfCoeffs N fun k => if k = 0 then P else f1ZZero
      ∀ q ∈ O i j,
        f1JetPrincipal N m (f4ParamJet N 0 (fun a => φ_an i j a m P)) q =
          f1JetPrincipal N m (φ_old i j m P_const) q := by
    intro i j m P hP P_const q hq
    have hO := hRef.2.1 i j
    have hInv := (s7Ad_normUnit_invariance hJE hO.1 hO.2.1 (h4a i j).1 (h4a i j).2.1 (h4a i j).2.2).1
    have hφ0P_A : f1ZIsAnalytic m (O i j) (φ0 i j P) := ((hRef.2.2.2.2.1 i j).2.2.2.2.1 m P hP).1
    have hExtP_A : ∀ r ≤ N, f1ZIsAnalytic m (O i j) (f1JetCoeff N r (f1JetExtend N (φ0 i j) P_const)) := by
      have hExt := s7JetExtend_laws (N := N) (hRef.2.2.2.2.1 i j)
      refine hExt.2.1 m P_const fun r hr => ?_
      have hEq : f1JetCoeff N r P_const = if r = 0 then P else f1ZZero := by
        ext e y p; unfold P_const; rw [s7JetCoeff_ofCoeffs N r hr]
      rw [hEq]; split_ifs
      · exact hP
      · exact hZA.1 (U j) (hRef.1 j).1 (hRef.1 j).2 m
    have hAdB := hBCH.2.2.1.1 N m (O i j) hO.1 hO.2.1 (B_old i j) (f1JetExtend N (φ0 i j) P_const)
      (hBold i j).1 (hBold i j).2.1 hExtP_A
    have hφold_A : ∀ r ≤ N, f1ZIsAnalytic m (O i j) (f1JetCoeff N r (φ_old i j m P_const)) := by
      have hSumA := hBCH.1.2.2.2.2.2.2.2.2.2.2 ℕ (Finset.range (N + 1)) N m (O i j) hO.1 hO.2.1 _ fun l _ a ha => by
        have hEq : f1JetCoeff N a (fun d y p => ((l.factorial : ℂ))⁻¹ •
              (fun X => f1JetSub N (f1JetProd N 1 m (B_old i j) X) (f1JetProd N m 1 X (B_old i j)))^[l]
                (f1JetExtend N (φ0 i j) P_const) d y p) =
            f1ZSmul ((l.factorial : ℂ))⁻¹ (f1JetCoeff N a
              ((fun X => f1JetSub N (f1JetProd N 1 m (B_old i j) X) (f1JetProd N m 1 X (B_old i j)))^[l]
                (f1JetExtend N (φ0 i j) P_const))) := by ext e y p; exact s7JetCoeff_smul N a _ _ e y p
        rw [hEq]; exact hZA.2.2.2.2.1 (O i j) m _ _ ((hAdB.1 l).1 a ha)
      exact fun r hr => hZA.2.2.2.2.2.2.2.2.2.1 (O i j) m _ _ (hSumA r hr)
        (fun e z hz => ((s7JetEqOn_iff_coeff N (O i j) _ _).mp hAdB.2 r hr e z hz).symm)
    unfold f1JetPrincipal
    rw [h4b i j m P hP m q hq]
    exact hInv m (φ_old i j m P_const) hφold_A q hq
  have h4d2 : ∀ i j G, f1ZIsAnalytic 0 (U j) G → f1FirstUnitClass (U j) G →
      let G_const : F1JetSym N := f1JetOfCoeffs N fun k => if k = 0 then G else f1ZZero
      ∀ k ≤ N,
        f1ModFNeg2 (O i j)
          (f1JetCoeff N k (f4ParamJet N 0 (fun a => φ_an i j a 0 G)))
          (f1JetCoeff N k (φ_old i j 0 G_const)) ∧
        f1ModFNeg2 (O i j)
          (f1JetCoeff N k (f1JetAd N 0 0 (W i j) (f1JetAdjoint N 0 (W i j)) G_const))
          (f1JetCoeff N k G_const) := by
    intro i j G hG _ G_const k hk
    have hO := hRef.2.1 i j
    have hInv := (s7Ad_normUnit_invariance hJE hO.1 hO.2.1 (h4a i j).1 (h4a i j).2.1 (h4a i j).2.2).2
    have hExtG_A : ∀ r ≤ N, f1ZIsAnalytic 0 (O i j) (f1JetCoeff N r (f1JetExtend N (φ0 i j) G_const)) := by
      have hExt := s7JetExtend_laws (N := N) (hRef.2.2.2.2.1 i j)
      refine hExt.2.1 0 G_const fun r hr => ?_
      have hEq : f1JetCoeff N r G_const = if r = 0 then G else f1ZZero := by
        ext e y p; unfold G_const; rw [s7JetCoeff_ofCoeffs N r hr]
      rw [hEq]; split_ifs
      · exact hG
      · exact hZA.1 (U j) (hRef.1 j).1 (hRef.1 j).2 0
    have hAdB := hBCH.2.2.1.1 N 0 (O i j) hO.1 hO.2.1 (B_old i j) (f1JetExtend N (φ0 i j) G_const)
      (hBold i j).1 (hBold i j).2.1 hExtG_A
    have hφold_A : ∀ r ≤ N, f1ZIsAnalytic 0 (O i j) (f1JetCoeff N r (φ_old i j 0 G_const)) := by
      have hSumA := hBCH.1.2.2.2.2.2.2.2.2.2.2 ℕ (Finset.range (N + 1)) N 0 (O i j) hO.1 hO.2.1 _ fun l _ a ha => by
        have hEq : f1JetCoeff N a (fun d y p => ((l.factorial : ℂ))⁻¹ •
              (fun X => f1JetSub N (f1JetProd N 1 0 (B_old i j) X) (f1JetProd N 0 1 X (B_old i j)))^[l]
                (f1JetExtend N (φ0 i j) G_const) d y p) =
            f1ZSmul ((l.factorial : ℂ))⁻¹ (f1JetCoeff N a
              ((fun X => f1JetSub N (f1JetProd N 1 0 (B_old i j) X) (f1JetProd N 0 1 X (B_old i j)))^[l]
                (f1JetExtend N (φ0 i j) G_const))) := by ext e y p; exact s7JetCoeff_smul N a _ _ e y p
        rw [hEq]; exact hZA.2.2.2.2.1 (O i j) 0 _ _ ((hAdB.1 l).1 a ha)
      exact fun r hr => hZA.2.2.2.2.2.2.2.2.2.1 (O i j) 0 _ _ (hSumA r hr)
        (fun e z hz => ((s7JetEqOn_iff_coeff N (O i j) _ _).mp hAdB.2 r hr e z hz).symm)
    constructor
    · have hEqk := (s7JetEqOn_iff_coeff N (O i j) _ _).mp (h4b i j 0 G hG) k hk
      have hM := hInv (φ_old i j 0 G_const) hφold_A k hk
      exact ⟨fun q hq => (hEqk 0 q hq).trans (hM.1 q hq), fun q hq => (hEqk (-1) q hq).trans (hM.2 q hq)⟩
    · -- Direct degree-0 & degree-(-1) calculation for `Ad(W i j) G_const` (zero derivatives of `G` enter!):
      have hW0 : ∀ r ≤ N, ∀ q ∈ O i j, f1JetCoeff N r (W i j) 0 q.1 q.2 = if r = 0 then 1 else 0 :=
        fun r hr q hq => (s7JetCoeff_one_iff N (W i j 0 q.1 q.2)).mp ((h4a i j).2.1.2 q hq) r hr
      have hWadj0 : ∀ r ≤ N, ∀ q ∈ O i j, f1JetCoeff N r (f1JetAdjoint N 0 (W i j)) 0 q.1 q.2 = if r = 0 then 1 else 0 := by
        intro r hr q hq
        unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs N r hr]
        unfold f1ZAdjoint f1OfDrop; rw [ite_eq_left le_rfl, show (0 - 0 : ℤ).toNat = 0 by rfl]
        have h0 := (hF1.2.2.1 (O i j) 0 0 (f1ToDrop 0 (f1JetCoeff N r (W i j))) (f1ToDrop 0 (f1JetCoeff N r (W i j)))
          ((h4a i j).1 r hr).2 ((h4a i j).1 r hr).2).2.2.2.2.1 q hq
        exact (by simpa [f1ToDrop] using h0 : f1DropAdjoint (f1ToDrop 0 (f1JetCoeff N r (W i j))) 0 q.1 q.2 = f1JetCoeff N r (W i j) 0 q.1 q.2).trans (hW0 r hr q hq)
      have hProd0 : ∀ (A B : F1ZSym) (q : F1PhasePt), f1ZProd 0 0 A B 0 q.1 q.2 = A 0 q.1 q.2 * B 0 q.1 q.2 := by
        intro A B q; unfold f1ZProd f1OfDrop; rw [ite_eq_left (by omega : (0 : ℤ) ≤ 0 + 0), show (0 + 0 - 0 : ℤ).toNat = 0 by rfl]
        simp [f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop]
      have hProdM1_constL : ∀ (A B : F1ZSym) (c : ℂ), (∀ q ∈ O i j, A 0 q.1 q.2 = c) →
          ∀ q ∈ O i j, f1ZProd 0 0 A B (-1) q.1 q.2 = c * B (-1) q.1 q.2 + A (-1) q.1 q.2 * B 0 q.1 q.2 := by
        intro A B c hA q hq
        unfold f1ZProd f1OfDrop; rw [ite_eq_left (by omega : (-1 : ℤ) ≤ 0 + 0), show (0 + 0 - (-1) : ℤ).toNat = 1 by rfl]
        unfold f1DropProd; rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.sub_zero, Nat.sub_self, Finset.sum_range_succ]
        have h00 : f1MultiSum 1 (fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop 0 A) 0) q *
            f1IterY α (f1Piece (f1ToDrop 0 B) 0) q) = 0 := by
          unfold f1MultiSum; refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
          have ha0' := Finset.mem_range.mp ha0; have ha1' := Finset.mem_range.mp ha1
          set α : Fin 3 → ℕ := ![a0, a1, 1 - a0 - a1]
          have hpos : 1 ≤ α 0 + α 1 + α 2 := by simp [α]; omega
          have hP0 : f1IterP α (f1Piece (f1ToDrop 0 A) 0) q = 0 := by
            rw [s7IterP_congr α hO.1 (fun w hw => show f1Piece (f1ToDrop 0 A) 0 w = c from hA w hw) hq]
            unfold f1IterP; simp only [s7DP_eq]
            by_cases h0 : 0 < α 0
            · obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α 0 ≠ 0)
              have hc : (s7DirD (s7DirP 0))^[α 0] (fun _ => c) = fun _ => 0 := by
                ext w; rw [hu, Function.iterate_succ_apply]
                have h1 : s7DirD (s7DirP 0) (fun _ => c) = fun _ => 0 := funext fun v => s7DirD_const _ c v
                rw [h1]; exact s7DirD_iter_zero _ u isOpen_univ w trivial
              rw [hc]
              have h2 : (s7DirD (s7DirP 1))^[α 1] (fun _ => (0 : ℂ)) = fun _ => 0 := funext fun v => s7DirD_iter_zero _ _ isOpen_univ v trivial
              rw [h2]; exact s7DirD_iter_zero _ _ isOpen_univ q trivial
            · rw [show α 0 = 0 by omega, Function.iterate_zero_apply]
              by_cases h1 : 0 < α 1
              · obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α 1 ≠ 0)
                have hc : (s7DirD (s7DirP 1))^[α 1] (fun _ => c) = fun _ => 0 := by
                  ext w; rw [hu, Function.iterate_succ_apply]
                  have h1' : s7DirD (s7DirP 1) (fun _ => c) = fun _ => 0 := funext fun v => s7DirD_const _ c v
                  rw [h1']; exact s7DirD_iter_zero _ u isOpen_univ w trivial
                rw [hc]; exact s7DirD_iter_zero _ _ isOpen_univ q trivial
              · rw [show α 1 = 0 by omega, Function.iterate_zero_apply]
                obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α 2 ≠ 0)
                rw [hu, Function.iterate_succ_apply]
                have h2' : s7DirD (s7DirP 2) (fun _ => c) = fun _ => 0 := funext fun v => s7DirD_const _ c v
                rw [h2']; exact s7DirD_iter_zero _ u isOpen_univ q trivial
          dsimp only; rw [hP0, mul_zero, zero_mul]
        have h01 : f1MultiSum 0 (fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop 0 A) 0) q *
            f1IterY α (f1Piece (f1ToDrop 0 B) 1) q) = c * B (-1) q.1 q.2 := by
          simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop, hA q hq]
        have h10 : f1MultiSum 0 (fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop 0 A) 1) q *
            f1IterY α (f1Piece (f1ToDrop 0 B) 0) q) = A (-1) q.1 q.2 * B 0 q.1 q.2 := by
          simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop]
        simp only [Finset.sum_range_zero, zero_add]
        rw [show (q.1, q.2) = q from rfl, h00, h01, h10, zero_add]
      have hProdM1_constR : ∀ (A B : F1ZSym) (c : ℂ), (∀ q ∈ O i j, B 0 q.1 q.2 = c) →
          ∀ q ∈ O i j, f1ZProd 0 0 A B (-1) q.1 q.2 = A 0 q.1 q.2 * B (-1) q.1 q.2 + A (-1) q.1 q.2 * c := by
        intro A B c hB q hq
        unfold f1ZProd f1OfDrop; rw [ite_eq_left (by omega : (-1 : ℤ) ≤ 0 + 0), show (0 + 0 - (-1) : ℤ).toNat = 1 by rfl]
        unfold f1DropProd; rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.sub_zero, Nat.sub_self, Finset.sum_range_succ]
        have h00 : f1MultiSum 1 (fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop 0 A) 0) q *
            f1IterY α (f1Piece (f1ToDrop 0 B) 0) q) = 0 := by
          unfold f1MultiSum; refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
          have ha0' := Finset.mem_range.mp ha0; have ha1' := Finset.mem_range.mp ha1
          set α : Fin 3 → ℕ := ![a0, a1, 1 - a0 - a1]
          have hpos : 1 ≤ α 0 + α 1 + α 2 := by simp [α]; omega
          have hY0 : f1IterY α (f1Piece (f1ToDrop 0 B) 0) q = 0 := by
            rw [s7IterY_congr α hO.1 (fun w hw => show f1Piece (f1ToDrop 0 B) 0 w = c from hB w hw) hq]
            unfold f1IterY; simp only [s7DY_eq]
            by_cases h0 : 0 < α 0
            · obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α 0 ≠ 0)
              have hc : (s7DirD (s7DirY 0))^[α 0] (fun _ => c) = fun _ => 0 := by
                ext w; rw [hu, Function.iterate_succ_apply]
                have h1 : s7DirD (s7DirY 0) (fun _ => c) = fun _ => 0 := funext fun v => s7DirD_const _ c v
                rw [h1]; exact s7DirD_iter_zero _ u isOpen_univ w trivial
              rw [hc]
              have h2 : (s7DirD (s7DirY 1))^[α 1] (fun _ => (0 : ℂ)) = fun _ => 0 := funext fun v => s7DirD_iter_zero _ _ isOpen_univ v trivial
              rw [h2]; exact s7DirD_iter_zero _ _ isOpen_univ q trivial
            · rw [show α 0 = 0 by omega, Function.iterate_zero_apply]
              by_cases h1 : 0 < α 1
              · obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α 1 ≠ 0)
                have hc : (s7DirD (s7DirY 1))^[α 1] (fun _ => c) = fun _ => 0 := by
                  ext w; rw [hu, Function.iterate_succ_apply]
                  have h1' : s7DirD (s7DirY 1) (fun _ => c) = fun _ => 0 := funext fun v => s7DirD_const _ c v
                  rw [h1']; exact s7DirD_iter_zero _ u isOpen_univ w trivial
                rw [hc]; exact s7DirD_iter_zero _ _ isOpen_univ q trivial
              · rw [show α 1 = 0 by omega, Function.iterate_zero_apply]
                obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α 2 ≠ 0)
                rw [hu, Function.iterate_succ_apply]
                have h2' : s7DirD (s7DirY 2) (fun _ => c) = fun _ => 0 := funext fun v => s7DirD_const _ c v
                rw [h2']; exact s7DirD_iter_zero _ u isOpen_univ q trivial
          dsimp only; rw [hY0, mul_zero]
        have h01 : f1MultiSum 0 (fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop 0 A) 0) q *
            f1IterY α (f1Piece (f1ToDrop 0 B) 1) q) = A 0 q.1 q.2 * B (-1) q.1 q.2 := by
          simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop]
        have h10 : f1MultiSum 0 (fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1Piece (f1ToDrop 0 A) 1) q *
            f1IterY α (f1Piece (f1ToDrop 0 B) 0) q) = A (-1) q.1 q.2 * c := by
          simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop, hB q hq]
        simp only [Finset.sum_range_zero, zero_add]
        rw [show (q.1, q.2) = q from rfl, h00, h01, h10, zero_add]
      have hWG_0 : ∀ a ≤ N, ∀ q ∈ O i j,
          f1JetCoeff N a (f1JetProd N 0 0 (W i j) G_const) 0 q.1 q.2 = if a = 0 then G 0 q.1 q.2 else 0 := by
        intro a ha q hq
        unfold f1JetProd; rw [s7JetCoeff_ofCoeffs N a ha, Finset.sum_eq_single a]
        · rw [Nat.sub_self, hProd0, hW0 a ha q hq]
          unfold G_const; rw [s7JetCoeff_ofCoeffs N 0 (Nat.zero_le N), ite_eq_left rfl]; split_ifs <;> ring
        · intro b hb hba
          have hab0 : a - b ≠ 0 := by have := Finset.mem_range.mp hb; omega
          rw [hProd0]; unfold G_const; rw [s7JetCoeff_ofCoeffs N (a - b) (by omega), ite_eq_right hab0]; simp [f1ZZero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self a)) hnot
      have hWG_M1 : ∀ a ≤ N, ∀ q ∈ O i j,
          f1JetCoeff N a (f1JetProd N 0 0 (W i j) G_const) (-1) q.1 q.2 =
            (if a = 0 then G (-1) q.1 q.2 else 0) + f1JetCoeff N a (W i j) (-1) q.1 q.2 * G 0 q.1 q.2 := by
        intro a ha q hq
        unfold f1JetProd; rw [s7JetCoeff_ofCoeffs N a ha, Finset.sum_eq_single a]
        · have hG0 : f1JetCoeff N 0 G_const = G := by
            ext e y p; unfold G_const; rw [s7JetCoeff_ofCoeffs N 0 (Nat.zero_le N), ite_eq_left rfl]
          rw [Nat.sub_self, hProdM1_constL _ _ (if a = 0 then 1 else 0) (hW0 a ha) q hq, hG0]
          split_ifs <;> ring
        · intro b hb hba
          have hab0 : a - b ≠ 0 := by have := Finset.mem_range.mp hb; omega
          have hG0 : f1JetCoeff N (a - b) G_const = f1ZZero := by
            ext e y p; unfold G_const; rw [s7JetCoeff_ofCoeffs N (a - b) (by omega), ite_eq_right hab0]
          rw [hG0]; exact s7ZProd_zero_right 0 0 _ (-1) q
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self a)) hnot
      have hW_sumM1 : ∀ q ∈ O i j,
          f1JetCoeff N k (W i j) (-1) q.1 q.2 + f1JetCoeff N k (f1JetAdjoint N 0 (W i j)) (-1) q.1 q.2 = 0 := by
        intro q hq
        have hu := (s7JetEqOn_iff_coeff N (O i j) _ _).mp (h4a i j).2.2.1 k hk (-1) q hq
        rw [s7JetCoeff_one N k hk] at hu
        have h1m1 : (if k = 0 then f1ZOne (-1) q.1 q.2 else 0) = 0 := by
          split_ifs <;> simp [f1ZOne, f1OfDrop, f1DropOne]
        rw [h1m1] at hu
        unfold f1JetProd at hu; rw [s7JetCoeff_ofCoeffs N k hk] at hu
        have hEval : (∑ a ∈ Finset.range (k + 1),
              f1ZProd 0 0 (f1JetCoeff N a (f1JetAdjoint N 0 (W i j))) (f1JetCoeff N (k - a) (W i j)) (-1) q.1 q.2) =
            f1JetCoeff N k (W i j) (-1) q.1 q.2 + f1JetCoeff N k (f1JetAdjoint N 0 (W i j)) (-1) q.1 q.2 := by
          have h1 : ∀ a ∈ Finset.range (k + 1),
              f1ZProd 0 0 (f1JetCoeff N a (f1JetAdjoint N 0 (W i j))) (f1JetCoeff N (k - a) (W i j)) (-1) q.1 q.2 =
              (if a = 0 then f1JetCoeff N k (W i j) (-1) q.1 q.2 else 0) +
              (if a = k then f1JetCoeff N k (f1JetAdjoint N 0 (W i j)) (-1) q.1 q.2 else 0) := by
            intro a ha
            have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            rw [hProdM1_constL _ _ (if a = 0 then 1 else 0) (hWadj0 a (by omega)) q hq, hW0 (k - a) (by omega) q hq]
            by_cases ha0 : a = 0 <;> by_cases hka : k - a = 0
            · have hk0 : k = 0 := by omega
              subst ha0; subst hk0; simp
            · have hk0 : k ≠ 0 := by omega
              subst ha0; simp [hk0, hk0.symm]
            · have haeq : a = k := by omega
              subst haeq; simp [ha0]
            · have hne : a ≠ k := by omega
              simp [ha0, hka, hne]
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range (k + 1)) 0,
            Finset.sum_ite_eq' (Finset.range (k + 1)) k, ite_eq_left (Finset.mem_range.mpr (Nat.succ_pos k)),
            ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_self k))]
        rw [hEval] at hu; exact hu
      refine ⟨fun q hq => ?_, fun q hq => ?_⟩
      · change f1JetCoeff N k (f1JetOfCoeffs N fun r d y p =>
          ∑ a ∈ Finset.range (r + 1),
            f1ZProd (0 + 0) 0 (f1JetCoeff N a (f1JetProd N 0 0 (W i j) G_const))
              (f1JetCoeff N (r - a) (f1JetAdjoint N 0 (W i j))) d y p) 0 q.1 q.2 = _
        rw [s7JetCoeff_ofCoeffs N k hk, Finset.sum_eq_single k]
        · rw [Nat.sub_self, show (0 + 0 : ℤ) = 0 from rfl, hProd0, hWG_0 k hk q hq, hWadj0 0 (Nat.zero_le N) q hq, ite_eq_left rfl, mul_one]
          unfold G_const; rw [s7JetCoeff_ofCoeffs N k hk]; split_ifs <;> rfl
        · intro a ha hak
          have hka0 : k - a ≠ 0 := by have := Finset.mem_range.mp ha; omega
          rw [show (0 + 0 : ℤ) = 0 from rfl, hProd0, hWadj0 (k - a) (by omega) q hq, ite_eq_right hka0, mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hnot
      · change f1JetCoeff N k (f1JetOfCoeffs N fun r d y p =>
          ∑ a ∈ Finset.range (r + 1),
            f1ZProd (0 + 0) 0 (f1JetCoeff N a (f1JetProd N 0 0 (W i j) G_const))
              (f1JetCoeff N (r - a) (f1JetAdjoint N 0 (W i j))) d y p) (-1) q.1 q.2 = _
        rw [s7JetCoeff_ofCoeffs N k hk]
        have hEval : (∑ a ∈ Finset.range (k + 1),
              f1ZProd (0 + 0) 0 (f1JetCoeff N a (f1JetProd N 0 0 (W i j) G_const))
                (f1JetCoeff N (k - a) (f1JetAdjoint N 0 (W i j))) (-1) q.1 q.2) =
            (if k = 0 then G (-1) q.1 q.2 else 0) +
              G 0 q.1 q.2 * (f1JetCoeff N k (W i j) (-1) q.1 q.2 + f1JetCoeff N k (f1JetAdjoint N 0 (W i j)) (-1) q.1 q.2) := by
          have h1 : ∀ a ∈ Finset.range (k + 1),
              f1ZProd (0 + 0) 0 (f1JetCoeff N a (f1JetProd N 0 0 (W i j) G_const))
                (f1JetCoeff N (k - a) (f1JetAdjoint N 0 (W i j))) (-1) q.1 q.2 =
              (if a = 0 then G 0 q.1 q.2 * f1JetCoeff N k (f1JetAdjoint N 0 (W i j)) (-1) q.1 q.2 else 0) +
              (if a = k then (if k = 0 then G (-1) q.1 q.2 else 0) + f1JetCoeff N k (W i j) (-1) q.1 q.2 * G 0 q.1 q.2 else 0) := by
            intro a ha
            have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            rw [show (0 + 0 : ℤ) = 0 from rfl,
              hProdM1_constR _ _ (if k - a = 0 then 1 else 0) (hWadj0 (k - a) (by omega)) q hq,
              hWG_0 a (by omega) q hq, hWG_M1 a (by omega) q hq]
            by_cases ha0 : a = 0 <;> by_cases hka : k - a = 0
            · have hk0 : k = 0 := by omega
              subst ha0; subst hk0; simp
            · have hk0 : k ≠ 0 := by omega
              subst ha0; simp [hk0, hk0.symm]
            · have haeq : a = k := by omega
              subst haeq; simp [ha0]
            · have hne : a ≠ k := by omega
              simp [ha0, hka, hne]
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range (k + 1)) 0,
            Finset.sum_ite_eq' (Finset.range (k + 1)) k, ite_eq_left (Finset.mem_range.mpr (Nat.succ_pos k)),
            ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_self k))]
          ring
        rw [hEval, hW_sumM1 q hq, mul_zero, add_zero]
        unfold G_const; rw [s7JetCoeff_ofCoeffs N k hk]; split_ifs <;> rfl
  exact ⟨h4a, h4b, h4c, h4d1, h4d2⟩


/-- Clause (5): Concrete nontrivial witness over `A_2` with `W_2(-1)(0, ![1,0,0]) = 1/2 ≠ 0`. -/
private theorem s7Clause5 (hF1 : T_f_1_local_model_v1) :
    ∃ (B_an : ℂ → F1ZSym) (B_old : F1JetSym 2),
      f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) 2) f1ConicSector B_an ∧
      (∀ a ∈ Metric.ball (0 : ℂ) 2,
        f1ZEqOn f1ConicSector (f1ZAdjoint 1 (B_an a)) (f1ZSmul (-1) (B_an a))) ∧
      (∀ r ≤ 2, f1ZIsAnalytic 1 f1ConicSector (f1JetCoeff 2 r B_old)) ∧
      f1JetInIdeal 2 f1ConicSector B_old ∧
      f1JetEqOn 2 f1ConicSector (f1JetAdjoint 2 1 B_old) (f1JetNeg 2 B_old) ∧
      let b : ℕ → F1ZSym := fun k d y p =>
        ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => B_an a d y p) 0
      let W : F1JetSym 2 := f4FiniteEquivUnit 2 (f4FiniteFundUnit 2 b) B_old
      f1JetIsNormalizedUnit 2 f1ConicSector W ∧
      f1JetIsUnitary 2 0 f1ConicSector W ∧
      ∃ q ∈ f1ConicSector, f1JetCoeff 2 2 W (-1) q.1 q.2 ≠ 0 := by
  have hSec_open : IsOpen f1ConicSector := isOpen_ne.preimage
    ((continuous_apply 0).comp continuous_snd)
  have hSec_conic : f1IsConic f1ConicSector := fun q hq c hc => by
    change c * q.2 0 ≠ 0; exact mul_ne_zero hc hq
  let P0_sym : F1ZSym := f1OfDrop 1 (fun r _ p => if r = 0 then p 0 else 0)
  let Pinv_sym : F1ZSym := f1OfDrop 1 (fun r _ p => if r = 2 then (p 0)⁻¹ else 0)
  let B_an : ℂ → F1ZSym := fun a => f1OfDrop 1 (fun r _ p => if r = 0 then p 0 else if r = 2 then a * (p 0)⁻¹ else 0)
  let B_old : F1JetSym 2 := f1JetOfCoeffs 2 (fun k => if k = 1 then P0_sym else f1ZZero)
  have hp0_ana : AnalyticOnNhd ℂ (fun q : F1PhasePt => q.2 0) f1ConicSector := fun q _ =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
  have hpinv_ana : AnalyticOnNhd ℂ (fun q : F1PhasePt => (q.2 0)⁻¹) f1ConicSector := fun q hq =>
    (hp0_ana q hq).inv hq
  -- Helper: any purely `p`-dependent function has `f1IterY α f = 0` for `|α| ≥ 1`:
  have hIterY_pOnly : ∀ (α : Fin 3 → ℕ) (f : F1Coord → ℂ),
      1 ≤ α 0 + α 1 + α 2 → ∀ q : F1PhasePt, f1IterY α (fun z => f z.2) q = 0 := by
    intro α f hpos q
    have hD0 : ∀ (i : Fin 3) (g : F1Coord → ℂ) (w : F1PhasePt), s7DirD (s7DirY i) (fun z => g z.2) w = 0 := by
      intro i g w
      have h1 : (fun t : ℂ => g (w.1 + t • Pi.single i 1, w.2).2) = fun _ => g w.2 := rfl
      by_cases hd : DifferentiableAt ℂ (fun z : F1PhasePt => g z.2) w
      · have hline : HasDerivAt (fun t : ℂ => g ((w + t • s7DirY i).2)) (fderiv ℂ (fun z : F1PhasePt => g z.2) w (s7DirY i)) 0 := by
          have hL : HasDerivAt (fun t : ℂ => w + t • s7DirY i) (s7DirY i) 0 := by
            simpa using (hasDerivAt_id (0 : ℂ)).smul_const (s7DirY i) |>.const_add w
          have hd0 : HasFDerivAt (fun z : F1PhasePt => g z.2) (fderiv ℂ (fun z : F1PhasePt => g z.2) w) (w + (0 : ℂ) • s7DirY i) := by
            simpa using hd.hasFDerivAt
          exact hd0.comp_hasDerivAt 0 hL
        have hconst : HasDerivAt (fun t : ℂ => g ((w + t • s7DirY i).2)) 0 0 := by
          have heq : (fun t : ℂ => g ((w + t • s7DirY i).2)) = fun _ => g w.2 := by ext t; simp [s7DirY]
          rw [heq]; exact hasDerivAt_const 0 (g w.2)
        exact hline.unique hconst
      · unfold s7DirD; rw [fderiv_zero_of_not_differentiableAt hd]; simp
    unfold f1IterY; simp only [s7DY_eq]
    by_cases h0 : 0 < α 0
    · obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α 0 ≠ 0)
      have hc : (s7DirD (s7DirY 0))^[α 0] (fun z => f z.2) = fun _ => 0 := by
        ext w; rw [hu, Function.iterate_succ_apply]
        have h1 : s7DirD (s7DirY 0) (fun z => f z.2) = fun _ => 0 := funext fun v => hD0 0 f v
        rw [h1]; exact s7DirD_iter_zero _ u isOpen_univ w trivial
      rw [hc]
      have h2 : (s7DirD (s7DirY 1))^[α 1] (fun _ => (0 : ℂ)) = fun _ => 0 := funext fun v => s7DirD_iter_zero _ _ isOpen_univ v trivial
      rw [h2]; exact s7DirD_iter_zero _ _ isOpen_univ q trivial
    · rw [show α 0 = 0 by omega, Function.iterate_zero_apply]
      by_cases h1 : 0 < α 1
      · obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α 1 ≠ 0)
        have hc : (s7DirD (s7DirY 1))^[α 1] (fun z => f z.2) = fun _ => 0 := by
          ext w; rw [hu, Function.iterate_succ_apply]
          have h1' : s7DirD (s7DirY 1) (fun z => f z.2) = fun _ => 0 := funext fun v => hD0 1 f v
          rw [h1']; exact s7DirD_iter_zero _ u isOpen_univ w trivial
        rw [hc]; exact s7DirD_iter_zero _ _ isOpen_univ q trivial
      · rw [show α 1 = 0 by omega, Function.iterate_zero_apply]
        obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α 2 ≠ 0)
        rw [hu, Function.iterate_succ_apply]
        have h2' : s7DirD (s7DirY 2) (fun z => f z.2) = fun _ => 0 := funext fun v => hD0 2 f v
        rw [h2']; exact s7DirD_iter_zero _ u isOpen_univ q trivial
  -- Helper: `f1ZProd` on purely `p`-dependent symbols reduces to convolution without derivatives!
  have hProd_pOnly : ∀ (m n : ℤ) (F : ℤ → F1Coord → ℂ) (G : ℤ → F1Coord → ℂ),
      (∀ d : ℤ, m < d → ∀ p, F d p = 0) → (∀ d : ℤ, n < d → ∀ p, G d p = 0) →
      ∀ (d : ℤ) (q : F1PhasePt),
        f1ZProd m n (fun e _ p => F e p) (fun e _ p => G e p) d q.1 q.2 =
          if d ≤ m + n then
            ∑ a ∈ Finset.range ((m + n - d).toNat + 1), F (m - (a : ℤ)) q.2 * G (d - (m - (a : ℤ))) q.2
          else 0 := by
    intro m n F G _ _ d q
    unfold f1ZProd f1OfDrop
    by_cases hd : d ≤ m + n
    · rw [ite_eq_left hd, ite_eq_left hd]
      set r := (m + n - d).toNat with hr_def
      unfold f1DropProd
      refine Finset.sum_congr rfl fun a ha => ?_
      have har : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [Finset.sum_eq_single (r - a)]
      · rw [show r - a - (r - a) = 0 by omega]
        simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop]
        have hidx : n - ((r - a : ℕ) : ℤ) = d - (m - (a : ℤ)) := by omega
        rw [hidx]; exact Or.inl rfl
      · intro b hb hbra
        have hblt : b < r - a := by have := Finset.mem_range.mp hb; omega
        unfold f1MultiSum; refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
        have ha0' := Finset.mem_range.mp ha0; have ha1' := Finset.mem_range.mp ha1
        set α : Fin 3 → ℕ := ![a0, a1, r - a - b - a0 - a1]
        have hpos : 1 ≤ α 0 + α 1 + α 2 := by simp [α]; omega
        have hGeq : f1Piece (f1ToDrop n fun e _ p => G e p) b = fun z => G (n - (b : ℤ)) z.2 := rfl
        dsimp only; rw [show (q.1, q.2) = q from rfl, hGeq, hIterY_pOnly α (fun p => G (n - (b : ℤ)) p) hpos q, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right hd, ite_eq_right hd]
  -- Helper: `f1ZAdjoint` on purely `p`-dependent symbols is simply `p ↦ -p`:
  have hAdj_pOnly : ∀ (m : ℤ) (F : ℤ → F1Coord → ℂ) (d : ℤ) (q : F1PhasePt),
      f1ZAdjoint m (fun e _ p => F e p) d q.1 q.2 = if d ≤ m then F d (-q.2) else 0 := by
    intro m F d q
    unfold f1ZAdjoint f1OfDrop
    by_cases hd : d ≤ m
    · rw [ite_eq_left hd, ite_eq_left hd]
      set r := (m - d).toNat with hr_def
      unfold f1DropAdjoint
      rw [Finset.sum_eq_single r]
      · rw [Nat.sub_self]
        simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1NegMom, f1Piece, f1ToDrop]
        have hidx : m - (r : ℤ) = d := by omega
        rw [hidx]
      · intro a ha har
        have halt : a < r := by have := Finset.mem_range.mp ha; omega
        unfold f1MultiSum; refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
        have ha0' := Finset.mem_range.mp ha0; have ha1' := Finset.mem_range.mp ha1
        set α : Fin 3 → ℕ := ![a0, a1, r - a - a0 - a1]
        have hpos : 1 ≤ α 0 + α 1 + α 2 := by simp [α]; omega
        have hY0 : f1IterY α (f1NegMom (f1Piece (f1ToDrop m fun e _ p => F e p) a)) = fun _ => 0 :=
          funext fun w => hIterY_pOnly α (fun p => F (m - (a : ℤ)) (-p)) hpos w
        dsimp only; rw [show (q.1, q.2) = q from rfl, hY0, s7IterP_zero α isOpen_univ q trivial, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) hnot
    · rw [ite_eq_right hd, ite_eq_right hd]
  -- 1. `B_an` is `f4FamilyIsAnalytic 1 (ball 0 2) f1ConicSector` and skew-adjoint:
  have hBan_A : f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) 2) f1ConicSector B_an := by
    refine ⟨⟨Metric.isOpen_ball, hSec_open, hSec_conic, fun a _ d hd q _ => by
        unfold B_an f1OfDrop; rw [ite_eq_right (by omega : ¬ d ≤ 1)], fun r => ⟨fun x hx => ?_, fun a _ q hq c hc => ?_⟩⟩,
      fun S K hS hSD hK hKU => ?_⟩
    · unfold B_an f1OfDrop; simp only [show (1 : ℤ) - (r : ℤ) ≤ 1 by omega, ↓reduceIte,
        show ((1 : ℤ) - ((1 : ℤ) - (r : ℤ))).toNat = r by omega]
      split_ifs
      · exact (hp0_ana x.2 hx.2).comp ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).analyticAt x)
      · exact ((ContinuousLinearMap.fst ℂ ℂ F1PhasePt).analyticAt x).mul
          ((hpinv_ana x.2 hx.2).comp ((ContinuousLinearMap.snd ℂ ℂ F1PhasePt).analyticAt x))
      · exact analyticAt_const
    · unfold f1ZPiece B_an f1OfDrop; simp only [show (1 : ℤ) - (r : ℤ) ≤ 1 by omega, ↓reduceIte,
        show ((1 : ℤ) - ((1 : ℤ) - (r : ℤ))).toNat = r by omega]
      split_ifs with hr0 hr2
      · subst hr0; simp
      · subst hr2
        rw [show (1 : ℤ) - ((2 : ℕ) : ℤ) = -1 by rfl, zpow_neg_one]
        simp only [Pi.smul_apply, smul_eq_mul, mul_inv_rev]; ring
      · simp
    · obtain ⟨M0, hM0, hbd0⟩ : ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ q ∈ K, ‖q.2 0‖ ≤ M0 ∧ ‖(q.2 0)⁻¹‖ ≤ M0 := by
        by_cases hne : K.Nonempty
        · have hc1 : ContinuousOn (fun q : F1PhasePt => ‖q.2 0‖) K :=
            ((continuous_apply 0).comp continuous_snd).norm.continuousOn
          have hc2 : ContinuousOn (fun q : F1PhasePt => ‖(q.2 0)⁻¹‖) K :=
            fun q hq => ((hpinv_ana q (hKU hq)).continuousAt.norm).continuousWithinAt
          obtain ⟨q1, _, hq1⟩ := hK.exists_isMaxOn hne hc1
          obtain ⟨q2, _, hq2⟩ := hK.exists_isMaxOn hne hc2
          exact ⟨max ‖q1.2 0‖ ‖(q2.2 0)⁻¹‖, le_trans (norm_nonneg _) (le_max_left _ _),
            fun q hq => ⟨le_trans (hq1 hq) (le_max_left _ _), le_trans (hq2 hq) (le_max_right _ _)⟩⟩
        · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne; exact ⟨0, le_rfl, fun _ h => h.elim⟩
      refine ⟨2 * M0 + 1, 1, by positivity, one_pos, fun a ha => ⟨by positivity, one_pos, fun r q hq => ?_⟩⟩
      have ha2 : ‖a‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hSD ha
      unfold f1ToDrop B_an f1OfDrop; simp only [show (1 : ℤ) - (r : ℤ) ≤ 1 by omega, ↓reduceIte,
        show ((1 : ℤ) - ((1 : ℤ) - (r : ℤ))).toNat = r by omega, one_pow, mul_one]
      have hfac : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
      split_ifs
      · calc ‖q.2 0‖ ≤ M0 := (hbd0 q hq).1
          _ ≤ 2 * M0 + 1 := by linarith
          _ ≤ (2 * M0 + 1) * (r.factorial : ℝ) := le_mul_of_one_le_right (by positivity) hfac
      · calc ‖a * (q.2 0)⁻¹‖ = ‖a‖ * ‖(q.2 0)⁻¹‖ := norm_mul _ _
          _ ≤ 2 * M0 := mul_le_mul ha2.le (hbd0 q hq).2 (norm_nonneg _) (by positivity)
          _ ≤ 2 * M0 + 1 := by linarith
          _ ≤ (2 * M0 + 1) * (r.factorial : ℝ) := le_mul_of_one_le_right (by positivity) hfac
      · simp; positivity
  have hBan_skew : ∀ a ∈ Metric.ball (0 : ℂ) 2, f1ZEqOn f1ConicSector (f1ZAdjoint 1 (B_an a)) (f1ZSmul (-1) (B_an a)) := by
    intro a _ d q _
    have h1 := hAdj_pOnly 1 (fun e p => if e ≤ 1 then (if (1 - e).toNat = 0 then p 0 else if (1 - e).toNat = 2 then a * (p 0)⁻¹ else 0) else 0) d q
    change f1ZAdjoint 1 (fun e _ p => if e ≤ 1 then (if (1 - e).toNat = 0 then p 0 else if (1 - e).toNat = 2 then a * (p 0)⁻¹ else 0) else 0) d q.1 q.2 = _
    rw [h1]; unfold f1ZSmul B_an f1OfDrop; dsimp only
    by_cases hd : d ≤ 1
    · simp only [hd, ↓reduceIte]
      by_cases h0 : (1 - d).toNat = 0
      · simp only [h0, ↓reduceIte, Pi.neg_apply]; ring
      · simp only [h0, ↓reduceIte]
        by_cases h2 : (1 - d).toNat = 2
        · simp only [h2, ↓reduceIte, Pi.neg_apply]; ring
        · simp only [h2, ↓reduceIte, mul_zero]
    · simp only [hd, ↓reduceIte, mul_zero]
  -- 2. `B_old` is `f1ZIsAnalytic 1 f1ConicSector`, in ideal, and skew-adjoint:
  have hP0_A : f1ZIsAnalytic 1 f1ConicSector P0_sym := by
    refine ⟨fun d hd q _ => by unfold P0_sym f1OfDrop; rw [ite_eq_right (by omega : ¬ d ≤ 1)], hSec_open, hSec_conic,
      fun r => ⟨fun q hq => ?_, fun q _ c _ => ?_⟩, fun K hK hKU => ?_⟩
    · unfold f1Piece f1ToDrop P0_sym f1OfDrop
      simp only [show (1 : ℤ) - (r : ℤ) ≤ 1 by omega, ↓reduceIte, show ((1 : ℤ) - ((1 : ℤ) - (r : ℤ))).toNat = r by omega]
      split_ifs
      · exact hp0_ana q hq
      · exact analyticAt_const
    · unfold f1Piece f1ToDrop P0_sym f1OfDrop
      simp only [show (1 : ℤ) - (r : ℤ) ≤ 1 by omega, ↓reduceIte, show ((1 : ℤ) - ((1 : ℤ) - (r : ℤ))).toNat = r by omega]
      split_ifs with hr0
      · subst hr0; simp
      · simp
    · by_cases hne : K.Nonempty
      · obtain ⟨q1, _, hq1⟩ := hK.exists_isMaxOn hne ((continuous_apply 0).comp continuous_snd).norm.continuousOn
        refine ⟨‖q1.2 0‖, 1, norm_nonneg _, one_pos, fun r q hq => ?_⟩
        unfold f1ToDrop P0_sym f1OfDrop
        simp only [show (1 : ℤ) - (r : ℤ) ≤ 1 by omega, ↓reduceIte, show ((1 : ℤ) - ((1 : ℤ) - (r : ℤ))).toNat = r by omega, one_pow, mul_one]
        split_ifs
        · exact le_trans (hq1 hq) (le_mul_of_one_le_right (norm_nonneg _) (by exact_mod_cast Nat.factorial_pos r))
        · simp; positivity
      · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne; exact ⟨0, 1, le_rfl, one_pos, fun _ _ h => h.elim⟩
  have hBold_A : ∀ r ≤ 2, f1ZIsAnalytic 1 f1ConicSector (f1JetCoeff 2 r B_old) := fun r hr => by
    have hEq : f1JetCoeff 2 r B_old = if r = 1 then P0_sym else f1ZZero := by
      ext e y p; unfold B_old; rw [s7JetCoeff_ofCoeffs 2 r hr]
    rw [hEq]; split_ifs
    · exact hP0_A
    · exact hF1.2.2.2.2.2.2.2.2.2.2.1.1 f1ConicSector hSec_open hSec_conic 1
  have hBold_id : f1JetInIdeal 2 f1ConicSector B_old := fun d q _ => by
    unfold B_old; rw [s7JetCoeff_ofCoeffs 2 0 (Nat.zero_le 2)]; rfl
  have hBold_skew : f1JetEqOn 2 f1ConicSector (f1JetAdjoint 2 1 B_old) (f1JetNeg 2 B_old) := by
    rw [s7JetEqOn_iff_coeff]; intro r hr d q _
    unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs 2 r hr, s7JetCoeff_neg]
    have hEq : f1JetCoeff 2 r B_old = if r = 1 then P0_sym else f1ZZero := by
      ext e y p; unfold B_old; rw [s7JetCoeff_ofCoeffs 2 r hr]
    rw [hEq]; split_ifs
    · have h1 := hAdj_pOnly 1 (fun e p => if e ≤ 1 then (if (1 - e).toNat = 0 then p 0 else 0) else 0) d q
      change f1ZAdjoint 1 (fun e _ p => if e ≤ 1 then (if (1 - e).toNat = 0 then p 0 else 0) else 0) d q.1 q.2 = _
      rw [h1]; unfold P0_sym f1OfDrop; dsimp only
      by_cases hd : d ≤ 1
      · simp only [hd, ↓reduceIte]
        by_cases h0 : (1 - d).toNat = 0
        · simp only [h0, ↓reduceIte, Pi.neg_apply]
        · simp only [h0, ↓reduceIte, neg_zero]
      · simp only [hd, ↓reduceIte, neg_zero]
    · have h1 := hAdj_pOnly 1 (fun _ _ => (0 : ℂ)) d q
      change f1ZAdjoint 1 (fun _ _ _ => (0 : ℂ)) d q.1 q.2 = _
      rw [h1]; simp [f1ZZero]
  -- 3. Compute `b`, `U1 = f4FiniteFundUnit 2 b`, `exp(-B_old)`, and `W = 1 + (1/2) ε^2 Pinv_sym` explicitly!
  let b : ℕ → F1ZSym := fun k d y p => ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => B_an a d y p) 0
  let W : F1JetSym 2 := f4FiniteEquivUnit 2 (f4FiniteFundUnit 2 b) B_old
  have hb0 : b 0 = P0_sym := by
    ext d y p; unfold b B_an P0_sym f1OfDrop
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero, zero_mul]
    split_ifs <;> rfl
  have hb1 : b 1 = Pinv_sym := by
    ext d y p; unfold b B_an Pinv_sym f1OfDrop
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, iteratedDeriv_one]
    by_cases hd : d ≤ 1
    · have hfun : (fun a : ℂ => if d ≤ 1 then (if (1 - d).toNat = 0 then p 0 else if (1 - d).toNat = 2 then a * (p 0)⁻¹ else 0) else 0) =
          fun a => if (1 - d).toNat = 0 then p 0 else if (1 - d).toNat = 2 then a * (p 0)⁻¹ else 0 := funext fun a => ite_eq_left hd
      rw [hfun, ite_eq_left hd]
      by_cases h0 : (1 - d).toNat = 0
      · rw [ite_eq_right (by omega : ¬ (1 - d).toNat = 2)]
        have hconst : (fun a : ℂ => if (1 - d).toNat = 0 then p 0 else if (1 - d).toNat = 2 then a * (p 0)⁻¹ else 0) = fun _ => p 0 := by
          ext a; rw [ite_eq_left h0]
        rw [hconst, deriv_const]
      · by_cases h2 : (1 - d).toNat = 2
        · have hlin : (fun a : ℂ => if (1 - d).toNat = 0 then p 0 else if (1 - d).toNat = 2 then a * (p 0)⁻¹ else 0) = fun a => a * (p 0)⁻¹ := by
            ext a; rw [ite_eq_right h0, ite_eq_left h2]
          rw [hlin, ite_eq_left h2]; exact ((hasDerivAt_id (0 : ℂ)).mul_const (p 0)⁻¹).deriv.trans (one_mul _)
        · have hz : (fun a : ℂ => if (1 - d).toNat = 0 then p 0 else if (1 - d).toNat = 2 then a * (p 0)⁻¹ else 0) = fun _ => 0 := by
            ext a; rw [ite_eq_right h0, ite_eq_right h2]
          rw [hz, ite_eq_right h2, deriv_const]
    · have hz : (fun a : ℂ => if d ≤ 1 then (if (1 - d).toNat = 0 then p 0 else if (1 - d).toNat = 2 then a * (p 0)⁻¹ else 0) else 0) = fun _ => 0 := by
        ext a; rw [ite_eq_right hd]
      rw [hz, ite_eq_right hd, deriv_const]
  -- Purely `p`-dependent forms of `c_0, c_1, c_2` and `(exp(-B_old))_0, _1, _2`:
  let Psq_sym : F1ZSym := fun d _ p => if d = 2 then p 0 * p 0 else 0
  have hP0_sq : ∀ (m n : ℤ), 1 ≤ m → 1 ≤ n → ∀ d (q : F1PhasePt),
      f1ZProd m n P0_sym P0_sym d q.1 q.2 = Psq_sym d q.1 q.2 := by
    intro m n hm hn d q
    have hEqP0 : P0_sym = fun e _ p => if e = 1 then p 0 else 0 := by
      ext e y p; unfold P0_sym f1OfDrop; dsimp only
      by_cases he : e = 1
      · subst he; simp
      · by_cases hle : e ≤ 1
        · rw [ite_eq_left hle, ite_eq_right (by omega : ¬ (1 - e).toNat = 0), ite_eq_right he]
        · rw [ite_eq_right hle, ite_eq_right he]
    rw [hEqP0, hProd_pOnly m n (fun e p => if e = 1 then p 0 else 0) (fun e p => if e = 1 then p 0 else 0)
      (fun e he _ => ite_eq_right (by omega)) (fun e he _ => ite_eq_right (by omega)) d q]
    unfold Psq_sym
    by_cases hd2 : d = 2
    · subst hd2; rw [ite_eq_left (by omega : (2 : ℤ) ≤ m + n), ite_eq_left rfl]
      rw [Finset.sum_eq_single (m - 1).toNat]
      · rw [show m - ((m - 1).toNat : ℤ) = 1 by omega, show (2 : ℤ) - 1 = 1 by rfl]; simp
      · intro a _ hne
        have hne1 : m - (a : ℤ) ≠ 1 := by omega
        rw [ite_eq_right hne1, zero_mul]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right hd2]; split_ifs
      · refine Finset.sum_eq_zero fun a _ => ?_
        by_cases h1 : m - (a : ℤ) = 1
        · rw [h1, ite_eq_left rfl, ite_eq_right (by omega : ¬ d - 1 = 1), mul_zero]
        · rw [ite_eq_right h1, zero_mul]
      · rfl
  have hU_0 : f1JetCoeff 2 0 (f4FiniteFundUnit 2 b) = f1ZOne := by
    ext d y p; unfold f4FiniteFundUnit f4FiniteFundUnitAt
    rw [s7JetCoeff_ofCoeffs 2 0 (by omega)]; simp [f4FiniteFundCoeff, f1ZSmul]
  have hC0_eq : f4FiniteFundCoeff b 0 = f1ZOne := by simp [f4FiniteFundCoeff]
  have hC1_eq : f4FiniteFundCoeff b 1 = P0_sym := by
    ext e y p
    conv_lhs => unfold f4FiniteFundCoeff
    simp only [f1ZSmul, Nat.zero_add, Nat.cast_one, inv_one, one_mul, Finset.sum_range_one, Nat.sub_zero, hb0, hC0_eq]
    exact s7ZProd_one_right_formal (m := 1) (P := P0_sym) isOpen_univ
      (fun e' he' _ _ => by unfold P0_sym f1OfDrop; rw [ite_eq_right (by omega : ¬ e' ≤ 1)]) e (y, p) trivial
  have hU_1 : f1JetCoeff 2 1 (f4FiniteFundUnit 2 b) = P0_sym := by
    ext d y p; unfold f4FiniteFundUnit f4FiniteFundUnitAt
    rw [s7JetCoeff_ofCoeffs 2 1 (by omega)]; simp only [one_pow, f1ZSmul, one_mul, hC1_eq]
  have hU_2 : ∀ d (q : F1PhasePt), f1JetCoeff 2 2 (f4FiniteFundUnit 2 b) d q.1 q.2 =
      ((2 : ℂ))⁻¹ * (Psq_sym d q.1 q.2 + Pinv_sym d q.1 q.2) := by
    intro d q; unfold f4FiniteFundUnit f4FiniteFundUnitAt
    rw [s7JetCoeff_ofCoeffs 2 2 le_rfl]; simp only [one_pow, f1ZSmul, one_mul]
    conv_lhs => unfold f4FiniteFundCoeff f1ZSmul; dsimp only
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_self, show 1 - 0 = 1 by rfl, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
      hb0, hb1, hC1_eq]
    rw [hC0_eq, hP0_sq 1 1 le_rfl le_rfl d q,
      s7ZProd_one_right_formal (m := 1) (P := Pinv_sym) isOpen_univ
        (fun e he _ _ => by unfold Pinv_sym f1OfDrop; rw [ite_eq_right (by omega : ¬ e ≤ 1)]) d q trivial]
    ring
  have hsc : ∀ (c : ℂ) (X : F1JetSym 2) (k : ℕ) (d : ℤ) (y p : F1Coord),
      f1JetCoeff 2 k (fun d y p => c • X d y p) d y p = c * f1JetCoeff 2 k X d y p :=
    fun c X k d y p => s7JetCoeff_smul 2 k c X d y p
  have hExp_0 : f1JetCoeff 2 0 (f1JetExp 2 (f1JetNeg 2 B_old)) = f1ZOne := by
    ext d y p; unfold f1JetExp; rw [s7JetCoeff_finset_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [hsc, f1JetPow, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_zero,
      zero_mul, inv_one, one_mul]
    rw [s7JetCoeff_one 2 0 (by omega), ite_eq_left rfl]
    have hB0 : f1JetCoeff 2 0 (f1JetNeg 2 B_old) = f1ZZero := by
      ext e y' p'; rw [s7JetCoeff_neg]; unfold B_old; rw [s7JetCoeff_ofCoeffs 2 0 (by omega)]; simp [f1ZZero]
    have hP20 : f1JetCoeff 2 0 (f1JetProd 2 1 1 (f1JetNeg 2 B_old) (f1JetProd 2 1 0 (f1JetNeg 2 B_old) (f1JetOne 2))) d y p = 0 := by
      unfold f1JetProd; rw [s7JetCoeff_ofCoeffs 2 0 (by omega), Finset.sum_range_one, hB0]
      exact s7ZProd_zero_left _ _ _ d (y, p)
    have hP10 : f1JetCoeff 2 0 (f1JetProd 2 1 0 (f1JetNeg 2 B_old) (f1JetOne 2)) d y p = 0 := by
      unfold f1JetProd; rw [s7JetCoeff_ofCoeffs 2 0 (by omega), Finset.sum_range_one, hB0]
      exact s7ZProd_zero_left _ _ _ d (y, p)
    rw [hP10, hP20]; ring
  have hExp_1 : ∀ d (q : F1PhasePt), f1JetCoeff 2 1 (f1JetExp 2 (f1JetNeg 2 B_old)) d q.1 q.2 = -P0_sym d q.1 q.2 := by
    intro d q; unfold f1JetExp; rw [s7JetCoeff_finset_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [hsc, f1JetPow, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_zero,
      zero_mul, inv_one, one_mul]
    rw [s7JetCoeff_one 2 1 (by omega), ite_eq_right (by omega : (1 : ℕ) ≠ 0)]
    have hB0 : f1JetCoeff 2 0 (f1JetNeg 2 B_old) = f1ZZero := by
      ext e y' p'; rw [s7JetCoeff_neg]; unfold B_old; rw [s7JetCoeff_ofCoeffs 2 0 (by omega)]; simp [f1ZZero]
    have hB1 : f1JetCoeff 2 1 (f1JetNeg 2 B_old) = f1ZSmul (-1) P0_sym := by
      ext e y' p'; rw [s7JetCoeff_neg]; unfold B_old f1ZSmul; rw [s7JetCoeff_ofCoeffs 2 1 (by omega)]; simp
    have hP11 : f1JetCoeff 2 1 (f1JetProd 2 1 0 (f1JetNeg 2 B_old) (f1JetOne 2)) d q.1 q.2 = -P0_sym d q.1 q.2 := by
      unfold f1JetProd; rw [s7JetCoeff_ofCoeffs 2 1 (by omega), Finset.sum_range_succ, Finset.sum_range_one,
        Nat.sub_zero, Nat.sub_self, hB0, hB1, s7ZProd_zero_left 1 0 _ d q, zero_add]
      have h10 : f1JetCoeff 2 0 (f1JetOne 2) = f1ZOne := by ext e y' p'; rw [s7JetCoeff_one 2 0 (by omega), ite_eq_left rfl]
      rw [h10, s7ZProd_one_right_formal isOpen_univ (fun e he _ _ => by unfold f1ZSmul P0_sym f1OfDrop; rw [ite_eq_right (by omega : ¬ e ≤ 1), mul_zero]) d q trivial]
      simp [f1ZSmul]
    have hP21 : f1JetCoeff 2 1 (f1JetProd 2 1 1 (f1JetNeg 2 B_old) (f1JetProd 2 1 0 (f1JetNeg 2 B_old) (f1JetOne 2))) d q.1 q.2 = 0 := by
      unfold f1JetProd; rw [s7JetCoeff_ofCoeffs 2 1 (by omega), Finset.sum_range_succ, Finset.sum_range_one,
        Nat.sub_zero, Nat.sub_self, hB0, s7ZProd_zero_left _ _ _ d q, zero_add]
      have h00 : f1JetCoeff 2 0 (f1JetOfCoeffs 2 fun k d' y' p' =>
            ∑ a ∈ Finset.range (k + 1), f1ZProd 1 0 (f1JetCoeff 2 a (f1JetNeg 2 B_old)) (f1JetCoeff 2 (k - a) (f1JetOne 2)) d' y' p') = f1ZZero := by
        ext e y' p'; rw [s7JetCoeff_ofCoeffs 2 0 (by omega), Finset.sum_range_one, hB0]; exact s7ZProd_zero_left 1 0 _ e (y', p')
      rw [h00]; exact s7ZProd_zero_right _ _ _ d q
    rw [hP11, hP21]; simp
  have hExp_2 : ∀ d (q : F1PhasePt), f1JetCoeff 2 2 (f1JetExp 2 (f1JetNeg 2 B_old)) d q.1 q.2 =
      ((2 : ℂ))⁻¹ * Psq_sym d q.1 q.2 := by
    intro d q; unfold f1JetExp; rw [s7JetCoeff_finset_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [hsc, f1JetPow, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_zero,
      zero_mul, inv_one, one_mul]
    rw [s7JetCoeff_one 2 2 le_rfl, ite_eq_right (by omega : (2 : ℕ) ≠ 0)]
    have hB0 : f1JetCoeff 2 0 (f1JetNeg 2 B_old) = f1ZZero := by
      ext e y' p'; rw [s7JetCoeff_neg]; unfold B_old; rw [s7JetCoeff_ofCoeffs 2 0 (by omega)]; simp [f1ZZero]
    have hB1 : f1JetCoeff 2 1 (f1JetNeg 2 B_old) = f1ZSmul (-1) P0_sym := by
      ext e y' p'; rw [s7JetCoeff_neg]; unfold B_old f1ZSmul; rw [s7JetCoeff_ofCoeffs 2 1 (by omega)]; simp
    have hB2 : f1JetCoeff 2 2 (f1JetNeg 2 B_old) = f1ZZero := by
      ext e y' p'; rw [s7JetCoeff_neg]; unfold B_old; rw [s7JetCoeff_ofCoeffs 2 2 le_rfl]; simp [f1ZZero]
    have hP12 : f1JetCoeff 2 2 (f1JetProd 2 1 0 (f1JetNeg 2 B_old) (f1JetOne 2)) d q.1 q.2 = 0 := by
      unfold f1JetProd; rw [s7JetCoeff_ofCoeffs 2 2 le_rfl, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have h11 : f1JetCoeff 2 (2 - 1) (f1JetOne 2) = f1ZZero := by ext e y' p'; rw [s7JetCoeff_one 2 1 (by omega), ite_eq_right (by omega)]; rfl
      rw [hB0, hB2, h11, s7ZProd_zero_left 1 0 _ d q, s7ZProd_zero_right 1 0 _ d q, s7ZProd_zero_left 1 0 _ d q]; ring
    have hP22 : f1JetCoeff 2 2 (f1JetProd 2 1 1 (f1JetNeg 2 B_old) (f1JetProd 2 1 0 (f1JetNeg 2 B_old) (f1JetOne 2))) d q.1 q.2 =
        Psq_sym d q.1 q.2 := by
      unfold f1JetProd; rw [s7JetCoeff_ofCoeffs 2 2 le_rfl, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      rw [hB0, hB2, s7ZProd_zero_left _ _ _ d q, s7ZProd_zero_left _ _ _ d q, zero_add, add_zero, hB1]
      have hR1 : f1JetCoeff 2 (2 - 1) (f1JetOfCoeffs 2 fun k d' y' p' =>
            ∑ a ∈ Finset.range (k + 1), f1ZProd 1 0 (f1JetCoeff 2 a (f1JetNeg 2 B_old)) (f1JetCoeff 2 (k - a) (f1JetOne 2)) d' y' p') =
          f1ZSmul (-1) P0_sym := by
        ext e y' p'; rw [show 2 - 1 = 1 by rfl, s7JetCoeff_ofCoeffs 2 1 (by omega), Finset.sum_range_succ, Finset.sum_range_one,
          Nat.sub_zero, Nat.sub_self, hB0, hB1, s7ZProd_zero_left 1 0 _ e (y', p'), zero_add]
        have h10 : f1JetCoeff 2 0 (f1JetOne 2) = f1ZOne := by ext e' y'' p''; rw [s7JetCoeff_one 2 0 (by omega), ite_eq_left rfl]
        rw [h10, s7ZProd_one_right_formal isOpen_univ (fun e' he' _ _ => by unfold f1ZSmul P0_sym f1OfDrop; rw [ite_eq_right (by omega : ¬ e' ≤ 1), mul_zero]) e (y', p') trivial]
      rw [hR1]
      have hsm : f1ZProd 1 1 (f1ZSmul (-1) P0_sym) (f1ZSmul (-1) P0_sym) d q.1 q.2 =
          f1ZProd 1 1 P0_sym P0_sym d q.1 q.2 := by
        rw [hF1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1 1 Set.univ isOpen_univ (-1) P0_sym _ (fun r q' _ => by
            unfold f1Piece f1ToDrop P0_sym f1OfDrop
            simp only [show (1 : ℤ) - (r : ℤ) ≤ 1 by omega, ↓reduceIte, show ((1 : ℤ) - ((1 : ℤ) - (r : ℤ))).toNat = r by omega]
            split_ifs
            · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q'
            · exact analyticAt_const) d q trivial]
        change (-1 : ℂ) * f1ZProd 1 1 P0_sym (f1ZSmul (-1) P0_sym) d q.1 q.2 = _
        rw [hF1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1 1 Set.univ isOpen_univ (-1) P0_sym P0_sym (fun r q' _ => by
            unfold f1Piece f1ToDrop P0_sym f1OfDrop
            simp only [show (1 : ℤ) - (r : ℤ) ≤ 1 by omega, ↓reduceIte, show ((1 : ℤ) - ((1 : ℤ) - (r : ℤ))).toNat = r by omega]
            split_ifs
            · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q'
            · exact analyticAt_const) d q trivial]
        unfold f1ZSmul; ring
      rw [hsm, hP0_sq 1 1 le_rfl le_rfl d q]
    rw [hP12, hP22]; simp
  -- Now evaluate `W_0 = 1`, `W_1 = 0`, `W_2 = (1/2) Pinv_sym` on all `F1PhasePt`!
  have hW_0 : f1JetCoeff 2 0 W = f1ZOne := by
    ext d y p; unfold W f4FiniteEquivUnit f1JetProd
    rw [s7JetCoeff_ofCoeffs 2 0 (by omega), Finset.sum_range_one, Nat.sub_zero, hU_0, hExp_0, show ((2 : ℕ) : ℤ) = 2 from rfl]
    rw [hF1.2.2.2.2.2.2.2.2.2.1.1 Set.univ isOpen_univ 0 2 0 2 (by omega) (by omega) f1ZOne f1ZOne
      (fun e he _ _ => by unfold f1ZOne f1OfDrop; rw [ite_eq_right (by omega : ¬ e ≤ 0)])
      (fun e he _ _ => by unfold f1ZOne f1OfDrop; rw [ite_eq_right (by omega : ¬ e ≤ 0)]) d (y, p) trivial]
    exact s7ZProd_one_left_formal isOpen_univ (fun e he _ _ => by unfold f1ZOne f1OfDrop; rw [ite_eq_right (by omega : ¬ e ≤ 0)]) d (y, p) trivial
  have hW_1 : f1JetCoeff 2 1 W = f1ZZero := by
    ext d y p; unfold W f4FiniteEquivUnit f1JetProd
    rw [s7JetCoeff_ofCoeffs 2 1 (by omega), Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero, Nat.sub_self,
      hU_0, hU_1, hExp_0, show ((2 : ℕ) : ℤ) = 2 from rfl]
    have hE1 : f1JetCoeff 2 1 (f1JetExp 2 (f1JetNeg 2 B_old)) = f1ZSmul (-1) P0_sym := by
      ext e y' p'; rw [hExp_1 e (y', p')]; simp [f1ZSmul]
    rw [hE1]
    have hT0 : f1ZProd 2 2 f1ZOne (f1ZSmul (-1) P0_sym) d y p = -P0_sym d y p := by
      rw [hF1.2.2.2.2.2.2.2.2.2.1.1 Set.univ isOpen_univ 0 2 1 2 (by omega) (by omega) f1ZOne (f1ZSmul (-1) P0_sym)
        (fun e he _ _ => by unfold f1ZOne f1OfDrop; rw [ite_eq_right (by omega : ¬ e ≤ 0)])
        (fun e he _ _ => by unfold f1ZSmul P0_sym f1OfDrop; rw [ite_eq_right (by omega : ¬ e ≤ 1), mul_zero]) d (y, p) trivial,
        s7ZProd_one_left_formal isOpen_univ (fun e he _ _ => by unfold f1ZSmul P0_sym f1OfDrop; rw [ite_eq_right (by omega : ¬ e ≤ 1), mul_zero]) d (y, p) trivial]
      simp [f1ZSmul]
    have hT1 : f1ZProd 2 2 P0_sym f1ZOne d y p = P0_sym d y p := by
      rw [hF1.2.2.2.2.2.2.2.2.2.1.1 Set.univ isOpen_univ 1 2 0 2 (by omega) (by omega) P0_sym f1ZOne
        (fun e he _ _ => by unfold P0_sym f1OfDrop; rw [ite_eq_right (by omega : ¬ e ≤ 1)])
        (fun e he _ _ => by unfold f1ZOne f1OfDrop; rw [ite_eq_right (by omega : ¬ e ≤ 0)]) d (y, p) trivial,
        s7ZProd_one_right_formal isOpen_univ (fun e he _ _ => by unfold P0_sym f1OfDrop; rw [ite_eq_right (by omega : ¬ e ≤ 1)]) d (y, p) trivial]
    rw [hT0, hT1]; simp [f1ZZero]
  have hW_2 : f1JetCoeff 2 2 W = f1ZSmul ((2 : ℂ))⁻¹ Pinv_sym := by
    ext d y p; unfold W f4FiniteEquivUnit f1JetProd
    rw [s7JetCoeff_ofCoeffs 2 2 le_rfl, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 by rfl, hU_0, hU_1, hExp_0, show ((2 : ℕ) : ℤ) = 2 from rfl]
    have hE1 : f1JetCoeff 2 1 (f1JetExp 2 (f1JetNeg 2 B_old)) = f1ZSmul (-1) P0_sym := by
      ext e y' p'; rw [hExp_1 e (y', p')]; simp [f1ZSmul]
    have hE2 : f1JetCoeff 2 2 (f1JetExp 2 (f1JetNeg 2 B_old)) = f1ZSmul ((2 : ℂ))⁻¹ Psq_sym := by
      ext e y' p'; rw [hExp_2 e (y', p')]; rfl
    have hU2 : f1JetCoeff 2 2 (f4FiniteFundUnit 2 b) = f1ZSmul ((2 : ℂ))⁻¹ (f1ZAdd Psq_sym Pinv_sym) := by
      ext e y' p'; rw [hU_2 e (y', p')]; rfl
    rw [hE1, hE2, hU2]
    have hT0 : f1ZProd 2 2 f1ZOne (f1ZSmul ((2 : ℂ))⁻¹ Psq_sym) d y p = ((2 : ℂ))⁻¹ * Psq_sym d y p := by
      rw [hF1.2.2.2.2.2.2.2.2.2.1.1 Set.univ isOpen_univ 0 2 2 2 (by omega) le_rfl f1ZOne _
        (fun e he _ _ => by unfold f1ZOne f1OfDrop; rw [ite_eq_right (by omega : ¬ e ≤ 0)])
        (fun e he _ _ => by unfold f1ZSmul Psq_sym; rw [ite_eq_right (by omega : ¬ e = 2), mul_zero]) d (y, p) trivial,
        s7ZProd_one_left_formal isOpen_univ (fun e he _ _ => by unfold f1ZSmul Psq_sym; rw [ite_eq_right (by omega : ¬ e = 2), mul_zero]) d (y, p) trivial]
      rfl
    have hT1 : f1ZProd 2 2 P0_sym (f1ZSmul (-1) P0_sym) d y p = -Psq_sym d y p := by
      rw [hF1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 2 2 Set.univ isOpen_univ (-1) P0_sym P0_sym (fun r q' _ => by
          unfold f1Piece f1ToDrop P0_sym f1OfDrop; dsimp only
          by_cases hle : (2 : ℤ) - (r : ℤ) ≤ 1
          · have hfun : (fun q : F1PhasePt => if (2 : ℤ) - (r : ℤ) ≤ 1 then if (1 - (2 - (r : ℤ))).toNat = 0 then q.2 0 else 0 else 0) =
                fun q => if (1 - (2 - (r : ℤ))).toNat = 0 then q.2 0 else 0 := funext fun q => ite_eq_left hle
            rw [hfun]
            by_cases h0 : (1 - (2 - (r : ℤ))).toNat = 0
            · have hfun2 : (fun q : F1PhasePt => if (1 - (2 - (r : ℤ))).toNat = 0 then q.2 0 else 0) = fun q => q.2 0 :=
                funext fun q => ite_eq_left h0
              rw [hfun2]
              exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q'
            · have hfun2 : (fun q : F1PhasePt => if (1 - (2 - (r : ℤ))).toNat = 0 then q.2 0 else 0) = fun _ => 0 :=
                funext fun q => ite_eq_right h0
              rw [hfun2]; exact analyticAt_const
          · have hfun : (fun q : F1PhasePt => if (2 : ℤ) - (r : ℤ) ≤ 1 then if (1 - (2 - (r : ℤ))).toNat = 0 then q.2 0 else 0 else 0) =
                fun _ => 0 := funext fun q => ite_eq_right hle
            rw [hfun]; exact analyticAt_const) d (y, p) trivial]
      unfold f1ZSmul; rw [hP0_sq 2 2 (by omega) (by omega) d (y, p)]; ring
    have hT2 : f1ZProd 2 2 (f1ZSmul ((2 : ℂ))⁻¹ (f1ZAdd Psq_sym Pinv_sym)) f1ZOne d y p =
        ((2 : ℂ))⁻¹ * (Psq_sym d y p + Pinv_sym d y p) := by
      rw [hF1.2.2.2.2.2.2.2.2.2.1.1 Set.univ isOpen_univ 2 2 0 2 le_rfl (by omega) _ f1ZOne
        (fun e he _ _ => by unfold f1ZSmul f1ZAdd Psq_sym Pinv_sym f1OfDrop; rw [ite_eq_right (by omega : ¬ e = 2), ite_eq_right (by omega : ¬ e ≤ 1)]; ring)
        (fun e he _ _ => by unfold f1ZOne f1OfDrop; rw [ite_eq_right (by omega : ¬ e ≤ 0)]) d (y, p) trivial,
        s7ZProd_one_right_formal isOpen_univ (fun e he _ _ => by unfold f1ZSmul f1ZAdd Psq_sym Pinv_sym f1OfDrop; rw [ite_eq_right (by omega : ¬ e = 2), ite_eq_right (by omega : ¬ e ≤ 1)]; ring) d (y, p) trivial]
      rfl
    rw [hT0, hT1, hT2]; unfold f1ZSmul; ring
  -- Verify `f1JetIsNormalizedUnit`, `f1JetIsUnitary 2 0`, and `W_2 (-1) (0, ![1, 0, 0]) = 1/2 ≠ 0`!
  have hW_norm : f1JetIsNormalizedUnit 2 f1ConicSector W := by
    refine ⟨fun d hd q _ => ?_, fun q _ => ?_⟩
    · rw [s7JetCoeff_zero_iff]; intro k hk
      change f1JetCoeff 2 k W d q.1 q.2 = 0
      interval_cases k
      · rw [hW_0]; unfold f1ZOne f1OfDrop; rw [ite_eq_right (by omega : ¬ d ≤ 0)]
      · rw [hW_1]; rfl
      · rw [hW_2]; unfold f1ZSmul Pinv_sym f1OfDrop; dsimp only
        by_cases hd1 : d ≤ 1
        · rw [ite_eq_left hd1, ite_eq_right (by omega : ¬ (1 - d).toNat = 2), mul_zero]
        · rw [ite_eq_right hd1, mul_zero]
    · rw [s7JetCoeff_one_iff]; intro k hk
      change f1JetCoeff 2 k W 0 q.1 q.2 = if k = 0 then 1 else 0
      interval_cases k
      · rw [hW_0]; simp [f1ZOne, f1OfDrop, f1DropOne]
      · rw [hW_1]; rfl
      · rw [hW_2]; simp [f1ZSmul, Pinv_sym, f1OfDrop]
  have hW_adj : ∀ k ≤ 2, f1JetCoeff 2 k (f1JetAdjoint 2 0 W) =
      if k = 0 then f1ZOne else if k = 1 then f1ZZero else f1ZSmul (-((2 : ℂ))⁻¹) Pinv_sym := by
    intro k hk; ext d y p; unfold f1JetAdjoint; rw [s7JetCoeff_ofCoeffs 2 k hk]
    interval_cases k
    · rw [hW_0]
      have hEq1 : f1ZOne = fun e _ _ => if e = 0 then (1 : ℂ) else 0 := by
        ext e _ _; unfold f1ZOne f1OfDrop f1DropOne
        by_cases he : e = 0
        · subst he; simp
        · by_cases hle : e ≤ 0
          · rw [ite_eq_left hle, ite_eq_right (by omega : ¬ (0 - e).toNat = 0), ite_eq_right he]
          · rw [ite_eq_right hle, ite_eq_right he]
      rw [hEq1, hAdj_pOnly 0 (fun e _ => if e = 0 then (1 : ℂ) else 0) d (y, p)]
      by_cases he : d = 0
      · subst he; simp
      · by_cases hle : d ≤ 0
        · rw [ite_eq_left hle, ite_eq_right he]; simp [he]
        · rw [ite_eq_right hle]; simp [he]
    · rw [hW_1]
      have h1 := hAdj_pOnly 0 (fun _ _ => (0 : ℂ)) d (y, p)
      change f1ZAdjoint 0 (fun _ _ _ => (0 : ℂ)) d y p = _; rw [h1]; simp [f1ZZero]
    · rw [hW_2]
      have hEq : f1ZSmul ((2 : ℂ))⁻¹ Pinv_sym = fun e _ p' => if e = -1 then ((2 : ℂ))⁻¹ * (p' 0)⁻¹ else 0 := by
        ext e _ p'; unfold f1ZSmul Pinv_sym f1OfDrop; dsimp only
        by_cases he : e = -1
        · subst he; simp
        · by_cases hle : e ≤ 1
          · rw [ite_eq_left hle, ite_eq_right (by omega : ¬ (1 - e).toNat = 2), ite_eq_right he, mul_zero]
          · rw [ite_eq_right hle, ite_eq_right he, mul_zero]
      rw [hEq, hAdj_pOnly 0 (fun e p' => if e = -1 then ((2 : ℂ))⁻¹ * (p' 0)⁻¹ else 0) d (y, p)]
      simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
      unfold f1ZSmul Pinv_sym f1OfDrop; dsimp only
      by_cases he : d = -1
      · subst he
        simp only [show (-1 : ℤ) ≤ 0 by omega, show (-1 : ℤ) ≤ 1 by omega,
          show (1 - (-1 : ℤ)).toNat = 2 by rfl, ↓reduceIte, Pi.neg_apply, neg_inv]
        ring
      · by_cases hd0 : d ≤ 0
        · rw [ite_eq_left hd0, ite_eq_right he, ite_eq_left (by omega : d ≤ 1),
            ite_eq_right (by omega : ¬ (1 - d).toNat = 2), mul_zero]
        · by_cases hd1 : d ≤ 1
          · rw [ite_eq_right hd0, ite_eq_left hd1, ite_eq_right (by omega : ¬ (1 - d).toNat = 2), mul_zero]
          · rw [ite_eq_right hd0, ite_eq_right hd1, mul_zero]
  have hW_unit : f1JetIsUnitary 2 0 f1ConicSector W := by
    have hProd_check : ∀ (A B : F1JetSym 2) (cA cB : ℂ),
        f1JetCoeff 2 0 A = f1ZOne → f1JetCoeff 2 1 A = f1ZZero → f1JetCoeff 2 2 A = f1ZSmul cA Pinv_sym →
        f1JetCoeff 2 0 B = f1ZOne → f1JetCoeff 2 1 B = f1ZZero → f1JetCoeff 2 2 B = f1ZSmul cB Pinv_sym →
        cA + cB = 0 → f1JetEqOn 2 f1ConicSector (f1JetProd 2 0 0 A B) (f1JetOne 2) := by
      intro A B cA cB hA0 hA1 hA2 hB0 hB1 hB2 hsum
      rw [s7JetEqOn_iff_coeff]; intro k hk d q _
      unfold f1JetProd; rw [s7JetCoeff_ofCoeffs 2 k hk, s7JetCoeff_one 2 k hk]
      interval_cases k
      · rw [Finset.sum_range_one, Nat.sub_zero, hA0, hB0, ite_eq_left rfl]
        exact s7ZProd_one_left_formal isOpen_univ (fun e he _ _ => by unfold f1ZOne f1OfDrop; rw [ite_eq_right (by omega : ¬ e ≤ 0)]) d q trivial
      · rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero, Nat.sub_self, hA0, hA1, hB0, hB1, ite_eq_right (by omega)]
        rw [s7ZProd_zero_right 0 0 _ d q, s7ZProd_zero_left 0 0 _ d q, add_zero]
      · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, ite_eq_right (by omega)]
        simp only [Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 by rfl, hA0, hA1, hA2, hB0, hB1, hB2]
        have hFil : ∀ c : ℂ, f1InFiltration 0 Set.univ (f1ZSmul c Pinv_sym) := fun c e he _ _ => by
          unfold f1ZSmul Pinv_sym f1OfDrop; dsimp only
          by_cases h1 : e ≤ 1
          · rw [ite_eq_left h1, ite_eq_right (by omega : ¬ (1 - e).toNat = 2), mul_zero]
          · rw [ite_eq_right h1, mul_zero]
        rw [s7ZProd_one_left_formal isOpen_univ (hFil cB) d q trivial, s7ZProd_zero_left 0 0 _ d q,
          s7ZProd_one_right_formal isOpen_univ (hFil cA) d q trivial]
        unfold f1ZSmul; rw [add_zero, ← add_mul, add_comm cB cA, hsum, zero_mul]
    refine ⟨hProd_check _ W (-((2 : ℂ))⁻¹) ((2 : ℂ))⁻¹ (hW_adj 0 (by omega)) (hW_adj 1 (by omega)) (hW_adj 2 le_rfl)
        hW_0 hW_1 hW_2 (by ring),
      hProd_check W _ ((2 : ℂ))⁻¹ (-((2 : ℂ))⁻¹) hW_0 hW_1 hW_2 (hW_adj 0 (by omega)) (hW_adj 1 (by omega))
        (hW_adj 2 le_rfl) (by ring)⟩
  refine ⟨B_an, B_old, hBan_A, hBan_skew, hBold_A, hBold_id, hBold_skew, hW_norm, hW_unit, ?_⟩
  refine ⟨(0, ![1, 0, 0]), by change (1 : ℂ) ≠ 0; exact one_ne_zero, ?_⟩
  rw [hW_2]; unfold f1ZSmul Pinv_sym f1OfDrop
  simp only [show (-1 : ℤ) ≤ 1 by omega, ↓reduceIte, show (1 - (-1 : ℤ)).toNat = 2 by rfl,
    Matrix.cons_val_zero, inv_one, mul_one]
  norm_num


/-- Main theorem: `T_f_7_finite_comparison_v1` (Proposition F.7). -/
theorem S_f_7_finite_comparison_v1_v1
    (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1)
    (hF8 : T_f_8_relative_normalized_inner_v1)
    (hFU : T_f_7_fund_unit_v1) (hJE : T_f_7_jet_equiv_v1) :
    T_f_7_finite_comparison_v1 :=
  ⟨hFU.1, s7Clause4 hF1 hBCH hF8 hFU hJE, s7Clause5 hF1⟩

end ProjectiveTwistorEinsteinGerms.Cards
