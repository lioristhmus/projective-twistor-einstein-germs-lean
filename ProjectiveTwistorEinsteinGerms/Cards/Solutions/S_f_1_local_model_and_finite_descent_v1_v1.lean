module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_jet_bch_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
public import ProjectiveTwistorEinsteinGerms.Amplitude.Truncation
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

/-!
# Proof of `T_f_1_local_model_and_finite_descent_v1` (`S_f_1_local_model_and_finite_descent_v1_v1`)

Theorem F.1 coherent finite-amplitude operator overlaps over `A_N = JetAlgebra N`,
exact inverse orientation, exact truncation `N + 1 → N`, and 2-chart non-vacuity witness,
assembled from `T_f_1_local_model_v1` and `T_f_1_jet_bch_v1`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators Topology
open Amplitude

private def s1DirY (i : Fin 3) : F1PhasePt := (Pi.single i 1, 0)
private def s1DirP (i : Fin 3) : F1PhasePt := (0, Pi.single i 1)
private def s1DirD (v : F1PhasePt) (f : F1PhasePt → ℂ) (q : F1PhasePt) : ℂ := fderiv ℂ f q v
private theorem s1DY_eq_fun (i : Fin 3) : f1DY i = s1DirD (s1DirY i) := rfl
private theorem s1DP_eq_fun (i : Fin 3) : f1DP i = s1DirD (s1DirP i) := rfl

private theorem s1DirD_congr (v : F1PhasePt) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn (s1DirD v f) (s1DirD v g) U := by
  intro q hq
  have hev : f =ᶠ[𝓝 q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) hev.fderiv_eq

private theorem s1DirD_const (v : F1PhasePt) (c : ℂ) (q : F1PhasePt) :
    s1DirD v (fun _ => c) q = 0 := by simp [s1DirD]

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
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, show s1DirD v (fun _ => c) = fun _ => 0 from funext (s1DirD_const v c), ih 0]
    simp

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
  unfold f1IterY; simp only [s1DY_eq_fun]
  have h0 : (s1DirD (s1DirY 0))^[α 0] (fun _ => c) = fun _ => if α 0 = 0 then c else 0 :=
    funext (s1DirD_iter_const (s1DirY 0) (α 0) c)
  rw [h0]
  have h1 : (s1DirD (s1DirY 1))^[α 1] (fun _ => if α 0 = 0 then c else 0) =
      fun _ => if α 1 = 0 then (if α 0 = 0 then c else 0) else 0 :=
    funext (s1DirD_iter_const (s1DirY 1) (α 1) _)
  rw [h1, s1DirD_iter_const (s1DirY 2) (α 2)]
  by_cases h0' : α 0 = 0 <;> by_cases h1' : α 1 = 0 <;> by_cases h2' : α 2 = 0 <;> simp [h0', h1', h2']

private theorem s1IterP_const (α : Fin 3 → ℕ) (c : ℂ) (q : F1PhasePt) :
    f1IterP α (fun _ => c) q = if α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 then c else 0 := by
  unfold f1IterP; simp only [s1DP_eq_fun]
  have h0 : (s1DirD (s1DirP 0))^[α 0] (fun _ => c) = fun _ => if α 0 = 0 then c else 0 :=
    funext (s1DirD_iter_const (s1DirP 0) (α 0) c)
  rw [h0]
  have h1 : (s1DirD (s1DirP 1))^[α 1] (fun _ => if α 0 = 0 then c else 0) =
      fun _ => if α 1 = 0 then (if α 0 = 0 then c else 0) else 0 :=
    funext (s1DirD_iter_const (s1DirP 1) (α 1) _)
  rw [h1, s1DirD_iter_const (s1DirP 2) (α 2)]
  by_cases h0' : α 0 = 0 <;> by_cases h1' : α 1 = 0 <;> by_cases h2' : α 2 = 0 <;> simp [h0', h1', h2']

private theorem s1NegMom_mem {U : Set F1PhasePt} (hUc : f1IsConic U) {q : F1PhasePt} (hq : q ∈ U) :
    (q.1, -q.2) ∈ U := by
  have h := hUc q hq (-1) (by norm_num)
  simpa only [neg_one_smul] using h

private def s1JetAna (N : ℕ) (m : ℤ) (U : Set F1PhasePt) (P : F1JetSym N) : Prop :=
  ∀ r ≤ N, f1ZIsAnalytic m U (f1JetCoeff N r P)

private def s1JetComm (N : ℕ) (m n : ℤ) (P Q : F1JetSym N) : F1JetSym N :=
  f1JetSub N (f1JetProd N m n P Q) (f1JetProd N n m Q P)

private def s1JetAdStep (N : ℕ) (m : ℤ) (B : F1JetSym N) (P : F1JetSym N) : F1JetSym N :=
  s1JetComm N 1 m B P

private theorem s1CoeffPoly_mk (N : ℕ) (p : Polynomial ℂ) :
    coefficientPolynomial N (AdjoinRoot.mk (vanishingPolynomial N) p) =
      p %ₘ vanishingPolynomial N := by
  simp only [coefficientPolynomial, AdjoinRoot.modByMonicHom_mk]

private theorem s1CoeffPoly_mk_small (N : ℕ) (p : Polynomial ℂ)
    (hp : p.degree < ((N + 1 : ℕ) : WithBot ℕ)) :
    coefficientPolynomial N (AdjoinRoot.mk (vanishingPolynomial N) p) = p := by
  rw [s1CoeffPoly_mk]
  apply (Polynomial.modByMonic_eq_self_iff (vanishingPolynomial_monic N)).mpr
  rw [vanishingPolynomial, Polynomial.degree_X_pow]
  exact hp

private theorem s1CoeffPoly_sum_param (N : ℕ) (c : ℕ → ℂ) :
    coefficientPolynomial N (∑ k ∈ Finset.range (N + 1), c k • parameter N ^ k) =
      ∑ k ∈ Finset.range (N + 1), Polynomial.C (c k) * Polynomial.X ^ k := by
  have hmk : (∑ k ∈ Finset.range (N + 1), c k • parameter N ^ k) =
      AdjoinRoot.mk (vanishingPolynomial N)
        (∑ k ∈ Finset.range (N + 1), Polynomial.C (c k) * Polynomial.X ^ k) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow]
    change c k • parameter N ^ k = AdjoinRoot.of (vanishingPolynomial N) (c k) * parameter N ^ k
    rw [Algebra.smul_def]
    rfl
  rw [hmk]
  refine s1CoeffPoly_mk_small N _ ?_
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (N + 1))).mpr ?_
  intro k hk
  have hkn : k < N + 1 := Finset.mem_range.mp hk
  refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le k (c k)) ?_
  exact WithBot.coe_lt_coe.mpr hkn

private theorem s1JetCoeff_ofCoeffs (N k : ℕ) (hk : k ≤ N) (c : ℕ → F1ZSym) :
    f1JetCoeff N k (f1JetOfCoeffs N c) = c k := by
  ext d y p
  unfold f1JetCoeff f1JetOfCoeffs
  rw [s1CoeffPoly_sum_param, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    simp [hjk.symm]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot

private theorem s1JetCoeff_gt (N k : ℕ) (hk : N < k) (P : F1JetSym N) (d : ℤ) (y p : F1Coord) :
    f1JetCoeff N k P d y p = 0 := by
  unfold f1JetCoeff
  apply Polynomial.coeff_eq_zero_of_degree_lt
  exact lt_of_lt_of_le (coefficientPolynomial_degree_lt N (P d y p)) (by exact_mod_cast hk)

private theorem s1JetOfCoeffs_coeff (N : ℕ) (P : F1JetSym N) :
    f1JetOfCoeffs N (fun k => f1JetCoeff N k P) = P := by
  ext d y p
  unfold f1JetOfCoeffs f1JetCoeff
  have hdeg : (coefficientPolynomial N (P d y p)).natDegree < N + 1 := by
    by_cases hz : coefficientPolynomial N (P d y p) = 0
    · simp [hz]
    · exact (Polynomial.natDegree_lt_iff_degree_lt hz).mpr (coefficientPolynomial_degree_lt N _)
  have hsum : coefficientPolynomial N (P d y p) =
      ∑ k ∈ Finset.range (N + 1),
        Polynomial.C ((coefficientPolynomial N (P d y p)).coeff k) * Polynomial.X ^ k := by
    conv_lhs => rw [Polynomial.as_sum_range' (coefficientPolynomial N (P d y p)) (N + 1) hdeg]
    refine Finset.sum_congr rfl fun k _ => by rw [← Polynomial.C_mul_X_pow_eq_monomial]
  conv_rhs => rw [← coefficientPolynomial_represents N (P d y p), hsum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, Algebra.smul_def]
  rfl

private theorem s1JetEqOn_iff_coeff (N : ℕ) {U : Set F1PhasePt} {P Q : F1JetSym N} :
    f1JetEqOn N U P Q ↔ ∀ k ≤ N, f1ZEqOn U (f1JetCoeff N k P) (f1JetCoeff N k Q) := by
  constructor
  · intro h k _ d q hq
    unfold f1JetCoeff; rw [h d q hq]
  · intro h d q hq
    rw [← s1JetOfCoeffs_coeff N P, ← s1JetOfCoeffs_coeff N Q]
    unfold f1JetOfCoeffs
    refine Finset.sum_congr rfl fun k hk => ?_
    dsimp only
    rw [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) d q hq]

private theorem s1JetCoeff_add (N k : ℕ) (P Q : F1JetSym N) :
    f1JetCoeff N k (f1JetAdd N P Q) = f1ZAdd (f1JetCoeff N k P) (f1JetCoeff N k Q) := by
  ext d y p; unfold f1JetCoeff f1JetAdd f1ZAdd; rw [map_add, Polynomial.coeff_add]

private theorem s1JetCoeff_sub (N k : ℕ) (P Q : F1JetSym N) :
    f1JetCoeff N k (f1JetSub N P Q) = f1ZSub (f1JetCoeff N k P) (f1JetCoeff N k Q) := by
  ext d y p; unfold f1JetCoeff f1JetSub f1ZSub; rw [map_sub, Polynomial.coeff_sub]

private theorem s1JetCoeff_neg (N k : ℕ) (P : F1JetSym N) :
    f1JetCoeff N k (f1JetNeg N P) = f1ZSmul (-1) (f1JetCoeff N k P) := by
  ext d y p; unfold f1JetCoeff f1JetNeg f1ZSmul; rw [map_neg, Polynomial.coeff_neg]; ring

private theorem s1JetCoeff_smul (N k : ℕ) (c : ℂ) (P : F1JetSym N) :
    f1JetCoeff N k (f1JetSmul N c P) = f1ZSmul c (f1JetCoeff N k P) := by
  ext d y p; unfold f1JetCoeff f1JetSmul f1ZSmul; rw [map_smul, Polynomial.coeff_smul, smul_eq_mul]

private theorem s1JetCoeff_one (N k : ℕ) (hk : k ≤ N) :
    f1JetCoeff N k (f1JetOne N) = if k = 0 then f1ZOne else f1ZZero :=
  s1JetCoeff_ofCoeffs N k hk _

private theorem s1JetCoeff_prod (N k : ℕ) (hk : k ≤ N) (m n : ℤ) (P Q : F1JetSym N) :
    f1JetCoeff N k (f1JetProd N m n P Q) =
      fun d y p => ∑ a ∈ Finset.range (k + 1),
        f1ZProd m n (f1JetCoeff N a P) (f1JetCoeff N (k - a) Q) d y p :=
  s1JetCoeff_ofCoeffs N k hk _

private theorem s1JetCoeff_adjoint (N k : ℕ) (hk : k ≤ N) (m : ℤ) (P : F1JetSym N) :
    f1JetCoeff N k (f1JetAdjoint N m P) = f1ZAdjoint m (f1JetCoeff N k P) :=
  s1JetCoeff_ofCoeffs N k hk _

private theorem s1JetCoeff_extend (N k : ℕ) (hk : k ≤ N) (φ0 : F1ZSym → F1ZSym) (P : F1JetSym N) :
    f1JetCoeff N k (f1JetExtend N φ0 P) = φ0 (f1JetCoeff N k P) :=
  s1JetCoeff_ofCoeffs N k hk _

private theorem s1JetScalarTrunc_eq_restriction (N : ℕ) (x : JetAlgebra (N + 1)) :
    f1JetScalarTrunc N x = Amplitude.restriction N x := by
  unfold f1JetScalarTrunc
  have hdeg : (coefficientPolynomial (N + 1) x).natDegree < N + 2 := by
    by_cases hz : coefficientPolynomial (N + 1) x = 0
    · simp [hz]
    · exact (Polynomial.natDegree_lt_iff_degree_lt hz).mpr (coefficientPolynomial_degree_lt (N + 1) x)
  have hsum : coefficientPolynomial (N + 1) x =
      ∑ k ∈ Finset.range (N + 2),
        Polynomial.C ((coefficientPolynomial (N + 1) x).coeff k) * Polynomial.X ^ k := by
    conv_lhs => rw [Polynomial.as_sum_range' (coefficientPolynomial (N + 1) x) (N + 2) hdeg]
    refine Finset.sum_congr rfl fun k _ => by rw [← Polynomial.C_mul_X_pow_eq_monomial]
  have hx : x = ∑ k ∈ Finset.range (N + 2),
      ((coefficientPolynomial (N + 1) x).coeff k) • (parameter (N + 1)) ^ k := by
    conv_lhs => rw [← coefficientPolynomial_represents (N + 1) x, hsum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, Algebra.smul_def]; rfl
  conv_rhs => rw [hx, map_sum, Finset.sum_range_succ]
  have htop : (Amplitude.restriction N) (((coefficientPolynomial (N + 1) x).coeff (N + 1)) •
      parameter (N + 1) ^ (N + 1)) = 0 := by
    rw [map_smul, map_pow, restriction_parameter, parameter_pow_succ, smul_zero]
  rw [htop, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_pow, restriction_parameter]

private theorem s1JetCoeff_trunc (N k : ℕ) (hk : k ≤ N) (P : F1JetSym (N + 1)) :
    f1JetCoeff N k (f1JetTrunc N P) = f1JetCoeff (N + 1) k P := by
  ext d y p
  unfold f1JetCoeff f1JetTrunc f1JetScalarTrunc
  rw [s1CoeffPoly_sum_param, Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [hjk.symm]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot


section S1LocAliases

variable [hLoc : Fact T_f_1_local_model_v1]

private theorem s1SkewLift_eq_zero_and_neg {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {H : F1PhasePt → ℂ} (hH : AnalyticOnNhd ℂ H U) (hHhom : f1IsHomog 1 U H) :
    f1DropIsAnalytic 1 U (f1SkewLift H) ∧
    (∀ q ∈ U, f1SkewLift H 0 q.1 q.2 = H q) ∧
    (∀ k, ∀ q ∈ U, f1DropAdjoint (f1SkewLift H) k q.1 q.2 = -f1SkewLift H k q.1 q.2) :=
  hLoc.out.2.2.2.1 U H hU hUc hH hHhom

private theorem s1ZProd_order_indep {U : Set F1PhasePt} (hU : IsOpen U) {m m' n n' : ℤ}
    (hm : m ≤ m') (hn : n ≤ n') {P Q : F1ZSym}
    (hPm : f1InFiltration m U P) (hQn : f1InFiltration n U Q) :
    f1ZEqOn U (f1ZProd m' n' P Q) (f1ZProd m n P Q) :=
  hLoc.out.2.2.2.2.2.2.2.2.2.1.1 U hU m m' n n' hm hn P Q hPm hQn

private theorem s1ZAdjoint_order_indep {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {m m' : ℤ} (hm : m ≤ m') {P : F1ZSym} (hPm : f1InFiltration m U P) :
    f1ZEqOn U (f1ZAdjoint m' P) (f1ZAdjoint m P) :=
  hLoc.out.2.2.2.2.2.2.2.2.2.1.2.1 U hU hUc m m' hm P hPm

private theorem s1ZComm_principal {U : Set F1PhasePt} (m n : ℤ) (P Q : F1ZSym) :
    f1InFiltration (m + n - 1) U (f1ZComm m n P Q) ∧
    ∀ q ∈ U, f1Principal (m + n - 1) (f1ZComm m n P Q) q =
      f1Poisson (f1Principal m P) (f1Principal n Q) q :=
  hLoc.out.2.2.2.2.2.2.2.2.2.1.2.2.1 U m n P Q

private theorem s1Euler_identity (d : ℤ) {U : Set F1PhasePt} (hUc : f1IsConic U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hh : f1IsHomog d U f)
    {q : F1PhasePt} (hq : q ∈ U) :
    ∑ i : Fin 3, q.2 i * f1DP i f q = (d : ℂ) * f q :=
  hLoc.out.2.2.2.2.2.2.2.2.2.1.2.2.2.1 d U hUc f hf hh q hq

private theorem s1DropAdjoint_one (k : ℕ) (q : F1PhasePt) :
    f1DropAdjoint f1DropOne k q.1 q.2 = f1DropOne k q.1 q.2 :=
  hLoc.out.2.2.2.2.2.2.2.2.2.1.2.2.2.2 k q

private theorem s1ZIsAnalytic_zero {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) (m : ℤ) :
    f1ZIsAnalytic m U f1ZZero :=
  hLoc.out.2.2.2.2.2.2.2.2.2.2.1.1 U hU hUc m

private theorem s1ZIsAnalytic_of_le {U : Set F1PhasePt} {m m' : ℤ} (hm : m ≤ m') {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) : f1ZIsAnalytic m' U P :=
  hLoc.out.2.2.2.2.2.2.2.2.2.2.1.2.2.1 U m m' hm P hP

private theorem s1ZIsAnalytic_smul {U : Set F1PhasePt} {m : ℤ} (c : ℂ) {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) : f1ZIsAnalytic m U (f1ZSmul c P) :=
  hLoc.out.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 U m c P hP

private theorem s1ZIsAnalytic_finset_sum {α : Type} (s : Finset α) {U : Set F1PhasePt}
    (hU : IsOpen U) (hUc : f1IsConic U) (m : ℤ) (F : α → F1ZSym)
    (hF : ∀ a ∈ s, f1ZIsAnalytic m U (F a)) :
    f1ZIsAnalytic m U (fun d y p => ∑ a ∈ s, F a d y p) :=
  hLoc.out.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1 α s U hU hUc m F hF

private theorem s1ZIsAnalytic_congr {U : Set F1PhasePt} {m : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hPQ : f1ZEqOn U P Q) : f1ZIsAnalytic m U Q :=
  hLoc.out.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1 U m P Q hP hPQ

private theorem s1ZAdjoint_congr {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) (m : ℤ)
    {P P' : F1ZSym} (hP : f1ZEqOn U P P') : f1ZEqOn U (f1ZAdjoint m P) (f1ZAdjoint m P') :=
  hLoc.out.2.2.2.2.2.2.2.2.2.2.2.2.1 U hU hUc m P P' hP

private theorem s1ZAdjoint_add (m : ℤ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {P Q : F1ZSym} (hP : ∀ r, AnalyticOnNhd ℂ (f1Piece (f1ToDrop m P) r) U)
    (hQ : ∀ r, AnalyticOnNhd ℂ (f1Piece (f1ToDrop m Q) r) U) :
    f1ZEqOn U (f1ZAdjoint m (f1ZAdd P Q)) (f1ZAdd (f1ZAdjoint m P) (f1ZAdjoint m Q)) :=
  hLoc.out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m U hU hUc P Q hP hQ

private theorem s1ZAdjoint_smul (m : ℤ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    (c : ℂ) {P : F1ZSym} (hP : ∀ r, AnalyticOnNhd ℂ (f1Piece (f1ToDrop m P) r) U) :
    f1ZEqOn U (f1ZAdjoint m (f1ZSmul c P)) (f1ZSmul c (f1ZAdjoint m P)) :=
  hLoc.out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 m U hU hUc c P hP

private theorem s1JetAna_of_le {N : ℕ} {m m' : ℤ} (hm : m ≤ m') {U : Set F1PhasePt}
    {P : F1JetSym N} (hP : s1JetAna N m U P) : s1JetAna N m' U P :=
  fun k hk => s1ZIsAnalytic_of_le hm (hP k hk)

private theorem s1JetAna_congr {N : ℕ} {m : ℤ} {U : Set F1PhasePt} {P Q : F1JetSym N}
    (hP : s1JetAna N m U P) (hPQ : f1JetEqOn N U P Q) : s1JetAna N m U Q :=
  fun k hk => s1ZIsAnalytic_congr (hP k hk) ((s1JetEqOn_iff_coeff N).mp hPQ k hk)

private theorem s1JetAna_neg {N : ℕ} {m : ℤ} {U : Set F1PhasePt} {P : F1JetSym N}
    (hP : s1JetAna N m U P) : s1JetAna N m U (f1JetNeg N P) := fun k hk => by
  rw [s1JetCoeff_neg]; exact s1ZIsAnalytic_smul (-1) (hP k hk)

private theorem s1JetAna_smul {N : ℕ} {m : ℤ} {U : Set F1PhasePt} (c : ℂ) {P : F1JetSym N}
    (hP : s1JetAna N m U P) : s1JetAna N m U (f1JetSmul N c P) := fun k hk => by
  rw [s1JetCoeff_smul]; exact s1ZIsAnalytic_smul c (hP k hk)

end S1LocAliases

section S1BchAliases

variable [hBch : Fact T_f_1_jet_bch_v1]

private theorem s1JetProd_congr (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (m n : ℤ)
    {P P' Q Q' : F1JetSym N} (hP : f1JetEqOn N U P P') (hQ : f1JetEqOn N U Q Q') :
    f1JetEqOn N U (f1JetProd N m n P Q) (f1JetProd N m n P' Q') :=
  hBch.out.1.1 N U hU m n P P' Q Q' hP hQ

private theorem s1JetProd_order_indep (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {m m' n n' : ℤ} (hm : m ≤ m') (hn : n ≤ n') {P Q : F1JetSym N}
    (hP : s1JetAna N m U P) (hQ : s1JetAna N n U Q) :
    f1JetEqOn N U (f1JetProd N m' n' P Q) (f1JetProd N m n P Q) :=
  hBch.out.1.2.1 N U hU m m' n n' hm hn P Q hP hQ

private theorem s1JetProd_assoc (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {m n l : ℤ} {P Q R : F1JetSym N}
    (hP : s1JetAna N m U P) (hQ : s1JetAna N n U Q) (hR : s1JetAna N l U R) :
    f1JetEqOn N U (f1JetProd N (m + n) l (f1JetProd N m n P Q) R)
      (f1JetProd N m (n + l) P (f1JetProd N n l Q R)) :=
  hBch.out.1.2.2.1 N U hU hUc m n l P Q R hP hQ hR

private theorem s1JetProd_one_left (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    (m : ℤ) {P : F1JetSym N} (hP : s1JetAna N m U P) :
    f1JetEqOn N U (f1JetProd N 0 m (f1JetOne N) P) P :=
  hBch.out.1.2.2.2.1 N U hU hUc m P hP

private theorem s1JetProd_one_right (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    (m : ℤ) {P : F1JetSym N} (hP : s1JetAna N m U P) :
    f1JetEqOn N U (f1JetProd N m 0 P (f1JetOne N)) P :=
  hBch.out.1.2.2.2.2.1 N U hU hUc m P hP

private theorem s1JetProd_zero_left (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) (m n : ℤ) (Q : F1JetSym N) :
    f1JetEqOn N U (f1JetProd N m n (fun _ _ _ => 0) Q) (fun _ _ _ => 0) :=
  hBch.out.1.2.2.2.2.2.1 N U hU hUc m n Q

private theorem s1JetAdjoint_prod (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {m n : ℤ} {P Q : F1JetSym N} (hP : s1JetAna N m U P) (hQ : s1JetAna N n U Q) :
    f1JetEqOn N U (f1JetAdjoint N (m + n) (f1JetProd N m n P Q))
      (f1JetProd N n m (f1JetAdjoint N n Q) (f1JetAdjoint N m P)) :=
  hBch.out.1.2.2.2.2.2.2.1 N U hU hUc m n P Q hP hQ

private theorem s1JetAna_prod {N : ℕ} {m n : ℤ} {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {P Q : F1JetSym N} (hP : s1JetAna N m U P) (hQ : s1JetAna N n U Q) :
    s1JetAna N (m + n) U (f1JetProd N m n P Q) :=
  hBch.out.1.2.2.2.2.2.2.2.1 N m n U hU hUc P Q hP hQ

private theorem s1JetAna_adjoint {N : ℕ} {m : ℤ} {U : Set F1PhasePt} {P : F1JetSym N}
    (hP : s1JetAna N m U P) : s1JetAna N m U (f1JetAdjoint N m P) :=
  hBch.out.1.2.2.2.2.2.2.2.2.1 N m U P hP

private theorem s1JetAna_one (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) :
    s1JetAna N 0 U (f1JetOne N) :=
  hBch.out.1.2.2.2.2.2.2.2.2.2.1 N U hU hUc

private theorem s1JetAna_finset_sum {ι : Type} (s : Finset ι) (N : ℕ) (m : ℤ)
    {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    (F : ι → F1JetSym N) (hF : ∀ a ∈ s, s1JetAna N m U (F a)) :
    s1JetAna N m U (fun d y p => ∑ a ∈ s, F a d y p) :=
  hBch.out.1.2.2.2.2.2.2.2.2.2.2 ι s N m U hU hUc F hF

private theorem s1JetPow_coeff_zero_lt (N : ℕ) (m : ℤ) {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) {B : F1JetSym N} (hB : s1JetAna N m U B) (hBid : f1JetInIdeal N U B) :
    ∀ j : ℕ, s1JetAna N (j * m) U (f1JetPow N m B j) ∧
      ∀ r < j, r ≤ N → f1ZEqOn U (f1JetCoeff N r (f1JetPow N m B j)) f1ZZero :=
  hBch.out.2.1.1 N m U hU hUc B hB hBid

private theorem s1JetPow_add (N : ℕ) (m : ℤ) (hm : 0 ≤ m) {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) {B : F1JetSym N} (hB : s1JetAna N m U B) (hBid : f1JetInIdeal N U B)
    (a b : ℕ) :
    f1JetEqOn N U (f1JetProd N (a * m) (b * m) (f1JetPow N m B a) (f1JetPow N m B b))
      (f1JetPow N m B (a + b)) :=
  hBch.out.2.1.2.1 N m hm U hU hUc B hB hBid a b

private theorem s1JetExp_ana (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {B : F1JetSym N} (hB : s1JetAna N 1 U B) (hBid : f1JetInIdeal N U B) :
    s1JetAna N N U (f1JetExp N B) :=
  hBch.out.2.1.2.2.1 N U hU hUc B hB hBid

private theorem s1JetExp_inv_right (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {B : F1JetSym N} (hB : s1JetAna N 1 U B) (hBid : f1JetInIdeal N U B) :
    f1JetEqOn N U (f1JetProd N N N (f1JetExp N B) (f1JetExp N (f1JetNeg N B))) (f1JetOne N) :=
  hBch.out.2.1.2.2.2.1 N U hU hUc B hB hBid

private theorem s1JetExp_inv_left (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {B : F1JetSym N} (hB : s1JetAna N 1 U B) (hBid : f1JetInIdeal N U B) :
    f1JetEqOn N U (f1JetProd N N N (f1JetExp N (f1JetNeg N B)) (f1JetExp N B)) (f1JetOne N) :=
  hBch.out.2.1.2.2.2.2.1 N U hU hUc B hB hBid

private theorem s1JetExp_congr (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) {A B : F1JetSym N}
    (hAB : f1JetEqOn N U A B) : f1JetEqOn N U (f1JetExp N A) (f1JetExp N B) := by
  have hpow : ∀ k : ℕ, f1JetEqOn N U (f1JetPow N 1 A k) (f1JetPow N 1 B k) := by
    intro k; induction k with
    | zero => exact fun _ _ _ => rfl
    | succ k ih => exact s1JetProd_congr N hU 1 ((k : ℤ) * 1) hAB ih
  intro d q hq; unfold f1JetExp
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hpow k d q hq]

private theorem s1JetExp_adjoint (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {B : F1JetSym N} (hB : s1JetAna N 1 U B) (hBid : f1JetInIdeal N U B)
    (hskew : f1JetEqOn N U (f1JetAdjoint N 1 B) (f1JetNeg N B)) :
    f1JetEqOn N U (f1JetAdjoint N N (f1JetExp N B)) (f1JetExp N (f1JetNeg N B)) := fun d q hq =>
  (hBch.out.2.1.2.2.2.2.2 N U hU hUc B hB hBid d q hq).trans
    (s1JetExp_congr N hU hskew d q hq)

private theorem s1JetAdStep_iter_ana (N : ℕ) (m : ℤ) {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) {B P : F1JetSym N} (hB : s1JetAna N 1 U B) (hBid : f1JetInIdeal N U B)
    (hP : s1JetAna N m U P) (k : ℕ) :
    s1JetAna N m U ((s1JetAdStep N m B)^[k] P) ∧
    (∀ r < k, r ≤ N → f1ZEqOn U (f1JetCoeff N r ((s1JetAdStep N m B)^[k] P)) f1ZZero) ∧
    (∀ q ∈ U, f1JetPrincipal N m ((s1JetAdStep N m B)^[k] P) q =
      (f1JetPoissonStep N (f1JetPrincipal N 1 B))^[k] (f1JetPrincipal N m P) q) :=
  (hBch.out.2.2.1.1 N m U hU hUc B P hB hBid hP).1 k

private theorem s1JetAd_eq_expAd (N : ℕ) (m : ℤ) {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) {B P : F1JetSym N} (hB : s1JetAna N 1 U B) (hBid : f1JetInIdeal N U B)
    (hP : s1JetAna N m U P) :
    f1JetEqOn N U
      (f1JetAd N N m (f1JetExp N B) (f1JetExp N (f1JetNeg N B)) P)
      (fun d y p => ∑ k ∈ Finset.range (N + 1),
        ((k.factorial : ℂ))⁻¹ • (s1JetAdStep N m B)^[k] P d y p) :=
  (hBch.out.2.2.1.1 N m U hU hUc B P hB hBid hP).2

private theorem s1JetBCH_exists (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {X Y : F1JetSym N} (hX : s1JetAna N 1 U X) (hXid : f1JetInIdeal N U X)
    (hY : s1JetAna N 1 U Y) (hYid : f1JetInIdeal N U Y) :
    ∃ W : F1JetSym N, s1JetAna N 1 U W ∧ f1JetInIdeal N U W ∧
      f1JetEqOn N U (f1JetExp N W) (f1JetProd N N N (f1JetExp N X) (f1JetExp N Y)) :=
  hBch.out.2.2.1.2.1 N U hU hUc X Y hX hXid hY hYid

private theorem s1JetExp_inj (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {A B : F1JetSym N} (hA : s1JetAna N 1 U A) (hAid : f1JetInIdeal N U A)
    (hB : s1JetAna N 1 U B) (hBid : f1JetInIdeal N U B)
    (heq : f1JetEqOn N U (f1JetExp N A) (f1JetExp N B)) :
    f1JetEqOn N U A B :=
  hBch.out.2.2.1.2.2 N U hU hUc A B hA hAid hB hBid heq

private theorem s1JetExtend_congr (N : ℕ) {D_src D_tgt : Set F1PhasePt}
    {φ0 : F1ZSym → F1ZSym} {E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hφ : f1IsLocalOpMap D_src D_tgt φ0 E0) {P Q : F1JetSym N} (hPQ : f1JetEqOn N D_src P Q) :
    f1JetEqOn N D_tgt (f1JetExtend N φ0 P) (f1JetExtend N φ0 Q) :=
  (hBch.out.2.2.2.1 N D_src D_tgt φ0 E0 hφ).1 P Q hPQ

private theorem s1JetExtend_ana (N : ℕ) (m : ℤ) {D_src D_tgt : Set F1PhasePt}
    {φ0 : F1ZSym → F1ZSym} {E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hφ : f1IsLocalOpMap D_src D_tgt φ0 E0) {P : F1JetSym N} (hP : s1JetAna N m D_src P) :
    s1JetAna N m D_tgt (f1JetExtend N φ0 P) :=
  (hBch.out.2.2.2.1 N D_src D_tgt φ0 E0 hφ).2.1 m P hP

private theorem s1JetExtend_ideal (N : ℕ) {D_src D_tgt : Set F1PhasePt}
    {φ0 : F1ZSym → F1ZSym} {E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hφ : f1IsLocalOpMap D_src D_tgt φ0 E0) {P : F1JetSym N} (hPid : f1JetInIdeal N D_src P) :
    f1JetInIdeal N D_tgt (f1JetExtend N φ0 P) :=
  (hBch.out.2.2.2.1 N D_src D_tgt φ0 E0 hφ).2.2.1 P hPid

private theorem s1JetExtend_one (N : ℕ) {D_src D_tgt : Set F1PhasePt}
    {φ0 : F1ZSym → F1ZSym} {E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hφ : f1IsLocalOpMap D_src D_tgt φ0 E0) :
    f1JetEqOn N D_tgt (f1JetExtend N φ0 (f1JetOne N)) (f1JetOne N) :=
  (hBch.out.2.2.2.1 N D_src D_tgt φ0 E0 hφ).2.2.2.1

private theorem s1JetExtend_neg (N : ℕ) {D_src D_tgt : Set F1PhasePt}
    {φ0 : F1ZSym → F1ZSym} {E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hφ : f1IsLocalOpMap D_src D_tgt φ0 E0) (P : F1JetSym N) :
    f1JetEqOn N D_tgt (f1JetExtend N φ0 (f1JetNeg N P)) (f1JetNeg N (f1JetExtend N φ0 P)) :=
  (hBch.out.2.2.2.1 N D_src D_tgt φ0 E0 hφ).2.2.2.2.1 P

private theorem s1JetExtend_prod (N : ℕ) {D_src D_tgt : Set F1PhasePt}
    {φ0 : F1ZSym → F1ZSym} {E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hφ : f1IsLocalOpMap D_src D_tgt φ0 E0) {m n : ℤ} {P Q : F1JetSym N}
    (hP : s1JetAna N m D_src P) (hQ : s1JetAna N n D_src Q) :
    f1JetEqOn N D_tgt (f1JetExtend N φ0 (f1JetProd N m n P Q))
      (f1JetProd N m n (f1JetExtend N φ0 P) (f1JetExtend N φ0 Q)) :=
  (hBch.out.2.2.2.1 N D_src D_tgt φ0 E0 hφ).2.2.2.2.2.1 m n P Q hP hQ

private theorem s1JetExtend_adjoint (N : ℕ) {D_src D_tgt : Set F1PhasePt}
    {φ0 : F1ZSym → F1ZSym} {E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hφ : f1IsLocalOpMap D_src D_tgt φ0 E0) {m : ℤ} {P : F1JetSym N} (hP : s1JetAna N m D_src P) :
    f1JetEqOn N D_tgt (f1JetExtend N φ0 (f1JetAdjoint N m P))
      (f1JetAdjoint N m (f1JetExtend N φ0 P)) :=
  (hBch.out.2.2.2.1 N D_src D_tgt φ0 E0 hφ).2.2.2.2.2.2.1 m P hP

private theorem s1JetExtend_exp (N : ℕ) {D_src D_tgt : Set F1PhasePt}
    (_hDsrc : IsOpen D_src) (_hDsrcC : f1IsConic D_src) (_hDtgt : IsOpen D_tgt)
    {φ0 : F1ZSym → F1ZSym} {E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hφ : f1IsLocalOpMap D_src D_tgt φ0 E0) {B : F1JetSym N}
    (hB : s1JetAna N 1 D_src B) (hBid : f1JetInIdeal N D_src B) :
    f1JetEqOn N D_tgt (f1JetExtend N φ0 (f1JetExp N B)) (f1JetExp N (f1JetExtend N φ0 B)) :=
  (hBch.out.2.2.2.1 N D_src D_tgt φ0 E0 hφ).2.2.2.2.2.2.2.1 B hB hBid

private theorem s1JetExtend_principal (N : ℕ) (m : ℤ) {D_src D_tgt : Set F1PhasePt}
    {φ0 : F1ZSym → F1ZSym} {E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hφ : f1IsLocalOpMap D_src D_tgt φ0 E0) {P : F1JetSym N} (hP : s1JetAna N m D_src P)
    {q : F1PhasePt} (hq : q ∈ D_tgt) :
    f1JetPrincipal N m (f1JetExtend N φ0 P) q = f1JetExtendScalar N E0 (f1JetPrincipal N m P) q :=
  (hBch.out.2.2.2.1 N D_src D_tgt φ0 E0 hφ).2.2.2.2.2.2.2.2 m P hP q hq

private theorem s1JetTrunc_neg (N : ℕ) (P : F1JetSym (N + 1)) :
    f1JetTrunc N (f1JetNeg (N + 1) P) = f1JetNeg N (f1JetTrunc N P) :=
  hBch.out.2.2.2.2.1 N P

private theorem s1JetTrunc_extend (N : ℕ) (φ0 : F1ZSym → F1ZSym) (P : F1JetSym (N + 1)) :
    f1JetTrunc N (f1JetExtend (N + 1) φ0 P) = f1JetExtend N φ0 (f1JetTrunc N P) :=
  hBch.out.2.2.2.2.2.1 N φ0 P

private theorem s1JetTrunc_prod (N : ℕ) (m n : ℤ) (P Q : F1JetSym (N + 1)) :
    f1JetTrunc N (f1JetProd (N + 1) m n P Q) = f1JetProd N m n (f1JetTrunc N P) (f1JetTrunc N Q) :=
  hBch.out.2.2.2.2.2.2.1 N m n P Q

private theorem s1JetTrunc_exp (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {B : F1JetSym (N + 1)} (hB : s1JetAna (N + 1) 1 U B) (hBid : f1JetInIdeal (N + 1) U B) :
    f1JetEqOn N U (f1JetTrunc N (f1JetExp (N + 1) B)) (f1JetExp N (f1JetTrunc N B)) :=
  hBch.out.2.2.2.2.2.2.2 N U hU hUc B hB hBid

end S1BchAliases

private theorem s1JetPoissonStep_def (N : ℕ) (H f : F1PhasePt → Amplitude.JetAlgebra N) (q : F1PhasePt) :
    f1JetPoissonStep N H f q =
      ∑ r ∈ Finset.range (N + 1),
        (∑ k ∈ Finset.range (r + 1),
          f1Poisson (fun z => (coefficientPolynomial N (H z)).coeff k)
            (fun z => (coefficientPolynomial N (f z)).coeff (r - k)) q) •
          (Amplitude.parameter N) ^ r := rfl

section S1LocOnly

variable [hLoc : Fact T_f_1_local_model_v1]

/-- If `H ∈ ε A_N` has analytic homogeneous degree-1 coefficients on a conic open set `U` and
`exp(X_H)(y_a) = y_a` for all `a : Fin 3`, then `H = 0` on `U` (by strong induction on `ε`-degree
and Euler's homogeneous identity). -/
private theorem s1JetClassicalExp_eq_ya_zero (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) {H : F1PhasePt → Amplitude.JetAlgebra N}
    (hH_ana : ∀ r ≤ N, AnalyticOnNhd ℂ (fun q => (coefficientPolynomial N (H q)).coeff r) U ∧
      f1IsHomog 1 U (fun q => (coefficientPolynomial N (H q)).coeff r))
    (hH0 : ∀ q ∈ U, (coefficientPolynomial N (H q)).coeff 0 = 0)
    (hfix : ∀ (a : Fin 3), ∀ q ∈ U,
      f1JetClassicalExp N H (fun z => (z.1 a) • (1 : Amplitude.JetAlgebra N)) q =
        (q.1 a) • (1 : Amplitude.JetAlgebra N)) :
    ∀ r ≤ N, ∀ q ∈ U, (coefficientPolynomial N (H q)).coeff r = 0 := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hrN q hq
    by_cases hr0 : r = 0
    · subst hr0; exact hH0 q hq
    · -- Show that for any a : Fin 3, the ε^r-coefficient of f1JetClassicalExp N H ya is ∂_{p_a} H_r!
      have hzero_below : ∀ s < r, ∀ z ∈ U, (coefficientPolynomial N (H z)).coeff s = 0 :=
        fun s hs z hz => ih s hs (by omega) z hz
      have hiter_zero : ∀ (a : Fin 3) (k : ℕ),
          (∀ s < k * r, s ≤ N → ∀ z ∈ U,
            (coefficientPolynomial N ((f1JetPoissonStep N H)^[k]
              (fun w => (w.1 a) • (1 : Amplitude.JetAlgebra N)) z)).coeff s = 0) := by
        intro a k
        induction k with
        | zero => intro s hs; omega
        | succ k ihk =>
          intro s hs hsN z hz
          rw [Function.iterate_succ_apply']
          rw [s1JetPoissonStep_def]
          rw [s1CoeffPoly_sum_param, Polynomial.finsetSum_coeff, Finset.sum_eq_single s]
          · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
            refine Finset.sum_eq_zero fun u hu => ?_
            have hus : u ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
            by_cases hur : u < r
            · have hEq : Set.EqOn (fun w => (coefficientPolynomial N (H w)).coeff u) (fun _ => 0) U :=
                fun w hw => hzero_below u hur w hw
              unfold f1Poisson
              refine Finset.sum_eq_zero fun i _ => ?_
              simp only [s1DY_eq_fun, s1DP_eq_fun]
              rw [s1DirD_congr (s1DirP i) hU hEq hz, s1DirD_congr (s1DirY i) hU hEq hz,
                s1DirD_const, s1DirD_const]
              ring
            · have hsu : s - u < k * r := by
                have hmul : (k + 1) * r = k * r + r := by ring
                omega
              have hEq : Set.EqOn (fun w => (coefficientPolynomial N
                  ((f1JetPoissonStep N H)^[k] (fun w => (w.1 a) • (1 : Amplitude.JetAlgebra N)) w)).coeff (s - u))
                  (fun _ => 0) U := fun w hw => ihk (s - u) hsu (by omega) w hw
              unfold f1Poisson
              refine Finset.sum_eq_zero fun i _ => ?_
              simp only [s1DY_eq_fun, s1DP_eq_fun]
              rw [s1DirD_congr (s1DirY i) hU hEq hz, s1DirD_congr (s1DirP i) hU hEq hz,
                s1DirD_const, s1DirD_const]
              ring
          · intro j _ hjs; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hjs.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hsN)) hnot
      -- Extract ε^r-coefficient of f1JetClassicalExp N H ya = ya at q:
      have hDP0 : ∀ a : Fin 3, f1DP a (fun w => (coefficientPolynomial N (H w)).coeff r) q = 0 := by
        intro a
        have hEq := congrArg (fun v => (coefficientPolynomial N v).coeff r) (hfix a q hq)
        have hR : (coefficientPolynomial N ((q.1 a) • (1 : Amplitude.JetAlgebra N))).coeff r = 0 := by
          have h1 : (q.1 a) • (1 : Amplitude.JetAlgebra N) =
              ∑ k ∈ Finset.range (N + 1), (if k = 0 then q.1 a else 0) • (Amplitude.parameter N) ^ k := by
            rw [Finset.sum_eq_single 0]
            · simp
            · intro k _ hk; simp [hk]
            · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) hnot
          rw [h1, s1CoeffPoly_sum_param, Polynomial.finsetSum_coeff, Finset.sum_eq_single r]
          · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, ite_eq_right hr0]
          · intro j _ hjr; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hjr.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hrN)) hnot
        have hL : (coefficientPolynomial N (f1JetClassicalExp N H
            (fun z => (z.1 a) • (1 : Amplitude.JetAlgebra N)) q)).coeff r =
            f1DP a (fun w => (coefficientPolynomial N (H w)).coeff r) q := by
          unfold f1JetClassicalExp
          rw [map_sum, Polynomial.finsetSum_coeff]
          have h1in : (1 : ℕ) ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
          rw [Finset.sum_eq_single 1]
          · simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, Function.iterate_one]
            unfold f1JetPoissonStep
            rw [s1CoeffPoly_sum_param, Polynomial.finsetSum_coeff, Finset.sum_eq_single r]
            · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
              rw [Finset.sum_eq_single r]
              · rw [Nat.sub_self]
                have hya0 : Set.EqOn (fun w => (coefficientPolynomial N ((w.1 a) • (1 : Amplitude.JetAlgebra N))).coeff 0)
                    (fun w => w.1 a) U := by
                  intro w _
                  have h1 : (w.1 a) • (1 : Amplitude.JetAlgebra N) =
                      ∑ k ∈ Finset.range (N + 1), (if k = 0 then w.1 a else 0) • (Amplitude.parameter N) ^ k := by
                    rw [Finset.sum_eq_single 0]
                    · simp
                    · intro k _ hk; simp [hk]
                    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) hnot
                  dsimp only; rw [h1, s1CoeffPoly_sum_param, Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
                  · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, ite_eq_left rfl]
                  · intro j _ hj0; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hj0.symm]
                  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) hnot
                unfold f1Poisson
                have hcoord : ∀ i : Fin 3,
                    f1DY i (fun w => (coefficientPolynomial N ((w.1 a) • (1 : Amplitude.JetAlgebra N))).coeff 0) q =
                      (if i = a then (1 : ℂ) else 0) ∧
                    f1DP i (fun w => (coefficientPolynomial N ((w.1 a) • (1 : Amplitude.JetAlgebra N))).coeff 0) q = 0 := by
                  intro i
                  have hda : HasFDerivAt (fun w : F1PhasePt => w.1 a)
                      ((ContinuousLinearMap.proj (R := ℂ) a).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) q :=
                    ((ContinuousLinearMap.proj (R := ℂ) a).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt
                  constructor
                  · simp only [s1DY_eq_fun]
                    rw [s1DirD_congr (s1DirY i) hU hya0 hq]
                    change fderiv ℂ (fun w : F1PhasePt => w.1 a) q (s1DirY i) = _
                    rw [hda.fderiv]
                    change (Pi.single i (1 : ℂ) : F1Coord) a = _
                    by_cases hia : i = a
                    · subst hia; simp
                    · rw [Pi.single_eq_of_ne (Ne.symm hia), ite_eq_right hia]
                  · simp only [s1DP_eq_fun]
                    rw [s1DirD_congr (s1DirP i) hU hya0 hq]
                    change fderiv ℂ (fun w : F1PhasePt => w.1 a) q (s1DirP i) = 0
                    rw [hda.fderiv]; rfl
                rw [Finset.sum_eq_single a]
                · rw [(hcoord a).1, (hcoord a).2, ite_eq_left rfl]; ring
                · intro i _ hia; rw [(hcoord i).1, (hcoord i).2, ite_eq_right (fun h => absurd h hia)]; ring
                · intro hnot; exact absurd (Finset.mem_univ a) hnot
              · intro u hu hur
                have hus : u < r := by have := Finset.mem_range.mp hu; omega
                have hEq : Set.EqOn (fun w => (coefficientPolynomial N (H w)).coeff u) (fun _ => 0) U :=
                  fun w hw => hzero_below u hus w hw
                unfold f1Poisson
                refine Finset.sum_eq_zero fun i _ => ?_
                simp only [s1DY_eq_fun, s1DP_eq_fun]
                rw [s1DirD_congr (s1DirP i) hU hEq hq, s1DirD_congr (s1DirY i) hU hEq hq,
                  s1DirD_const, s1DirD_const]; ring
              · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) hnot
            · intro j _ hjr; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hjr.symm]
            · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hrN)) hnot
          · intro k _ hk1
            rw [map_smul, Polynomial.coeff_smul, smul_eq_mul]
            by_cases hk0 : k = 0
            · subst hk0; simp only [Function.iterate_zero, id_eq, hR, mul_zero]
            · have hkr : r < k * r := by
                have hk2 : 2 ≤ k := by omega
                have hr1 : 1 ≤ r := by omega
                nlinarith
              rw [hiter_zero a k r hkr hrN q hq, mul_zero]
          · intro hnot; exact absurd h1in hnot
        rw [hL, hR] at hEq
        exact hEq
      have heul := s1Euler_identity 1 hUc (hH_ana r hrN).1 (hH_ana r hrN).2 hq
      have hsum0 : ∑ i : Fin 3, q.2 i * f1DP i (fun w => (coefficientPolynomial N (H w)).coeff r) q = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hDP0 i, mul_zero]
      rw [hsum0, Int.cast_one, one_mul] at heul
      exact heul.symm

end S1LocOnly

section S1ThmF1

variable [hLoc : Fact T_f_1_local_model_v1] [hBch : Fact T_f_1_jet_bch_v1]

/-- Full proof of Theorem F.1 (coherent finite-amplitude descent, unitarity, inverse orientation,
and exact commutation with amplitude truncation `N + 1 → N`). -/
private theorem s1ThmF1_descent {ι : Type}
    (U : ι → Set F1PhasePt) (O : ι → ι → Set F1PhasePt)
    (O3 : ι → ι → ι → Set F1PhasePt) (O4 : ι → ι → ι → ι → Set F1PhasePt)
    (φ0 : ι → ι → F1ZSym → F1ZSym) (E0 : ι → ι → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
    (Hlog : ι → ι → ℕ → F1PhasePt → ℂ)
    (hAtlas : f1IsRefHalfDensityAtlas U O O3 O4 φ0 E0)
    (hHlog : ∀ i j k, AnalyticOnNhd ℂ (Hlog i j k) (O i j) ∧ f1IsHomog 1 (O i j) (Hlog i j k))
    (_hHlog0 : ∀ i j, ∀ q ∈ O i j, Hlog i j 0 q = 0)
    (hHlogDiag : ∀ i k, ∀ q ∈ O i i, Hlog i i k q = 0)
    (hCocycle : ∀ (N : ℕ) (i j k : ι) (a : Fin 3),
      let H_N : ι → ι → F1PhasePt → Amplitude.JetAlgebra N := fun u v q =>
        ∑ r ∈ Finset.range (N + 1),
          (if r = 0 then (0 : ℂ) else Hlog u v r q) • (Amplitude.parameter N) ^ r
      let E_ijHjk : F1PhasePt → Amplitude.JetAlgebra N :=
        f1JetExtendScalar N (E0 i j) (H_N j k)
      let ya : F1PhasePt → Amplitude.JetAlgebra N := fun q => (q.1 a) • (1 : Amplitude.JetAlgebra N)
      ∀ q ∈ O3 i j k,
        f1JetClassicalExp N (H_N i j)
          (f1JetClassicalExp N E_ijHjk
            (f1JetClassicalExp N (fun w => -H_N i k w) ya)) q = ya q) :
    (∀ N : ℕ,
      let H_N : ι → ι → F1PhasePt → Amplitude.JetAlgebra N := fun u v q =>
        ∑ r ∈ Finset.range (N + 1),
          (if r = 0 then (0 : ℂ) else Hlog u v r q) • (Amplitude.parameter N) ^ r
      let B_N : ι → ι → F1JetSym N := fun u v =>
        f1JetOfCoeffs N fun r =>
          if r = 0 then f1ZZero else f1OfDrop 1 (f1SkewLift (Hlog u v r))
      let U_N : ι → ι → F1JetSym N := fun u v => f1JetExp N (B_N u v)
      let φ_N : ι → ι → ℤ → F1JetSym N → F1JetSym N := fun u v =>
        f1FiniteOverlapMap N (φ0 u v) (B_N u v)
      let C_N : ι → ι → ι → F1JetSym N := fun u v w =>
        f1FiniteTripleUnit N (φ0 u v) (B_N u v) (B_N v w) (B_N u w)
      let E_N : ι → ι → (F1PhasePt → Amplitude.JetAlgebra N) → (F1PhasePt → Amplitude.JetAlgebra N) :=
        fun u v => f1FiniteClassicalAction N (E0 u v) (H_N u v)
      f1IsFiniteCoherentDescent N U O O3 O4 φ_N C_N E_N ∧
      (∀ i j, f1JetIsUnitary N N (O i j) (U_N i j)) ∧
      (∀ i j,
        f1JetEqOn N (O3 i j i) (f1JetExtend N (φ0 i j) (B_N j i)) (f1JetNeg N (B_N i j)) →
        (∀ m P, (∀ r ≤ N, f1ZIsAnalytic m (U i) (f1JetCoeff N r P)) →
          f1JetEqOn N (O3 i j i) (φ_N i j m (φ_N j i m P)) P) ∧
        f1JetEqOn N (O3 i j i) (C_N i j i) (f1JetOne N))) ∧
    (∀ N : ℕ,
      let B_lo : ι → ι → F1JetSym N := fun u v =>
        f1JetOfCoeffs N fun r =>
          if r = 0 then f1ZZero else f1OfDrop 1 (f1SkewLift (Hlog u v r))
      let B_hi : ι → ι → F1JetSym (N + 1) := fun u v =>
        f1JetOfCoeffs (N + 1) fun r =>
          if r = 0 then f1ZZero else f1OfDrop 1 (f1SkewLift (Hlog u v r))
      (∀ i j, f1JetEqOn N (O i j) (f1JetTrunc N (f1JetExp (N + 1) (B_hi i j)))
        (f1JetExp N (B_lo i j))) ∧
      (∀ i j m P, (∀ r ≤ N + 1, f1ZIsAnalytic m (U j) (f1JetCoeff (N + 1) r P)) →
        f1JetEqOn N (O i j)
          (f1JetTrunc N (f1FiniteOverlapMap (N + 1) (φ0 i j) (B_hi i j) m P))
          (f1FiniteOverlapMap N (φ0 i j) (B_lo i j) m (f1JetTrunc N P))) ∧
      (∀ i j k,
        f1JetEqOn N (O3 i j k)
          (f1JetTrunc N (f1FiniteTripleUnit (N + 1) (φ0 i j) (B_hi i j) (B_hi j k) (B_hi i k)))
          (f1FiniteTripleUnit N (φ0 i j) (B_lo i j) (B_lo j k) (B_lo i k)))) := by
  have hU_oc : ∀ i, IsOpen (U i) ∧ f1IsConic (U i) := hAtlas.1
  have hO_oc : ∀ i j, IsOpen (O i j) ∧ f1IsConic (O i j) ∧ O i j ⊆ U i := hAtlas.2.1
  have hO3_oc : ∀ i j k, IsOpen (O3 i j k) ∧ f1IsConic (O3 i j k) ∧
      O3 i j k ⊆ O i j ∧ O3 i j k ⊆ O i k := hAtlas.2.2.1
  have hO4_oc : ∀ i j k l, IsOpen (O4 i j k l) ∧ f1IsConic (O4 i j k l) ∧
      O4 i j k l ⊆ O3 i j k ∧ O4 i j k l ⊆ O3 i k l ∧ O4 i j k l ⊆ O3 i j l := hAtlas.2.2.2.1
  have hφ_U : ∀ i j, f1IsLocalOpMap (U j) (O i j) (φ0 i j) (E0 i j) := hAtlas.2.2.2.2.1
  have hφ_O : ∀ i j k, f1IsLocalOpMap (O j k) (O3 i j k) (φ0 i j) (E0 i j) := hAtlas.2.2.2.2.2.1
  have hφ_O3 : ∀ i j k l, f1IsLocalOpMap (O3 j k l) (O4 i j k l) (φ0 i j) (E0 i j) :=
    hAtlas.2.2.2.2.2.2.1
  have hφ_id : ∀ i P, f1ZEqOn (O i i) (φ0 i i P) P := hAtlas.2.2.2.2.2.2.2.1
  have hφ_coc3 : ∀ i j k m P, f1ZIsAnalytic m (U k) P →
      f1ZEqOn (O3 i j k) (φ0 i j (φ0 j k P)) (φ0 i k P) := hAtlas.2.2.2.2.2.2.2.2.1
  have hφ_coc4 : ∀ i j k l m P, f1ZIsAnalytic m (O k l) P →
      f1ZEqOn (O4 i j k l) (φ0 i j (φ0 j k P)) (φ0 i k P) := hAtlas.2.2.2.2.2.2.2.2.2.1
  have hZAna_sub : ∀ {m : ℤ} {W1 W2 : Set F1PhasePt} (hsub : W1 ⊆ W2) (hW1o : IsOpen W1)
      (hW1c : f1IsConic W1) {P : F1ZSym}, f1ZIsAnalytic m W2 P → f1ZIsAnalytic m W1 P := by
    intro m W1 W2 hsub hW1o hW1c P hP
    refine ⟨fun d hd q hq => hP.1 d hd q (hsub hq), hW1o, hW1c,
      fun r => ⟨(hP.2.2.2.1 r).1.mono hsub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hsub hq) c hc⟩,
      fun K hK hKW1 => hP.2.2.2.2 K hK (hKW1.trans hsub)⟩
  have hJetAna_sub : ∀ {N : ℕ} {m : ℤ} {W1 W2 : Set F1PhasePt} (hsub : W1 ⊆ W2) (hW1o : IsOpen W1)
      (hW1c : f1IsConic W1) {P : F1JetSym N}, s1JetAna N m W2 P → s1JetAna N m W1 P := by
    intro N m W1 W2 hsub hW1o hW1c P hP r hr
    exact hZAna_sub hsub hW1o hW1c (hP r hr)
  -- Helper: B_N properties on O i j
  have hB_props : ∀ (N : ℕ) (i j : ι),
      let B := f1JetOfCoeffs N fun r =>
        if r = 0 then f1ZZero else f1OfDrop 1 (f1SkewLift (Hlog i j r))
      s1JetAna N 1 (O i j) B ∧ f1JetInIdeal N (O i j) B ∧
      f1JetEqOn N (O i j) (f1JetAdjoint N 1 B) (f1JetNeg N B) ∧
      (∀ q ∈ O i j, f1JetPrincipal N 1 B q =
        ∑ r ∈ Finset.range (N + 1),
          (if r = 0 then (0 : ℂ) else Hlog i j r q) • (Amplitude.parameter N) ^ r) := by
    intro N i j B
    have hO := hO_oc i j
    have hana : s1JetAna N 1 (O i j) B := by
      intro r hr; rw [s1JetCoeff_ofCoeffs N r hr]
      split_ifs
      · exact s1ZIsAnalytic_zero hO.1 hO.2.1 1
      · have hsk := s1SkewLift_eq_zero_and_neg hO.1 hO.2.1 (hHlog i j r).1 (hHlog i j r).2
        refine ⟨fun d hd q _ => by unfold f1OfDrop; rw [ite_eq_right (fun h => by omega)],
          hsk.1.1, hsk.1.2.1, fun k => ?_, fun K hK hKO => ?_⟩
        · have heq : f1Piece (f1ToDrop 1 (f1OfDrop 1 (f1SkewLift (Hlog i j r)))) k =
              f1Piece (f1SkewLift (Hlog i j r)) k := by
            ext q; unfold f1Piece f1ToDrop f1OfDrop
            have hle : (1 : ℤ) - (k : ℤ) ≤ 1 := by omega
            have hsub : (1 - (1 - (k : ℤ))).toNat = k := by omega
            rw [ite_eq_left (hle), hsub]
          rw [heq]; exact hsk.1.2.2.1 k
        · obtain ⟨M, A, hM, hA, hb⟩ := hsk.1.2.2.2 K hK hKO
          refine ⟨M, A, hM, hA, fun k q hq => ?_⟩
          have heq : f1ToDrop 1 (f1OfDrop 1 (f1SkewLift (Hlog i j r))) k q.1 q.2 =
              f1SkewLift (Hlog i j r) k q.1 q.2 := by
            unfold f1ToDrop f1OfDrop
            have hle : (1 : ℤ) - (k : ℤ) ≤ 1 := by omega
            have hsub : (1 - (1 - (k : ℤ))).toNat = k := by omega
            rw [ite_eq_left (hle), hsub]
          rw [heq]; exact hb k q hq
    have hid : f1JetInIdeal N (O i j) B := by
      intro d q _; rw [s1JetCoeff_ofCoeffs N 0 (Nat.zero_le N)]; simp [f1ZZero]
    have hskew : f1JetEqOn N (O i j) (f1JetAdjoint N 1 B) (f1JetNeg N B) := by
      rw [s1JetEqOn_iff_coeff]; intro r hr d q hq
      rw [s1JetCoeff_adjoint N r hr, s1JetCoeff_neg, s1JetCoeff_ofCoeffs N r hr]
      split_ifs
      · have h0 : f1ZAdjoint 1 f1ZZero d q.1 q.2 = 0 := by
          unfold f1ZAdjoint f1OfDrop f1ToDrop f1DropAdjoint f1ZZero
          split_ifs with h1
          · refine Finset.sum_eq_zero fun k _ => ?_
            unfold f1MultiSum
            refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
            have hzero : ∀ α : Fin 3 → ℕ, f1IterP α (f1IterY α (f1NegMom (fun _ => (0 : ℂ)))) (q.1, q.2) = 0 := by
              intro α
              have hnm : f1NegMom (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := rfl
              have h1' : f1IterY α (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by
                ext x; rw [s1IterY_const]; split_ifs <;> rfl
              rw [hnm, h1', s1IterP_const]; split_ifs <;> rfl
            have hpi : f1Piece (fun (_ : ℕ) (_ _ : F1Coord) => (0 : ℂ)) k = fun _ => 0 := rfl
            dsimp only; rw [hpi, hzero]; ring
          · rfl
        rw [h0]; simp [f1ZSmul, f1ZZero]
      · have hsk := s1SkewLift_eq_zero_and_neg hO.1 hO.2.1 (hHlog i j r).1 (hHlog i j r).2
        change (if d ≤ 1 then f1DropAdjoint (f1ToDrop 1 (f1OfDrop 1 (f1SkewLift (Hlog i j r)))) (1 - d).toNat q.1 q.2 else 0) =
            (-1 : ℂ) * (if d ≤ 1 then f1SkewLift (Hlog i j r) (1 - d).toNat q.1 q.2 else 0)
        split_ifs with hd
        · have heq : f1ToDrop 1 (f1OfDrop 1 (f1SkewLift (Hlog i j r))) = f1SkewLift (Hlog i j r) := by
            ext k y p; unfold f1ToDrop f1OfDrop
            have hle : (1 : ℤ) - (k : ℤ) ≤ 1 := by omega
            have hsub : (1 - (1 - (k : ℤ))).toNat = k := by omega
            rw [ite_eq_left hle, hsub]
          rw [heq, hsk.2.2 _ q hq]; ring
        · ring
    have hprin : ∀ q ∈ O i j, f1JetPrincipal N 1 B q =
        ∑ r ∈ Finset.range (N + 1),
          (if r = 0 then (0 : ℂ) else Hlog i j r q) • (Amplitude.parameter N) ^ r := by
      intro q hq; unfold f1JetPrincipal B f1JetOfCoeffs
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      by_cases hr0 : r = 0
      · subst hr0; simp [f1ZZero]
      · simp only [ite_eq_right hr0]
        unfold f1OfDrop
        simp only [le_refl, ite_true, sub_self, Int.toNat_zero]
        exact (s1SkewLift_eq_zero_and_neg hO.1 hO.2.1 (hHlog i j r).1 (hHlog i j r).2).2.1 q hq
    exact ⟨hana, hid, hskew, hprin⟩
  constructor
  · -- Part 1: Coherent finite-amplitude descent, unitarity, inverse orientation
    intro N
    let H_N : ι → ι → F1PhasePt → Amplitude.JetAlgebra N := fun u v q =>
      ∑ r ∈ Finset.range (N + 1),
        (if r = 0 then (0 : ℂ) else Hlog u v r q) • (Amplitude.parameter N) ^ r
    let B_N : ι → ι → F1JetSym N := fun u v =>
      f1JetOfCoeffs N fun r =>
        if r = 0 then f1ZZero else f1OfDrop 1 (f1SkewLift (Hlog u v r))
    let U_N : ι → ι → F1JetSym N := fun u v => f1JetExp N (B_N u v)
    let φ_N : ι → ι → ℤ → F1JetSym N → F1JetSym N := fun u v =>
      f1FiniteOverlapMap N (φ0 u v) (B_N u v)
    let C_N : ι → ι → ι → F1JetSym N := fun u v w =>
      f1FiniteTripleUnit N (φ0 u v) (B_N u v) (B_N v w) (B_N u w)
    let E_N : ι → ι → (F1PhasePt → Amplitude.JetAlgebra N) → (F1PhasePt → Amplitude.JetAlgebra N) :=
      fun u v => f1FiniteClassicalAction N (E0 u v) (H_N u v)
    have hU_ana : ∀ i j, s1JetAna N N (O i j) (U_N i j) := fun i j =>
      s1JetExp_ana N (hO_oc i j).1 (hO_oc i j).2.1 (hB_props N i j).1 (hB_props N i j).2.1
    have hUn_ana : ∀ i j, s1JetAna N N (O i j) (f1JetExp N (f1JetNeg N (B_N i j))) := fun i j =>
      s1JetExp_ana N (hO_oc i j).1 (hO_oc i j).2.1 (s1JetAna_neg (hB_props N i j).1)
        (fun d q hq => by rw [s1JetCoeff_neg]; change (-1 : ℂ) * f1JetCoeff N 0 (B_N i j) d q.1 q.2 = 0; rw [(hB_props N i j).2.1 d q hq]; ring)
    have hU_adj : ∀ i j, f1JetEqOn N (O i j) (f1JetAdjoint N N (U_N i j))
        (f1JetExp N (f1JetNeg N (B_N i j))) := fun i j =>
      s1JetExp_adjoint N (hO_oc i j).1 (hO_oc i j).2.1 (hB_props N i j).1
        (hB_props N i j).2.1 (hB_props N i j).2.2.1
    have hUn_adj : ∀ i j, f1JetEqOn N (O i j)
        (f1JetAdjoint N N (f1JetExp N (f1JetNeg N (B_N i j)))) (U_N i j) := by
      intro i j
      have hneg_skew : f1JetEqOn N (O i j) (f1JetAdjoint N 1 (f1JetNeg N (B_N i j)))
          (f1JetNeg N (f1JetNeg N (B_N i j))) := by
        rw [s1JetEqOn_iff_coeff]; intro r hr d q hq
        rw [s1JetCoeff_adjoint N r hr, s1JetCoeff_neg, s1JetCoeff_neg, s1JetCoeff_neg]
        have h1 := s1ZAdjoint_smul 1 (hO_oc i j).1 (hO_oc i j).2.1 (-1)
          (fun k => (((hB_props N i j).1 r hr).2.2.2.1 k).1) d q hq
        have h2 := (s1JetEqOn_iff_coeff N).mp (hB_props N i j).2.2.1 r hr d q hq
        rw [s1JetCoeff_adjoint N r hr, s1JetCoeff_neg] at h2
        rw [h1]; change (-1 : ℂ) * f1ZAdjoint 1 (f1JetCoeff N r (B_N i j)) d q.1 q.2 =
          (-1 : ℂ) * f1ZSmul (-1) (f1JetCoeff N r (B_N i j)) d q.1 q.2
        rw [h2]
      have h := s1JetExp_adjoint N (hO_oc i j).1 (hO_oc i j).2.1 (s1JetAna_neg (hB_props N i j).1)
        (fun d q hq => by rw [s1JetCoeff_neg]; change (-1 : ℂ) * f1JetCoeff N 0 (B_N i j) d q.1 q.2 = 0; rw [(hB_props N i j).2.1 d q hq]; ring) hneg_skew
      have hnn : f1JetNeg N (f1JetNeg N (B_N i j)) = B_N i j := by
        ext d y p; unfold f1JetNeg; exact neg_neg _
      rwa [hnn] at h
    have hU_unit : ∀ i j, f1JetIsUnitary N N (O i j) (U_N i j) := by
      intro i j
      refine ⟨?_, ?_⟩
      · intro d q hq
        rw [s1JetProd_congr N (hO_oc i j).1 N N (hU_adj i j) (fun _ _ _ => rfl) d q hq]
        exact s1JetExp_inv_left N (hO_oc i j).1 (hO_oc i j).2.1 (hB_props N i j).1 (hB_props N i j).2.1 d q hq
      · intro d q hq
        rw [s1JetProd_congr N (hO_oc i j).1 N N (fun _ _ _ => rfl) (hU_adj i j) d q hq]
        exact s1JetExp_inv_right N (hO_oc i j).1 (hO_oc i j).2.1 (hB_props N i j).1 (hB_props N i j).2.1 d q hq
    -- Overlap map φ_N properties on any target domain W ⊆ O i j where φ0_ij is local op map from D_src
    have hφ_ana : ∀ i j m P, s1JetAna N m (U j) P → s1JetAna N m (O i j) (φ_N i j m P) := by
      intro i j m P hP
      have hQ : s1JetAna N m (O i j) (f1JetExtend N (φ0 i j) P) :=
        s1JetExtend_ana N m (hφ_U i j) hP
      have hexp := s1JetAd_eq_expAd N m (hO_oc i j).1 (hO_oc i j).2.1
        (hB_props N i j).1 (hB_props N i j).2.1 hQ
      exact s1JetAna_congr
        (s1JetAna_finset_sum (Finset.range (N + 1)) N m (hO_oc i j).1 (hO_oc i j).2.1 _ fun k _ =>
          s1JetAna_smul _ (s1JetAdStep_iter_ana N m (hO_oc i j).1 (hO_oc i j).2.1
            (hB_props N i j).1 (hB_props N i j).2.1 hQ k).1)
        (fun d q hq => (hexp d q hq).symm)
    -- Show C_N i j k is analytic of order 0, normalized unit, and unitary on O3 i j k!
    have hC_props : ∀ i j k, s1JetAna N 0 (O3 i j k) (C_N i j k) ∧
        f1JetIsNormalizedUnit N (O3 i j k) (C_N i j k) ∧
        f1JetIsUnitary N 0 (O3 i j k) (C_N i j k) ∧
        f1JetEqOn N (O3 i j k) (f1JetAdjoint N 0 (C_N i j k))
          (f1JetProd N N (2 * N) (U_N i k)
            (f1JetProd N N N (f1JetExtend N (φ0 i j) (f1JetExp N (f1JetNeg N (B_N j k))))
              (f1JetExp N (f1JetNeg N (B_N i j))))) := by
      intro i j k
      have h3 := hO3_oc i j k
      let B1 : F1JetSym N := B_N i j
      let B2 : F1JetSym N := f1JetExtend N (φ0 i j) (B_N j k)
      let B3 : F1JetSym N := f1JetNeg N (B_N i k)
      have hB1a : s1JetAna N 1 (O3 i j k) B1 := hJetAna_sub h3.2.2.1 h3.1 h3.2.1 (hB_props N i j).1
      have hB1id : f1JetInIdeal N (O3 i j k) B1 := fun d q hq => (hB_props N i j).2.1 d q (h3.2.2.1 hq)
      have hB2a : s1JetAna N 1 (O3 i j k) B2 := s1JetExtend_ana N 1 (hφ_O i j k) (hB_props N j k).1
      have hB2id : f1JetInIdeal N (O3 i j k) B2 := s1JetExtend_ideal N (hφ_O i j k) (hB_props N j k).2.1
      have hB3a : s1JetAna N 1 (O3 i j k) B3 :=
        s1JetAna_neg (hJetAna_sub h3.2.2.2 h3.1 h3.2.1 (hB_props N i k).1)
      have hB3id : f1JetInIdeal N (O3 i j k) B3 := fun d q hq => by
        rw [s1JetCoeff_neg]; change (-1 : ℂ) * f1JetCoeff N 0 (B_N i k) d q.1 q.2 = 0
        rw [(hB_props N i k).2.1 d q (h3.2.2.2 hq)]; ring
      have hB1sk : f1JetEqOn N (O3 i j k) (f1JetAdjoint N 1 B1) (f1JetNeg N B1) :=
        fun d q hq => (hB_props N i j).2.2.1 d q (h3.2.2.1 hq)
      have hB2sk : f1JetEqOn N (O3 i j k) (f1JetAdjoint N 1 B2) (f1JetNeg N B2) := fun d q hq =>
        ((s1JetExtend_adjoint N (hφ_O i j k) (hB_props N j k).1 d q hq).symm.trans
          (s1JetExtend_congr N (hφ_O i j k) (hB_props N j k).2.2.1 d q hq)).trans
          (s1JetExtend_neg N (hφ_O i j k) (B_N j k) d q hq)
      have hB3sk : f1JetEqOn N (O3 i j k) (f1JetAdjoint N 1 B3) (f1JetNeg N B3) := by
        rw [s1JetEqOn_iff_coeff]; intro r hr d q hq
        rw [s1JetCoeff_adjoint N r hr, s1JetCoeff_neg, s1JetCoeff_neg, s1JetCoeff_neg]
        have h1 := s1ZAdjoint_smul 1 h3.1 h3.2.1 (-1)
          (fun l => (((hJetAna_sub h3.2.2.2 h3.1 h3.2.1 (hB_props N i k).1) r hr).2.2.2.1 l).1) d q hq
        have h2 := (s1JetEqOn_iff_coeff N).mp (hB_props N i k).2.2.1 r hr d q (h3.2.2.2 hq)
        rw [s1JetCoeff_adjoint N r hr, s1JetCoeff_neg] at h2
        rw [h1]; change (-1 : ℂ) * f1ZAdjoint 1 (f1JetCoeff N r (B_N i k)) d q.1 q.2 =
          (-1 : ℂ) * f1ZSmul (-1) (f1JetCoeff N r (B_N i k)) d q.1 q.2
        rw [h2]
      -- C_N i j k = (exp B1 * exp B2) * exp B3 on O3 i j k
      have hExpB2 : f1JetEqOn N (O3 i j k) (f1JetExtend N (φ0 i j) (U_N j k)) (f1JetExp N B2) :=
        s1JetExtend_exp N (hO_oc j k).1 (hO_oc j k).2.1 h3.1 (hφ_O i j k)
          (hB_props N j k).1 (hB_props N j k).2.1
      have hC_eq_exp3 : f1JetEqOn N (O3 i j k) (C_N i j k)
          (f1JetProd N (2 * N) N (f1JetProd N N N (f1JetExp N B1) (f1JetExp N B2)) (f1JetExp N B3)) := by
        intro d q hq
        unfold C_N f1FiniteTripleUnit
        exact s1JetProd_congr N h3.1 (2 * N) N
          (s1JetProd_congr N h3.1 N N (fun _ _ _ => rfl) hExpB2) (fun _ _ _ => rfl) d q hq
      -- Apply BCH twice: exp W12 = exp B1 * exp B2, exp R = exp W12 * exp B3 = C_N i j k
      obtain ⟨W12, hW12a, hW12id, hW12eq⟩ := s1JetBCH_exists N h3.1 h3.2.1 hB1a hB1id hB2a hB2id
      obtain ⟨R, hRa, hRid, hReq⟩ := s1JetBCH_exists N h3.1 h3.2.1 hW12a hW12id hB3a hB3id
      have hC_eq_expR : f1JetEqOn N (O3 i j k) (C_N i j k) (f1JetExp N R) := by
        intro d q hq
        rw [hC_eq_exp3 d q hq]
        have h1 := s1JetProd_congr N h3.1 (2 * N) N (Q := f1JetExp N B3) (Q' := f1JetExp N B3)
          (fun x z hz => (hW12eq x z hz).symm) (fun _ _ _ => rfl) d q hq
        have h2 := s1JetProd_order_indep N h3.1 (by omega : (N : ℤ) ≤ 2 * N) (le_refl (N : ℤ))
          (s1JetExp_ana N h3.1 h3.2.1 hW12a hW12id) (s1JetExp_ana N h3.1 h3.2.1 hB3a hB3id) d q hq
        exact (h1.trans h2).trans (hReq d q hq).symm
      have hCa_N : s1JetAna N N (O3 i j k) (C_N i j k) :=
        s1JetAna_congr (s1JetExp_ana N h3.1 h3.2.1 hRa hRid) (fun d q hq => (hC_eq_expR d q hq).symm)
      -- Compute C^* = exp(-B3) * (exp(-B2) * exp(-B1))
      have hEB1 := s1JetExp_ana N h3.1 h3.2.1 hB1a hB1id
      have hEB2 := s1JetExp_ana N h3.1 h3.2.1 hB2a hB2id
      have hEB3 := s1JetExp_ana N h3.1 h3.2.1 hB3a hB3id
      have hEB1n := s1JetExp_ana N h3.1 h3.2.1 (s1JetAna_neg hB1a) (fun d q hq => by
        rw [s1JetCoeff_neg]; simp [f1ZSmul, hB1id d q hq])
      have hEB2n := s1JetExp_ana N h3.1 h3.2.1 (s1JetAna_neg hB2a) (fun d q hq => by
        rw [s1JetCoeff_neg]; simp [f1ZSmul, hB2id d q hq])
      have hEB3n := s1JetExp_ana N h3.1 h3.2.1 (s1JetAna_neg hB3a) (fun d q hq => by
        rw [s1JetCoeff_neg]; simp [f1ZSmul, hB3id d q hq])
      have hC_adj_3 : f1JetEqOn N (O3 i j k) (f1JetAdjoint N N (C_N i j k))
          (f1JetProd N N (2 * N) (f1JetExp N (f1JetNeg N B3))
            (f1JetProd N N N (f1JetExp N (f1JetNeg N B2)) (f1JetExp N (f1JetNeg N B1)))) := by
        have h2N : (N : ℤ) + (N : ℤ) = 2 * (N : ℤ) := by ring
        have hC_adj_3N : f1JetEqOn N (O3 i j k) (f1JetAdjoint N (2 * N + N) (C_N i j k))
            (f1JetAdjoint N N (C_N i j k)) := by
          rw [s1JetEqOn_iff_coeff]; intro r hr
          rw [s1JetCoeff_adjoint N r hr, s1JetCoeff_adjoint N r hr]
          exact s1ZAdjoint_order_indep h3.1 h3.2.1 (by omega : (N : ℤ) ≤ 2 * N + N) (hCa_N r hr).1
        intro d q hq
        rw [← hC_adj_3N d q hq]
        have hcon : f1JetEqOn N (O3 i j k) (f1JetAdjoint N (2 * N + N) (C_N i j k))
            (f1JetAdjoint N (2 * N + N) (f1JetProd N (2 * N) N
              (f1JetProd N N N (f1JetExp N B1) (f1JetExp N B2)) (f1JetExp N B3))) := by
          rw [s1JetEqOn_iff_coeff]; intro r hr
          rw [s1JetCoeff_adjoint N r hr, s1JetCoeff_adjoint N r hr]
          exact s1ZAdjoint_congr h3.1 h3.2.1 (2 * N + N) ((s1JetEqOn_iff_coeff N).mp hC_eq_exp3 r hr)
        rw [hcon d q hq]
        have h12a : s1JetAna N (2 * N) (O3 i j k) (f1JetProd N N N (f1JetExp N B1) (f1JetExp N B2)) := by
          have h := s1JetAna_prod h3.1 h3.2.1 hEB1 hEB2; rwa [h2N] at h
        rw [s1JetAdjoint_prod N h3.1 h3.2.1 h12a hEB3 d q hq]
        have h12adj : f1JetEqOn N (O3 i j k)
            (f1JetAdjoint N (2 * N) (f1JetProd N N N (f1JetExp N B1) (f1JetExp N B2)))
            (f1JetProd N N N (f1JetExp N (f1JetNeg N B2)) (f1JetExp N (f1JetNeg N B1))) := by
          intro x z hz
          rw [← h2N, s1JetAdjoint_prod N h3.1 h3.2.1 hEB1 hEB2 x z hz]
          exact s1JetProd_congr N h3.1 N N
            (s1JetExp_adjoint N h3.1 h3.2.1 hB2a hB2id hB2sk)
            (s1JetExp_adjoint N h3.1 h3.2.1 hB1a hB1id hB1sk) x z hz
        exact s1JetProd_congr N h3.1 N (2 * N)
          (s1JetExp_adjoint N h3.1 h3.2.1 hB3a hB3id hB3sk) h12adj d q hq
      -- Also C_N * C_N^* = 1 and C_N^* * C_N = 1 (at order N), so exp(R^*) = C_N^* = exp(-R)
      have hC_unit_N : f1JetEqOn N (O3 i j k)
          (f1JetProd N N N (f1JetAdjoint N N (C_N i j k)) (C_N i j k)) (f1JetOne N) ∧
          f1JetEqOn N (O3 i j k)
          (f1JetProd N N N (C_N i j k) (f1JetAdjoint N N (C_N i j k))) (f1JetOne N) := by
        have h2N : (N : ℤ) + (N : ℤ) = 2 * (N : ℤ) := by ring
        have h12a : s1JetAna N (2 * N) (O3 i j k) (f1JetProd N N N (f1JetExp N B1) (f1JetExp N B2)) := by
          have h := s1JetAna_prod h3.1 h3.2.1 hEB1 hEB2; rwa [h2N] at h
        have h21na : s1JetAna N (2 * N) (O3 i j k)
            (f1JetProd N N N (f1JetExp N (f1JetNeg N B2)) (f1JetExp N (f1JetNeg N B1))) := by
          have h := s1JetAna_prod h3.1 h3.2.1 hEB2n hEB1n; rwa [h2N] at h
        have hCstar_C : f1JetEqOn N (O3 i j k)
            (f1JetProd N N N (f1JetAdjoint N N (C_N i j k)) (C_N i j k)) (f1JetOne N) := by
          intro d q hq
          have hCa_adj : s1JetAna N N (O3 i j k) (f1JetAdjoint N N (C_N i j k)) :=
            s1JetAna_adjoint hCa_N
          rw [← s1JetProd_order_indep N h3.1 (by omega : (N : ℤ) ≤ N + 2 * N) (by omega : (N : ℤ) ≤ 2 * N + N)
            hCa_adj hCa_N d q hq,
            s1JetProd_congr N h3.1 (N + 2 * N) (2 * N + N) hC_adj_3 hC_eq_exp3 d q hq]
          rw [s1JetProd_assoc N h3.1 h3.2.1 hEB3n h21na (s1JetAna_prod h3.1 h3.2.1 h12a hEB3) d q hq]
          have hmid : f1JetEqOn N (O3 i j k)
              (f1JetProd N (2 * N) (2 * N + N)
                (f1JetProd N N N (f1JetExp N (f1JetNeg N B2)) (f1JetExp N (f1JetNeg N B1)))
                (f1JetProd N (2 * N) N (f1JetProd N N N (f1JetExp N B1) (f1JetExp N B2)) (f1JetExp N B3)))
              (f1JetExp N B3) := by
            intro x z hz
            rw [← s1JetProd_assoc N h3.1 h3.2.1 h21na h12a hEB3 x z hz]
            have hinv12 : f1JetEqOn N (O3 i j k)
                (f1JetProd N (2 * N) (2 * N)
                  (f1JetProd N N N (f1JetExp N (f1JetNeg N B2)) (f1JetExp N (f1JetNeg N B1)))
                  (f1JetProd N N N (f1JetExp N B1) (f1JetExp N B2))) (f1JetOne N) := by
              intro p1 p2 hp2
              rw [← h2N, s1JetProd_assoc N h3.1 h3.2.1 hEB2n hEB1n (s1JetAna_prod h3.1 h3.2.1 hEB1 hEB2) p1 p2 hp2]
              have hinner : f1JetEqOn N (O3 i j k)
                  (f1JetProd N N (N + N) (f1JetExp N (f1JetNeg N B1))
                    (f1JetProd N N N (f1JetExp N B1) (f1JetExp N B2))) (f1JetExp N B2) := by
                intro a1 a2 ha2
                rw [← s1JetProd_assoc N h3.1 h3.2.1 hEB1n hEB1 hEB2 a1 a2 ha2,
                  s1JetProd_congr N h3.1 (N + N) N (s1JetExp_inv_left N h3.1 h3.2.1 hB1a hB1id)
                    (fun _ _ _ => rfl) a1 a2 ha2,
                  s1JetProd_order_indep N h3.1 (by omega : (0 : ℤ) ≤ N + N) (le_refl (N : ℤ))
                    (s1JetAna_one N h3.1 h3.2.1) hEB2 a1 a2 ha2,
                  s1JetProd_one_left N h3.1 h3.2.1 N hEB2 a1 a2 ha2]
              rw [s1JetProd_congr N h3.1 N (N + (N + N)) (fun _ _ _ => rfl) hinner p1 p2 hp2,
                s1JetProd_order_indep N h3.1 (le_refl (N : ℤ)) (by omega : (N : ℤ) ≤ N + (N + N))
                  hEB2n hEB2 p1 p2 hp2]
              exact s1JetExp_inv_left N h3.1 h3.2.1 hB2a hB2id p1 p2 hp2
            rw [s1JetProd_congr N h3.1 (2 * N + 2 * N) N hinv12 (fun _ _ _ => rfl) x z hz,
              s1JetProd_order_indep N h3.1 (by omega : (0 : ℤ) ≤ 2 * N + 2 * N) (le_refl (N : ℤ))
                (s1JetAna_one N h3.1 h3.2.1) hEB3 x z hz,
              s1JetProd_one_left N h3.1 h3.2.1 N hEB3 x z hz]
          rw [s1JetProd_congr N h3.1 N (2 * N + (2 * N + N)) (fun _ _ _ => rfl) hmid d q hq,
            s1JetProd_order_indep N h3.1 (le_refl (N : ℤ)) (by omega : (N : ℤ) ≤ 2 * N + (2 * N + N))
              hEB3n hEB3 d q hq]
          exact s1JetExp_inv_left N h3.1 h3.2.1 hB3a hB3id d q hq
        have hC_Cstar : f1JetEqOn N (O3 i j k)
            (f1JetProd N N N (C_N i j k) (f1JetAdjoint N N (C_N i j k))) (f1JetOne N) := by
          intro d q hq
          have hCa_adj : s1JetAna N N (O3 i j k) (f1JetAdjoint N N (C_N i j k)) :=
            s1JetAna_adjoint hCa_N
          rw [← s1JetProd_order_indep N h3.1 (by omega : (N : ℤ) ≤ 2 * N + N) (by omega : (N : ℤ) ≤ N + 2 * N)
            hCa_N hCa_adj d q hq,
            s1JetProd_congr N h3.1 (2 * N + N) (N + 2 * N) hC_eq_exp3 hC_adj_3 d q hq]
          rw [s1JetProd_assoc N h3.1 h3.2.1 h12a hEB3 (s1JetAna_prod h3.1 h3.2.1 hEB3n h21na) d q hq]
          have hmid : f1JetEqOn N (O3 i j k)
              (f1JetProd N N (N + 2 * N) (f1JetExp N B3)
                (f1JetProd N N (2 * N) (f1JetExp N (f1JetNeg N B3))
                  (f1JetProd N N N (f1JetExp N (f1JetNeg N B2)) (f1JetExp N (f1JetNeg N B1)))))
              (f1JetProd N N N (f1JetExp N (f1JetNeg N B2)) (f1JetExp N (f1JetNeg N B1))) := by
            intro x z hz
            rw [← s1JetProd_assoc N h3.1 h3.2.1 hEB3 hEB3n h21na x z hz,
              s1JetProd_congr N h3.1 (N + N) (2 * N) (s1JetExp_inv_right N h3.1 h3.2.1 hB3a hB3id)
                (fun _ _ _ => rfl) x z hz,
              s1JetProd_order_indep N h3.1 (by omega : (0 : ℤ) ≤ N + N) (le_refl (2 * (N : ℤ)))
                (s1JetAna_one N h3.1 h3.2.1) h21na x z hz,
              s1JetProd_one_left N h3.1 h3.2.1 (2 * N) h21na x z hz]
          rw [s1JetProd_congr N h3.1 (2 * N) (N + (N + 2 * N)) (fun _ _ _ => rfl) hmid d q hq,
            s1JetProd_order_indep N h3.1 (le_refl (2 * (N : ℤ))) (by omega : (2 * (N : ℤ)) ≤ N + (N + 2 * N))
              h12a h21na d q hq]
          rw [← h2N, s1JetProd_assoc N h3.1 h3.2.1 hEB1 hEB2 (s1JetAna_prod h3.1 h3.2.1 hEB2n hEB1n) d q hq]
          have hinner : f1JetEqOn N (O3 i j k)
              (f1JetProd N N (N + N) (f1JetExp N B2)
                (f1JetProd N N N (f1JetExp N (f1JetNeg N B2)) (f1JetExp N (f1JetNeg N B1))))
              (f1JetExp N (f1JetNeg N B1)) := by
            intro x z hz
            rw [← s1JetProd_assoc N h3.1 h3.2.1 hEB2 hEB2n hEB1n x z hz,
              s1JetProd_congr N h3.1 (N + N) N (s1JetExp_inv_right N h3.1 h3.2.1 hB2a hB2id)
                (fun _ _ _ => rfl) x z hz,
              s1JetProd_order_indep N h3.1 (by omega : (0 : ℤ) ≤ N + N) (le_refl (N : ℤ))
                (s1JetAna_one N h3.1 h3.2.1) hEB1n x z hz,
              s1JetProd_one_left N h3.1 h3.2.1 N hEB1n x z hz]
          rw [s1JetProd_congr N h3.1 N (N + (N + N)) (fun _ _ _ => rfl) hinner d q hq,
            s1JetProd_order_indep N h3.1 (le_refl (N : ℤ)) (by omega : (N : ℤ) ≤ N + (N + N))
              hEB1 hEB1n d q hq]
          exact s1JetExp_inv_right N h3.1 h3.2.1 hB1a hB1id d q hq
        exact ⟨hCstar_C, hC_Cstar⟩
      -- Prove C^* = exp(-R), and also Ad(C)(y_a) = Ad(exp B1)(Ad(exp B2)(Ad(exp B3)(y_a)))!
      have hCstar_eq_expNegR : f1JetEqOn N (O3 i j k) (f1JetAdjoint N N (C_N i j k))
          (f1JetExp N (f1JetNeg N R)) := by
        have hER := s1JetExp_ana N h3.1 h3.2.1 hRa hRid
        have hERn := s1JetExp_ana N h3.1 h3.2.1 (s1JetAna_neg hRa) (fun d q hq => by
          rw [s1JetCoeff_neg]; simp [f1ZSmul, hRid d q hq])
        have hCa_adj := s1JetAna_adjoint hCa_N
        intro d q hq
        have h1 : f1JetProd N N 0 (f1JetAdjoint N N (C_N i j k)) (f1JetOne N) d q.1 q.2 =
            f1JetAdjoint N N (C_N i j k) d q.1 q.2 :=
          s1JetProd_one_right N h3.1 h3.2.1 N hCa_adj d q hq
        rw [← h1, ← s1JetProd_order_indep N h3.1 (le_refl (N : ℤ)) (by omega : (0 : ℤ) ≤ N + N)
          hCa_adj (s1JetAna_one N h3.1 h3.2.1) d q hq,
          s1JetProd_congr N h3.1 N (N + N) (fun _ _ _ => rfl)
            (fun x z hz => (s1JetExp_inv_right N h3.1 h3.2.1 hRa hRid x z hz).symm) d q hq,
          ← s1JetProd_assoc N h3.1 h3.2.1 hCa_adj hER hERn d q hq,
          s1JetProd_congr N h3.1 (N + N) N
            (s1JetProd_congr N h3.1 N N (fun _ _ _ => rfl) (fun x z hz => (hC_eq_expR x z hz).symm))
            (fun _ _ _ => rfl) d q hq,
          s1JetProd_congr N h3.1 (N + N) N hC_unit_N.1 (fun _ _ _ => rfl) d q hq,
          s1JetProd_order_indep N h3.1 (by omega : (0 : ℤ) ≤ N + N) (le_refl (N : ℤ))
            (s1JetAna_one N h3.1 h3.2.1) hERn d q hq,
          s1JetProd_one_left N h3.1 h3.2.1 N hERn d q hq]
      -- Now use Ad(exp R)(y_a) = Ad(exp B1)(Ad(exp B2)(Ad(exp B3)(y_a))) to get σ_1(R) = 0!
      have hR_ord0 : s1JetAna N 0 (O3 i j k) R := by
        -- First show f1JetPrincipal N 1 R fixes every y_a under f1JetClassicalExp!
        have hfix : ∀ (a : Fin 3), ∀ q ∈ O3 i j k,
            f1JetClassicalExp N (f1JetPrincipal N 1 R)
              (fun z => (z.1 a) • (1 : Amplitude.JetAlgebra N)) q =
              (q.1 a) • (1 : Amplitude.JetAlgebra N) := by
          intro a q hq
          let Ya : F1JetSym N := f1JetOfCoeffs N fun r =>
            if r = 0 then (fun d y _ => if d = 0 then y a else 0) else f1ZZero
          have hYa_ana : s1JetAna N 0 (O3 i j k) Ya := by
            intro r hr; rw [s1JetCoeff_ofCoeffs N r hr]
            split_ifs
            · refine ⟨fun d hd q _ => by dsimp only; rw [ite_eq_right (fun h => by omega)], h3.1, h3.2.1,
                fun n => ?_, fun K hK _ => ?_⟩
              · cases n with
                | zero =>
                  have heq : f1Piece (f1ToDrop 0 (fun d y _ => if d = 0 then y a else 0)) 0 =
                      fun z : F1PhasePt => z.1 a := by ext z; simp [f1Piece, f1ToDrop]
                  rw [heq]
                  refine ⟨fun z _ => ((ContinuousLinearMap.proj (R := ℂ) a).comp
                    (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt z,
                    fun z _ c _ => by simp⟩
                | succ n =>
                  have heq : f1Piece (f1ToDrop 0 (fun d y _ => if d = 0 then y a else 0)) (n + 1) =
                      fun _ => 0 := by ext z; unfold f1Piece f1ToDrop; exact ite_eq_right (by omega)
                  rw [heq]; exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
              · by_cases hKe : K.Nonempty
                · obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
                    (((continuous_apply a).comp continuous_fst).continuousOn)
                  refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun n z hz => ?_⟩
                  cases n with
                  | zero =>
                    have heq : f1ToDrop 0 (fun d y _ => if d = 0 then y a else 0) 0 z.1 z.2 = z.1 a := by
                      simp [f1ToDrop]
                    rw [heq]; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
                    exact le_trans (hM z hz) (le_max_left _ _)
                  | succ n =>
                    have heq : f1ToDrop 0 (fun d y _ => if d = 0 then y a else 0) (n + 1) z.1 z.2 = 0 := by
                      unfold f1ToDrop; exact ite_eq_right (by omega)
                    rw [heq, norm_zero]; positivity
                · refine ⟨0, 1, le_refl 0, zero_lt_one, fun _ z hz =>
                    False.elim (hKe ⟨z, hz⟩)⟩
            · exact s1ZIsAnalytic_zero h3.1 h3.2.1 0
          have hYa_prin : ∀ z, f1JetPrincipal N 0 Ya z = (z.1 a) • (1 : Amplitude.JetAlgebra N) := by
            intro z; unfold f1JetPrincipal Ya f1JetOfCoeffs
            rw [Finset.sum_eq_single 0]
            · simp
            · intro r _ hr0; simp [hr0, f1ZZero]
            · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) hnot
          have hAd_prin : ∀ (B P : F1JetSym N), s1JetAna N 1 (O3 i j k) B → f1JetInIdeal N (O3 i j k) B →
              s1JetAna N 0 (O3 i j k) P →
              s1JetAna N 0 (O3 i j k) (f1JetAd N N 0 (f1JetExp N B) (f1JetExp N (f1JetNeg N B)) P) ∧
              ∀ z ∈ O3 i j k,
                f1JetPrincipal N 0 (f1JetAd N N 0 (f1JetExp N B) (f1JetExp N (f1JetNeg N B)) P) z =
                  f1JetClassicalExp N (f1JetPrincipal N 1 B) (f1JetPrincipal N 0 P) z := by
            intro B P hBa hBid hPa
            have hexp := s1JetAd_eq_expAd N 0 h3.1 h3.2.1 hBa hBid hPa
            refine ⟨s1JetAna_congr (s1JetAna_finset_sum (Finset.range (N + 1)) N 0 h3.1 h3.2.1 _ fun l _ =>
                s1JetAna_smul _ (s1JetAdStep_iter_ana N 0 h3.1 h3.2.1 hBa hBid hPa l).1)
              (fun d' z hz => (hexp d' z hz).symm), fun z hz => ?_⟩
            unfold f1JetPrincipal f1JetClassicalExp
            rw [hexp 0 z hz]
            refine Finset.sum_congr rfl fun l _ => ?_
            congr 1
            exact (s1JetAdStep_iter_ana N 0 h3.1 h3.2.1 hBa hBid hPa l).2.2 z hz
          -- Compute Ad(exp R)(Ya) = Ad(exp B1)(Ad(exp B2)(Ad(exp B3)(Ya))) on O3 i j k!
          let P3 := f1JetAd N N 0 (f1JetExp N B3) (f1JetExp N (f1JetNeg N B3)) Ya
          let P2 := f1JetAd N N 0 (f1JetExp N B2) (f1JetExp N (f1JetNeg N B2)) P3
          let P1 := f1JetAd N N 0 (f1JetExp N B1) (f1JetExp N (f1JetNeg N B1)) P2
          have hP3 := hAd_prin B3 Ya hB3a hB3id hYa_ana
          have hP2 := hAd_prin B2 P3 hB2a hB2id hP3.1
          have hP1 := hAd_prin B1 P2 hB1a hB1id hP2.1
          have hAd_eq : f1JetEqOn N (O3 i j k)
              (f1JetAd N N 0 (f1JetExp N R) (f1JetExp N (f1JetNeg N R)) Ya) P1 := by
            -- Both equal C_N * Ya * C_N^* = (exp B1 * exp B2 * exp B3) * Ya * (exp(-B3) * exp(-B2) * exp(-B1))
            have hstep : ∀ (X1 X1i X2 X2i Q : F1JetSym N),
                s1JetAna N N (O3 i j k) X1 → s1JetAna N N (O3 i j k) X1i →
                s1JetAna N N (O3 i j k) X2 → s1JetAna N N (O3 i j k) X2i →
                s1JetAna N 0 (O3 i j k) Q →
                s1JetAna N 0 (O3 i j k) (f1JetAd N N 0 X2 X2i Q) →
                f1JetEqOn N (O3 i j k)
                  (f1JetAd N N 0 X1 X1i (f1JetAd N N 0 X2 X2i Q))
                  (f1JetAd N (2 * N) 0 (f1JetProd N N N X1 X2) (f1JetProd N N N X2i X1i) Q) := by
              intro X1 X1i X2 X2i Q hX1 hX1i hX2 hX2i hQ hAd2 d z hz
              have h2N : (N : ℤ) + (N : ℤ) = 2 * (N : ℤ) := by ring
              have hX2Q : s1JetAna N (N + 0) (O3 i j k) (f1JetProd N N 0 X2 Q) :=
                s1JetAna_prod h3.1 h3.2.1 hX2 hQ
              have hAd2_ord : s1JetAna N (N + 0 + N) (O3 i j k) (f1JetAd N N 0 X2 X2i Q) :=
                s1JetAna_prod h3.1 h3.2.1 hX2Q hX2i
              change f1JetProd N (N + 0) N (f1JetProd N N 0 X1 (f1JetAd N N 0 X2 X2i Q)) X1i d z.1 z.2 =
                f1JetProd N (2 * N + 0) (2 * N)
                  (f1JetProd N (2 * N) 0 (f1JetProd N N N X1 X2) Q) (f1JetProd N N N X2i X1i) d z.1 z.2
              have hL1 := s1JetProd_order_indep N h3.1 (le_refl (N : ℤ))
                (by omega : (0 : ℤ) ≤ N + 0 + N) hX1 hAd2
              have hL2 := s1JetProd_order_indep N h3.1 (by omega : (N + 0 : ℤ) ≤ N + (N + 0 + N))
                (le_refl (N : ℤ)) (s1JetAna_prod h3.1 h3.2.1 hX1 hAd2) hX1i
              rw [← hL2 d z hz,
                s1JetProd_congr N h3.1 (N + (N + 0 + N)) N (fun p1 p2 hp2 => (hL1 p1 p2 hp2).symm)
                  (fun _ _ _ => rfl) d z hz]
              change f1JetProd N (N + (N + 0 + N)) N
                (f1JetProd N N (N + 0 + N) X1 (f1JetProd N (N + 0) N (f1JetProd N N 0 X2 Q) X2i)) X1i d z.1 z.2 = _
              rw [s1JetProd_congr N h3.1 (N + (N + 0 + N)) N
                (fun p1 p2 hp2 => (s1JetProd_assoc N h3.1 h3.2.1 hX1 hX2Q hX2i p1 p2 hp2).symm)
                (fun _ _ _ => rfl) d z hz]
              have hord0 : (N : ℤ) + (N + 0 + N) = N + (N + 0) + N := by ring
              rw [hord0, s1JetProd_assoc N h3.1 h3.2.1 (s1JetAna_prod h3.1 h3.2.1 hX1 hX2Q) hX2i hX1i d z hz]
              have hinner := s1JetProd_assoc N h3.1 h3.2.1 hX1 hX2 hQ
              have hord1 : (N : ℤ) + (N + 0) = 2 * N + 0 := by ring
              have hord2 : (N : ℤ) + N = 2 * N := by ring
              rw [hord1, hord2]
              refine s1JetProd_congr N h3.1 (2 * N + 0) (2 * N) (fun p1 p2 hp2 => ?_)
                (fun _ _ _ => rfl) d z hz
              rw [← hinner p1 p2 hp2, hord2]
            have hP2_eq := hstep (f1JetExp N B2) (f1JetExp N (f1JetNeg N B2))
              (f1JetExp N B3) (f1JetExp N (f1JetNeg N B3)) Ya hEB2 hEB2n hEB3 hEB3n hYa_ana hP3.1
            have hP1_eq : f1JetEqOn N (O3 i j k) P1
                (f1JetAd N (2 * N + N) 0
                  (f1JetProd N (2 * N) N (f1JetProd N N N (f1JetExp N B1) (f1JetExp N B2)) (f1JetExp N B3))
                  (f1JetProd N N (2 * N) (f1JetExp N (f1JetNeg N B3))
                    (f1JetProd N N N (f1JetExp N (f1JetNeg N B2)) (f1JetExp N (f1JetNeg N B1)))) Ya) := by
              intro d z hz
              have h2N : (N : ℤ) + (N : ℤ) = 2 * (N : ℤ) := by ring
              have h23a : s1JetAna N (2 * N) (O3 i j k) (f1JetProd N N N (f1JetExp N B2) (f1JetExp N B3)) := by
                have h := s1JetAna_prod h3.1 h3.2.1 hEB2 hEB3; rwa [h2N] at h
              have h32na : s1JetAna N (2 * N) (O3 i j k)
                  (f1JetProd N N N (f1JetExp N (f1JetNeg N B3)) (f1JetExp N (f1JetNeg N B2))) := by
                have h := s1JetAna_prod h3.1 h3.2.1 hEB3n hEB2n; rwa [h2N] at h
              have hAd23 : s1JetAna N (2 * N + 0 + 2 * N) (O3 i j k)
                  (f1JetAd N (2 * N) 0 (f1JetProd N N N (f1JetExp N B2) (f1JetExp N B3))
                    (f1JetProd N N N (f1JetExp N (f1JetNeg N B3)) (f1JetExp N (f1JetNeg N B2))) Ya) :=
                s1JetAna_prod h3.1 h3.2.1 (s1JetAna_prod h3.1 h3.2.1 h23a hYa_ana) h32na
              change f1JetProd N (N + 0) N (f1JetProd N N 0 (f1JetExp N B1) P2) (f1JetExp N (f1JetNeg N B1)) d z.1 z.2 =
                f1JetProd N (2 * N + N + 0) (2 * N + N)
                  (f1JetProd N (2 * N + N) 0
                    (f1JetProd N (2 * N) N (f1JetProd N N N (f1JetExp N B1) (f1JetExp N B2)) (f1JetExp N B3)) Ya)
                  (f1JetProd N N (2 * N) (f1JetExp N (f1JetNeg N B3))
                    (f1JetProd N N N (f1JetExp N (f1JetNeg N B2)) (f1JetExp N (f1JetNeg N B1)))) d z.1 z.2
              have hL1 := s1JetProd_order_indep N h3.1 (le_refl (N : ℤ))
                (by omega : (0 : ℤ) ≤ 2 * N + 0 + 2 * N) hEB1 hP2.1
              have hL2 := s1JetProd_order_indep N h3.1 (by omega : (N + 0 : ℤ) ≤ N + (2 * N + 0 + 2 * N))
                (le_refl (N : ℤ)) (s1JetAna_prod h3.1 h3.2.1 hEB1 hP2.1) hEB1n
              rw [← hL2 d z hz,
                s1JetProd_congr N h3.1 (N + (2 * N + 0 + 2 * N)) N
                  (fun p1 p2 hp2 => (hL1 p1 p2 hp2).symm.trans
                    (s1JetProd_congr N h3.1 N (2 * N + 0 + 2 * N) (fun _ _ _ => rfl) hP2_eq p1 p2 hp2))
                  (fun _ _ _ => rfl) d z hz]
              change f1JetProd N (N + (2 * N + 0 + 2 * N)) N
                (f1JetProd N N (2 * N + 0 + 2 * N) (f1JetExp N B1)
                  (f1JetProd N (2 * N + 0) (2 * N)
                    (f1JetProd N (2 * N) 0 (f1JetProd N N N (f1JetExp N B2) (f1JetExp N B3)) Ya)
                    (f1JetProd N N N (f1JetExp N (f1JetNeg N B3)) (f1JetExp N (f1JetNeg N B2)))))
                (f1JetExp N (f1JetNeg N B1)) d z.1 z.2 = _
              rw [s1JetProd_congr N h3.1 (N + (2 * N + 0 + 2 * N)) N
                (fun p1 p2 hp2 => (s1JetProd_assoc N h3.1 h3.2.1 hEB1
                  (s1JetAna_prod h3.1 h3.2.1 h23a hYa_ana) h32na p1 p2 hp2).symm)
                (fun _ _ _ => rfl) d z hz]
              have hord0 : (N : ℤ) + (2 * N + 0 + 2 * N) = N + (2 * N + 0) + 2 * N := by ring
              rw [hord0, s1JetProd_assoc N h3.1 h3.2.1
                (s1JetAna_prod h3.1 h3.2.1 hEB1 (s1JetAna_prod h3.1 h3.2.1 h23a hYa_ana))
                h32na hEB1n d z hz]
              have hL_ass : f1JetEqOn N (O3 i j k)
                  (f1JetProd N N (2 * N + 0) (f1JetExp N B1)
                    (f1JetProd N (2 * N) 0 (f1JetProd N N N (f1JetExp N B2) (f1JetExp N B3)) Ya))
                  (f1JetProd N (2 * N + N) 0
                    (f1JetProd N (2 * N) N (f1JetProd N N N (f1JetExp N B1) (f1JetExp N B2)) (f1JetExp N B3)) Ya) := by
                intro p1 p2 hp2
                rw [← s1JetProd_assoc N h3.1 h3.2.1 hEB1 h23a hYa_ana p1 p2 hp2]
                have hord : (N : ℤ) + 2 * N = 2 * N + N := by ring
                rw [hord]
                refine s1JetProd_congr N h3.1 (2 * N + N) 0 (fun a1 a2 ha2 => ?_) (fun _ _ _ => rfl) p1 p2 hp2
                rw [← h2N, ← s1JetProd_assoc N h3.1 h3.2.1 hEB1 hEB2 hEB3 a1 a2 ha2]
              have hR_ass : f1JetEqOn N (O3 i j k)
                  (f1JetProd N (2 * N) N
                    (f1JetProd N N N (f1JetExp N (f1JetNeg N B3)) (f1JetExp N (f1JetNeg N B2)))
                    (f1JetExp N (f1JetNeg N B1)))
                  (f1JetProd N N (2 * N) (f1JetExp N (f1JetNeg N B3))
                    (f1JetProd N N N (f1JetExp N (f1JetNeg N B2)) (f1JetExp N (f1JetNeg N B1)))) := by
                intro p1 p2 hp2
                rw [← h2N, s1JetProd_assoc N h3.1 h3.2.1 hEB3n hEB2n hEB1n p1 p2 hp2]
              have hordA : (N : ℤ) + (2 * N + 0) = 2 * N + N + 0 := by ring
              rw [hordA]
              refine s1JetProd_congr N h3.1 (2 * N + N + 0) (2 * N + N)
                hL_ass
                hR_ass d z hz
            intro d z hz
            rw [hP1_eq d z hz]
            unfold f1JetAd
            have hER := s1JetExp_ana N h3.1 h3.2.1 hRa hRid
            have hERn := s1JetExp_ana N h3.1 h3.2.1 (s1JetAna_neg hRa) (fun p1 p2 hp2 => by
              rw [s1JetCoeff_neg]; simp [f1ZSmul, hRid p1 p2 hp2])
            have h1 := s1JetProd_order_indep N h3.1 (by omega : (N : ℤ) ≤ 2 * N + N) (le_refl 0)
              hER hYa_ana
            have h2 := s1JetProd_order_indep N h3.1 (by omega : (N + 0 : ℤ) ≤ 2 * N + N + 0)
              (by omega : (N : ℤ) ≤ 2 * N + N) (s1JetAna_prod h3.1 h3.2.1 hER hYa_ana) hERn d z hz
            rw [← h2]
            refine s1JetProd_congr N h3.1 (2 * N + N + 0) (2 * N + N)
              (fun p1 p2 hp2 => (h1 p1 p2 hp2).symm.trans
                (s1JetProd_congr N h3.1 (2 * N + N) 0
                  (fun a1 a2 ha2 => (hC_eq_expR a1 a2 ha2).symm.trans (hC_eq_exp3 a1 a2 ha2))
                  (fun _ _ _ => rfl) p1 p2 hp2))
              (fun p1 p2 hp2 => (hCstar_eq_expNegR p1 p2 hp2).symm.trans (hC_adj_3 p1 p2 hp2)) d z hz
          -- Compare principal symbols of LHS and RHS at q:
          have hP_lhs := (hAd_prin R Ya hRa hRid hYa_ana).2 q hq
          have hEq0 : f1JetPrincipal N 0 (f1JetAd N N 0 (f1JetExp N R) (f1JetExp N (f1JetNeg N R)) Ya) q =
              f1JetPrincipal N 0 P1 q := hAd_eq 0 q hq
          rw [hP_lhs, hP1.2 q hq] at hEq0
          -- Now simplify the principal symbols of B1, B2, B3 and Ya on O3 i j k!
          have hB1p : Set.EqOn (f1JetPrincipal N 1 B1) (H_N i j) (O3 i j k) :=
            fun z hz => (hB_props N i j).2.2.2 z (h3.2.2.1 hz)
          have hB2p : Set.EqOn (f1JetPrincipal N 1 B2) (f1JetExtendScalar N (E0 i j) (H_N j k)) (O3 i j k) := by
            intro z hz
            rw [s1JetExtend_principal N 1 (hφ_O i j k) (hB_props N j k).1 hz]
            unfold f1JetExtendScalar
            refine Finset.sum_congr rfl fun r hr => ?_
            have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            congr 1
            have hEq_jk : Set.EqOn (fun w => (coefficientPolynomial N (f1JetPrincipal N 1 (B_N j k) w)).coeff r)
                (fun w => (coefficientPolynomial N (H_N j k w)).coeff r) (O j k) :=
              fun w hw => congrArg (fun v => (coefficientPolynomial N v).coeff r) ((hB_props N j k).2.2.2 w hw)
            let P1 : F1ZSym := f1JetCoeff N r (B_N j k)
            let P2 : F1ZSym := fun d y p =>
              if d = 1 then (coefficientPolynomial N (H_N j k (y, p))).coeff r else P1 d y p
            have hP1P2 : f1ZEqOn (O j k) P1 P2 := by
              intro d w hw; unfold P2
              split_ifs with hd
              · subst hd; exact hEq_jk hw
              · rfl
            have hP1a : f1ZIsAnalytic 1 (O j k) P1 := (hB_props N j k).1 r hrN
            have hP2a : f1ZIsAnalytic 1 (O j k) P2 := s1ZIsAnalytic_congr hP1a hP1P2
            have h1 := ((hφ_O i j k).2.2.2.2.1 1 P1 hP1a).2 z hz
            have h2 := ((hφ_O i j k).2.2.2.2.1 1 P2 hP2a).2 z hz
            have h3' := (hφ_O i j k).1 P1 P2 hP1P2 1 z hz
            have hp2 : f1Principal 1 P2 = fun w => (coefficientPolynomial N (H_N j k w)).coeff r := by
              ext w; unfold f1Principal P2; simp
            change E0 i j (f1Principal 1 P1) z = E0 i j (fun w => (coefficientPolynomial N (H_N j k w)).coeff r) z
            rw [← hp2, ← h1, ← h2]
            exact h3'
          have hB3p : Set.EqOn (f1JetPrincipal N 1 B3) (fun w => -H_N i k w) (O3 i j k) := by
            intro z hz
            change -(f1JetPrincipal N 1 (B_N i k) z) = -(H_N i k z)
            rw [(hB_props N i k).2.2.2 z (h3.2.2.2 hz)]
          -- Helper: f1JetClassicalExp N respects Set.EqOn on open set O3 i j k!
          have hCl_congr : ∀ {H1 H2 f1 f2 : F1PhasePt → Amplitude.JetAlgebra N},
              Set.EqOn H1 H2 (O3 i j k) → Set.EqOn f1 f2 (O3 i j k) →
              Set.EqOn (f1JetClassicalExp N H1 f1) (f1JetClassicalExp N H2 f2) (O3 i j k) := by
            intro H1 H2 f1 f2 hHeq hfeq
            have hstep : ∀ l : ℕ, Set.EqOn ((f1JetPoissonStep N H1)^[l] f1)
                ((f1JetPoissonStep N H2)^[l] f2) (O3 i j k) := by
              intro l; induction l with
              | zero => exact hfeq
              | succ l ihl =>
                intro z hz
                rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                  s1JetPoissonStep_def, s1JetPoissonStep_def]
                refine Finset.sum_congr rfl fun s _ => ?_
                congr 1
                refine Finset.sum_congr rfl fun u _ => ?_
                unfold f1Poisson
                refine Finset.sum_congr rfl fun idx _ => ?_
                have hHu : Set.EqOn (fun w => (coefficientPolynomial N (H1 w)).coeff u)
                    (fun w => (coefficientPolynomial N (H2 w)).coeff u) (O3 i j k) :=
                  fun w hw => congrArg (fun v => (coefficientPolynomial N v).coeff u) (hHeq hw)
                have hfu : Set.EqOn (fun w => (coefficientPolynomial N ((f1JetPoissonStep N H1)^[l] f1 w)).coeff (s - u))
                    (fun w => (coefficientPolynomial N ((f1JetPoissonStep N H2)^[l] f2 w)).coeff (s - u)) (O3 i j k) :=
                  fun w hw => congrArg (fun v => (coefficientPolynomial N v).coeff (s - u)) (ihl hw)
                simp only [s1DY_eq_fun, s1DP_eq_fun]
                rw [s1DirD_congr (s1DirP idx) h3.1 hHu hz, s1DirD_congr (s1DirY idx) h3.1 hfu hz,
                  s1DirD_congr (s1DirY idx) h3.1 hHu hz, s1DirD_congr (s1DirP idx) h3.1 hfu hz]
            intro z hz; unfold f1JetClassicalExp
            refine Finset.sum_congr rfl fun l _ => by rw [hstep l hz]
          have hP3p : Set.EqOn (f1JetPrincipal N 0 P3)
              (f1JetClassicalExp N (fun w => -H_N i k w) (fun z => (z.1 a) • (1 : Amplitude.JetAlgebra N))) (O3 i j k) :=
            fun z hz => (hP3.2 z hz).trans (hCl_congr hB3p (fun w _ => hYa_prin w) hz)
          have hP2p : Set.EqOn (f1JetPrincipal N 0 P2)
              (f1JetClassicalExp N (f1JetExtendScalar N (E0 i j) (H_N j k))
                (f1JetClassicalExp N (fun w => -H_N i k w) (fun z => (z.1 a) • (1 : Amplitude.JetAlgebra N)))) (O3 i j k) :=
            fun z hz => (hP2.2 z hz).trans (hCl_congr hB2p hP3p hz)
          have hP1p := hCl_congr hB1p hP2p hq
          have hLHS_con := hCl_congr (H1 := f1JetPrincipal N 1 R) (H2 := f1JetPrincipal N 1 R) (fun _ _ => rfl) (fun w _ => hYa_prin w) hq
          rw [hLHS_con] at hEq0
          exact (hEq0.trans hP1p).trans (hCocycle N i j k a q hq)
        have hRprin0 := s1JetClassicalExp_eq_ya_zero N h3.1 h3.2.1
          (fun r hr => by
            have h := (hRa r hr).2.2.2.1 0
            have heq : f1Piece (f1ToDrop 1 (f1JetCoeff N r R)) 0 =
                fun z => (coefficientPolynomial N (f1JetPrincipal N 1 R z)).coeff r := by
              ext z; simp [f1Piece, f1ToDrop, f1JetCoeff, f1JetPrincipal]
            rwa [heq] at h)
          (fun q hq => hRid 1 q hq) hfix
        intro r hr
        have hRr := hRa r hr
        refine ⟨fun d hd q hq => ?_, hRr.2.1, hRr.2.2.1, fun l => ?_, fun K hK hKO => ?_⟩
        · by_cases hd1 : d = 1
          · subst hd1; exact hRprin0 r hr q hq
          · exact hRr.1 d (by omega) q hq
        · have heq : f1Piece (f1ToDrop 0 (f1JetCoeff N r R)) l =
              f1Piece (f1ToDrop 1 (f1JetCoeff N r R)) (l + 1) := by
            ext z; unfold f1Piece f1ToDrop
            have hsub : (0 : ℤ) - (l : ℤ) = 1 - ((l + 1 : ℕ) : ℤ) := by push_cast; ring
            rw [hsub]
          rw [heq]
          have h := hRr.2.2.2.1 (l + 1)
          have hdeg : (1 : ℤ) - ((l + 1 : ℕ) : ℤ) = 0 - (l : ℤ) := by push_cast; ring
          rwa [hdeg] at h
        · obtain ⟨M, A, hM, hA, hb⟩ := hRr.2.2.2.2 K hK hKO
          refine ⟨M * A, 2 * A, by positivity, by positivity, fun l q hq => ?_⟩
          have heq : f1ToDrop 0 (f1JetCoeff N r R) l q.1 q.2 =
              f1ToDrop 1 (f1JetCoeff N r R) (l + 1) q.1 q.2 := by
            unfold f1ToDrop
            have hsub : (0 : ℤ) - (l : ℤ) = 1 - ((l + 1 : ℕ) : ℤ) := by push_cast; ring
            rw [hsub]
          rw [heq]
          have h1 := hb (l + 1) q hq
          have hfact : ((l + 1).factorial : ℝ) ≤ (2 : ℝ) ^ l * (l.factorial : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
            have hle : ∀ t : ℕ, ((t + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ t := fun t => by
              induction t with
              | zero => norm_num
              | succ m ihm =>
                rw [pow_succ]
                have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
                push_cast at ihm ⊢; linarith
            exact mul_le_mul_of_nonneg_right (hle l) (Nat.cast_nonneg _)
          calc
            ‖f1ToDrop 1 (f1JetCoeff N r R) (l + 1) q.1 q.2‖
                ≤ M * A ^ (l + 1) * ((l + 1).factorial : ℝ) := h1
            _ ≤ M * A ^ (l + 1) * ((2 : ℝ) ^ l * (l.factorial : ℝ)) :=
                mul_le_mul_of_nonneg_left hfact (by positivity)
            _ = (M * A) * (2 * A) ^ l * (l.factorial : ℝ) := by rw [pow_succ', mul_pow]; ring
      -- Next: exp(R^*) = (exp R)^* = C^* = exp(-R), so R^* = -R by s1JetExp_inj!
      have hR_skew : f1JetEqOn N (O3 i j k) (f1JetAdjoint N 0 R) (f1JetNeg N R) := by
        have hRadj_ana : s1JetAna N 1 (O3 i j k) (f1JetAdjoint N 0 R) :=
          s1JetAna_of_le (by omega : (0 : ℤ) ≤ 1) (s1JetAna_adjoint hR_ord0)
        have hRadj_id : f1JetInIdeal N (O3 i j k) (f1JetAdjoint N 0 R) := by
          intro d q hq
          rw [s1JetCoeff_adjoint N 0 (Nat.zero_le N)]
          have hz : f1ZEqOn (O3 i j k) (f1JetCoeff N 0 R) f1ZZero := fun x z hz => hRid x z hz
          rw [s1ZAdjoint_congr h3.1 h3.2.1 0 hz d q hq]
          have h0 := s1ZAdjoint_smul 0 h3.1 h3.2.1 0 (P := f1ZZero)
            (fun l => ((s1ZIsAnalytic_zero h3.1 h3.2.1 0).2.2.2.1 l).1) d q hq
          have hsm : f1ZSmul 0 f1ZZero = f1ZZero := by ext p1 p2 p3; simp [f1ZSmul, f1ZZero]
          rw [hsm] at h0; simpa [f1ZSmul] using h0
        have hExp_Rstar : f1JetEqOn N (O3 i j k) (f1JetExp N (f1JetAdjoint N 0 R))
            (f1JetAdjoint N N (f1JetExp N R)) := by
          -- Show (R^p)^* = (R^*)^p for all p by induction, using order-bound independence!
          have hpow_star : ∀ p : ℕ, f1JetEqOn N (O3 i j k)
              (f1JetPow N 1 (f1JetAdjoint N 0 R) p)
              (f1JetAdjoint N ((p : ℤ) * 1) (f1JetPow N 1 R p)) := by
            intro p; induction p with
            | zero =>
              rw [s1JetEqOn_iff_coeff]; intro r hr d q hq
              rw [s1JetCoeff_adjoint N r hr]
              simp only [f1JetPow, Nat.cast_zero, zero_mul, s1JetCoeff_one N r hr]
              split_ifs
              · have h1 : f1ToDrop 0 f1ZOne = f1DropOne := by
                  ext l y v; unfold f1ToDrop f1ZOne f1OfDrop f1DropOne
                  rw [ite_eq_left (by omega : (0 : ℤ) - (l : ℤ) ≤ 0)]
                  have hsub : ((0 : ℤ) - (0 - (l : ℤ))).toNat = l := by omega
                  rw [hsub]
                unfold f1ZAdjoint f1OfDrop
                conv_lhs => unfold f1ZOne f1OfDrop
                split_ifs with hd
                · rw [h1, s1DropAdjoint_one]
                · rfl
              · have h0 := s1ZAdjoint_smul 0 h3.1 h3.2.1 0 (P := f1ZZero)
                  (fun l => ((s1ZIsAnalytic_zero h3.1 h3.2.1 0).2.2.2.1 l).1) d q hq
                have hsm : f1ZSmul 0 f1ZZero = f1ZZero := by ext p1 p2 p3; simp [f1ZSmul, f1ZZero]
                rw [hsm] at h0; simpa [f1ZSmul, f1ZZero] using h0.symm
            | succ p ihp =>
              intro d q hq
              have hpa := (s1JetPow_coeff_zero_lt N 1 h3.1 h3.2.1 hRa hRid p).1
              -- R^p commutes with R! So (R * R^p)^* = (R^p)^* * R^* = R^* * (R^p)^*!
              have hcomm_R : f1JetEqOn N (O3 i j k)
                  (f1JetProd N 1 ((p : ℤ) * 1) R (f1JetPow N 1 R p))
                  (f1JetProd N ((p : ℤ) * 1) 1 (f1JetPow N 1 R p) R) := by
                have hR1 : f1JetEqOn N (O3 i j k) (f1JetPow N 1 R 1) R :=
                  s1JetProd_one_right N h3.1 h3.2.1 1 hRa
                have h1 := s1JetPow_add N 1 zero_le_one h3.1 h3.2.1 hRa hRid 1 p
                have h2 := s1JetPow_add N 1 zero_le_one h3.1 h3.2.1 hRa hRid p 1
                have heq : 1 + p = p + 1 := by omega
                intro x z hz
                have ha := s1JetProd_congr N h3.1 (1 * 1) ((p : ℤ) * 1)
                  (Q := f1JetPow N 1 R p) (Q' := f1JetPow N 1 R p)
                  (fun p1 p2 hp2 => (hR1 p1 p2 hp2).symm) (fun _ _ _ => rfl) x z hz
                have hb := s1JetProd_congr N h3.1 ((p : ℤ) * 1) (1 * 1)
                  (P := f1JetPow N 1 R p) (P' := f1JetPow N 1 R p)
                  (fun _ _ _ => rfl) (fun p1 p2 hp2 => (hR1 p1 p2 hp2).symm) x z hz
                simp only [Nat.cast_one, one_mul] at ha hb h1 h2
                exact (ha.trans (h1 x z hz)).trans (by rw [heq]; exact (h2 x z hz).symm.trans hb.symm)
              have hRstar_1 : f1JetEqOn N (O3 i j k) (f1JetAdjoint N 1 R) (f1JetAdjoint N 0 R) := by
                rw [s1JetEqOn_iff_coeff]; intro r hr
                rw [s1JetCoeff_adjoint N r hr, s1JetCoeff_adjoint N r hr]
                exact s1ZAdjoint_order_indep h3.1 h3.2.1 (by omega : (0 : ℤ) ≤ 1) (hR_ord0 r hr).1
              have heq1 : (((p + 1 : ℕ) : ℤ) * 1) = (p : ℤ) * 1 + 1 := by push_cast; ring
              have hcon : f1JetEqOn N (O3 i j k)
                  (f1JetAdjoint N (((p + 1 : ℕ) : ℤ) * 1) (f1JetPow N 1 R (p + 1)))
                  (f1JetAdjoint N ((p : ℤ) * 1 + 1) (f1JetProd N ((p : ℤ) * 1) 1 (f1JetPow N 1 R p) R)) := by
                rw [s1JetEqOn_iff_coeff]; intro r hr
                rw [s1JetCoeff_adjoint N r hr, s1JetCoeff_adjoint N r hr, heq1]
                exact s1ZAdjoint_congr h3.1 h3.2.1 ((p : ℤ) * 1 + 1) ((s1JetEqOn_iff_coeff N).mp hcomm_R r hr)
              rw [hcon d q hq, s1JetAdjoint_prod N h3.1 h3.2.1 hpa hRa d q hq]
              exact s1JetProd_congr N h3.1 1 ((p : ℤ) * 1) (fun x z hz => (hRstar_1 x z hz).symm)
                (fun x z hz => (ihp x z hz)) d q hq
          rw [s1JetEqOn_iff_coeff]; intro r hr d q hq
          rw [s1JetCoeff_adjoint N r hr]
          have hL : f1JetCoeff N r (f1JetExp N (f1JetAdjoint N 0 R)) d q.1 q.2 =
              ∑ p ∈ Finset.range (N + 1),
                (((p.factorial : ℂ))⁻¹) * f1JetCoeff N r (f1JetPow N 1 (f1JetAdjoint N 0 R) p) d q.1 q.2 := by
            unfold f1JetExp f1JetCoeff; rw [map_sum, Polynomial.finsetSum_coeff]
            refine Finset.sum_congr rfl fun p _ => by rw [map_smul, Polynomial.coeff_smul, smul_eq_mul]
          have hR_sum : f1JetCoeff N r (f1JetExp N R) = fun x y v => ∑ p ∈ Finset.range (N + 1),
              f1ZSmul (((p.factorial : ℂ))⁻¹) (f1JetCoeff N r (f1JetPow N 1 R p)) x y v := by
            ext x y v; unfold f1JetExp f1JetCoeff; rw [map_sum, Polynomial.finsetSum_coeff]
            refine Finset.sum_congr rfl fun p _ => by rw [map_smul, Polynomial.coeff_smul, smul_eq_mul]; rfl
          have hAdj_sum : ∀ (m : ℕ), m ≤ N + 1 → f1ZAdjoint N (fun x y v => ∑ p ∈ Finset.range m,
              f1ZSmul (((p.factorial : ℂ))⁻¹) (f1JetCoeff N r (f1JetPow N 1 R p)) x y v) d q.1 q.2 =
              ∑ p ∈ Finset.range m, (((p.factorial : ℂ))⁻¹) *
                f1ZAdjoint N (f1JetCoeff N r (f1JetPow N 1 R p)) d q.1 q.2 := by
            intro m; induction m with
            | zero =>
              intro _
              have hfun0 : (fun x y v => ∑ p ∈ Finset.range 0,
                  f1ZSmul (((p.factorial : ℂ))⁻¹) (f1JetCoeff N r (f1JetPow N 1 R p)) x y v) = f1ZZero := by
                ext x y v; simp [f1ZZero]
              rw [hfun0, Finset.range_zero, Finset.sum_empty]
              have h0 := s1ZAdjoint_smul N h3.1 h3.2.1 0 (P := f1ZZero)
                (fun l => ((s1ZIsAnalytic_zero h3.1 h3.2.1 N).2.2.2.1 l).1) d q hq
              have hsm : f1ZSmul 0 f1ZZero = f1ZZero := by ext p1 p2 p3; simp [f1ZSmul, f1ZZero]
              rw [hsm] at h0; simpa [f1ZSmul, f1ZZero] using h0
            | succ m ihm =>
              intro hm
              have h1 : (fun x y v => ∑ p ∈ Finset.range (m + 1),
                  f1ZSmul (((p.factorial : ℂ))⁻¹) (f1JetCoeff N r (f1JetPow N 1 R p)) x y v) =
                  f1ZAdd (fun x y v => ∑ p ∈ Finset.range m,
                    f1ZSmul (((p.factorial : ℂ))⁻¹) (f1JetCoeff N r (f1JetPow N 1 R p)) x y v)
                    (f1ZSmul (((m.factorial : ℂ))⁻¹) (f1JetCoeff N r (f1JetPow N 1 R m))) := by
                ext x y v; exact Finset.sum_range_succ _ m
              have hAna_p : ∀ p ∈ Finset.range (m + 1), f1ZIsAnalytic N (O3 i j k)
                  (f1ZSmul (((p.factorial : ℂ))⁻¹) (f1JetCoeff N r (f1JetPow N 1 R p))) := by
                intro p hp
                have hpN : (p : ℤ) * 1 ≤ N := by have := Finset.mem_range.mp hp; omega
                exact s1ZIsAnalytic_smul _ (s1ZIsAnalytic_of_le hpN
                  ((s1JetPow_coeff_zero_lt N 1 h3.1 h3.2.1 hRa hRid p).1 r hr))
              have hAna_prev : f1ZIsAnalytic N (O3 i j k) (fun x y v => ∑ p ∈ Finset.range m,
                  f1ZSmul (((p.factorial : ℂ))⁻¹) (f1JetCoeff N r (f1JetPow N 1 R p)) x y v) :=
                s1ZIsAnalytic_finset_sum (Finset.range m) h3.1 h3.2.1 N _
                  (fun p hp => hAna_p p (Finset.mem_range.mpr (by have := Finset.mem_range.mp hp; omega)))
              have hAna_m := hAna_p m (Finset.mem_range.mpr (Nat.lt_succ_self m))
              rw [h1, s1ZAdjoint_add N h3.1 h3.2.1 (fun l => (hAna_prev.2.2.2.1 l).1)
                (fun l => (hAna_m.2.2.2.1 l).1) d q hq]
              change f1ZAdjoint N (fun x y v => ∑ p ∈ Finset.range m,
                  f1ZSmul (((p.factorial : ℂ))⁻¹) (f1JetCoeff N r (f1JetPow N 1 R p)) x y v) d q.1 q.2 +
                f1ZAdjoint N (f1ZSmul (((m.factorial : ℂ))⁻¹) (f1JetCoeff N r (f1JetPow N 1 R m))) d q.1 q.2 = _
              have hRm_ana : f1ZIsAnalytic N (O3 i j k) (f1JetCoeff N r (f1JetPow N 1 R m)) :=
                s1ZIsAnalytic_of_le (by omega) ((s1JetPow_coeff_zero_lt N 1 h3.1 h3.2.1 hRa hRid m).1 r hr)
              rw [ihm (by omega), s1ZAdjoint_smul N h3.1 h3.2.1 _ (fun l => (hRm_ana.2.2.2.1 l).1) d q hq,
                Finset.sum_range_succ]; rfl
          rw [hL, hR_sum, hAdj_sum (N + 1) (le_refl _)]
          refine Finset.sum_congr rfl fun p hp => ?_
          congr 1
          have hpN : (p : ℤ) * 1 ≤ N := by have := Finset.mem_range.mp hp; omega
          have hps := (s1JetEqOn_iff_coeff N).mp (hpow_star p) r hr d q hq
          rw [s1JetCoeff_adjoint N r hr] at hps
          rw [hps, s1ZAdjoint_order_indep h3.1 h3.2.1 hpN
            ((s1JetPow_coeff_zero_lt N 1 h3.1 h3.2.1 hRa hRid p).1 r hr).1 d q hq]
        have hExp_eq : f1JetEqOn N (O3 i j k) (f1JetExp N (f1JetAdjoint N 0 R))
            (f1JetExp N (f1JetNeg N R)) := by
          intro d q hq
          have h1 := hExp_Rstar d q hq
          have h2 : f1JetEqOn N (O3 i j k) (f1JetAdjoint N N (f1JetExp N R))
              (f1JetAdjoint N N (C_N i j k)) := by
            rw [s1JetEqOn_iff_coeff]; intro r hr
            rw [s1JetCoeff_adjoint N r hr, s1JetCoeff_adjoint N r hr]
            exact s1ZAdjoint_congr h3.1 h3.2.1 N ((s1JetEqOn_iff_coeff N).mp (fun x z hz => (hC_eq_expR x z hz).symm) r hr)
          exact (h1.trans (h2 d q hq)).trans (hCstar_eq_expNegR d q hq)
        exact s1JetExp_inj N h3.1 h3.2.1 hRadj_ana hRadj_id (s1JetAna_neg hRa)
          (fun d q hq => by rw [s1JetCoeff_neg]; simp [f1ZSmul, hRid d q hq]) hExp_eq
      -- From R^* = -R and R ∈ F_0 ⊗ A_N, σ_0(R) = σ_0(R^*) = -σ_0(R) => σ_0(R) = 0 => R ∈ F_{-1} ⊗ A_N!
      have hR_ordNeg1 : s1JetAna N (-1) (O3 i j k) R := by
        have hR0_van : ∀ r ≤ N, ∀ q ∈ O3 i j k, f1JetCoeff N r R 0 q.1 q.2 = 0 := by
          intro r hr q hq
          have hsk := (s1JetEqOn_iff_coeff N).mp hR_skew r hr 0 q hq
          rw [s1JetCoeff_adjoint N r hr, s1JetCoeff_neg] at hsk
          have hprin_adj : f1ZAdjoint 0 (f1JetCoeff N r R) 0 q.1 q.2 = f1JetCoeff N r R 0 q.1 q.2 := by
            unfold f1ZAdjoint f1OfDrop
            simp only [le_refl, ite_true, sub_self, Int.toNat_zero]
            have h := (hLoc.out.2.2.1 (O3 i j k) 0 0 (f1ToDrop 0 (f1JetCoeff N r R))
              (f1ToDrop 0 (f1JetCoeff N r R)) (hR_ord0 r hr).2 (hR_ord0 r hr).2).2.2.2.2.1 q hq
            simpa [f1ToDrop] using h
          rw [hprin_adj] at hsk
          change f1JetCoeff N r R 0 q.1 q.2 = (-1 : ℂ) * f1JetCoeff N r R 0 q.1 q.2 at hsk
          linear_combination (1 / 2 : ℂ) * hsk
        intro r hr
        have hRr := hR_ord0 r hr
        refine ⟨fun d hd q hq => ?_, hRr.2.1, hRr.2.2.1, fun l => ?_, fun K hK hKO => ?_⟩
        · by_cases hd0 : d = 0
          · subst hd0; exact hR0_van r hr q hq
          · exact hRr.1 d (by omega) q hq
        · have heq : f1Piece (f1ToDrop (-1) (f1JetCoeff N r R)) l =
              f1Piece (f1ToDrop 0 (f1JetCoeff N r R)) (l + 1) := by
            ext z; unfold f1Piece f1ToDrop
            have hsub : (-1 : ℤ) - (l : ℤ) = 0 - ((l + 1 : ℕ) : ℤ) := by push_cast; ring
            rw [hsub]
          rw [heq]
          have h := hRr.2.2.2.1 (l + 1)
          have hdeg : (0 : ℤ) - ((l + 1 : ℕ) : ℤ) = -1 - (l : ℤ) := by push_cast; ring
          rwa [hdeg] at h
        · obtain ⟨M, A, hM, hA, hb⟩ := hRr.2.2.2.2 K hK hKO
          refine ⟨M * A, 2 * A, by positivity, by positivity, fun l q hq => ?_⟩
          have heq : f1ToDrop (-1) (f1JetCoeff N r R) l q.1 q.2 =
              f1ToDrop 0 (f1JetCoeff N r R) (l + 1) q.1 q.2 := by
            unfold f1ToDrop
            have hsub : (-1 : ℤ) - (l : ℤ) = 0 - ((l + 1 : ℕ) : ℤ) := by push_cast; ring
            rw [hsub]
          rw [heq]
          have h1 := hb (l + 1) q hq
          have hfact : ((l + 1).factorial : ℝ) ≤ (2 : ℝ) ^ l * (l.factorial : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
            have hle : ∀ t : ℕ, ((t + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ t := fun t => by
              induction t with
              | zero => norm_num
              | succ m ihm =>
                rw [pow_succ]
                have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
                push_cast at ihm ⊢; linarith
            exact mul_le_mul_of_nonneg_right (hle l) (Nat.cast_nonneg _)
          calc
            ‖f1ToDrop 0 (f1JetCoeff N r R) (l + 1) q.1 q.2‖
                ≤ M * A ^ (l + 1) * ((l + 1).factorial : ℝ) := h1
            _ ≤ M * A ^ (l + 1) * ((2 : ℝ) ^ l * (l.factorial : ℝ)) :=
                mul_le_mul_of_nonneg_left hfact (by positivity)
            _ = (M * A) * (2 * A) ^ l * (l.factorial : ℝ) := by rw [pow_succ', mul_pow]; ring
      -- Hence every R^p (p ≥ 1) has order ≤ -1, so C_N = exp R ∈ 1 + F_{-1} ⊗ A_N!
      have hRpow_neg1 : ∀ p ≥ 1, s1JetAna N (-1) (O3 i j k) (f1JetPow N 1 R p) := by
        intro p hp
        induction p with
        | zero => omega
        | succ p ihp =>
          cases p with
          | zero =>
            exact s1JetAna_congr hR_ordNeg1 (fun d q hq => (s1JetProd_one_right N h3.1 h3.2.1 1 hRa d q hq).symm)
          | succ p' =>
            have ih := ihp (by omega)
            have hord := s1JetProd_order_indep N h3.1 (by omega : (-1 : ℤ) ≤ 1)
              (by omega : (-1 : ℤ) ≤ ((p' + 1 : ℕ) : ℤ) * 1) hR_ordNeg1 ih
            have hprod := s1JetAna_of_le (by omega : (-1 : ℤ) + (-1) ≤ -1)
              (s1JetAna_prod h3.1 h3.2.1 hR_ordNeg1 ih)
            exact s1JetAna_congr hprod (fun d q hq => (hord d q hq).symm)
      have hC_ana0 : s1JetAna N 0 (O3 i j k) (C_N i j k) := by
        have hExp0 : s1JetAna N 0 (O3 i j k) (f1JetExp N R) :=
          s1JetAna_finset_sum (Finset.range (N + 1)) N 0 h3.1 h3.2.1 _ fun l _ => by
            cases l with
            | zero => exact s1JetAna_smul _ (s1JetAna_one N h3.1 h3.2.1)
            | succ l' => exact s1JetAna_smul _ (s1JetAna_of_le (by omega) (hRpow_neg1 (l' + 1) (by omega)))
        exact s1JetAna_congr hExp0 (fun d q hq => (hC_eq_expR d q hq).symm)
      have hC_norm : f1JetIsNormalizedUnit N (O3 i j k) (C_N i j k) := by
        refine ⟨fun d hd q hq => ?_, fun q hq => ?_⟩
        · have hcoeff0 : ∀ r ≤ N, f1JetCoeff N r (C_N i j k) d q.1 q.2 = 0 :=
            fun r hr => (hC_ana0 r hr).1 d hd q hq
          rw [← s1JetOfCoeffs_coeff N (C_N i j k)]
          unfold f1JetOfCoeffs
          exact Finset.sum_eq_zero fun r hr => by
            dsimp only
            rw [hcoeff0 r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)), zero_smul]
        · rw [hC_eq_expR 0 q hq]
          unfold f1JetExp
          rw [Finset.sum_eq_single 0]
          · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, f1JetPow, f1JetOne, f1JetOfCoeffs]
            rw [Finset.sum_eq_single 0]
            · simp [f1ZOne, f1OfDrop, f1DropOne]
            · intro r _ hr0; simp [hr0, f1ZZero]
            · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) hnot
          · intro l _ hl0
            have h0 : f1JetPow N 1 R l 0 q.1 q.2 = 0 := by
              rw [← s1JetOfCoeffs_coeff N (f1JetPow N 1 R l)]
              unfold f1JetOfCoeffs
              exact Finset.sum_eq_zero fun r hr => by
                dsimp only
                rw [(hRpow_neg1 l (by omega) r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).1 0 (by omega) q hq,
                  zero_smul]
            rw [h0, smul_zero]
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) hnot
      have hC_adj_0N : f1JetEqOn N (O3 i j k) (f1JetAdjoint N N (C_N i j k))
          (f1JetAdjoint N 0 (C_N i j k)) := by
        rw [s1JetEqOn_iff_coeff]; intro r hr
        rw [s1JetCoeff_adjoint N r hr, s1JetCoeff_adjoint N r hr]
        exact s1ZAdjoint_order_indep h3.1 h3.2.1 (Nat.cast_nonneg N) (hC_ana0 r hr).1
      have hC_unit0 : f1JetIsUnitary N 0 (O3 i j k) (C_N i j k) := by
        have hCa_adj0 := s1JetAna_adjoint hC_ana0
        refine ⟨fun d q hq => ?_, fun d q hq => ?_⟩
        · rw [← s1JetProd_order_indep N h3.1 (Nat.cast_nonneg N) (Nat.cast_nonneg N) hCa_adj0 hC_ana0 d q hq,
            s1JetProd_congr N h3.1 N N (fun x z hz => (hC_adj_0N x z hz).symm) (fun _ _ _ => rfl) d q hq]
          exact hC_unit_N.1 d q hq
        · rw [← s1JetProd_order_indep N h3.1 (Nat.cast_nonneg N) (Nat.cast_nonneg N) hC_ana0 hCa_adj0 d q hq,
            s1JetProd_congr N h3.1 N N (fun _ _ _ => rfl) (fun x z hz => (hC_adj_0N x z hz).symm) d q hq]
          exact hC_unit_N.2 d q hq
      have hC_adj0_3 : f1JetEqOn N (O3 i j k) (f1JetAdjoint N 0 (C_N i j k))
          (f1JetProd N N (2 * N) (U_N i k)
            (f1JetProd N N N (f1JetExtend N (φ0 i j) (f1JetExp N (f1JetNeg N (B_N j k))))
              (f1JetExp N (f1JetNeg N (B_N i j))))) := by
        intro d q hq
        have h1 := (hC_adj_0N d q hq).symm.trans (hC_adj_3 d q hq)
        have hnn : f1JetNeg N B3 = B_N i k := by ext x y p; unfold B3 f1JetNeg; exact neg_neg _
        have hExpNegB2 : f1JetEqOn N (O3 i j k) (f1JetExp N (f1JetNeg N B2))
            (f1JetExtend N (φ0 i j) (f1JetExp N (f1JetNeg N (B_N j k)))) := by
          have h1' := s1JetExtend_exp N (hO_oc j k).1 (hO_oc j k).2.1 h3.1 (hφ_O i j k)
            (s1JetAna_neg (hB_props N j k).1)
            (fun x z hz => by rw [s1JetCoeff_neg]; simp [f1ZSmul, (hB_props N j k).2.1 x z hz])
          have h2' : f1JetEqOn N (O3 i j k) (f1JetExtend N (φ0 i j) (f1JetNeg N (B_N j k))) (f1JetNeg N B2) :=
            s1JetExtend_neg N (hφ_O i j k) (B_N j k)
          intro x z hz
          rw [h1' x z hz]
          unfold f1JetExp
          refine Finset.sum_congr rfl fun l _ => ?_
          congr 1
          have hpow : ∀ m : ℕ, f1JetEqOn N (O3 i j k) (f1JetPow N 1 (f1JetNeg N B2) m)
              (f1JetPow N 1 (f1JetExtend N (φ0 i j) (f1JetNeg N (B_N j k))) m) := by
            intro m; induction m with
            | zero => intro _ _ _; rfl
            | succ m ihm =>
              exact s1JetProd_congr N h3.1 1 ((m : ℤ) * 1)
                (fun p1 p2 hp2 => (h2' p1 p2 hp2).symm) ihm
          exact hpow l x z hz
        rw [hnn] at h1
        exact h1.trans (s1JetProd_congr N h3.1 N (2 * N) (fun _ _ _ => rfl)
          (s1JetProd_congr N h3.1 N N hExpNegB2 (fun _ _ _ => rfl)) d q hq)
      exact ⟨hC_ana0, hC_norm, hC_unit0, hC_adj0_3⟩
    -- Now assemble f1IsFiniteCoherentDescent + unitarity + inverse orientation!
    have hDescent : f1IsFiniteCoherentDescent N U O O3 O4 φ_N C_N E_N := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- (a) order-bound independence of φ_N i j m on O i j
        intro i j m m' P hmm' hP d q hq
        have hQ := s1JetExtend_ana N m (hφ_U i j) hP
        unfold φ_N f1FiniteOverlapMap f1JetAd
        have h1 := s1JetProd_order_indep N (hO_oc i j).1 (le_refl (N : ℤ)) hmm' (hU_ana i j) hQ
        have h2 := s1JetProd_order_indep N (hO_oc i j).1 (by omega : (N : ℤ) + m ≤ N + m')
          (le_refl (N : ℤ)) (s1JetAna_prod (hO_oc i j).1 (hO_oc i j).2.1 (hU_ana i j) hQ) (hUn_ana i j) d q hq
        exact (s1JetProd_congr N (hO_oc i j).1 (N + m') N h1 (fun _ _ _ => rfl) d q hq).trans h2
      · -- (b) filtration, principal symbol, and adjoint preservation of φ_N i j m
        intro i j m P hP
        have hO := hO_oc i j
        have hQ := s1JetExtend_ana N m (hφ_U i j) hP
        have hφP := hφ_ana i j m P hP
        refine ⟨fun d hd q hq => ?_, fun q hq => ?_, ?_⟩
        · rw [← s1JetOfCoeffs_coeff N (φ_N i j m P)]
          unfold f1JetOfCoeffs
          exact Finset.sum_eq_zero fun r hr => by
            dsimp only
            rw [(hφP r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).1 d hd q hq, zero_smul]
        · have hexp := s1JetAd_eq_expAd N m hO.1 hO.2.1 (hB_props N i j).1 (hB_props N i j).2.1 hQ
          have hBp : Set.EqOn (f1JetPrincipal N 1 (B_N i j)) (H_N i j) (O i j) :=
            fun z hz => (hB_props N i j).2.2.2 z hz
          have hQp : Set.EqOn (f1JetPrincipal N m (f1JetExtend N (φ0 i j) P))
              (f1JetExtendScalar N (E0 i j) (f1JetPrincipal N m P)) (O i j) :=
            fun z hz => s1JetExtend_principal N m (hφ_U i j) hP hz
          have hstep : ∀ l : ℕ, Set.EqOn
              ((f1JetPoissonStep N (f1JetPrincipal N 1 (B_N i j)))^[l]
                (f1JetPrincipal N m (f1JetExtend N (φ0 i j) P)))
              ((f1JetPoissonStep N (H_N i j))^[l]
                (f1JetExtendScalar N (E0 i j) (f1JetPrincipal N m P))) (O i j) := by
            intro l; induction l with
            | zero => exact hQp
            | succ l ihl =>
              intro z hz
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                s1JetPoissonStep_def, s1JetPoissonStep_def]
              refine Finset.sum_congr rfl fun s _ => ?_
              congr 1; refine Finset.sum_congr rfl fun u _ => ?_
              unfold f1Poisson; refine Finset.sum_congr rfl fun idx _ => ?_
              have hHu : Set.EqOn (fun w => (coefficientPolynomial N (f1JetPrincipal N 1 (B_N i j) w)).coeff u)
                  (fun w => (coefficientPolynomial N (H_N i j w)).coeff u) (O i j) :=
                fun w hw => congrArg (fun v => (coefficientPolynomial N v).coeff u) (hBp hw)
              have hfu : Set.EqOn (fun w => (coefficientPolynomial N
                  ((f1JetPoissonStep N (f1JetPrincipal N 1 (B_N i j)))^[l]
                    (f1JetPrincipal N m (f1JetExtend N (φ0 i j) P)) w)).coeff (s - u))
                  (fun w => (coefficientPolynomial N
                  ((f1JetPoissonStep N (H_N i j))^[l]
                    (f1JetExtendScalar N (E0 i j) (f1JetPrincipal N m P)) w)).coeff (s - u)) (O i j) :=
                fun w hw => congrArg (fun v => (coefficientPolynomial N v).coeff (s - u)) (ihl hw)
              simp only [s1DY_eq_fun, s1DP_eq_fun]
              rw [s1DirD_congr (s1DirP idx) hO.1 hHu hz, s1DirD_congr (s1DirY idx) hO.1 hfu hz,
                s1DirD_congr (s1DirY idx) hO.1 hHu hz, s1DirD_congr (s1DirP idx) hO.1 hfu hz]
          unfold φ_N f1FiniteOverlapMap f1JetPrincipal E_N f1FiniteClassicalAction f1JetClassicalExp
          rw [hexp m q hq]
          refine Finset.sum_congr rfl fun l _ => ?_
          congr 1
          exact ((s1JetAdStep_iter_ana N m hO.1 hO.2.1 (hB_props N i j).1 (hB_props N i j).2.1 hQ l).2.2 q hq).trans
            (hstep l hq)
        · -- Adjoint preservation: φ_N i j m (P^*) = (φ_N i j m P)^*
          have hPa := s1JetAna_adjoint hP
          have hQa := s1JetExtend_ana N m (hφ_U i j) hPa
          have hQ_adj_eq : f1JetEqOn N (O i j) (f1JetExtend N (φ0 i j) (f1JetAdjoint N m P))
              (f1JetAdjoint N m (f1JetExtend N (φ0 i j) P)) :=
            s1JetExtend_adjoint N (hφ_U i j) hP
          intro d q hq
          have hord : f1JetEqOn N (O i j)
              (f1JetAdjoint N (N + m + N) (f1JetProd N (N + m) N
                (f1JetProd N N m (U_N i j) (f1JetExtend N (φ0 i j) P))
                (f1JetExp N (f1JetNeg N (B_N i j)))))
              (f1JetAdjoint N m (φ_N i j m P)) := by
            rw [s1JetEqOn_iff_coeff]; intro r hr
            rw [s1JetCoeff_adjoint N r hr, s1JetCoeff_adjoint N r hr]
            exact s1ZAdjoint_order_indep hO.1 hO.2.1 (by omega : m ≤ N + m + N) (hφP r hr).1
          rw [← hord d q hq]
          unfold φ_N f1FiniteOverlapMap f1JetAd
          rw [s1JetAdjoint_prod N hO.1 hO.2.1 (s1JetAna_prod hO.1 hO.2.1 (hU_ana i j) hQ) (hUn_ana i j) d q hq]
          have h12 : f1JetEqOn N (O i j)
              (f1JetAdjoint N (N + m) (f1JetProd N N m (U_N i j) (f1JetExtend N (φ0 i j) P)))
              (f1JetProd N m N (f1JetExtend N (φ0 i j) (f1JetAdjoint N m P))
                (f1JetExp N (f1JetNeg N (B_N i j)))) := by
            intro x z hz
            rw [s1JetAdjoint_prod N hO.1 hO.2.1 (hU_ana i j) hQ x z hz]
            exact s1JetProd_congr N hO.1 m N (fun p1 p2 hp2 => (hQ_adj_eq p1 p2 hp2).symm)
              (hU_adj i j) x z hz
          rw [s1JetProd_congr N hO.1 N (N + m) (hUn_adj i j) h12 d q hq]
          have hmN : (N : ℤ) + m = m + N := by ring
          rw [show f1JetProd N N (N + m) (U_N i j)
                (f1JetProd N m N (f1JetExtend N (φ0 i j) (f1JetAdjoint N m P))
                  (f1JetExp N (f1JetNeg N (B_N i j)))) d q.1 q.2 =
              f1JetProd N N (m + N) (U_N i j)
                (f1JetProd N m N (f1JetExtend N (φ0 i j) (f1JetAdjoint N m P))
                  (f1JetExp N (f1JetNeg N (B_N i j)))) d q.1 q.2 by rw [hmN]]
          exact s1JetProd_assoc N hO.1 hO.2.1 (hU_ana i j) hQa (hUn_ana i j) d q hq
      · -- (c) multiplicativity of φ_N i j on O i j
        intro i j m n P Q hP hQ
        have hO := hO_oc i j
        have hEP := s1JetExtend_ana N m (hφ_U i j) hP
        have hEQ := s1JetExtend_ana N n (hφ_U i j) hQ
        have hφP := hφ_ana i j m P hP
        have hφQ := hφ_ana i j n Q hQ
        intro d q hq
        rw [← s1JetProd_order_indep N hO.1 (by omega : m ≤ N + m + N) (by omega : n ≤ N + n + N)
          hφP hφQ d q hq]
        unfold φ_N f1FiniteOverlapMap f1JetAd
        rw [s1JetProd_congr N hO.1 (N + (m + n)) N
          (s1JetProd_congr N hO.1 N (m + n) (fun _ _ _ => rfl) (s1JetExtend_prod N (hφ_U i j) hP hQ))
          (fun _ _ _ => rfl) d q hq]
        have hinner : f1JetEqOn N (O i j)
            (f1JetProd N N (N + n + N) (f1JetExp N (f1JetNeg N (B_N i j)))
              (f1JetProd N (N + n) N (f1JetProd N N n (U_N i j) (f1JetExtend N (φ0 i j) Q))
                (f1JetExp N (f1JetNeg N (B_N i j)))))
            (f1JetProd N n N (f1JetExtend N (φ0 i j) Q) (f1JetExp N (f1JetNeg N (B_N i j)))) := by
          intro x z hz
          rw [← s1JetProd_assoc N hO.1 hO.2.1 (hUn_ana i j)
            (s1JetAna_prod hO.1 hO.2.1 (hU_ana i j) hEQ) (hUn_ana i j) x z hz]
          have hL : f1JetEqOn N (O i j)
              (f1JetProd N N (N + n) (f1JetExp N (f1JetNeg N (B_N i j)))
                (f1JetProd N N n (U_N i j) (f1JetExtend N (φ0 i j) Q)))
              (f1JetExtend N (φ0 i j) Q) := by
            intro a1 a2 ha2
            rw [← s1JetProd_assoc N hO.1 hO.2.1 (hUn_ana i j) (hU_ana i j) hEQ a1 a2 ha2,
              s1JetProd_congr N hO.1 (N + N) n (s1JetExp_inv_left N hO.1 hO.2.1 (hB_props N i j).1
                (hB_props N i j).2.1) (fun _ _ _ => rfl) a1 a2 ha2,
              s1JetProd_order_indep N hO.1 (by omega : (0 : ℤ) ≤ N + N) (le_refl n)
                (s1JetAna_one N hO.1 hO.2.1) hEQ a1 a2 ha2,
              s1JetProd_one_left N hO.1 hO.2.1 n hEQ a1 a2 ha2]
          rw [s1JetProd_congr N hO.1 (N + (N + n)) N hL (fun _ _ _ => rfl) x z hz,
            s1JetProd_order_indep N hO.1 (by omega : n ≤ N + (N + n)) (le_refl (N : ℤ))
              hEQ (hUn_ana i j) x z hz]
        rw [s1JetProd_assoc N hO.1 hO.2.1 (s1JetAna_prod hO.1 hO.2.1 (hU_ana i j) hEP)
          (hUn_ana i j) (s1JetAna_prod hO.1 hO.2.1 (s1JetAna_prod hO.1 hO.2.1 (hU_ana i j) hEQ) (hUn_ana i j)) d q hq,
          s1JetProd_congr N hO.1 (N + m) (N + (N + n + N)) (fun _ _ _ => rfl) hinner d q hq,
          s1JetProd_order_indep N hO.1 (le_refl ((N : ℤ) + m)) (by omega : n + N ≤ N + (N + n + N))
            (s1JetAna_prod hO.1 hO.2.1 (hU_ana i j) hEP) (s1JetAna_prod hO.1 hO.2.1 hEQ (hUn_ana i j)) d q hq,
          ← s1JetProd_assoc N hO.1 hO.2.1 (s1JetAna_prod hO.1 hO.2.1 (hU_ana i j) hEP) hEQ (hUn_ana i j) d q hq]
        have hord : (N : ℤ) + m + n = N + (m + n) := by ring
        rw [hord]
        refine s1JetProd_congr N hO.1 (N + (m + n)) N (fun x z hz => ?_) (fun _ _ _ => rfl) d q hq
        exact (s1JetProd_assoc N hO.1 hO.2.1 (hU_ana i j) hEP hEQ x z hz).symm
      · -- (d) C_N normalized unit and unitary on O3 i j k
        intro i j k; exact ⟨(hC_props i j k).2.1, (hC_props i j k).2.2.1⟩
      · -- (e) Triple coherence on O3 i j k: φ_ij (φ_jk P) = Ad(C_ijk)(φ_ik P)
        intro i j k m P hP
        have h3 := hO3_oc i j k
        have hC := hC_props i j k
        have hEP_k : s1JetAna N m (O j k) (f1JetExtend N (φ0 j k) P) :=
          s1JetExtend_ana N m (hφ_U j k) hP
        have hφjk_a : s1JetAna N m (O j k) (φ_N j k m P) := hφ_ana j k m P hP
        have hφik_a : s1JetAna N m (O3 i j k) (φ_N i k m P) :=
          hJetAna_sub h3.2.2.2 h3.1 h3.2.1 (hφ_ana i k m P hP)
        have hUij := hJetAna_sub h3.2.2.1 h3.1 h3.2.1 (hU_ana i j)
        have hUijn := hJetAna_sub h3.2.2.1 h3.1 h3.2.1 (hUn_ana i j)
        have hUik := hJetAna_sub h3.2.2.2 h3.1 h3.2.1 (hU_ana i k)
        have hUikn := hJetAna_sub h3.2.2.2 h3.1 h3.2.1 (hUn_ana i k)
        have hφUjk := s1JetExtend_ana N N (hφ_O i j k) (hU_ana j k)
        have hφUjkn := s1JetExtend_ana N N (hφ_O i j k) (hUn_ana j k)
        have hEikP := hJetAna_sub h3.2.2.2 h3.1 h3.2.1 (s1JetExtend_ana N m (hφ_U i k) hP)
        -- First show φ0_ij (φ_jk P) = φ0_ij(U_jk) * φ0_ik(P) * φ0_ij(U_jk^{-1}) on O3 i j k
        have hstep1 : f1JetEqOn N (O3 i j k) (f1JetExtend N (φ0 i j) (φ_N j k m P))
            (f1JetProd N (N + m) N
              (f1JetProd N N m (f1JetExtend N (φ0 i j) (U_N j k)) (f1JetExtend N (φ0 i k) P))
              (f1JetExtend N (φ0 i j) (f1JetExp N (f1JetNeg N (B_N j k))))) := by
          have hcoc : f1JetEqOn N (O3 i j k)
              (f1JetExtend N (φ0 i j) (f1JetExtend N (φ0 j k) P)) (f1JetExtend N (φ0 i k) P) := by
            rw [s1JetEqOn_iff_coeff]; intro r hr
            rw [s1JetCoeff_extend N r hr, s1JetCoeff_extend N r hr, s1JetCoeff_extend N r hr]
            exact hφ_coc3 i j k m _ (hP r hr)
          intro d q hq
          unfold φ_N f1FiniteOverlapMap f1JetAd
          rw [s1JetExtend_prod N (hφ_O i j k) (s1JetAna_prod (hO_oc j k).1 (hO_oc j k).2.1 (hU_ana j k) hEP_k)
            (hUn_ana j k) d q hq]
          exact s1JetProd_congr N h3.1 (N + m) N
            (fun x z hz => (s1JetExtend_prod N (hφ_O i j k) (hU_ana j k) hEP_k x z hz).trans
              (s1JetProd_congr N h3.1 N m (fun _ _ _ => rfl) hcoc x z hz))
            (fun _ _ _ => rfl) d q hq
        -- Both LHS and RHS reduce to (U_ij * φ0_ij(U_jk)) * φ0_ik(P) * (φ0_ij(U_jk^{-1}) * U_ij^{-1})!
        have h2N : (N : ℤ) + (N : ℤ) = 2 * (N : ℤ) := by ring
        have h12a : s1JetAna N (2 * N) (O3 i j k)
            (f1JetProd N N N (U_N i j) (f1JetExtend N (φ0 i j) (U_N j k))) := by
          have h := s1JetAna_prod h3.1 h3.2.1 hUij hφUjk; rwa [h2N] at h
        have h21na : s1JetAna N (2 * N) (O3 i j k)
            (f1JetProd N N N (f1JetExtend N (φ0 i j) (f1JetExp N (f1JetNeg N (B_N j k))))
              (f1JetExp N (f1JetNeg N (B_N i j)))) := by
          have h := s1JetAna_prod h3.1 h3.2.1 hφUjkn hUijn; rwa [h2N] at h
        have hLHS_red : f1JetEqOn N (O3 i j k) (φ_N i j m (φ_N j k m P))
            (f1JetProd N (2 * N + m) (2 * N)
              (f1JetProd N (2 * N) m
                (f1JetProd N N N (U_N i j) (f1JetExtend N (φ0 i j) (U_N j k)))
                (f1JetExtend N (φ0 i k) P))
              (f1JetProd N N N (f1JetExtend N (φ0 i j) (f1JetExp N (f1JetNeg N (B_N j k))))
                (f1JetExp N (f1JetNeg N (B_N i j))))) := by
          intro d q hq
          change f1JetProd N (N + m) N
            (f1JetProd N N m (U_N i j) (f1JetExtend N (φ0 i j) (φ_N j k m P)))
            (f1JetExp N (f1JetNeg N (B_N i j))) d q.1 q.2 = _
          have hQ_ord := s1JetExtend_ana N m (hφ_O i j k) hφjk_a
          rw [← s1JetProd_order_indep N h3.1 (by omega : (N : ℤ) + m ≤ N + (N + m + N)) (le_refl (N : ℤ))
            (s1JetAna_prod h3.1 h3.2.1 hUij hQ_ord) hUijn d q hq,
            s1JetProd_congr N h3.1 (N + (N + m + N)) N
              (fun x z hz => (s1JetProd_order_indep N h3.1 (le_refl (N : ℤ))
                (by omega : m ≤ N + m + N) hUij hQ_ord x z hz).symm.trans
                (s1JetProd_congr N h3.1 N (N + m + N) (fun _ _ _ => rfl) hstep1 x z hz))
              (fun _ _ _ => rfl) d q hq]
          rw [s1JetProd_congr N h3.1 (N + (N + m + N)) N
            (fun x z hz => (s1JetProd_assoc N h3.1 h3.2.1 hUij
              (s1JetAna_prod h3.1 h3.2.1 hφUjk hEikP) hφUjkn x z hz).symm)
            (fun _ _ _ => rfl) d q hq]
          have hord0 : (N : ℤ) + (N + m + N) = N + (N + m) + N := by ring
          rw [hord0, s1JetProd_assoc N h3.1 h3.2.1
              (s1JetAna_prod h3.1 h3.2.1 hUij (s1JetAna_prod h3.1 h3.2.1 hφUjk hEikP))
              hφUjkn hUijn d q hq]
          have hord : (N : ℤ) + (N + m) = 2 * N + m := by ring
          rw [hord, h2N]
          refine s1JetProd_congr N h3.1 (2 * N + m) (2 * N) (fun x z hz => ?_) (fun _ _ _ => rfl) d q hq
          rw [← s1JetProd_assoc N h3.1 h3.2.1 hUij hφUjk hEikP x z hz, h2N]
        have hRHS_red : f1JetEqOn N (O3 i j k)
            (f1JetAd N 0 m (C_N i j k) (f1JetAdjoint N 0 (C_N i j k)) (φ_N i k m P))
            (f1JetProd N (2 * N + m) (2 * N)
              (f1JetProd N (2 * N) m
                (f1JetProd N N N (U_N i j) (f1JetExtend N (φ0 i j) (U_N j k)))
                (f1JetExtend N (φ0 i k) P))
              (f1JetProd N N N (f1JetExtend N (φ0 i j) (f1JetExp N (f1JetNeg N (B_N j k))))
                (f1JetExp N (f1JetNeg N (B_N i j))))) := by
          intro d q hq
          have hCstar_a := s1JetAna_adjoint hC.1
          unfold f1JetAd
          have hL1 := s1JetProd_order_indep N h3.1 (by omega : (0 : ℤ) ≤ 2 * N + N)
            (by omega : m ≤ N + m + N) hC.1 hφik_a
          have hL2 := s1JetProd_order_indep N h3.1 (by omega : (0 + m : ℤ) ≤ (2 * N + N) + (N + m + N))
            (by omega : (0 : ℤ) ≤ N + 2 * N) (s1JetAna_prod h3.1 h3.2.1 hC.1 hφik_a) hCstar_a d q hq
          rw [← hL2,
            s1JetProd_congr N h3.1 ((2 * N + N) + (N + m + N)) (N + 2 * N)
              (fun x z hz => (hL1 x z hz).symm) hC.2.2.2 d q hq]
          -- First simplify C_ijk * φ_ik(P) = (U_ij * φ0_ij(U_jk)) * φ0_ik(P) * U_ik^{-1}!
          have hstepL : f1JetEqOn N (O3 i j k)
              (f1JetProd N (2 * N + N) (N + m + N) (C_N i j k) (φ_N i k m P))
              (f1JetProd N (2 * N + m) N
                (f1JetProd N (2 * N) m
                  (f1JetProd N N N (U_N i j) (f1JetExtend N (φ0 i j) (U_N j k)))
                  (f1JetExtend N (φ0 i k) P))
                (f1JetExp N (f1JetNeg N (B_N i k)))) := by
            intro x z hz
            unfold C_N f1FiniteTripleUnit φ_N f1FiniteOverlapMap f1JetAd
            rw [s1JetProd_assoc N h3.1 h3.2.1 h12a hUikn
              (s1JetAna_prod h3.1 h3.2.1 (s1JetAna_prod h3.1 h3.2.1 hUik hEikP) hUikn) x z hz]
            have hmid : f1JetEqOn N (O3 i j k)
                (f1JetProd N N (N + m + N) (f1JetExp N (f1JetNeg N (B_N i k)))
                  (f1JetProd N (N + m) N (f1JetProd N N m (U_N i k) (f1JetExtend N (φ0 i k) P))
                    (f1JetExp N (f1JetNeg N (B_N i k)))))
                (f1JetProd N m N (f1JetExtend N (φ0 i k) P) (f1JetExp N (f1JetNeg N (B_N i k)))) := by
              intro a1 a2 ha2
              rw [← s1JetProd_assoc N h3.1 h3.2.1 hUikn (s1JetAna_prod h3.1 h3.2.1 hUik hEikP) hUikn a1 a2 ha2]
              have hcanc : f1JetEqOn N (O3 i j k)
                  (f1JetProd N N (N + m) (f1JetExp N (f1JetNeg N (B_N i k)))
                    (f1JetProd N N m (U_N i k) (f1JetExtend N (φ0 i k) P)))
                  (f1JetExtend N (φ0 i k) P) := by
                intro b1 b2 hb2
                rw [← s1JetProd_assoc N h3.1 h3.2.1 hUikn hUik hEikP b1 b2 hb2,
                  s1JetProd_congr N h3.1 (N + N) m
                    (fun p1 p2 hp2 => s1JetExp_inv_left N (hO_oc i k).1 (hO_oc i k).2.1
                      (hB_props N i k).1 (hB_props N i k).2.1 p1 p2 (h3.2.2.2 hp2))
                    (fun _ _ _ => rfl) b1 b2 hb2,
                  s1JetProd_order_indep N h3.1 (by omega : (0 : ℤ) ≤ N + N) (le_refl m)
                    (s1JetAna_one N h3.1 h3.2.1) hEikP b1 b2 hb2,
                  s1JetProd_one_left N h3.1 h3.2.1 m hEikP b1 b2 hb2]
              rw [s1JetProd_congr N h3.1 (N + (N + m)) N hcanc (fun _ _ _ => rfl) a1 a2 ha2,
                s1JetProd_order_indep N h3.1 (by omega : m ≤ N + (N + m)) (le_refl (N : ℤ))
                  hEikP hUikn a1 a2 ha2]
            rw [s1JetProd_congr N h3.1 (2 * N) (N + (N + m + N)) (fun _ _ _ => rfl) hmid x z hz,
              s1JetProd_order_indep N h3.1 (le_refl (2 * (N : ℤ))) (by omega : m + N ≤ N + (N + m + N))
                h12a (s1JetAna_prod h3.1 h3.2.1 hEikP hUikn) x z hz,
              ← s1JetProd_assoc N h3.1 h3.2.1 h12a hEikP hUikn x z hz]
          rw [s1JetProd_congr N h3.1 ((2 * N + N) + (N + m + N)) (N + 2 * N) hstepL (fun _ _ _ => rfl) d q hq,
            s1JetProd_order_indep N h3.1 (by omega : 2 * (N : ℤ) + m + N ≤ (2 * N + N) + (N + m + N))
              (le_refl ((N : ℤ) + 2 * N))
              (s1JetAna_prod h3.1 h3.2.1 (s1JetAna_prod h3.1 h3.2.1 h12a hEikP) hUikn)
              (s1JetAna_prod h3.1 h3.2.1 hUik h21na) d q hq]
          rw [s1JetProd_assoc N h3.1 h3.2.1 (s1JetAna_prod h3.1 h3.2.1 h12a hEikP) hUikn
            (s1JetAna_prod h3.1 h3.2.1 hUik h21na) d q hq]
          have hmid2 : f1JetEqOn N (O3 i j k)
              (f1JetProd N N (N + 2 * N) (f1JetExp N (f1JetNeg N (B_N i k)))
                (f1JetProd N N (2 * N) (U_N i k)
                  (f1JetProd N N N (f1JetExtend N (φ0 i j) (f1JetExp N (f1JetNeg N (B_N j k))))
                    (f1JetExp N (f1JetNeg N (B_N i j))))))
              (f1JetProd N N N (f1JetExtend N (φ0 i j) (f1JetExp N (f1JetNeg N (B_N j k))))
                (f1JetExp N (f1JetNeg N (B_N i j)))) := by
            intro x z hz
            rw [← s1JetProd_assoc N h3.1 h3.2.1 hUikn hUik h21na x z hz,
              s1JetProd_congr N h3.1 (N + N) (2 * N)
                (fun p1 p2 hp2 => s1JetExp_inv_left N (hO_oc i k).1 (hO_oc i k).2.1
                  (hB_props N i k).1 (hB_props N i k).2.1 p1 p2 (h3.2.2.2 hp2))
                (fun _ _ _ => rfl) x z hz,
              s1JetProd_order_indep N h3.1 (by omega : (0 : ℤ) ≤ N + N) (le_refl (2 * (N : ℤ)))
                (s1JetAna_one N h3.1 h3.2.1) h21na x z hz,
              s1JetProd_one_left N h3.1 h3.2.1 (2 * N) h21na x z hz]
          rw [s1JetProd_congr N h3.1 (2 * N + m) (N + (N + 2 * N)) (fun _ _ _ => rfl) hmid2 d q hq,
            s1JetProd_order_indep N h3.1 (le_refl (2 * (N : ℤ) + m)) (by omega : 2 * (N : ℤ) ≤ N + (N + 2 * N))
              (s1JetAna_prod h3.1 h3.2.1 h12a hEikP) h21na d q hq]
        intro d q hq; exact (hLHS_red d q hq).trans (hRHS_red d q hq).symm
      · -- (f) Quadruple coherence on O4 i j k l: C_ijk * C_ikl = φ_ij(C_jkl) * C_ijl
        intro i j k l
        have h4 := hO4_oc i j k l
        have hCijk := hJetAna_sub h4.2.2.1 h4.1 h4.2.1 (hC_props i j k).1
        have hCikl := hJetAna_sub h4.2.2.2.1 h4.1 h4.2.1 (hC_props i k l).1
        have hCijl := hJetAna_sub h4.2.2.2.2 h4.1 h4.2.1 (hC_props i j l).1
        have hCjkl := (hC_props j k l).1
        have h2N : (N : ℤ) + (N : ℤ) = 2 * (N : ℤ) := by ring
        have hUij := hJetAna_sub (h4.2.2.1.trans (hO3_oc i j k).2.2.1) h4.1 h4.2.1 (hU_ana i j)
        have hUijn := hJetAna_sub (h4.2.2.1.trans (hO3_oc i j k).2.2.1) h4.1 h4.2.1 (hUn_ana i j)
        have hUik := hJetAna_sub (h4.2.2.1.trans (hO3_oc i j k).2.2.2) h4.1 h4.2.1 (hU_ana i k)
        have hUikn := hJetAna_sub (h4.2.2.1.trans (hO3_oc i j k).2.2.2) h4.1 h4.2.1 (hUn_ana i k)
        have hUiln := hJetAna_sub (h4.2.2.2.2.trans (hO3_oc i j l).2.2.2) h4.1 h4.2.1 (hUn_ana i l)
        have hφUjk := hJetAna_sub h4.2.2.1 h4.1 h4.2.1 (s1JetExtend_ana N N (hφ_O i j k) (hU_ana j k))
        have hφUjl := hJetAna_sub h4.2.2.2.2 h4.1 h4.2.1 (s1JetExtend_ana N N (hφ_O i j l) (hU_ana j l))
        have hφUjln := hJetAna_sub h4.2.2.2.2 h4.1 h4.2.1 (s1JetExtend_ana N N (hφ_O i j l) (hUn_ana j l))
        have hφUkl := hJetAna_sub h4.2.2.2.1 h4.1 h4.2.1 (s1JetExtend_ana N N (hφ_O i k l) (hU_ana k l))
        have h12a : s1JetAna N (2 * N) (O4 i j k l)
            (f1JetProd N N N (U_N i j) (f1JetExtend N (φ0 i j) (U_N j k))) := by
          have h := s1JetAna_prod h4.1 h4.2.1 hUij hφUjk; rwa [h2N] at h
        have h34a : s1JetAna N (2 * N) (O4 i j k l)
            (f1JetProd N N N (f1JetExtend N (φ0 i k) (U_N k l)) (f1JetExp N (f1JetNeg N (B_N i l)))) := by
          have h := s1JetAna_prod h4.1 h4.2.1 hφUkl hUiln; rwa [h2N] at h
        -- Both sides reduce to (U_ij * φ0_ij(U_jk)) * (φ0_ik(U_kl) * U_il^{-1})!
        have hLHS_red : f1JetEqOn N (O4 i j k l) (f1JetProd N 0 0 (C_N i j k) (C_N i k l))
            (f1JetProd N (2 * N) (2 * N)
              (f1JetProd N N N (U_N i j) (f1JetExtend N (φ0 i j) (U_N j k)))
              (f1JetProd N N N (f1JetExtend N (φ0 i k) (U_N k l))
                (f1JetExp N (f1JetNeg N (B_N i l))))) := by
          intro d q hq
          rw [← s1JetProd_order_indep N h4.1 (by omega : (0 : ℤ) ≤ 2 * N + N)
            (by omega : (0 : ℤ) ≤ 2 * N + N) hCijk hCikl d q hq]
          unfold C_N f1FiniteTripleUnit
          have hikl_a : s1JetAna N (2 * N) (O4 i j k l)
              (f1JetProd N N N (U_N i k) (f1JetExtend N (φ0 i k) (U_N k l))) := by
            have h := s1JetAna_prod h4.1 h4.2.1 hUik hφUkl; rwa [h2N] at h
          rw [s1JetProd_assoc N h4.1 h4.2.1 h12a hUikn (s1JetAna_prod h4.1 h4.2.1 hikl_a hUiln) d q hq]
          have hmid : f1JetEqOn N (O4 i j k l)
              (f1JetProd N N (2 * N + N) (f1JetExp N (f1JetNeg N (B_N i k)))
                (f1JetProd N (2 * N) N (f1JetProd N N N (U_N i k) (f1JetExtend N (φ0 i k) (U_N k l)))
                  (f1JetExp N (f1JetNeg N (B_N i l)))))
              (f1JetProd N N N (f1JetExtend N (φ0 i k) (U_N k l))
                (f1JetExp N (f1JetNeg N (B_N i l)))) := by
            intro x z hz
            rw [← s1JetProd_assoc N h4.1 h4.2.1 hUikn hikl_a hUiln x z hz]
            have hcanc : f1JetEqOn N (O4 i j k l)
                (f1JetProd N N (2 * N) (f1JetExp N (f1JetNeg N (B_N i k)))
                  (f1JetProd N N N (U_N i k) (f1JetExtend N (φ0 i k) (U_N k l))))
                (f1JetExtend N (φ0 i k) (U_N k l)) := by
              intro a1 a2 ha2
              rw [← h2N, ← s1JetProd_assoc N h4.1 h4.2.1 hUikn hUik hφUkl a1 a2 ha2,
                s1JetProd_congr N h4.1 (N + N) N
                  (fun p1 p2 hp2 => s1JetExp_inv_left N (hO_oc i k).1 (hO_oc i k).2.1
                    (hB_props N i k).1 (hB_props N i k).2.1 p1 p2
                    ((hO3_oc i j k).2.2.2 (h4.2.2.1 hp2)))
                  (fun _ _ _ => rfl) a1 a2 ha2,
                s1JetProd_order_indep N h4.1 (by omega : (0 : ℤ) ≤ N + N) (le_refl (N : ℤ))
                  (s1JetAna_one N h4.1 h4.2.1) hφUkl a1 a2 ha2,
                s1JetProd_one_left N h4.1 h4.2.1 N hφUkl a1 a2 ha2]
            rw [s1JetProd_congr N h4.1 (N + 2 * N) N hcanc (fun _ _ _ => rfl) x z hz,
              s1JetProd_order_indep N h4.1 (by omega : (N : ℤ) ≤ N + 2 * N) (le_refl (N : ℤ))
                hφUkl hUiln x z hz]
          rw [s1JetProd_congr N h4.1 (2 * N) (N + (2 * N + N)) (fun _ _ _ => rfl) hmid d q hq,
            s1JetProd_order_indep N h4.1 (le_refl (2 * (N : ℤ))) (by omega : 2 * (N : ℤ) ≤ N + (2 * N + N))
              h12a h34a d q hq]
        have hRHS_red : f1JetEqOn N (O4 i j k l) (f1JetProd N 0 0 (φ_N i j 0 (C_N j k l)) (C_N i j l))
            (f1JetProd N (2 * N) (2 * N)
              (f1JetProd N N N (U_N i j) (f1JetExtend N (φ0 i j) (U_N j k)))
              (f1JetProd N N N (f1JetExtend N (φ0 i k) (U_N k l))
                (f1JetExp N (f1JetNeg N (B_N i l))))) := by
          have hφCjkl_a : s1JetAna N 0 (O4 i j k l) (f1JetExtend N (φ0 i j) (C_N j k l)) :=
            s1JetExtend_ana N 0 (hφ_O3 i j k l) hCjkl
          have hφ_Cjkl_ana0 : s1JetAna N 0 (O4 i j k l) (φ_N i j 0 (C_N j k l)) := by
            have hexp := s1JetAd_eq_expAd N 0 h4.1 h4.2.1
              (hJetAna_sub (h4.2.2.1.trans (hO3_oc i j k).2.2.1) h4.1 h4.2.1 (hB_props N i j).1)
              (fun d' z hz => (hB_props N i j).2.1 d' z ((hO3_oc i j k).2.2.1 (h4.2.2.1 hz))) hφCjkl_a
            exact s1JetAna_congr (s1JetAna_finset_sum (Finset.range (N + 1)) N 0 h4.1 h4.2.1 _ fun s _ =>
              s1JetAna_smul _ (s1JetAdStep_iter_ana N 0 h4.1 h4.2.1
                (hJetAna_sub (h4.2.2.1.trans (hO3_oc i j k).2.2.1) h4.1 h4.2.1 (hB_props N i j).1)
                (fun d' z hz => (hB_props N i j).2.1 d' z ((hO3_oc i j k).2.2.1 (h4.2.2.1 hz)))
                hφCjkl_a s).1) (fun d' z hz => (hexp d' z hz).symm)
          -- Expand φ0_ij (C_jkl) = φ0_ij(U_jk) * φ0_ik(U_kl) * φ0_ij(U_jl^{-1}) on O4 i j k l
          have hφCjkl_exp : f1JetEqOn N (O4 i j k l) (f1JetExtend N (φ0 i j) (C_N j k l))
              (f1JetProd N (2 * N) N
                (f1JetProd N N N (f1JetExtend N (φ0 i j) (U_N j k)) (f1JetExtend N (φ0 i k) (U_N k l)))
                (f1JetExtend N (φ0 i j) (f1JetExp N (f1JetNeg N (B_N j l))))) := by
            have hcoc4 : f1JetEqOn N (O4 i j k l)
                (f1JetExtend N (φ0 i j) (f1JetExtend N (φ0 j k) (U_N k l)))
                (f1JetExtend N (φ0 i k) (U_N k l)) := by
              rw [s1JetEqOn_iff_coeff]; intro r hr
              rw [s1JetCoeff_extend N r hr, s1JetCoeff_extend N r hr, s1JetCoeff_extend N r hr]
              exact hφ_coc4 i j k l N _ ((hU_ana k l) r hr)
            intro d q hq
            unfold C_N f1FiniteTripleUnit
            have h3jkl := hO3_oc j k l
            have hjkl_12a : s1JetAna N (2 * N) (O3 j k l)
                (f1JetProd N N N (U_N j k) (f1JetExtend N (φ0 j k) (U_N k l))) := by
              have h := s1JetAna_prod h3jkl.1 h3jkl.2.1
                (hJetAna_sub h3jkl.2.2.1 h3jkl.1 h3jkl.2.1 (hU_ana j k))
                (s1JetExtend_ana N N (hφ_O j k l) (hU_ana k l))
              rwa [h2N] at h
            rw [s1JetExtend_prod N (hφ_O3 i j k l) hjkl_12a
              (hJetAna_sub h3jkl.2.2.2 h3jkl.1 h3jkl.2.1 (hUn_ana j l)) d q hq]
            refine s1JetProd_congr N h4.1 (2 * N) N (fun x z hz => ?_) (fun _ _ _ => rfl) d q hq
            exact (s1JetExtend_prod N (hφ_O3 i j k l)
              (hJetAna_sub h3jkl.2.2.1 h3jkl.1 h3jkl.2.1 (hU_ana j k))
              (s1JetExtend_ana N N (hφ_O j k l) (hU_ana k l)) x z hz).trans
              (s1JetProd_congr N h4.1 N N (fun _ _ _ => rfl) hcoc4 x z hz)
          intro d q hq
          rw [← s1JetProd_order_indep N h4.1 (by omega : (0 : ℤ) ≤ N + 0 + N)
            (by omega : (0 : ℤ) ≤ 2 * N + N) hφ_Cjkl_ana0 hCijl d q hq]
          change f1JetProd N (N + 0 + N) (2 * N + N)
            (f1JetProd N (N + 0) N
              (f1JetProd N N 0 (U_N i j) (f1JetExtend N (φ0 i j) (C_N j k l)))
              (f1JetExp N (f1JetNeg N (B_N i j))))
            (f1JetProd N (2 * N) N
              (f1JetProd N N N (U_N i j) (f1JetExtend N (φ0 i j) (U_N j l)))
              (f1JetExp N (f1JetNeg N (B_N i l)))) d q.1 q.2 = _
          have hijl_a : s1JetAna N (2 * N) (O4 i j k l)
              (f1JetProd N N N (U_N i j) (f1JetExtend N (φ0 i j) (U_N j l))) := by
            have h := s1JetAna_prod h4.1 h4.2.1 hUij hφUjl; rwa [h2N] at h
          rw [s1JetProd_assoc N h4.1 h4.2.1 (s1JetAna_prod h4.1 h4.2.1 hUij hφCjkl_a)
            hUijn (s1JetAna_prod h4.1 h4.2.1 hijl_a hUiln) d q hq]
          -- Cancel U_ij^{-1} * U_ij in the middle!
          have hmid : f1JetEqOn N (O4 i j k l)
              (f1JetProd N N (2 * N + N) (f1JetExp N (f1JetNeg N (B_N i j)))
                (f1JetProd N (2 * N) N (f1JetProd N N N (U_N i j) (f1JetExtend N (φ0 i j) (U_N j l)))
                  (f1JetExp N (f1JetNeg N (B_N i l)))))
              (f1JetProd N N N (f1JetExtend N (φ0 i j) (U_N j l))
                (f1JetExp N (f1JetNeg N (B_N i l)))) := by
            intro x z hz
            rw [← s1JetProd_assoc N h4.1 h4.2.1 hUijn hijl_a hUiln x z hz]
            have hcanc : f1JetEqOn N (O4 i j k l)
                (f1JetProd N N (2 * N) (f1JetExp N (f1JetNeg N (B_N i j)))
                  (f1JetProd N N N (U_N i j) (f1JetExtend N (φ0 i j) (U_N j l))))
                (f1JetExtend N (φ0 i j) (U_N j l)) := by
              intro a1 a2 ha2
              rw [← h2N, ← s1JetProd_assoc N h4.1 h4.2.1 hUijn hUij hφUjl a1 a2 ha2,
                s1JetProd_congr N h4.1 (N + N) N
                  (fun p1 p2 hp2 => s1JetExp_inv_left N (hO_oc i j).1 (hO_oc i j).2.1
                    (hB_props N i j).1 (hB_props N i j).2.1 p1 p2
                    ((hO3_oc i j k).2.2.1 (h4.2.2.1 hp2)))
                  (fun _ _ _ => rfl) a1 a2 ha2,
                s1JetProd_order_indep N h4.1 (by omega : (0 : ℤ) ≤ N + N) (le_refl (N : ℤ))
                  (s1JetAna_one N h4.1 h4.2.1) hφUjl a1 a2 ha2,
                s1JetProd_one_left N h4.1 h4.2.1 N hφUjl a1 a2 ha2]
            rw [s1JetProd_congr N h4.1 (N + 2 * N) N hcanc (fun _ _ _ => rfl) x z hz,
              s1JetProd_order_indep N h4.1 (by omega : (N : ℤ) ≤ N + 2 * N) (le_refl (N : ℤ))
                hφUjl hUiln x z hz]
          have hjl_il_a : s1JetAna N (2 * N) (O4 i j k l)
              (f1JetProd N N N (f1JetExtend N (φ0 i j) (U_N j l)) (f1JetExp N (f1JetNeg N (B_N i l)))) := by
            have h := s1JetAna_prod h4.1 h4.2.1 hφUjl hUiln; rwa [h2N] at h
          rw [s1JetProd_congr N h4.1 (N + 0) (N + (2 * N + N)) (fun _ _ _ => rfl) hmid d q hq,
            s1JetProd_order_indep N h4.1 (le_refl ((N : ℤ) + 0)) (by omega : 2 * (N : ℤ) ≤ N + (2 * N + N))
              (s1JetAna_prod h4.1 h4.2.1 hUij hφCjkl_a) hjl_il_a d q hq]
          have hlift0 : f1JetEqOn N (O4 i j k l)
              (f1JetProd N (N + 0) (2 * N)
                (f1JetProd N N 0 (U_N i j) (f1JetExtend N (φ0 i j) (C_N j k l)))
                (f1JetProd N N N (f1JetExtend N (φ0 i j) (U_N j l))
                  (f1JetExp N (f1JetNeg N (B_N i l)))))
              (f1JetProd N (N + (2 * N + N)) (2 * N)
                (f1JetProd N N (2 * N + N) (U_N i j) (f1JetExtend N (φ0 i j) (C_N j k l)))
                (f1JetProd N N N (f1JetExtend N (φ0 i j) (U_N j l))
                  (f1JetExp N (f1JetNeg N (B_N i l))))) := by
            intro x z hz
            have h1 := s1JetProd_order_indep N h4.1 (le_refl (N : ℤ))
              (by omega : (0 : ℤ) ≤ 2 * N + N) hUij hφCjkl_a
            have h2 := s1JetProd_order_indep N h4.1
              (by omega : (N : ℤ) + 0 ≤ N + (2 * N + N)) (le_refl (2 * (N : ℤ)))
              (s1JetAna_prod h4.1 h4.2.1 hUij hφCjkl_a) hjl_il_a x z hz
            exact h2.symm.trans (s1JetProd_congr N h4.1 (N + (2 * N + N)) (2 * N)
              (fun a1 a2 ha2 => (h1 a1 a2 ha2).symm) (fun _ _ _ => rfl) x z hz)
          rw [hlift0 d q hq,
            s1JetProd_assoc N h4.1 h4.2.1 hUij
              (s1JetAna_of_le (by omega : (0 : ℤ) ≤ 2 * N + N) hφCjkl_a) hjl_il_a d q hq]
          have hmid2 : f1JetEqOn N (O4 i j k l)
              (f1JetProd N (2 * N + N) (2 * N) (f1JetExtend N (φ0 i j) (C_N j k l))
                (f1JetProd N N N (f1JetExtend N (φ0 i j) (U_N j l))
                  (f1JetExp N (f1JetNeg N (B_N i l)))))
              (f1JetProd N N (2 * N) (f1JetExtend N (φ0 i j) (U_N j k))
                (f1JetProd N N N (f1JetExtend N (φ0 i k) (U_N k l))
                  (f1JetExp N (f1JetNeg N (B_N i l))))) := by
            intro x z hz
            rw [s1JetProd_congr N h4.1 (2 * N + N) (2 * N) hφCjkl_exp (fun _ _ _ => rfl) x z hz]
            have hjk_kl_a : s1JetAna N (2 * N) (O4 i j k l)
                (f1JetProd N N N (f1JetExtend N (φ0 i j) (U_N j k)) (f1JetExtend N (φ0 i k) (U_N k l))) := by
              have h := s1JetAna_prod h4.1 h4.2.1 hφUjk hφUkl; rwa [h2N] at h
            rw [s1JetProd_assoc N h4.1 h4.2.1 hjk_kl_a hφUjln hjl_il_a x z hz]
            have hcanc2 : f1JetEqOn N (O4 i j k l)
                (f1JetProd N N (2 * N) (f1JetExtend N (φ0 i j) (f1JetExp N (f1JetNeg N (B_N j l))))
                  (f1JetProd N N N (f1JetExtend N (φ0 i j) (U_N j l))
                    (f1JetExp N (f1JetNeg N (B_N i l)))))
                (f1JetExp N (f1JetNeg N (B_N i l))) := by
              intro a1 a2 ha2
              rw [← h2N, ← s1JetProd_assoc N h4.1 h4.2.1 hφUjln hφUjl hUiln a1 a2 ha2]
              have h1' : f1JetEqOn N (O4 i j k l)
                  (f1JetProd N N N (f1JetExtend N (φ0 i j) (f1JetExp N (f1JetNeg N (B_N j l))))
                    (f1JetExtend N (φ0 i j) (U_N j l))) (f1JetOne N) := by
                intro b1 b2 hb2
                have hprod := s1JetExtend_prod N (hφ_O i j l) (hUn_ana j l) (hU_ana j l) b1 b2 (h4.2.2.2.2 hb2)
                have hinv := s1JetExtend_congr N (hφ_O i j l)
                  (s1JetExp_inv_left N (hO_oc j l).1 (hO_oc j l).2.1 (hB_props N j l).1 (hB_props N j l).2.1)
                  b1 b2 (h4.2.2.2.2 hb2)
                have hone := s1JetExtend_one N (hφ_O i j l) b1 b2 (h4.2.2.2.2 hb2)
                exact (hprod.symm.trans hinv).trans hone
              rw [s1JetProd_congr N h4.1 (N + N) N h1' (fun _ _ _ => rfl) a1 a2 ha2,
                s1JetProd_order_indep N h4.1 (by omega : (0 : ℤ) ≤ N + N) (le_refl (N : ℤ))
                  (s1JetAna_one N h4.1 h4.2.1) hUiln a1 a2 ha2,
                s1JetProd_one_left N h4.1 h4.2.1 N hUiln a1 a2 ha2]
            rw [s1JetProd_congr N h4.1 (2 * N) (N + 2 * N) (fun _ _ _ => rfl) hcanc2 x z hz,
              s1JetProd_order_indep N h4.1 (le_refl (2 * (N : ℤ))) (by omega : (N : ℤ) ≤ N + 2 * N)
                hjk_kl_a hUiln x z hz,
              ← h2N, s1JetProd_assoc N h4.1 h4.2.1 hφUjk hφUkl hUiln x z hz]
          rw [s1JetProd_congr N h4.1 N ((2 * N + N) + 2 * N) (fun _ _ _ => rfl) hmid2 d q hq,
            s1JetProd_order_indep N h4.1 (le_refl (N : ℤ)) (by omega : (N : ℤ) + 2 * N ≤ (2 * N + N) + 2 * N)
              hUij (s1JetAna_prod h4.1 h4.2.1 hφUjk h34a) d q hq,
            ← s1JetProd_assoc N h4.1 h4.2.1 hUij hφUjk h34a d q hq, h2N]
        intro d q hq; exact (hLHS_red d q hq).trans (hRHS_red d q hq).symm
    refine ⟨hDescent, hU_unit, ?_⟩
    -- Inverse orientation when φ0_ij(B_ji) = -B_ij on O3 i j i
    intro i j hinvB
    have h3 := hO3_oc i j i
    have hBii_zero : f1JetEqOn N (O i i) (B_N i i) (fun _ _ _ => 0) := by
      rw [s1JetEqOn_iff_coeff]; intro r hr d q hq
      have hz0 : f1JetCoeff N r (fun _ _ _ => 0) d q.1 q.2 = 0 := by unfold f1JetCoeff; simp
      rw [hz0, s1JetCoeff_ofCoeffs N r hr]
      split_ifs
      · rfl
      · -- Hlog i i r = 0 on O i i => f1SkewLift (Hlog i i r) = 0 on O i i!
        unfold f1OfDrop; split_ifs with hd
        · have hneg_zero : ∀ r₁ : ℕ, Set.EqOn (f1NegMom (f1Piece (f1DropQ0 (Hlog i i r)) r₁))
              (fun _ => 0) (O i i) := by
            intro r₁ z hz
            cases r₁ with
            | zero => exact hHlogDiag i r (z.1, -z.2) (s1NegMom_mem (hO_oc i i).2.1 hz)
            | succ _ => rfl
          unfold f1SkewLift f1DropAdjoint
          have hsum0 : ∑ k ∈ Finset.range ((1 - d).toNat + 1),
              f1MultiSum ((1 - d).toNat - k) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
                f1IterP α (f1IterY α (f1NegMom (f1Piece (f1DropQ0 (Hlog i i r)) k))) (q.1, q.2)) = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            unfold f1MultiSum
            refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
            dsimp only
            let α : Fin 3 → ℕ := ![a0, a1, (1 - d).toNat - k - a0 - a1]
            have hiter := s1IterP_congr α (hO_oc i i).1 (s1IterY_congr α (hO_oc i i).1 (hneg_zero k)) hq
            have hY0 : f1IterY α (fun _ => (0 : ℂ)) = fun _ => 0 := by
              ext z; rw [s1IterY_const]; split_ifs <;> rfl
            dsimp only [α] at hiter hY0
            rw [hiter, hY0, s1IterP_const]; split_ifs <;> ring
          have hq0 : f1DropQ0 (Hlog i i r) (1 - d).toNat q.1 q.2 = 0 := by
            unfold f1DropQ0; split_ifs
            · exact hHlogDiag i r q hq
            · rfl
          rw [hq0, hsum0]; ring
        · rfl
    have hUii_one : f1JetEqOn N (O i i) (U_N i i) (f1JetOne N) := by
      have hpow0 : ∀ k ≥ 1, f1JetEqOn N (O i i) (f1JetPow N 1 (B_N i i) k) (fun _ _ _ => 0) := by
        intro k hk; cases k with
        | zero => omega
        | succ k' =>
          intro d q hq
          change f1JetProd N 1 ((k' : ℤ) * 1) (B_N i i) (f1JetPow N 1 (B_N i i) k') d q.1 q.2 = 0
          rw [s1JetProd_congr N (hO_oc i i).1 1 ((k' : ℤ) * 1) hBii_zero (fun _ _ _ => rfl) d q hq]
          exact s1JetProd_zero_left N (hO_oc i i).1 (hO_oc i i).2.1 1 ((k' : ℤ) * 1) _ d q hq
      intro d q hq; unfold U_N f1JetExp
      rw [Finset.sum_eq_single 0]
      · simp [f1JetPow]
      · intro k _ hk0; rw [hpow0 k (by omega) d q hq, smul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) hnot
    have hUii_neg_one : f1JetEqOn N (O i i) (f1JetExp N (f1JetNeg N (B_N i i))) (f1JetOne N) := by
      have hneg0 : f1JetEqOn N (O i i) (f1JetNeg N (B_N i i)) (fun _ _ _ => 0) := by
        intro d q hq; unfold f1JetNeg; rw [hBii_zero d q hq, neg_zero]
      have hpow0 : ∀ k ≥ 1, f1JetEqOn N (O i i) (f1JetPow N 1 (f1JetNeg N (B_N i i)) k) (fun _ _ _ => 0) := by
        intro k hk; cases k with
        | zero => omega
        | succ k' =>
          intro d q hq
          change f1JetProd N 1 ((k' : ℤ) * 1) (f1JetNeg N (B_N i i)) (f1JetPow N 1 (f1JetNeg N (B_N i i)) k') d q.1 q.2 = 0
          rw [s1JetProd_congr N (hO_oc i i).1 1 ((k' : ℤ) * 1) hneg0 (fun _ _ _ => rfl) d q hq]
          exact s1JetProd_zero_left N (hO_oc i i).1 (hO_oc i i).2.1 1 ((k' : ℤ) * 1) _ d q hq
      intro d q hq; unfold f1JetExp
      rw [Finset.sum_eq_single 0]
      · simp [f1JetPow]
      · intro k _ hk0; rw [hpow0 k (by omega) d q hq, smul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) hnot
    have hCiji : f1JetEqOn N (O3 i j i) (C_N i j i) (f1JetOne N) := by
      have hExpBji : f1JetEqOn N (O3 i j i) (f1JetExtend N (φ0 i j) (U_N j i))
          (f1JetExp N (f1JetNeg N (B_N i j))) := by
        have h1 := s1JetExtend_exp N (hO_oc j i).1 (hO_oc j i).2.1 h3.1 (hφ_O i j i)
          (hB_props N j i).1 (hB_props N j i).2.1
        intro d q hq
        rw [h1 d q hq]; unfold f1JetExp
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        have hpow : ∀ m : ℕ, f1JetEqOn N (O3 i j i)
            (f1JetPow N 1 (f1JetExtend N (φ0 i j) (B_N j i)) m)
            (f1JetPow N 1 (f1JetNeg N (B_N i j)) m) := by
          intro m; induction m with
          | zero => intro _ _ _; rfl
          | succ m ihm => exact s1JetProd_congr N h3.1 1 ((m : ℤ) * 1) hinvB ihm
        exact hpow k d q hq
      intro d q hq
      unfold C_N f1FiniteTripleUnit
      have hUij := hJetAna_sub h3.2.2.1 h3.1 h3.2.1 (hU_ana i j)
      have hUijn := hJetAna_sub h3.2.2.1 h3.1 h3.2.1 (hUn_ana i j)
      have hprod1 : f1JetEqOn N (O3 i j i)
          (f1JetProd N N N (U_N i j) (f1JetExtend N (φ0 i j) (U_N j i))) (f1JetOne N) := by
        intro x z hz
        rw [s1JetProd_congr N h3.1 N N (fun _ _ _ => rfl) hExpBji x z hz]
        exact s1JetExp_inv_right N (hO_oc i j).1 (hO_oc i j).2.1 (hB_props N i j).1
          (hB_props N i j).2.1 x z (h3.2.2.1 hz)
      rw [s1JetProd_congr N h3.1 (2 * N) N hprod1 (fun x z hz => hUii_neg_one x z (h3.2.2.2 hz)) d q hq,
        s1JetProd_order_indep N h3.1 (by omega : (0 : ℤ) ≤ 2 * N) (Nat.cast_nonneg N)
          (s1JetAna_one N h3.1 h3.2.1) (s1JetAna_one N h3.1 h3.2.1) d q hq,
        s1JetProd_one_left N h3.1 h3.2.1 0 (s1JetAna_one N h3.1 h3.2.1) d q hq]
    refine ⟨?_, hCiji⟩
    intro m P hP d q hq
    have htri := hDescent.2.2.2.2.1 i j i m P hP d q hq
    change φ_N i j m (φ_N j i m P) d q.1 q.2 = P d q.1 q.2
    rw [htri]
    have hφii_P : f1JetEqOn N (O i i) (φ_N i i m P) P := by
      have hExt : f1JetEqOn N (O i i) (f1JetExtend N (φ0 i i) P) P := by
        rw [s1JetEqOn_iff_coeff]; intro r hr; rw [s1JetCoeff_extend N r hr]; exact hφ_id i _
      intro x z hz
      unfold φ_N f1FiniteOverlapMap f1JetAd
      have hPa := hJetAna_sub (hO_oc i i).2.2 (hO_oc i i).1 (hO_oc i i).2.1 hP
      rw [s1JetProd_congr N (hO_oc i i).1 (N + m) N
        (fun a1 a2 ha2 => (s1JetProd_congr N (hO_oc i i).1 N m hUii_one hExt a1 a2 ha2).trans
          ((s1JetProd_order_indep N (hO_oc i i).1 (Nat.cast_nonneg N) (le_refl m)
            (s1JetAna_one N (hO_oc i i).1 (hO_oc i i).2.1) hPa a1 a2 ha2).trans
            (s1JetProd_one_left N (hO_oc i i).1 (hO_oc i i).2.1 m hPa a1 a2 ha2)))
        hUii_neg_one x z hz,
        s1JetProd_order_indep N (hO_oc i i).1 (by omega : m ≤ N + m) (Nat.cast_nonneg N)
          hPa (s1JetAna_one N (hO_oc i i).1 (hO_oc i i).2.1) x z hz,
        s1JetProd_one_right N (hO_oc i i).1 (hO_oc i i).2.1 m hPa x z hz]
    have hPa := hJetAna_sub (h3.2.2.2.trans (hO_oc i i).2.2) h3.1 h3.2.1 hP
    have hCadj1 : f1JetEqOn N (O3 i j i) (f1JetAdjoint N 0 (C_N i j i)) (f1JetOne N) := by
      rw [s1JetEqOn_iff_coeff]; intro r hr x z hz
      rw [s1JetCoeff_adjoint N r hr,
        s1ZAdjoint_congr h3.1 h3.2.1 0 ((s1JetEqOn_iff_coeff N).mp hCiji r hr) x z hz,
        s1JetCoeff_one N r hr]
      split_ifs
      · have h1 : f1ToDrop 0 f1ZOne = f1DropOne := by
          ext l y v; unfold f1ToDrop f1ZOne f1OfDrop f1DropOne
          rw [ite_eq_left (by omega : (0 : ℤ) - (l : ℤ) ≤ 0)]
          have hsub : ((0 : ℤ) - (0 - (l : ℤ))).toNat = l := by omega
          rw [hsub]
        unfold f1ZAdjoint f1OfDrop
        conv_rhs => unfold f1ZOne f1OfDrop
        split_ifs with hd
        · rw [h1]; exact s1DropAdjoint_one (0 - x).toNat z
        · rfl
      · have h0 := s1ZAdjoint_smul 0 h3.1 h3.2.1 0 (P := f1ZZero)
          (fun l => ((s1ZIsAnalytic_zero h3.1 h3.2.1 0).2.2.2.1 l).1) x z hz
        have hsm : f1ZSmul 0 f1ZZero = f1ZZero := by ext p1 p2 p3; simp [f1ZSmul, f1ZZero]
        rw [hsm] at h0; simpa [f1ZSmul, f1ZZero] using h0
    unfold f1JetAd
    rw [s1JetProd_congr N h3.1 (0 + m) 0
      (fun a1 a2 ha2 => (s1JetProd_congr N h3.1 0 m hCiji (fun b1 b2 hb2 => hφii_P b1 b2 (h3.2.2.2 hb2)) a1 a2 ha2).trans
        (s1JetProd_one_left N h3.1 h3.2.1 m hPa a1 a2 ha2))
      hCadj1 d q hq,
      zero_add, s1JetProd_one_right N h3.1 h3.2.1 m hPa d q hq]
  · -- Part 2: Exact commutation with amplitude truncation N + 1 → N
    intro N
    let B_lo : ι → ι → F1JetSym N := fun u v =>
      f1JetOfCoeffs N fun r =>
        if r = 0 then f1ZZero else f1OfDrop 1 (f1SkewLift (Hlog u v r))
    let B_hi : ι → ι → F1JetSym (N + 1) := fun u v =>
      f1JetOfCoeffs (N + 1) fun r =>
        if r = 0 then f1ZZero else f1OfDrop 1 (f1SkewLift (Hlog u v r))
    have hB_tr : ∀ i j, f1JetTrunc N (B_hi i j) = B_lo i j := by
      intro i j
      have h : f1JetEqOn N Set.univ (f1JetTrunc N (B_hi i j)) (B_lo i j) := by
        rw [s1JetEqOn_iff_coeff]; intro r hr
        rw [s1JetCoeff_trunc N r hr, s1JetCoeff_ofCoeffs (N + 1) r (by omega),
          s1JetCoeff_ofCoeffs N r hr]
        intro _ _ _; rfl
      ext d y p; exact h d (y, p) trivial
    have hExp_tr : ∀ i j, f1JetEqOn N (O i j) (f1JetTrunc N (f1JetExp (N + 1) (B_hi i j)))
        (f1JetExp N (B_lo i j)) := by
      intro i j
      have h := s1JetTrunc_exp N (hO_oc i j).1 (hO_oc i j).2.1
        (hB_props (N + 1) i j).1 (hB_props (N + 1) i j).2.1
      rwa [hB_tr i j] at h
    have hExpN_tr : ∀ i j, f1JetEqOn N (O i j)
        (f1JetTrunc N (f1JetExp (N + 1) (f1JetNeg (N + 1) (B_hi i j))))
        (f1JetExp N (f1JetNeg N (B_lo i j))) := by
      intro i j
      have h := s1JetTrunc_exp N (hO_oc i j).1 (hO_oc i j).2.1
        (s1JetAna_neg (hB_props (N + 1) i j).1)
        (fun d q hq => by rw [s1JetCoeff_neg]; simp [f1ZSmul, (hB_props (N + 1) i j).2.1 d q hq])
      rwa [s1JetTrunc_neg, hB_tr i j] at h
    refine ⟨hExp_tr, ?_, ?_⟩
    · intro i j m P hP d q hq
      have hO := hO_oc i j
      unfold f1FiniteOverlapMap f1JetAd
      rw [s1JetTrunc_prod, s1JetTrunc_prod, s1JetTrunc_extend]
      have h1 : f1JetEqOn N (O i j)
          (f1JetProd N (N + 1 : ℕ) m (f1JetTrunc N (f1JetExp (N + 1) (B_hi i j)))
            (f1JetExtend N (φ0 i j) (f1JetTrunc N P)))
          (f1JetProd N N m (f1JetExp N (B_lo i j)) (f1JetExtend N (φ0 i j) (f1JetTrunc N P))) := by
        intro x z hz
        rw [s1JetProd_congr N hO.1 (N + 1 : ℕ) m (hExp_tr i j) (fun _ _ _ => rfl) x z hz]
        have hPtr : s1JetAna N m (U j) (f1JetTrunc N P) := fun r hr => by
          rw [s1JetCoeff_trunc N r hr]; exact hP r (by omega)
        exact s1JetProd_order_indep N hO.1 (by omega : (N : ℤ) ≤ ((N + 1 : ℕ) : ℤ)) (le_refl m)
          (s1JetExp_ana N hO.1 hO.2.1 (hB_props N i j).1 (hB_props N i j).2.1)
          (s1JetExtend_ana N m (hφ_U i j) hPtr) x z hz
      rw [s1JetProd_congr N hO.1 ((N + 1 : ℕ) + m) (N + 1 : ℕ) h1 (hExpN_tr i j) d q hq]
      have hPtr : s1JetAna N m (U j) (f1JetTrunc N P) := fun r hr => by
        rw [s1JetCoeff_trunc N r hr]; exact hP r (by omega)
      exact s1JetProd_order_indep N hO.1 (by omega : (N : ℤ) + m ≤ ((N + 1 : ℕ) : ℤ) + m)
        (by omega : (N : ℤ) ≤ ((N + 1 : ℕ) : ℤ))
        (s1JetAna_prod hO.1 hO.2.1 (s1JetExp_ana N hO.1 hO.2.1 (hB_props N i j).1 (hB_props N i j).2.1)
          (s1JetExtend_ana N m (hφ_U i j) hPtr))
        (s1JetExp_ana N hO.1 hO.2.1 (s1JetAna_neg (hB_props N i j).1)
          (fun x z hz => by rw [s1JetCoeff_neg]; simp [f1ZSmul, (hB_props N i j).2.1 x z hz])) d q hq
    · intro i j k d q hq
      have h3 := hO3_oc i j k
      unfold f1FiniteTripleUnit
      rw [s1JetTrunc_prod, s1JetTrunc_prod, s1JetTrunc_extend]
      have hUij := hJetAna_sub h3.2.2.1 h3.1 h3.2.1
        (s1JetExp_ana N (hO_oc i j).1 (hO_oc i j).2.1 (hB_props N i j).1 (hB_props N i j).2.1)
      have hφUjk := s1JetExtend_ana N N (hφ_O i j k)
        (s1JetExp_ana N (hO_oc j k).1 (hO_oc j k).2.1 (hB_props N j k).1 (hB_props N j k).2.1)
      have hUikn := hJetAna_sub h3.2.2.2 h3.1 h3.2.1
        (s1JetExp_ana N (hO_oc i k).1 (hO_oc i k).2.1 (s1JetAna_neg (hB_props N i k).1)
          (fun x z hz => by rw [s1JetCoeff_neg]; simp [f1ZSmul, (hB_props N i k).2.1 x z hz]))
      have h1 : f1JetEqOn N (O3 i j k)
          (f1JetProd N (N + 1 : ℕ) (N + 1 : ℕ) (f1JetTrunc N (f1JetExp (N + 1) (B_hi i j)))
            (f1JetExtend N (φ0 i j) (f1JetTrunc N (f1JetExp (N + 1) (B_hi j k)))))
          (f1JetProd N N N (f1JetExp N (B_lo i j)) (f1JetExtend N (φ0 i j) (f1JetExp N (B_lo j k)))) := by
        intro x z hz
        rw [s1JetProd_congr N h3.1 (N + 1 : ℕ) (N + 1 : ℕ)
          (fun a1 a2 ha2 => hExp_tr i j a1 a2 (h3.2.2.1 ha2))
          (s1JetExtend_congr N (hφ_O i j k) (hExp_tr j k)) x z hz]
        exact s1JetProd_order_indep N h3.1 (by omega : (N : ℤ) ≤ ((N + 1 : ℕ) : ℤ))
          (by omega : (N : ℤ) ≤ ((N + 1 : ℕ) : ℤ)) hUij hφUjk x z hz
      rw [s1JetProd_congr N h3.1 (2 * ((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ) h1
        (fun a1 a2 ha2 => hExpN_tr i k a1 a2 (h3.2.2.2 ha2)) d q hq]
      have h2N : (N : ℤ) + (N : ℤ) = 2 * (N : ℤ) := by ring
      have h12a : s1JetAna N (2 * N) (O3 i j k)
          (f1JetProd N N N (f1JetExp N (B_lo i j)) (f1JetExtend N (φ0 i j) (f1JetExp N (B_lo j k)))) := by
        have h := s1JetAna_prod h3.1 h3.2.1 hUij hφUjk; rwa [h2N] at h
      exact s1JetProd_order_indep N h3.1 (by omega : 2 * (N : ℤ) ≤ 2 * ((N + 1 : ℕ) : ℤ))
        (by omega : (N : ℤ) ≤ ((N + 1 : ℕ) : ℤ)) h12a hUikn d q hq

end S1ThmF1

/-- Concrete 2-chart non-vacuity witness for Theorem F.1 with genuinely nonzero Hamiltonian log
`Hlog false true 1 q = q.1 0 * q.2 0`. -/
private theorem s1ThmF1_witness :
    ∃ (U : Bool → Set F1PhasePt) (O : Bool → Bool → Set F1PhasePt)
      (O3 : Bool → Bool → Bool → Set F1PhasePt) (O4 : Bool → Bool → Bool → Bool → Set F1PhasePt)
      (φ0 : Bool → Bool → F1ZSym → F1ZSym) (E0 : Bool → Bool → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (Hlog : Bool → Bool → ℕ → F1PhasePt → ℂ),
      f1IsRefHalfDensityAtlas U O O3 O4 φ0 E0 ∧
      (∀ i j k, AnalyticOnNhd ℂ (Hlog i j k) (O i j) ∧ f1IsHomog 1 (O i j) (Hlog i j k)) ∧
      (∀ i j, ∀ q ∈ O i j, Hlog i j 0 q = 0) ∧
      (∀ i k, ∀ q ∈ O i i, Hlog i i k q = 0) ∧
      (∀ (N : ℕ) (i j k : Bool) (a : Fin 3),
        let H_N : Bool → Bool → F1PhasePt → Amplitude.JetAlgebra N := fun u v q =>
          ∑ r ∈ Finset.range (N + 1),
            (if r = 0 then (0 : ℂ) else Hlog u v r q) • (Amplitude.parameter N) ^ r
        let E_ijHjk : F1PhasePt → Amplitude.JetAlgebra N :=
          f1JetExtendScalar N (E0 i j) (H_N j k)
        let ya : F1PhasePt → Amplitude.JetAlgebra N := fun q => (q.1 a) • (1 : Amplitude.JetAlgebra N)
        ∀ q ∈ O3 i j k,
          f1JetClassicalExp N (H_N i j)
            (f1JetClassicalExp N E_ijHjk
              (f1JetClassicalExp N (fun w => -H_N i k w) ya)) q = ya q) ∧
      (∃ q ∈ O false true, Hlog false true 1 q ≠ 0) := by
  let sgn : Bool → Bool → ℂ := fun i j =>
    match i, j with
    | false, true => 1
    | true, false => -1
    | _, _ => 0
  let Hlog : Bool → Bool → ℕ → F1PhasePt → ℂ := fun i j k q =>
    if k = 1 then sgn i j * (q.1 0 * q.2 0) else 0
  refine ⟨fun _ => f1ConicSector, fun _ _ => f1ConicSector, fun _ _ _ => f1ConicSector,
    fun _ _ _ _ => f1ConicSector, fun _ _ => id, fun _ _ => id, Hlog, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Reference atlas on f1ConicSector with φ0 = id, E0 = id
    have hOpen : IsOpen f1ConicSector :=
      isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
    have hConic : f1IsConic f1ConicSector := fun q hq c hc => by
      change c * q.2 0 ≠ 0; exact mul_ne_zero hc hq
    have hLoc : f1IsLocalOpMap f1ConicSector f1ConicSector id id :=
      ⟨fun _ _ h => h, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
        fun _ _ h => ⟨h, fun _ _ => rfl⟩, fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
    exact ⟨fun _ => ⟨hOpen, hConic⟩, fun _ _ => ⟨hOpen, hConic, subset_rfl⟩,
      fun _ _ _ => ⟨hOpen, hConic, subset_rfl, subset_rfl⟩,
      fun _ _ _ _ => ⟨hOpen, hConic, subset_rfl, subset_rfl, subset_rfl⟩,
      fun _ _ => hLoc, fun _ _ _ => hLoc, fun _ _ _ _ => hLoc,
      fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl,
      fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  · -- Analyticity & degree-1 homogeneity of Hlog i j k
    intro i j k
    by_cases hk : k = 1
    · subst hk
      constructor
      · intro q _
        have hy0 : AnalyticAt ℂ (fun z : F1PhasePt => z.1 0) q :=
          ((ContinuousLinearMap.proj (R := ℂ) 0).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
        have hp0 : AnalyticAt ℂ (fun z : F1PhasePt => z.2 0) q :=
          ((ContinuousLinearMap.proj (R := ℂ) 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
        exact analyticAt_const.mul (hy0.mul hp0)
      · intro q _ c _
        simp only [Hlog, ite_true, Pi.smul_apply, smul_eq_mul, zpow_one]; ring
    · have h0 : Hlog i j k = fun _ => 0 := by ext q; simp [Hlog, hk]
      rw [h0]
      exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
  · intro i j q _; simp [Hlog]
  · intro i k q _; cases i <;> simp [Hlog, sgn]
  · -- Classical contact cocycle for ALL N, i, j, k, a!
    intro N i j k a H_N E_ijHjk ya q _
    let expA : ℂ → Amplitude.JetAlgebra N := fun c =>
      ∑ r ∈ Finset.range (N + 1), (((r.factorial : ℂ))⁻¹ * c ^ r) • (Amplitude.parameter N) ^ r
    let Hc : ℂ → F1PhasePt → Amplitude.JetAlgebra N := fun c z =>
      ∑ r ∈ Finset.range (N + 1),
        (if r = 1 then c * (z.1 0 * z.2 0) else 0) • (Amplitude.parameter N) ^ r
    -- Helper: Poisson step of Hc c on (fun z => (z.1 a) • v)
    have hstep : ∀ (c : ℂ) (v : Amplitude.JetAlgebra N),
        f1JetPoissonStep N (Hc c) (fun z => (z.1 a) • v) =
          if a = 0 then (fun z => (z.1 0) • ((c • Amplitude.parameter N) * v)) else fun _ => 0 := by
      intro c v
      ext z
      -- First compute {c y_0 p_0, d y_a} = if a = 0 then c * d * y_0 else 0
      have hpois : ∀ (c1 d1 : ℂ) (w : F1PhasePt),
          f1Poisson (fun u => c1 * (u.1 0 * u.2 0)) (fun u => d1 * u.1 a) w =
            if a = 0 then c1 * d1 * w.1 0 else 0 := by
        intro c1 d1 w
        have hy : ∀ l : Fin 3, HasFDerivAt (fun u : F1PhasePt => u.1 l)
            ((ContinuousLinearMap.proj (R := ℂ) l).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) w :=
          fun l => ((ContinuousLinearMap.proj (R := ℂ) l).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt
        have hp : ∀ l : Fin 3, HasFDerivAt (fun u : F1PhasePt => u.2 l)
            ((ContinuousLinearMap.proj (R := ℂ) l).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)) w :=
          fun l => ((ContinuousLinearMap.proj (R := ℂ) l).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt
        have hHfd := ((hy 0).fun_mul (hp 0)).const_mul c1
        have hGfd := (hy a).const_mul d1
        unfold f1Poisson
        have hterm : ∀ l : Fin 3,
            f1DP l (fun u => c1 * (u.1 0 * u.2 0)) w * f1DY l (fun u => d1 * u.1 a) w -
            f1DY l (fun u => c1 * (u.1 0 * u.2 0)) w * f1DP l (fun u => d1 * u.1 a) w =
            if l = 0 ∧ a = 0 then c1 * d1 * w.1 0 else 0 := by
          intro l
          have h1 : f1DP l (fun u => c1 * (u.1 0 * u.2 0)) w = if l = 0 then c1 * w.1 0 else 0 := by
            change fderiv ℂ (fun u : F1PhasePt => c1 * (u.1 0 * u.2 0)) w (s1DirP l) = _
            rw [hHfd.fderiv]
            simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
              ContinuousLinearMap.coe_snd', s1DirP, Pi.zero_apply, smul_eq_mul, mul_zero,
              add_zero]
            by_cases hl : l = 0
            · subst hl; simp
            · rw [Pi.single_eq_of_ne (Ne.symm hl), mul_zero, mul_zero, ite_eq_right hl]
          have h2 : f1DY l (fun u => d1 * u.1 a) w = if l = a then d1 else 0 := by
            change fderiv ℂ (fun u : F1PhasePt => d1 * u.1 a) w (s1DirY l) = _
            rw [hGfd.fderiv]
            simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
              ContinuousLinearMap.coe_fst', s1DirY, smul_eq_mul]
            by_cases hla : l = a
            · subst hla; simp
            · rw [Pi.single_eq_of_ne (Ne.symm hla), mul_zero, ite_eq_right hla]
          have h3 : f1DP l (fun u => d1 * u.1 a) w = 0 := by
            change fderiv ℂ (fun u : F1PhasePt => d1 * u.1 a) w (s1DirP l) = 0
            rw [hGfd.fderiv]
            simp [s1DirP]
          rw [h1, h2, h3, mul_zero, sub_zero]
          by_cases hl0 : l = 0
          · subst hl0
            by_cases ha0 : a = 0
            · subst ha0; simp; ring
            · simp [ha0, Ne.symm ha0]
          · simp [hl0]
        rw [Finset.sum_congr rfl fun l _ => hterm l]
        by_cases ha0 : a = 0
        · subst ha0
          rw [ite_eq_left rfl, Finset.sum_eq_single 0]
          · simp
          · intro l _ hl0; simp [hl0]
          · intro hnot; exact absurd (Finset.mem_univ 0) hnot
        · rw [ite_eq_right (fun h => absurd h ha0)]
          exact Finset.sum_eq_zero fun l _ => by simp [ha0]
      -- Compute coeff of Hc c and (fun u => (u.1 a) • v)
      have hHc_coeff : ∀ r ≤ N, (fun u => (coefficientPolynomial N (Hc c u)).coeff r) =
          fun u => if r = 1 then c * (u.1 0 * u.2 0) else 0 := by
        intro r hr; ext u; unfold Hc
        rw [s1CoeffPoly_sum_param, Polynomial.finsetSum_coeff, Finset.sum_eq_single r]
        · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
        · intro s _ hsr; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hsr.symm]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) hnot
      have hv_coeff : ∀ r, (fun u : F1PhasePt => (coefficientPolynomial N ((u.1 a) • v)).coeff r) =
          fun u : F1PhasePt => (coefficientPolynomial N v).coeff r * u.1 a := by
        intro r; ext u; rw [map_smul, Polynomial.coeff_smul, smul_eq_mul, mul_comm]
      have hsum_val : f1JetPoissonStep N (Hc c) (fun u => (u.1 a) • v) z =
          if a = 0 then ∑ s ∈ Finset.range (N + 1),
            (if 1 ≤ s then c * (coefficientPolynomial N v).coeff (s - 1) * z.1 0 else 0) •
              (Amplitude.parameter N) ^ s
          else 0 := by
        unfold f1JetPoissonStep
        by_cases ha0 : a = 0
        · rw [ite_eq_left (ha0)]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hsN : s ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          congr 1
          by_cases hs1 : 1 ≤ s
          · rw [ite_eq_left (hs1), Finset.sum_eq_single 1]
            · rw [hHc_coeff 1 (by omega), hv_coeff (s - 1)]
              simp only [ite_true]
              rw [hpois, ite_eq_left ha0]
            · intro u hu hu1
              have huN : u ≤ N := by have := Finset.mem_range.mp hu; omega
              rw [hHc_coeff u huN]
              simp only [ite_eq_right hu1]
              have hz : (fun _ : F1PhasePt => (0 : ℂ)) = fun u => (0 : ℂ) * (u.1 0 * u.2 0) := by
                ext; ring
              rw [hv_coeff (s - u), hz, hpois]; simp
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · rw [ite_eq_right (fun h => absurd h hs1)]
            refine Finset.sum_eq_zero fun u hu => ?_
            have hu0 : u = 0 := by have := Finset.mem_range.mp hu; omega
            subst hu0
            rw [hHc_coeff 0 (Nat.zero_le N)]
            simp only [ite_eq_right (by decide : (0 : ℕ) ≠ 1)]
            have hz : (fun _ : F1PhasePt => (0 : ℂ)) = fun u => (0 : ℂ) * (u.1 0 * u.2 0) := by
              ext; ring
            rw [hv_coeff (s - 0), hz, hpois]; simp
        · rw [ite_eq_right (fun h => absurd h ha0)]
          refine Finset.sum_eq_zero fun s hs => ?_
          have hsN : s ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          have h0 : (∑ u ∈ Finset.range (s + 1),
              f1Poisson (fun w => (coefficientPolynomial N (Hc c w)).coeff u)
                (fun w => (coefficientPolynomial N ((w.1 a) • v)).coeff (s - u)) z) = 0 := by
            refine Finset.sum_eq_zero fun u hu => ?_
            have huN : u ≤ N := by have := Finset.mem_range.mp hu; omega
            rw [hHc_coeff u huN, hv_coeff (s - u)]
            by_cases hu1 : u = 1
            · subst hu1; simp only [ite_true, hpois, ha0, ite_false]
            · simp only [ite_eq_right hu1]
              have hz : (fun _ : F1PhasePt => (0 : ℂ)) = fun u => (0 : ℂ) * (u.1 0 * u.2 0) := by
                ext; ring
              rw [hz, hpois]; simp [ha0]
          rw [h0, zero_smul]
      rw [hsum_val]
      split_ifs with ha0
      · subst ha0
        -- Compare ∑_{s=1}^N (c * v_{s-1} * z.1 0) • ε^s with (z.1 0) • ((c • ε) * v)
        have hv_eq : v = ∑ r ∈ Finset.range (N + 1),
            ((coefficientPolynomial N v).coeff r) • (Amplitude.parameter N) ^ r := by
          have hrep := (coefficientPolynomial_represents N v).symm
          have hdeg := coefficientPolynomial_degree_lt N v
          have hlt : (coefficientPolynomial N v).natDegree < N + 1 := by
            by_cases hz : coefficientPolynomial N v = 0
            · rw [hz, Polynomial.natDegree_zero]; exact Nat.succ_pos N
            · exact (Polynomial.natDegree_lt_iff_degree_lt hz).mpr hdeg
          have hsum' : coefficientPolynomial N v = ∑ r ∈ Finset.range (N + 1),
              Polynomial.C ((coefficientPolynomial N v).coeff r) * Polynomial.X ^ r := by
            conv_lhs => rw [Polynomial.as_sum_range' (coefficientPolynomial N v) (N + 1) hlt]
            refine Finset.sum_congr rfl fun r _ => by rw [← Polynomial.C_mul_X_pow_eq_monomial]
          conv_lhs => rw [hrep, hsum']
          rw [map_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [map_mul, map_pow, Algebra.smul_def]; rfl
        dsimp only
        conv_rhs => rw [hv_eq, Finset.mul_sum, Finset.smul_sum]
        rw [Finset.sum_range_succ']
        simp only [show ¬ (1 ≤ 0) by decide, ite_false, zero_smul, add_zero]
        rw [Finset.sum_range_succ]
        have htop : (z.1 0) • ((c • Amplitude.parameter N) *
            ((coefficientPolynomial N v).coeff N • (Amplitude.parameter N) ^ N)) = 0 := by
          rw [smul_mul_assoc, mul_smul_comm, ← pow_succ', Amplitude.parameter_pow_succ,
            smul_zero, smul_zero, smul_zero]
        rw [htop, add_zero]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [show 1 ≤ s + 1 by omega, ite_true, Nat.add_sub_cancel]
        rw [smul_mul_assoc, mul_smul_comm, ← pow_succ', smul_smul, smul_smul]
        congr 1; ring
      · rfl
    have hcl_eval : ∀ (c : ℂ) (v : Amplitude.JetAlgebra N),
        f1JetClassicalExp N (Hc c) (fun z => (z.1 a) • v) =
          if a = 0 then (fun z => (z.1 0) • (expA c * v)) else fun z => (z.1 a) • v := by
      intro c v
      have hiter : ∀ m : ℕ, (f1JetPoissonStep N (Hc c))^[m] (fun z => (z.1 a) • v) =
          if a = 0 then (fun z => (z.1 0) • ((c • Amplitude.parameter N) ^ m * v))
          else (if m = 0 then (fun z => (z.1 a) • v) else fun _ => 0) := by
        intro m; induction m with
        | zero =>
          by_cases ha0 : a = 0
          · subst ha0; ext z; simp
          · ext z; simp [ha0]
        | succ m ihm =>
          rw [Function.iterate_succ_apply', ihm]
          by_cases ha0 : a = 0
          · subst ha0
            simp only [ite_true]
            rw [hstep c _, ite_eq_left rfl]
            ext z; congr 1; rw [pow_succ', mul_assoc]
          · simp only [ha0, ite_false]
            cases m with
            | zero => simp only [ite_true, hstep, ha0, ite_false]; rfl
            | succ m' =>
              simp only [Nat.succ_ne_zero, ite_false]
              ext z; unfold f1JetPoissonStep
              refine Finset.sum_eq_zero fun s _ => ?_
              have h0 : (∑ u ∈ Finset.range (s + 1),
                  f1Poisson (fun w => (coefficientPolynomial N (Hc c w)).coeff u)
                    (fun _ => (coefficientPolynomial N (0 : Amplitude.JetAlgebra N)).coeff (s - u)) z) = 0 := by
                refine Finset.sum_eq_zero fun u _ => ?_
                unfold f1Poisson
                refine Finset.sum_eq_zero fun l _ => ?_
                simp only [s1DY_eq_fun, s1DP_eq_fun, s1DirD_const]; ring
              rw [h0, zero_smul]
      ext z; unfold f1JetClassicalExp
      by_cases ha0 : a = 0
      · subst ha0
        simp only [ite_true]
        have h1 : ∀ m ∈ Finset.range (N + 1),
            (((m.factorial : ℂ))⁻¹) • ((f1JetPoissonStep N (Hc c))^[m] (fun w => (w.1 0) • v) z) =
            (z.1 0) • (((((m.factorial : ℂ))⁻¹ * c ^ m) • (Amplitude.parameter N) ^ m) * v) := by
          intro m _
          rw [hiter m, ite_eq_left rfl, smul_pow, smul_comm, ← smul_mul_assoc, smul_smul]
        rw [Finset.sum_congr rfl h1, ← Finset.smul_sum, ← Finset.sum_mul]
      · simp only [ha0, ite_false]
        rw [Finset.sum_eq_single 0]
        · simp [hiter 0, ha0]
        · intro m _ hm0; rw [hiter m, ite_eq_right (fun h => absurd h ha0),
            ite_eq_right (fun h => absurd h hm0), smul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) hnot
    -- Now verify expA c1 * expA c2 = expA (c1 + c2) in JetAlgebra N
    have hexpA_mul : ∀ c1 c2 : ℂ, expA c1 * expA c2 = expA (c1 + c2) := by
      intro c1 c2
      unfold expA
      rw [Finset.sum_mul]
      have h1 : ∀ r1 ∈ Finset.range (N + 1),
          ((((r1.factorial : ℂ))⁻¹ * c1 ^ r1) • (Amplitude.parameter N) ^ r1) *
            (∑ r2 ∈ Finset.range (N + 1), (((r2.factorial : ℂ))⁻¹ * c2 ^ r2) • (Amplitude.parameter N) ^ r2) =
          ∑ r2 ∈ Finset.range (N + 1),
            ((((r1.factorial : ℂ))⁻¹ * c1 ^ r1) * (((r2.factorial : ℂ))⁻¹ * c2 ^ r2)) •
              (Amplitude.parameter N) ^ (r1 + r2) := by
        intro r1 _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r2 _ => ?_
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add]
      rw [Finset.sum_congr rfl h1]
      have hzero_hi : ∀ m, N < m → (Amplitude.parameter N) ^ m = 0 := by
        intro m hm
        have hsub : m = (N + 1) + (m - (N + 1)) := by omega
        rw [hsub, pow_add, Amplitude.parameter_pow_succ, zero_mul]
      have hsplit : ∀ r1 ∈ Finset.range (N + 1), ∀ r2 ∈ Finset.range (N + 1),
          ((((r1.factorial : ℂ))⁻¹ * c1 ^ r1) * (((r2.factorial : ℂ))⁻¹ * c2 ^ r2)) •
            (Amplitude.parameter N) ^ (r1 + r2) =
          ∑ m ∈ Finset.range (N + 1),
            if r1 + r2 = m then
              ((((r1.factorial : ℂ))⁻¹ * c1 ^ r1) * (((r2.factorial : ℂ))⁻¹ * c2 ^ r2)) •
                (Amplitude.parameter N) ^ m
            else 0 := by
        intro r1 _ r2 _
        by_cases hle : r1 + r2 ≤ N
        · rw [Finset.sum_eq_single (r1 + r2)]
          · simp
          · intro m _ hm; rw [ite_eq_right (fun h => absurd h.symm hm)]
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hnot
        · rw [hzero_hi (r1 + r2) (by omega), smul_zero]
          symm; exact Finset.sum_eq_zero fun m hm => ite_eq_right fun h => by
            have := Finset.mem_range.mp hm; omega
      rw [Finset.sum_congr rfl fun r1 h1' => Finset.sum_congr rfl fun r2 h2' => hsplit r1 h1' r2 h2']
      calc
        _ = ∑ r1 ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1), ∑ r2 ∈ Finset.range (N + 1),
              if r1 + r2 = m then
                ((((r1.factorial : ℂ))⁻¹ * c1 ^ r1) * (((r2.factorial : ℂ))⁻¹ * c2 ^ r2)) •
                  (Amplitude.parameter N) ^ m
              else 0 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ m ∈ Finset.range (N + 1), ∑ r1 ∈ Finset.range (N + 1), ∑ r2 ∈ Finset.range (N + 1),
              if r1 + r2 = m then
                ((((r1.factorial : ℂ))⁻¹ * c1 ^ r1) * (((r2.factorial : ℂ))⁻¹ * c2 ^ r2)) •
                  (Amplitude.parameter N) ^ m
              else 0 := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun m hm => ?_
            have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            have hcoll : ∀ r1 ∈ Finset.range (N + 1),
                (∑ r2 ∈ Finset.range (N + 1),
                  if r1 + r2 = m then
                    ((((r1.factorial : ℂ))⁻¹ * c1 ^ r1) * (((r2.factorial : ℂ))⁻¹ * c2 ^ r2)) •
                      (Amplitude.parameter N) ^ m
                  else 0) =
                if r1 ≤ m then
                  ((((r1.factorial : ℂ))⁻¹ * c1 ^ r1) * ((((m - r1).factorial : ℂ))⁻¹ * c2 ^ (m - r1))) •
                    (Amplitude.parameter N) ^ m
                else 0 := by
              intro r1 _
              by_cases hr1m : r1 ≤ m
              · rw [ite_eq_left (hr1m), Finset.sum_eq_single (m - r1)]
                · rw [ite_eq_left ((by omega))]
                · intro r2 _ hr2; rw [ite_eq_right (fun h => absurd (by omega) hr2)]
                · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
              · rw [ite_eq_right (fun h => absurd h hr1m)]
                exact Finset.sum_eq_zero fun r2 _ => ite_eq_right fun h => by omega
            rw [Finset.sum_congr rfl hcoll, ← Finset.sum_filter]
            have hfilt : (Finset.range (N + 1)).filter (· ≤ m) = Finset.range (m + 1) := by
              ext r1; simp only [Finset.mem_filter, Finset.mem_range]; omega
            rw [hfilt, ← Finset.sum_smul]
            congr 1
            have hfm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
            have hbm : (m.factorial : ℂ) * ∑ r1 ∈ Finset.range (m + 1),
                (((r1.factorial : ℂ))⁻¹ * c1 ^ r1) * ((((m - r1).factorial : ℂ))⁻¹ * c2 ^ (m - r1)) =
                (c1 + c2) ^ m := by
              rw [Finset.mul_sum, add_pow]
              refine Finset.sum_congr rfl fun r1 hr1 => ?_
              have hr1m : r1 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr1)
              have hf1 : (r1.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r1
              have hf2 : ((m - r1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m - r1)
              have hch : (m.choose r1 : ℂ) * (r1.factorial : ℂ) * ((m - r1).factorial : ℂ) =
                  (m.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hr1m
              field_simp [hf1, hf2]
              linear_combination c1 ^ r1 * c2 ^ (m - r1) * hch.symm
            apply mul_left_cancel₀ hfm
            rw [hbm, ← mul_assoc, mul_inv_cancel₀ hfm, one_mul]
    have hexpA_zero : expA 0 = 1 := by
      unfold expA; rw [Finset.sum_eq_single 0]
      · simp
      · intro r _ hr0; simp [zero_pow hr0]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) hnot
    -- Identify H_N u v = Hc (sgn u v), E_ijHjk = Hc (sgn j k), and -H_N i k = Hc (-sgn i k)
    have hH_eq : ∀ u v, H_N u v = Hc (sgn u v) := by
      intro u v; ext z; unfold H_N Hc Hlog
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1; by_cases hr0 : r = 0 <;> by_cases hr1 : r = 1 <;> simp [hr0, hr1]
    have hE_eq : E_ijHjk = Hc (sgn j k) := by
      ext z; unfold E_ijHjk f1JetExtendScalar
      rw [hH_eq j k]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      congr 1
      change (coefficientPolynomial N (Hc (sgn j k) z)).coeff r = _
      unfold Hc
      rw [s1CoeffPoly_sum_param, Polynomial.finsetSum_coeff, Finset.sum_eq_single r]
      · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
      · intro s _ hsr; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hsr.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hrN)) hnot
    have hNeg_eq : (fun w => -H_N i k w) = Hc (-sgn i k) := by
      ext z; rw [hH_eq i k]; unfold Hc; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs
      · rw [← neg_smul]; congr 1; ring
      · simp
    rw [hH_eq i j, hE_eq, hNeg_eq]
    have h3 : f1JetClassicalExp N (Hc (sgn i j))
        (f1JetClassicalExp N (Hc (sgn j k))
          (f1JetClassicalExp N (Hc (-sgn i k)) ya)) = ya := by
      by_cases ha0 : a = 0
      · subst ha0
        unfold ya
        rw [hcl_eval (-sgn i k) 1, ite_eq_left rfl, hcl_eval (sgn j k) _, ite_eq_left rfl,
          hcl_eval (sgn i j) _, ite_eq_left rfl]
        have hs : sgn i j + sgn j k + -sgn i k = 0 := by
          cases i <;> cases j <;> cases k <;> simp [sgn]
        ext z; congr 1
        rw [mul_one, ← mul_assoc, hexpA_mul, hexpA_mul, hs, hexpA_zero]
      · rw [hcl_eval (-sgn i k) 1, ite_eq_right (fun h => absurd h ha0),
          hcl_eval (sgn j k) 1, ite_eq_right (fun h => absurd h ha0),
          hcl_eval (sgn i j) 1, ite_eq_right (fun h => absurd h ha0)]
    exact congrFun h3 q
  · -- Nonzero witness point q = (1, 1) ∈ f1ConicSector
    refine ⟨(fun _ => 1, fun _ => 1), one_ne_zero, ?_⟩
    simp [Hlog, sgn]

/-- Proof of Appendix F.1 and Theorem F.1 from `T_f_1_local_model_v1` and `T_f_1_jet_bch_v1`. -/
theorem S_f_1_local_model_and_finite_descent_v1_v1
    (hLoc : T_f_1_local_model_v1)
    (hBch : T_f_1_jet_bch_v1) :
    T_f_1_local_model_and_finite_descent_v1 := by
  have : Fact T_f_1_local_model_v1 := ⟨hLoc⟩
  have : Fact T_f_1_jet_bch_v1 := ⟨hBch⟩
  rcases hLoc with ⟨h1a, h1b, h2, h3a, h3b, h4a, h4b, h4c, h4d, _, _, _⟩
  refine ⟨h1a, h1b, h2, h3a, h3b, h4a, h4b, h4c, h4d, ?_, s1ThmF1_witness⟩
  intro ι U O O3 O4 φ0 E0 Hlog hAtlas hHlog hHlog0 hHlogDiag hCocycle
  exact s1ThmF1_descent U O O3 O4 φ0 E0 Hlog hAtlas hHlog hHlog0 hHlogDiag hCocycle

end ProjectiveTwistorEinsteinGerms.Cards
