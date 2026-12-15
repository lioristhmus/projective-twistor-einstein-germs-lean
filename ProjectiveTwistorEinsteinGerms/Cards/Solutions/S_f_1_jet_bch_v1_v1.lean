module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_jet_bch_v1
public import ProjectiveTwistorEinsteinGerms.Amplitude.Truncation
public import Mathlib.Analysis.Calculus.FDeriv.Congr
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
# Proof of `T_f_1_jet_bch_v1` (`S_f_1_jet_bch_v1_v1`)

Finite-amplitude `F1JetSym N` operator algebra, exponentials `f1JetExp N`, adjoint action
`Ad(exp B) = exp(ad B)`, Duhamel-ODE Baker–Campbell–Hausdorff existence and exponential
injectivity on `ε F_1 ⊗ A_N`, and homomorphism laws for `f1JetExtend N` and `f1JetTrunc N`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators
open Amplitude

private def s1DirY (i : Fin 3) : F1PhasePt := (Pi.single i 1, 0)
private def s1DirP (i : Fin 3) : F1PhasePt := (0, Pi.single i 1)
private def s1DirD (v : F1PhasePt) (f : F1PhasePt → ℂ) (q : F1PhasePt) : ℂ := fderiv ℂ f q v
private theorem s1DY_eq_fun (i : Fin 3) : f1DY i = s1DirD (s1DirY i) := rfl
private theorem s1DP_eq_fun (i : Fin 3) : f1DP i = s1DirD (s1DirP i) := rfl

private theorem s1DirD_congr (v : F1PhasePt) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) {q : F1PhasePt} (hq : q ∈ U) :
    s1DirD v f q = s1DirD v g q := by
  unfold s1DirD
  rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hU.mem_nhds hq) fun z hz => hfg hz)]

private theorem s1Sum_fin_eq {k m : ℕ} (hm : m ≤ k) (F : Fin (k + 1) → ℂ) :
    (∑ u : Fin (k + 1), if u.1 = m then F u else 0) = F ⟨m, Nat.lt_succ_of_le hm⟩ := by
  rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_of_le hm⟩]
  · simp
  · intro u _ hu; rw [ite_eq_right (fun h => absurd (Fin.ext h) hu)]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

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


/-- Pascal alternating sum identity `∑_{m=0}^b (-1)^m C(n + 1, m) = (-1)^b C(n, b)`. -/
private theorem s1Alt_choose_sum (n b : ℕ) :
    ∑ m ∈ Finset.range (b + 1), (-1 : ℂ) ^ m * ((n + 1).choose m : ℂ) =
      (-1 : ℂ) ^ b * (n.choose b : ℂ) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

private theorem s1JetPoissonStep_def (N : ℕ) (H f : F1PhasePt → Amplitude.JetAlgebra N) (q : F1PhasePt) :
    f1JetPoissonStep N H f q =
      ∑ r ∈ Finset.range (N + 1),
        (∑ k ∈ Finset.range (r + 1),
          f1Poisson (fun z => (coefficientPolynomial N (H z)).coeff k)
            (fun z => (coefficientPolynomial N (f z)).coeff (r - k)) q) •
          (Amplitude.parameter N) ^ r := rfl

section S1JetBch

variable [hLoc : Fact T_f_1_local_model_v1]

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

private theorem s1DropAdjoint_one (k : ℕ) (q : F1PhasePt) :
    f1DropAdjoint f1DropOne k q.1 q.2 = f1DropOne k q.1 q.2 :=
  hLoc.out.2.2.2.2.2.2.2.2.2.1.2.2.2.2 k q

private theorem s1ZIsAnalytic_zero {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) (m : ℤ) :
    f1ZIsAnalytic m U f1ZZero :=
  hLoc.out.2.2.2.2.2.2.2.2.2.2.1.1 U hU hUc m

private theorem s1ZIsAnalytic_one {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) :
    f1ZIsAnalytic 0 U f1ZOne :=
  hLoc.out.2.2.2.2.2.2.2.2.2.2.1.2.1 U hU hUc

private theorem s1ZIsAnalytic_of_le {U : Set F1PhasePt} {m m' : ℤ} (hm : m ≤ m') {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) : f1ZIsAnalytic m' U P :=
  hLoc.out.2.2.2.2.2.2.2.2.2.2.1.2.2.1 U m m' hm P hP

private theorem s1ZIsAnalytic_add {U : Set F1PhasePt} {m : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic m U Q) : f1ZIsAnalytic m U (f1ZAdd P Q) :=
  hLoc.out.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 U m P Q hP hQ

private theorem s1ZIsAnalytic_smul {U : Set F1PhasePt} {m : ℤ} (c : ℂ) {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) : f1ZIsAnalytic m U (f1ZSmul c P) :=
  hLoc.out.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 U m c P hP

private theorem s1ZIsAnalytic_sub {U : Set F1PhasePt} {m : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic m U Q) : f1ZIsAnalytic m U (f1ZSub P Q) :=
  hLoc.out.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 U m P Q hP hQ

private theorem s1ZIsAnalytic_finset_sum {α : Type} (s : Finset α) {U : Set F1PhasePt}
    (hU : IsOpen U) (hUc : f1IsConic U) (m : ℤ) (F : α → F1ZSym)
    (hF : ∀ a ∈ s, f1ZIsAnalytic m U (F a)) :
    f1ZIsAnalytic m U (fun d y p => ∑ a ∈ s, F a d y p) :=
  hLoc.out.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1 α s U hU hUc m F hF

private theorem s1ZIsAnalytic_prod {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZIsAnalytic (m + n) U (f1ZProd m n P Q) :=
  hLoc.out.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 U m n P Q hP hQ

private theorem s1ZIsAnalytic_adjoint {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) : f1ZIsAnalytic m U (f1ZAdjoint m P) :=
  hLoc.out.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 U m P hP

private theorem s1ZIsAnalytic_congr {U : Set F1PhasePt} {m : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hPQ : f1ZEqOn U P Q) : f1ZIsAnalytic m U Q :=
  hLoc.out.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1 U m P Q hP hPQ

private theorem s1ZIsAnalytic_comm {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZIsAnalytic (m + n - 1) U (f1ZComm m n P Q) :=
  hLoc.out.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 U m n P Q hP hQ

private theorem s1ZProd_congr {U : Set F1PhasePt} (hU : IsOpen U) (m n : ℤ) {P P' Q Q' : F1ZSym}
    (hP : f1ZEqOn U P P') (hQ : f1ZEqOn U Q Q') :
    f1ZEqOn U (f1ZProd m n P Q) (f1ZProd m n P' Q') :=
  hLoc.out.2.2.2.2.2.2.2.2.2.2.2.1 U hU m n P P' Q Q' hP hQ

private theorem s1ZAdjoint_congr {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) (m : ℤ)
    {P P' : F1ZSym} (hP : f1ZEqOn U P P') : f1ZEqOn U (f1ZAdjoint m P) (f1ZAdjoint m P') :=
  hLoc.out.2.2.2.2.2.2.2.2.2.2.2.2.1 U hU hUc m P P' hP

private theorem s1ZProd_assoc {U : Set F1PhasePt} {m n l : ℤ} {P Q R : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) (hR : f1ZIsAnalytic l U R) :
    f1ZEqOn U (f1ZProd (m + n) l (f1ZProd m n P Q) R)
      (f1ZProd m (n + l) P (f1ZProd n l Q R)) :=
  hLoc.out.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U m n l P Q R hP hQ hR

private theorem s1ZProd_one_left {U : Set F1PhasePt} (m : ℤ) {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) : f1ZEqOn U (f1ZProd 0 m f1ZOne P) P :=
  hLoc.out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U m P hP

private theorem s1ZProd_one_right {U : Set F1PhasePt} (m : ℤ) {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) : f1ZEqOn U (f1ZProd m 0 P f1ZOne) P :=
  hLoc.out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U m P hP

private theorem s1ZProd_add_left (m n : ℤ) {U : Set F1PhasePt} (hU : IsOpen U) {P1 P2 Q : F1ZSym}
    (hP1 : ∀ r, AnalyticOnNhd ℂ (f1Piece (f1ToDrop m P1) r) U)
    (hP2 : ∀ r, AnalyticOnNhd ℂ (f1Piece (f1ToDrop m P2) r) U) :
    f1ZEqOn U (f1ZProd m n (f1ZAdd P1 P2) Q) (f1ZAdd (f1ZProd m n P1 Q) (f1ZProd m n P2 Q)) :=
  hLoc.out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m n U hU P1 P2 Q hP1 hP2

private theorem s1ZProd_add_right (m n : ℤ) {U : Set F1PhasePt} (hU : IsOpen U) {P Q1 Q2 : F1ZSym}
    (hQ1 : ∀ s, AnalyticOnNhd ℂ (f1Piece (f1ToDrop n Q1) s) U)
    (hQ2 : ∀ s, AnalyticOnNhd ℂ (f1Piece (f1ToDrop n Q2) s) U) :
    f1ZEqOn U (f1ZProd m n P (f1ZAdd Q1 Q2)) (f1ZAdd (f1ZProd m n P Q1) (f1ZProd m n P Q2)) :=
  hLoc.out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m n U hU P Q1 Q2 hQ1 hQ2

private theorem s1ZProd_smul_left (m n : ℤ) {U : Set F1PhasePt} (hU : IsOpen U) (c : ℂ) {P Q : F1ZSym}
    (hP : ∀ r, AnalyticOnNhd ℂ (f1Piece (f1ToDrop m P) r) U) :
    f1ZEqOn U (f1ZProd m n (f1ZSmul c P) Q) (f1ZSmul c (f1ZProd m n P Q)) :=
  hLoc.out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m n U hU c P Q hP

private theorem s1ZProd_smul_right (m n : ℤ) {U : Set F1PhasePt} (hU : IsOpen U) (c : ℂ) {P Q : F1ZSym}
    (hQ : ∀ s, AnalyticOnNhd ℂ (f1Piece (f1ToDrop n Q) s) U) :
    f1ZEqOn U (f1ZProd m n P (f1ZSmul c Q)) (f1ZSmul c (f1ZProd m n P Q)) :=
  hLoc.out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m n U hU c P Q hQ

private theorem s1ZProd_finset_sum_left {ι : Type} (s : Finset ι) (m n : ℤ) {U : Set F1PhasePt}
    (hU : IsOpen U) (hUc : f1IsConic U) (F : ι → F1ZSym) (Q : F1ZSym)
    (hF : ∀ a ∈ s, f1ZIsAnalytic m U (F a)) :
    f1ZEqOn U (f1ZProd m n (fun d y p => ∑ a ∈ s, F a d y p) Q)
      (fun d y p => ∑ a ∈ s, f1ZProd m n (F a) Q d y p) :=
  hLoc.out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ι s m n U hU hUc F Q hF

private theorem s1ZProd_finset_sum_right {ι : Type} (s : Finset ι) (m n : ℤ) {U : Set F1PhasePt}
    (hU : IsOpen U) (hUc : f1IsConic U) (P : F1ZSym) (G : ι → F1ZSym)
    (hG : ∀ a ∈ s, f1ZIsAnalytic n U (G a)) :
    f1ZEqOn U (f1ZProd m n P (fun d y p => ∑ a ∈ s, G a d y p))
      (fun d y p => ∑ a ∈ s, f1ZProd m n P (G a) d y p) :=
  hLoc.out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ι s m n U hU hUc P G hG

private theorem s1ZAdjoint_prod {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZEqOn U (f1ZAdjoint (m + n) (f1ZProd m n P Q))
      (f1ZProd n m (f1ZAdjoint n Q) (f1ZAdjoint m P)) :=
  hLoc.out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U m n P Q hP hQ

private theorem s1ZAdjoint_add (m : ℤ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {P Q : F1ZSym} (hP : ∀ r, AnalyticOnNhd ℂ (f1Piece (f1ToDrop m P) r) U)
    (hQ : ∀ r, AnalyticOnNhd ℂ (f1Piece (f1ToDrop m Q) r) U) :
    f1ZEqOn U (f1ZAdjoint m (f1ZAdd P Q)) (f1ZAdd (f1ZAdjoint m P) (f1ZAdjoint m Q)) :=
  hLoc.out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m U hU hUc P Q hP hQ

private theorem s1ZAdjoint_smul (m : ℤ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    (c : ℂ) {P : F1ZSym} (hP : ∀ r, AnalyticOnNhd ℂ (f1Piece (f1ToDrop m P) r) U) :
    f1ZEqOn U (f1ZAdjoint m (f1ZSmul c P)) (f1ZSmul c (f1ZAdjoint m P)) :=
  hLoc.out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 m U hU hUc c P hP

/-! ### Finite-Amplitude `F1JetSym N` Algebra, Exponentials, Logarithms, and Duhamel BCH -/

private def s1JetAna (N : ℕ) (m : ℤ) (U : Set F1PhasePt) (P : F1JetSym N) : Prop :=
  ∀ k ≤ N, f1ZIsAnalytic m U (f1JetCoeff N k P)

private theorem s1JetAna_of_le {N : ℕ} {m m' : ℤ} (hm : m ≤ m') {U : Set F1PhasePt}
    {P : F1JetSym N} (hP : s1JetAna N m U P) : s1JetAna N m' U P :=
  fun k hk => s1ZIsAnalytic_of_le hm (hP k hk)

private theorem s1JetAna_congr {N : ℕ} {m : ℤ} {U : Set F1PhasePt} {P Q : F1JetSym N}
    (hP : s1JetAna N m U P) (hPQ : f1JetEqOn N U P Q) : s1JetAna N m U Q :=
  fun k hk => s1ZIsAnalytic_congr (hP k hk) ((s1JetEqOn_iff_coeff N).mp hPQ k hk)

private theorem s1JetAna_one (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) :
    s1JetAna N 0 U (f1JetOne N) := by
  intro k hk
  rw [s1JetCoeff_one N k hk]
  split_ifs
  · exact s1ZIsAnalytic_one hU hUc
  · exact s1ZIsAnalytic_zero hU hUc 0

private theorem s1JetAna_add {N : ℕ} {m : ℤ} {U : Set F1PhasePt} {P Q : F1JetSym N}
    (hP : s1JetAna N m U P) (hQ : s1JetAna N m U Q) : s1JetAna N m U (f1JetAdd N P Q) := fun k hk => by
  rw [s1JetCoeff_add]; exact s1ZIsAnalytic_add (hP k hk) (hQ k hk)

private theorem s1JetAna_sub {N : ℕ} {m : ℤ} {U : Set F1PhasePt} {P Q : F1JetSym N}
    (hP : s1JetAna N m U P) (hQ : s1JetAna N m U Q) : s1JetAna N m U (f1JetSub N P Q) := fun k hk => by
  rw [s1JetCoeff_sub]; exact s1ZIsAnalytic_sub (hP k hk) (hQ k hk)

private theorem s1JetAna_neg {N : ℕ} {m : ℤ} {U : Set F1PhasePt} {P : F1JetSym N}
    (hP : s1JetAna N m U P) : s1JetAna N m U (f1JetNeg N P) := fun k hk => by
  rw [s1JetCoeff_neg]; exact s1ZIsAnalytic_smul (-1) (hP k hk)

private theorem s1JetAna_smul {N : ℕ} {m : ℤ} {U : Set F1PhasePt} (c : ℂ) {P : F1JetSym N}
    (hP : s1JetAna N m U P) : s1JetAna N m U (f1JetSmul N c P) := fun k hk => by
  rw [s1JetCoeff_smul]; exact s1ZIsAnalytic_smul c (hP k hk)

private theorem s1JetAna_prod {N : ℕ} {m n : ℤ} {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {P Q : F1JetSym N} (hP : s1JetAna N m U P) (hQ : s1JetAna N n U Q) :
    s1JetAna N (m + n) U (f1JetProd N m n P Q) := by
  intro k hk
  rw [s1JetCoeff_prod N k hk]
  exact s1ZIsAnalytic_finset_sum (Finset.range (k + 1)) hU hUc (m + n) _ fun a ha =>
    s1ZIsAnalytic_prod (hP a (by have := Finset.mem_range.mp ha; omega))
      (hQ (k - a) (by omega))

private theorem s1JetAna_adjoint {N : ℕ} {m : ℤ} {U : Set F1PhasePt}
    {P : F1JetSym N} (hP : s1JetAna N m U P) :
    s1JetAna N m U (f1JetAdjoint N m P) := by
  intro k hk
  rw [s1JetCoeff_adjoint N k hk]
  exact s1ZIsAnalytic_adjoint (hP k hk)

private theorem s1JetProd_congr (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (m n : ℤ)
    {P P' Q Q' : F1JetSym N} (hP : f1JetEqOn N U P P') (hQ : f1JetEqOn N U Q Q') :
    f1JetEqOn N U (f1JetProd N m n P Q) (f1JetProd N m n P' Q') := by
  rw [s1JetEqOn_iff_coeff]
  intro k hk d q hq
  rw [s1JetCoeff_prod N k hk, s1JetCoeff_prod N k hk]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hak : a ≤ N := by have := Finset.mem_range.mp ha; omega
  exact s1ZProd_congr hU m n ((s1JetEqOn_iff_coeff N).mp hP a hak)
    ((s1JetEqOn_iff_coeff N).mp hQ (k - a) (by omega)) d q hq

private theorem s1JetProd_order_indep (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {m m' n n' : ℤ} (hm : m ≤ m') (hn : n ≤ n') {P Q : F1JetSym N}
    (hP : s1JetAna N m U P) (hQ : s1JetAna N n U Q) :
    f1JetEqOn N U (f1JetProd N m' n' P Q) (f1JetProd N m n P Q) := by
  rw [s1JetEqOn_iff_coeff]
  intro k hk d q hq
  rw [s1JetCoeff_prod N k hk, s1JetCoeff_prod N k hk]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hak : a ≤ N := by have := Finset.mem_range.mp ha; omega
  exact s1ZProd_order_indep hU hm hn (hP a hak).1 (hQ (k - a) (by omega)).1 d q hq

private theorem s1JetProd_assoc (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {m n l : ℤ} {P Q R : F1JetSym N}
    (hP : s1JetAna N m U P) (hQ : s1JetAna N n U Q) (hR : s1JetAna N l U R) :
    f1JetEqOn N U (f1JetProd N (m + n) l (f1JetProd N m n P Q) R)
      (f1JetProd N m (n + l) P (f1JetProd N n l Q R)) := by
  rw [s1JetEqOn_iff_coeff]
  intro k hk d q hq
  rw [s1JetCoeff_prod N k hk, s1JetCoeff_prod N k hk]
  dsimp only
  have hLHS :
      (∑ u ∈ Finset.range (k + 1),
        f1ZProd (m + n) l (f1JetCoeff N u (f1JetProd N m n P Q)) (f1JetCoeff N (k - u) R) d q.1 q.2) =
      ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), ∑ c : Fin (k + 1),
        if a.1 + b.1 + c.1 = k then
          f1ZProd (m + n) l (f1ZProd m n (f1JetCoeff N a.1 P) (f1JetCoeff N b.1 Q))
            (f1JetCoeff N c.1 R) d q.1 q.2
        else 0 := by
    have hstep : ∀ u ∈ Finset.range (k + 1),
        f1ZProd (m + n) l (f1JetCoeff N u (f1JetProd N m n P Q)) (f1JetCoeff N (k - u) R) d q.1 q.2 =
        ∑ a ∈ Finset.range (u + 1),
          f1ZProd (m + n) l (f1ZProd m n (f1JetCoeff N a P) (f1JetCoeff N (u - a) Q))
            (f1JetCoeff N (k - u) R) d q.1 q.2 := by
      intro u hu
      have huk : u ≤ N := by have := Finset.mem_range.mp hu; omega
      rw [s1JetCoeff_prod N u huk]
      exact s1ZProd_finset_sum_left (Finset.range (u + 1)) (m + n) l hU hUc _ _
        (fun a ha => s1ZIsAnalytic_prod (hP a (by have := Finset.mem_range.mp ha; omega))
          (hQ (u - a) (by omega))) d q hq
    rw [Finset.sum_congr rfl hstep]
    rw [← Fin.sum_univ_eq_sum_range _ (k + 1)]
    have hinner : ∀ u : Fin (k + 1),
        (∑ a ∈ Finset.range (u.1 + 1),
          f1ZProd (m + n) l (f1ZProd m n (f1JetCoeff N a P) (f1JetCoeff N (u.1 - a) Q))
            (f1JetCoeff N (k - u.1) R) d q.1 q.2) =
        ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), ∑ c : Fin (k + 1),
          if a.1 + b.1 = u.1 ∧ u.1 + c.1 = k then
            f1ZProd (m + n) l (f1ZProd m n (f1JetCoeff N a.1 P) (f1JetCoeff N b.1 Q))
              (f1JetCoeff N c.1 R) d q.1 q.2
          else 0 := by
      intro u
      have hu : u.1 ≤ k := Nat.lt_succ_iff.mp u.2
      symm
      calc
        _ = ∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
              if a.1 + b.1 = u.1 then
                f1ZProd (m + n) l (f1ZProd m n (f1JetCoeff N a.1 P) (f1JetCoeff N b.1 Q))
                  (f1JetCoeff N (k - u.1) R) d q.1 q.2
              else 0 := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            by_cases hab : a.1 + b.1 = u.1
            · simp only [hab, true_and, ite_true]
              have hcond : ∀ c : Fin (k + 1), (u.1 + c.1 = k) ↔ (c.1 = k - u.1) := fun _ => by omega
              simp_rw [hcond]
              exact s1Sum_fin_eq (by omega) _
            · simp only [hab, false_and, ite_false, Finset.sum_const_zero]
        _ = ∑ a : Fin (k + 1),
              if a.1 ≤ u.1 then
                f1ZProd (m + n) l (f1ZProd m n (f1JetCoeff N a.1 P) (f1JetCoeff N (u.1 - a.1) Q))
                  (f1JetCoeff N (k - u.1) R) d q.1 q.2
              else 0 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases hau : a.1 ≤ u.1
            · rw [ite_eq_left (hau)]
              have hcond : ∀ b : Fin (k + 1), (a.1 + b.1 = u.1) ↔ (b.1 = u.1 - a.1) := fun _ => by omega
              simp_rw [hcond]
              exact s1Sum_fin_eq (by omega) _
            · rw [ite_eq_right (fun h => absurd h hau)]
              exact Finset.sum_eq_zero fun b _ => ite_eq_right fun h => by omega
        _ = _ := by
            rw [Fin.sum_univ_eq_sum_range (fun a => if a ≤ u.1 then
              f1ZProd (m + n) l (f1ZProd m n (f1JetCoeff N a P) (f1JetCoeff N (u.1 - a) Q))
                (f1JetCoeff N (k - u.1) R) d q.1 q.2 else 0) (k + 1), ← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext a; simp only [Finset.mem_range, Finset.mem_filter]; omega
    simp_rw [hinner]
    calc
      _ = ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), ∑ c : Fin (k + 1), ∑ u : Fin (k + 1),
            if a.1 + b.1 = u.1 ∧ u.1 + c.1 = k then
              f1ZProd (m + n) l (f1ZProd m n (f1JetCoeff N a.1 P) (f1JetCoeff N b.1 Q))
                (f1JetCoeff N c.1 R) d q.1 q.2
            else 0 := by
          simp_rw [← Fintype.sum_prod_type']
          let e : (Fin (k + 1) × Fin (k + 1) × Fin (k + 1) × Fin (k + 1)) ≃
              (Fin (k + 1) × Fin (k + 1) × Fin (k + 1) × Fin (k + 1)) :=
            { toFun := fun (u, a, b, c) => (a, b, c, u)
              invFun := fun (a, b, c, u) => (u, a, b, c)
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = _ := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => ?_
          by_cases hsum : a.1 + b.1 + c.1 = k
          · rw [ite_eq_left (hsum)]
            have hcond : ∀ u : Fin (k + 1), (a.1 + b.1 = u.1 ∧ u.1 + c.1 = k) ↔ (u.1 = a.1 + b.1) :=
              fun _ => by omega
            simp_rw [hcond]
            exact s1Sum_fin_eq (by omega) (fun _ => _)
          · rw [ite_eq_right (fun h => absurd h hsum)]
            exact Finset.sum_eq_zero fun u _ => ite_eq_right fun ⟨h1, h2⟩ => hsum (by omega)
  have hRHS :
      (∑ a ∈ Finset.range (k + 1),
        f1ZProd m (n + l) (f1JetCoeff N a P) (f1JetCoeff N (k - a) (f1JetProd N n l Q R)) d q.1 q.2) =
      ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), ∑ c : Fin (k + 1),
        if a.1 + b.1 + c.1 = k then
          f1ZProd m (n + l) (f1JetCoeff N a.1 P)
            (f1ZProd n l (f1JetCoeff N b.1 Q) (f1JetCoeff N c.1 R)) d q.1 q.2
        else 0 := by
    have hstep : ∀ a ∈ Finset.range (k + 1),
        f1ZProd m (n + l) (f1JetCoeff N a P) (f1JetCoeff N (k - a) (f1JetProd N n l Q R)) d q.1 q.2 =
        ∑ b ∈ Finset.range (k - a + 1),
          f1ZProd m (n + l) (f1JetCoeff N a P)
            (f1ZProd n l (f1JetCoeff N b Q) (f1JetCoeff N (k - a - b) R)) d q.1 q.2 := by
      intro a ha
      have hka : k - a ≤ N := by omega
      rw [s1JetCoeff_prod N (k - a) hka]
      exact s1ZProd_finset_sum_right (Finset.range (k - a + 1)) m (n + l) hU hUc _ _
        (fun b hb => s1ZIsAnalytic_prod (hQ b (by have := Finset.mem_range.mp hb; omega))
          (hR (k - a - b) (by omega))) d q hq
    rw [Finset.sum_congr rfl hstep, ← Fin.sum_univ_eq_sum_range _ (k + 1)]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hak : a.1 ≤ k := Nat.lt_succ_iff.mp a.2
    symm
    calc
      _ = ∑ b : Fin (k + 1),
            if a.1 + b.1 ≤ k then
              f1ZProd m (n + l) (f1JetCoeff N a.1 P)
                (f1ZProd n l (f1JetCoeff N b.1 Q) (f1JetCoeff N (k - a.1 - b.1) R)) d q.1 q.2
            else 0 := by
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hab : a.1 + b.1 ≤ k
          · rw [ite_eq_left (hab)]
            have hcond : ∀ c : Fin (k + 1), (a.1 + b.1 + c.1 = k) ↔ (c.1 = k - a.1 - b.1) :=
              fun _ => by omega
            simp_rw [hcond]
            exact s1Sum_fin_eq (by omega) _
          · rw [ite_eq_right (fun h => absurd h hab)]
            exact Finset.sum_eq_zero fun c _ => ite_eq_right fun h => by omega
      _ = _ := by
          rw [Fin.sum_univ_eq_sum_range (fun b => if a.1 + b ≤ k then
            f1ZProd m (n + l) (f1JetCoeff N a.1 P)
              (f1ZProd n l (f1JetCoeff N b Q) (f1JetCoeff N (k - a.1 - b) R)) d q.1 q.2 else 0) (k + 1),
            ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext b; simp only [Finset.mem_range, Finset.mem_filter]; omega
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  split_ifs with hsum
  · exact s1ZProd_assoc (hP a.1 (by omega)) (hQ b.1 (by omega)) (hR c.1 (by omega)) d q hq
  · rfl

private theorem s1JetProd_one_left (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    (m : ℤ) {P : F1JetSym N} (hP : s1JetAna N m U P) :
    f1JetEqOn N U (f1JetProd N 0 m (f1JetOne N) P) P := by
  rw [s1JetEqOn_iff_coeff]
  intro k hk d q hq
  rw [s1JetCoeff_prod N k hk]; dsimp only; rw [Finset.sum_eq_single 0]
  · rw [s1JetCoeff_one N 0 (Nat.zero_le N), ite_eq_left rfl, Nat.sub_zero]
    exact s1ZProd_one_left m (hP k hk) d q hq
  · intro a ha ha0
    have haN : a ≤ N := by have := Finset.mem_range.mp ha; omega
    rw [s1JetCoeff_one N a haN, ite_eq_right (fun h => absurd h ha0)]
    have hz := s1ZProd_smul_left 0 m hU 0 (P := f1ZZero) (Q := f1JetCoeff N (k - a) P)
      (fun r => (s1ZIsAnalytic_zero hU hUc 0).2.2.2.1 r |>.1) d q hq
    have h0 : f1ZSmul 0 f1ZZero = f1ZZero := by ext x y z; simp [f1ZSmul, f1ZZero]
    rw [h0] at hz; simpa [f1ZSmul] using hz
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) hnot

private theorem s1JetProd_one_right (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    (m : ℤ) {P : F1JetSym N} (hP : s1JetAna N m U P) :
    f1JetEqOn N U (f1JetProd N m 0 P (f1JetOne N)) P := by
  rw [s1JetEqOn_iff_coeff]
  intro k hk d q hq
  rw [s1JetCoeff_prod N k hk]; dsimp only; rw [Finset.sum_eq_single k]
  · rw [Nat.sub_self, s1JetCoeff_one N 0 (Nat.zero_le N), ite_eq_left rfl]
    exact s1ZProd_one_right m (hP k hk) d q hq
  · intro a ha hak
    have hka0 : k - a ≠ 0 := by have := Finset.mem_range.mp ha; omega
    rw [s1JetCoeff_one N (k - a) (by omega), ite_eq_right (fun h => absurd h hka0)]
    have hz := s1ZProd_smul_right m 0 hU 0 (P := f1JetCoeff N a P) (Q := f1ZZero)
      (fun r => (s1ZIsAnalytic_zero hU hUc 0).2.2.2.1 r |>.1) d q hq
    have h0 : f1ZSmul 0 f1ZZero = f1ZZero := by ext x y z; simp [f1ZSmul, f1ZZero]
    rw [h0] at hz; simpa [f1ZSmul] using hz
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hnot

private theorem s1JetAdjoint_prod (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {m n : ℤ} {P Q : F1JetSym N} (hP : s1JetAna N m U P) (hQ : s1JetAna N n U Q) :
    f1JetEqOn N U (f1JetAdjoint N (m + n) (f1JetProd N m n P Q))
      (f1JetProd N n m (f1JetAdjoint N n Q) (f1JetAdjoint N m P)) := by
  rw [s1JetEqOn_iff_coeff]
  intro k hk d q hq
  rw [s1JetCoeff_adjoint N k hk, s1JetCoeff_prod N k hk, s1JetCoeff_prod N k hk]
  have hsum : ∀ s : Finset ℕ, (∀ a ∈ s, a ≤ k) →
      f1ZAdjoint (m + n) (fun d' y' p' => ∑ a ∈ s, f1ZProd m n (f1JetCoeff N a P) (f1JetCoeff N (k - a) Q) d' y' p') d q.1 q.2 =
      ∑ a ∈ s, f1ZAdjoint (m + n) (f1ZProd m n (f1JetCoeff N a P) (f1JetCoeff N (k - a) Q)) d q.1 q.2 := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      have hz := s1ZAdjoint_smul (m + n) hU hUc 0 (P := f1ZZero)
        (fun r => (s1ZIsAnalytic_zero hU hUc (m + n)).2.2.2.1 r |>.1) d q hq
      have h0 : f1ZSmul 0 f1ZZero = f1ZZero := by ext x y z; simp [f1ZSmul, f1ZZero]
      rw [h0] at hz; simp only [f1ZSmul, zero_mul] at hz; simp only [Finset.sum_empty]; exact hz
    | insert a s ha ih =>
      have hsplit : (fun d' y' p' => ∑ b ∈ insert a s, f1ZProd m n (f1JetCoeff N b P) (f1JetCoeff N (k - b) Q) d' y' p') =
          f1ZAdd (f1ZProd m n (f1JetCoeff N a P) (f1JetCoeff N (k - a) Q))
            (fun d' y' p' => ∑ b ∈ s, f1ZProd m n (f1JetCoeff N b P) (f1JetCoeff N (k - b) Q) d' y' p') := by
        ext x y z; exact Finset.sum_insert ha
      have haN : a ≤ N := le_trans (hs a (Finset.mem_insert_self a s)) hk
      have hA1 := s1ZIsAnalytic_prod (hP a haN) (hQ (k - a) (by omega))
      have hA2 := s1ZIsAnalytic_finset_sum s hU hUc (m + n) _ fun b hb =>
        s1ZIsAnalytic_prod (hP b (le_trans (hs b (Finset.mem_insert_of_mem hb)) hk)) (hQ (k - b) (by omega))
      rw [hsplit, s1ZAdjoint_add (m + n) hU hUc (fun r => (hA1.2.2.2.1 r).1) (fun r => (hA2.2.2.2.1 r).1) d q hq,
        Finset.sum_insert ha]
      simp only [f1ZAdd]
      rw [ih fun b hb => hs b (Finset.mem_insert_of_mem hb)]
  rw [hsum (Finset.range (k + 1)) (fun a ha => Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))]
  refine Finset.sum_bij (fun a _ => k - a) (fun a ha => Finset.mem_range.mpr (by omega))
    (fun a1 ha1 a2 ha2 heq => by
      have := Finset.mem_range.mp ha1; have := Finset.mem_range.mp ha2; omega)
    (fun b hb => ⟨k - b, Finset.mem_range.mpr (by omega), by have := Finset.mem_range.mp hb; omega⟩)
    (fun a ha => ?_)
  have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hsub : k - (k - a) = a := by omega
  rw [hsub, s1JetCoeff_adjoint N (k - a) (by omega), s1JetCoeff_adjoint N a (by omega)]
  exact s1ZAdjoint_prod (hP a (by omega)) (hQ (k - a) (by omega)) d q hq

/-- Nilpotency of `f1JetPow N m B j` when `B ∈ ε (F_m ⊗ A_N)`. -/
private theorem s1JetPow_coeff_zero_lt (N : ℕ) (m : ℤ) {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) {B : F1JetSym N} (hB : s1JetAna N m U B) (hBid : f1JetInIdeal N U B) :
    ∀ j : ℕ, s1JetAna N (j * m) U (f1JetPow N m B j) ∧
      ∀ r < j, r ≤ N → f1ZEqOn U (f1JetCoeff N r (f1JetPow N m B j)) f1ZZero := by
  intro j
  induction j with
  | zero =>
    have h0 : (0 : ℕ) * m = 0 := by simp
    rw [h0]
    exact ⟨s1JetAna_one N hU hUc, fun r hr => absurd hr (Nat.not_lt_zero r)⟩
  | succ j ih =>
    have hana : s1JetAna N (((j + 1 : ℕ) : ℤ) * m) U (f1JetPow N m B (j + 1)) := by
      have heq : ((j + 1 : ℕ) : ℤ) * m = m + (j : ℤ) * m := by push_cast; ring
      rw [heq]; exact s1JetAna_prod hU hUc hB ih.1
    refine ⟨hana, fun r hr hrN d q hq => ?_⟩
    change f1JetCoeff N r (f1JetProd N m (j * m) B (f1JetPow N m B j)) d q.1 q.2 = 0
    rw [s1JetCoeff_prod N r hrN]
    refine Finset.sum_eq_zero fun a ha => ?_
    by_cases ha0 : a = 0
    · subst ha0
      have hz : f1ZEqOn U (f1JetCoeff N 0 B) f1ZZero := fun d' z hz => hBid d' z hz
      rw [s1ZProd_congr hU m (j * m) hz (fun _ _ _ => rfl) d q hq]
      have h0 := s1ZProd_smul_left m (j * m) hU 0 (P := f1ZZero) (Q := f1JetCoeff N r (f1JetPow N m B j))
        (fun s => (s1ZIsAnalytic_zero hU hUc m).2.2.2.1 s |>.1) d q hq
      have hsm : f1ZSmul 0 f1ZZero = f1ZZero := by ext x y z; simp [f1ZSmul, f1ZZero]
      rw [hsm] at h0; simpa [f1ZSmul] using h0
    · have har : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hra : r - a < j := by omega
      have hz := ih.2 (r - a) hra (by omega)
      rw [s1ZProd_congr hU m (j * m) (fun _ _ _ => rfl) hz d q hq]
      have h0 := s1ZProd_smul_right m (j * m) hU 0 (P := f1JetCoeff N a B) (Q := f1ZZero)
        (fun s => (s1ZIsAnalytic_zero hU hUc (j * m)).2.2.2.1 s |>.1) d q hq
      have hsm : f1ZSmul 0 f1ZZero = f1ZZero := by ext x y z; simp [f1ZSmul, f1ZZero]
      rw [hsm] at h0; simpa [f1ZSmul] using h0

/-- For `B ∈ ε (F_1 ⊗ A_N)` analytic on `U`, `f1JetPow N 1 B j` has `ε^r` coeff of order `≤ r ≤ N`,
and vanishes identically on `U` for `j > N`. -/
private theorem s1JetExp_ana (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {B : F1JetSym N} (hB : s1JetAna N 1 U B) (hBid : f1JetInIdeal N U B) :
    s1JetAna N N U (f1JetExp N B) := by
  intro r hr
  have heq : f1JetCoeff N r (f1JetExp N B) =
      fun d y p => ∑ k ∈ Finset.range (N + 1),
        ((k.factorial : ℂ))⁻¹ * f1JetCoeff N r (f1JetPow N 1 B k) d y p := by
    ext d y p
    unfold f1JetCoeff f1JetExp
    rw [map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun k _ => by rw [map_smul, Polynomial.coeff_smul, smul_eq_mul]
  rw [heq]
  refine s1ZIsAnalytic_finset_sum (Finset.range (N + 1)) hU hUc N _ fun k hk => ?_
  have hkn : (k : ℤ) * 1 ≤ (N : ℤ) := by have := Finset.mem_range.mp hk; omega
  exact s1ZIsAnalytic_smul _ (s1ZIsAnalytic_of_le hkn ((s1JetPow_coeff_zero_lt N 1 hU hUc hB hBid k).1 r hr))

private theorem s1JetPow_add (N : ℕ) (m : ℤ) (_hm : 0 ≤ m) {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) {B : F1JetSym N} (hB : s1JetAna N m U B) (hBid : f1JetInIdeal N U B)
    (a b : ℕ) :
    f1JetEqOn N U (f1JetProd N (a * m) (b * m) (f1JetPow N m B a) (f1JetPow N m B b))
      (f1JetPow N m B (a + b)) := by
  induction a with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_add, f1JetPow]
    exact s1JetProd_one_left N hU hUc (b * m) (s1JetPow_coeff_zero_lt N m hU hUc hB hBid b).1
  | succ a ih =>
    have hpow_a := (s1JetPow_coeff_zero_lt N m hU hUc hB hBid a).1
    have hpow_b := (s1JetPow_coeff_zero_lt N m hU hUc hB hBid b).1
    have hpow_ab := (s1JetPow_coeff_zero_lt N m hU hUc hB hBid (a + b)).1
    have heq1 : ((a + 1 : ℕ) : ℤ) * m = m + (a : ℤ) * m := by push_cast; ring
    have heq2 : (a : ℤ) * m + (b : ℤ) * m = ((a + b : ℕ) : ℤ) * m := by push_cast; ring
    have h1 : f1JetEqOn N U
        (f1JetProd N (((a + 1 : ℕ) : ℤ) * m) (b * m) (f1JetPow N m B (a + 1)) (f1JetPow N m B b))
        (f1JetProd N (m + a * m) (b * m) (f1JetProd N m (a * m) B (f1JetPow N m B a)) (f1JetPow N m B b)) := by
      intro d q hq; rw [heq1]; rfl
    have h2 := s1JetProd_assoc N hU hUc hB hpow_a hpow_b
    have h3 : f1JetEqOn N U
        (f1JetProd N m (a * m + b * m) B (f1JetProd N (a * m) (b * m) (f1JetPow N m B a) (f1JetPow N m B b)))
        (f1JetProd N m (((a + b : ℕ) : ℤ) * m) B (f1JetPow N m B (a + b))) := by
      intro d q hq
      rw [heq2]
      exact s1JetProd_congr N hU m (((a + b : ℕ) : ℤ) * m) (fun _ _ _ => rfl) ih d q hq
    have hsucc : a + 1 + b = (a + b) + 1 := by omega
    intro d q hq
    rw [h1 d q hq, h2 d q hq, h3 d q hq, hsucc]
    rfl

private theorem s1JetExp_add_comm (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {B : F1JetSym N} (hB : s1JetAna N 1 U B) (hBid : f1JetInIdeal N U B) (c d : ℂ) :
    f1JetEqOn N U
      (f1JetProd N N N (f1JetExp N (f1JetSmul N c B)) (f1JetExp N (f1JetSmul N d B)))
      (f1JetExp N (f1JetSmul N (c + d) B)) := by
  have hpow_smul : ∀ (s : ℂ) (k : ℕ),
      f1JetEqOn N U (f1JetPow N 1 (f1JetSmul N s B) k) (f1JetSmul N (s ^ k) (f1JetPow N 1 B k)) := by
    intro s k
    induction k with
    | zero =>
      rw [s1JetEqOn_iff_coeff]
      intro r hr x q _
      rw [s1JetCoeff_smul]; simp [f1JetPow, f1ZSmul]
    | succ k ih =>
      rw [s1JetEqOn_iff_coeff]
      intro r hr x q hq
      have h1 : f1JetPow N 1 (f1JetSmul N s B) (k + 1) =
          f1JetProd N 1 (k * 1) (f1JetSmul N s B) (f1JetPow N 1 (f1JetSmul N s B) k) := rfl
      rw [h1]
      have hcon := s1JetProd_congr N hU 1 (k * 1) (P := f1JetSmul N s B) (P' := f1JetSmul N s B) (fun _ _ _ => rfl) ih
      rw [(s1JetEqOn_iff_coeff N).mp hcon r hr x q hq, s1JetCoeff_prod N r hr, s1JetCoeff_smul]
      change _ = f1ZSmul (s ^ (k + 1)) (f1JetCoeff N r (f1JetProd N 1 (k * 1) B (f1JetPow N 1 B k))) x q.1 q.2
      rw [s1JetCoeff_prod N r hr]
      simp only [f1ZSmul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have haN : a ≤ N := by have := Finset.mem_range.mp ha; omega
      rw [s1JetCoeff_smul, s1JetCoeff_smul,
        s1ZProd_smul_left 1 (k * 1) hU s (fun i => ((hB a haN).2.2.2.1 i).1) x q hq]
      change s * f1ZProd 1 (k * 1) (f1JetCoeff N a B) (f1ZSmul (s ^ k) (f1JetCoeff N (r - a) (f1JetPow N 1 B k))) x q.1 q.2 = _
      rw [s1ZProd_smul_right 1 (k * 1) hU (s ^ k) (fun i => (((s1JetPow_coeff_zero_lt N 1 hU hUc hB hBid k).1 (r - a) (by omega)).2.2.2.1 i).1) x q hq]
      simp only [f1ZSmul, pow_succ']; ring
  -- Expand product of two finite exponentials at ε^r and apply s1Binom_div_sum
  have hBsc : s1JetAna N 1 U (f1JetSmul N c B) := s1JetAna_smul c hB
  have hBsd : s1JetAna N 1 U (f1JetSmul N d B) := s1JetAna_smul d hB
  have hBscid : f1JetInIdeal N U (f1JetSmul N c B) := fun x q hq => by
    rw [s1JetCoeff_smul]; simp [f1ZSmul, hBid x q hq]
  have hBsdid : f1JetInIdeal N U (f1JetSmul N d B) := fun x q hq => by
    rw [s1JetCoeff_smul]; simp [f1ZSmul, hBid x q hq]
  have hpow_hi : ∀ k : ℕ, k > N → f1JetEqOn N U (f1JetPow N 1 B k) (fun _ _ _ => 0) := by
    intro k hk
    rw [s1JetEqOn_iff_coeff]
    intro r hr x q hq
    have h0 := (s1JetPow_coeff_zero_lt N 1 hU hUc hB hBid k).2 r (by omega) hr x q hq
    simpa [f1JetCoeff, f1ZZero] using h0
  rw [s1JetEqOn_iff_coeff]
  intro r hr x q hq
  -- Express both sides via f1JetPow N 1 B
  have hexp_coeff : ∀ (s : ℂ) (a : ℕ), a ≤ N →
      f1ZEqOn U (f1JetCoeff N a (f1JetExp N (f1JetSmul N s B)))
        (fun x' y' p' => ∑ k ∈ Finset.range (N + 1),
          (s ^ k * ((k.factorial : ℂ))⁻¹) * f1JetCoeff N a (f1JetPow N 1 B k) x' y' p') := by
    intro s a ha x' q' hq'
    unfold f1JetCoeff f1JetExp
    rw [map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, Polynomial.coeff_smul, smul_eq_mul]
    have hps := (s1JetEqOn_iff_coeff N).mp (hpow_smul s k) a ha x' q' hq'
    rw [s1JetCoeff_smul] at hps
    change ((k.factorial : ℂ))⁻¹ * f1JetCoeff N a (f1JetPow N 1 (f1JetSmul N s B) k) x' q'.1 q'.2 =
      (s ^ k * ((k.factorial : ℂ))⁻¹) * f1JetCoeff N a (f1JetPow N 1 B k) x' q'.1 q'.2
    rw [hps]; simp only [f1ZSmul]; ring
  rw [s1JetCoeff_prod N r hr, hexp_coeff (c + d) r hr x q hq]
  have hLHS :
      (∑ a ∈ Finset.range (r + 1),
        f1ZProd N N (f1JetCoeff N a (f1JetExp N (f1JetSmul N c B)))
          (f1JetCoeff N (r - a) (f1JetExp N (f1JetSmul N d B))) x q.1 q.2) =
      ∑ k1 ∈ Finset.range (N + 1), ∑ k2 ∈ Finset.range (N + 1),
        (c ^ k1 * ((k1.factorial : ℂ))⁻¹) * (d ^ k2 * ((k2.factorial : ℂ))⁻¹) *
          f1JetCoeff N r (f1JetPow N 1 B (k1 + k2)) x q.1 q.2 := by
    have hstep : ∀ a ∈ Finset.range (r + 1),
        f1ZProd N N (f1JetCoeff N a (f1JetExp N (f1JetSmul N c B)))
          (f1JetCoeff N (r - a) (f1JetExp N (f1JetSmul N d B))) x q.1 q.2 =
        ∑ k1 ∈ Finset.range (N + 1), ∑ k2 ∈ Finset.range (N + 1),
          (c ^ k1 * ((k1.factorial : ℂ))⁻¹) * (d ^ k2 * ((k2.factorial : ℂ))⁻¹) *
            f1ZProd N N (f1JetCoeff N a (f1JetPow N 1 B k1))
              (f1JetCoeff N (r - a) (f1JetPow N 1 B k2)) x q.1 q.2 := by
      intro a ha
      have haN : a ≤ N := by have := Finset.mem_range.mp ha; omega
      rw [s1ZProd_congr hU N N (hexp_coeff c a haN) (hexp_coeff d (r - a) (by omega)) x q hq]
      change f1ZProd N N
        (fun x' y' p' => ∑ k1 ∈ Finset.range (N + 1),
          f1ZSmul (c ^ k1 * ((k1.factorial : ℂ))⁻¹) (f1JetCoeff N a (f1JetPow N 1 B k1)) x' y' p') _ x q.1 q.2 = _
      rw [s1ZProd_finset_sum_left (Finset.range (N + 1)) N N hU hUc
        (fun k1 => f1ZSmul (c ^ k1 * ((k1.factorial : ℂ))⁻¹) (f1JetCoeff N a (f1JetPow N 1 B k1))) _
        (fun k1 hk1 => s1ZIsAnalytic_smul _ (s1ZIsAnalytic_of_le (by have := Finset.mem_range.mp hk1; omega)
          ((s1JetPow_coeff_zero_lt N 1 hU hUc hB hBid k1).1 a haN))) x q hq]
      refine Finset.sum_congr rfl fun k1 hk1 => ?_
      change f1ZProd N N _
        (fun x' y' p' => ∑ k2 ∈ Finset.range (N + 1),
          f1ZSmul (d ^ k2 * ((k2.factorial : ℂ))⁻¹) (f1JetCoeff N (r - a) (f1JetPow N 1 B k2)) x' y' p') x q.1 q.2 = _
      rw [s1ZProd_finset_sum_right (Finset.range (N + 1)) N N hU hUc _
        (fun k2 => f1ZSmul (d ^ k2 * ((k2.factorial : ℂ))⁻¹) (f1JetCoeff N (r - a) (f1JetPow N 1 B k2)))
        (fun k2 hk2 => s1ZIsAnalytic_smul _ (s1ZIsAnalytic_of_le (by have := Finset.mem_range.mp hk2; omega)
          ((s1JetPow_coeff_zero_lt N 1 hU hUc hB hBid k2).1 (r - a) (by omega)))) x q hq]
      refine Finset.sum_congr rfl fun k2 hk2 => ?_
      have hk1N : (k1 : ℤ) * 1 ≤ (N : ℤ) := by have := Finset.mem_range.mp hk1; omega
      have hk2N : (k2 : ℤ) * 1 ≤ (N : ℤ) := by have := Finset.mem_range.mp hk2; omega
      have hA1 := s1ZIsAnalytic_of_le hk1N ((s1JetPow_coeff_zero_lt N 1 hU hUc hB hBid k1).1 a haN)
      have hA2 := s1ZIsAnalytic_of_le hk2N ((s1JetPow_coeff_zero_lt N 1 hU hUc hB hBid k2).1 (r - a) (by omega))
      rw [s1ZProd_smul_left N N hU _ (fun i => (hA1.2.2.2.1 i).1) x q hq]
      change (c ^ k1 * ((k1.factorial : ℂ))⁻¹) * f1ZProd N N _ _ x q.1 q.2 = _
      rw [s1ZProd_smul_right N N hU _ (fun i => (hA2.2.2.2.1 i).1) x q hq]
      simp only [f1ZSmul]; ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k1 hk1 => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k2 hk2 => ?_
    rw [← Finset.mul_sum]
    congr 1
    have hord := s1JetProd_order_indep N hU (m := (k1 : ℤ) * 1) (m' := N) (n := (k2 : ℤ) * 1) (n' := N)
      (by have := Finset.mem_range.mp hk1; omega) (by have := Finset.mem_range.mp hk2; omega)
      (s1JetPow_coeff_zero_lt N 1 hU hUc hB hBid k1).1 (s1JetPow_coeff_zero_lt N 1 hU hUc hB hBid k2).1
    have hadd := s1JetPow_add N 1 zero_le_one hU hUc hB hBid k1 k2
    have hcomb := ((s1JetEqOn_iff_coeff N).mp hord r hr x q hq).trans
      ((s1JetEqOn_iff_coeff N).mp hadd r hr x q hq)
    simpa [s1JetCoeff_prod N r hr] using hcomb
  dsimp only; rw [hLHS]
  -- Group (k1, k2) by n = k1 + k2 ≤ N (terms with k1 + k2 > N vanish by hpow_hi!)
  have hgroup :
      (∑ k1 ∈ Finset.range (N + 1), ∑ k2 ∈ Finset.range (N + 1),
        (c ^ k1 * ((k1.factorial : ℂ))⁻¹) * (d ^ k2 * ((k2.factorial : ℂ))⁻¹) *
          f1JetCoeff N r (f1JetPow N 1 B (k1 + k2)) x q.1 q.2) =
      ∑ n ∈ Finset.range (N + 1),
        (∑ k1 ∈ Finset.range (n + 1),
          (c ^ k1 * ((k1.factorial : ℂ))⁻¹) * (d ^ (n - k1) * (((n - k1).factorial : ℂ))⁻¹)) *
          f1JetCoeff N r (f1JetPow N 1 B n) x q.1 q.2 := by
    have hzero : ∀ k1 ∈ Finset.range (N + 1), ∀ k2 ∈ Finset.range (N + 1),
        (c ^ k1 * ((k1.factorial : ℂ))⁻¹) * (d ^ k2 * ((k2.factorial : ℂ))⁻¹) *
          f1JetCoeff N r (f1JetPow N 1 B (k1 + k2)) x q.1 q.2 =
        ∑ n ∈ Finset.range (N + 1),
          if k1 + k2 = n then
            (c ^ k1 * ((k1.factorial : ℂ))⁻¹) * (d ^ k2 * ((k2.factorial : ℂ))⁻¹) *
              f1JetCoeff N r (f1JetPow N 1 B n) x q.1 q.2
          else 0 := by
      intro k1 _ k2 _
      by_cases hle : k1 + k2 ≤ N
      · rw [Finset.sum_eq_single (k1 + k2)]
        · simp
        · intro n _ hn; rw [ite_eq_right (fun h => absurd h.symm hn)]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hnot
      · have h0 := (s1JetEqOn_iff_coeff N).mp (hpow_hi (k1 + k2) (by omega)) r hr x q hq
        have h0' : f1JetCoeff N r (f1JetPow N 1 B (k1 + k2)) x q.1 q.2 = 0 := by
          simpa [f1JetCoeff] using h0
        rw [h0', mul_zero]
        symm
        exact Finset.sum_eq_zero fun n hn => ite_eq_right fun h => by
          have := Finset.mem_range.mp hn; omega
    rw [Finset.sum_congr rfl fun k1 hk1 => Finset.sum_congr rfl fun k2 hk2 => hzero k1 hk1 k2 hk2]
    rw [Finset.sum_comm]
    have hswap :
        (∑ k2 ∈ Finset.range (N + 1), ∑ k1 ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
          if k1 + k2 = n then
            (c ^ k1 * ((k1.factorial : ℂ))⁻¹) * (d ^ k2 * ((k2.factorial : ℂ))⁻¹) *
              f1JetCoeff N r (f1JetPow N 1 B n) x q.1 q.2
          else 0) =
        ∑ n ∈ Finset.range (N + 1), ∑ k1 ∈ Finset.range (N + 1), ∑ k2 ∈ Finset.range (N + 1),
          if k1 + k2 = n then
            (c ^ k1 * ((k1.factorial : ℂ))⁻¹) * (d ^ k2 * ((k2.factorial : ℂ))⁻¹) *
              f1JetCoeff N r (f1JetPow N 1 B n) x q.1 q.2
          else 0 := by
      calc
        _ = ∑ k2 ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1), ∑ k1 ∈ Finset.range (N + 1), _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ n ∈ Finset.range (N + 1), ∑ k2 ∈ Finset.range (N + 1), ∑ k1 ∈ Finset.range (N + 1), _ :=
            Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [Finset.sum_mul]
    have hcoll : ∀ k1 ∈ Finset.range (N + 1),
        (∑ k2 ∈ Finset.range (N + 1),
          if k1 + k2 = n then
            (c ^ k1 * ((k1.factorial : ℂ))⁻¹) * (d ^ k2 * ((k2.factorial : ℂ))⁻¹) *
              f1JetCoeff N r (f1JetPow N 1 B n) x q.1 q.2
          else 0) =
        if k1 ≤ n then
          (c ^ k1 * ((k1.factorial : ℂ))⁻¹) * (d ^ (n - k1) * (((n - k1).factorial : ℂ))⁻¹) *
            f1JetCoeff N r (f1JetPow N 1 B n) x q.1 q.2
        else 0 := by
      intro k1 _
      by_cases h1 : k1 ≤ n
      · rw [ite_eq_left (h1), Finset.sum_eq_single (n - k1)]
        · rw [ite_eq_left ((by omega))]
        · intro k2 _ hk2; rw [ite_eq_right (fun h => absurd (by omega) hk2)]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [ite_eq_right (fun h => absurd h h1)]
        exact Finset.sum_eq_zero fun k2 _ => ite_eq_right fun h => by omega
    rw [Finset.sum_congr rfl hcoll, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k1; simp only [Finset.mem_range, Finset.mem_filter]; omega
  rw [hgroup]
  refine Finset.sum_congr rfl fun n _ => by rw [s1Binom_div_sum c d n]

private theorem s1JetExp_inv_right (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {B : F1JetSym N} (hB : s1JetAna N 1 U B) (hBid : f1JetInIdeal N U B) :
    f1JetEqOn N U (f1JetProd N N N (f1JetExp N B) (f1JetExp N (f1JetNeg N B))) (f1JetOne N) := by
  have h1 : f1JetSmul N 1 B = B := by ext d y p; simp [f1JetSmul]
  have h2 : f1JetSmul N (-1) B = f1JetNeg N B := by ext d y p; simp [f1JetSmul, f1JetNeg]
  have h3 := s1JetExp_add_comm N hU hUc hB hBid 1 (-1)
  have h0 : (1 : ℂ) + (-1 : ℂ) = 0 := by ring
  rw [h1, h2, h0] at h3
  have hexp0 : f1JetEqOn N U (f1JetExp N (f1JetSmul N 0 B)) (f1JetOne N) := by
    rw [s1JetEqOn_iff_coeff]
    intro r hr d q hq
    unfold f1JetCoeff f1JetExp
    rw [map_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
    · simp [f1JetPow]
    · intro k _ hk0
      rw [map_smul, Polynomial.coeff_smul, smul_eq_mul]
      have hz : f1JetEqOn N U (f1JetPow N 1 (f1JetSmul N 0 B) k) (fun _ _ _ => 0) := by
        cases k with
        | zero => exact absurd rfl hk0
        | succ k' =>
          rw [s1JetEqOn_iff_coeff]
          intro a ha x z hz'
          have hzr : f1JetCoeff N a (fun _ _ _ => 0) x z.1 z.2 = 0 := by simp [f1JetCoeff]
          rw [hzr]
          change f1JetCoeff N a (f1JetProd N 1 (k' * 1) (f1JetSmul N 0 B) _) x z.1 z.2 = 0
          rw [s1JetCoeff_prod N a ha]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjN : j ≤ N := by have := Finset.mem_range.mp hj; omega
          rw [s1JetCoeff_smul]
          have hs := s1ZProd_smul_left 1 (k' * 1) hU 0 (P := f1JetCoeff N j B)
            (Q := f1JetCoeff N (a - j) (f1JetPow N 1 (f1JetSmul N 0 B) k'))
            (fun i => ((hB j hjN).2.2.2.1 i).1) x z hz'
          rw [hs]; simp [f1ZSmul]
      have h0' := (s1JetEqOn_iff_coeff N).mp hz r hr d q hq
      change ((k.factorial : ℂ))⁻¹ * f1JetCoeff N r (f1JetPow N 1 (f1JetSmul N 0 B) k) d q.1 q.2 = 0
      rw [h0']; simp [f1JetCoeff]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) hnot
  intro d q hq; exact (h3 d q hq).trans (hexp0 d q hq)

private theorem s1JetExp_inv_left (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {B : F1JetSym N} (hB : s1JetAna N 1 U B) (hBid : f1JetInIdeal N U B) :
    f1JetEqOn N U (f1JetProd N N N (f1JetExp N (f1JetNeg N B)) (f1JetExp N B)) (f1JetOne N) := by
  have hBneg : s1JetAna N 1 U (f1JetNeg N B) := s1JetAna_neg hB
  have hBnegid : f1JetInIdeal N U (f1JetNeg N B) := fun d q hq => by
    rw [s1JetCoeff_neg]; simp [f1ZSmul, hBid d q hq]
  have hnn : f1JetNeg N (f1JetNeg N B) = B := by ext d y p; simp [f1JetNeg]
  have h := s1JetExp_inv_right N hU hUc hBneg hBnegid
  rwa [hnn] at h

private theorem s1JetExp_adjoint (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {B : F1JetSym N} (hB : s1JetAna N 1 U B) (hBid : f1JetInIdeal N U B) :
    f1JetEqOn N U (f1JetAdjoint N N (f1JetExp N B)) (f1JetExp N (f1JetAdjoint N 1 B)) := by
  have hBa : s1JetAna N 1 U (f1JetAdjoint N 1 B) := s1JetAna_adjoint hB
  have hBaid : f1JetInIdeal N U (f1JetAdjoint N 1 B) := fun d q hq => by
    rw [s1JetCoeff_adjoint N 0 (Nat.zero_le N)]
    have hz : f1ZEqOn U (f1JetCoeff N 0 B) f1ZZero := fun d' z hz => hBid d' z hz
    rw [s1ZAdjoint_congr hU hUc 1 hz d q hq]
    have h0 := s1ZAdjoint_smul 1 hU hUc 0 (P := f1ZZero)
      (fun r => (s1ZIsAnalytic_zero hU hUc 1).2.2.2.1 r |>.1) d q hq
    have hsm : f1ZSmul 0 f1ZZero = f1ZZero := by ext x y z; simp [f1ZSmul, f1ZZero]
    rw [hsm] at h0; simpa [f1ZSmul] using h0
  have hpow_adj : ∀ k : ℕ, k ≤ N →
      f1JetEqOn N U (f1JetAdjoint N (k * 1) (f1JetPow N 1 B k))
        (f1JetPow N 1 (f1JetAdjoint N 1 B) k) := by
    intro k hk
    induction k with
    | zero =>
      rw [s1JetEqOn_iff_coeff]
      intro r hr d q hq
      simp only [Nat.cast_zero, zero_mul, f1JetPow]
      rw [s1JetCoeff_adjoint N r hr, s1JetCoeff_one N r hr]
      split_ifs
      · unfold f1ZAdjoint f1ZOne
        have hto : f1ToDrop 0 (f1OfDrop 0 f1DropOne) = f1DropOne := by
          ext i y p; unfold f1ToDrop f1OfDrop
          simp only [sub_le_self_iff, Nat.cast_nonneg, ite_true, sub_sub_cancel, Int.toNat_natCast]
        rw [hto]
        unfold f1OfDrop
        split_ifs
        · exact s1DropAdjoint_one _ q
        · rfl
      · have h0 := s1ZAdjoint_smul 0 hU hUc 0 (P := f1ZZero)
          (fun i => (s1ZIsAnalytic_zero hU hUc 0).2.2.2.1 i |>.1) d q hq
        have hsm : f1ZSmul 0 f1ZZero = f1ZZero := by ext x y z; simp [f1ZSmul, f1ZZero]
        rw [hsm] at h0; simpa [f1ZSmul, f1ZZero] using h0
    | succ k ih =>
      have hk1 := ih (by omega)
      have hpow_k := (s1JetPow_coeff_zero_lt N 1 hU hUc hB hBid k).1
      have hpow_ak := (s1JetPow_coeff_zero_lt N 1 hU hUc hBa hBaid k).1
      have heq : ((k + 1 : ℕ) : ℤ) * 1 = 1 + (k : ℤ) * 1 := by push_cast; ring
      have h1 : f1JetEqOn N U (f1JetAdjoint N (((k + 1 : ℕ) : ℤ) * 1) (f1JetPow N 1 B (k + 1)))
          (f1JetProd N (k * 1) 1 (f1JetAdjoint N (k * 1) (f1JetPow N 1 B k)) (f1JetAdjoint N 1 B)) := by
        intro d q hq; rw [heq]
        exact s1JetAdjoint_prod N hU hUc hB hpow_k d q hq
      have h2 := s1JetProd_congr N hU (k * 1) 1 (Q := f1JetAdjoint N 1 B) (Q' := f1JetAdjoint N 1 B) hk1 (fun _ _ _ => rfl)
      have h3 := s1JetPow_add N 1 zero_le_one hU hUc hBa hBaid k 1
      have hB1 : f1JetEqOn N U (f1JetPow N 1 (f1JetAdjoint N 1 B) 1) (f1JetAdjoint N 1 B) := by
        have h := s1JetProd_one_right N hU hUc 1 hBa
        intro d q hq; exact h d q hq
      intro d q hq
      rw [h1 d q hq, h2 d q hq]
      have hcon := s1JetProd_congr N hU (k * 1) (1 * 1)
        (P := f1JetPow N 1 (f1JetAdjoint N 1 B) k) (P' := f1JetPow N 1 (f1JetAdjoint N 1 B) k)
        (fun _ _ _ => rfl) (fun x z hz => (hB1 x z hz).symm) d q hq
      simp only [Nat.cast_one, one_mul] at hcon h3
      exact hcon.trans (h3 d q hq)
  rw [s1JetEqOn_iff_coeff]
  intro r hr d q hq
  rw [s1JetCoeff_adjoint N r hr]
  have hexp_lhs : f1JetCoeff N r (f1JetExp N B) =
      fun x y p => ∑ k ∈ Finset.range (N + 1),
        ((k.factorial : ℂ))⁻¹ * f1JetCoeff N r (f1JetPow N 1 B k) x y p := by
    ext x y p; unfold f1JetCoeff f1JetExp
    rw [map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun k _ => by rw [map_smul, Polynomial.coeff_smul, smul_eq_mul]
  have hexp_rhs : f1JetCoeff N r (f1JetExp N (f1JetAdjoint N 1 B)) =
      fun x y p => ∑ k ∈ Finset.range (N + 1),
        ((k.factorial : ℂ))⁻¹ * f1JetCoeff N r (f1JetPow N 1 (f1JetAdjoint N 1 B) k) x y p := by
    ext x y p; unfold f1JetCoeff f1JetExp
    rw [map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun k _ => by rw [map_smul, Polynomial.coeff_smul, smul_eq_mul]
  rw [hexp_lhs, hexp_rhs]
  have hsum : ∀ s : Finset ℕ, (∀ k ∈ s, k ≤ N) →
      f1ZAdjoint N (fun x y p => ∑ k ∈ s, ((k.factorial : ℂ))⁻¹ * f1JetCoeff N r (f1JetPow N 1 B k) x y p) d q.1 q.2 =
      ∑ k ∈ s, ((k.factorial : ℂ))⁻¹ * f1ZAdjoint N (f1JetCoeff N r (f1JetPow N 1 B k)) d q.1 q.2 := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      have h0 := s1ZAdjoint_smul N hU hUc 0 (P := f1ZZero)
        (fun i => (s1ZIsAnalytic_zero hU hUc N).2.2.2.1 i |>.1) d q hq
      have hsm : f1ZSmul 0 f1ZZero = f1ZZero := by ext x y z; simp [f1ZSmul, f1ZZero]
      rw [hsm] at h0; simp only [f1ZSmul, zero_mul] at h0; simp only [Finset.sum_empty]; exact h0
    | insert a s ha ih =>
      have haN : a ≤ N := hs a (Finset.mem_insert_self a s)
      have hsplit : (fun x y p => ∑ k ∈ insert a s, ((k.factorial : ℂ))⁻¹ * f1JetCoeff N r (f1JetPow N 1 B k) x y p) =
          f1ZAdd (f1ZSmul ((a.factorial : ℂ))⁻¹ (f1JetCoeff N r (f1JetPow N 1 B a)))
            (fun x y p => ∑ k ∈ s, f1ZSmul ((k.factorial : ℂ))⁻¹ (f1JetCoeff N r (f1JetPow N 1 B k)) x y p) := by
        ext x y z; exact Finset.sum_insert ha
      have hAa := s1ZIsAnalytic_of_le (by omega : (a : ℤ) * 1 ≤ N)
        ((s1JetPow_coeff_zero_lt N 1 hU hUc hB hBid a).1 r hr)
      have hAs := s1ZIsAnalytic_finset_sum s hU hUc N
        (fun k => f1ZSmul ((k.factorial : ℂ))⁻¹ (f1JetCoeff N r (f1JetPow N 1 B k))) fun k hk =>
          s1ZIsAnalytic_smul ((k.factorial : ℂ))⁻¹
            (s1ZIsAnalytic_of_le (by have := hs k (Finset.mem_insert_of_mem hk); omega : (k : ℤ) * 1 ≤ N)
              ((s1JetPow_coeff_zero_lt N 1 hU hUc hB hBid k).1 r hr))
      rw [hsplit, s1ZAdjoint_add N hU hUc (fun i => ((s1ZIsAnalytic_smul _ hAa).2.2.2.1 i).1)
        (fun i => (hAs.2.2.2.1 i).1) d q hq, Finset.sum_insert ha]
      simp only [f1ZAdd]
      rw [s1ZAdjoint_smul N hU hUc _ (fun i => (hAa.2.2.2.1 i).1) d q hq]
      change ((a.factorial : ℂ))⁻¹ * f1ZAdjoint N (f1JetCoeff N r (f1JetPow N 1 B a)) d q.1 q.2 +
        f1ZAdjoint N (fun x y p => ∑ k ∈ s, ((k.factorial : ℂ))⁻¹ * f1JetCoeff N r (f1JetPow N 1 B k) x y p) d q.1 q.2 = _
      rw [ih fun k hk => hs k (Finset.mem_insert_of_mem hk)]
  rw [hsum (Finset.range (N + 1)) (fun k hk => Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hord := s1ZAdjoint_order_indep hU hUc (by omega : (k : ℤ) * 1 ≤ N)
    ((s1JetPow_coeff_zero_lt N 1 hU hUc hB hBid k).1 r hr).1 d q hq
  rw [hord]
  have hp := (s1JetEqOn_iff_coeff N).mp (hpow_adj k hkN) r hr d q hq
  rw [s1JetCoeff_adjoint N r hr] at hp
  rw [hp]

/-! ### Adjoint Action `Ad(exp B)(P) = exp(ad B)(P)` and Filtration / Principal Symbol Preservation -/

private def s1JetComm (N : ℕ) (m n : ℤ) (P Q : F1JetSym N) : F1JetSym N :=
  f1JetSub N (f1JetProd N m n P Q) (f1JetProd N n m Q P)

private def s1JetAdStep (N : ℕ) (m : ℤ) (B : F1JetSym N) (P : F1JetSym N) : F1JetSym N :=
  s1JetComm N 1 m B P

private theorem s1JetAdStep_ana (N : ℕ) (m : ℤ) {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) {B P : F1JetSym N} (hB : s1JetAna N 1 U B) (hP : s1JetAna N m U P) :
    s1JetAna N m U (s1JetAdStep N m B P) := by
  intro r hr
  have heq : f1JetCoeff N r (s1JetAdStep N m B P) =
      fun d y p => ∑ a ∈ Finset.range (r + 1),
        f1ZComm 1 m (f1JetCoeff N a B) (f1JetCoeff N (r - a) P) d y p := by
    ext d y p
    unfold s1JetAdStep s1JetComm f1ZComm
    rw [s1JetCoeff_sub, s1JetCoeff_prod N r hr, s1JetCoeff_prod N r hr]
    simp only [f1ZSub]
    have hbij := Finset.sum_bij (s := Finset.range (r + 1)) (t := Finset.range (r + 1))
      (f := fun a => f1ZProd m 1 (f1JetCoeff N a P) (f1JetCoeff N (r - a) B) d y p)
      (g := fun a => f1ZProd m 1 (f1JetCoeff N (r - a) P) (f1JetCoeff N a B) d y p)
      (fun a _ => r - a) (fun a ha => Finset.mem_range.mpr (by omega))
      (fun a1 ha1 a2 ha2 heq => by have := Finset.mem_range.mp ha1; have := Finset.mem_range.mp ha2; omega)
      (fun b hb => ⟨r - b, Finset.mem_range.mpr (by omega), by have := Finset.mem_range.mp hb; omega⟩)
      (fun a ha => by have := Finset.mem_range.mp ha; congr 1; congr 1; omega)
    rw [hbij, ← Finset.sum_sub_distrib]
  rw [heq]
  refine s1ZIsAnalytic_finset_sum (Finset.range (r + 1)) hU hUc m _ fun a ha => ?_
  have h1 := s1ZIsAnalytic_comm (hB a (by have := Finset.mem_range.mp ha; omega)) (hP (r - a) (by omega))
  simpa only [add_sub_cancel_left] using h1

private theorem s1JetAdStep_iter_ana (N : ℕ) (m : ℤ) {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) {B P : F1JetSym N} (hB : s1JetAna N 1 U B) (hBid : f1JetInIdeal N U B)
    (hP : s1JetAna N m U P) (k : ℕ) :
    s1JetAna N m U ((s1JetAdStep N m B)^[k] P) ∧
    (∀ r < k, r ≤ N → f1ZEqOn U (f1JetCoeff N r ((s1JetAdStep N m B)^[k] P)) f1ZZero) ∧
    (∀ q ∈ U, f1JetPrincipal N m ((s1JetAdStep N m B)^[k] P) q =
      (f1JetPoissonStep N (f1JetPrincipal N 1 B))^[k] (f1JetPrincipal N m P) q) := by
  induction k with
  | zero => exact ⟨hP, fun r hr => absurd hr (Nat.not_lt_zero r), fun q _ => rfl⟩
  | succ k ih =>
    have ha : s1JetAna N m U ((s1JetAdStep N m B)^[k + 1] P) := by
      rw [Function.iterate_succ_apply']; exact s1JetAdStep_ana N m hU hUc hB ih.1
    refine ⟨ha, fun r hr hrN d q hq => ?_, fun q hq => ?_⟩
    · rw [Function.iterate_succ_apply']
      change f1JetCoeff N r (f1JetSub N (f1JetProd N 1 m B ((s1JetAdStep N m B)^[k] P))
        (f1JetProd N m 1 ((s1JetAdStep N m B)^[k] P) B)) d q.1 q.2 = 0
      rw [s1JetCoeff_sub, s1JetCoeff_prod N r hrN, s1JetCoeff_prod N r hrN]
      have h1 : (∑ a ∈ Finset.range (r + 1),
          f1ZProd 1 m (f1JetCoeff N a B) (f1JetCoeff N (r - a) ((s1JetAdStep N m B)^[k] P)) d q.1 q.2) = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        have har : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        by_cases ha0 : a = 0
        · subst ha0
          have hz : f1ZEqOn U (f1JetCoeff N 0 B) f1ZZero := fun d' z hz => hBid d' z hz
          rw [s1ZProd_congr hU 1 m hz (fun _ _ _ => rfl) d q hq]
          have h0 := s1ZProd_smul_left 1 m hU 0 (P := f1ZZero) (Q := f1JetCoeff N r ((s1JetAdStep N m B)^[k] P))
            (fun s => (s1ZIsAnalytic_zero hU hUc 1).2.2.2.1 s |>.1) d q hq
          have hsm : f1ZSmul 0 f1ZZero = f1ZZero := by ext x y z; simp [f1ZSmul, f1ZZero]
          rw [hsm] at h0; simpa [f1ZSmul] using h0
        · have hz := ih.2.1 (r - a) (by omega) (by omega)
          rw [s1ZProd_congr hU 1 m (fun _ _ _ => rfl) hz d q hq]
          have h0 := s1ZProd_smul_right 1 m hU 0 (P := f1JetCoeff N a B) (Q := f1ZZero)
            (fun s => (s1ZIsAnalytic_zero hU hUc m).2.2.2.1 s |>.1) d q hq
          have hsm : f1ZSmul 0 f1ZZero = f1ZZero := by ext x y z; simp [f1ZSmul, f1ZZero]
          rw [hsm] at h0; simpa [f1ZSmul] using h0
      have h2 : (∑ a ∈ Finset.range (r + 1),
          f1ZProd m 1 (f1JetCoeff N a ((s1JetAdStep N m B)^[k] P)) (f1JetCoeff N (r - a) B) d q.1 q.2) = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        have har' : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        by_cases har : a = r
        · subst har; rw [Nat.sub_self]
          have hz : f1ZEqOn U (f1JetCoeff N 0 B) f1ZZero := fun d' z hz => hBid d' z hz
          rw [s1ZProd_congr hU m 1 (fun _ _ _ => rfl) hz d q hq]
          have h0 := s1ZProd_smul_right m 1 hU 0 (P := f1JetCoeff N a ((s1JetAdStep N m B)^[k] P)) (Q := f1ZZero)
            (fun s => (s1ZIsAnalytic_zero hU hUc 1).2.2.2.1 s |>.1) d q hq
          have hsm : f1ZSmul 0 f1ZZero = f1ZZero := by ext x y z; simp [f1ZSmul, f1ZZero]
          rw [hsm] at h0; simpa [f1ZSmul] using h0
        · have hz := ih.2.1 a (by omega) (by omega)
          rw [s1ZProd_congr hU m 1 hz (fun _ _ _ => rfl) d q hq]
          have h0 := s1ZProd_smul_left m 1 hU 0 (P := f1ZZero) (Q := f1JetCoeff N (r - a) B)
            (fun s => (s1ZIsAnalytic_zero hU hUc m).2.2.2.1 s |>.1) d q hq
          have hsm : f1ZSmul 0 f1ZZero = f1ZZero := by ext x y z; simp [f1ZSmul, f1ZZero]
          rw [hsm] at h0; simpa [f1ZSmul] using h0
      simp [f1ZSub, h1, h2]
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      -- Compare coefficients of ε^r on both sides
      let Q := (s1JetAdStep N m B)^[k] P
      have hQeq : ∀ w ∈ U, f1JetPrincipal N m Q w =
          (f1JetPoissonStep N (f1JetPrincipal N 1 B))^[k] (f1JetPrincipal N m P) w := ih.2.2
      have hcoeff_eq : ∀ r ≤ N,
          (coefficientPolynomial N (f1JetPrincipal N m (s1JetAdStep N m B Q) q)).coeff r =
          (coefficientPolynomial N (f1JetPoissonStep N (f1JetPrincipal N 1 B)
            ((f1JetPoissonStep N (f1JetPrincipal N 1 B))^[k] (f1JetPrincipal N m P)) q)).coeff r := by
        intro r hr
        have hLHS : (coefficientPolynomial N (f1JetPrincipal N m (s1JetAdStep N m B Q) q)).coeff r =
            ∑ a ∈ Finset.range (r + 1),
              f1Poisson (f1Principal 1 (f1JetCoeff N a B)) (f1Principal m (f1JetCoeff N (r - a) Q)) q := by
          change f1JetCoeff N r (s1JetAdStep N m B Q) m q.1 q.2 = _
          unfold s1JetAdStep s1JetComm
          rw [s1JetCoeff_sub, s1JetCoeff_prod N r hr, s1JetCoeff_prod N r hr]
          simp only [f1ZSub]
          have hbij := Finset.sum_bij (s := Finset.range (r + 1)) (t := Finset.range (r + 1))
            (f := fun a => f1ZProd m 1 (f1JetCoeff N a Q) (f1JetCoeff N (r - a) B) m q.1 q.2)
            (g := fun a => f1ZProd m 1 (f1JetCoeff N (r - a) Q) (f1JetCoeff N a B) m q.1 q.2)
            (fun a _ => r - a) (fun a ha => Finset.mem_range.mpr (by omega))
            (fun a1 ha1 a2 ha2 heq => by have := Finset.mem_range.mp ha1; have := Finset.mem_range.mp ha2; omega)
            (fun b hb => ⟨r - b, Finset.mem_range.mpr (by omega), by have := Finset.mem_range.mp hb; omega⟩)
            (fun a ha => by have := Finset.mem_range.mp ha; congr 1; congr 1; omega)
          rw [hbij, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hp := (s1ZComm_principal 1 m (f1JetCoeff N a B) (f1JetCoeff N (r - a) Q)).2 q hq
          simpa only [add_sub_cancel_left, f1Principal, f1ZComm, f1ZSub] using hp
        have hRHS : (coefficientPolynomial N (f1JetPoissonStep N (f1JetPrincipal N 1 B)
            ((f1JetPoissonStep N (f1JetPrincipal N 1 B))^[k] (f1JetPrincipal N m P)) q)).coeff r =
            ∑ a ∈ Finset.range (r + 1),
              f1Poisson (fun w => (coefficientPolynomial N (f1JetPrincipal N 1 B w)).coeff a)
                (fun w => (coefficientPolynomial N
                  ((f1JetPoissonStep N (f1JetPrincipal N 1 B))^[k] (f1JetPrincipal N m P) w)).coeff (r - a)) q := by
          rw [s1JetPoissonStep_def, s1CoeffPoly_sum_param, Polynomial.finsetSum_coeff, Finset.sum_eq_single r]
          · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
          · intro j _ hjr; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hjr.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) hnot
        rw [hLHS, hRHS]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hEq2 : Set.EqOn (f1Principal m (f1JetCoeff N (r - a) Q))
            (fun w => (coefficientPolynomial N
              ((f1JetPoissonStep N (f1JetPrincipal N 1 B))^[k] (f1JetPrincipal N m P) w)).coeff (r - a)) U := by
          intro w hw; dsimp only; rw [← hQeq w hw]; rfl
        unfold f1Poisson
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [s1DY_eq_fun, s1DP_eq_fun]
        rw [s1DirD_congr (s1DirY i) hU hEq2 hq, s1DirD_congr (s1DirP i) hU hEq2 hq]
        rfl
      have hpoly : coefficientPolynomial N (f1JetPrincipal N m (s1JetAdStep N m B Q) q) =
          coefficientPolynomial N (f1JetPoissonStep N (f1JetPrincipal N 1 B)
            ((f1JetPoissonStep N (f1JetPrincipal N 1 B))^[k] (f1JetPrincipal N m P)) q) := by
        ext r
        by_cases hr : r ≤ N
        · exact hcoeff_eq r hr
        · have h1 := Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le
            (coefficientPolynomial_degree_lt N (f1JetPrincipal N m (s1JetAdStep N m B Q) q))
            (by exact_mod_cast (show N < r by omega)))
          have h2 := Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le
            (coefficientPolynomial_degree_lt N (f1JetPoissonStep N (f1JetPrincipal N 1 B)
              ((f1JetPoissonStep N (f1JetPrincipal N 1 B))^[k] (f1JetPrincipal N m P)) q))
            (by exact_mod_cast (show N < r by omega)))
          rw [h1, h2]
      rw [← coefficientPolynomial_represents N (f1JetPrincipal N m (s1JetAdStep N m B Q) q),
        ← coefficientPolynomial_represents N (f1JetPoissonStep N (f1JetPrincipal N 1 B)
          ((f1JetPoissonStep N (f1JetPrincipal N 1 B))^[k] (f1JetPrincipal N m P)) q), hpoly]

/-- Binomial formula for `(ad B)^n (P) = ∑_{b=0}^n (-1)^b C(n, b) B^{n-b} P B^b`. -/
private theorem s1JetAdStep_iter_binom (N : ℕ) (m : ℤ) {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) {B P : F1JetSym N} (hB : s1JetAna N 1 U B) (hBid : f1JetInIdeal N U B)
    (hP : s1JetAna N m U P) (n : ℕ) :
    f1JetEqOn N U ((s1JetAdStep N m B)^[n] P)
      (fun d y p => ∑ b ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ b * (n.choose b : ℂ)) •
          f1JetProd N ((n - b : ℕ) * 1 + m) ((b : ℕ) * 1)
            (f1JetProd N ((n - b : ℕ) * 1) m (f1JetPow N 1 B (n - b)) P)
            (f1JetPow N 1 B b) d y p) := by
  induction n with
  | zero =>
    intro d q hq
    simp only [Function.iterate_zero, id_eq, Finset.range_one, Finset.sum_singleton,
      pow_zero, Nat.choose_self, Nat.cast_one, mul_one, one_smul, Nat.sub_self, Nat.cast_zero,
      zero_add]
    have h1 := s1JetProd_one_left N hU hUc m hP
    have h2 := s1JetProd_one_right N hU hUc m (s1JetAna_congr hP (fun x z hz => (h1 x z hz).symm))
    exact (h1 d q hq).symm.trans (h2 d q hq).symm
  | succ n ih =>
    -- Expand [B, ∑ b, (-1)^b C(n,b) B^{n-b} P B^b] using Pascal's rule
    let term : ℕ → ℕ → F1JetSym N := fun a b =>
      f1JetProd N ((a : ℤ) * 1 + m) ((b : ℤ) * 1)
        (f1JetProd N ((a : ℤ) * 1) m (f1JetPow N 1 B a) P) (f1JetPow N 1 B b)
    have hterm_ana : ∀ a b : ℕ, s1JetAna N ((a : ℤ) * 1 + m + (b : ℤ) * 1) U (term a b) := fun a b =>
      s1JetAna_prod hU hUc
        (s1JetAna_prod hU hUc (s1JetPow_coeff_zero_lt N 1 hU hUc hB hBid a).1 hP)
        (s1JetPow_coeff_zero_lt N 1 hU hUc hB hBid b).1
    have hB_left : ∀ a b : ℕ, f1JetEqOn N U
        (f1JetProd N 1 ((a : ℤ) * 1 + m + (b : ℤ) * 1) B (term a b)) (term (a + 1) b) := by
      intro a b
      have hpa := (s1JetPow_coeff_zero_lt N 1 hU hUc hB hBid a).1
      have hpb := (s1JetPow_coeff_zero_lt N 1 hU hUc hB hBid b).1
      have h1 := s1JetProd_assoc N hU hUc hB (s1JetAna_prod hU hUc hpa hP) hpb
      have h2 := s1JetProd_assoc N hU hUc hB hpa hP
      intro d q hq
      have hheq : (1 : ℤ) + ((a : ℤ) * 1 + m) = ((a + 1 : ℕ) : ℤ) * 1 + m := by push_cast; ring
      have h1' := h1 d q hq
      rw [← h1']
      change f1JetProd N (1 + ((a : ℤ) * 1 + m)) ((b : ℤ) * 1)
          (f1JetProd N 1 ((a : ℤ) * 1 + m) B (f1JetProd N ((a : ℤ) * 1) m (f1JetPow N 1 B a) P))
          (f1JetPow N 1 B b) d q.1 q.2 = _
      have hcon := s1JetProd_congr N hU (1 + ((a : ℤ) * 1 + m)) ((b : ℤ) * 1)
        (Q := f1JetPow N 1 B b) (Q' := f1JetPow N 1 B b)
        (fun x z hz => (h2 x z hz).symm) (fun _ _ _ => rfl) d q hq
      rw [hcon]
      have hstep : f1JetProd N (1 + (a : ℤ) * 1) m (f1JetProd N 1 ((a : ℤ) * 1) B (f1JetPow N 1 B a)) P =
          f1JetProd N (((a + 1 : ℕ) : ℤ) * 1) m (f1JetPow N 1 B (a + 1)) P := by
        have he : (1 : ℤ) + (a : ℤ) * 1 = ((a + 1 : ℕ) : ℤ) * 1 := by push_cast; ring
        rw [he]; rfl
      rw [hheq, hstep]
    have hB_right : ∀ a b : ℕ, f1JetEqOn N U
        (f1JetProd N ((a : ℤ) * 1 + m + (b : ℤ) * 1) 1 (term a b) B) (term a (b + 1)) := by
      intro a b
      have hpa := (s1JetPow_coeff_zero_lt N 1 hU hUc hB hBid a).1
      have hpb := (s1JetPow_coeff_zero_lt N 1 hU hUc hB hBid b).1
      have h1 := s1JetProd_assoc N hU hUc (s1JetAna_prod hU hUc hpa hP) hpb hB
      have hB1 : f1JetEqOn N U (f1JetPow N 1 B 1) B := s1JetProd_one_right N hU hUc 1 hB
      have h2 := s1JetPow_add N 1 zero_le_one hU hUc hB hBid b 1
      intro d q hq
      rw [h1 d q hq]
      have heq : (b : ℤ) * 1 + 1 = ((b + 1 : ℕ) : ℤ) * 1 := by push_cast; ring
      rw [heq]
      refine s1JetProd_congr N hU ((a : ℤ) * 1 + m) (((b + 1 : ℕ) : ℤ) * 1) (fun _ _ _ => rfl)
        (fun x z hz => ?_) d q hq
      have hcon := s1JetProd_congr N hU ((b : ℤ) * 1) 1
        (P := f1JetPow N 1 B b) (P' := f1JetPow N 1 B b)
        (fun _ _ _ => rfl) (fun u w hw => (hB1 u w hw).symm) x z hz
      have h2' : f1JetProd N ((b : ℤ) * 1) 1 (f1JetPow N 1 B b) (f1JetPow N 1 B 1) x z.1 z.2 =
          f1JetPow N 1 B (b + 1) x z.1 z.2 := by
        simpa only [Nat.cast_one, one_mul] using h2 x z hz
      exact hcon.trans h2'
    -- Now lift the IH order bound from m to n + m and compute [B, ih]
    let M : ℤ := (n : ℤ) + m
    have hMge : m ≤ M := by omega
    have hterm_M : ∀ b ∈ Finset.range (n + 1), s1JetAna N M U (term (n - b) b) := by
      intro b hb
      have hbn : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      have heq : ((n - b : ℕ) : ℤ) * 1 + m + (b : ℤ) * 1 = M := by
        simp only [M]; omega
      have h := hterm_ana (n - b) b
      rwa [heq] at h
    have hQana : s1JetAna N m U ((s1JetAdStep N m B)^[n] P) :=
      (s1JetAdStep_iter_ana N m hU hUc hB hBid hP n).1
    rw [s1JetEqOn_iff_coeff]
    intro r hr d q hq
    rw [Function.iterate_succ_apply']
    have hord1 : f1JetEqOn N U (f1JetProd N 1 m B ((s1JetAdStep N m B)^[n] P))
        (f1JetProd N 1 M B (fun d y p => ∑ b ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ b * (n.choose b : ℂ)) • term (n - b) b d y p)) := by
      intro x z hz
      rw [← s1JetProd_order_indep N hU (le_refl 1) hMge hB hQana x z hz]
      exact s1JetProd_congr N hU 1 M (fun _ _ _ => rfl) ih x z hz
    have hord2 : f1JetEqOn N U (f1JetProd N m 1 ((s1JetAdStep N m B)^[n] P) B)
        (f1JetProd N M 1 (fun d y p => ∑ b ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ b * (n.choose b : ℂ)) • term (n - b) b d y p) B) := by
      intro x z hz
      rw [← s1JetProd_order_indep N hU hMge (le_refl 1) hQana hB x z hz]
      exact s1JetProd_congr N hU M 1 ih (fun _ _ _ => rfl) x z hz
    have hstep_sub : f1JetCoeff N r (s1JetAdStep N m B ((s1JetAdStep N m B)^[n] P)) d q.1 q.2 =
        (∑ b ∈ Finset.range (n + 1), ((-1 : ℂ) ^ b * (n.choose b : ℂ)) *
          f1JetCoeff N r (term (n - b + 1) b) d q.1 q.2) -
        (∑ b ∈ Finset.range (n + 1), ((-1 : ℂ) ^ b * (n.choose b : ℂ)) *
          f1JetCoeff N r (term (n - b) (b + 1)) d q.1 q.2) := by
      change f1JetCoeff N r (f1JetSub N (f1JetProd N 1 m B ((s1JetAdStep N m B)^[n] P))
        (f1JetProd N m 1 ((s1JetAdStep N m B)^[n] P) B)) d q.1 q.2 = _
      rw [s1JetCoeff_sub]
      simp only [f1ZSub]
      have hL : f1JetCoeff N r (f1JetProd N 1 m B ((s1JetAdStep N m B)^[n] P)) d q.1 q.2 =
          ∑ b ∈ Finset.range (n + 1), ((-1 : ℂ) ^ b * (n.choose b : ℂ)) *
            f1JetCoeff N r (term (n - b + 1) b) d q.1 q.2 := by
        rw [(s1JetEqOn_iff_coeff N).mp hord1 r hr d q hq, s1JetCoeff_prod N r hr]
        have hsum_c : ∀ a ∈ Finset.range (r + 1),
            f1JetCoeff N (r - a) (fun x y p => ∑ b ∈ Finset.range (n + 1),
              ((-1 : ℂ) ^ b * (n.choose b : ℂ)) • term (n - b) b x y p) =
            fun x y p => ∑ b ∈ Finset.range (n + 1),
              ((-1 : ℂ) ^ b * (n.choose b : ℂ)) * f1JetCoeff N (r - a) (term (n - b) b) x y p := by
          intro a _; ext x y p; unfold f1JetCoeff
          rw [map_sum, Polynomial.finsetSum_coeff]
          refine Finset.sum_congr rfl fun b _ => by rw [map_smul, Polynomial.coeff_smul, smul_eq_mul]
        have hstepa : ∀ a ∈ Finset.range (r + 1),
            f1ZProd 1 M (f1JetCoeff N a B)
              (f1JetCoeff N (r - a) (fun x y p => ∑ b ∈ Finset.range (n + 1),
                ((-1 : ℂ) ^ b * (n.choose b : ℂ)) • term (n - b) b x y p)) d q.1 q.2 =
            ∑ b ∈ Finset.range (n + 1), ((-1 : ℂ) ^ b * (n.choose b : ℂ)) *
              f1ZProd 1 M (f1JetCoeff N a B) (f1JetCoeff N (r - a) (term (n - b) b)) d q.1 q.2 := by
          intro a ha
          rw [hsum_c a ha]
          change f1ZProd 1 M _ (fun x y p => ∑ b ∈ Finset.range (n + 1),
            f1ZSmul ((-1 : ℂ) ^ b * (n.choose b : ℂ)) (f1JetCoeff N (r - a) (term (n - b) b)) x y p) d q.1 q.2 = _
          rw [s1ZProd_finset_sum_right (Finset.range (n + 1)) 1 M hU hUc _
            (fun b => f1ZSmul ((-1 : ℂ) ^ b * (n.choose b : ℂ)) (f1JetCoeff N (r - a) (term (n - b) b)))
            (fun b hb => s1ZIsAnalytic_smul _ (hterm_M b hb (r - a) (by omega))) d q hq]
          refine Finset.sum_congr rfl fun b hb => ?_
          exact s1ZProd_smul_right 1 M hU _ (fun i => ((hterm_M b hb (r - a) (by omega)).2.2.2.1 i).1) d q hq
        dsimp only; rw [Finset.sum_congr rfl hstepa, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [← Finset.mul_sum]
        congr 1
        have hbn : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        have hMeq : ((n - b : ℕ) : ℤ) * 1 + m + (b : ℤ) * 1 = M := by simp only [M]; omega
        have hbl := (s1JetEqOn_iff_coeff N).mp (hB_left (n - b) b) r hr d q hq
        rw [hMeq, s1JetCoeff_prod N r hr] at hbl
        exact hbl
      have hR : f1JetCoeff N r (f1JetProd N m 1 ((s1JetAdStep N m B)^[n] P) B) d q.1 q.2 =
          ∑ b ∈ Finset.range (n + 1), ((-1 : ℂ) ^ b * (n.choose b : ℂ)) *
            f1JetCoeff N r (term (n - b) (b + 1)) d q.1 q.2 := by
        rw [(s1JetEqOn_iff_coeff N).mp hord2 r hr d q hq, s1JetCoeff_prod N r hr]
        have hsum_c : ∀ a ∈ Finset.range (r + 1),
            f1JetCoeff N a (fun x y p => ∑ b ∈ Finset.range (n + 1),
              ((-1 : ℂ) ^ b * (n.choose b : ℂ)) • term (n - b) b x y p) =
            fun x y p => ∑ b ∈ Finset.range (n + 1),
              ((-1 : ℂ) ^ b * (n.choose b : ℂ)) * f1JetCoeff N a (term (n - b) b) x y p := by
          intro a _; ext x y p; unfold f1JetCoeff
          rw [map_sum, Polynomial.finsetSum_coeff]
          refine Finset.sum_congr rfl fun b _ => by rw [map_smul, Polynomial.coeff_smul, smul_eq_mul]
        have hstepa : ∀ a ∈ Finset.range (r + 1),
            f1ZProd M 1 (f1JetCoeff N a (fun x y p => ∑ b ∈ Finset.range (n + 1),
                ((-1 : ℂ) ^ b * (n.choose b : ℂ)) • term (n - b) b x y p))
              (f1JetCoeff N (r - a) B) d q.1 q.2 =
            ∑ b ∈ Finset.range (n + 1), ((-1 : ℂ) ^ b * (n.choose b : ℂ)) *
              f1ZProd M 1 (f1JetCoeff N a (term (n - b) b)) (f1JetCoeff N (r - a) B) d q.1 q.2 := by
          intro a ha
          rw [hsum_c a ha]
          change f1ZProd M 1 (fun x y p => ∑ b ∈ Finset.range (n + 1),
            f1ZSmul ((-1 : ℂ) ^ b * (n.choose b : ℂ)) (f1JetCoeff N a (term (n - b) b)) x y p) _ d q.1 q.2 = _
          rw [s1ZProd_finset_sum_left (Finset.range (n + 1)) M 1 hU hUc
            (fun b => f1ZSmul ((-1 : ℂ) ^ b * (n.choose b : ℂ)) (f1JetCoeff N a (term (n - b) b))) _
            (fun b hb => s1ZIsAnalytic_smul _ (hterm_M b hb a (by have := Finset.mem_range.mp ha; omega))) d q hq]
          refine Finset.sum_congr rfl fun b hb => ?_
          exact s1ZProd_smul_left M 1 hU _
            (fun i => ((hterm_M b hb a (by have := Finset.mem_range.mp ha; omega)).2.2.2.1 i).1) d q hq
        dsimp only; rw [Finset.sum_congr rfl hstepa, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [← Finset.mul_sum]
        congr 1
        have hbn : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        have hMeq : ((n - b : ℕ) : ℤ) * 1 + m + (b : ℤ) * 1 = M := by simp only [M]; omega
        have hbr := (s1JetEqOn_iff_coeff N).mp (hB_right (n - b) b) r hr d q hq
        rw [hMeq, s1JetCoeff_prod N r hr] at hbr
        exact hbr
      rw [hL, hR]
    rw [hstep_sub]
    have hRHS_c : f1JetCoeff N r (fun x y p => ∑ b ∈ Finset.range (n + 2),
        ((-1 : ℂ) ^ b * ((n + 1).choose b : ℂ)) • term (n + 1 - b) b x y p) d q.1 q.2 =
        ∑ b ∈ Finset.range (n + 2), ((-1 : ℂ) ^ b * ((n + 1).choose b : ℂ)) *
          f1JetCoeff N r (term (n + 1 - b) b) d q.1 q.2 := by
      unfold f1JetCoeff
      rw [map_sum, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun b _ => by rw [map_smul, Polynomial.coeff_smul, smul_eq_mul]
    rw [hRHS_c]
    conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ']
    conv_lhs => arg 1; rw [Finset.sum_range_succ']
    conv_lhs => arg 2; rw [Finset.sum_range_succ]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, mul_one, one_mul,
      Nat.sub_zero, Nat.sub_self, Nat.succ_sub_succ_eq_sub]
    have hmid : ∑ b ∈ Finset.range n,
        ((-1 : ℂ) ^ (b + 1) * ((n + 1).choose (b + 1) : ℂ)) *
          f1JetCoeff N r (term (n - b) (b + 1)) d q.1 q.2 =
        (∑ b ∈ Finset.range n,
          ((-1 : ℂ) ^ (b + 1) * (n.choose (b + 1) : ℂ)) *
            f1JetCoeff N r (term (n - (b + 1) + 1) (b + 1)) d q.1 q.2) -
        (∑ b ∈ Finset.range n,
          ((-1 : ℂ) ^ b * (n.choose b : ℂ)) *
            f1JetCoeff N r (term (n - b) (b + 1)) d q.1 q.2) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hbn : b < n := Finset.mem_range.mp hb
      have hsub : n - (b + 1) + 1 = n - b := by omega
      rw [hsub, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring
    rw [hmid, pow_succ]
    ring

/-- Core identity `Ad(exp B)(P) = ∑_{k=0}^N (k!)⁻¹ (ad B)^k (P)` on `U`, giving filtration
preservation and principal symbol `exp(X_{σ_1 B})(σ_m P)`! -/
private theorem s1JetAd_eq_expAd (N : ℕ) (m : ℤ) {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) {B P : F1JetSym N} (hB : s1JetAna N 1 U B) (hBid : f1JetInIdeal N U B)
    (hP : s1JetAna N m U P) :
    f1JetEqOn N U
      (f1JetAd N N m (f1JetExp N B) (f1JetExp N (f1JetNeg N B)) P)
      (fun d y p => ∑ k ∈ Finset.range (N + 1),
        ((k.factorial : ℂ))⁻¹ • (s1JetAdStep N m B)^[k] P d y p) := by
  have hBneg : s1JetAna N 1 U (f1JetNeg N B) := s1JetAna_neg hB
  have hBnegid : f1JetInIdeal N U (f1JetNeg N B) := fun d q hq => by
    rw [s1JetCoeff_neg]; simp [f1ZSmul, hBid d q hq]
  have hpow_neg : ∀ k : ℕ, f1JetEqOn N U (f1JetPow N 1 (f1JetNeg N B) k)
      (f1JetSmul N ((-1 : ℂ) ^ k) (f1JetPow N 1 B k)) := by
    intro k
    induction k with
    | zero =>
      rw [s1JetEqOn_iff_coeff]; intro r hr d q _
      rw [s1JetCoeff_smul]; simp [f1JetPow, f1ZSmul]
    | succ k ih =>
      rw [s1JetEqOn_iff_coeff]; intro r hr d q hq
      have h1 : f1JetPow N 1 (f1JetNeg N B) (k + 1) =
          f1JetProd N 1 (k * 1) (f1JetNeg N B) (f1JetPow N 1 (f1JetNeg N B) k) := rfl
      rw [h1]
      have hcon := s1JetProd_congr N hU 1 (k * 1) (P := f1JetNeg N B) (P' := f1JetNeg N B) (fun _ _ _ => rfl) ih
      rw [(s1JetEqOn_iff_coeff N).mp hcon r hr d q hq, s1JetCoeff_prod N r hr, s1JetCoeff_smul]
      change _ = f1ZSmul ((-1 : ℂ) ^ (k + 1)) (f1JetCoeff N r (f1JetProd N 1 (k * 1) B (f1JetPow N 1 B k))) d q.1 q.2
      rw [s1JetCoeff_prod N r hr]
      simp only [f1ZSmul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [s1JetCoeff_neg, s1JetCoeff_smul,
        s1ZProd_smul_left 1 (k * 1) hU (-1) (fun i => ((hB a (by have := Finset.mem_range.mp ha; omega)).2.2.2.1 i).1) d q hq]
      change (-1 : ℂ) * f1ZProd 1 (k * 1) (f1JetCoeff N a B)
        (f1ZSmul ((-1 : ℂ) ^ k) (f1JetCoeff N (r - a) (f1JetPow N 1 B k))) d q.1 q.2 = _
      rw [s1ZProd_smul_right 1 (k * 1) hU ((-1 : ℂ) ^ k)
          (fun i => (((s1JetPow_coeff_zero_lt N 1 hU hUc hB hBid k).1 (r - a) (by omega)).2.2.2.1 i).1) d q hq]
      simp only [f1ZSmul, pow_succ']; ring
  let term : ℕ → ℕ → F1JetSym N := fun a b =>
    f1JetProd N ((a : ℤ) * 1 + m) ((b : ℤ) * 1)
      (f1JetProd N ((a : ℤ) * 1) m (f1JetPow N 1 B a) P) (f1JetPow N 1 B b)
  have hterm_zero_hi : ∀ a b : ℕ, N < a + b → f1JetEqOn N U (term a b) (fun _ _ _ => 0) := by
    intro a b hab
    rw [s1JetEqOn_iff_coeff]
    intro r hr d q hq
    have hzr : f1JetCoeff N r (fun _ _ _ => 0) d q.1 q.2 = 0 := by simp [f1JetCoeff]
    rw [hzr, s1JetCoeff_prod N r hr]
    refine Finset.sum_eq_zero fun u hu => ?_
    by_cases hbu : r - u < b
    · have hz := (s1JetPow_coeff_zero_lt N 1 hU hUc hB hBid b).2 (r - u) hbu (by omega)
      rw [s1ZProd_congr hU ((a : ℤ) * 1 + m) ((b : ℤ) * 1) (fun _ _ _ => rfl) hz d q hq]
      have h0 := s1ZProd_smul_right ((a : ℤ) * 1 + m) ((b : ℤ) * 1) hU 0
        (P := f1JetCoeff N u (f1JetProd N ((a : ℤ) * 1) m (f1JetPow N 1 B a) P)) (Q := f1ZZero)
        (fun i => (s1ZIsAnalytic_zero hU hUc ((b : ℤ) * 1)).2.2.2.1 i |>.1) d q hq
      have hsm : f1ZSmul 0 f1ZZero = f1ZZero := by ext x y z; simp [f1ZSmul, f1ZZero]
      rw [hsm] at h0; simpa [f1ZSmul] using h0
    · have hur : u ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      have hua : u < a := by omega
      have hz : f1ZEqOn U (f1JetCoeff N u (f1JetProd N ((a : ℤ) * 1) m (f1JetPow N 1 B a) P)) f1ZZero := by
        intro x z hz'
        rw [s1JetCoeff_prod N u (by omega)]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hju : j ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hja : j < a := by omega
        have h0' := (s1JetPow_coeff_zero_lt N 1 hU hUc hB hBid a).2 j hja (by omega)
        rw [s1ZProd_congr hU ((a : ℤ) * 1) m h0' (fun _ _ _ => rfl) x z hz']
        have h0 := s1ZProd_smul_left ((a : ℤ) * 1) m hU 0 (P := f1ZZero) (Q := f1JetCoeff N (u - j) P)
          (fun i => (s1ZIsAnalytic_zero hU hUc ((a : ℤ) * 1)).2.2.2.1 i |>.1) x z hz'
        have hsm : f1ZSmul 0 f1ZZero = f1ZZero := by ext p1 p2 p3; simp [f1ZSmul, f1ZZero]
        rw [hsm] at h0; simpa [f1ZSmul, f1ZZero] using h0
      rw [s1ZProd_congr hU ((a : ℤ) * 1 + m) ((b : ℤ) * 1) hz (fun _ _ _ => rfl) d q hq]
      have h0 := s1ZProd_smul_left ((a : ℤ) * 1 + m) ((b : ℤ) * 1) hU 0 (P := f1ZZero)
        (Q := f1JetCoeff N (r - u) (f1JetPow N 1 B b))
        (fun i => (s1ZIsAnalytic_zero hU hUc ((a : ℤ) * 1 + m)).2.2.2.1 i |>.1) d q hq
      have hsm : f1ZSmul 0 f1ZZero = f1ZZero := by ext p1 p2 p3; simp [f1ZSmul, f1ZZero]
      rw [hsm] at h0; simpa [f1ZSmul] using h0
  -- Expand LHS = ∑_{a ≤ N} ∑_{b ≤ N} (-1)^b / (a! b!) term a b, and compare with RHS via s1JetAdStep_iter_binom!
  have hLHS : f1JetEqOn N U (f1JetAd N N m (f1JetExp N B) (f1JetExp N (f1JetNeg N B)) P)
      (fun d y p => ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
        (((a.factorial : ℂ))⁻¹ * ((-1 : ℂ) ^ b * ((b.factorial : ℂ))⁻¹)) • term a b d y p) := by
    rw [s1JetEqOn_iff_coeff]
    intro r hr d q hq
    unfold f1JetAd
    rw [s1JetCoeff_prod N r hr]
    have hexp_pos : ∀ (u : ℕ), u ≤ N →
        f1ZEqOn U (f1JetCoeff N u (f1JetExp N B))
          (fun x y p => ∑ a ∈ Finset.range (N + 1),
            ((a.factorial : ℂ))⁻¹ * f1JetCoeff N u (f1JetPow N 1 B a) x y p) := by
      intro u _ x z _; unfold f1JetCoeff f1JetExp
      rw [map_sum, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun a _ => by rw [map_smul, Polynomial.coeff_smul, smul_eq_mul]
    have hexp_neg : ∀ (u : ℕ), u ≤ N →
        f1ZEqOn U (f1JetCoeff N u (f1JetExp N (f1JetNeg N B)))
          (fun x y p => ∑ b ∈ Finset.range (N + 1),
            ((-1 : ℂ) ^ b * ((b.factorial : ℂ))⁻¹) * f1JetCoeff N u (f1JetPow N 1 B b) x y p) := by
      intro u hu x z hz; unfold f1JetCoeff f1JetExp
      rw [map_sum, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, Polynomial.coeff_smul, smul_eq_mul]
      have hpn := (s1JetEqOn_iff_coeff N).mp (hpow_neg b) u hu x z hz
      rw [s1JetCoeff_smul] at hpn
      change ((b.factorial : ℂ))⁻¹ * f1JetCoeff N u (f1JetPow N 1 (f1JetNeg N B) b) x z.1 z.2 =
        ((-1 : ℂ) ^ b * ((b.factorial : ℂ))⁻¹) * f1JetCoeff N u (f1JetPow N 1 B b) x z.1 z.2
      rw [hpn]; simp only [f1ZSmul]; ring
    have hUP : ∀ (u : ℕ), u ≤ N →
        f1ZEqOn U (f1JetCoeff N u (f1JetProd N N m (f1JetExp N B) P))
          (fun x y p => ∑ a ∈ Finset.range (N + 1),
            ((a.factorial : ℂ))⁻¹ *
              f1JetCoeff N u (f1JetProd N ((a : ℤ) * 1) m (f1JetPow N 1 B a) P) x y p) := by
      intro u hu x z hz
      rw [s1JetCoeff_prod N u hu]
      have hstep : ∀ j ∈ Finset.range (u + 1),
          f1ZProd N m (f1JetCoeff N j (f1JetExp N B)) (f1JetCoeff N (u - j) P) x z.1 z.2 =
          ∑ a ∈ Finset.range (N + 1), ((a.factorial : ℂ))⁻¹ *
            f1ZProd ((a : ℤ) * 1) m (f1JetCoeff N j (f1JetPow N 1 B a)) (f1JetCoeff N (u - j) P) x z.1 z.2 := by
        intro j hj
        have hjN : j ≤ N := by have := Finset.mem_range.mp hj; omega
        rw [s1ZProd_congr hU N m (hexp_pos j hjN) (fun _ _ _ => rfl) x z hz]
        change f1ZProd N m (fun x' y' p' => ∑ a ∈ Finset.range (N + 1),
          f1ZSmul ((a.factorial : ℂ))⁻¹ (f1JetCoeff N j (f1JetPow N 1 B a)) x' y' p') _ x z.1 z.2 = _
        rw [s1ZProd_finset_sum_left (Finset.range (N + 1)) N m hU hUc
          (fun a => f1ZSmul ((a.factorial : ℂ))⁻¹ (f1JetCoeff N j (f1JetPow N 1 B a))) _ (fun a ha =>
            s1ZIsAnalytic_smul _ (s1ZIsAnalytic_of_le (by have := Finset.mem_range.mp ha; omega)
              ((s1JetPow_coeff_zero_lt N 1 hU hUc hB hBid a).1 j hjN))) x z hz]
        refine Finset.sum_congr rfl fun a ha => ?_
        have haN : (a : ℤ) * 1 ≤ N := by have := Finset.mem_range.mp ha; omega
        have hAa := s1ZIsAnalytic_of_le haN ((s1JetPow_coeff_zero_lt N 1 hU hUc hB hBid a).1 j hjN)
        rw [s1ZProd_smul_left N m hU _ (fun i => (hAa.2.2.2.1 i).1) x z hz]
        simp only [f1ZSmul]
        rw [s1ZProd_order_indep hU haN (le_refl m)
          ((s1JetPow_coeff_zero_lt N 1 hU hUc hB hBid a).1 j hjN).1 (hP (u - j) (by omega)).1 x z hz]
      dsimp only; rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.mul_sum, s1JetCoeff_prod N u hu]
    have hstepu : ∀ u ∈ Finset.range (r + 1),
        f1ZProd (N + m) N (f1JetCoeff N u (f1JetProd N N m (f1JetExp N B) P))
          (f1JetCoeff N (r - u) (f1JetExp N (f1JetNeg N B))) d q.1 q.2 =
        ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
          (((a.factorial : ℂ))⁻¹ * ((-1 : ℂ) ^ b * ((b.factorial : ℂ))⁻¹)) *
            f1ZProd ((a : ℤ) * 1 + m) ((b : ℤ) * 1)
              (f1JetCoeff N u (f1JetProd N ((a : ℤ) * 1) m (f1JetPow N 1 B a) P))
              (f1JetCoeff N (r - u) (f1JetPow N 1 B b)) d q.1 q.2 := by
      intro u hu
      have huN : u ≤ N := by have := Finset.mem_range.mp hu; omega
      rw [s1ZProd_congr hU (N + m) N (hUP u huN) (hexp_neg (r - u) (by omega)) d q hq]
      change f1ZProd (N + m) N (fun x y p => ∑ a ∈ Finset.range (N + 1),
        f1ZSmul ((a.factorial : ℂ))⁻¹
          (f1JetCoeff N u (f1JetProd N ((a : ℤ) * 1) m (f1JetPow N 1 B a) P)) x y p) _ d q.1 q.2 = _
      rw [s1ZProd_finset_sum_left (Finset.range (N + 1)) (N + m) N hU hUc
        (fun a => f1ZSmul ((a.factorial : ℂ))⁻¹
          (f1JetCoeff N u (f1JetProd N ((a : ℤ) * 1) m (f1JetPow N 1 B a) P))) _ (fun a ha =>
        s1ZIsAnalytic_smul _ (s1ZIsAnalytic_of_le (by have := Finset.mem_range.mp ha; omega)
          (s1JetAna_prod hU hUc (s1JetPow_coeff_zero_lt N 1 hU hUc hB hBid a).1 hP u huN))) d q hq]
      refine Finset.sum_congr rfl fun a ha => ?_
      change f1ZProd (N + m) N _ (fun x y p => ∑ b ∈ Finset.range (N + 1),
        f1ZSmul ((-1 : ℂ) ^ b * ((b.factorial : ℂ))⁻¹)
          (f1JetCoeff N (r - u) (f1JetPow N 1 B b)) x y p) d q.1 q.2 = _
      rw [s1ZProd_finset_sum_right (Finset.range (N + 1)) (N + m) N hU hUc _
        (fun b => f1ZSmul ((-1 : ℂ) ^ b * ((b.factorial : ℂ))⁻¹)
          (f1JetCoeff N (r - u) (f1JetPow N 1 B b))) (fun b hb =>
        s1ZIsAnalytic_smul _ (s1ZIsAnalytic_of_le (by have := Finset.mem_range.mp hb; omega)
          ((s1JetPow_coeff_zero_lt N 1 hU hUc hB hBid b).1 (r - u) (by omega)))) d q hq]
      refine Finset.sum_congr rfl fun b hb => ?_
      have haN : (a : ℤ) * 1 + m ≤ N + m := by have := Finset.mem_range.mp ha; omega
      have hbN : (b : ℤ) * 1 ≤ N := by have := Finset.mem_range.mp hb; omega
      have hAa := s1ZIsAnalytic_of_le haN
        (s1JetAna_prod hU hUc (s1JetPow_coeff_zero_lt N 1 hU hUc hB hBid a).1 hP u huN)
      have hAb := s1ZIsAnalytic_of_le hbN ((s1JetPow_coeff_zero_lt N 1 hU hUc hB hBid b).1 (r - u) (by omega))
      rw [s1ZProd_smul_left (N + m) N hU _ (fun i => (hAa.2.2.2.1 i).1) d q hq]
      change ((a.factorial : ℂ))⁻¹ * f1ZProd (N + m) N _ _ d q.1 q.2 = _
      rw [s1ZProd_smul_right (N + m) N hU _ (fun i => (hAb.2.2.2.1 i).1) d q hq]
      simp only [f1ZSmul]
      rw [s1ZProd_order_indep hU haN hbN
        (s1JetAna_prod hU hUc (s1JetPow_coeff_zero_lt N 1 hU hUc hB hBid a).1 hP u huN).1
        ((s1JetPow_coeff_zero_lt N 1 hU hUc hB hBid b).1 (r - u) (by omega)).1 d q hq]
      ring
    dsimp only; rw [Finset.sum_congr rfl hstepu, Finset.sum_comm]
    have hRHS_c : f1JetCoeff N r (fun x y p => ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
        (((a.factorial : ℂ))⁻¹ * ((-1 : ℂ) ^ b * ((b.factorial : ℂ))⁻¹)) • term a b x y p) d q.1 q.2 =
        ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
          (((a.factorial : ℂ))⁻¹ * ((-1 : ℂ) ^ b * ((b.factorial : ℂ))⁻¹)) *
            f1JetCoeff N r (term a b) d q.1 q.2 := by
      unfold f1JetCoeff
      rw [map_sum, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun b _ => by rw [map_smul, Polynomial.coeff_smul, smul_eq_mul]
    rw [hRHS_c]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum, s1JetCoeff_prod N r hr]
  intro d q hq
  rw [hLHS d q hq]
  dsimp only
  -- Group (a, b) with a + b = k ≤ N (since a + b > N vanishes by hterm_zero_hi!)
  have hRHS_exp : (∑ k ∈ Finset.range (N + 1),
      ((k.factorial : ℂ))⁻¹ • (s1JetAdStep N m B)^[k] P d q.1 q.2) =
      ∑ k ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (k + 1),
        ((((k - b).factorial : ℂ))⁻¹ * ((-1 : ℂ) ^ b * ((b.factorial : ℂ))⁻¹)) •
          term (k - b) b d q.1 q.2 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [s1JetAdStep_iter_binom N m hU hUc hB hBid hP k d q hq, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbk : b ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    rw [smul_smul]
    congr 1
    have hch : (k.choose b : ℂ) * (b.factorial : ℂ) * ((k - b).factorial : ℂ) = (k.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hbk
    have hfk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hfb : (b.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero b
    have hfkb : ((k - b).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k - b)
    field_simp [hfk, hfb, hfkb]
    rw [← hch]; ring
  rw [hRHS_exp]
  have hzero : ∀ a ∈ Finset.range (N + 1), ∀ b ∈ Finset.range (N + 1),
      (((a.factorial : ℂ))⁻¹ * ((-1 : ℂ) ^ b * ((b.factorial : ℂ))⁻¹)) • term a b d q.1 q.2 =
      ∑ k ∈ Finset.range (N + 1),
        if a + b = k then
          (((a.factorial : ℂ))⁻¹ * ((-1 : ℂ) ^ b * ((b.factorial : ℂ))⁻¹)) • term a b d q.1 q.2
        else 0 := by
    intro a _ b _
    by_cases hle : a + b ≤ N
    · rw [Finset.sum_eq_single (a + b)]
      · simp
      · intro k _ hk; rw [ite_eq_right (fun h => absurd h.symm hk)]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hnot
    · rw [hterm_zero_hi a b (by omega) d q hq, smul_zero]
      symm; exact Finset.sum_eq_zero fun k hk => ite_eq_right fun h => by
        have := Finset.mem_range.mp hk; omega
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hzero a ha b hb]
  calc
    _ = ∑ a ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
          if a + b = k then
            (((a.factorial : ℂ))⁻¹ * ((-1 : ℂ) ^ b * ((b.factorial : ℂ))⁻¹)) • term a b d q.1 q.2
          else 0 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k ∈ Finset.range (N + 1), ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
          if a + b = k then
            (((a.factorial : ℂ))⁻¹ * ((-1 : ℂ) ^ b * ((b.factorial : ℂ))⁻¹)) • term a b d q.1 q.2
          else 0 := Finset.sum_comm
    _ = ∑ k ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1), ∑ a ∈ Finset.range (N + 1),
          if a + b = k then
            (((a.factorial : ℂ))⁻¹ * ((-1 : ℂ) ^ b * ((b.factorial : ℂ))⁻¹)) • term a b d q.1 q.2
          else 0 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hcoll : ∀ b ∈ Finset.range (N + 1),
            (∑ a ∈ Finset.range (N + 1),
              if a + b = k then
                (((a.factorial : ℂ))⁻¹ * ((-1 : ℂ) ^ b * ((b.factorial : ℂ))⁻¹)) • term a b d q.1 q.2
              else 0) =
            if b ≤ k then
              ((((k - b).factorial : ℂ))⁻¹ * ((-1 : ℂ) ^ b * ((b.factorial : ℂ))⁻¹)) •
                term (k - b) b d q.1 q.2
            else 0 := by
          intro b _
          by_cases hbk : b ≤ k
          · rw [ite_eq_left (hbk), Finset.sum_eq_single (k - b)]
            · rw [ite_eq_left ((by omega))]
            · intro a _ ha; rw [ite_eq_right (fun h => absurd (by omega) ha)]
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · rw [ite_eq_right (fun h => absurd h hbk)]
            exact Finset.sum_eq_zero fun a _ => ite_eq_right fun h => by omega
        rw [Finset.sum_congr rfl hcoll, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext b; simp only [Finset.mem_range, Finset.mem_filter]; omega

/-! ### Duhamel ODE / Baker–Campbell–Hausdorff in `ε F_1 ⊗ A_N` -/


/-- Polynomials in `t` valued in `F1JetSym N`, represented by `ℕ → F1JetSym N` (with support `≤ D`). -/
private def s1PolyDeriv (N : ℕ) (P : ℕ → F1JetSym N) : ℕ → F1JetSym N :=
  fun d => f1JetSmul N ((d + 1 : ℕ) : ℂ) (P (d + 1))

private def s1PolyInt (N : ℕ) (C : F1JetSym N) (P : ℕ → F1JetSym N) : ℕ → F1JetSym N
  | 0 => C
  | d + 1 => f1JetSmul N (((d + 1 : ℕ) : ℂ))⁻¹ (P d)

private def s1PolyProd (N : ℕ) (m n : ℤ) (P Q : ℕ → F1JetSym N) : ℕ → F1JetSym N :=
  fun d x y p => ∑ j ∈ Finset.range (d + 1), f1JetProd N m n (P j) (Q (d - j)) x y p

private def s1PolyPow (N : ℕ) (m : ℤ) (W : ℕ → F1JetSym N) : ℕ → ℕ → F1JetSym N
  | 0 => fun d => if d = 0 then f1JetOne N else fun _ _ _ => 0
  | k + 1 => s1PolyProd N m (k * m) W (s1PolyPow N m W k)

private def s1PolyExp (N : ℕ) (W : ℕ → F1JetSym N) : ℕ → F1JetSym N :=
  fun d x y p => ∑ k ∈ Finset.range (N + 1), ((k.factorial : ℂ))⁻¹ • s1PolyPow N 1 W k d x y p

private def s1PolyComm (N : ℕ) (m n : ℤ) (P Q : ℕ → F1JetSym N) : ℕ → F1JetSym N :=
  fun d => f1JetSub N (s1PolyProd N m n P Q d) (s1PolyProd N n m Q P d)

private def s1PolyAdStep (N : ℕ) (W : ℕ → F1JetSym N) (P : ℕ → F1JetSym N) : ℕ → F1JetSym N :=
  s1PolyComm N 1 1 W P

private def s1PolyEval (N D : ℕ) (t : ℂ) (P : ℕ → F1JetSym N) : F1JetSym N :=
  fun x y p => ∑ d ∈ Finset.range (D + 1), t ^ d • P d x y p

/-- Extract the `ε^r`-coefficient polynomial (at all `t`-degrees `d`) and zero out higher `ε`-degrees. -/
private def s1PolySetCoeff (N r : ℕ) (W : ℕ → F1JetSym N) (C : ℕ → F1ZSym) : ℕ → F1JetSym N :=
  fun d => f1JetOfCoeffs N fun k => if k = r then C d else f1JetCoeff N k (W d)

/-- Construct the BCH path `W(t) ∈ ε (F_1 ⊗ A_N)[t]` by strong recursion on `ε`-degree `r = 0..N`:
`W(0) = Y`, `(∂_t exp W) exp(-W) = X`, so `exp(W(1)) = exp(X) exp(Y)`. -/
private def s1BchPathRec (N : ℕ) (X Y : F1JetSym N) : ℕ → (ℕ → F1JetSym N)
  | 0 => fun _ _ _ _ => 0
  | r + 1 =>
      let Wprev := s1BchPathRec N X Y r
      let dWprev := s1PolyDeriv N Wprev
      let corr : ℕ → F1JetSym N := fun d x y p =>
        ∑ n ∈ Finset.range N,
          if n = 0 then 0
          else (((n + 1).factorial : ℂ))⁻¹ • (s1PolyAdStep N Wprev)^[n] dWprev d x y p
      let rhs_r : ℕ → F1ZSym := fun d =>
        f1ZSub (if d = 0 then f1JetCoeff N (r + 1) X else f1ZZero) (f1JetCoeff N (r + 1) (corr d))
      let W_r : ℕ → F1ZSym := fun d =>
        match d with
        | 0 => f1JetCoeff N (r + 1) Y
        | d' + 1 => f1ZSmul (((d' + 1 : ℕ) : ℂ))⁻¹ (rhs_r d')
      s1PolySetCoeff N (r + 1) Wprev W_r

private theorem s1JetAna_zero (N : ℕ) (m : ℤ) {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) : s1JetAna N m U (fun _ _ _ => 0) := by
  intro r _
  have h0 : f1JetCoeff N r (fun _ _ _ => 0) = f1ZZero := by
    ext d y p; unfold f1JetCoeff f1ZZero; simp
  rw [h0]
  exact s1ZIsAnalytic_zero hU hUc m

private theorem s1JetAna_finset_sum {ι : Type} (s : Finset ι) (N : ℕ) (m : ℤ)
    {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    (F : ι → F1JetSym N) (hF : ∀ a ∈ s, s1JetAna N m U (F a)) :
    s1JetAna N m U (fun d y p => ∑ a ∈ s, F a d y p) := by
  intro r hr
  have hc : f1JetCoeff N r (fun d y p => ∑ a ∈ s, F a d y p) =
      fun d y p => ∑ a ∈ s, f1JetCoeff N r (F a) d y p := by
    ext d y p; unfold f1JetCoeff; rw [map_sum, Polynomial.finsetSum_coeff]
  rw [hc]
  exact s1ZIsAnalytic_finset_sum s hU hUc m (fun a => f1JetCoeff N r (F a))
    (fun a ha => hF a ha r hr)

private theorem s1JetProd_zero_left (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) (m n : ℤ) (Q : F1JetSym N) :
    f1JetEqOn N U (f1JetProd N m n (fun _ _ _ => 0) Q) (fun _ _ _ => 0) := by
  rw [s1JetEqOn_iff_coeff]
  intro r hr d q hq
  rw [s1JetCoeff_prod N r hr]
  have hz : f1JetCoeff N r (fun _ _ _ => 0) d q.1 q.2 = 0 := by
    unfold f1JetCoeff; simp
  rw [hz]
  refine Finset.sum_eq_zero fun a _ => ?_
  have ha0 : f1JetCoeff N a (fun _ _ _ => 0) = f1ZZero := by ext x y p; unfold f1JetCoeff f1ZZero; simp
  rw [ha0]
  have h0 := s1ZProd_smul_left m n hU 0 (P := f1ZZero) (Q := f1JetCoeff N (r - a) Q)
    (fun i => ((s1ZIsAnalytic_zero hU hUc m).2.2.2.1 i).1) d q hq
  have hsm : f1ZSmul 0 f1ZZero = f1ZZero := by ext x y p; simp [f1ZSmul, f1ZZero]
  rw [hsm] at h0; simpa [f1ZSmul] using h0

private theorem s1JetProd_zero_right (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) (m n : ℤ) (P : F1JetSym N) :
    f1JetEqOn N U (f1JetProd N m n P (fun _ _ _ => 0)) (fun _ _ _ => 0) := by
  rw [s1JetEqOn_iff_coeff]
  intro r hr d q hq
  rw [s1JetCoeff_prod N r hr]
  have hz : f1JetCoeff N r (fun _ _ _ => 0) d q.1 q.2 = 0 := by
    unfold f1JetCoeff; simp
  rw [hz]
  refine Finset.sum_eq_zero fun a _ => ?_
  have ha0 : f1JetCoeff N (r - a) (fun _ _ _ => 0) = f1ZZero := by
    ext x y p; unfold f1JetCoeff f1ZZero; simp
  rw [ha0]
  have h0 := s1ZProd_smul_right m n hU 0 (P := f1JetCoeff N a P) (Q := f1ZZero)
    (fun i => ((s1ZIsAnalytic_zero hU hUc n).2.2.2.1 i).1) d q hq
  have hsm : f1ZSmul 0 f1ZZero = f1ZZero := by ext x y p; simp [f1ZSmul, f1ZZero]
  rw [hsm] at h0; simpa [f1ZSmul] using h0

private theorem s1JetProd_smul_left (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (m n : ℤ)
    (c : ℂ) {P Q : F1JetSym N} (hP : s1JetAna N m U P) :
    f1JetEqOn N U (f1JetProd N m n (f1JetSmul N c P) Q) (f1JetSmul N c (f1JetProd N m n P Q)) := by
  rw [s1JetEqOn_iff_coeff]
  intro r hr d q hq
  rw [s1JetCoeff_prod N r hr, s1JetCoeff_smul, s1JetCoeff_prod N r hr]
  simp only [f1ZSmul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [s1JetCoeff_smul]
  have haN : a ≤ N := by have := Finset.mem_range.mp ha; omega
  exact s1ZProd_smul_left m n hU c (fun i => ((hP a haN).2.2.2.1 i).1) d q hq

private theorem s1JetProd_smul_right (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (m n : ℤ)
    (c : ℂ) {P Q : F1JetSym N} (hQ : s1JetAna N n U Q) :
    f1JetEqOn N U (f1JetProd N m n P (f1JetSmul N c Q)) (f1JetSmul N c (f1JetProd N m n P Q)) := by
  rw [s1JetEqOn_iff_coeff]
  intro r hr d q hq
  rw [s1JetCoeff_prod N r hr, s1JetCoeff_smul, s1JetCoeff_prod N r hr]
  simp only [f1ZSmul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [s1JetCoeff_smul]
  have haN : r - a ≤ N := by omega
  exact s1ZProd_smul_right m n hU c (fun i => ((hQ (r - a) haN).2.2.2.1 i).1) d q hq

private theorem s1JetProd_add_left (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (m n : ℤ)
    {P1 P2 Q : F1JetSym N} (hP1 : s1JetAna N m U P1) (hP2 : s1JetAna N m U P2) :
    f1JetEqOn N U (f1JetProd N m n (f1JetAdd N P1 P2) Q)
      (f1JetAdd N (f1JetProd N m n P1 Q) (f1JetProd N m n P2 Q)) := by
  rw [s1JetEqOn_iff_coeff]
  intro r hr d q hq
  rw [s1JetCoeff_prod N r hr, s1JetCoeff_add, s1JetCoeff_prod N r hr, s1JetCoeff_prod N r hr]
  simp only [f1ZAdd, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [s1JetCoeff_add]
  have haN : a ≤ N := by have := Finset.mem_range.mp ha; omega
  exact s1ZProd_add_left m n hU (fun i => ((hP1 a haN).2.2.2.1 i).1)
    (fun i => ((hP2 a haN).2.2.2.1 i).1) d q hq

private theorem s1JetProd_add_right (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (m n : ℤ)
    {P Q1 Q2 : F1JetSym N} (hQ1 : s1JetAna N n U Q1) (hQ2 : s1JetAna N n U Q2) :
    f1JetEqOn N U (f1JetProd N m n P (f1JetAdd N Q1 Q2))
      (f1JetAdd N (f1JetProd N m n P Q1) (f1JetProd N m n P Q2)) := by
  rw [s1JetEqOn_iff_coeff]
  intro r hr d q hq
  rw [s1JetCoeff_prod N r hr, s1JetCoeff_add, s1JetCoeff_prod N r hr, s1JetCoeff_prod N r hr]
  simp only [f1ZAdd, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [s1JetCoeff_add]
  exact s1ZProd_add_right m n hU (fun i => ((hQ1 (r - a) (by omega)).2.2.2.1 i).1)
    (fun i => ((hQ2 (r - a) (by omega)).2.2.2.1 i).1) d q hq

private theorem s1JetProd_finset_sum_left {ι : Type} (s : Finset ι) (N : ℕ)
    {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) (m n : ℤ)
    (F : ι → F1JetSym N) (Q : F1JetSym N) (hF : ∀ a ∈ s, s1JetAna N m U (F a)) :
    f1JetEqOn N U (f1JetProd N m n (fun d y p => ∑ a ∈ s, F a d y p) Q)
      (fun d y p => ∑ a ∈ s, f1JetProd N m n (F a) Q d y p) := by
  rw [s1JetEqOn_iff_coeff]
  intro r hr d q hq
  rw [s1JetCoeff_prod N r hr]
  have hRHS : f1JetCoeff N r (fun d y p => ∑ a ∈ s, f1JetProd N m n (F a) Q d y p) d q.1 q.2 =
      ∑ a ∈ s, f1JetCoeff N r (f1JetProd N m n (F a) Q) d q.1 q.2 := by
    unfold f1JetCoeff; rw [map_sum, Polynomial.finsetSum_coeff]
  rw [hRHS]
  have hstep : ∀ j ∈ Finset.range (r + 1),
      f1ZProd m n (f1JetCoeff N j (fun d y p => ∑ a ∈ s, F a d y p)) (f1JetCoeff N (r - j) Q) d q.1 q.2 =
      ∑ a ∈ s, f1ZProd m n (f1JetCoeff N j (F a)) (f1JetCoeff N (r - j) Q) d q.1 q.2 := by
    intro j hj
    have hjN : j ≤ N := by have := Finset.mem_range.mp hj; omega
    have hc : f1JetCoeff N j (fun d y p => ∑ a ∈ s, F a d y p) =
        fun d y p => ∑ a ∈ s, f1JetCoeff N j (F a) d y p := by
      ext x y p; unfold f1JetCoeff; rw [map_sum, Polynomial.finsetSum_coeff]
    rw [hc]
    exact s1ZProd_finset_sum_left s m n hU hUc (fun a => f1JetCoeff N j (F a))
      (f1JetCoeff N (r - j) Q) (fun a ha => hF a ha j hjN) d q hq
  dsimp only; rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [s1JetCoeff_prod N r hr]

private theorem s1JetProd_finset_sum_right {ι : Type} (s : Finset ι) (N : ℕ)
    {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) (m n : ℤ)
    (P : F1JetSym N) (F : ι → F1JetSym N) (hF : ∀ a ∈ s, s1JetAna N n U (F a)) :
    f1JetEqOn N U (f1JetProd N m n P (fun d y p => ∑ a ∈ s, F a d y p))
      (fun d y p => ∑ a ∈ s, f1JetProd N m n P (F a) d y p) := by
  rw [s1JetEqOn_iff_coeff]
  intro r hr d q hq
  rw [s1JetCoeff_prod N r hr]
  have hRHS : f1JetCoeff N r (fun d y p => ∑ a ∈ s, f1JetProd N m n P (F a) d y p) d q.1 q.2 =
      ∑ a ∈ s, f1JetCoeff N r (f1JetProd N m n P (F a)) d q.1 q.2 := by
    unfold f1JetCoeff; rw [map_sum, Polynomial.finsetSum_coeff]
  rw [hRHS]
  have hstep : ∀ j ∈ Finset.range (r + 1),
      f1ZProd m n (f1JetCoeff N j P) (f1JetCoeff N (r - j) (fun d y p => ∑ a ∈ s, F a d y p)) d q.1 q.2 =
      ∑ a ∈ s, f1ZProd m n (f1JetCoeff N j P) (f1JetCoeff N (r - j) (F a)) d q.1 q.2 := by
    intro j _
    have hc : f1JetCoeff N (r - j) (fun d y p => ∑ a ∈ s, F a d y p) =
        fun d y p => ∑ a ∈ s, f1JetCoeff N (r - j) (F a) d y p := by
      ext x y p; unfold f1JetCoeff; rw [map_sum, Polynomial.finsetSum_coeff]
    rw [hc]
    exact s1ZProd_finset_sum_right s m n hU hUc (f1JetCoeff N j P)
      (fun a => f1JetCoeff N (r - j) (F a)) (fun a ha => hF a ha (r - j) (by omega)) d q hq
  dsimp only; rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [s1JetCoeff_prod N r hr]

private def s1PolyEqOn (N : ℕ) (U : Set F1PhasePt) (P Q : ℕ → F1JetSym N) : Prop :=
  ∀ d, f1JetEqOn N U (P d) (Q d)

private def s1PolyAna (N : ℕ) (m : ℤ) (U : Set F1PhasePt) (P : ℕ → F1JetSym N) : Prop :=
  ∀ d, s1JetAna N m U (P d)

private def s1PolyIdeal (N : ℕ) (U : Set F1PhasePt) (P : ℕ → F1JetSym N) : Prop :=
  ∀ d, f1JetInIdeal N U (P d)

private def s1PolyDegLe (N : ℕ) (U : Set F1PhasePt) (D : ℕ) (P : ℕ → F1JetSym N) : Prop :=
  ∀ d, D < d → f1JetEqOn N U (P d) (fun _ _ _ => 0)

private def s1PolyConst (N : ℕ) (C : F1JetSym N) : ℕ → F1JetSym N :=
  fun d => if d = 0 then C else fun _ _ _ => 0

private def s1PolyNeg (N : ℕ) (P : ℕ → F1JetSym N) : ℕ → F1JetSym N :=
  fun d => f1JetNeg N (P d)

private def s1PolyAdd (N : ℕ) (P Q : ℕ → F1JetSym N) : ℕ → F1JetSym N :=
  fun d => f1JetAdd N (P d) (Q d)

private def s1PolySmul (N : ℕ) (c : ℂ) (P : ℕ → F1JetSym N) : ℕ → F1JetSym N :=
  fun d => f1JetSmul N c (P d)

private theorem s1PolyAna_of_le {N : ℕ} {m m' : ℤ} (hm : m ≤ m') {U : Set F1PhasePt}
    {P : ℕ → F1JetSym N} (hP : s1PolyAna N m U P) : s1PolyAna N m' U P :=
  fun d => s1JetAna_of_le hm (hP d)

private theorem s1PolyAna_congr {N : ℕ} {m : ℤ} {U : Set F1PhasePt} {P Q : ℕ → F1JetSym N}
    (hP : s1PolyAna N m U P) (hPQ : s1PolyEqOn N U P Q) : s1PolyAna N m U Q :=
  fun d => s1JetAna_congr (hP d) (hPQ d)

private theorem s1PolyAna_const (N : ℕ) (m : ℤ) {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) {C : F1JetSym N} (hC : s1JetAna N m U C) :
    s1PolyAna N m U (s1PolyConst N C) := by
  intro d; unfold s1PolyConst
  split_ifs
  · exact hC
  · exact s1JetAna_zero N m hU hUc

private theorem s1PolyProd_congr (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (m n : ℤ)
    {P P' Q Q' : ℕ → F1JetSym N} (hP : s1PolyEqOn N U P P') (hQ : s1PolyEqOn N U Q Q') :
    s1PolyEqOn N U (s1PolyProd N m n P Q) (s1PolyProd N m n P' Q') := by
  intro d x q hq
  unfold s1PolyProd
  refine Finset.sum_congr rfl fun j _ => ?_
  exact s1JetProd_congr N hU m n (hP j) (hQ (d - j)) x q hq

private theorem s1PolyProd_order_indep (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {m m' n n' : ℤ} (hm : m ≤ m') (hn : n ≤ n') {P Q : ℕ → F1JetSym N}
    (hP : s1PolyAna N m U P) (hQ : s1PolyAna N n U Q) :
    s1PolyEqOn N U (s1PolyProd N m' n' P Q) (s1PolyProd N m n P Q) := by
  intro d x q hq
  unfold s1PolyProd
  refine Finset.sum_congr rfl fun j _ => ?_
  exact s1JetProd_order_indep N hU hm hn (hP j) (hQ (d - j)) x q hq

private theorem s1PolyProd_ana (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {m n : ℤ} {P Q : ℕ → F1JetSym N} (hP : s1PolyAna N m U P) (hQ : s1PolyAna N n U Q) :
    s1PolyAna N (m + n) U (s1PolyProd N m n P Q) := fun d =>
  s1JetAna_finset_sum (Finset.range (d + 1)) N (m + n) hU hUc _ fun j _ =>
    s1JetAna_prod hU hUc (hP j) (hQ (d - j))

private theorem s1PolyProd_assoc (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {m n l : ℤ} {P Q R : ℕ → F1JetSym N} (hP : s1PolyAna N m U P) (hQ : s1PolyAna N n U Q)
    (hR : s1PolyAna N l U R) :
    s1PolyEqOn N U (s1PolyProd N (m + n) l (s1PolyProd N m n P Q) R)
      (s1PolyProd N m (n + l) P (s1PolyProd N n l Q R)) := by
  intro d x q hq
  unfold s1PolyProd
  have hL : ∀ u ∈ Finset.range (d + 1),
      f1JetProd N (m + n) l (fun x' y' p' => ∑ j ∈ Finset.range (u + 1),
        f1JetProd N m n (P j) (Q (u - j)) x' y' p') (R (d - u)) x q.1 q.2 =
      ∑ j ∈ Finset.range (u + 1),
        f1JetProd N (m + n) l (f1JetProd N m n (P j) (Q (u - j))) (R (d - u)) x q.1 q.2 := by
    intro u _
    exact s1JetProd_finset_sum_left (Finset.range (u + 1)) N hU hUc (m + n) l _ _
      (fun j _ => s1JetAna_prod hU hUc (hP j) (hQ (u - j))) x q hq
  have hR' : ∀ j ∈ Finset.range (d + 1),
      f1JetProd N m (n + l) (P j) (fun x' y' p' => ∑ b ∈ Finset.range (d - j + 1),
        f1JetProd N n l (Q b) (R (d - j - b)) x' y' p') x q.1 q.2 =
      ∑ b ∈ Finset.range (d - j + 1),
        f1JetProd N m (n + l) (P j) (f1JetProd N n l (Q b) (R (d - j - b))) x q.1 q.2 := by
    intro j _
    exact s1JetProd_finset_sum_right (Finset.range (d - j + 1)) N hU hUc m (n + l) _ _
      (fun b _ => s1JetAna_prod hU hUc (hQ b) (hR (d - j - b))) x q hq
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR']
  let T : ℕ → ℕ → ℕ → Amplitude.JetAlgebra N := fun j b c =>
    f1JetProd N m (n + l) (P j) (f1JetProd N n l (Q b) (R c)) x q.1 q.2
  have hL2 : ∑ u ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (u + 1),
      f1JetProd N (m + n) l (f1JetProd N m n (P j) (Q (u - j))) (R (d - u)) x q.1 q.2 =
      ∑ u ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (u + 1), T j (u - j) (d - u) := by
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ => ?_
    exact s1JetProd_assoc N hU hUc (hP j) (hQ (u - j)) (hR (d - u)) x q hq
  rw [hL2]
  have hfilt1 : ∀ u ∈ Finset.range (d + 1),
      ∑ j ∈ Finset.range (u + 1), T j (u - j) (d - u) =
      ∑ j ∈ Finset.range (d + 1), if j ≤ u then T j (u - j) (d - u) else 0 := by
    intro u hu
    have hud : u ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
  rw [Finset.sum_congr rfl hfilt1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun u _ => u - j) (fun u hu => ?_) (fun u1 hu1 u2 hu2 heq => ?_)
    (fun b hb => ⟨j + b, ?_, by omega⟩) (fun u hu => ?_)
  · simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢; omega
  · simp only [Finset.mem_filter, Finset.mem_range] at hu1 hu2; omega
  · simp only [Finset.mem_filter, Finset.mem_range] at hb ⊢; omega
  · simp only [Finset.mem_filter, Finset.mem_range] at hu
    have hsub : d - j - (u - j) = d - u := by omega
    rw [hsub]

private theorem s1PolyProd_one_left (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    (m : ℤ) {P : ℕ → F1JetSym N} (hP : s1PolyAna N m U P) :
    s1PolyEqOn N U (s1PolyProd N 0 m (s1PolyConst N (f1JetOne N)) P) P := by
  intro d x q hq
  unfold s1PolyProd
  rw [Finset.sum_eq_single 0]
  · simp only [s1PolyConst, ite_true, Nat.sub_zero]
    exact s1JetProd_one_left N hU hUc m (hP d) x q hq
  · intro j _ hj0
    simp only [s1PolyConst, ite_eq_right (fun h => absurd h hj0)]
    exact s1JetProd_zero_left N hU hUc 0 m (P (d - j)) x q hq
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) hnot

private theorem s1PolyProd_one_right (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    (m : ℤ) {P : ℕ → F1JetSym N} (hP : s1PolyAna N m U P) :
    s1PolyEqOn N U (s1PolyProd N m 0 P (s1PolyConst N (f1JetOne N))) P := by
  intro d x q hq
  unfold s1PolyProd
  rw [Finset.sum_eq_single d]
  · simp only [Nat.sub_self, s1PolyConst, ite_true]
    exact s1JetProd_one_right N hU hUc m (hP d) x q hq
  · intro j hj hjd
    have hne : d - j ≠ 0 := by have := Finset.mem_range.mp hj; omega
    simp only [s1PolyConst, ite_eq_right (fun h => absurd h hne)]
    exact s1JetProd_zero_right N hU hUc m 0 (P j) x q hq
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot

private theorem s1PolyProd_smul_left (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (m n : ℤ)
    (c : ℂ) {P Q : ℕ → F1JetSym N} (hP : s1PolyAna N m U P) :
    s1PolyEqOn N U (s1PolyProd N m n (s1PolySmul N c P) Q)
      (s1PolySmul N c (s1PolyProd N m n P Q)) := by
  intro d x q hq
  unfold s1PolyProd s1PolySmul f1JetSmul
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => s1JetProd_smul_left N hU m n c (hP j) x q hq

private theorem s1PolyProd_smul_right (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (m n : ℤ)
    (c : ℂ) {P Q : ℕ → F1JetSym N} (hQ : s1PolyAna N n U Q) :
    s1PolyEqOn N U (s1PolyProd N m n P (s1PolySmul N c Q))
      (s1PolySmul N c (s1PolyProd N m n P Q)) := by
  intro d x q hq
  unfold s1PolyProd s1PolySmul f1JetSmul
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => s1JetProd_smul_right N hU m n c (hQ (d - j)) x q hq

private theorem s1PolyProd_add_left (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (m n : ℤ)
    {P1 P2 Q : ℕ → F1JetSym N} (hP1 : s1PolyAna N m U P1) (hP2 : s1PolyAna N m U P2) :
    s1PolyEqOn N U (s1PolyProd N m n (s1PolyAdd N P1 P2) Q)
      (s1PolyAdd N (s1PolyProd N m n P1 Q) (s1PolyProd N m n P2 Q)) := by
  intro d x q hq
  unfold s1PolyProd s1PolyAdd f1JetAdd
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => s1JetProd_add_left N hU m n (hP1 j) (hP2 j) x q hq

private theorem s1PolyProd_add_right (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (m n : ℤ)
    {P Q1 Q2 : ℕ → F1JetSym N} (hQ1 : s1PolyAna N n U Q1) (hQ2 : s1PolyAna N n U Q2) :
    s1PolyEqOn N U (s1PolyProd N m n P (s1PolyAdd N Q1 Q2))
      (s1PolyAdd N (s1PolyProd N m n P Q1) (s1PolyProd N m n P Q2)) := by
  intro d x q hq
  unfold s1PolyProd s1PolyAdd f1JetAdd
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ =>
    s1JetProd_add_right N hU m n (hQ1 (d - j)) (hQ2 (d - j)) x q hq

private theorem s1PolyProd_finset_sum_left {ι : Type} (s : Finset ι) (N : ℕ)
    {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) (m n : ℤ)
    (F : ι → ℕ → F1JetSym N) (Q : ℕ → F1JetSym N) (hF : ∀ a ∈ s, s1PolyAna N m U (F a)) :
    s1PolyEqOn N U (s1PolyProd N m n (fun d x y p => ∑ a ∈ s, F a d x y p) Q)
      (fun d x y p => ∑ a ∈ s, s1PolyProd N m n (F a) Q d x y p) := by
  intro d x q hq
  unfold s1PolyProd
  have hstep : ∀ j ∈ Finset.range (d + 1),
      f1JetProd N m n (fun x' y' p' => ∑ a ∈ s, F a j x' y' p') (Q (d - j)) x q.1 q.2 =
      ∑ a ∈ s, f1JetProd N m n (F a j) (Q (d - j)) x q.1 q.2 := fun j _ =>
    s1JetProd_finset_sum_left s N hU hUc m n (fun a => F a j) (Q (d - j))
      (fun a ha => hF a ha j) x q hq
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]

private theorem s1PolyProd_finset_sum_right {ι : Type} (s : Finset ι) (N : ℕ)
    {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) (m n : ℤ)
    (P : ℕ → F1JetSym N) (F : ι → ℕ → F1JetSym N) (hF : ∀ a ∈ s, s1PolyAna N n U (F a)) :
    s1PolyEqOn N U (s1PolyProd N m n P (fun d x y p => ∑ a ∈ s, F a d x y p))
      (fun d x y p => ∑ a ∈ s, s1PolyProd N m n P (F a) d x y p) := by
  intro d x q hq
  unfold s1PolyProd
  have hstep : ∀ j ∈ Finset.range (d + 1),
      f1JetProd N m n (P j) (fun x' y' p' => ∑ a ∈ s, F a (d - j) x' y' p') x q.1 q.2 =
      ∑ a ∈ s, f1JetProd N m n (P j) (F a (d - j)) x q.1 q.2 := fun j _ =>
    s1JetProd_finset_sum_right s N hU hUc m n (P j) (fun a => F a (d - j))
      (fun a ha => hF a ha (d - j)) x q hq
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]

private theorem s1PolyProd_degLe (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    (m n : ℤ) {D1 D2 : ℕ} {P Q : ℕ → F1JetSym N}
    (hP : s1PolyDegLe N U D1 P) (hQ : s1PolyDegLe N U D2 Q) :
    s1PolyDegLe N U (D1 + D2) (s1PolyProd N m n P Q) := by
  intro d hd x q hq
  unfold s1PolyProd
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : D1 < j
  · rw [s1JetProd_congr N hU m n (hP j hj) (fun _ _ _ => rfl) x q hq]
    exact s1JetProd_zero_left N hU hUc m n (Q (d - j)) x q hq
  · have hdj : D2 < d - j := by omega
    rw [s1JetProd_congr N hU m n (fun _ _ _ => rfl) (hQ (d - j) hdj) x q hq]
    exact s1JetProd_zero_right N hU hUc m n (P j) x q hq

private theorem s1PolyPow_ana_ideal (N : ℕ) (m : ℤ) {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) {W : ℕ → F1JetSym N} (hW : s1PolyAna N m U W)
    (hWid : s1PolyIdeal N U W) (k : ℕ) :
    s1PolyAna N ((k : ℤ) * m) U (s1PolyPow N m W k) ∧
    (∀ d, ∀ r < k, r ≤ N → f1ZEqOn U (f1JetCoeff N r (s1PolyPow N m W k d)) f1ZZero) := by
  induction k with
  | zero =>
    refine ⟨?_, fun _ r hr => by omega⟩
    rw [Nat.cast_zero, zero_mul]
    exact s1PolyAna_const N 0 hU hUc (s1JetAna_one N hU hUc)
  | succ k ih =>
    have hana : s1PolyAna N (((k + 1 : ℕ) : ℤ) * m) U (s1PolyPow N m W (k + 1)) := by
      have heq : m + (k : ℤ) * m = ((k + 1 : ℕ) : ℤ) * m := by push_cast; ring
      rw [← heq]
      exact s1PolyProd_ana N hU hUc hW ih.1
    refine ⟨hana, fun d r hr hrN x q hq => ?_⟩
    change f1JetCoeff N r (fun x' y' p' => ∑ j ∈ Finset.range (d + 1),
      f1JetProd N m ((k : ℤ) * m) (W j) (s1PolyPow N m W k (d - j)) x' y' p') x q.1 q.2 = 0
    have hc : f1JetCoeff N r (fun x' y' p' => ∑ j ∈ Finset.range (d + 1),
        f1JetProd N m ((k : ℤ) * m) (W j) (s1PolyPow N m W k (d - j)) x' y' p') x q.1 q.2 =
        ∑ j ∈ Finset.range (d + 1),
          f1JetCoeff N r (f1JetProd N m ((k : ℤ) * m) (W j) (s1PolyPow N m W k (d - j))) x q.1 q.2 := by
      unfold f1JetCoeff; rw [map_sum, Polynomial.finsetSum_coeff]
    rw [hc]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [s1JetCoeff_prod N r hrN]
    refine Finset.sum_eq_zero fun a ha => ?_
    by_cases ha0 : a = 0
    · subst ha0
      have hz : f1ZEqOn U (f1JetCoeff N 0 (W j)) f1ZZero := fun x' z hz => hWid j x' z hz
      rw [s1ZProd_congr hU m ((k : ℤ) * m) hz (fun _ _ _ => rfl) x q hq]
      have h0 := s1ZProd_smul_left m ((k : ℤ) * m) hU 0 (P := f1ZZero)
        (Q := f1JetCoeff N (r - 0) (s1PolyPow N m W k (d - j)))
        (fun i => ((s1ZIsAnalytic_zero hU hUc m).2.2.2.1 i).1) x q hq
      have hsm : f1ZSmul 0 f1ZZero = f1ZZero := by ext p1 p2 p3; simp [f1ZSmul, f1ZZero]
      rw [hsm] at h0; simpa [f1ZSmul] using h0
    · have har : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hlt : r - a < k := by omega
      have hz := ih.2 (d - j) (r - a) hlt (by omega)
      rw [s1ZProd_congr hU m ((k : ℤ) * m) (fun _ _ _ => rfl) hz x q hq]
      have h0 := s1ZProd_smul_right m ((k : ℤ) * m) hU 0 (P := f1JetCoeff N a (W j))
        (Q := f1ZZero) (fun i => ((s1ZIsAnalytic_zero hU hUc ((k : ℤ) * m)).2.2.2.1 i).1) x q hq
      have hsm : f1ZSmul 0 f1ZZero = f1ZZero := by ext p1 p2 p3; simp [f1ZSmul, f1ZZero]
      rw [hsm] at h0; simpa [f1ZSmul] using h0

private theorem s1PolyPow_add (N : ℕ) (m : ℤ) {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) {W : ℕ → F1JetSym N} (hW : s1PolyAna N m U W)
    (hWid : s1PolyIdeal N U W) (a b : ℕ) :
    s1PolyEqOn N U (s1PolyProd N ((a : ℤ) * m) ((b : ℤ) * m)
        (s1PolyPow N m W a) (s1PolyPow N m W b))
      (s1PolyPow N m W (a + b)) := by
  induction a with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_add]
    exact s1PolyProd_one_left N hU hUc ((b : ℤ) * m) (s1PolyPow_ana_ideal N m hU hUc hW hWid b).1
  | succ a ih =>
    intro d x q hq
    have he1 : (((a + 1 : ℕ) : ℤ) * m) = m + (a : ℤ) * m := by push_cast; ring
    have he2 : (a : ℤ) * m + (b : ℤ) * m = ((a + b : ℕ) : ℤ) * m := by push_cast; ring
    have hpa := (s1PolyPow_ana_ideal N m hU hUc hW hWid a).1
    have hpb := (s1PolyPow_ana_ideal N m hU hUc hW hWid b).1
    have hass := s1PolyProd_assoc N hU hUc hW hpa hpb d x q hq
    rw [he1]
    change s1PolyProd N (m + (a : ℤ) * m) ((b : ℤ) * m)
        (s1PolyProd N m ((a : ℤ) * m) W (s1PolyPow N m W a)) (s1PolyPow N m W b) d x q.1 q.2 = _
    rw [hass]
    have hcon := s1PolyProd_congr N hU m ((a : ℤ) * m + (b : ℤ) * m) (P := W) (P' := W) (fun _ _ _ _ => rfl) ih d x q hq
    rw [hcon, he2]
    have hstep : a + 1 + b = (a + b) + 1 := by omega
    rw [hstep]; rfl

private theorem s1PolyPow_neg (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {W : ℕ → F1JetSym N} (hW : s1PolyAna N 1 U W) (hWid : s1PolyIdeal N U W) (k : ℕ) :
    s1PolyEqOn N U (s1PolyPow N 1 (s1PolyNeg N W) k)
      (s1PolySmul N ((-1 : ℂ) ^ k) (s1PolyPow N 1 W k)) := by
  induction k with
  | zero =>
    intro d x q _
    unfold s1PolyPow s1PolySmul f1JetSmul
    simp only [pow_zero, one_smul]
  | succ k ih =>
    intro d x q hq
    change s1PolyProd N 1 ((k : ℤ) * 1) (s1PolyNeg N W) (s1PolyPow N 1 (s1PolyNeg N W) k) d x q.1 q.2 = _
    rw [s1PolyProd_congr N hU 1 ((k : ℤ) * 1) (fun _ _ _ _ => rfl) ih d x q hq]
    have hneg : s1PolyNeg N W = s1PolySmul N (-1) W := by
      ext j d' y p; unfold s1PolyNeg s1PolySmul f1JetNeg f1JetSmul; simp
    rw [hneg]
    rw [s1PolyProd_smul_left N hU 1 ((k : ℤ) * 1) (-1) hW d x q hq]
    change (-1 : ℂ) • s1PolyProd N 1 ((k : ℤ) * 1) W
        (s1PolySmul N ((-1 : ℂ) ^ k) (s1PolyPow N 1 W k)) d x q.1 q.2 = _
    rw [s1PolyProd_smul_right N hU 1 ((k : ℤ) * 1) ((-1 : ℂ) ^ k)
      (s1PolyPow_ana_ideal N 1 hU hUc hW hWid k).1 d x q hq]
    unfold s1PolySmul f1JetSmul
    rw [smul_smul, ← pow_succ']
    rfl

private theorem s1PolyPow_degLe (N : ℕ) (m : ℤ) {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) {D : ℕ} {W : ℕ → F1JetSym N} (hD : s1PolyDegLe N U D W) (k : ℕ) :
    s1PolyDegLe N U (k * D) (s1PolyPow N m W k) := by
  induction k with
  | zero =>
    intro d hd x q _
    unfold s1PolyPow
    rw [ite_eq_right (fun h => by omega)]
  | succ k ih =>
    have h := s1PolyProd_degLe N hU hUc m ((k : ℤ) * m) hD ih
    have heq : D + k * D = (k + 1) * D := by ring
    rwa [heq] at h

private theorem s1PolyExp_ana (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {W : ℕ → F1JetSym N} (hW : s1PolyAna N 1 U W) (hWid : s1PolyIdeal N U W) :
    s1PolyAna N N U (s1PolyExp N W) := fun d =>
  s1JetAna_finset_sum (Finset.range (N + 1)) N N hU hUc _ fun k hk =>
    s1JetAna_smul _ (s1JetAna_of_le (by have := Finset.mem_range.mp hk; omega)
      ((s1PolyPow_ana_ideal N 1 hU hUc hW hWid k).1 d))

private theorem s1PolyExp_degLe (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {D : ℕ} {W : ℕ → F1JetSym N} (hD : s1PolyDegLe N U D W) :
    s1PolyDegLe N U (N * D) (s1PolyExp N W) := by
  intro d hd x q hq
  unfold s1PolyExp
  refine Finset.sum_eq_zero fun k hk => ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hkd : k * D < d := lt_of_le_of_lt (Nat.mul_le_mul_right D hkN) hd
  rw [s1PolyPow_degLe N 1 hU hUc hD k d hkd x q hq, smul_zero]

private theorem s1PolyExp_inv_left (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {W : ℕ → F1JetSym N} (hW : s1PolyAna N 1 U W) (hWid : s1PolyIdeal N U W) :
    s1PolyEqOn N U (s1PolyProd N N N (s1PolyExp N (s1PolyNeg N W)) (s1PolyExp N W))
      (s1PolyConst N (f1JetOne N)) := by
  have hWneg : s1PolyAna N 1 U (s1PolyNeg N W) := fun d => s1JetAna_neg (hW d)
  have hWnegid : s1PolyIdeal N U (s1PolyNeg N W) := fun d x q hq => by
    unfold s1PolyNeg; rw [s1JetCoeff_neg]; simp [f1ZSmul, hWid d x q hq]
  intro d x q hq
  change s1PolyProd N N N (fun d' x' y' p' => ∑ a ∈ Finset.range (N + 1),
    s1PolySmul N (((a.factorial : ℂ))⁻¹) (s1PolyPow N 1 (s1PolyNeg N W) a) d' x' y' p')
    (s1PolyExp N W) d x q.1 q.2 = _
  rw [s1PolyProd_finset_sum_left (Finset.range (N + 1)) N hU hUc N N
    (fun a => s1PolySmul N (((a.factorial : ℂ))⁻¹) (s1PolyPow N 1 (s1PolyNeg N W) a))
    (s1PolyExp N W)
    (fun a ha => fun j => s1JetAna_smul _ (s1JetAna_of_le (by have := Finset.mem_range.mp ha; omega)
      ((s1PolyPow_ana_ideal N 1 hU hUc hWneg hWnegid a).1 j))) d x q hq]
  have hstep1 : ∀ a ∈ Finset.range (N + 1),
      s1PolyProd N N N (s1PolySmul N (((a.factorial : ℂ))⁻¹) (s1PolyPow N 1 (s1PolyNeg N W) a))
        (s1PolyExp N W) d x q.1 q.2 =
      ∑ b ∈ Finset.range (N + 1),
        ((-1 : ℂ) ^ a * ((a.factorial : ℂ))⁻¹ * ((b.factorial : ℂ))⁻¹) •
          s1PolyPow N 1 W (a + b) d x q.1 q.2 := by
    intro a ha
    have haN : (a : ℤ) * 1 ≤ N := by have := Finset.mem_range.mp ha; omega
    change s1PolyProd N N N _ (fun d' x' y' p' => ∑ b ∈ Finset.range (N + 1),
      s1PolySmul N (((b.factorial : ℂ))⁻¹) (s1PolyPow N 1 W b) d' x' y' p') d x q.1 q.2 = _
    rw [s1PolyProd_finset_sum_right (Finset.range (N + 1)) N hU hUc N N _
      (fun b => s1PolySmul N (((b.factorial : ℂ))⁻¹) (s1PolyPow N 1 W b))
      (fun b hb => fun j => s1JetAna_smul _ (s1JetAna_of_le (by have := Finset.mem_range.mp hb; omega)
        ((s1PolyPow_ana_ideal N 1 hU hUc hW hWid b).1 j))) d x q hq]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbN : (b : ℤ) * 1 ≤ N := by have := Finset.mem_range.mp hb; omega
    have hpa := s1PolyAna_of_le haN (s1PolyPow_ana_ideal N 1 hU hUc hWneg hWnegid a).1
    have hpb := s1PolyAna_of_le hbN (s1PolyPow_ana_ideal N 1 hU hUc hW hWid b).1
    rw [s1PolyProd_smul_left N hU N N _ hpa d x q hq]
    change (((a.factorial : ℂ))⁻¹) • s1PolyProd N N N (s1PolyPow N 1 (s1PolyNeg N W) a)
      (s1PolySmul N (((b.factorial : ℂ))⁻¹) (s1PolyPow N 1 W b)) d x q.1 q.2 = _
    rw [s1PolyProd_smul_right N hU N N _ hpb d x q hq]
    change (((a.factorial : ℂ))⁻¹) • ((((b.factorial : ℂ))⁻¹) •
      s1PolyProd N N N (s1PolyPow N 1 (s1PolyNeg N W) a) (s1PolyPow N 1 W b) d x q.1 q.2) = _
    rw [s1PolyProd_congr N hU N N (s1PolyPow_neg N hU hUc hW hWid a) (fun _ _ _ _ => rfl) d x q hq,
      s1PolyProd_smul_left N hU N N _ (s1PolyAna_of_le haN (s1PolyPow_ana_ideal N 1 hU hUc hW hWid a).1) d x q hq]
    change (((a.factorial : ℂ))⁻¹) • ((((b.factorial : ℂ))⁻¹) • (((-1 : ℂ) ^ a) •
      s1PolyProd N N N (s1PolyPow N 1 W a) (s1PolyPow N 1 W b) d x q.1 q.2)) = _
    rw [s1PolyProd_order_indep N hU haN hbN (s1PolyPow_ana_ideal N 1 hU hUc hW hWid a).1
      (s1PolyPow_ana_ideal N 1 hU hUc hW hWid b).1 d x q hq,
      s1PolyPow_add N 1 hU hUc hW hWid a b d x q hq, smul_smul, smul_smul]
    congr 1; ring
  dsimp only
  rw [Finset.sum_congr rfl hstep1]
  have hzero_hi : ∀ k, N < k → s1PolyPow N 1 W k d x q.1 q.2 = 0 := by
    intro k hk
    have h0 : f1JetEqOn N U (s1PolyPow N 1 W k d) (fun _ _ _ => 0) := by
      rw [s1JetEqOn_iff_coeff]
      intro r hr x' z hz
      have h' := (s1PolyPow_ana_ideal N 1 hU hUc hW hWid k).2 d r (by omega) hr x' z hz
      have hz0 : f1JetCoeff N r (fun _ _ _ => 0) x' z.1 z.2 = 0 := by unfold f1JetCoeff; simp
      rw [hz0]; exact h'
    exact h0 x q hq
  have hsplit : ∀ a ∈ Finset.range (N + 1), ∀ b ∈ Finset.range (N + 1),
      ((-1 : ℂ) ^ a * ((a.factorial : ℂ))⁻¹ * ((b.factorial : ℂ))⁻¹) •
        s1PolyPow N 1 W (a + b) d x q.1 q.2 =
      ∑ k ∈ Finset.range (N + 1),
        if a + b = k then
          ((-1 : ℂ) ^ a * ((a.factorial : ℂ))⁻¹ * ((b.factorial : ℂ))⁻¹) •
            s1PolyPow N 1 W k d x q.1 q.2
        else 0 := by
    intro a _ b _
    by_cases hle : a + b ≤ N
    · rw [Finset.sum_eq_single (a + b)]
      · simp
      · intro k _ hk; rw [ite_eq_right (fun h => absurd h.symm hk)]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hnot
    · rw [hzero_hi (a + b) (by omega), smul_zero]
      symm; exact Finset.sum_eq_zero fun k hk => ite_eq_right fun h => by
        have := Finset.mem_range.mp hk; omega
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hsplit a ha b hb]
  calc
    _ = ∑ a ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
          if a + b = k then
            ((-1 : ℂ) ^ a * ((a.factorial : ℂ))⁻¹ * ((b.factorial : ℂ))⁻¹) •
              s1PolyPow N 1 W k d x q.1 q.2
          else 0 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k ∈ Finset.range (N + 1), ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
          if a + b = k then
            ((-1 : ℂ) ^ a * ((a.factorial : ℂ))⁻¹ * ((b.factorial : ℂ))⁻¹) •
              s1PolyPow N 1 W k d x q.1 q.2
          else 0 := Finset.sum_comm
    _ = ∑ k ∈ Finset.range (N + 1),
          (∑ a ∈ Finset.range (k + 1),
            (-1 : ℂ) ^ a * ((a.factorial : ℂ))⁻¹ * (((k - a).factorial : ℂ))⁻¹) •
          s1PolyPow N 1 W k d x q.1 q.2 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Finset.sum_smul]
        have hcoll : ∀ a ∈ Finset.range (N + 1),
            (∑ b ∈ Finset.range (N + 1),
              if a + b = k then
                ((-1 : ℂ) ^ a * ((a.factorial : ℂ))⁻¹ * ((b.factorial : ℂ))⁻¹) •
                  s1PolyPow N 1 W k d x q.1 q.2
              else 0) =
            if a ≤ k then
              ((-1 : ℂ) ^ a * ((a.factorial : ℂ))⁻¹ * (((k - a).factorial : ℂ))⁻¹) •
                s1PolyPow N 1 W k d x q.1 q.2
            else 0 := by
          intro a _
          by_cases hak : a ≤ k
          · rw [ite_eq_left (hak), Finset.sum_eq_single (k - a)]
            · rw [ite_eq_left ((by omega))]
            · intro b _ hb; rw [ite_eq_right (fun h => absurd (by omega) hb)]
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · rw [ite_eq_right (fun h => absurd h hak)]
            exact Finset.sum_eq_zero fun b _ => ite_eq_right fun h => by omega
        rw [Finset.sum_congr rfl hcoll, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext a; simp only [Finset.mem_range, Finset.mem_filter]; omega
    _ = s1PolyConst N (f1JetOne N) d x q.1 q.2 := by
        rw [Finset.sum_eq_single 0]
        · simp [s1PolyPow]; rfl
        · intro k _ hk0
          have hcoef : ∑ a ∈ Finset.range (k + 1),
              (-1 : ℂ) ^ a * ((a.factorial : ℂ))⁻¹ * (((k - a).factorial : ℂ))⁻¹ = 0 := by
            have hfk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
            have hmul : (k.factorial : ℂ) * (∑ a ∈ Finset.range (k + 1),
                (-1 : ℂ) ^ a * ((a.factorial : ℂ))⁻¹ * (((k - a).factorial : ℂ))⁻¹) = 0 := by
              rw [Finset.mul_sum]
              have hterm : ∀ a ∈ Finset.range (k + 1),
                  (k.factorial : ℂ) * ((-1 : ℂ) ^ a * ((a.factorial : ℂ))⁻¹ * (((k - a).factorial : ℂ))⁻¹) =
                  (-1 : ℂ) ^ a * (1 : ℂ) ^ (k - a) * (k.choose a : ℂ) := by
                intro a ha
                have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
                have hfa : (a.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
                have hfka : ((k - a).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k - a)
                have hch : (k.choose a : ℂ) * (a.factorial : ℂ) * ((k - a).factorial : ℂ) =
                    (k.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hak
                field_simp [hfa, hfka]
                rw [← hch]; ring
              rw [Finset.sum_congr rfl hterm, ← add_pow (-1 : ℂ) (1 : ℂ) k]
              simp [hk0]
            exact (mul_eq_zero.mp hmul).resolve_left hfk
          rw [hcoef, zero_smul]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) hnot

private theorem s1PolyExp_inv_right (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {W : ℕ → F1JetSym N} (hW : s1PolyAna N 1 U W) (hWid : s1PolyIdeal N U W) :
    s1PolyEqOn N U (s1PolyProd N N N (s1PolyExp N W) (s1PolyExp N (s1PolyNeg N W)))
      (s1PolyConst N (f1JetOne N)) := by
  have hWneg : s1PolyAna N 1 U (s1PolyNeg N W) := fun d => s1JetAna_neg (hW d)
  have hWnegid : s1PolyIdeal N U (s1PolyNeg N W) := fun d x q hq => by
    unfold s1PolyNeg; rw [s1JetCoeff_neg]; simp [f1ZSmul, hWid d x q hq]
  have hneg2 : s1PolyNeg N (s1PolyNeg N W) = W := by
    ext d x y p; unfold s1PolyNeg f1JetNeg; exact neg_neg _
  have h := s1PolyExp_inv_left N hU hUc hWneg hWnegid
  rwa [hneg2] at h

end S1JetBch

private theorem s1PolyDeriv_congr (N : ℕ) {U : Set F1PhasePt} {P Q : ℕ → F1JetSym N}
    (hPQ : s1PolyEqOn N U P Q) : s1PolyEqOn N U (s1PolyDeriv N P) (s1PolyDeriv N Q) := by
  intro d x q hq; unfold s1PolyDeriv f1JetSmul; rw [hPQ (d + 1) x q hq]

private theorem s1PolyDeriv_ideal (N : ℕ) {U : Set F1PhasePt} {P : ℕ → F1JetSym N}
    (hPid : s1PolyIdeal N U P) : s1PolyIdeal N U (s1PolyDeriv N P) := by
  intro d x q hq; unfold s1PolyDeriv; rw [s1JetCoeff_smul]; simp [f1ZSmul, hPid (d + 1) x q hq]

private theorem s1PolyDeriv_const (N : ℕ) (C : F1JetSym N) :
    s1PolyDeriv N (s1PolyConst N C) = fun _ _ _ _ => 0 := by
  ext d x y p; unfold s1PolyDeriv s1PolyConst f1JetSmul; simp

private theorem s1PolyDeriv_add (N : ℕ) (P Q : ℕ → F1JetSym N) :
    s1PolyDeriv N (s1PolyAdd N P Q) = s1PolyAdd N (s1PolyDeriv N P) (s1PolyDeriv N Q) := by
  ext d x y p; unfold s1PolyDeriv s1PolyAdd f1JetAdd f1JetSmul; exact smul_add _ _ _

private theorem s1PolyDeriv_smul (N : ℕ) (c : ℂ) (P : ℕ → F1JetSym N) :
    s1PolyDeriv N (s1PolySmul N c P) = s1PolySmul N c (s1PolyDeriv N P) := by
  ext d x y p; unfold s1PolyDeriv s1PolySmul f1JetSmul; rw [smul_comm]

private theorem s1PolyDeriv_finset_sum {ι : Type} (s : Finset ι) (N : ℕ)
    (F : ι → ℕ → F1JetSym N) :
    s1PolyDeriv N (fun d x y p => ∑ a ∈ s, F a d x y p) =
      fun d x y p => ∑ a ∈ s, s1PolyDeriv N (F a) d x y p := by
  ext d x y p; unfold s1PolyDeriv f1JetSmul; exact Finset.smul_sum

private theorem s1PolyDeriv_degLe (N : ℕ) {U : Set F1PhasePt} {D : ℕ} {P : ℕ → F1JetSym N}
    (hD : s1PolyDegLe N U D P) : s1PolyDegLe N U D (s1PolyDeriv N P) := by
  intro d hd x q hq
  unfold s1PolyDeriv f1JetSmul
  rw [hD (d + 1) (by omega) x q hq, smul_zero]

section S1JetBch

variable [hLoc : Fact T_f_1_local_model_v1]

private theorem s1PolyDeriv_ana (N : ℕ) {m : ℤ} {U : Set F1PhasePt} {P : ℕ → F1JetSym N}
    (hP : s1PolyAna N m U P) : s1PolyAna N m U (s1PolyDeriv N P) :=
  fun d => s1JetAna_smul _ (hP (d + 1))

private theorem s1PolyDeriv_prod (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (m n : ℤ)
    {P Q : ℕ → F1JetSym N} (hP : s1PolyAna N m U P) (hQ : s1PolyAna N n U Q) :
    s1PolyEqOn N U (s1PolyDeriv N (s1PolyProd N m n P Q))
      (s1PolyAdd N (s1PolyProd N m n (s1PolyDeriv N P) Q)
        (s1PolyProd N m n P (s1PolyDeriv N Q))) := by
  intro d x q hq
  unfold s1PolyDeriv s1PolyProd s1PolyAdd f1JetAdd f1JetSmul
  rw [Finset.smul_sum]
  have hsplit : ∀ j ∈ Finset.range (d + 2),
      (((d + 1 : ℕ) : ℂ)) • f1JetProd N m n (P j) (Q (d + 1 - j)) x q.1 q.2 =
      ((j : ℂ)) • f1JetProd N m n (P j) (Q (d + 1 - j)) x q.1 q.2 +
      (((d + 1 - j : ℕ) : ℂ)) • f1JetProd N m n (P j) (Q (d + 1 - j)) x q.1 q.2 := by
    intro j hj
    have hjd : j ≤ d + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← add_smul]
    congr 1
    exact_mod_cast (Nat.add_sub_of_le hjd).symm
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : d + 1 - (j + 1) = d - j := by omega
    rw [hsub]
    exact (s1JetProd_smul_left N hU m n ((j + 1 : ℕ) : ℂ) (hP (j + 1)) x q hq).symm
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : d + 1 - j = (d - j) + 1 := by omega
    rw [hsub]
    exact (s1JetProd_smul_right N hU m n (((d - j) + 1 : ℕ) : ℂ) (hQ (d - j + 1)) x q hq).symm

private theorem s1PolyDeriv_pow (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {W : ℕ → F1JetSym N} (hW : s1PolyAna N 1 U W) (hWid : s1PolyIdeal N U W) (k : ℕ) :
    s1PolyEqOn N U (s1PolyDeriv N (s1PolyPow N 1 W k))
      (fun d x y p => ∑ j ∈ Finset.range k,
        s1PolyProd N ((j : ℤ) * 1 + 1) (((k - 1 - j : ℕ) : ℤ) * 1)
          (s1PolyProd N ((j : ℤ) * 1) 1 (s1PolyPow N 1 W j) (s1PolyDeriv N W))
          (s1PolyPow N 1 W (k - 1 - j)) d x y p) := by
  induction k with
  | zero =>
    intro d x q _
    simp only [s1PolyPow, Finset.range_zero, Finset.sum_empty]
    unfold s1PolyDeriv f1JetSmul; simp
  | succ k ih =>
    intro d x q hq
    have hpk := (s1PolyPow_ana_ideal N 1 hU hUc hW hWid k).1
    have hdW : s1PolyAna N 1 U (s1PolyDeriv N W) := s1PolyDeriv_ana N hW
    change s1PolyDeriv N (s1PolyProd N 1 ((k : ℤ) * 1) W (s1PolyPow N 1 W k)) d x q.1 q.2 = _
    rw [s1PolyDeriv_prod N hU 1 ((k : ℤ) * 1) hW hpk d x q hq]
    unfold s1PolyAdd f1JetAdd
    dsimp only
    rw [Finset.sum_range_succ']
    refine (congrArg₂ (· + ·) ?_ ?_).trans (add_comm _ _)
    · -- j = 0 term: (∂_t W) * W^k = (1 * ∂_t W) * W^k
      simp only [Nat.cast_zero, zero_mul, zero_add, Nat.add_sub_cancel, Nat.sub_zero]
      have h1 := s1PolyProd_one_left N hU hUc 1 hdW
      exact (s1PolyProd_congr N hU 1 ((k : ℤ) * 1) h1 (fun _ _ _ _ => rfl) d x q hq).symm
    · -- j + 1 terms: W * ∂_t (W^k) = ∑_{j<k} W^{j+1} * (∂_t W) * W^{k-1-j}
      rw [s1PolyProd_congr N hU 1 ((k : ℤ) * 1) (fun _ _ _ _ => rfl) ih d x q hq]
      have hana_term : ∀ j ∈ Finset.range k, s1PolyAna N ((k : ℤ) * 1) U
          (s1PolyProd N ((j : ℤ) * 1 + 1) (((k - 1 - j : ℕ) : ℤ) * 1)
            (s1PolyProd N ((j : ℤ) * 1) 1 (s1PolyPow N 1 W j) (s1PolyDeriv N W))
            (s1PolyPow N 1 W (k - 1 - j))) := by
        intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        have heq : (j : ℤ) * 1 + 1 + ((k - 1 - j : ℕ) : ℤ) * 1 = (k : ℤ) * 1 := by omega
        have h := s1PolyProd_ana N hU hUc
          (s1PolyProd_ana N hU hUc (s1PolyPow_ana_ideal N 1 hU hUc hW hWid j).1 hdW)
          (s1PolyPow_ana_ideal N 1 hU hUc hW hWid (k - 1 - j)).1
        rwa [heq] at h
      rw [s1PolyProd_finset_sum_right (Finset.range k) N hU hUc 1 ((k : ℤ) * 1) W _ hana_term d x q hq]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hsub : k + 1 - 1 - (j + 1) = k - 1 - j := by omega
      rw [hsub]
      have heq1 : (j : ℤ) * 1 + 1 + ((k - 1 - j : ℕ) : ℤ) * 1 = (k : ℤ) * 1 := by omega
      have hpj := (s1PolyPow_ana_ideal N 1 hU hUc hW hWid j).1
      have hpkj := (s1PolyPow_ana_ideal N 1 hU hUc hW hWid (k - 1 - j)).1
      have hmid := s1PolyProd_ana N hU hUc hpj hdW
      have hass1 := s1PolyProd_assoc N hU hUc hW hmid hpkj d x q hq
      have hass2 := s1PolyProd_assoc N hU hUc hW hpj hdW
      rw [← heq1, ← hass1]
      have hord : 1 + ((j : ℤ) * 1 + 1) = ((j + 1 : ℕ) : ℤ) * 1 + 1 := by push_cast; ring
      rw [hord]
      refine s1PolyProd_congr N hU (((j + 1 : ℕ) : ℤ) * 1 + 1) (((k - 1 - j : ℕ) : ℤ) * 1)
        (fun d' x' z hz => ?_) (fun _ _ _ _ => rfl) d x q hq
      have hord2 : 1 + (j : ℤ) * 1 = ((j + 1 : ℕ) : ℤ) * 1 := by push_cast; ring
      have ha2 := hass2 d' x' z hz
      rw [← ha2, hord2]; rfl

private theorem s1PolyAdStep_iter_ana_ideal_binom (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) {W P : ℕ → F1JetSym N} (hW : s1PolyAna N 1 U W)
    (hWid : s1PolyIdeal N U W) (hP : s1PolyAna N 1 U P) (hPid : s1PolyIdeal N U P) (n : ℕ) :
    s1PolyAna N 1 U ((s1PolyAdStep N W)^[n] P) ∧
    (∀ d, ∀ r < n + 1, r ≤ N → f1ZEqOn U (f1JetCoeff N r ((s1PolyAdStep N W)^[n] P d)) f1ZZero) ∧
    s1PolyEqOn N U ((s1PolyAdStep N W)^[n] P)
      (fun d x y p => ∑ b ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ b * (n.choose b : ℂ)) •
          s1PolyProd N (((n - b : ℕ) : ℤ) * 1 + 1) ((b : ℤ) * 1)
            (s1PolyProd N (((n - b : ℕ) : ℤ) * 1) 1 (s1PolyPow N 1 W (n - b)) P)
            (s1PolyPow N 1 W b) d x y p) := by
  induction n with
  | zero =>
    refine ⟨hP, fun d r hr _ x q hq => by
      have hr0 : r = 0 := by omega
      subst hr0; exact hPid d x q hq, ?_⟩
    intro d x q hq
    simp only [Function.iterate_zero, id_eq, Finset.range_one, Finset.sum_singleton,
      pow_zero, Nat.choose_self, Nat.cast_one, mul_one, one_smul, Nat.sub_self, Nat.cast_zero,
      zero_add]
    have h1 := s1PolyProd_one_left N hU hUc 1 hP
    have h2 := s1PolyProd_one_right N hU hUc 1 (s1PolyAna_congr hP (fun d' x' z hz => (h1 d' x' z hz).symm))
    exact (h1 d x q hq).symm.trans (h2 d x q hq).symm
  | succ n ih =>
    let Q := (s1PolyAdStep N W)^[n] P
    have hQana : s1PolyAna N 1 U Q := ih.1
    have hstep_ana : s1PolyAna N 1 U (s1PolyAdStep N W Q) := by
      intro d r hr
      have hc : f1JetCoeff N r (s1PolyAdStep N W Q d) = fun x y p =>
          ∑ j ∈ Finset.range (d + 1), ∑ a ∈ Finset.range (r + 1),
            f1ZComm 1 1 (f1JetCoeff N a (W j)) (f1JetCoeff N (r - a) (Q (d - j))) x y p := by
        ext x y p
        unfold s1PolyAdStep s1PolyComm s1PolyProd
        rw [s1JetCoeff_sub]
        have h1 : f1JetCoeff N r (fun x' y' p' => ∑ j ∈ Finset.range (d + 1),
            f1JetProd N 1 1 (W j) (Q (d - j)) x' y' p') x y p =
            ∑ j ∈ Finset.range (d + 1), ∑ a ∈ Finset.range (r + 1),
              f1ZProd 1 1 (f1JetCoeff N a (W j)) (f1JetCoeff N (r - a) (Q (d - j))) x y p := by
          unfold f1JetCoeff; rw [map_sum, Polynomial.finsetSum_coeff]
          refine Finset.sum_congr rfl fun j _ => ?_
          change f1JetCoeff N r (f1JetProd N 1 1 (W j) (Q (d - j))) x y p = _
          rw [s1JetCoeff_prod N r hr]; rfl
        have h2 : f1JetCoeff N r (fun x' y' p' => ∑ j ∈ Finset.range (d + 1),
            f1JetProd N 1 1 (Q j) (W (d - j)) x' y' p') x y p =
            ∑ j ∈ Finset.range (d + 1), ∑ a ∈ Finset.range (r + 1),
              f1ZProd 1 1 (f1JetCoeff N (r - a) (Q (d - j))) (f1JetCoeff N a (W j)) x y p := by
          unfold f1JetCoeff; rw [map_sum, Polynomial.finsetSum_coeff]
          rw [← Finset.sum_range_reflect (fun j => (coefficientPolynomial N (f1JetProd N 1 1 (Q j) (W (d - j)) x y p)).coeff r) (d + 1)]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsub : d + 1 - 1 - j = d - j := by omega
          have hsub2 : d - (d - j) = j := by omega
          rw [hsub, hsub2]
          change f1JetCoeff N r (f1JetProd N 1 1 (Q (d - j)) (W j)) x y p = _
          rw [s1JetCoeff_prod N r hr]; dsimp only
          rw [← Finset.sum_range_reflect (fun a => f1ZProd 1 1 (f1JetCoeff N a (Q (d - j))) (f1JetCoeff N (r - a) (W j)) x y p) (r + 1)]
          refine Finset.sum_congr rfl fun a ha => ?_
          have har : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          have hs1 : r + 1 - 1 - a = r - a := by omega
          have hs2 : r - (r - a) = a := by omega
          rw [hs1, hs2]; rfl
        simp only [f1ZSub, h1, h2, ← Finset.sum_sub_distrib]
        rfl
      rw [hc]
      exact s1ZIsAnalytic_finset_sum (Finset.range (d + 1)) hU hUc 1 _ fun j _ =>
        s1ZIsAnalytic_finset_sum (Finset.range (r + 1)) hU hUc 1 _ fun a ha => by
          have h := s1ZIsAnalytic_comm (hW j a (by have := Finset.mem_range.mp ha; omega))
            (hQana (d - j) (r - a) (by omega))
          simpa using h
    have hstep_van : ∀ d, ∀ r < n + 2, r ≤ N →
        f1ZEqOn U (f1JetCoeff N r (s1PolyAdStep N W Q d)) f1ZZero := by
      intro d r hr hrN x q hq
      have hcomm : f1JetCoeff N r (s1PolyAdStep N W Q d) x q.1 q.2 =
          ∑ j ∈ Finset.range (d + 1), ∑ a ∈ Finset.range (r + 1),
            f1ZComm 1 1 (f1JetCoeff N a (W j)) (f1JetCoeff N (r - a) (Q (d - j))) x q.1 q.2 := by
        unfold s1PolyAdStep s1PolyComm s1PolyProd
        rw [s1JetCoeff_sub]
        have h1 : f1JetCoeff N r (fun x' y' p' => ∑ j ∈ Finset.range (d + 1),
            f1JetProd N 1 1 (W j) (Q (d - j)) x' y' p') x q.1 q.2 =
            ∑ j ∈ Finset.range (d + 1), ∑ a ∈ Finset.range (r + 1),
              f1ZProd 1 1 (f1JetCoeff N a (W j)) (f1JetCoeff N (r - a) (Q (d - j))) x q.1 q.2 := by
          unfold f1JetCoeff; rw [map_sum, Polynomial.finsetSum_coeff]
          refine Finset.sum_congr rfl fun j _ => by
            change f1JetCoeff N r (f1JetProd N 1 1 (W j) (Q (d - j))) x q.1 q.2 = _
            rw [s1JetCoeff_prod N r hrN]; rfl
        have h2 : f1JetCoeff N r (fun x' y' p' => ∑ j ∈ Finset.range (d + 1),
            f1JetProd N 1 1 (Q j) (W (d - j)) x' y' p') x q.1 q.2 =
            ∑ j ∈ Finset.range (d + 1), ∑ a ∈ Finset.range (r + 1),
              f1ZProd 1 1 (f1JetCoeff N (r - a) (Q (d - j))) (f1JetCoeff N a (W j)) x q.1 q.2 := by
          unfold f1JetCoeff; rw [map_sum, Polynomial.finsetSum_coeff]
          rw [← Finset.sum_range_reflect (fun j => (coefficientPolynomial N (f1JetProd N 1 1 (Q j) (W (d - j)) x q.1 q.2)).coeff r) (d + 1)]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hsub : d + 1 - 1 - j = d - j := by omega
          have hsub2 : d - (d - j) = j := by omega
          rw [hsub, hsub2]
          change f1JetCoeff N r (f1JetProd N 1 1 (Q (d - j)) (W j)) x q.1 q.2 = _
          rw [s1JetCoeff_prod N r hrN]; dsimp only
          rw [← Finset.sum_range_reflect (fun a => f1ZProd 1 1 (f1JetCoeff N a (Q (d - j))) (f1JetCoeff N (r - a) (W j)) x q.1 q.2) (r + 1)]
          refine Finset.sum_congr rfl fun a ha => ?_
          have har : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          have hs1 : r + 1 - 1 - a = r - a := by omega
          have hs2 : r - (r - a) = a := by omega
          rw [hs1, hs2]; rfl
        simp only [f1ZSub, h1, h2, ← Finset.sum_sub_distrib]; rfl
      rw [hcomm]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a _ => ?_
      unfold f1ZComm f1ZSub
      by_cases ha0 : a = 0
      · subst ha0
        have hz : f1ZEqOn U (f1JetCoeff N 0 (W j)) f1ZZero := fun x' z hz => hWid j x' z hz
        rw [s1ZProd_congr hU 1 1 hz (fun _ _ _ => rfl) x q hq,
          s1ZProd_congr hU 1 1 (fun _ _ _ => rfl) hz x q hq]
        have h0L := s1ZProd_smul_left 1 1 hU 0 (P := f1ZZero) (Q := f1JetCoeff N (r - 0) (Q (d - j)))
          (fun i => ((s1ZIsAnalytic_zero hU hUc 1).2.2.2.1 i).1) x q hq
        have h0R := s1ZProd_smul_right 1 1 hU 0 (P := f1JetCoeff N (r - 0) (Q (d - j))) (Q := f1ZZero)
          (fun i => ((s1ZIsAnalytic_zero hU hUc 1).2.2.2.1 i).1) x q hq
        have hsm : f1ZSmul 0 f1ZZero = f1ZZero := by ext p1 p2 p3; simp [f1ZSmul, f1ZZero]
        rw [hsm] at h0L h0R; simp only [f1ZSmul, zero_mul] at h0L h0R; rw [h0L, h0R, sub_self]
      · have hlt : r - a < n + 1 := by omega
        have hz := ih.2.1 (d - j) (r - a) hlt (by omega)
        rw [s1ZProd_congr hU 1 1 (fun _ _ _ => rfl) hz x q hq,
          s1ZProd_congr hU 1 1 hz (fun _ _ _ => rfl) x q hq]
        have h0R := s1ZProd_smul_right 1 1 hU 0 (P := f1JetCoeff N a (W j)) (Q := f1ZZero)
          (fun i => ((s1ZIsAnalytic_zero hU hUc 1).2.2.2.1 i).1) x q hq
        have h0L := s1ZProd_smul_left 1 1 hU 0 (P := f1ZZero) (Q := f1JetCoeff N a (W j))
          (fun i => ((s1ZIsAnalytic_zero hU hUc 1).2.2.2.1 i).1) x q hq
        have hsm : f1ZSmul 0 f1ZZero = f1ZZero := by ext p1 p2 p3; simp [f1ZSmul, f1ZZero]
        rw [hsm] at h0L h0R; simp only [f1ZSmul, zero_mul] at h0L h0R; rw [h0L, h0R, sub_self]
    refine ⟨?_, ?_, ?_⟩
    · intro d; rw [Function.iterate_succ_apply']; exact hstep_ana d
    · intro d r hr hrN; rw [Function.iterate_succ_apply']; exact hstep_van d r hr hrN
    · -- Binomial expansion at step n + 1 via Pascal's rule
      let term : ℕ → ℕ → ℕ → F1JetSym N := fun a b =>
        s1PolyProd N ((a : ℤ) * 1 + 1) ((b : ℤ) * 1)
          (s1PolyProd N ((a : ℤ) * 1) 1 (s1PolyPow N 1 W a) P) (s1PolyPow N 1 W b)
      have hterm_ana : ∀ a b : ℕ, s1PolyAna N ((a : ℤ) * 1 + 1 + (b : ℤ) * 1) U (term a b) := fun a b =>
        s1PolyProd_ana N hU hUc
          (s1PolyProd_ana N hU hUc (s1PolyPow_ana_ideal N 1 hU hUc hW hWid a).1 hP)
          (s1PolyPow_ana_ideal N 1 hU hUc hW hWid b).1
      have hW_left : ∀ a b : ℕ, s1PolyEqOn N U
          (s1PolyProd N 1 ((a : ℤ) * 1 + 1 + (b : ℤ) * 1) W (term a b)) (term (a + 1) b) := by
        intro a b d x q hq
        have hpa := (s1PolyPow_ana_ideal N 1 hU hUc hW hWid a).1
        have hpb := (s1PolyPow_ana_ideal N 1 hU hUc hW hWid b).1
        have h1 := s1PolyProd_assoc N hU hUc hW (s1PolyProd_ana N hU hUc hpa hP) hpb d x q hq
        have h2 := s1PolyProd_assoc N hU hUc hW hpa hP
        have heq1 : (1 : ℤ) + ((a : ℤ) * 1 + 1) = ((a + 1 : ℕ) : ℤ) * 1 + 1 := by push_cast; ring
        have heq2 : (1 : ℤ) + (a : ℤ) * 1 = ((a + 1 : ℕ) : ℤ) * 1 := by push_cast; ring
        rw [← h1, heq1]
        refine s1PolyProd_congr N hU (((a + 1 : ℕ) : ℤ) * 1 + 1) ((b : ℤ) * 1)
          (fun d' x' z hz => ?_) (fun _ _ _ _ => rfl) d x q hq
        rw [← h2 d' x' z hz, heq2]; rfl
      have hW_right : ∀ a b : ℕ, s1PolyEqOn N U
          (s1PolyProd N ((a : ℤ) * 1 + 1 + (b : ℤ) * 1) 1 (term a b) W) (term a (b + 1)) := by
        intro a b d x q hq
        have hpa := (s1PolyPow_ana_ideal N 1 hU hUc hW hWid a).1
        have hpb := (s1PolyPow_ana_ideal N 1 hU hUc hW hWid b).1
        have h1 := s1PolyProd_assoc N hU hUc (s1PolyProd_ana N hU hUc hpa hP) hpb hW d x q hq
        have hW1 : s1PolyEqOn N U (s1PolyPow N 1 W 1) W := s1PolyProd_one_right N hU hUc 1 hW
        have h2 := s1PolyPow_add N 1 hU hUc hW hWid b 1
        have heq : (b : ℤ) * 1 + 1 = ((b + 1 : ℕ) : ℤ) * 1 := by push_cast; ring
        rw [h1, heq]
        refine s1PolyProd_congr N hU ((a : ℤ) * 1 + 1) (((b + 1 : ℕ) : ℤ) * 1)
          (fun _ _ _ _ => rfl) (fun d' x' z hz => ?_) d x q hq
        have hcon := s1PolyProd_congr N hU ((b : ℤ) * 1) (1 * 1)
          (P := s1PolyPow N 1 W b) (P' := s1PolyPow N 1 W b) (fun _ _ _ _ => rfl)
          (fun d'' x'' w hw => (hW1 d'' x'' w hw).symm) d' x' z hz
        simp only [Nat.cast_one, one_mul] at hcon h2
        exact hcon.trans (h2 d' x' z hz)
      let M : ℤ := (n : ℤ) + 1
      have hMge : (1 : ℤ) ≤ M := by omega
      have hterm_M : ∀ b ∈ Finset.range (n + 1), s1PolyAna N M U (term (n - b) b) := by
        intro b hb
        have hbn : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        have heq : ((n - b : ℕ) : ℤ) * 1 + 1 + (b : ℤ) * 1 = M := by simp only [M]; omega
        have h := hterm_ana (n - b) b
        rwa [heq] at h
      intro d x q hq
      rw [Function.iterate_succ_apply']
      unfold s1PolyAdStep s1PolyComm f1JetSub
      have hL : s1PolyProd N 1 1 W Q d x q.1 q.2 =
          ∑ b ∈ Finset.range (n + 1), ((-1 : ℂ) ^ b * (n.choose b : ℂ)) •
            term (n - b + 1) b d x q.1 q.2 := by
        rw [← s1PolyProd_order_indep N hU (le_refl 1) hMge hW hQana d x q hq,
          s1PolyProd_congr N hU 1 M (fun _ _ _ _ => rfl) ih.2.2 d x q hq]
        change s1PolyProd N 1 M W (fun d x y p => ∑ b ∈ Finset.range (n + 1),
          s1PolySmul N ((-1 : ℂ) ^ b * (n.choose b : ℂ)) (term (n - b) b) d x y p) d x q.1 q.2 = _
        rw [s1PolyProd_finset_sum_right (Finset.range (n + 1)) N hU hUc 1 M W
          (fun b => s1PolySmul N ((-1 : ℂ) ^ b * (n.choose b : ℂ)) (term (n - b) b))
          (fun b hb => fun j => s1JetAna_smul _ (hterm_M b hb j)) d x q hq]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [s1PolyProd_smul_right N hU 1 M _ (hterm_M b hb) d x q hq]
        change ((-1 : ℂ) ^ b * (n.choose b : ℂ)) • s1PolyProd N 1 M W (term (n - b) b) d x q.1 q.2 = _
        have hbn : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        have hMeq : ((n - b : ℕ) : ℤ) * 1 + 1 + (b : ℤ) * 1 = M := by simp only [M]; omega
        rw [← hMeq, hW_left (n - b) b d x q hq]
      have hR : s1PolyProd N 1 1 Q W d x q.1 q.2 =
          ∑ b ∈ Finset.range (n + 1), ((-1 : ℂ) ^ b * (n.choose b : ℂ)) •
            term (n - b) (b + 1) d x q.1 q.2 := by
        rw [← s1PolyProd_order_indep N hU hMge (le_refl 1) hQana hW d x q hq,
          s1PolyProd_congr N hU M 1 ih.2.2 (fun _ _ _ _ => rfl) d x q hq]
        change s1PolyProd N M 1 (fun d x y p => ∑ b ∈ Finset.range (n + 1),
          s1PolySmul N ((-1 : ℂ) ^ b * (n.choose b : ℂ)) (term (n - b) b) d x y p) W d x q.1 q.2 = _
        rw [s1PolyProd_finset_sum_left (Finset.range (n + 1)) N hU hUc M 1
          (fun b => s1PolySmul N ((-1 : ℂ) ^ b * (n.choose b : ℂ)) (term (n - b) b)) W
          (fun b hb => fun j => s1JetAna_smul _ (hterm_M b hb j)) d x q hq]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [s1PolyProd_smul_left N hU M 1 _ (hterm_M b hb) d x q hq]
        change ((-1 : ℂ) ^ b * (n.choose b : ℂ)) • s1PolyProd N M 1 (term (n - b) b) W d x q.1 q.2 = _
        have hbn : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        have hMeq : ((n - b : ℕ) : ℤ) * 1 + 1 + (b : ℤ) * 1 = M := by simp only [M]; omega
        rw [← hMeq, hW_right (n - b) b d x q hq]
      change s1PolyProd N 1 1 W Q d x q.1 q.2 - s1PolyProd N 1 1 Q W d x q.1 q.2 =
        ∑ b ∈ Finset.range (n + 1 + 1), ((-1 : ℂ) ^ b * ((n + 1).choose b : ℂ)) • term (n + 1 - b) b d x q.1 q.2
      rw [hL, hR]
      conv_lhs =>
        arg 1; rw [Finset.sum_range_succ']
      conv_lhs =>
        arg 2; rw [Finset.sum_range_succ]
      conv_rhs =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, mul_one,
        Nat.sub_zero, Nat.sub_self, Nat.succ_sub_succ_eq_sub]
      have hmid : ∑ b ∈ Finset.range n,
          ((-1 : ℂ) ^ (b + 1) * ((n + 1).choose (b + 1) : ℂ)) • term (n - b) (b + 1) d x q.1 q.2 =
          (∑ b ∈ Finset.range n,
            ((-1 : ℂ) ^ (b + 1) * (n.choose (b + 1) : ℂ)) •
              term (n - (b + 1) + 1) (b + 1) d x q.1 q.2) -
          (∑ b ∈ Finset.range n,
            ((-1 : ℂ) ^ b * (n.choose b : ℂ)) • term (n - b) (b + 1) d x q.1 q.2) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hbn : b < n := Finset.mem_range.mp hb
        have hsub : n - (b + 1) + 1 = n - b := by omega
        rw [hsub, ← sub_smul]
        congr 1
        rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
        ring
      rw [hmid, pow_succ]
      have hneg : (-1 : ℂ) ^ n * -1 = -((-1 : ℂ) ^ n) := by ring
      rw [hneg, neg_smul]
      abel

/-- Duhamel formula in `(F_1 ⊗ A_N)[t]`:
`(∂_t exp W) * exp(-W) = ∑_{n=0}^{N-1} ((n + 1)!)⁻¹ (ad W)^n (∂_t W)`. -/
private theorem s1PolyDuhamel (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {W : ℕ → F1JetSym N} (hW : s1PolyAna N 1 U W) (hWid : s1PolyIdeal N U W) :
    s1PolyEqOn N U
      (s1PolyProd N N N (s1PolyDeriv N (s1PolyExp N W)) (s1PolyExp N (s1PolyNeg N W)))
      (fun d x y p => ∑ n ∈ Finset.range N,
        (((n + 1).factorial : ℂ))⁻¹ • (s1PolyAdStep N W)^[n] (s1PolyDeriv N W) d x y p) := by
  have hdW : s1PolyAna N 1 U (s1PolyDeriv N W) := s1PolyDeriv_ana N hW
  have hdWid : s1PolyIdeal N U (s1PolyDeriv N W) := s1PolyDeriv_ideal N hWid
  have hWneg : s1PolyAna N 1 U (s1PolyNeg N W) := fun d => s1JetAna_neg (hW d)
  have hWnegid : s1PolyIdeal N U (s1PolyNeg N W) := fun d x q hq => by
    unfold s1PolyNeg; rw [s1JetCoeff_neg]; simp [f1ZSmul, hWid d x q hq]
  let T : ℕ → ℕ → ℕ → F1JetSym N := fun a b =>
    s1PolyProd N ((a : ℤ) * 1 + 1) ((b : ℤ) * 1)
      (s1PolyProd N ((a : ℤ) * 1) 1 (s1PolyPow N 1 W a) (s1PolyDeriv N W)) (s1PolyPow N 1 W b)
  have hT_ana : ∀ a b : ℕ, s1PolyAna N ((a : ℤ) * 1 + 1 + (b : ℤ) * 1) U (T a b) := fun a b =>
    s1PolyProd_ana N hU hUc
      (s1PolyProd_ana N hU hUc (s1PolyPow_ana_ideal N 1 hU hUc hW hWid a).1 hdW)
      (s1PolyPow_ana_ideal N 1 hU hUc hW hWid b).1
  have hT_zero_hi : ∀ a b : ℕ, N ≤ a + b → s1PolyEqOn N U (T a b) (fun _ _ _ _ => 0) := by
    intro a b hab d
    rw [s1JetEqOn_iff_coeff]
    intro r hr x q hq
    have hz0 : f1JetCoeff N r (fun _ _ _ => 0) x q.1 q.2 = 0 := by unfold f1JetCoeff; simp
    rw [hz0]
    change f1JetCoeff N r (fun x' y' p' => ∑ j ∈ Finset.range (d + 1),
      f1JetProd N ((a : ℤ) * 1 + 1) ((b : ℤ) * 1)
        (s1PolyProd N ((a : ℤ) * 1) 1 (s1PolyPow N 1 W a) (s1PolyDeriv N W) j)
        (s1PolyPow N 1 W b (d - j)) x' y' p') x q.1 q.2 = 0
    have hc : f1JetCoeff N r (fun x' y' p' => ∑ j ∈ Finset.range (d + 1),
        f1JetProd N ((a : ℤ) * 1 + 1) ((b : ℤ) * 1)
          (s1PolyProd N ((a : ℤ) * 1) 1 (s1PolyPow N 1 W a) (s1PolyDeriv N W) j)
          (s1PolyPow N 1 W b (d - j)) x' y' p') x q.1 q.2 =
        ∑ j ∈ Finset.range (d + 1), f1JetCoeff N r
          (f1JetProd N ((a : ℤ) * 1 + 1) ((b : ℤ) * 1)
            (s1PolyProd N ((a : ℤ) * 1) 1 (s1PolyPow N 1 W a) (s1PolyDeriv N W) j)
            (s1PolyPow N 1 W b (d - j))) x q.1 q.2 := by
      unfold f1JetCoeff; rw [map_sum, Polynomial.finsetSum_coeff]
    rw [hc]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [s1JetCoeff_prod N r hr]
    refine Finset.sum_eq_zero fun u hu => ?_
    by_cases hbu : r - u < b
    · have hz := (s1PolyPow_ana_ideal N 1 hU hUc hW hWid b).2 (d - j) (r - u) hbu (by omega)
      rw [s1ZProd_congr hU ((a : ℤ) * 1 + 1) ((b : ℤ) * 1) (fun _ _ _ => rfl) hz x q hq]
      have h0 := s1ZProd_smul_right ((a : ℤ) * 1 + 1) ((b : ℤ) * 1) hU 0
        (P := f1JetCoeff N u (s1PolyProd N ((a : ℤ) * 1) 1 (s1PolyPow N 1 W a) (s1PolyDeriv N W) j)) (Q := f1ZZero)
        (fun i => ((s1ZIsAnalytic_zero hU hUc ((b : ℤ) * 1)).2.2.2.1 i).1) x q hq
      have hsm : f1ZSmul 0 f1ZZero = f1ZZero := by ext p1 p2 p3; simp [f1ZSmul, f1ZZero]
      rw [hsm] at h0; simpa [f1ZSmul] using h0
    · have hur : u ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      have hua : u < a + 1 := by omega
      have hz : f1ZEqOn U (f1JetCoeff N u
          (s1PolyProd N ((a : ℤ) * 1) 1 (s1PolyPow N 1 W a) (s1PolyDeriv N W) j)) f1ZZero := by
        intro x' z hz'
        have hc2 : f1JetCoeff N u (s1PolyProd N ((a : ℤ) * 1) 1 (s1PolyPow N 1 W a) (s1PolyDeriv N W) j)
            x' z.1 z.2 = ∑ l ∈ Finset.range (j + 1),
              f1JetCoeff N u (f1JetProd N ((a : ℤ) * 1) 1 (s1PolyPow N 1 W a l)
                (s1PolyDeriv N W (j - l))) x' z.1 z.2 := by
          unfold s1PolyProd f1JetCoeff; rw [map_sum, Polynomial.finsetSum_coeff]
        rw [hc2]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [s1JetCoeff_prod N u (by have := Finset.mem_range.mp hu; omega)]
        refine Finset.sum_eq_zero fun v hv => ?_
        by_cases hva : v < a
        · have hz1 := (s1PolyPow_ana_ideal N 1 hU hUc hW hWid a).2 l v hva
            (by have := Finset.mem_range.mp hu; have := Finset.mem_range.mp hv; omega)
          rw [s1ZProd_congr hU ((a : ℤ) * 1) 1 hz1 (fun _ _ _ => rfl) x' z hz']
          have h0 := s1ZProd_smul_left ((a : ℤ) * 1) 1 hU 0 (P := f1ZZero)
            (Q := f1JetCoeff N (u - v) (s1PolyDeriv N W (j - l)))
            (fun i => ((s1ZIsAnalytic_zero hU hUc ((a : ℤ) * 1)).2.2.2.1 i).1) x' z hz'
          have hsm : f1ZSmul 0 f1ZZero = f1ZZero := by ext p1 p2 p3; simp [f1ZSmul, f1ZZero]
          rw [hsm] at h0; simpa [f1ZSmul] using h0
        · have huv0 : u - v = 0 := by omega
          rw [huv0]
          have hz2 : f1ZEqOn U (f1JetCoeff N 0 (s1PolyDeriv N W (j - l))) f1ZZero :=
            fun p1 p2 hp2 => hdWid (j - l) p1 p2 hp2
          rw [s1ZProd_congr hU ((a : ℤ) * 1) 1 (fun _ _ _ => rfl) hz2 x' z hz']
          have h0 := s1ZProd_smul_right ((a : ℤ) * 1) 1 hU 0
            (P := f1JetCoeff N v (s1PolyPow N 1 W a l)) (Q := f1ZZero)
            (fun i => ((s1ZIsAnalytic_zero hU hUc 1).2.2.2.1 i).1) x' z hz'
          have hsm : f1ZSmul 0 f1ZZero = f1ZZero := by ext p1 p2 p3; simp [f1ZSmul, f1ZZero]
          rw [hsm] at h0; simpa [f1ZSmul] using h0
      rw [s1ZProd_congr hU ((a : ℤ) * 1 + 1) ((b : ℤ) * 1) hz (fun _ _ _ => rfl) x q hq]
      have h0 := s1ZProd_smul_left ((a : ℤ) * 1 + 1) ((b : ℤ) * 1) hU 0 (P := f1ZZero)
        (Q := f1JetCoeff N (r - u) (s1PolyPow N 1 W b (d - j)))
        (fun i => ((s1ZIsAnalytic_zero hU hUc ((a : ℤ) * 1 + 1)).2.2.2.1 i).1) x q hq
      have hsm : f1ZSmul 0 f1ZZero = f1ZZero := by ext p1 p2 p3; simp [f1ZSmul, f1ZZero]
      rw [hsm] at h0; simpa [f1ZSmul] using h0
  intro d x q hq
  -- Expand ∂_t (exp W) = ∑_{k=1}^N (k!)⁻¹ ∑_{a=0}^{k-1} T a (k - 1 - a)
  have hdExp : s1PolyEqOn N U (s1PolyDeriv N (s1PolyExp N W))
      (fun d' x' y' p' => ∑ k ∈ Finset.range N, (((k + 1).factorial : ℂ))⁻¹ •
        ∑ a ∈ Finset.range (k + 1), T a (k - a) d' x' y' p') := by
    intro d' x' z hz
    unfold s1PolyExp
    rw [s1PolyDeriv_finset_sum]
    dsimp only
    rw [Finset.sum_range_succ']
    have h0 : s1PolyDeriv N (fun d'' x'' y'' p'' =>
        ((Nat.factorial 0 : ℂ))⁻¹ • s1PolyPow N 1 W 0 d'' x'' y'' p'') d' x' z.1 z.2 = 0 := by
      unfold s1PolyDeriv s1PolyPow f1JetSmul; simp
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    change s1PolyDeriv N (s1PolySmul N ((((k + 1).factorial : ℂ))⁻¹)
      (s1PolyPow N 1 W (k + 1))) d' x' z.1 z.2 = _
    rw [s1PolyDeriv_smul]
    unfold s1PolySmul f1JetSmul
    congr 1
    rw [s1PolyDeriv_pow N hU hUc hW hWid (k + 1) d' x' z hz]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Nat.add_sub_cancel]; rfl
  rw [s1PolyProd_congr N hU N N hdExp (fun _ _ _ _ => rfl) d x q hq]
  have hana_k : ∀ k ∈ Finset.range N, s1PolyAna N N U (fun d' x' y' p' =>
      (((k + 1).factorial : ℂ))⁻¹ • ∑ a ∈ Finset.range (k + 1), T a (k - a) d' x' y' p') := by
    intro k hk d'
    have hkN : k < N := Finset.mem_range.mp hk
    refine s1JetAna_smul _ (s1JetAna_finset_sum (Finset.range (k + 1)) N N hU hUc _ fun a ha => ?_)
    have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hord : (a : ℤ) * 1 + 1 + ((k - a : ℕ) : ℤ) * 1 ≤ N := by omega
    exact s1JetAna_of_le hord (hT_ana a (k - a) d')
  rw [s1PolyProd_finset_sum_left (Finset.range N) N hU hUc N N _ (s1PolyExp N (s1PolyNeg N W)) hana_k d x q hq]
  have hstep_k : ∀ k ∈ Finset.range N,
      s1PolyProd N N N (fun d' x' y' p' => (((k + 1).factorial : ℂ))⁻¹ •
          ∑ a ∈ Finset.range (k + 1), T a (k - a) d' x' y' p')
        (s1PolyExp N (s1PolyNeg N W)) d x q.1 q.2 =
      ∑ a ∈ Finset.range (k + 1), ∑ c ∈ Finset.range (N + 1),
        ((((k + 1).factorial : ℂ))⁻¹ * ((-1 : ℂ) ^ c * ((c.factorial : ℂ))⁻¹)) •
          T a (k - a + c) d x q.1 q.2 := by
    intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    have hana_sum : s1PolyAna N N U (fun d' x' y' p' => ∑ a ∈ Finset.range (k + 1), T a (k - a) d' x' y' p') :=
      fun d' => s1JetAna_finset_sum (Finset.range (k + 1)) N N hU hUc _ fun a ha =>
        s1JetAna_of_le (by have := Finset.mem_range.mp ha; omega) (hT_ana a (k - a) d')
    rw [show (fun d' x' y' p' => (((k + 1).factorial : ℂ))⁻¹ •
        ∑ a ∈ Finset.range (k + 1), T a (k - a) d' x' y' p') =
        s1PolySmul N ((((k + 1).factorial : ℂ))⁻¹)
          (fun d' x' y' p' => ∑ a ∈ Finset.range (k + 1), T a (k - a) d' x' y' p') from rfl]
    rw [s1PolyProd_smul_left N hU N N _ hana_sum d x q hq]
    change ((((k + 1).factorial : ℂ))⁻¹) • s1PolyProd N N N
      (fun d' x' y' p' => ∑ a ∈ Finset.range (k + 1), T a (k - a) d' x' y' p')
      (s1PolyExp N (s1PolyNeg N W)) d x q.1 q.2 = _
    rw [s1PolyProd_finset_sum_left (Finset.range (k + 1)) N hU hUc N N (fun a => T a (k - a)) _
      (fun a ha => s1PolyAna_of_le (by have := Finset.mem_range.mp ha; omega) (hT_ana a (k - a))) d x q hq,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    change (((k + 1).factorial : ℂ))⁻¹ • s1PolyProd N N N (T a (k - a))
      (fun d' x' y' p' => ∑ c ∈ Finset.range (N + 1),
        s1PolySmul N (((c.factorial : ℂ))⁻¹) (s1PolyPow N 1 (s1PolyNeg N W) c) d' x' y' p') d x q.1 q.2 = _
    rw [s1PolyProd_finset_sum_right (Finset.range (N + 1)) N hU hUc N N (T a (k - a))
      (fun c => s1PolySmul N (((c.factorial : ℂ))⁻¹) (s1PolyPow N 1 (s1PolyNeg N W) c))
      (fun c hc => fun j => s1JetAna_smul _ (s1JetAna_of_le (by have := Finset.mem_range.mp hc; omega)
        ((s1PolyPow_ana_ideal N 1 hU hUc hWneg hWnegid c).1 j))) d x q hq,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hcN : (c : ℤ) * 1 ≤ N := by have := Finset.mem_range.mp hc; omega
    have hpc := s1PolyAna_of_le hcN (s1PolyPow_ana_ideal N 1 hU hUc hWneg hWnegid c).1
    rw [s1PolyProd_smul_right N hU N N _ hpc d x q hq]
    change ((((k + 1).factorial : ℂ))⁻¹) • ((((c.factorial : ℂ))⁻¹) •
      s1PolyProd N N N (T a (k - a)) (s1PolyPow N 1 (s1PolyNeg N W) c) d x q.1 q.2) = _
    rw [s1PolyProd_congr N hU N N (fun _ _ _ _ => rfl) (s1PolyPow_neg N hU hUc hW hWid c) d x q hq,
      s1PolyProd_smul_right N hU N N _
        (s1PolyAna_of_le hcN (s1PolyPow_ana_ideal N 1 hU hUc hW hWid c).1) d x q hq]
    change ((((k + 1).factorial : ℂ))⁻¹) • ((((c.factorial : ℂ))⁻¹) • (((-1 : ℂ) ^ c) •
      s1PolyProd N N N (T a (k - a)) (s1PolyPow N 1 W c) d x q.1 q.2)) = _
    have hTa_ord : (a : ℤ) * 1 + 1 + ((k - a : ℕ) : ℤ) * 1 ≤ N := by omega
    rw [s1PolyProd_order_indep N hU hTa_ord hcN (hT_ana a (k - a))
      (s1PolyPow_ana_ideal N 1 hU hUc hW hWid c).1 d x q hq]
    have hmerge : s1PolyProd N ((a : ℤ) * 1 + 1 + ((k - a : ℕ) : ℤ) * 1) ((c : ℤ) * 1)
        (T a (k - a)) (s1PolyPow N 1 W c) d x q.1 q.2 = T a (k - a + c) d x q.1 q.2 := by
      have hmid := s1PolyProd_ana N hU hUc (s1PolyPow_ana_ideal N 1 hU hUc hW hWid a).1 hdW
      have hpka := (s1PolyPow_ana_ideal N 1 hU hUc hW hWid (k - a)).1
      have hpc' := (s1PolyPow_ana_ideal N 1 hU hUc hW hWid c).1
      rw [s1PolyProd_assoc N hU hUc hmid hpka hpc' d x q hq]
      have hadd := s1PolyPow_add N 1 hU hUc hW hWid (k - a) c
      have heq : ((k - a : ℕ) : ℤ) * 1 + (c : ℤ) * 1 = ((k - a + c : ℕ) : ℤ) * 1 := by push_cast; ring
      rw [s1PolyProd_congr N hU ((a : ℤ) * 1 + 1) (((k - a : ℕ) : ℤ) * 1 + (c : ℤ) * 1)
        (fun _ _ _ _ => rfl) hadd d x q hq, heq]
    rw [hmerge, smul_smul, smul_smul]
    congr 1; ring
  dsimp only
  rw [Finset.sum_congr rfl hstep_k]
  -- Expand RHS using s1PolyAdStep_iter_ana_ideal_binom
  have hRHS : (∑ n ∈ Finset.range N,
      (((n + 1).factorial : ℂ))⁻¹ • (s1PolyAdStep N W)^[n] (s1PolyDeriv N W) d x q.1 q.2) =
      ∑ n ∈ Finset.range N, ∑ u ∈ Finset.range (n + 1),
        ((((n + 1).factorial : ℂ))⁻¹ * ((-1 : ℂ) ^ u * (n.choose u : ℂ))) •
          T (n - u) u d x q.1 q.2 := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [(s1PolyAdStep_iter_ana_ideal_binom N hU hUc hW hWid hdW hdWid n).2.2 d x q hq,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ => by rw [smul_smul]
  rw [hRHS]
  -- Group LHS terms by n = k + c < N (terms with k + c ≥ N vanish by hT_zero_hi!) and u = k - a + c
  have hgroup : ∀ k ∈ Finset.range N, ∀ a ∈ Finset.range (k + 1), ∀ c ∈ Finset.range (N + 1),
      ((((k + 1).factorial : ℂ))⁻¹ * ((-1 : ℂ) ^ c * ((c.factorial : ℂ))⁻¹)) •
        T a (k - a + c) d x q.1 q.2 =
      ∑ n ∈ Finset.range N, ∑ u ∈ Finset.range (n + 1),
        if k + c = n ∧ k - a + c = u then
          ((((k + 1).factorial : ℂ))⁻¹ * ((-1 : ℂ) ^ c * ((c.factorial : ℂ))⁻¹)) •
            T (n - u) u d x q.1 q.2
        else 0 := by
    intro k hk a ha c _
    have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    by_cases hlt : k + c < N
    · rw [Finset.sum_eq_single (k + c)]
      · rw [Finset.sum_eq_single (k - a + c)]
        · have hsub : k + c - (k - a + c) = a := by omega
          simp [hsub]
        · intro u _ hu; rw [ite_eq_right (fun h => absurd h.2.symm hu)]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · intro n _ hn
        exact Finset.sum_eq_zero fun u _ => ite_eq_right fun h => absurd h.1.symm hn
      · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
    · have hge : N ≤ a + (k - a + c) := by omega
      rw [hT_zero_hi a (k - a + c) hge d x q hq, smul_zero]
      symm
      refine Finset.sum_eq_zero fun n hn => Finset.sum_eq_zero fun u _ => ite_eq_right fun h => ?_
      have := Finset.mem_range.mp hn; omega
  rw [Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun a ha =>
    Finset.sum_congr rfl fun c hc => hgroup k hk a ha c hc]
  -- Swap sums so outer is (n, u) and inner is (k, a, c)
  have hswap1 : ∀ (F : ℕ → ℕ → ℕ → ℕ → ℕ → Amplitude.JetAlgebra N),
      (∑ k ∈ Finset.range N, ∑ a ∈ Finset.range (k + 1), ∑ c ∈ Finset.range (N + 1),
        ∑ n ∈ Finset.range N, ∑ u ∈ Finset.range (n + 1), F k a c n u) =
      ∑ n ∈ Finset.range N, ∑ u ∈ Finset.range (n + 1),
        ∑ k ∈ Finset.range N, ∑ a ∈ Finset.range (k + 1), ∑ c ∈ Finset.range (N + 1),
          F k a c n u := by
    intro F
    calc
      _ = ∑ k ∈ Finset.range N, ∑ a ∈ Finset.range (k + 1), ∑ n ∈ Finset.range N,
            ∑ c ∈ Finset.range (N + 1), ∑ u ∈ Finset.range (n + 1), F k a c n u :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k ∈ Finset.range N, ∑ n ∈ Finset.range N, ∑ a ∈ Finset.range (k + 1),
            ∑ c ∈ Finset.range (N + 1), ∑ u ∈ Finset.range (n + 1), F k a c n u :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N, ∑ a ∈ Finset.range (k + 1),
            ∑ c ∈ Finset.range (N + 1), ∑ u ∈ Finset.range (n + 1), F k a c n u := Finset.sum_comm
      _ = ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N, ∑ a ∈ Finset.range (k + 1),
            ∑ u ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (N + 1), F k a c n u :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N, ∑ u ∈ Finset.range (n + 1),
            ∑ a ∈ Finset.range (k + 1), ∑ c ∈ Finset.range (N + 1), F k a c n u :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap1]
  refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun u hu => ?_
  have hnN : n < N := Finset.mem_range.mp hn
  have hun : u ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
  -- For fixed (n, u), k = n - c and a = n - u uniquely, as c runs over 0..u!
  have hinner : (∑ k ∈ Finset.range N, ∑ a ∈ Finset.range (k + 1), ∑ c ∈ Finset.range (N + 1),
      if k + c = n ∧ k - a + c = u then
        ((((k + 1).factorial : ℂ))⁻¹ * ((-1 : ℂ) ^ c * ((c.factorial : ℂ))⁻¹)) •
          T (n - u) u d x q.1 q.2
      else 0) =
      (∑ c ∈ Finset.range (u + 1),
        ((((n - c + 1).factorial : ℂ))⁻¹ * ((-1 : ℂ) ^ c * ((c.factorial : ℂ))⁻¹))) •
        T (n - u) u d x q.1 q.2 := by
    rw [Finset.sum_smul]
    -- Collapse (k, a, c) -> c ∈ range (u + 1)
    have hsw : (∑ k ∈ Finset.range N, ∑ a ∈ Finset.range (k + 1), ∑ c ∈ Finset.range (N + 1),
        if k + c = n ∧ k - a + c = u then
          ((((k + 1).factorial : ℂ))⁻¹ * ((-1 : ℂ) ^ c * ((c.factorial : ℂ))⁻¹)) •
            T (n - u) u d x q.1 q.2
        else 0) =
        ∑ c ∈ Finset.range (N + 1), ∑ k ∈ Finset.range N, ∑ a ∈ Finset.range (k + 1),
          if k + c = n ∧ k - a + c = u then
            ((((k + 1).factorial : ℂ))⁻¹ * ((-1 : ℂ) ^ c * ((c.factorial : ℂ))⁻¹)) •
              T (n - u) u d x q.1 q.2
          else 0 := by
      calc
        _ = ∑ k ∈ Finset.range N, ∑ c ∈ Finset.range (N + 1), ∑ a ∈ Finset.range (k + 1), _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hsw]
    have hcoll_c : ∀ c ∈ Finset.range (N + 1),
        (∑ k ∈ Finset.range N, ∑ a ∈ Finset.range (k + 1),
          if k + c = n ∧ k - a + c = u then
            ((((k + 1).factorial : ℂ))⁻¹ * ((-1 : ℂ) ^ c * ((c.factorial : ℂ))⁻¹)) •
              T (n - u) u d x q.1 q.2
          else 0) =
        if c ≤ u then
          ((((n - c + 1).factorial : ℂ))⁻¹ * ((-1 : ℂ) ^ c * ((c.factorial : ℂ))⁻¹)) •
            T (n - u) u d x q.1 q.2
        else 0 := by
      intro c _
      by_cases hcu : c ≤ u
      · rw [ite_eq_left (hcu), Finset.sum_eq_single (n - c)]
        · rw [Finset.sum_eq_single (n - u)]
          · rw [ite_eq_left (⟨by omega, by omega⟩)]
          · intro a ha hne
            have han : a ≤ n - c := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            rw [ite_eq_right (fun h => absurd (by omega) hne)]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · intro k _ hk
          exact Finset.sum_eq_zero fun a _ => ite_eq_right fun h => absurd (by omega) hk
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [ite_eq_right (fun h => absurd h hcu)]
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun a ha => ite_eq_right fun h => ?_
        have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        omega
    rw [Finset.sum_congr rfl hcoll_c, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext c; simp only [Finset.mem_range, Finset.mem_filter]; omega
  rw [hinner]
  congr 1
  -- Apply s1Alt_choose_sum n u!
  have hfn : (((n + 1).factorial : ℂ)) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n + 1)
  have hsum_eq : ∑ c ∈ Finset.range (u + 1),
      (((n - c + 1).factorial : ℂ))⁻¹ * ((-1 : ℂ) ^ c * ((c.factorial : ℂ))⁻¹) =
      (((n + 1).factorial : ℂ))⁻¹ *
        ∑ c ∈ Finset.range (u + 1), (-1 : ℂ) ^ c * ((n + 1).choose c : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hcu : c ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
    have hcn : c ≤ n + 1 := by omega
    have hsub : n + 1 - c = n - c + 1 := by omega
    have hfc : (c.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero c
    have hfnc : ((n - c + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - c + 1)
    have hch : ((n + 1).choose c : ℂ) * (c.factorial : ℂ) * ((n - c + 1).factorial : ℂ) =
        ((n + 1).factorial : ℂ) := by
      rw [← hsub]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hcn
    field_simp [hfn, hfc, hfnc]
    rw [← hch]; ring
  rw [hsum_eq, s1Alt_choose_sum n u]

private theorem s1PolyAdStep_ideal (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {W P : ℕ → F1JetSym N} (hWid : s1PolyIdeal N U W) :
    s1PolyIdeal N U (s1PolyAdStep N W P) := by
  intro d x q hq
  unfold s1PolyAdStep s1PolyComm
  rw [s1JetCoeff_sub]
  have h1 : f1JetCoeff N 0 (s1PolyProd N 1 1 W P d) x q.1 q.2 = 0 := by
    unfold s1PolyProd f1JetCoeff; rw [map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j _ => ?_
    change f1JetCoeff N 0 (f1JetProd N 1 1 (W j) (P (d - j))) x q.1 q.2 = 0
    rw [s1JetCoeff_prod N 0 (Nat.zero_le N)]; dsimp only; rw [Finset.sum_range_one, Nat.sub_zero]
    have hz : f1ZEqOn U (f1JetCoeff N 0 (W j)) f1ZZero := fun p1 p2 hp2 => hWid j p1 p2 hp2
    rw [s1ZProd_congr hU 1 1 hz (fun _ _ _ => rfl) x q hq]
    have h0 := s1ZProd_smul_left 1 1 hU 0 (P := f1ZZero) (Q := f1JetCoeff N 0 (P (d - j)))
      (fun i => ((s1ZIsAnalytic_zero hU hUc 1).2.2.2.1 i).1) x q hq
    have hsm : f1ZSmul 0 f1ZZero = f1ZZero := by ext p1 p2 p3; simp [f1ZSmul, f1ZZero]
    rw [hsm] at h0; simpa [f1ZSmul] using h0
  have h2 : f1JetCoeff N 0 (s1PolyProd N 1 1 P W d) x q.1 q.2 = 0 := by
    unfold s1PolyProd f1JetCoeff; rw [map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j _ => ?_
    change f1JetCoeff N 0 (f1JetProd N 1 1 (P j) (W (d - j))) x q.1 q.2 = 0
    rw [s1JetCoeff_prod N 0 (Nat.zero_le N)]; dsimp only; rw [Finset.sum_range_one, Nat.sub_zero]
    have hz : f1ZEqOn U (f1JetCoeff N 0 (W (d - j))) f1ZZero := fun p1 p2 hp2 => hWid (d - j) p1 p2 hp2
    rw [s1ZProd_congr hU 1 1 (fun _ _ _ => rfl) hz x q hq]
    have h0 := s1ZProd_smul_right 1 1 hU 0 (P := f1JetCoeff N 0 (P j)) (Q := f1ZZero)
      (fun i => ((s1ZIsAnalytic_zero hU hUc 1).2.2.2.1 i).1) x q hq
    have hsm : f1ZSmul 0 f1ZZero = f1ZZero := by ext p1 p2 p3; simp [f1ZSmul, f1ZZero]
    rw [hsm] at h0; simpa [f1ZSmul] using h0
  simp only [f1ZSub, h1, h2, sub_self]

private theorem s1PolyAdStep_iter_ideal (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {W P : ℕ → F1JetSym N} (hWid : s1PolyIdeal N U W) (hPid : s1PolyIdeal N U P) (n : ℕ) :
    s1PolyIdeal N U ((s1PolyAdStep N W)^[n] P) := by
  induction n with
  | zero => exact hPid
  | succ n _ =>
    intro d x q hq
    rw [Function.iterate_succ_apply']
    exact s1PolyAdStep_ideal N hU hUc hWid d x q hq

/-- In `ε (F_1 ⊗ A_N)[t]`, for `n ≥ 1`, the `ε^r`-coefficient of `(ad W)^n (∂_t W)` depends
only on the `ε^k`-coefficients of `W` with `k < r`. -/
private theorem s1PolyAdStep_iter_coeff_depends_below (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) {W1 W2 P1 P2 : ℕ → F1JetSym N}
    (hW1id : s1PolyIdeal N U W1) (hW2id : s1PolyIdeal N U W2)
    (hP1id : s1PolyIdeal N U P1) (hP2id : s1PolyIdeal N U P2)
    {r : ℕ} (hrN : r ≤ N)
    (hWeq : ∀ d, ∀ k < r, f1ZEqOn U (f1JetCoeff N k (W1 d)) (f1JetCoeff N k (W2 d)))
    (hPeq : ∀ d, ∀ k < r, f1ZEqOn U (f1JetCoeff N k (P1 d)) (f1JetCoeff N k (P2 d)))
    (n : ℕ) (hn : 1 ≤ n) :
    ∀ d, ∀ k ≤ r,
      f1ZEqOn U (f1JetCoeff N k ((s1PolyAdStep N W1)^[n] P1 d))
        (f1JetCoeff N k ((s1PolyAdStep N W2)^[n] P2 d)) := by
  have hcomm_eq : ∀ (A1 A2 B1 B2 : ℕ → F1JetSym N),
      s1PolyIdeal N U A1 → s1PolyIdeal N U A2 → s1PolyIdeal N U B1 → s1PolyIdeal N U B2 →
      (∀ d, ∀ j < r, f1ZEqOn U (f1JetCoeff N j (A1 d)) (f1JetCoeff N j (A2 d))) →
      (∀ d, ∀ j < r, f1ZEqOn U (f1JetCoeff N j (B1 d)) (f1JetCoeff N j (B2 d))) →
      ∀ d, ∀ k ≤ r, f1ZEqOn U (f1JetCoeff N k (s1PolyAdStep N A1 B1 d))
        (f1JetCoeff N k (s1PolyAdStep N A2 B2 d)) := by
    intro A1 A2 B1 B2 hA1id hA2id hB1id hB2id hAeq hBeq d k hkr x q hq
    have hprod_eq : ∀ (X1 X2 Y1 Y2 : ℕ → F1JetSym N),
        s1PolyIdeal N U X1 → s1PolyIdeal N U X2 → s1PolyIdeal N U Y1 → s1PolyIdeal N U Y2 →
        (∀ d', ∀ j < r, f1ZEqOn U (f1JetCoeff N j (X1 d')) (f1JetCoeff N j (X2 d'))) →
        (∀ d', ∀ j < r, f1ZEqOn U (f1JetCoeff N j (Y1 d')) (f1JetCoeff N j (Y2 d'))) →
        f1JetCoeff N k (s1PolyProd N 1 1 X1 Y1 d) x q.1 q.2 =
        f1JetCoeff N k (s1PolyProd N 1 1 X2 Y2 d) x q.1 q.2 := by
      intro X1 X2 Y1 Y2 hX1id hX2id hY1id hY2id hXeq hYeq
      unfold s1PolyProd
      have hc : ∀ (X Y : ℕ → F1JetSym N),
          f1JetCoeff N k (fun x' y' p' => ∑ j ∈ Finset.range (d + 1),
            f1JetProd N 1 1 (X j) (Y (d - j)) x' y' p') x q.1 q.2 =
          ∑ j ∈ Finset.range (d + 1), ∑ a ∈ Finset.range (k + 1),
            f1ZProd 1 1 (f1JetCoeff N a (X j)) (f1JetCoeff N (k - a) (Y (d - j))) x q.1 q.2 := by
        intro X Y; unfold f1JetCoeff; rw [map_sum, Polynomial.finsetSum_coeff]
        refine Finset.sum_congr rfl fun j _ => by
          change f1JetCoeff N k (f1JetProd N 1 1 (X j) (Y (d - j))) x q.1 q.2 = _
          rw [s1JetCoeff_prod N k (by omega)]; rfl
      rw [hc, hc]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a ha => ?_
      have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      by_cases ha0 : a = 0
      · subst ha0
        have hz1 : f1ZEqOn U (f1JetCoeff N 0 (X1 j)) f1ZZero := fun p1 p2 hp2 => hX1id j p1 p2 hp2
        have hz2 : f1ZEqOn U (f1JetCoeff N 0 (X2 j)) f1ZZero := fun p1 p2 hp2 => hX2id j p1 p2 hp2
        rw [s1ZProd_congr hU 1 1 hz1 (fun _ _ _ => rfl) x q hq,
          s1ZProd_congr hU 1 1 hz2 (fun _ _ _ => rfl) x q hq]
        have h0L := s1ZProd_smul_left 1 1 hU 0 (P := f1ZZero) (Q := f1JetCoeff N (k - 0) (Y1 (d - j)))
          (fun i => ((s1ZIsAnalytic_zero hU hUc 1).2.2.2.1 i).1) x q hq
        have h0R := s1ZProd_smul_left 1 1 hU 0 (P := f1ZZero) (Q := f1JetCoeff N (k - 0) (Y2 (d - j)))
          (fun i => ((s1ZIsAnalytic_zero hU hUc 1).2.2.2.1 i).1) x q hq
        have hsm : f1ZSmul 0 f1ZZero = f1ZZero := by ext p1 p2 p3; simp [f1ZSmul, f1ZZero]
        rw [hsm] at h0L h0R; simp only [f1ZSmul, zero_mul] at h0L h0R; rw [h0L, h0R]
      · by_cases hka0 : k - a = 0
        · rw [hka0]
          have hz1 : f1ZEqOn U (f1JetCoeff N 0 (Y1 (d - j))) f1ZZero :=
            fun p1 p2 hp2 => hY1id (d - j) p1 p2 hp2
          have hz2 : f1ZEqOn U (f1JetCoeff N 0 (Y2 (d - j))) f1ZZero :=
            fun p1 p2 hp2 => hY2id (d - j) p1 p2 hp2
          rw [s1ZProd_congr hU 1 1 (fun _ _ _ => rfl) hz1 x q hq,
            s1ZProd_congr hU 1 1 (fun _ _ _ => rfl) hz2 x q hq]
          have h0L := s1ZProd_smul_right 1 1 hU 0 (P := f1JetCoeff N a (X1 j)) (Q := f1ZZero)
            (fun i => ((s1ZIsAnalytic_zero hU hUc 1).2.2.2.1 i).1) x q hq
          have h0R := s1ZProd_smul_right 1 1 hU 0 (P := f1JetCoeff N a (X2 j)) (Q := f1ZZero)
            (fun i => ((s1ZIsAnalytic_zero hU hUc 1).2.2.2.1 i).1) x q hq
          have hsm : f1ZSmul 0 f1ZZero = f1ZZero := by ext p1 p2 p3; simp [f1ZSmul, f1ZZero]
          rw [hsm] at h0L h0R; simp only [f1ZSmul, zero_mul] at h0L h0R; rw [h0L, h0R]
        · exact s1ZProd_congr hU 1 1 (hXeq j a (by omega)) (hYeq (d - j) (k - a) (by omega)) x q hq
    unfold s1PolyAdStep s1PolyComm
    rw [s1JetCoeff_sub, s1JetCoeff_sub]
    simp only [f1ZSub]
    rw [hprod_eq A1 A2 B1 B2 hA1id hA2id hB1id hB2id hAeq hBeq,
      hprod_eq B1 B2 A1 A2 hB1id hB2id hA1id hA2id hBeq hAeq]
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      intro d k hkr
      rw [Function.iterate_one, Function.iterate_one]
      exact hcomm_eq W1 W2 P1 P2 hW1id hW2id hP1id hP2id hWeq hPeq d k hkr
    | succ m' =>
      have him := ih (by omega)
      have hB1id : s1PolyIdeal N U ((s1PolyAdStep N W1)^[m' + 1] P1) :=
        s1PolyAdStep_iter_ideal N hU hUc hW1id hP1id (m' + 1)
      have hB2id : s1PolyIdeal N U ((s1PolyAdStep N W2)^[m' + 1] P2) :=
        s1PolyAdStep_iter_ideal N hU hUc hW2id hP2id (m' + 1)
      intro d k hkr
      rw [Function.iterate_succ_apply' (s1PolyAdStep N W1) (m' + 1) P1,
          Function.iterate_succ_apply' (s1PolyAdStep N W2) (m' + 1) P2]
      exact hcomm_eq W1 W2 ((s1PolyAdStep N W1)^[m' + 1] P1) ((s1PolyAdStep N W2)^[m' + 1] P2)
        hW1id hW2id hB1id hB2id hWeq (fun d' j hj => him d' j (by omega)) d k hkr


private theorem s1PolyAdStep_iter_degLe (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    (hUc : f1IsConic U) {DW DP : ℕ} {W P : ℕ → F1JetSym N}
    (hDW : s1PolyDegLe N U DW W) (hDP : s1PolyDegLe N U DP P) (n : ℕ) :
    s1PolyDegLe N U (n * DW + DP) ((s1PolyAdStep N W)^[n] P) := by
  induction n with
  | zero => simpa using hDP
  | succ n ih =>
    intro d hd x q hq
    rw [Function.iterate_succ_apply']
    change s1PolyProd N 1 1 W ((s1PolyAdStep N W)^[n] P) d x q.1 q.2 -
      s1PolyProd N 1 1 ((s1PolyAdStep N W)^[n] P) W d x q.1 q.2 = 0
    have h1 := s1PolyProd_degLe N hU hUc 1 1 hDW ih d (by ring_nf at hd ⊢; omega) x q hq
    have h2 := s1PolyProd_degLe N hU hUc 1 1 ih hDW d (by ring_nf at hd ⊢; omega) x q hq
    rw [h1, h2, sub_self]

private theorem s1BchPathRec_props (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {X Y : F1JetSym N} (hX : s1JetAna N 1 U X) (hXid : f1JetInIdeal N U X)
    (hY : s1JetAna N 1 U Y) (hYid : f1JetInIdeal N U Y) :
    ∀ r ≤ N,
      let W := s1BchPathRec N X Y r
      s1PolyAna N 1 U W ∧
      s1PolyIdeal N U W ∧
      (∃ D : ℕ, s1PolyDegLe N U D W) ∧
      (∀ k ≤ r, f1ZEqOn U (f1JetCoeff N k (W 0)) (f1JetCoeff N k Y)) ∧
      (∀ d, ∀ k ≤ r,
        f1ZEqOn U
          (f1JetCoeff N k (fun x y p => ∑ n ∈ Finset.range N,
            (((n + 1).factorial : ℂ))⁻¹ • (s1PolyAdStep N W)^[n] (s1PolyDeriv N W) d x y p))
          (f1JetCoeff N k (s1PolyConst N X d))) := by
  intro r hrN
  induction r with
  | zero =>
    refine ⟨fun _ => s1JetAna_zero N 1 hU hUc, fun _ _ _ _ => by unfold s1BchPathRec f1JetCoeff; simp,
      ⟨0, fun _ _ _ _ _ => rfl⟩, ?_, ?_⟩
    · intro k hk x q hq
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      have h0 : f1JetCoeff N 0 (s1BchPathRec N X Y 0 0) x q.1 q.2 = 0 := by
        unfold s1BchPathRec f1JetCoeff; simp
      rw [h0, hYid x q hq]
    · intro d k hk x q hq
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      have hL : f1JetCoeff N 0 (fun x' y' p' => ∑ n ∈ Finset.range N,
          (((n + 1).factorial : ℂ))⁻¹ •
            (s1PolyAdStep N (s1BchPathRec N X Y 0))^[n] (s1PolyDeriv N (s1BchPathRec N X Y 0)) d x' y' p') x q.1 q.2 = 0 := by
        unfold f1JetCoeff
        rw [map_sum, Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun n _ => ?_
        rw [map_smul, Polynomial.coeff_smul, smul_eq_mul]
        have h0 : f1JetCoeff N 0 ((s1PolyAdStep N (s1BchPathRec N X Y 0))^[n]
            (s1PolyDeriv N (s1BchPathRec N X Y 0)) d) x q.1 q.2 = 0 :=
          s1PolyAdStep_iter_ideal N hU hUc
            (fun _ _ _ _ => by unfold s1BchPathRec f1JetCoeff; simp)
            (s1PolyDeriv_ideal N (fun _ _ _ _ => by unfold s1BchPathRec f1JetCoeff; simp)) n d x q hq
        change (((n + 1).factorial : ℂ))⁻¹ *
          f1JetCoeff N 0 ((s1PolyAdStep N (s1BchPathRec N X Y 0))^[n]
            (s1PolyDeriv N (s1BchPathRec N X Y 0)) d) x q.1 q.2 = 0
        rw [h0, mul_zero]
      have hR : f1JetCoeff N 0 (s1PolyConst N X d) x q.1 q.2 = 0 := by
        unfold s1PolyConst; split_ifs
        · exact hXid x q hq
        · unfold f1JetCoeff; simp
      rw [hL, hR]
  | succ r ih =>
    obtain ⟨hWprev_ana, hWprev_id, ⟨Dprev, hWprev_deg⟩, hWprev_zero, hWprev_duh⟩ := ih (by omega)
    let Wprev := s1BchPathRec N X Y r
    let dWprev := s1PolyDeriv N Wprev
    let corr : ℕ → F1JetSym N := fun d x y p =>
      ∑ n ∈ Finset.range N,
        if n = 0 then 0
        else (((n + 1).factorial : ℂ))⁻¹ • (s1PolyAdStep N Wprev)^[n] dWprev d x y p
    let rhs_r : ℕ → F1ZSym := fun d =>
      f1ZSub (if d = 0 then f1JetCoeff N (r + 1) X else f1ZZero) (f1JetCoeff N (r + 1) (corr d))
    let W_r : ℕ → F1ZSym := fun d =>
      match d with
      | 0 => f1JetCoeff N (r + 1) Y
      | d' + 1 => f1ZSmul (((d' + 1 : ℕ) : ℂ))⁻¹ (rhs_r d')
    let Wnext := s1BchPathRec N X Y (r + 1)
    have hdWprev_ana : s1PolyAna N 1 U dWprev := s1PolyDeriv_ana N hWprev_ana
    have hdWprev_id : s1PolyIdeal N U dWprev := s1PolyDeriv_ideal N hWprev_id
    have hdWprev_deg : s1PolyDegLe N U Dprev dWprev := s1PolyDeriv_degLe N hWprev_deg
    have hcorr_ana : s1PolyAna N 1 U corr := fun d =>
      s1JetAna_finset_sum (Finset.range N) N 1 hU hUc _ fun n _ => by
        by_cases hn0 : n = 0
        · have hEq : (fun x y p => if n = 0 then (0 : Amplitude.JetAlgebra N) else
              (((n + 1).factorial : ℂ))⁻¹ • (s1PolyAdStep N Wprev)^[n] dWprev d x y p) =
              fun _ _ _ => 0 := by ext x y p; exact ite_eq_left hn0
          rw [hEq]; exact s1JetAna_zero N 1 hU hUc
        · have hEq : (fun x y p => if n = 0 then (0 : Amplitude.JetAlgebra N) else
              (((n + 1).factorial : ℂ))⁻¹ • (s1PolyAdStep N Wprev)^[n] dWprev d x y p) =
              f1JetSmul N (((n + 1).factorial : ℂ))⁻¹ ((s1PolyAdStep N Wprev)^[n] dWprev d) := by
            ext x y p; exact ite_eq_right hn0
          rw [hEq]
          exact s1JetAna_smul _ ((s1PolyAdStep_iter_ana_ideal_binom N hU hUc hWprev_ana hWprev_id
            hdWprev_ana hdWprev_id n).1 d)
    have hcorr_deg : s1PolyDegLe N U (N * Dprev + Dprev) corr := by
      intro d hd x q hq
      unfold corr
      refine Finset.sum_eq_zero fun n hn => ?_
      have hnN : n < N := Finset.mem_range.mp hn
      by_cases hn0 : n = 0
      · rw [ite_eq_left (hn0)]
      · rw [ite_eq_right (fun h => absurd h hn0)]
        have hnd : n * Dprev + Dprev < d := lt_of_le_of_lt
          (Nat.add_le_add_right (Nat.mul_le_mul_right Dprev hnN.le) Dprev) hd
        rw [s1PolyAdStep_iter_degLe N hU hUc hWprev_deg hdWprev_deg n d hnd x q hq, smul_zero]
    have hW_r_ana : ∀ d, f1ZIsAnalytic 1 U (W_r d) := by
      intro d
      cases d with
      | zero => exact hY (r + 1) hrN
      | succ d' =>
        refine s1ZIsAnalytic_smul _ (s1ZIsAnalytic_sub ?_ (hcorr_ana d' (r + 1) hrN))
        split_ifs
        · exact hX (r + 1) hrN
        · exact s1ZIsAnalytic_zero hU hUc 1
    have hWnext_coeff : ∀ d, ∀ k ≤ N, f1JetCoeff N k (Wnext d) =
        if k = r + 1 then W_r d else f1JetCoeff N k (Wprev d) := fun d k hk =>
      s1JetCoeff_ofCoeffs N k hk _
    have hWnext_ana : s1PolyAna N 1 U Wnext := by
      intro d k hk
      rw [hWnext_coeff d k hk]
      split_ifs
      · exact hW_r_ana d
      · exact hWprev_ana d k hk
    have hWnext_id : s1PolyIdeal N U Wnext := by
      intro d x q hq
      rw [hWnext_coeff d 0 (Nat.zero_le N), ite_eq_right (fun h => Nat.succ_ne_zero r h.symm)]
      exact hWprev_id d x q hq
    have hWnext_deg : s1PolyDegLe N U (N * Dprev + Dprev + 1) Wnext := by
      intro d hd
      rw [s1JetEqOn_iff_coeff]
      intro k hk x q hq
      have hz0 : f1JetCoeff N k (fun _ _ _ => 0) x q.1 q.2 = 0 := by unfold f1JetCoeff; simp
      rw [hz0, hWnext_coeff d k hk]
      by_cases hkr : k = r + 1
      · rw [ite_eq_left (hkr)]
        cases d with
        | zero => omega
        | succ d' =>
          have hd'gt : N * Dprev + Dprev < d' := by omega
          have hcor0 : f1JetCoeff N (r + 1) (corr d') x q.1 q.2 = 0 := by
            have h := (s1JetEqOn_iff_coeff N).mp (hcorr_deg d' hd'gt) (r + 1) hrN x q hq
            have hz' : f1JetCoeff N (r + 1) (fun _ _ _ => 0) x q.1 q.2 = 0 := by unfold f1JetCoeff; simp
            rwa [hz'] at h
          have hd'ne : d' ≠ 0 := by omega
          change (((d' + 1 : ℕ) : ℂ))⁻¹ *
            ((if d' = 0 then f1JetCoeff N (r + 1) X else f1ZZero) x q.1 q.2 -
              f1JetCoeff N (r + 1) (corr d') x q.1 q.2) = 0
          rw [ite_eq_right (fun h => absurd h hd'ne), hcor0]
          simp [f1ZZero]
      · rw [ite_eq_right (fun h => absurd h hkr)]
        have h := (s1JetEqOn_iff_coeff N).mp (hWprev_deg d (by omega)) k hk x q hq
        have hz' : f1JetCoeff N k (fun _ _ _ => 0) x q.1 q.2 = 0 := by unfold f1JetCoeff; simp
        rwa [hz'] at h
    have hWnext_zero : ∀ k ≤ r + 1, f1ZEqOn U (f1JetCoeff N k (Wnext 0)) (f1JetCoeff N k Y) := by
      intro k hk x q hq
      rw [hWnext_coeff 0 k (by omega)]
      by_cases hkr : k = r + 1
      · subst hkr; simp [W_r]
      · rw [ite_eq_right (fun h => absurd h hkr)]
        exact hWprev_zero k (by omega) x q hq
    -- Agreement of Wnext and Wprev on all ε^k with k < r + 1 (and same for derivatives!)
    have hWeq_below : ∀ d, ∀ k < r + 1,
        f1ZEqOn U (f1JetCoeff N k (Wnext d)) (f1JetCoeff N k (Wprev d)) := by
      intro d k hk x q _
      rw [hWnext_coeff d k (by omega), ite_eq_right (fun h => by omega)]
    have hdWeq_below : ∀ d, ∀ k < r + 1,
        f1ZEqOn U (f1JetCoeff N k (s1PolyDeriv N Wnext d)) (f1JetCoeff N k (dWprev d)) := by
      intro d k hk x q hq
      unfold dWprev
      unfold s1PolyDeriv
      rw [s1JetCoeff_smul, s1JetCoeff_smul]
      simp only [f1ZSmul, hWeq_below (d + 1) k hk x q hq]
    have hWnext_duh : ∀ d, ∀ k ≤ r + 1,
        f1ZEqOn U
          (f1JetCoeff N k (fun x y p => ∑ n ∈ Finset.range N,
            (((n + 1).factorial : ℂ))⁻¹ • (s1PolyAdStep N Wnext)^[n] (s1PolyDeriv N Wnext) d x y p))
          (f1JetCoeff N k (s1PolyConst N X d)) := by
      intro d k hkr x q hq
      have hNpos : 0 < N := by omega
      have hsum_coeff : ∀ (W : ℕ → F1JetSym N),
          f1JetCoeff N k (fun x' y' p' => ∑ n ∈ Finset.range N,
            (((n + 1).factorial : ℂ))⁻¹ • (s1PolyAdStep N W)^[n] (s1PolyDeriv N W) d x' y' p') x q.1 q.2 =
          f1JetCoeff N k (s1PolyDeriv N W d) x q.1 q.2 +
          ∑ n ∈ Finset.range N,
            if n = 0 then 0
            else (((n + 1).factorial : ℂ))⁻¹ *
              f1JetCoeff N k ((s1PolyAdStep N W)^[n] (s1PolyDeriv N W) d) x q.1 q.2 := by
        intro W
        unfold f1JetCoeff
        rw [map_sum, Polynomial.finsetSum_coeff]
        have hsplit : (∑ n ∈ Finset.range N,
            (coefficientPolynomial N ((((n + 1).factorial : ℂ))⁻¹ •
              (s1PolyAdStep N W)^[n] (s1PolyDeriv N W) d x q.1 q.2)).coeff k) =
            (coefficientPolynomial N ((((0 + 1).factorial : ℂ))⁻¹ •
              (s1PolyAdStep N W)^[0] (s1PolyDeriv N W) d x q.1 q.2)).coeff k +
            ∑ n ∈ Finset.range N,
              if n = 0 then 0
              else (coefficientPolynomial N ((((n + 1).factorial : ℂ))⁻¹ •
                (s1PolyAdStep N W)^[n] (s1PolyDeriv N W) d x q.1 q.2)).coeff k := by
          have h0in : (0 : ℕ) ∈ Finset.range N := Finset.mem_range.mpr hNpos
          rw [← Finset.add_sum_erase _ _ h0in]
          congr 1
          rw [← Finset.sum_erase_add _ _ h0in]
          simp only [ite_true, add_zero]
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn0 : n ≠ 0 := (Finset.mem_erase.mp hn).1
          rw [ite_eq_right (fun h => absurd h hn0)]
        rw [hsplit]
        congr 1
        · simp
        · refine Finset.sum_congr rfl fun n _ => ?_
          by_cases hn0 : n = 0
          · rw [ite_eq_left (hn0), ite_eq_left (hn0)]
          · rw [ite_eq_right (fun h => absurd h hn0), ite_eq_right (fun h => absurd h hn0),
              map_smul, Polynomial.coeff_smul, smul_eq_mul]
      have hcorr_eq : (∑ n ∈ Finset.range N,
          if n = 0 then 0
          else (((n + 1).factorial : ℂ))⁻¹ *
            f1JetCoeff N k ((s1PolyAdStep N Wnext)^[n] (s1PolyDeriv N Wnext) d) x q.1 q.2) =
          ∑ n ∈ Finset.range N,
            if n = 0 then 0
            else (((n + 1).factorial : ℂ))⁻¹ *
              f1JetCoeff N k ((s1PolyAdStep N Wprev)^[n] dWprev d) x q.1 q.2 := by
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases hn0 : n = 0
        · rw [ite_eq_left (hn0), ite_eq_left (hn0)]
        · rw [ite_eq_right (fun h => absurd h hn0), ite_eq_right (fun h => absurd h hn0)]
          refine congrArg ((((n + 1).factorial : ℂ))⁻¹ * ·) ?_
          exact s1PolyAdStep_iter_coeff_depends_below N hU hUc hWnext_id hWprev_id
            (s1PolyDeriv_ideal N hWnext_id) hdWprev_id hrN hWeq_below hdWeq_below n (by omega) d k hkr x q hq
      rw [hsum_coeff Wnext, hcorr_eq]
      by_cases hkr' : k = r + 1
      · subst hkr'
        have hdWnext_r : f1JetCoeff N (r + 1) (s1PolyDeriv N Wnext d) x q.1 q.2 =
            (if d = 0 then f1JetCoeff N (r + 1) X else f1ZZero) x q.1 q.2 -
            f1JetCoeff N (r + 1) (corr d) x q.1 q.2 := by
          unfold s1PolyDeriv
          rw [s1JetCoeff_smul, hWnext_coeff (d + 1) (r + 1) hrN, ite_eq_left rfl]
          have hdne : (((d + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
          change ((d + 1 : ℕ) : ℂ) * ((((d + 1 : ℕ) : ℂ))⁻¹ *
            ((if d = 0 then f1JetCoeff N (r + 1) X else f1ZZero) x q.1 q.2 -
              f1JetCoeff N (r + 1) (corr d) x q.1 q.2)) = _
          rw [← mul_assoc, mul_inv_cancel₀ hdne, one_mul]
        have hcorr_c : f1JetCoeff N (r + 1) (corr d) x q.1 q.2 =
            ∑ n ∈ Finset.range N,
              if n = 0 then 0
              else (((n + 1).factorial : ℂ))⁻¹ *
                f1JetCoeff N (r + 1) ((s1PolyAdStep N Wprev)^[n] dWprev d) x q.1 q.2 := by
          unfold corr f1JetCoeff
          rw [map_sum, Polynomial.finsetSum_coeff]
          refine Finset.sum_congr rfl fun n _ => ?_
          by_cases hn0 : n = 0
          · rw [ite_eq_left (hn0), ite_eq_left (hn0)]; simp
          · rw [ite_eq_right (fun h => absurd h hn0), ite_eq_right (fun h => absurd h hn0),
              map_smul, Polynomial.coeff_smul, smul_eq_mul]
        rw [hdWnext_r, ← hcorr_c, sub_add_cancel]
        unfold s1PolyConst
        split_ifs
        · rfl
        · unfold f1JetCoeff f1ZZero; simp
      · rw [hdWeq_below d k (by omega) x q hq, ← hsum_coeff Wprev]
        exact hWprev_duh d k (by omega) x q hq
    exact ⟨hWnext_ana, hWnext_id, ⟨N * Dprev + Dprev + 1, hWnext_deg⟩, hWnext_zero, hWnext_duh⟩

end S1JetBch

private theorem s1PolyDeriv_eq_zero_eval (N D : ℕ) {U : Set F1PhasePt} {F : ℕ → F1JetSym N}
    (hder : s1PolyEqOn N U (s1PolyDeriv N F) (fun _ _ _ _ => 0)) :
    f1JetEqOn N U (s1PolyEval N D 1 F) (F 0) := by
  have hvan : ∀ d ≥ 1, f1JetEqOn N U (F d) (fun _ _ _ => 0) := by
    intro d hd x q hq
    cases d with
    | zero => omega
    | succ d' =>
      have h0 := hder d' x q hq
      unfold s1PolyDeriv f1JetSmul at h0
      have hdne : (((d' + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d'
      have hmul := congrArg (fun v => ((((d' + 1 : ℕ) : ℂ))⁻¹) • v) h0
      rw [smul_smul, inv_mul_cancel₀ hdne, one_smul, smul_zero] at hmul
      exact hmul
  intro x q hq
  unfold s1PolyEval
  rw [Finset.sum_eq_single 0]
  · simp
  · intro d _ hd0
    rw [hvan d (by omega) x q hq, smul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos D)) hnot

private theorem s1PolyEval_one_eq_of_degLe (N : ℕ) {U : Set F1PhasePt} {D D' : ℕ} (hDD' : D ≤ D')
    {P : ℕ → F1JetSym N} (hP : s1PolyDegLe N U D P) :
    f1JetEqOn N U (s1PolyEval N D' 1 P) (s1PolyEval N D 1 P) := by
  intro x q hq
  unfold s1PolyEval
  have hsub : Finset.range (D + 1) ⊆ Finset.range (D' + 1) :=
    Finset.range_mono (Nat.add_le_add_right hDD' 1)
  rw [← Finset.sum_subset hsub]
  intro d hd1 hd2
  have hdgt : D < d := by
    simp only [Finset.mem_range] at hd1 hd2; omega
  rw [hP d hdgt x q hq, smul_zero]

section S1JetBch

variable [hLoc : Fact T_f_1_local_model_v1]

private theorem s1PolyEval_one_prod (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    (m n : ℤ) {D1 D2 : ℕ} {P Q : ℕ → F1JetSym N}
    (hP : s1PolyAna N m U P) (hQ : s1PolyAna N n U Q)
    (hD1 : s1PolyDegLe N U D1 P) (hD2 : s1PolyDegLe N U D2 Q) :
    f1JetEqOn N U (s1PolyEval N (D1 + D2) 1 (s1PolyProd N m n P Q))
      (f1JetProd N m n (s1PolyEval N D1 1 P) (s1PolyEval N D2 1 Q)) := by
  intro x q hq
  unfold s1PolyEval
  simp only [one_pow, one_smul]
  rw [s1JetProd_finset_sum_left (Finset.range (D1 + 1)) N hU hUc m n P _ (fun j _ => hP j) x q hq]
  have hR : ∀ j ∈ Finset.range (D1 + 1),
      f1JetProd N m n (P j) (fun x' y' p' => ∑ k ∈ Finset.range (D2 + 1), Q k x' y' p') x q.1 q.2 =
      ∑ k ∈ Finset.range (D2 + 1), f1JetProd N m n (P j) (Q k) x q.1 q.2 := fun j _ =>
    s1JetProd_finset_sum_right (Finset.range (D2 + 1)) N hU hUc m n (P j) Q (fun k _ => hQ k) x q hq
  dsimp only
  rw [Finset.sum_congr rfl hR]
  unfold s1PolyProd
  have hLHS : ∑ d ∈ Finset.range (D1 + D2 + 1), ∑ j ∈ Finset.range (d + 1),
      f1JetProd N m n (P j) (Q (d - j)) x q.1 q.2 =
      ∑ d ∈ Finset.range (D1 + D2 + 1), ∑ j ∈ Finset.range (D1 + 1),
        if j ≤ d ∧ d - j ≤ D2 then f1JetProd N m n (P j) (Q (d - j)) x q.1 q.2 else 0 := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdd : d ≤ D1 + D2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have htrim : ∑ j ∈ Finset.range (d + 1), f1JetProd N m n (P j) (Q (d - j)) x q.1 q.2 =
        ∑ j ∈ Finset.range (d + 1), if j ≤ D1 ∧ d - j ≤ D2 then
          f1JetProd N m n (P j) (Q (d - j)) x q.1 q.2 else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hc : j ≤ D1 ∧ d - j ≤ D2
      · rw [ite_eq_left (hc)]
      · rw [ite_eq_right (fun h => absurd h hc)]
        by_cases hj : D1 < j
        · rw [s1JetProd_congr N hU m n (hD1 j hj) (fun _ _ _ => rfl) x q hq]
          exact s1JetProd_zero_left N hU hUc m n (Q (d - j)) x q hq
        · have hdj : D2 < d - j := by omega
          rw [s1JetProd_congr N hU m n (fun _ _ _ => rfl) (hD2 (d - j) hdj) x q hq]
          exact s1JetProd_zero_right N hU hUc m n (P j) x q hq
    rw [htrim, ← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hLHS, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj1 : j ≤ D1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun d _ => d - j) (fun d hd => ?_) (fun d1 hd1 d2 hd2 heq => ?_)
    (fun k hk => ⟨j + k, ?_, by omega⟩) (fun _ _ => rfl)
  · simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢; omega
  · simp only [Finset.mem_filter, Finset.mem_range] at hd1 hd2; omega
  · simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega

private theorem s1PolyEval_one_pow (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {D : ℕ} {W : ℕ → F1JetSym N} (hW : s1PolyAna N 1 U W) (hWid : s1PolyIdeal N U W)
    (hD : s1PolyDegLe N U D W) (k : ℕ) :
    f1JetEqOn N U (s1PolyEval N (k * D) 1 (s1PolyPow N 1 W k))
      (f1JetPow N 1 (s1PolyEval N D 1 W) k) := by
  induction k with
  | zero =>
    intro x q _; unfold s1PolyEval s1PolyPow f1JetPow; simp
  | succ k ih =>
    have hpk := (s1PolyPow_ana_ideal N 1 hU hUc hW hWid k).1
    have hpkD := s1PolyPow_degLe N 1 hU hUc hD k
    have heq : (k + 1) * D = D + k * D := by ring
    intro x q hq
    rw [heq]
    change s1PolyEval N (D + k * D) 1 (s1PolyProd N 1 ((k : ℤ) * 1) W (s1PolyPow N 1 W k)) x q.1 q.2 = _
    rw [s1PolyEval_one_prod N hU hUc 1 ((k : ℤ) * 1) hW hpk hD hpkD x q hq]
    exact s1JetProd_congr N hU 1 ((k : ℤ) * 1) (fun _ _ _ => rfl) ih x q hq

private theorem s1PolyEval_one_exp (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {D : ℕ} {W : ℕ → F1JetSym N} (hW : s1PolyAna N 1 U W) (hWid : s1PolyIdeal N U W)
    (hD : s1PolyDegLe N U D W) :
    f1JetEqOn N U (s1PolyEval N (N * D) 1 (s1PolyExp N W))
      (f1JetExp N (s1PolyEval N D 1 W)) := by
  intro x q hq
  unfold s1PolyEval s1PolyExp f1JetExp
  simp only [one_pow, one_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Finset.smul_sum]
  congr 1
  have hev := s1PolyEval_one_eq_of_degLe N (Nat.mul_le_mul_right D hkN)
    (s1PolyPow_degLe N 1 hU hUc hD k) x q hq
  unfold s1PolyEval at hev
  simp only [one_pow, one_smul] at hev
  rw [hev]
  have hpow := s1PolyEval_one_pow N hU hUc hW hWid hD k x q hq
  unfold s1PolyEval at hpow
  simp only [one_pow, one_smul] at hpow
  exact hpow

/-- Baker–Campbell–Hausdorff closure in `ε F_1 ⊗ A_N`: for any `X, Y ∈ ε F_1 ⊗ A_N` analytic on
conic open `U`, there exists `W ∈ ε F_1 ⊗ A_N` analytic on `U` with `exp(W) = exp(X) ∘ exp(Y)`. -/
private theorem s1JetBCH_exists (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {X Y : F1JetSym N} (hX : s1JetAna N 1 U X) (hXid : f1JetInIdeal N U X)
    (hY : s1JetAna N 1 U Y) (hYid : f1JetInIdeal N U Y) :
    ∃ W : F1JetSym N, s1JetAna N 1 U W ∧ f1JetInIdeal N U W ∧
      f1JetEqOn N U (f1JetExp N W) (f1JetProd N N N (f1JetExp N X) (f1JetExp N Y)) := by
  obtain ⟨hWp_ana, hWp_id, ⟨D, hWp_deg⟩, hWp_zero, hWp_duh⟩ :=
    s1BchPathRec_props N hU hUc hX hXid hY hYid N (le_refl N)
  let Wp := s1BchPathRec N X Y N
  let W1 : F1JetSym N := s1PolyEval N D 1 Wp
  have hW1_ana : s1JetAna N 1 U W1 :=
    s1JetAna_finset_sum (Finset.range (D + 1)) N 1 hU hUc _ fun d _ => s1JetAna_smul _ (hWp_ana d)
  have hW1_id : f1JetInIdeal N U W1 := by
    intro x q hq; unfold W1 s1PolyEval f1JetCoeff
    rw [map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [map_smul, Polynomial.coeff_smul, smul_eq_mul]
    change (1 : ℂ) ^ d * f1JetCoeff N 0 (Wp d) x q.1 q.2 = 0
    rw [hWp_id d x q hq, mul_zero]
  refine ⟨W1, hW1_ana, hW1_id, ?_⟩
  -- 1. Show (∂_t exp Wp) * exp(-Wp) = const X on U
  have hDuh_eq : s1PolyEqOn N U
      (s1PolyProd N N N (s1PolyDeriv N (s1PolyExp N Wp)) (s1PolyExp N (s1PolyNeg N Wp)))
      (s1PolyConst N X) := by
    intro d
    have h1 := s1PolyDuhamel N hU hUc hWp_ana hWp_id d
    have h2 : f1JetEqOn N U (fun x y p => ∑ n ∈ Finset.range N,
        (((n + 1).factorial : ℂ))⁻¹ • (s1PolyAdStep N Wp)^[n] (s1PolyDeriv N Wp) d x y p)
        (s1PolyConst N X d) := (s1JetEqOn_iff_coeff N).mpr (fun k hk => hWp_duh d k hk)
    intro x q hq; exact (h1 x q hq).trans (h2 x q hq)
  -- 2. Show ∂_t exp(-Wp) = -exp(-Wp) * const X
  have hWp_neg_ana : s1PolyAna N 1 U (s1PolyNeg N Wp) := fun d => s1JetAna_neg (hWp_ana d)
  have hWp_neg_id : s1PolyIdeal N U (s1PolyNeg N Wp) := fun d x q hq => by
    change f1JetCoeff N 0 (f1JetNeg N (s1BchPathRec N X Y N d)) x q.1 q.2 = 0
    rw [s1JetCoeff_neg]; simp only [f1ZSmul, hWp_id d x q hq, mul_zero]
  have hExpP_ana : s1PolyAna N N U (s1PolyExp N Wp) := s1PolyExp_ana N hU hUc hWp_ana hWp_id
  have hExpN_ana : s1PolyAna N N U (s1PolyExp N (s1PolyNeg N Wp)) :=
    s1PolyExp_ana N hU hUc hWp_neg_ana hWp_neg_id
  have hConstX_ana : s1PolyAna N 1 U (s1PolyConst N X) := s1PolyAna_const N 1 hU hUc hX
  have hdExpN : s1PolyEqOn N U (s1PolyDeriv N (s1PolyExp N (s1PolyNeg N Wp)))
      (s1PolyNeg N (s1PolyProd N N 1 (s1PolyExp N (s1PolyNeg N Wp)) (s1PolyConst N X))) := by
    have hprod1 := s1PolyExp_inv_left N hU hUc hWp_ana hWp_id
    have hd1 : s1PolyEqOn N U (s1PolyDeriv N (s1PolyProd N N N
        (s1PolyExp N (s1PolyNeg N Wp)) (s1PolyExp N Wp))) (fun _ _ _ _ => 0) := by
      intro d x q hq
      rw [s1PolyDeriv_congr N hprod1 d x q hq, s1PolyDeriv_const]
    have hleib := s1PolyDeriv_prod N hU N N hExpN_ana hExpP_ana
    -- Multiply (∂_t exp(-Wp) * exp(Wp) + exp(-Wp) * ∂_t exp(Wp) = 0) on right by exp(-Wp)
    intro d x q hq
    have h0 : s1PolyProd N (N + N) N
        (s1PolyAdd N
          (s1PolyProd N N N (s1PolyDeriv N (s1PolyExp N (s1PolyNeg N Wp))) (s1PolyExp N Wp))
          (s1PolyProd N N N (s1PolyExp N (s1PolyNeg N Wp)) (s1PolyDeriv N (s1PolyExp N Wp))))
        (s1PolyExp N (s1PolyNeg N Wp)) d x q.1 q.2 = 0 := by
      have hzero : s1PolyEqOn N U
          (s1PolyAdd N
            (s1PolyProd N N N (s1PolyDeriv N (s1PolyExp N (s1PolyNeg N Wp))) (s1PolyExp N Wp))
            (s1PolyProd N N N (s1PolyExp N (s1PolyNeg N Wp)) (s1PolyDeriv N (s1PolyExp N Wp))))
          (fun _ _ _ _ => 0) := fun d' x' z hz => (hleib d' x' z hz).symm.trans (hd1 d' x' z hz)
      rw [s1PolyProd_congr N hU (N + N) N hzero (fun _ _ _ _ => rfl) d x q hq]
      unfold s1PolyProd
      exact Finset.sum_eq_zero fun j _ => s1JetProd_zero_left N hU hUc (N + N) N _ x q hq
    rw [s1PolyProd_add_left N hU (N + N) N
      (s1PolyProd_ana N hU hUc (s1PolyDeriv_ana N hExpN_ana) hExpP_ana)
      (s1PolyProd_ana N hU hUc hExpN_ana (s1PolyDeriv_ana N hExpP_ana)) d x q hq] at h0
    unfold s1PolyAdd f1JetAdd at h0
    have hterm1 : s1PolyProd N (N + N) N
        (s1PolyProd N N N (s1PolyDeriv N (s1PolyExp N (s1PolyNeg N Wp))) (s1PolyExp N Wp))
        (s1PolyExp N (s1PolyNeg N Wp)) d x q.1 q.2 =
        s1PolyDeriv N (s1PolyExp N (s1PolyNeg N Wp)) d x q.1 q.2 := by
      rw [s1PolyProd_assoc N hU hUc (s1PolyDeriv_ana N hExpN_ana) hExpP_ana hExpN_ana d x q hq,
        s1PolyProd_congr N hU N (N + N) (fun _ _ _ _ => rfl) (s1PolyExp_inv_right N hU hUc hWp_ana hWp_id) d x q hq,
        s1PolyProd_order_indep N hU (le_refl (N : ℤ)) (by omega : (0 : ℤ) ≤ N + N)
          (s1PolyDeriv_ana N hExpN_ana) (s1PolyAna_const N 0 hU hUc (s1JetAna_one N hU hUc)) d x q hq,
        s1PolyProd_one_right N hU hUc N (s1PolyDeriv_ana N hExpN_ana) d x q hq]
    have hterm2 : s1PolyProd N (N + N) N
        (s1PolyProd N N N (s1PolyExp N (s1PolyNeg N Wp)) (s1PolyDeriv N (s1PolyExp N Wp)))
        (s1PolyExp N (s1PolyNeg N Wp)) d x q.1 q.2 =
        s1PolyProd N N 1 (s1PolyExp N (s1PolyNeg N Wp)) (s1PolyConst N X) d x q.1 q.2 := by
      rw [s1PolyProd_assoc N hU hUc hExpN_ana (s1PolyDeriv_ana N hExpP_ana) hExpN_ana d x q hq,
        s1PolyProd_congr N hU N (N + N) (fun _ _ _ _ => rfl) hDuh_eq d x q hq]
      by_cases hN0 : N = 0
      · subst hN0
        -- When N = 0, X = 0 on U (since X ∈ ε A_0 = 0!)
        have hX0 : s1PolyEqOn 0 U (s1PolyConst 0 X) (fun _ _ _ _ => 0) := by
          intro d'; rw [s1JetEqOn_iff_coeff]; intro k hk x' z hz
          have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
          subst hk0
          have hz0 : f1JetCoeff 0 0 (fun _ _ _ => 0) x' z.1 z.2 = 0 := by unfold f1JetCoeff; simp
          rw [hz0]; unfold s1PolyConst; split_ifs
          · exact hXid x' z hz
          · unfold f1JetCoeff; simp
        simp only [Nat.cast_zero]
        rw [s1PolyProd_congr 0 hU 0 (0 + 0) (fun _ _ _ _ => rfl) hX0 d x q hq,
          s1PolyProd_congr 0 hU 0 1 (fun _ _ _ _ => rfl) hX0 d x q hq]
        unfold s1PolyProd
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [s1JetProd_zero_right 0 hU hUc 0 (0 + 0) _ x q hq,
          s1JetProd_zero_right 0 hU hUc 0 1 _ x q hq]
      · exact s1PolyProd_order_indep N hU (le_refl (N : ℤ)) (by omega : (1 : ℤ) ≤ N + N)
          hExpN_ana hConstX_ana d x q hq
    rw [hterm1, hterm2] at h0
    unfold s1PolyNeg f1JetNeg
    exact eq_neg_of_add_eq_zero_left h0
  -- 3. Define TX(t) = t • X and check exp(TX) satisfies ∂_t exp(TX) = const(X) * exp(TX)
  let TX : ℕ → F1JetSym N := fun d => if d = 1 then X else fun _ _ _ => 0
  have hTX_ana : s1PolyAna N 1 U TX := fun d => by
    unfold TX; split_ifs
    · exact hX
    · exact s1JetAna_zero N 1 hU hUc
  have hTX_id : s1PolyIdeal N U TX := fun d x q hq => by
    unfold TX; split_ifs
    · exact hXid x q hq
    · unfold f1JetCoeff; simp
  have hTX_deg : s1PolyDegLe N U 1 TX := fun d hd _ _ _ => by
    unfold TX; rw [ite_eq_right (fun h => by omega)]
  have hTX_pow : ∀ k : ℕ, s1PolyEqOn N U (s1PolyPow N 1 TX k)
      (fun d => if d = k then f1JetPow N 1 X k else fun _ _ _ => 0) := by
    intro k
    induction k with
    | zero =>
      intro d x q _; unfold s1PolyPow f1JetPow; rfl
    | succ k ih =>
      intro d x q hq
      change s1PolyProd N 1 ((k : ℤ) * 1) TX (s1PolyPow N 1 TX k) d x q.1 q.2 = _
      rw [s1PolyProd_congr N hU 1 ((k : ℤ) * 1) (fun _ _ _ _ => rfl) ih d x q hq]
      unfold s1PolyProd
      dsimp only
      by_cases hdk : d = k + 1
      · subst hdk
        simp only [ite_true]
        rw [Finset.sum_eq_single 1]
        · simp only [TX, ite_true, Nat.add_sub_cancel]; rfl
        · intro j _ hj1
          simp only [TX, ite_eq_right (fun h => absurd h hj1)]
          exact s1JetProd_zero_left N hU hUc 1 ((k : ℤ) * 1) _ x q hq
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · simp only [hdk, ite_false]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        by_cases hj1 : j = 1
        · subst hj1
          have hne : d - 1 ≠ k := by omega
          simp only [TX, ite_true, ite_eq_right (fun h => absurd h hne)]
          exact s1JetProd_zero_right N hU hUc 1 ((k : ℤ) * 1) X x q hq
        · simp only [TX, ite_eq_right (fun h => absurd h hj1)]
          exact s1JetProd_zero_left N hU hUc 1 ((k : ℤ) * 1) _ x q hq
  have hExpTX_ana : s1PolyAna N N U (s1PolyExp N TX) := s1PolyExp_ana N hU hUc hTX_ana hTX_id
  have hdExpTX : s1PolyEqOn N U (s1PolyDeriv N (s1PolyExp N TX))
      (s1PolyProd N 1 N (s1PolyConst N X) (s1PolyExp N TX)) := by
    have hExpTX_form : s1PolyEqOn N U (s1PolyExp N TX)
        (fun d => if d ≤ N then f1JetSmul N (((d.factorial : ℂ))⁻¹) (f1JetPow N 1 X d)
          else fun _ _ _ => 0) := by
      intro d x q hq
      unfold s1PolyExp
      have hcon : ∀ k ∈ Finset.range (N + 1),
          (((k.factorial : ℂ))⁻¹) • s1PolyPow N 1 TX k d x q.1 q.2 =
          if d = k then (((k.factorial : ℂ))⁻¹) • f1JetPow N 1 X k x q.1 q.2 else 0 := by
        intro k _
        rw [hTX_pow k d x q hq]
        by_cases hdk : d = k
        · subst hdk; simp only [ite_true]
        · simp only [hdk, ite_false, smul_zero]
      rw [Finset.sum_congr rfl hcon]
      by_cases hdN : d ≤ N
      · simp only [hdN, ite_true]
        rw [Finset.sum_eq_single d]
        · simp [f1JetSmul]
        · intro k _ hkd; rw [ite_eq_right (fun h => absurd h.symm hkd)]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hdN)) hnot
      · simp only [hdN, ite_false]
        exact Finset.sum_eq_zero fun k hk => ite_eq_right fun h => by
          have := Finset.mem_range.mp hk; omega
    intro d x q hq
    rw [s1PolyDeriv_congr N hExpTX_form d x q hq]
    rw [s1PolyProd_congr N hU 1 N (fun _ _ _ _ => rfl) hExpTX_form d x q hq]
    unfold s1PolyProd
    rw [Finset.sum_eq_single 0]
    · simp only [s1PolyConst, ite_true, Nat.sub_zero]
      change ((d + 1 : ℕ) : ℂ) •
          (if d + 1 ≤ N then f1JetSmul N (((d + 1).factorial : ℂ))⁻¹ (f1JetPow N 1 X (d + 1))
            else fun _ _ _ => 0) x q.1 q.2 =
        f1JetProd N 1 N X
          (if d ≤ N then f1JetSmul N (((d.factorial : ℂ))⁻¹) (f1JetPow N 1 X d)
            else fun _ _ _ => 0) x q.1 q.2
      by_cases hdlt : d < N
      · have hd1 : d + 1 ≤ N := by omega
        have hdle : d ≤ N := by omega
        rw [ite_eq_left (hd1), ite_eq_left (hdle)]
        rw [s1JetProd_smul_right N hU 1 N _
          (s1JetAna_of_le (by omega) (s1JetPow_coeff_zero_lt N 1 hU hUc hX hXid d).1) x q hq]
        change (((d + 1 : ℕ) : ℂ)) • ((((d + 1).factorial : ℂ))⁻¹ • f1JetPow N 1 X (d + 1) x q.1 q.2) =
          (((d.factorial : ℂ))⁻¹) • f1JetProd N 1 N X (f1JetPow N 1 X d) x q.1 q.2
        rw [smul_smul, s1JetProd_order_indep N hU (le_refl 1) (by omega : (d : ℤ) * 1 ≤ N) hX
          (s1JetPow_coeff_zero_lt N 1 hU hUc hX hXid d).1 x q hq]
        have hfac : ((d + 1 : ℕ) : ℂ) * (((d + 1).factorial : ℂ))⁻¹ = ((d.factorial : ℂ))⁻¹ := by
          rw [Nat.factorial_succ, Nat.cast_mul]
          have h1 : ((d + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
          have h2 : (d.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
          field_simp [h1, h2]
        rw [hfac]; rfl
      · rw [ite_eq_right (show ¬ (d + 1 ≤ N) by omega)]
        rw [smul_zero]
        by_cases hdN : d ≤ N
        · have hdEq : d = N := by omega
          subst d
          simp only [le_refl, ite_true]
          rw [s1JetProd_smul_right N hU 1 N _
            (s1JetAna_of_le (by omega) (s1JetPow_coeff_zero_lt N 1 hU hUc hX hXid N).1) x q hq]
          change 0 = (((N.factorial : ℂ))⁻¹) • f1JetProd N 1 N X (f1JetPow N 1 X N) x q.1 q.2
          rw [s1JetProd_order_indep N hU (le_refl 1) (by omega : (N : ℤ) * 1 ≤ N) hX
            (s1JetPow_coeff_zero_lt N 1 hU hUc hX hXid N).1 x q hq]
          have hpow0 : f1JetEqOn N U (f1JetPow N 1 X (N + 1)) (fun _ _ _ => 0) := by
            rw [s1JetEqOn_iff_coeff]; intro r hr x' z hz
            have hz0 : f1JetCoeff N r (fun _ _ _ => 0) x' z.1 z.2 = 0 := by unfold f1JetCoeff; simp
            rw [hz0]
            exact (s1JetPow_coeff_zero_lt N 1 hU hUc hX hXid (N + 1)).2 r (by omega) hr x' z hz
          have hpow0' := hpow0 x q hq
          change 0 = (((N.factorial : ℂ))⁻¹) • f1JetPow N 1 X (N + 1) x q.1 q.2
          rw [hpow0', smul_zero]
        · simp only [hdN, ite_false]
          exact (s1JetProd_zero_right N hU hUc 1 N X x q hq).symm
    · intro j _ hj0
      simp only [s1PolyConst, ite_eq_right (fun h => absurd h hj0)]
      exact s1JetProd_zero_left N hU hUc 1 N _ x q hq
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) hnot
  -- 4. G(t) = exp(-Wp(t)) * exp(t X) has ∂_t G = 0!
  let G := s1PolyProd N N N (s1PolyExp N (s1PolyNeg N Wp)) (s1PolyExp N TX)
  have hdG : s1PolyEqOn N U (s1PolyDeriv N G) (fun _ _ _ _ => 0) := by
    intro d x q hq
    rw [s1PolyDeriv_prod N hU N N hExpN_ana hExpTX_ana d x q hq]
    unfold s1PolyAdd f1JetAdd
    have h1 : s1PolyProd N N N (s1PolyDeriv N (s1PolyExp N (s1PolyNeg N Wp))) (s1PolyExp N TX) d x q.1 q.2 =
        -(s1PolyProd N (N + 1) N (s1PolyProd N N 1 (s1PolyExp N (s1PolyNeg N Wp)) (s1PolyConst N X))
          (s1PolyExp N TX) d x q.1 q.2) := by
      have hneg_ana : s1PolyAna N N U (s1PolyNeg N (s1PolyProd N N 1
          (s1PolyExp N (s1PolyNeg N Wp)) (s1PolyConst N X))) :=
        s1PolyAna_congr (s1PolyDeriv_ana N hExpN_ana) hdExpN
      rw [s1PolyProd_congr N hU N N hdExpN (fun _ _ _ _ => rfl) d x q hq]
      rw [← s1PolyProd_order_indep N hU (by omega : (N : ℤ) ≤ N + 1) (le_refl (N : ℤ))
        hneg_ana hExpTX_ana d x q hq]
      have hneg_eq : s1PolyNeg N (s1PolyProd N N 1 (s1PolyExp N (s1PolyNeg N Wp)) (s1PolyConst N X)) =
          s1PolySmul N (-1) (s1PolyProd N N 1 (s1PolyExp N (s1PolyNeg N Wp)) (s1PolyConst N X)) := by
        ext j x' y' p'; unfold s1PolyNeg s1PolySmul f1JetNeg f1JetSmul; simp
      rw [hneg_eq, s1PolyProd_smul_left N hU (N + 1) N (-1)
        (s1PolyProd_ana N hU hUc hExpN_ana hConstX_ana) d x q hq]
      unfold s1PolySmul f1JetSmul; simp
    have h2 : s1PolyProd N N N (s1PolyExp N (s1PolyNeg N Wp)) (s1PolyDeriv N (s1PolyExp N TX)) d x q.1 q.2 =
        s1PolyProd N N (1 + N) (s1PolyExp N (s1PolyNeg N Wp))
          (s1PolyProd N 1 N (s1PolyConst N X) (s1PolyExp N TX)) d x q.1 q.2 := by
      have hprod_ana : s1PolyAna N N U (s1PolyProd N 1 N (s1PolyConst N X) (s1PolyExp N TX)) :=
        s1PolyAna_congr (s1PolyDeriv_ana N hExpTX_ana) hdExpTX
      rw [s1PolyProd_congr N hU N N (fun _ _ _ _ => rfl) hdExpTX d x q hq,
        ← s1PolyProd_order_indep N hU (le_refl (N : ℤ)) (by omega : (N : ℤ) ≤ 1 + N)
          hExpN_ana hprod_ana d x q hq]
    rw [h1, h2, s1PolyProd_assoc N hU hUc hExpN_ana hConstX_ana hExpTX_ana d x q hq, neg_add_cancel]
  -- 5. Evaluate G at t = 1 vs t = 0: exp(-W1) * exp(X) = exp(-Y)
  have hWp_neg_deg : s1PolyDegLe N U D (s1PolyNeg N Wp) := by
    intro d hd x q hq
    change -(s1BchPathRec N X Y N d x q.1 q.2) = 0
    rw [hWp_deg d hd x q hq, neg_zero]
  have hExpN_deg : s1PolyDegLe N U (N * D) (s1PolyExp N (s1PolyNeg N Wp)) :=
    s1PolyExp_degLe N hU hUc hWp_neg_deg
  have hExpTX_deg : s1PolyDegLe N U (N * 1) (s1PolyExp N TX) :=
    s1PolyExp_degLe N hU hUc hTX_deg
  have hG_eval : f1JetEqOn N U (s1PolyEval N (N * D + N * 1) 1 G) (G 0) :=
    s1PolyDeriv_eq_zero_eval N (N * D + N * 1) hdG
  have hG1 : f1JetEqOn N U (s1PolyEval N (N * D + N * 1) 1 G)
      (f1JetProd N N N (f1JetExp N (f1JetNeg N W1)) (f1JetExp N X)) := by
    intro x q hq
    rw [s1PolyEval_one_prod N hU hUc N N hExpN_ana hExpTX_ana hExpN_deg hExpTX_deg x q hq]
    have hL1 : f1JetEqOn N U (s1PolyEval N (N * D) 1 (s1PolyExp N (s1PolyNeg N Wp)))
        (f1JetExp N (f1JetNeg N W1)) := by
      have h1 := s1PolyEval_one_exp N hU hUc hWp_neg_ana hWp_neg_id hWp_neg_deg
      have hev_neg : s1PolyEval N D 1 (s1PolyNeg N Wp) = f1JetNeg N W1 := by
        ext x' y' p'; unfold W1; unfold s1PolyEval s1PolyNeg f1JetNeg; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun d _ => by simp
      rwa [hev_neg] at h1
    have hR1 : f1JetEqOn N U (s1PolyEval N (N * 1) 1 (s1PolyExp N TX)) (f1JetExp N X) := by
      have h1 := s1PolyEval_one_exp N hU hUc hTX_ana hTX_id hTX_deg
      have hev_tx : f1JetEqOn N U (s1PolyEval N 1 1 TX) X := by
        intro x' z _; unfold s1PolyEval TX; simp [Finset.sum_range_succ]
      intro x' z hz
      rw [h1 x' z hz]
      unfold f1JetExp
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      have hpow_con : ∀ m : ℕ, f1JetEqOn N U (f1JetPow N 1 (s1PolyEval N 1 1 TX) m) (f1JetPow N 1 X m) := by
        intro m; induction m with
        | zero => intro _ _ _; rfl
        | succ m ihm => exact s1JetProd_congr N hU 1 ((m : ℤ) * 1) hev_tx ihm
      exact hpow_con k x' z hz
    exact s1JetProd_congr N hU N N hL1 hR1 x q hq
  have hG0 : f1JetEqOn N U (G 0) (f1JetExp N (f1JetNeg N Y)) := by
    have hW0_eq : f1JetEqOn N U (Wp 0) Y := (s1JetEqOn_iff_coeff N).mpr hWp_zero
    have hExpN0 : f1JetEqOn N U (s1PolyExp N (s1PolyNeg N Wp) 0) (f1JetExp N (f1JetNeg N Y)) := by
      have hpow0 : ∀ k : ℕ, f1JetEqOn N U (s1PolyPow N 1 (s1PolyNeg N Wp) k 0)
          (f1JetPow N 1 (f1JetNeg N Y) k) := by
        intro k; induction k with
        | zero => intro _ _ _; unfold s1PolyPow f1JetPow; simp
        | succ k ihk =>
          intro x' z hz
          change ∑ j ∈ Finset.range 1, f1JetProd N 1 ((k : ℤ) * 1) (f1JetNeg N (Wp j))
            (s1PolyPow N 1 (s1PolyNeg N Wp) k (0 - j)) x' z.1 z.2 = _
          simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
          exact s1JetProd_congr N hU 1 ((k : ℤ) * 1) (fun p1 p2 hp2 => by
            unfold f1JetNeg; rw [hW0_eq p1 p2 hp2]) ihk x' z hz
      intro x' z hz; unfold s1PolyExp f1JetExp
      refine Finset.sum_congr rfl fun k _ => by rw [hpow0 k x' z hz]
    have hExpTX0 : f1JetEqOn N U (s1PolyExp N TX 0) (f1JetOne N) := by
      intro x' z hz; unfold s1PolyExp
      rw [Finset.sum_eq_single 0]
      · simp [s1PolyPow]
      · intro k _ hk0
        rw [hTX_pow k 0 x' z hz]
        simp only [show ¬ (0 = k) by omega, ite_false, smul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) hnot
    intro x q hq
    change ∑ j ∈ Finset.range 1, f1JetProd N N N (s1PolyExp N (s1PolyNeg N Wp) j)
      (s1PolyExp N TX (0 - j)) x q.1 q.2 = _
    simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
    rw [s1JetProd_congr N hU N N hExpN0 hExpTX0 x q hq,
      s1JetProd_order_indep N hU (le_refl (N : ℤ)) (Nat.cast_nonneg N)
        (s1JetExp_ana N hU hUc (s1JetAna_neg hY) (fun x' z hz => by
          rw [s1JetCoeff_neg]; simp [f1ZSmul, hYid x' z hz])) (s1JetAna_one N hU hUc) x q hq,
      s1JetProd_one_right N hU hUc N (s1JetExp_ana N hU hUc (s1JetAna_neg hY) (fun x' z hz => by
        rw [s1JetCoeff_neg]; simp [f1ZSmul, hYid x' z hz])) x q hq]
  have hrel : f1JetEqOn N U (f1JetProd N N N (f1JetExp N (f1JetNeg N W1)) (f1JetExp N X))
      (f1JetExp N (f1JetNeg N Y)) := fun x q hq =>
    ((hG1 x q hq).symm.trans (hG_eval x q hq)).trans (hG0 x q hq)
  -- 6. Multiply on left by exp(W1) and on right by exp(Y): exp(W1) = exp(X) * exp(Y)!
  have hEW1 := s1JetExp_ana N hU hUc hW1_ana hW1_id
  have hEW1n := s1JetExp_ana N hU hUc (s1JetAna_neg hW1_ana) (fun x' z hz => by
    rw [s1JetCoeff_neg]; simp [f1ZSmul, hW1_id x' z hz])
  have hEX := s1JetExp_ana N hU hUc hX hXid
  have hEY := s1JetExp_ana N hU hUc hY hYid
  have hEYn := s1JetExp_ana N hU hUc (s1JetAna_neg hY) (fun x' z hz => by
    rw [s1JetCoeff_neg]; simp [f1ZSmul, hYid x' z hz])
  intro x q hq
  -- exp(X) = exp(W1) * exp(-Y)
  have hstepX : f1JetEqOn N U (f1JetExp N X)
      (f1JetProd N N N (f1JetExp N W1) (f1JetExp N (f1JetNeg N Y))) := by
    intro x' z hz
    have h1 := s1JetProd_assoc N hU hUc hEW1 hEW1n hEX x' z hz
    have h2 := s1JetProd_congr N hU (N + N) N (Q := f1JetExp N X) (Q' := f1JetExp N X)
      (s1JetExp_inv_right N hU hUc hW1_ana hW1_id) (fun _ _ _ => rfl) x' z hz
    have h3 := s1JetProd_order_indep N hU (by omega : (0 : ℤ) ≤ N + N) (le_refl (N : ℤ))
      (s1JetAna_one N hU hUc) hEX x' z hz
    have h4 := s1JetProd_one_left N hU hUc N hEX x' z hz
    have h5 := s1JetProd_congr N hU N (N + N) (P := f1JetExp N W1) (P' := f1JetExp N W1) (fun _ _ _ => rfl) hrel x' z hz
    have h6 := s1JetProd_order_indep N hU (le_refl (N : ℤ)) (by omega : (N : ℤ) ≤ N + N)
      hEW1 hEYn x' z hz
    exact (((h4.symm.trans h3.symm).trans h2.symm).trans h1).trans (h5.trans h6)
  -- exp(X) * exp(Y) = (exp(W1) * exp(-Y)) * exp(Y) = exp(W1)
  have h1 := s1JetProd_congr N hU N N (Q := f1JetExp N Y) (Q' := f1JetExp N Y) hstepX (fun _ _ _ => rfl) x q hq
  have h2 := s1JetProd_order_indep N hU (by omega : (N : ℤ) ≤ N + N) (le_refl (N : ℤ))
    (s1JetAna_congr hEX hstepX) hEY x q hq
  have h3 := s1JetProd_assoc N hU hUc hEW1 hEYn hEY x q hq
  have h4 := s1JetProd_congr N hU N (N + N) (P := f1JetExp N W1) (P' := f1JetExp N W1)
    (fun _ _ _ => rfl) (s1JetExp_inv_left N hU hUc hY hYid) x q hq
  have h5 := s1JetProd_order_indep N hU (le_refl (N : ℤ)) (by omega : (0 : ℤ) ≤ N + N)
    hEW1 (s1JetAna_one N hU hUc) x q hq
  have h6 := s1JetProd_one_right N hU hUc N hEW1 x q hq
  exact (h1.trans ((h2.symm.trans h3).trans (h4.trans (h5.trans h6)))).symm

/-! ### Injectivity of `f1JetExp`, Reference Atlas Extension, Truncation, and Theorem F.1 -/

/-- Injectivity of `f1JetExp N` on `ε F_1 ⊗ A_N` by strong induction on the `ε`-degree `r ≤ N`. -/
private theorem s1JetExp_inj (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {A B : F1JetSym N} (hA : s1JetAna N 1 U A) (hAid : f1JetInIdeal N U A)
    (hB : s1JetAna N 1 U B) (hBid : f1JetInIdeal N U B)
    (heq : f1JetEqOn N U (f1JetExp N A) (f1JetExp N B)) :
    f1JetEqOn N U A B := by
  have hpow_below : ∀ (r : ℕ), r ≤ N →
      (∀ j < r, f1ZEqOn U (f1JetCoeff N j A) (f1JetCoeff N j B)) →
      ∀ k : ℕ, 2 ≤ k → f1ZEqOn U (f1JetCoeff N r (f1JetPow N 1 A k))
        (f1JetCoeff N r (f1JetPow N 1 B k)) := by
    intro r hrN hbelow k hk
    -- Show inductively for all m ≥ 1 and all s ≤ r (and if m ≥ 2 then s ≤ r; if m = 1 then s < r)
    have haux : ∀ (m : ℕ), ∀ (s : ℕ), s ≤ N →
        ((m = 1 ∧ s < r) ∨ (2 ≤ m ∧ s ≤ r)) →
        f1ZEqOn U (f1JetCoeff N s (f1JetPow N 1 A m)) (f1JetCoeff N s (f1JetPow N 1 B m)) := by
      intro m
      induction m with
      | zero => intro s _ hc; rcases hc with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
      | succ m ihm =>
        intro s hsN hc x q hq
        cases m with
        | zero =>
          have hsr : s < r := by rcases hc with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
          have hA1 := (s1JetEqOn_iff_coeff N).mp (s1JetProd_one_right N hU hUc 1 hA) s hsN x q hq
          have hB1 := (s1JetEqOn_iff_coeff N).mp (s1JetProd_one_right N hU hUc 1 hB) s hsN x q hq
          exact (hA1.trans (hbelow s hsr x q hq)).trans hB1.symm
        | succ m' =>
          have hsr : s ≤ r := by rcases hc with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
          change f1JetCoeff N s (f1JetProd N 1 (((m' + 1 : ℕ) : ℤ) * 1) A (f1JetPow N 1 A (m' + 1))) x q.1 q.2 =
            f1JetCoeff N s (f1JetProd N 1 (((m' + 1 : ℕ) : ℤ) * 1) B (f1JetPow N 1 B (m' + 1))) x q.1 q.2
          rw [s1JetCoeff_prod N s hsN, s1JetCoeff_prod N s hsN]
          refine Finset.sum_congr rfl fun a ha => ?_
          have has : a ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          by_cases ha0 : a = 0
          · subst ha0
            have hzA : f1ZEqOn U (f1JetCoeff N 0 A) f1ZZero := fun x' z hz => hAid x' z hz
            have hzB : f1ZEqOn U (f1JetCoeff N 0 B) f1ZZero := fun x' z hz => hBid x' z hz
            rw [s1ZProd_congr hU 1 (((m' + 1 : ℕ) : ℤ) * 1) hzA (fun _ _ _ => rfl) x q hq,
              s1ZProd_congr hU 1 (((m' + 1 : ℕ) : ℤ) * 1) hzB (fun _ _ _ => rfl) x q hq]
            have h0L := s1ZProd_smul_left 1 (((m' + 1 : ℕ) : ℤ) * 1) hU 0 (P := f1ZZero)
              (Q := f1JetCoeff N (s - 0) (f1JetPow N 1 A (m' + 1)))
              (fun i => ((s1ZIsAnalytic_zero hU hUc 1).2.2.2.1 i).1) x q hq
            have h0R := s1ZProd_smul_left 1 (((m' + 1 : ℕ) : ℤ) * 1) hU 0 (P := f1ZZero)
              (Q := f1JetCoeff N (s - 0) (f1JetPow N 1 B (m' + 1)))
              (fun i => ((s1ZIsAnalytic_zero hU hUc 1).2.2.2.1 i).1) x q hq
            have hsm : f1ZSmul 0 f1ZZero = f1ZZero := by ext p1 p2 p3; simp [f1ZSmul, f1ZZero]
            rw [hsm] at h0L h0R; simp only [f1ZSmul, zero_mul] at h0L h0R; rw [h0L, h0R]
          · by_cases hsa0 : s - a = 0
            · rw [hsa0]
              have hzA := (s1JetPow_coeff_zero_lt N 1 hU hUc hA hAid (m' + 1)).2 0 (Nat.succ_pos m') (Nat.zero_le N)
              have hzB := (s1JetPow_coeff_zero_lt N 1 hU hUc hB hBid (m' + 1)).2 0 (Nat.succ_pos m') (Nat.zero_le N)
              rw [s1ZProd_congr hU 1 (((m' + 1 : ℕ) : ℤ) * 1) (fun _ _ _ => rfl) hzA x q hq,
                s1ZProd_congr hU 1 (((m' + 1 : ℕ) : ℤ) * 1) (fun _ _ _ => rfl) hzB x q hq]
              have h0L := s1ZProd_smul_right 1 (((m' + 1 : ℕ) : ℤ) * 1) hU 0
                (P := f1JetCoeff N a A) (Q := f1ZZero)
                (fun i => ((s1ZIsAnalytic_zero hU hUc (((m' + 1 : ℕ) : ℤ) * 1)).2.2.2.1 i).1) x q hq
              have h0R := s1ZProd_smul_right 1 (((m' + 1 : ℕ) : ℤ) * 1) hU 0
                (P := f1JetCoeff N a B) (Q := f1ZZero)
                (fun i => ((s1ZIsAnalytic_zero hU hUc (((m' + 1 : ℕ) : ℤ) * 1)).2.2.2.1 i).1) x q hq
              have hsm : f1ZSmul 0 f1ZZero = f1ZZero := by ext p1 p2 p3; simp [f1ZSmul, f1ZZero]
              rw [hsm] at h0L h0R; simp only [f1ZSmul, zero_mul] at h0L h0R; rw [h0L, h0R]
            · have hcond : (m' + 1 = 1 ∧ s - a < r) ∨ (2 ≤ m' + 1 ∧ s - a ≤ r) := by
                cases m' with
                | zero => exact Or.inl ⟨rfl, by omega⟩
                | succ _ => exact Or.inr ⟨by omega, by omega⟩
              exact s1ZProd_congr hU 1 (((m' + 1 : ℕ) : ℤ) * 1) (hbelow a (by omega))
                (ihm (s - a) (by omega) hcond) x q hq
    exact haux k r hrN (Or.inr ⟨hk, le_refl r⟩)
  rw [s1JetEqOn_iff_coeff]
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hrN x q hq
    by_cases hr0 : r = 0
    · subst hr0; rw [hAid x q hq, hBid x q hq]
    · have hexp_r := (s1JetEqOn_iff_coeff N).mp heq r hrN x q hq
      have hsplit : ∀ (X : F1JetSym N), s1JetAna N 1 U X →
          f1JetCoeff N r (f1JetExp N X) x q.1 q.2 =
          f1JetCoeff N r (f1JetOne N) x q.1 q.2 + f1JetCoeff N r X x q.1 q.2 +
          ∑ k ∈ Finset.range (N + 1), if 2 ≤ k then
            ((k.factorial : ℂ))⁻¹ * f1JetCoeff N r (f1JetPow N 1 X k) x q.1 q.2 else 0 := by
        intro X hX
        unfold f1JetExp f1JetCoeff
        rw [map_sum, Polynomial.finsetSum_coeff]
        have hNpos : 1 ≤ N := by omega
        have h0in : (0 : ℕ) ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
        have h1in : (1 : ℕ) ∈ (Finset.range (N + 1)).erase 0 :=
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_range.mpr (by omega)⟩
        rw [← Finset.add_sum_erase _ _ h0in, ← Finset.add_sum_erase _ _ h1in]
        have h1eq := (s1JetEqOn_iff_coeff N).mp (s1JetProd_one_right N hU hUc 1 hX) r hrN x q hq
        have hrem : ∑ k ∈ ((Finset.range (N + 1)).erase 0).erase 1,
            (coefficientPolynomial N (((k.factorial : ℂ))⁻¹ • f1JetPow N 1 X k x q.1 q.2)).coeff r =
            ∑ k ∈ Finset.range (N + 1), if 2 ≤ k then
              ((k.factorial : ℂ))⁻¹ * f1JetCoeff N r (f1JetPow N 1 X k) x q.1 q.2 else 0 := by
          rw [← Finset.sum_erase_add _ _ h0in, ← Finset.sum_erase_add _ _ h1in]
          simp only [show ¬ (2 ≤ 0) by decide, show ¬ (2 ≤ 1) by decide, ite_false, add_zero]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk1 : k ≠ 1 := (Finset.mem_erase.mp hk).1
          have hk0 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          rw [ite_eq_left (show 2 ≤ k by omega), map_smul, Polynomial.coeff_smul, smul_eq_mul]; rfl
        rw [hrem]
        simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
        change f1JetCoeff N r (f1JetOne N) x q.1 q.2 +
          (f1JetCoeff N r (f1JetProd N 1 0 X (f1JetOne N)) x q.1 q.2 + _) = _
        rw [h1eq, add_assoc]; rfl
      rw [hsplit A hA, hsplit B hB] at hexp_r
      have hsum_eq : (∑ k ∈ Finset.range (N + 1), if 2 ≤ k then
          ((k.factorial : ℂ))⁻¹ * f1JetCoeff N r (f1JetPow N 1 A k) x q.1 q.2 else 0) =
          ∑ k ∈ Finset.range (N + 1), if 2 ≤ k then
            ((k.factorial : ℂ))⁻¹ * f1JetCoeff N r (f1JetPow N 1 B k) x q.1 q.2 else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : 2 ≤ k
        · rw [ite_eq_left (hk), ite_eq_left (hk)]
          rw [hpow_below r hrN (fun j hj => ih j hj (by omega)) k hk x q hq]
        · rw [ite_eq_right (fun h => absurd h hk), ite_eq_right (fun h => absurd h hk)]
      rw [hsum_eq] at hexp_r
      exact add_left_cancel (add_right_cancel hexp_r)

end S1JetBch

private theorem s1JetExtend_congr (N : ℕ) {D_src D_tgt : Set F1PhasePt}
    {φ0 : F1ZSym → F1ZSym} {E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hφ : f1IsLocalOpMap D_src D_tgt φ0 E0) {P Q : F1JetSym N} (hPQ : f1JetEqOn N D_src P Q) :
    f1JetEqOn N D_tgt (f1JetExtend N φ0 P) (f1JetExtend N φ0 Q) := by
  rw [s1JetEqOn_iff_coeff]
  intro r hr
  rw [s1JetCoeff_extend N r hr, s1JetCoeff_extend N r hr]
  exact hφ.1 _ _ ((s1JetEqOn_iff_coeff N).mp hPQ r hr)

private theorem s1JetExtend_ana (N : ℕ) (m : ℤ) {D_src D_tgt : Set F1PhasePt}
    {φ0 : F1ZSym → F1ZSym} {E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hφ : f1IsLocalOpMap D_src D_tgt φ0 E0) {P : F1JetSym N} (hP : s1JetAna N m D_src P) :
    s1JetAna N m D_tgt (f1JetExtend N φ0 P) := by
  intro r hr
  rw [s1JetCoeff_extend N r hr]
  exact (hφ.2.2.2.2.1 m _ (hP r hr)).1

private theorem s1JetExtend_ideal (N : ℕ) {D_src D_tgt : Set F1PhasePt}
    {φ0 : F1ZSym → F1ZSym} {E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hφ : f1IsLocalOpMap D_src D_tgt φ0 E0) {P : F1JetSym N} (hPid : f1JetInIdeal N D_src P) :
    f1JetInIdeal N D_tgt (f1JetExtend N φ0 P) := by
  have h0 : f1ZEqOn D_tgt (φ0 f1ZZero) f1ZZero := by
    have hsm : f1ZZero = f1ZSmul 0 f1ZOne := by ext d y p; simp [f1ZZero, f1ZSmul]
    intro d q hq
    rw [hsm, hφ.2.2.2.1 0 f1ZOne d q hq]
    simp [f1ZSmul]
  intro d q hq
  rw [s1JetCoeff_extend N 0 (Nat.zero_le N)]
  have heq : f1ZEqOn D_src (f1JetCoeff N 0 P) f1ZZero := fun x z hz => hPid x z hz
  exact (hφ.1 _ _ heq d q hq).trans (h0 d q hq)

private theorem s1JetExtend_one (N : ℕ) {D_src D_tgt : Set F1PhasePt}
    {φ0 : F1ZSym → F1ZSym} {E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hφ : f1IsLocalOpMap D_src D_tgt φ0 E0) :
    f1JetEqOn N D_tgt (f1JetExtend N φ0 (f1JetOne N)) (f1JetOne N) := by
  have h0 : f1ZEqOn D_tgt (φ0 f1ZZero) f1ZZero := by
    have hsm : f1ZZero = f1ZSmul 0 f1ZOne := by ext d y p; simp [f1ZZero, f1ZSmul]
    intro d q hq; rw [hsm, hφ.2.2.2.1 0 f1ZOne d q hq]; simp [f1ZSmul]
  rw [s1JetEqOn_iff_coeff]
  intro r hr
  rw [s1JetCoeff_extend N r hr, s1JetCoeff_one N r hr]
  split_ifs
  · exact hφ.2.1
  · exact h0

private theorem s1JetExtend_neg (N : ℕ) {D_src D_tgt : Set F1PhasePt}
    {φ0 : F1ZSym → F1ZSym} {E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hφ : f1IsLocalOpMap D_src D_tgt φ0 E0) (P : F1JetSym N) :
    f1JetEqOn N D_tgt (f1JetExtend N φ0 (f1JetNeg N P)) (f1JetNeg N (f1JetExtend N φ0 P)) := by
  rw [s1JetEqOn_iff_coeff]
  intro r hr
  rw [s1JetCoeff_extend N r hr, s1JetCoeff_neg, s1JetCoeff_neg, s1JetCoeff_extend N r hr]
  exact hφ.2.2.2.1 (-1) _

private theorem s1JetExtend_prod (N : ℕ) {D_src D_tgt : Set F1PhasePt}
    {φ0 : F1ZSym → F1ZSym} {E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hφ : f1IsLocalOpMap D_src D_tgt φ0 E0) {m n : ℤ} {P Q : F1JetSym N}
    (hP : s1JetAna N m D_src P) (hQ : s1JetAna N n D_src Q) :
    f1JetEqOn N D_tgt (f1JetExtend N φ0 (f1JetProd N m n P Q))
      (f1JetProd N m n (f1JetExtend N φ0 P) (f1JetExtend N φ0 Q)) := by
  have hsum : ∀ {ι : Type} (s : Finset ι) (F : ι → F1ZSym),
      f1ZEqOn D_tgt (φ0 (fun d y p => ∑ a ∈ s, F a d y p))
        (fun d y p => ∑ a ∈ s, φ0 (F a) d y p) := by
    intro ι s F
    classical
    induction s using Finset.induction_on with
    | empty =>
      have h0 : f1ZEqOn D_tgt (φ0 f1ZZero) f1ZZero := by
        have hsm : f1ZZero = f1ZSmul 0 f1ZOne := by ext d y p; simp [f1ZZero, f1ZSmul]
        intro d q hq; rw [hsm, hφ.2.2.2.1 0 f1ZOne d q hq]; simp [f1ZSmul]
      intro d q hq
      have h1 : (fun d' y' p' => ∑ b ∈ (∅ : Finset ι), F b d' y' p') = f1ZZero := by
        ext d' y' p'; simp [f1ZZero]
      rw [h1]; simpa [f1ZZero] using h0 d q hq
    | insert a s ha ih =>
      intro d q hq
      have h1 : (fun d' y' p' => ∑ b ∈ insert a s, F b d' y' p') =
          f1ZAdd (F a) (fun d' y' p' => ∑ b ∈ s, F b d' y' p') := by
        ext d' y' p'; exact Finset.sum_insert ha
      rw [h1, hφ.2.2.1 _ _ d q hq]
      dsimp only
      rw [Finset.sum_insert ha]
      change φ0 (F a) d q.1 q.2 + φ0 (fun d' y' p' => ∑ b ∈ s, F b d' y' p') d q.1 q.2 = _
      rw [ih d q hq]
  rw [s1JetEqOn_iff_coeff]
  intro r hr d q hq
  rw [s1JetCoeff_extend N r hr, s1JetCoeff_prod N r hr, s1JetCoeff_prod N r hr,
    hsum (Finset.range (r + 1)) _ d q hq]
  refine Finset.sum_congr rfl fun a ha => ?_
  have haN : a ≤ N := by have := Finset.mem_range.mp ha; omega
  rw [s1JetCoeff_extend N a haN, s1JetCoeff_extend N (r - a) (by omega)]
  exact hφ.2.2.2.2.2.1 m n _ _ (hP a haN) (hQ (r - a) (by omega)) d q hq

private theorem s1JetExtend_adjoint (N : ℕ) {D_src D_tgt : Set F1PhasePt}
    {φ0 : F1ZSym → F1ZSym} {E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hφ : f1IsLocalOpMap D_src D_tgt φ0 E0) {m : ℤ} {P : F1JetSym N} (hP : s1JetAna N m D_src P) :
    f1JetEqOn N D_tgt (f1JetExtend N φ0 (f1JetAdjoint N m P))
      (f1JetAdjoint N m (f1JetExtend N φ0 P)) := by
  rw [s1JetEqOn_iff_coeff]
  intro r hr
  rw [s1JetCoeff_extend N r hr, s1JetCoeff_adjoint N r hr, s1JetCoeff_adjoint N r hr,
    s1JetCoeff_extend N r hr]
  exact hφ.2.2.2.2.2.2 m _ (hP r hr)

section S1JetBch

variable [hLoc : Fact T_f_1_local_model_v1]

private theorem s1JetExtend_pow (N : ℕ) {D_src D_tgt : Set F1PhasePt} (hDsrc : IsOpen D_src)
    (hDsrcC : f1IsConic D_src) (hDtgt : IsOpen D_tgt)
    {φ0 : F1ZSym → F1ZSym} {E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hφ : f1IsLocalOpMap D_src D_tgt φ0 E0) {B : F1JetSym N}
    (hB : s1JetAna N 1 D_src B) (hBid : f1JetInIdeal N D_src B) (k : ℕ) :
    f1JetEqOn N D_tgt (f1JetExtend N φ0 (f1JetPow N 1 B k))
      (f1JetPow N 1 (f1JetExtend N φ0 B) k) := by
  induction k with
  | zero => exact s1JetExtend_one N hφ
  | succ k ih =>
    intro d q hq
    change f1JetExtend N φ0 (f1JetProd N 1 ((k : ℤ) * 1) B (f1JetPow N 1 B k)) d q.1 q.2 = _
    rw [s1JetExtend_prod N hφ hB (s1JetPow_coeff_zero_lt N 1 hDsrc hDsrcC hB hBid k).1 d q hq]
    exact s1JetProd_congr N hDtgt 1 ((k : ℤ) * 1) (fun _ _ _ => rfl) ih d q hq

private theorem s1JetExtend_exp (N : ℕ) {D_src D_tgt : Set F1PhasePt} (hDsrc : IsOpen D_src)
    (hDsrcC : f1IsConic D_src) (hDtgt : IsOpen D_tgt)
    {φ0 : F1ZSym → F1ZSym} {E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hφ : f1IsLocalOpMap D_src D_tgt φ0 E0) {B : F1JetSym N}
    (hB : s1JetAna N 1 D_src B) (hBid : f1JetInIdeal N D_src B) :
    f1JetEqOn N D_tgt (f1JetExtend N φ0 (f1JetExp N B))
      (f1JetExp N (f1JetExtend N φ0 B)) := by
  have hsum : ∀ {ι : Type} (s : Finset ι) (F : ι → F1ZSym),
      f1ZEqOn D_tgt (φ0 (fun d y p => ∑ a ∈ s, F a d y p))
        (fun d y p => ∑ a ∈ s, φ0 (F a) d y p) := by
    intro ι s F; classical
    induction s using Finset.induction_on with
    | empty =>
      have h0 : f1ZEqOn D_tgt (φ0 f1ZZero) f1ZZero := by
        have hsm : f1ZZero = f1ZSmul 0 f1ZOne := by ext d y p; simp [f1ZZero, f1ZSmul]
        intro d q hq; rw [hsm, hφ.2.2.2.1 0 f1ZOne d q hq]; simp [f1ZSmul]
      intro d q hq
      have h1 : (fun d' y' p' => ∑ b ∈ (∅ : Finset ι), F b d' y' p') = f1ZZero := by
        ext d' y' p'; simp [f1ZZero]
      rw [h1]; simpa [f1ZZero] using h0 d q hq
    | insert a s ha ih =>
      intro d q hq
      have h1 : (fun d' y' p' => ∑ b ∈ insert a s, F b d' y' p') =
          f1ZAdd (F a) (fun d' y' p' => ∑ b ∈ s, F b d' y' p') := by
        ext d' y' p'; exact Finset.sum_insert ha
      rw [h1, hφ.2.2.1 _ _ d q hq]
      dsimp only
      rw [Finset.sum_insert ha]
      change φ0 (F a) d q.1 q.2 + φ0 (fun d' y' p' => ∑ b ∈ s, F b d' y' p') d q.1 q.2 = _
      rw [ih d q hq]
  rw [s1JetEqOn_iff_coeff]
  intro r hr d q hq
  rw [s1JetCoeff_extend N r hr]
  have hL : f1JetCoeff N r (f1JetExp N B) = fun x y p => ∑ k ∈ Finset.range (N + 1),
      f1ZSmul (((k.factorial : ℂ))⁻¹) (f1JetCoeff N r (f1JetPow N 1 B k)) x y p := by
    ext x y p; unfold f1JetExp f1JetCoeff; rw [map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun k _ => by rw [map_smul, Polynomial.coeff_smul, smul_eq_mul]; rfl
  have hR : f1JetCoeff N r (f1JetExp N (f1JetExtend N φ0 B)) d q.1 q.2 =
      ∑ k ∈ Finset.range (N + 1),
        (((k.factorial : ℂ))⁻¹) * f1JetCoeff N r (f1JetPow N 1 (f1JetExtend N φ0 B) k) d q.1 q.2 := by
    unfold f1JetExp f1JetCoeff; rw [map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun k _ => by rw [map_smul, Polynomial.coeff_smul, smul_eq_mul]
  rw [hL, hsum (Finset.range (N + 1)) _ d q hq, hR]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hφ.2.2.2.1 _ _ d q hq]
  change (((k.factorial : ℂ))⁻¹) * φ0 (f1JetCoeff N r (f1JetPow N 1 B k)) d q.1 q.2 = _
  have hpk := (s1JetEqOn_iff_coeff N).mp (s1JetExtend_pow N hDsrc hDsrcC hDtgt hφ hB hBid k) r hr d q hq
  rw [s1JetCoeff_extend N r hr] at hpk
  rw [hpk]

end S1JetBch

private theorem s1JetExtend_principal (N : ℕ) (m : ℤ) {D_src D_tgt : Set F1PhasePt}
    {φ0 : F1ZSym → F1ZSym} {E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hφ : f1IsLocalOpMap D_src D_tgt φ0 E0) {P : F1JetSym N} (hP : s1JetAna N m D_src P)
    {q : F1PhasePt} (hq : q ∈ D_tgt) :
    f1JetPrincipal N m (f1JetExtend N φ0 P) q = f1JetExtendScalar N E0 (f1JetPrincipal N m P) q := by
  unfold f1JetPrincipal f1JetExtend f1JetOfCoeffs f1JetExtendScalar
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  congr 1
  exact (hφ.2.2.2.2.1 m _ (hP k hkN)).2 q hq

/-- Truncation `N + 1 → N` commutes with product, negation, extension, powers, exponential,
overlap maps, and triple units. -/
private theorem s1JetTrunc_one (N : ℕ) : f1JetTrunc N (f1JetOne (N + 1)) = f1JetOne N := by
  have h : f1JetEqOn N Set.univ (f1JetTrunc N (f1JetOne (N + 1))) (f1JetOne N) := by
    rw [s1JetEqOn_iff_coeff]; intro r hr
    rw [s1JetCoeff_trunc N r hr, s1JetCoeff_one (N + 1) r (by omega), s1JetCoeff_one N r hr]
    intro _ _ _; rfl
  ext d y p; exact h d (y, p) trivial

private theorem s1JetTrunc_neg (N : ℕ) (P : F1JetSym (N + 1)) :
    f1JetTrunc N (f1JetNeg (N + 1) P) = f1JetNeg N (f1JetTrunc N P) := by
  ext d y p; unfold f1JetTrunc f1JetNeg; dsimp only
  rw [s1JetScalarTrunc_eq_restriction, s1JetScalarTrunc_eq_restriction, map_neg]

private theorem s1JetTrunc_extend (N : ℕ) (φ0 : F1ZSym → F1ZSym) (P : F1JetSym (N + 1)) :
    f1JetTrunc N (f1JetExtend (N + 1) φ0 P) = f1JetExtend N φ0 (f1JetTrunc N P) := by
  have h : f1JetEqOn N Set.univ (f1JetTrunc N (f1JetExtend (N + 1) φ0 P))
      (f1JetExtend N φ0 (f1JetTrunc N P)) := by
    rw [s1JetEqOn_iff_coeff]; intro r hr
    rw [s1JetCoeff_trunc N r hr, s1JetCoeff_extend (N + 1) r (by omega),
      s1JetCoeff_extend N r hr, s1JetCoeff_trunc N r hr]
    intro _ _ _; rfl
  ext d y p; exact h d (y, p) trivial

private theorem s1JetTrunc_prod (N : ℕ) (m n : ℤ) (P Q : F1JetSym (N + 1)) :
    f1JetTrunc N (f1JetProd (N + 1) m n P Q) =
      f1JetProd N m n (f1JetTrunc N P) (f1JetTrunc N Q) := by
  have h : f1JetEqOn N Set.univ (f1JetTrunc N (f1JetProd (N + 1) m n P Q))
      (f1JetProd N m n (f1JetTrunc N P) (f1JetTrunc N Q)) := by
    rw [s1JetEqOn_iff_coeff]; intro r hr d q _
    rw [s1JetCoeff_trunc N r hr, s1JetCoeff_prod (N + 1) r (by omega), s1JetCoeff_prod N r hr]
    refine Finset.sum_congr rfl fun a ha => ?_
    have haN : a ≤ N := by have := Finset.mem_range.mp ha; omega
    rw [s1JetCoeff_trunc N a haN, s1JetCoeff_trunc N (r - a) (by omega)]
  ext d y p; exact h d (y, p) trivial

private theorem s1JetTrunc_pow (N : ℕ) (m : ℤ) (B : F1JetSym (N + 1)) (k : ℕ) :
    f1JetTrunc N (f1JetPow (N + 1) m B k) = f1JetPow N m (f1JetTrunc N B) k := by
  induction k with
  | zero => exact s1JetTrunc_one N
  | succ k ih =>
    change f1JetTrunc N (f1JetProd (N + 1) m ((k : ℤ) * m) B (f1JetPow (N + 1) m B k)) = _
    rw [s1JetTrunc_prod, ih]; rfl

section S1JetBch

variable [hLoc : Fact T_f_1_local_model_v1]

private theorem s1JetTrunc_exp (N : ℕ) {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    {B : F1JetSym (N + 1)} (hB : s1JetAna (N + 1) 1 U B) (hBid : f1JetInIdeal (N + 1) U B) :
    f1JetEqOn N U (f1JetTrunc N (f1JetExp (N + 1) B)) (f1JetExp N (f1JetTrunc N B)) := by
  intro d q hq
  unfold f1JetTrunc f1JetExp
  rw [s1JetScalarTrunc_eq_restriction, map_sum, Finset.sum_range_succ]
  have htop : Amplitude.restriction N ((((N + 1).factorial : ℂ))⁻¹ •
      f1JetPow (N + 1) 1 B (N + 1) d q.1 q.2) = 0 := by
    rw [map_smul, ← s1JetScalarTrunc_eq_restriction]
    have h0 : f1JetEqOn N U (f1JetTrunc N (f1JetPow (N + 1) 1 B (N + 1))) (fun _ _ _ => 0) := by
      rw [s1JetEqOn_iff_coeff]; intro r hr x z hz
      have hz0 : f1JetCoeff N r (fun _ _ _ => 0) x z.1 z.2 = 0 := by unfold f1JetCoeff; simp
      rw [hz0, s1JetCoeff_trunc N r hr]
      exact (s1JetPow_coeff_zero_lt (N + 1) 1 hU hUc hB hBid (N + 1)).2 r (by omega) (by omega) x z hz
    change ((((N + 1).factorial : ℂ))⁻¹) • f1JetTrunc N (f1JetPow (N + 1) 1 B (N + 1)) d q.1 q.2 = 0
    rw [h0 d q hq, smul_zero]
  rw [htop, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, ← s1JetScalarTrunc_eq_restriction]
  change (((k.factorial : ℂ))⁻¹) • f1JetTrunc N (f1JetPow (N + 1) 1 B k) d q.1 q.2 = _
  rw [s1JetTrunc_pow]; rfl

end S1JetBch

/-- Proof of `T_f_1_jet_bch_v1` from `T_f_1_local_model_v1`. -/
theorem S_f_1_jet_bch_v1_v1 (hLoc : T_f_1_local_model_v1) : T_f_1_jet_bch_v1 := by
  have : Fact T_f_1_local_model_v1 := ⟨hLoc⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨fun N U hU m n P P' Q Q' hP hQ => s1JetProd_congr N hU m n hP hQ,
      fun N U hU m m' n n' hm hn P Q hP hQ => s1JetProd_order_indep N hU hm hn hP hQ,
      fun N U hU hUc m n l P Q R hP hQ hR => s1JetProd_assoc N hU hUc hP hQ hR,
      fun N U hU hUc m P hP => s1JetProd_one_left N hU hUc m hP,
      fun N U hU hUc m P hP => s1JetProd_one_right N hU hUc m hP,
      fun N U hU hUc m n Q => s1JetProd_zero_left N hU hUc m n Q,
      fun N U hU hUc m n P Q hP hQ => s1JetAdjoint_prod N hU hUc hP hQ,
      fun N m n U hU hUc P Q hP hQ => s1JetAna_prod hU hUc hP hQ,
      fun N m U P hP => s1JetAna_adjoint hP,
      fun N U hU hUc => s1JetAna_one N hU hUc,
      fun ι s N m U hU hUc F hF => s1JetAna_finset_sum s N m hU hUc F hF⟩
  · exact ⟨fun N m U hU hUc B hB hBid => s1JetPow_coeff_zero_lt N m hU hUc hB hBid,
      fun N m hm U hU hUc B hB hBid => s1JetPow_add N m hm hU hUc hB hBid,
      fun N U hU hUc B hB hBid => s1JetExp_ana N hU hUc hB hBid,
      fun N U hU hUc B hB hBid => s1JetExp_inv_right N hU hUc hB hBid,
      fun N U hU hUc B hB hBid => s1JetExp_inv_left N hU hUc hB hBid,
      fun N U hU hUc B hB hBid => s1JetExp_adjoint N hU hUc hB hBid⟩
  · exact ⟨fun N m U hU hUc B P hB hBid hP =>
        ⟨fun k => s1JetAdStep_iter_ana N m hU hUc hB hBid hP k,
         s1JetAd_eq_expAd N m hU hUc hB hBid hP⟩,
      fun N U hU hUc X Y hX hXid hY hYid => s1JetBCH_exists N hU hUc hX hXid hY hYid,
      fun N U hU hUc A B hA hAid hB hBid heq => s1JetExp_inj N hU hUc hA hAid hB hBid heq⟩
  · exact ⟨fun N D_src D_tgt φ0 E0 hφ =>
        ⟨fun P Q hPQ => s1JetExtend_congr N hφ hPQ,
         fun m P hP => s1JetExtend_ana N m hφ hP,
         fun P hPid => s1JetExtend_ideal N hφ hPid,
         s1JetExtend_one N hφ,
         fun P => s1JetExtend_neg N hφ P,
         fun m n P Q hP hQ => s1JetExtend_prod N hφ hP hQ,
         fun m P hP => s1JetExtend_adjoint N hφ hP,
         fun B hB hBid => s1JetExtend_exp N (hB 0 (Nat.zero_le N)).2.1 (hB 0 (Nat.zero_le N)).2.2.1 ((hφ.2.2.2.2.1 1 _ (hB 0 (Nat.zero_le N))).1).2.1 hφ hB hBid,
         fun m P hP q hq => s1JetExtend_principal N m hφ hP hq⟩,
      fun N P => s1JetTrunc_neg N P,
      fun N φ0 P => s1JetTrunc_extend N φ0 P,
      fun N m n P Q => s1JetTrunc_prod N m n P Q,
      fun N U hU hUc B hB hBid => s1JetTrunc_exp N hU hUc hB hBid⟩

end ProjectiveTwistorEinsteinGerms.Cards
