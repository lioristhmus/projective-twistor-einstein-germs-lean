module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Tactic.Ring
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_f7_adjacent_vertex_clock_unit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter Amplitude
open scoped Topology BigOperators

private theorem to_of_drop (m : ℤ) (P : F1DropSym) :
    f1ToDrop m (f1OfDrop m P) = P := by
  ext r y p
  unfold f1ToDrop f1OfDrop
  rw [ite_eq_left (by omega : m-(r : ℤ) ≤ m),
    show (m - (m - (r : ℤ))).toNat = r by omega]

private theorem skew_congr (hF1 : T_f_1_local_model_v1) {U : Set F1PhasePt}
    (ho : IsOpen U) (hc : f1IsConic U) {H₁ H₂ : F1PhasePt → ℂ} (hH : EqOn H₁ H₂ U) :
    f1ZEqOn U (f1OfDrop 1 (f1SkewLift H₁)) (f1OfDrop 1 (f1SkewLift H₂)) := by
  let P₁ := f1OfDrop 1 (f1DropQ0 H₁)
  let P₂ := f1OfDrop 1 (f1DropQ0 H₂)
  have hP : f1ZEqOn U P₁ P₂ := by
    intro d q hq
    by_cases h : d ≤ 1
    · simp [P₁,P₂,f1OfDrop,f1DropQ0,h,hH hq]
    · simp [P₁,P₂,f1OfDrop,h]
  have hS := hF1.2.2.2.2.2.2.2.2.2.2.2.2.1 U ho hc 1 P₁ P₂ hP
  intro d q hq
  by_cases h : d ≤ 1
  · have hP' := hP d q hq
    dsimp only [P₁,P₂,f1OfDrop] at hP'
    rw [ite_eq_left h,ite_eq_left h] at hP'
    have hS' := hS d q hq
    unfold f1ZAdjoint at hS'
    dsimp only [P₁,P₂] at hS'
    simp only [to_of_drop,f1OfDrop,h,↓reduceIte] at hS'
    unfold f1OfDrop f1SkewLift
    rw [ite_eq_left h,ite_eq_left h,hP',hS']
  · simp [f1OfDrop,h]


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

private theorem adjoint_independent (hF1 : T_f_1_local_model_v1) {N : ℕ}
    {U : Set F1PhasePt} (ho : IsOpen U) (hc : f1IsConic U) {P : F1JetSym N} {m m' : ℤ}
    (hmm : m ≤ m') (hP : ∀ n ≤ N, f1ZIsAnalytic m U (f1JetCoeff N n P)) :
    f1JetEqOn N U (f1JetAdjoint N m' P) (f1JetAdjoint N m P) := by
  refine (s7JetEqOn_iff_coeff N U _ _).mpr ?_
  intro n hn d q hq
  unfold f1JetAdjoint
  rw [s7JetCoeff_ofCoeffs N n hn,s7JetCoeff_ofCoeffs N n hn]
  exact hF1.2.2.2.2.2.2.2.2.2.1.2.1 U ho hc m m' hmm _ (hP n hn).1 d q hq

private theorem adjoint_congr (hF1 : T_f_1_local_model_v1) {N : ℕ}
    {U : Set F1PhasePt} (ho : IsOpen U) (hc : f1IsConic U) {P Q : F1JetSym N} (m : ℤ)
    (hPQ : f1JetEqOn N U P Q) :
    f1JetEqOn N U (f1JetAdjoint N m P) (f1JetAdjoint N m Q) := by
  refine (s7JetEqOn_iff_coeff N U _ _).mpr ?_
  intro n hn d q hq
  unfold f1JetAdjoint
  rw [s7JetCoeff_ofCoeffs N n hn,s7JetCoeff_ofCoeffs N n hn]
  exact hF1.2.2.2.2.2.2.2.2.2.2.2.2.1 U ho hc m _ _
    ((s7JetEqOn_iff_coeff N U _ _).mp hPQ n hn) d q hq

private theorem vertex_analyticAt_deriv {f : ℂ → ℂ} {c : ℂ} (hf : AnalyticAt ℂ f c) :
    AnalyticAt ℂ (deriv f) c := by
  have h1 : AnalyticAt ℂ (fun z => fderiv ℂ f z (1 : ℂ)) c :=
    ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).analyticAt (fderiv ℂ f c)).comp hf.fderiv
  refine h1.congr ?_
  filter_upwards [hf.eventually_analyticAt] with z hfz
  have h := hfz.differentiableAt.hasDerivAt.hasFDerivAt.fderiv
  rw [h]
  simp

private theorem vertex_iteratedDeriv_fun_add {f g : ℂ → ℂ} {c : ℂ}
    (hf : AnalyticAt ℂ f c) (hg : AnalyticAt ℂ g c) :
    ∀ k : ℕ, iteratedDeriv k (fun z => f z + g z) c = iteratedDeriv k f c + iteratedDeriv k g c := by
  intro k
  induction k generalizing f g with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ']
    have hev : deriv (fun z => f z + g z) =ᶠ[𝓝 c] (fun z => deriv f z + deriv g z) := by
      filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with z hfz hgz
      exact deriv_fun_add hfz.differentiableAt hgz.differentiableAt
    rw [hev.iteratedDeriv_eq]
    exact ih (vertex_analyticAt_deriv hf) (vertex_analyticAt_deriv hg)

private theorem vertex_iteratedDeriv_id_mul (k : ℕ) :
    ∀ {f : ℂ → ℂ}, AnalyticAt ℂ f 0 →
      iteratedDeriv (k + 1) (fun z : ℂ => z * f z) 0 = ((k + 1 : ℕ) : ℂ) * iteratedDeriv k f 0 := by
  induction k with
  | zero =>
    intro f hf
    rw [iteratedDeriv_one, iteratedDeriv_zero]
    have hd : HasDerivAt (fun z : ℂ => z * f z) (1 * f 0 + 0 * deriv f 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).fun_mul hf.differentiableAt.hasDerivAt
    rw [hd.deriv]
    simp
  | succ k ih =>
    intro f hf
    rw [iteratedDeriv_succ' (n := k + 1)]
    have hev : deriv (fun z : ℂ => z * f z) =ᶠ[𝓝 (0 : ℂ)] (fun z => f z + z * deriv f z) := by
      filter_upwards [hf.eventually_analyticAt] with z hfz
      have hd : HasDerivAt (fun w : ℂ => w * f w) (1 * f z + z * deriv f z) z :=
        (hasDerivAt_id z).fun_mul hfz.differentiableAt.hasDerivAt
      simpa only [one_mul] using hd.deriv
    have hid : AnalyticAt ℂ (fun z : ℂ => z) 0 := analyticAt_id (𝕜 := ℂ)
    rw [hev.iteratedDeriv_eq,
      vertex_iteratedDeriv_fun_add hf (hid.fun_mul (vertex_analyticAt_deriv hf)),
      ih (vertex_analyticAt_deriv hf), ← iteratedDeriv_succ']
    push_cast
    ring

private theorem vertexCoeff_trunc (N k : ℕ) (hk : k ≤ N) (P : F1JetSym (N + 1)) :
    f1JetCoeff N k (f1JetTrunc N P) = f1JetCoeff (N + 1) k P := by
  ext d y p
  unfold f1JetCoeff f1JetTrunc f1JetScalarTrunc
  rw [s7CoeffPoly_sum_param, Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [hjk.symm]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot

private theorem vertexCoeff_id_mul {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    ampTaylorCoeff (fun z => z * f z) (k + 1) = ampTaylorCoeff f k := by
  unfold ampTaylorCoeff
  rw [vertex_iteratedDeriv_id_mul k hf, Nat.factorial_succ, Nat.cast_mul]
  have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  simp only [smul_eq_mul]
  rw [mul_inv_rev, mul_assoc, ← mul_assoc ((↑(k+1) : ℂ))⁻¹, inv_mul_cancel₀ hk, one_mul]

set_option maxHeartbeats 1100000 in
theorem S_9_7_f7_adjacent_vertex_clock_unit_v1_v1 (hF1 : T_f_1_local_model_v1) (hCal : T_5_ft14_step_jet_calculus_v1) :
    T_9_7_f7_adjacent_vertex_clock_unit_v1 := by
  intro N U H H' ho hc hAn hClock bV V V' hVA
  let b := bV H
  let b' := bV H'
  have hbb (k : ℕ) (hk : k < N) : f1ZEqOn U (b' k) (b k) := by
    apply skew_congr hF1 ho hc
    intro w hw
    have hx := (hCal.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 N _ _).mp (hClock w hw) (k + 1) (by omega)
    rwa [vertexCoeff_id_mul (hAn w hw).1, vertexCoeff_id_mul (hAn w hw).2, eq_comm] at hx
  have hProd := hF1.2.2.2.2.2.2.2.2.2.2.2.1 U ho
  have hCoeff (n : ℕ) : n ≤ N → f1ZEqOn U (f4FiniteFundCoeff b' n) (f4FiniteFundCoeff b n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      cases n with
      | zero => intro d q hq; rw [f4FiniteFundCoeff,f4FiniteFundCoeff]
      | succ n =>
        intro d q hq
        rw [f4FiniteFundCoeff,f4FiniteFundCoeff]
        unfold f1ZSmul
        dsimp only
        apply congrArg (fun x : ℂ => ((↑(n+1) : ℂ))⁻¹ * x)
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hk' := Finset.mem_range.mp hk
        exact hProd 1 (n-k : ℕ) (b' k) (b k) (f4FiniteFundCoeff b' (n-k)) (f4FiniteFundCoeff b (n-k))
          (hbb k (by omega)) (ih (n-k) (by omega) (by omega)) d q hq
  have hFund : f1JetEqOn N U (f1JetTrunc N (f4FiniteFundUnit (N+1) b')) (f4FiniteFundUnit N b) := by
    intro d q hq
    unfold f4FiniteFundUnit f4FiniteFundUnitAt f1JetTrunc f1JetScalarTrunc
    change ∑ k ∈ Finset.range (N+1),
      f1JetCoeff (N+1) k (f1JetOfCoeffs (N+1) fun m => f1ZSmul (1 ^ m) (f4FiniteFundCoeff b' m)) d q.1 q.2
        • parameter N ^ k = ∑ k ∈ Finset.range (N+1),
          f1ZSmul (1 ^ k) (f4FiniteFundCoeff b k) d q.1 q.2 • parameter N ^ k
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' := Finset.mem_range.mp hk
    rw [s7JetCoeff_ofCoeffs (N+1) k (by omega)]
    exact congrArg (fun x : ℂ => x • parameter N ^ k)
      (by simpa only [f1ZSmul,one_pow,one_mul] using hCoeff k (by omega) d q hq)
  refine ⟨hFund,?_⟩
  have hTrStar : f1JetTrunc N (f1JetAdjoint (N + 1) (N + 1 : ℕ) V') =
      f1JetAdjoint N (N + 1 : ℕ) (f1JetTrunc N V') := by
    ext d y p
    apply (s7JetEqOn_iff_coeff N univ _ _).mpr ?_ d (y,p) (mem_univ _)
    intro n hn e w hw
    rw [vertexCoeff_trunc N n hn]
    unfold f1JetAdjoint
    rw [s7JetCoeff_ofCoeffs (N + 1) n (by omega),s7JetCoeff_ofCoeffs N n hn,vertexCoeff_trunc N n hn]
  rw [hTrStar]
  intro d q hq
  exact (adjoint_congr hF1 ho hc (N+1 : ℕ) hFund d q hq).trans
    (adjoint_independent hF1 ho hc (by omega : (N : ℤ) ≤ (N+1 : ℕ)) hVA d q hq)

end ProjectiveTwistorEinsteinGerms.Cards

end
