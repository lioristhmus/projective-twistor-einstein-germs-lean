module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_f7_adjacent_comparison_unit_truncation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_jet_bch_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Amplitude
open scoped BigOperators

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

private def amplitudeFiltration (N : ℕ) (U : Set F1PhasePt) (P : F1JetSym N) : Prop :=
  ∀ n ≤ N, f1ZIsAnalytic (n : ℤ) U (f1JetCoeff N n P)

private theorem fundamental_order (hF1 : T_f_1_local_model_v1) (N : ℕ)
    {U : Set F1PhasePt} (ho : IsOpen U) (hc : f1IsConic U)
    {b : ℕ → F1ZSym} (hb : ∀ k, f1ZIsAnalytic 1 U (b k)) :
    amplitudeFiltration N U (f4FiniteFundUnit N b) := by
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hB (n : ℕ) : f1ZIsAnalytic n U (f4FiniteFundCoeff b n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => simpa only [Nat.cast_zero,f4FiniteFundCoeff] using hZA.2.1 U ho hc
      | succ m =>
        rw [f4FiniteFundCoeff]
        refine hZA.2.2.2.2.1 U (m+1) _ _
          (hZA.2.2.2.2.2.2.1 ℕ (Finset.range (m+1)) U ho hc _ _ (fun k hk => ?_))
        have hmk : m-k < m+1 := by omega
        have ht := hZA.2.2.2.2.2.2.2.1 U 1 (m-k : ℕ) _ _ (hb k) (ih (m-k) hmk)
        exact hZA.2.2.1 U _ _ (by omega) _ ht
  intro n hn
  have he : f1JetCoeff N n (f4FiniteFundUnit N b) = f4FiniteFundCoeff b n := by
    ext d y p
    unfold f4FiniteFundUnit f4FiniteFundUnitAt
    rw [s7JetCoeff_ofCoeffs N n hn]
    simp [f1ZSmul]
  rw [he]
  exact hB n

private theorem vertexExp_congr (hBCH : T_f_1_jet_bch_v1) {N : ℕ} {U : Set F1PhasePt} (hU : IsOpen U)
    {A B : F1JetSym N} (hAB : f1JetEqOn N U A B) :
    f1JetEqOn N U (f1JetExp N A) (f1JetExp N B) := by
  have hPow : ∀ j : ℕ, f1JetEqOn N U (f1JetPow N 1 A j) (f1JetPow N 1 B j) := by
    intro j; induction j with
    | zero => intro _ _ _; rfl
    | succ j ih => exact hBCH.1.1 N U hU 1 (j * 1) A B _ _ hAB ih
  intro d q hq
  unfold f1JetExp
  refine Finset.sum_congr rfl fun j _ => ?_; rw [hPow j d q hq]



set_option maxHeartbeats 1300000 in
theorem S_9_7_f7_adjacent_comparison_unit_truncation_v1_v1 (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1) : T_9_7_f7_adjacent_comparison_unit_truncation_v1 := by
  intro N U b b' X X' ho hc hb hbb hXa hXi hXa' hXi' hXX'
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
  have hExp₀ := hBCH.2.2.2.2.2.2.2 N U ho hc X' hXa' hXi'
  have hExp := fun d v hv => (hExp₀ d v hv).trans (vertexExp_congr hBCH ho hXX' d v hv)
  have hFundA : ∀ k ≤ N, f1ZIsAnalytic N U (f1JetCoeff N k (f4FiniteFundUnit N b)) := by
    intro k hk
    exact hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.1 U k N (by exact_mod_cast hk) _
      (fundamental_order hF1 N ho hc hb k hk)
  have hExpA := hBCH.2.1.2.2.1 N U ho hc X hXa hXi
  have hCap : (N : ℤ) ≤ ((N + 1 : ℕ) : ℤ) := by omega
  rw [hBCH.2.2.2.2.2.2.1]
  intro d q hq
  exact (hBCH.1.1 N U ho _ _ _ _ _ _ hFund hExp d q hq).trans
    (hBCH.1.2.1 N U ho N _ N _ hCap hCap _ _ hFundA hExpA d q hq)

end ProjectiveTwistorEinsteinGerms.Cards

end
