module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_f7_actual_diagonal_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_k5_reference_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_jet_bch_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Amplitude
open scoped BigOperators

private theorem tripleExpZero (hBCH : T_f_1_jet_bch_v1) (N : ℕ)
    (U : Set F1PhasePt) (ho : IsOpen U) (hc : f1IsConic U) :
    f1JetEqOn N U (f1JetExp N (fun _ _ _ => 0)) (f1JetOne N) := by
  intro d q hq
  unfold f1JetExp
  rw [Finset.sum_eq_single 0]
  · simp [f1JetPow]
  · intro k _ hk
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have hZero := hBCH.1.2.2.2.2.2.1 N U ho hc 1 (k * 1)
      (f1JetPow N 1 (fun _ _ _ => 0) k) d q hq
    change _ • f1JetProd N 1 (k * 1) (fun _ _ _ => 0)
      (f1JetPow N 1 (fun _ _ _ => 0) k) d q.1 q.2 = 0
    rw [hZero,smul_zero]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ N))).elim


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

private theorem diagonalZProd_zero (m n : ℤ) (P : F1ZSym) : f1ZProd m n f1ZZero P = f1ZZero := by
  have hDP (i : Fin 3) : f1DP i (fun _ => (0 : ℂ)) = fun _ => 0 := by
    funext q
    simp [f1DP]
  have hIter (a : Fin 3 → ℕ) : f1IterP a (fun _ => (0 : ℂ)) = fun _ => 0 := by
    simp [f1IterP, Function.iterate_fixed (hDP _)]
  ext d y p
  unfold f1ZProd f1OfDrop
  split_ifs
  · unfold f1DropProd f1MultiSum
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
    dsimp only
    rw [show f1Piece (f1ToDrop m f1ZZero) r = (fun _ : F1PhasePt => (0 : ℂ)) from rfl, hIter, mul_zero, zero_mul]
  · rfl

set_option maxHeartbeats 1000000 in
theorem S_9_7_f7_actual_diagonal_comparison_v1_v1 (hRef : T_h_5_k5_reference_family_v1) (hBCH : T_f_1_jet_bch_v1) : T_9_7_f7_actual_diagonal_comparison_v1 := by
  intro N U i V isFwd B Φ Ψ ho hc hVU Z b
  have hRefId : f1JetEqOn N U (f1JetExtend N (h5K5RefOp i i) (f1JetAdjoint N N V)) (f1JetAdjoint N N V) := by
    rw [hRef.1 i]
    rw [s7JetEqOn_iff_coeff]
    intro n hn d q hq
    unfold f1JetExtend
    rw [s7JetCoeff_ofCoeffs N n hn]
    rfl
  have hD : ∀ a : ℂ, f4OrientedGen isFwd h5K5RefOp B Φ Ψ i i a = f1ZZero := by
    intro a
    unfold f4OrientedGen
    rw [ite_eq_left rfl]
  have hb : b = fun _ => f1ZZero := by
    funext n d x p
    have he : (fun a => f4OrientedGen isFwd h5K5RefOp B Φ Ψ i i a d x p) = fun _ => (0 : ℂ) :=
      funext fun a => congrArg (fun P : F1ZSym => P d x p) (hD a)
    dsimp only [b]
    rw [he]
    cases n <;> simp [f1ZZero]
  have hFund : f4FiniteFundUnit N b = f1JetOne N := by
    rw [hb]
    funext d x p
    unfold f4FiniteFundUnit f4FiniteFundUnitAt f1JetOne f1JetOfCoeffs
    refine Finset.sum_congr rfl fun k hk => ?_
    cases k with
    | zero => simp [f4FiniteFundCoeff,f1ZSmul]
    | succ k => simp [f4FiniteFundCoeff,f1ZSmul,diagonalZProd_zero,f1ZZero]
  have hz : f1JetNeg N Z = Z := by
    funext d x p
    simp [Z,f1JetNeg]
  have hE := tripleExpZero hBCH N U ho hc
  have hOneA := hBCH.1.2.2.2.2.2.2.2.2.2.1 N U ho hc
  have hCap : (0 : ℤ) ≤ N := by omega
  refine ⟨?_,?_⟩
  · intro d q hq
    exact (hE d q hq).trans ((hBCH.1.1 N U ho N N _ _ _ _ (fun _ _ _ => rfl) hRefId d q hq).trans
      (hVU.2 d q hq)).symm
  · unfold f4FiniteEquivUnit
    rw [hFund,hz]
    intro d q hq
    exact (hBCH.1.1 N U ho N N _ _ _ _ (fun _ _ _ => rfl) hE d q hq).trans
      ((hBCH.1.2.1 N U ho 0 N 0 N hCap hCap _ _ hOneA hOneA d q hq).trans
        (hBCH.1.2.2.2.1 N U ho hc 0 _ hOneA d q hq))

end ProjectiveTwistorEinsteinGerms.Cards

end
