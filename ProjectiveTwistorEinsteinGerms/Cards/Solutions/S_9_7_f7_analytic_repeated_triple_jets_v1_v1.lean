module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_f7_analytic_repeated_triple_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_analytic_triple_coordinate_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_normalized_finite_unit_coordinate_uniqueness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_amplitude_local_symbol_monoid_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_jet_bch_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Set Filter Metric
open scoped Topology BigOperators

/-- Coordinate symbol `f1ZCoordY s` is `f1ZIsAnalytic 0 U` on any conic open `U`. -/
private theorem s6CoordY_isAnalytic {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) (s : Fin 3) :
    f1ZIsAnalytic 0 U (f1ZCoordY s) := by
  refine ⟨fun d hd _ _ => by unfold f1ZCoordY f1OfDrop; rw [ite_eq_right (by omega)], hU, hUc, fun r => ?_, fun K hK _ => ?_⟩
  · have hEq : f1Piece (f1ToDrop 0 (f1ZCoordY s)) r = fun q => if r = 0 then q.1 s else 0 := by
      ext q; unfold f1Piece f1ToDrop f1ZCoordY f1OfDrop f1DropQ0
      rw [ite_eq_left (by omega : (0 : ℤ) - (r : ℤ) ≤ 0), show ((0 : ℤ) - ((0 : ℤ) - (r : ℤ))).toNat = r by omega]
    rw [hEq]
    by_cases hr : r = 0
    · subst hr; simp only [↓reduceIte]
      exact ⟨fun q _ => ((ContinuousLinearMap.proj s).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q,
        fun q _ c hc => by simp⟩
    · simp only [hr, ↓reduceIte]
      exact ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp⟩
  · obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn
      (((ContinuousLinearMap.proj s).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).continuous.continuousOn)
    refine ⟨max 0 M0, 1, le_max_left 0 M0, one_pos, fun r q hq => ?_⟩
    unfold f1ToDrop f1ZCoordY f1OfDrop f1DropQ0
    rw [ite_eq_left (by omega : (0 : ℤ) - (r : ℤ) ≤ 0), show ((0 : ℤ) - ((0 : ℤ) - (r : ℤ))).toNat = r by omega]
    by_cases hr : r = 0
    · subst hr; simp only [↓reduceIte, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
      exact le_trans (hM0 q hq) (le_max_right 0 M0)
    · simp only [hr, ↓reduceIte, norm_zero]; positivity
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



set_option maxHeartbeats 1300000 in
theorem S_9_7_f7_analytic_repeated_triple_jets_v1_v1
    (hCoords : T_9_7_analytic_triple_coordinate_jets_v1)
    (hUnique : T_9_7_normalized_finite_unit_coordinate_uniqueness_v1)
    (hMon : T_9_7_finite_amplitude_local_symbol_monoid_v1)
    (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1) : T_9_7_f7_analytic_repeated_triple_jets_v1 := by
  intro ι E _ _ N R Ω μ U O_par O O3_par O3 O4 r φ B C E_cl hμ hU hCut hDec h3 hDiag i j l he
  let W := O3 i j l
  let K := f4ParamJet N 0 (fun a => C i j l a μ)
  obtain ⟨ho,hc,hij⟩ := h3 i j l
  obtain ⟨hKA,hKN,hKU,hTest⟩ := hCoords ι E N R Ω μ U O_par O O3_par O3 O4 r φ B C E_cl hμ hU hCut hDec i j l
  obtain ⟨hOne,hProd,hAdj,G,hInst,cls,star,hClsOne,hClsMul,hClsEq,hClsAdj,hStarMul,hStarStar⟩ := hMon N W ho hc
  let _ : Monoid G := hInst
  have hStarOne : star 1 = 1 := by
    have h := hStarMul 1 (star 1)
    rw [one_mul,hStarStar,one_mul] at h
    exact h.symm
  have hAOne : f1JetEqOn N W (f1JetAdjoint N 0 (f1JetOne N)) (f1JetOne N) := by
    apply (hClsEq 0 0 _ _ (hAdj 0 _ hOne) hOne).mp
    rw [← hClsAdj 0 (f1JetOne N) hOne,hClsOne,hStarOne]
  have hOneN : f1JetIsNormalizedUnit N W (f1JetOne N) := by
    constructor
    · intro d hd w hw
      unfold f1JetOne f1JetOfCoeffs
      apply Finset.sum_eq_zero
      intro k hk
      by_cases he : k = 0
      · simp only [he, ↓reduceIte, f1ZOne, f1OfDrop, show ¬ d ≤ 0 by omega, smul_eq_zero, true_or]
      · simp [he,f1ZZero]
    · intro w hw
      unfold f1JetOne f1JetOfCoeffs
      rw [Finset.sum_eq_single 0]
      · simp [f1ZOne,f1OfDrop,f1DropOne]
      · intro n hn hne
        simp [hne,f1ZZero]
      · exact fun h => (h (Finset.mem_range.mpr (Nat.zero_lt_succ N))).elim
  have left (P : F1JetSym N) (hP : ∀ k ≤ N, f1ZIsAnalytic 0 W (f1JetCoeff N k P)) :=
    hBCH.1.2.2.2.1 N W ho hc 0 P hP
  have right (P : F1JetSym N) (hP : ∀ k ≤ N, f1ZIsAnalytic 0 W (f1JetCoeff N k P)) :=
    hBCH.1.2.2.2.2.1 N W ho hc 0 P hP
  have hOneU : f1JetIsUnitary N 0 W (f1JetOne N) := by
    constructor
    · intro d v hv
      exact (hBCH.1.1 N W ho 0 0 _ _ _ _ hAOne (fun _ _ _ => rfl) d v hv).trans (left _ hOne d v hv)
    · intro d v hv
      exact (hBCH.1.1 N W ho 0 0 _ _ _ _ (fun _ _ _ => rfl) hAOne d v hv).trans (left _ hOne d v hv)
  have loop (s : Fin 3) (a : ℂ) (ha : a ∈ ball (0 : ℂ) R) :
      f1ZEqOn W (φ i j a μ 0 (φ j l a μ 0 (φ l i a μ 0 (f1ZCoordY s)))) (f1ZCoordY s) := by
    have hY := s6CoordY_isAnalytic (hU i).1 (hU i).2 s
    have hInv := hDec.2.2.2.2.2.2.2.2.1
    intro d v hv
    rcases he with h | h | h
    · subst j
      rw [hDiag]
      exact hInv i l 0 a μ _ ha hμ hY d v (hCut i i l hv)
    · subst l
      rw [hDiag]
      exact hInv i j 0 a μ _ ha hμ hY d v (hCut i j j hv)
    · subst l
      rw [hDiag]
      exact hInv i j 0 a μ _ ha hμ hY d v (hij hv)
  apply hUnique N W K (f1JetOne N) ho hc hKA hOne hKN hOneN hKU hOneU
  intro s Y
  have hYA : ∀ k ≤ N, f1ZIsAnalytic 0 W (f1JetCoeff N k Y) := by
    intro k hk
    have he : f1JetCoeff N k Y = (if k = 0 then f1ZCoordY s else f1ZZero) := by
      ext d y p
      exact s7JetCoeff_ofCoeffs N k hk _ d y p
    rw [he]
    split_ifs
    · exact s6CoordY_isAnalytic ho hc s
    · exact hF1.2.2.2.2.2.2.2.2.2.2.1.1 W ho hc 0
  have hTest0 := s7ParamJet_congr (zero_lt_one.trans hDec.1) N (loop s)
  rw [s7ParamJet_const N 0 (f1ZCoordY s)] at hTest0
  intro d v hv
  have hAdOne : f1JetAd N 0 0 (f1JetOne N) (f1JetAdjoint N 0 (f1JetOne N)) Y d v.1 v.2 = Y d v.1 v.2 := by
    unfold f1JetAd
    exact (hBCH.1.1 N W ho 0 0 _ _ _ _ (left Y hYA) hAOne d v hv).trans (right Y hYA d v hv)
  exact ((hTest s d v hv).symm.trans (hTest0 d v hv)).trans hAdOne.symm

end ProjectiveTwistorEinsteinGerms.Cards

end
