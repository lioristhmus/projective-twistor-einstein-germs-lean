module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_old_triple_normalized_from_tests_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_prescribed_frame_old_edge_unit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_7_jet_equiv_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_jet_bch_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import Mathlib.Algebra.Polynomial.Eval.Coeff

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Set
open scoped BigOperators

private def s1JetAna (N : ℕ) (m : ℤ) (U : Set F1PhasePt) (P : F1JetSym N) : Prop :=
  ∀ r ≤ N, f1ZIsAnalytic m U (f1JetCoeff N r P)

private theorem clockCoeffOfCoeffs (hBasic : T_5_jet_coeff_basic)
    (N r : ℕ) (hr : r ≤ N) (b : ℕ → F1ZSym) :
    f1JetCoeff N r (f1JetOfCoeffs N b) = b r := by
  funext d y p
  let c := (Polynomial.lcoeff ℂ r).comp (coefficientPolynomial N)
  change c (∑ k ∈ Finset.range (N+1), b k d y p • parameter N ^ k) = _
  rw [map_sum c]
  rw [Finset.sum_eq_single r]
  · change jetCoeff N (b r d y p • parameter N ^ r) r = b r d y p
    rw [(hBasic N).2.1, (hBasic N).2.2.2.2.1 r r hr, ite_eq_left rfl]
    simp
  · intro k hk hkr
    have hkN : k ≤ N := by have := Finset.mem_range.mp hk; omega
    change jetCoeff N (b k d y p • parameter N ^ k) r = 0
    rw [(hBasic N).2.1, (hBasic N).2.2.2.2.1 k r hkN,
      ite_eq_right (Ne.symm hkr), mul_zero]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

private theorem vertexOfCoeffs (N : ℕ) (P : F1JetSym N) :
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
    rw [← vertexOfCoeffs N P, ← vertexOfCoeffs N Q]
    unfold f1JetOfCoeffs
    refine Finset.sum_congr rfl fun k hk => ?_
    dsimp only
    rw [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) d q hq]

private theorem vertexAdjoint_congr (hF1 : T_f_1_local_model_v1) (hBasic : T_5_jet_coeff_basic)
    {N : ℕ} {U : Set F1PhasePt} (ho : IsOpen U) (hc : f1IsConic U) {m : ℤ}
    {P Q : F1JetSym N} (h : f1JetEqOn N U P Q) :
    f1JetEqOn N U (f1JetAdjoint N m P) (f1JetAdjoint N m Q) := by
  have hAdj := hF1.2.2.2.2.2.2.2.2.2.2.2.2.1 U ho hc m
  refine (s1JetEqOn_iff_coeff N).2 fun k hk => ?_
  unfold f1JetAdjoint
  rw [clockCoeffOfCoeffs hBasic N k hk,clockCoeffOfCoeffs hBasic N k hk]
  exact hAdj _ _ ((s1JetEqOn_iff_coeff N).1 h k hk)

private theorem frameJetNeg (N k : ℕ) (P : F1JetSym N) (d : ℤ) (q : F1PhasePt) :
    f1JetCoeff N k (f1JetNeg N P) d q.1 q.2 = -f1JetCoeff N k P d q.1 q.2 := by
  unfold f1JetCoeff f1JetNeg
  rw [map_neg, Polynomial.coeff_neg]

private theorem frameNegSkew (hF1 : T_f_1_local_model_v1) (hBasic : T_5_jet_coeff_basic)
    {N : ℕ} {U : Set F1PhasePt} (ho : IsOpen U) (hc : f1IsConic U) (X : F1JetSym N)
    (hX : s1JetAna N 1 U X) (hXI : f1JetInIdeal N U X)
    (hXS : f1JetEqOn N U (f1JetAdjoint N 1 X) (f1JetNeg N X)) :
    s1JetAna N 1 U (f1JetNeg N X) ∧ f1JetInIdeal N U (f1JetNeg N X) ∧
      f1JetEqOn N U (f1JetAdjoint N 1 (f1JetNeg N X)) (f1JetNeg N (f1JetNeg N X)) := by
  have hZP := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hCoef (k : ℕ) : f1JetCoeff N k (f1JetNeg N X) = f1ZSmul (-1) (f1JetCoeff N k X) := by
    funext d y p
    rw [frameJetNeg N k X d (y,p)]
    simp [f1ZSmul]
  refine ⟨fun k hk => ?_,fun d q hq => ?_,?_⟩
  · rw [hCoef k]
    exact hZA.2.2.2.2.1 U 1 (-1) _ (hX k hk)
  · rw [frameJetNeg N 0 X d q,hXI d q hq,neg_zero]
  · refine (s1JetEqOn_iff_coeff N).2 fun k hk d q hq => ?_
    rw [frameJetNeg N k _ d q]
    unfold f1JetAdjoint
    rw [clockCoeffOfCoeffs hBasic N k hk, hCoef k,
      hZP.2.2.2.2.2.2.2.2.2.2.2.2.2 1 U ho hc (-1) _ (fun j => ((hX k hk).2.2.2.1 j).1) d q hq]
    have h := (s1JetEqOn_iff_coeff N).1 hXS k hk d q hq
    unfold f1JetAdjoint at h
    rw [clockCoeffOfCoeffs hBasic N k hk] at h
    simp only [f1ZSmul,neg_one_mul,h,frameJetNeg N k X d q]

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

private theorem tripleJetZeroData (hF1 : T_f_1_local_model_v1) (hBasic : T_5_jet_coeff_basic)
    (N : ℕ) (W : Set F1PhasePt) (ho : IsOpen W) (hc : f1IsConic W) :
    let Z : F1JetSym N := fun _ _ _ => 0
    s1JetAna N 1 W Z ∧ f1JetInIdeal N W Z ∧ f1JetEqOn N W (f1JetAdjoint N 1 Z) (f1JetNeg N Z) := by
  intro Z
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hZP := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hZ (k : ℕ) : f1JetCoeff N k Z = f1ZZero := by
    funext d y p
    simp [f1JetCoeff,Z,f1ZZero]
  refine ⟨fun k _ => (hZ k).symm ▸ hZA.1 W ho hc 1,fun d q hq => ?_,?_⟩
  · rw [hZ]
    rfl
  · refine (s1JetEqOn_iff_coeff N).2 fun k hk d q hq => ?_
    rw [frameJetNeg N k Z d q]
    unfold f1JetAdjoint
    rw [clockCoeffOfCoeffs hBasic N k hk,hZ k]
    have hb := hZP.2.2.2.2.2.2.2.2.2.2.2.2.2 1 W ho hc (0 : ℂ) f1ZZero
      (fun j => ((hZA.1 W ho hc 1).2.2.2.1 j).1) d q hq
    have h0 : f1ZSmul 0 f1ZZero = f1ZZero := by funext e x z; simp [f1ZSmul,f1ZZero]
    rw [h0] at hb
    simpa [f1ZSmul,f1ZZero] using hb

set_option maxHeartbeats 1100000 in
theorem S_9_7_old_triple_normalized_from_tests_v1_v1
    (hOld : T_9_7_prescribed_frame_old_edge_unit_v1) (hEquiv : T_f_7_jet_equiv_v1)
    (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1)
    (hBasic : T_5_jet_coeff_basic) : T_9_7_old_triple_normalized_from_tests_v1 := by
  intro N U W r R Bij Bjk Bik U₂ C hU hUc hW hWc hLoc
    hBij hIij hSij hBjk hIjk hSjk hBik hIik hSik hTests
  let Z : F1JetSym N := fun _ _ _ => 0
  obtain ⟨hZA,hZI,hZS⟩ := tripleJetZeroData hF1 hBasic N W hW hWc
  obtain ⟨hNAjk,hNIjk,hNSjk⟩ := frameNegSkew hF1 hBasic hW hWc Bjk hBjk hIjk hSjk
  obtain ⟨X,hX,hXI,hXS,hXU⟩ := hOld N U W r R Bij Z (f1JetNeg N Bjk) hU hUc hW hWc hLoc
    hBij hIij hSij hZA hZI hZS hNAjk hNIjk hNSjk
  have hNegNeg : f1JetNeg N (f1JetNeg N Bjk) = Bjk := by
    funext d y p
    exact neg_neg _
  have hNegZ : f1JetNeg N Z = Z := by funext d y p; simp [f1JetNeg,Z]
  rw [hNegNeg,hNegZ] at hXU
  have hExpJK := hBCH.2.1.2.2.1 N W hW hWc Bjk hBjk hIjk
  have hOneW := hBCH.1.2.2.2.2.2.2.2.2.2.1 N W hW hWc
  have hZunit : f1JetEqOn N W (f1JetProd N N N (f1JetExp N Bjk) (f1JetExp N Z)) (f1JetExp N Bjk) := by
    intro d q hq
    rw [hBCH.1.1 N W hW N N _ _ _ _ (fun _ _ _ => rfl) (tripleExpZero hBCH N W hW hWc) d q hq,
      hBCH.1.2.1 N W hW N N 0 N le_rfl (by omega) _ _ hExpJK hOneW d q hq]
    exact hBCH.1.2.2.2.2.1 N W hW hWc N _ hExpJK d q hq
  have hExt := hBCH.2.2.2.1 N W U r R hLoc
  have hXU₂ : f1JetEqOn N U (f1JetExp N X) U₂ := fun d q hq =>
    (hXU d q hq).trans (hBCH.1.1 N U hU N N _ _ _ _ (fun _ _ _ => rfl)
      (hExt.1 _ _ hZunit) d q hq)
  let D := f4FiniteEquivUnit N U₂ Bik
  obtain ⟨hDA,hDN,hDU,_,_⟩ := hEquiv.1 N U U₂ X Bik hU hUc hX hXI hXS hXU₂ hBik hIik hSik hTests
  obtain ⟨hNAik,hNIik,_⟩ := frameNegSkew hF1 hBasic hU hUc Bik hBik hIik hSik
  have hE := hBCH.2.1.2.2.1 N U hU hUc X hX hXI
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hU₂A (k : ℕ) (hk : k ≤ N) : f1ZIsAnalytic N U (f1JetCoeff N k U₂) :=
    hZA.2.2.2.2.2.2.2.2.2.1 U N _ _ (hE k hk) ((s1JetEqOn_iff_coeff N).1 hXU₂ k hk)
  have hC : f1JetEqOn N U C D :=
    hBCH.1.2.1 N U hU N (2*N) N N (by omega) le_rfl U₂ _ hU₂A
      (hBCH.2.1.2.2.1 N U hU hUc _ hNAik hNIik)
  have hCd : f1JetEqOn N U (f1JetAdjoint N 0 C) (f1JetAdjoint N 0 D) :=
    vertexAdjoint_congr hF1 hBasic hU hUc hC
  refine ⟨fun k hk => hZA.2.2.2.2.2.2.2.2.2.1 U 0 _ _ (hDA k hk)
    (fun e q hq => ((s1JetEqOn_iff_coeff N).1 hC k hk e q hq).symm),⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact fun e he q hq => (hC e q hq).trans (hDN.1 e he q hq)
  · exact fun q hq => (hC 0 q hq).trans (hDN.2 q hq)
  · exact fun e q hq => (hBCH.1.1 N U hU 0 0 _ _ _ _ hCd hC e q hq).trans (hDU.1 e q hq)
  · exact fun e q hq => (hBCH.1.1 N U hU 0 0 _ _ _ _ hC hCd e q hq).trans (hDU.2 e q hq)

end ProjectiveTwistorEinsteinGerms.Cards

end

