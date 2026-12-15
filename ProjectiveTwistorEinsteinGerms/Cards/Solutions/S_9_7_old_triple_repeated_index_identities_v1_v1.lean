module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_old_triple_repeated_index_identities_v1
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


set_option maxHeartbeats 850000 in
theorem S_9_7_old_triple_repeated_index_identities_v1_v1
    (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1)
    (hBasic : T_5_jet_coeff_basic) :
    T_9_7_old_triple_repeated_index_identities_v1 := by
  intro N U V r s R B Z B_rev hoU hcU hoV hcV hR hRS hBA hBI hBS hExpRev
  let P := f1JetExp N B
  let P' := f1JetExp N (f1JetNeg N B)
  have hP : s1JetAna N N U P := hBCH.2.1.2.2.1 N U hoU hcU B hBA hBI
  obtain ⟨hBNA,hBNI,_⟩ := frameNegSkew hF1 hBasic hoU hcU B hBA hBI hBS
  have hP' : s1JetAna N N U P' := hBCH.2.1.2.2.1 N U hoU hcU _ hBNA hBNI
  have hOne : s1JetAna N 0 U (f1JetOne N) := hBCH.1.2.2.2.2.2.2.2.2.2.1 N U hoU hcU
  have hInv := hBCH.2.1.2.2.2.1 N U hoU hcU B hBA hBI
  have hExt := hBCH.2.2.2.1 N V U r R hR
  have h0 := tripleExpZero hBCH N U hoU hcU
  have h0V := tripleExpZero hBCH N V hoV hcV
  have hZNeg : f1JetNeg N Z = Z := by funext d y p; simp [f1JetNeg,Z]
  have hI : f1JetExtend N id P = P := vertexOfCoeffs N P
  have hR0 : f1JetEqOn N U (f1JetExtend N r (f1JetExp N Z)) (f1JetOne N) := by
    intro d q hq
    exact (hExt.1 _ _ h0V d q hq).trans (hExt.2.2.2.1 d q hq)
  have hRinvSym : f1JetEqOn N U (f1JetExtend N r (f1JetExtend N s P')) P' := by
    refine (s1JetEqOn_iff_coeff N).2 fun n hn => ?_
    unfold f1JetExtend
    rw [clockCoeffOfCoeffs hBasic N n hn,clockCoeffOfCoeffs hBasic N n hn]
    exact hRS N _ (hP' n hn)
  have hRinv : f1JetEqOn N U (f1JetExtend N r (f1JetExp N B_rev)) P' := by
    intro d q hq
    exact (hExt.1 _ _ hExpRev d q hq).trans (hRinvSym d q hq)
  have hL : f1JetEqOn N U (f1JetProd N N N (f1JetExp N Z) (f1JetExtend N id P)) P := by
    rw [hI]
    intro d q hq
    rw [hBCH.1.1 N U hoU N N _ _ _ _ h0 (fun _ _ _ => rfl) d q hq,
      hBCH.1.2.1 N U hoU 0 N N N (by omega) le_rfl _ _ hOne hP d q hq]
    exact hBCH.1.2.2.2.1 N U hoU hcU N _ hP d q hq
  have hRt : f1JetEqOn N U (f1JetProd N N N P (f1JetExtend N r (f1JetExp N Z))) P := by
    intro d q hq
    rw [hBCH.1.1 N U hoU N N _ _ _ _ (fun _ _ _ => rfl) hR0 d q hq,
      hBCH.1.2.1 N U hoU N N 0 N le_rfl (by omega) _ _ hP hOne d q hq]
    exact hBCH.1.2.2.2.2.1 N U hoU hcU N _ hP d q hq
  have hThird : f1JetEqOn N U (f1JetProd N N N P (f1JetExtend N r (f1JetExp N B_rev))) (f1JetOne N) := by
    intro d q hq
    exact (hBCH.1.1 N U hoU N N _ _ _ _ (fun _ _ _ => rfl) hRinv d q hq).trans (hInv d q hq)
  have hCancel (A : F1JetSym N) (hA : f1JetEqOn N U A P) :
      f1JetEqOn N U (f1JetProd N (2*N) N A P') (f1JetOne N) := by
    intro d q hq
    rw [hBCH.1.1 N U hoU (2*N) N _ _ _ _ hA (fun _ _ _ => rfl) d q hq,
      hBCH.1.2.1 N U hoU N (2*N) N N (by omega) le_rfl P P' hP hP' d q hq]
    exact hInv d q hq
  refine ⟨hCancel _ hL,hCancel _ hRt,?_⟩
  unfold f1FiniteTripleUnit
  rw [hZNeg]
  intro d q hq
  rw [hBCH.1.1 N U hoU (2*N) N _ _ _ _ hThird h0 d q hq,
    hBCH.1.2.1 N U hoU 0 (2*N) 0 N (by omega) (by omega) _ _ hOne hOne d q hq]
  exact hBCH.1.2.2.2.1 N U hoU hcU 0 _ hOne d q hq

end ProjectiveTwistorEinsteinGerms.Cards

end
