module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_prescribed_frame_old_edge_unit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_jet_bch_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Tactic.Ring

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

set_option maxHeartbeats 1300000 in
private theorem frameSkewBCH (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1)
    (hBasic : T_5_jet_coeff_basic) (N : ℕ) (U : Set F1PhasePt)
    (hU : IsOpen U) (hUc : f1IsConic U) (X B : F1JetSym N)
    (hX_A : s1JetAna N 1 U X) (hX_id : f1JetInIdeal N U X)
    (hX_skew : f1JetEqOn N U (f1JetAdjoint N 1 X) (f1JetNeg N X))
    (hB_A : s1JetAna N 1 U B) (hB_id : f1JetInIdeal N U B)
    (hB_skew : f1JetEqOn N U (f1JetAdjoint N 1 B) (f1JetNeg N B)) :
    ∃ Z : F1JetSym N, s1JetAna N 1 U Z ∧ f1JetInIdeal N U Z ∧
      f1JetEqOn N U (f1JetAdjoint N 1 Z) (f1JetNeg N Z) ∧
      f1JetEqOn N U (f1JetExp N Z) (f1JetProd N N N (f1JetExp N X) (f1JetExp N (f1JetNeg N B))) := by
  have hJetNeg (k : ℕ) (Q : F1JetSym N) (d : ℤ) (y p : F1Coord) :=
    frameJetNeg N k Q d (y,p)
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hZP := hF1.2.2.2.2.2.2.2.2.2.2.2
  have h1b := hF1.2.1
  have hAdjZero : f1ZEqOn U (f1ZAdjoint 1 f1ZZero) f1ZZero := by
    have h := hZP.2.2.2.2.2.2.2.2.2.2.2.2.2 1 U hU hUc (0 : ℂ) f1ZZero
      (fun j => ((hZA.1 U hU hUc 1).2.2.2.1 j).1)
    have h0 : f1ZSmul 0 f1ZZero = f1ZZero := by
      funext d y p
      simp [f1ZSmul,f1ZZero]
    rw [h0] at h
    exact fun d q hq => by simpa [f1ZSmul,f1ZZero] using h d q hq
  have hNegB_A : ∀ r ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N r (f1JetNeg N B)) := fun r hr => by
    have hEq : f1JetCoeff N r (f1JetNeg N B) = f1ZSmul (-1) (f1JetCoeff N r B) := by
      ext e y p; rw [hJetNeg]; unfold f1ZSmul; ring
    rw [hEq]; exact hZA.2.2.2.2.1 U 1 (-1) _ (hB_A r hr)
  have hNegB_id : f1JetInIdeal N U (f1JetNeg N B) := fun d q hq => by rw [hJetNeg, hB_id d q hq, neg_zero]
  have hNegX_A : ∀ r ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N r (f1JetNeg N X)) := fun r hr => by
    have hEq : f1JetCoeff N r (f1JetNeg N X) = f1ZSmul (-1) (f1JetCoeff N r X) := by
      ext e y p; rw [hJetNeg]; unfold f1ZSmul; ring
    rw [hEq]; exact hZA.2.2.2.2.1 U 1 (-1) _ (hX_A r hr)
  have hNegX_id : f1JetInIdeal N U (f1JetNeg N X) := fun d q hq => by rw [hJetNeg, hX_id d q hq, neg_zero]
  have hE_X := hBCH.2.1.2.2.1 N U hU hUc X hX_A hX_id
  have hE_nX := hBCH.2.1.2.2.1 N U hU hUc (f1JetNeg N X) hNegX_A hNegX_id
  have hE_B := hBCH.2.1.2.2.1 N U hU hUc B hB_A hB_id
  have hE_nB := hBCH.2.1.2.2.1 N U hU hUc (f1JetNeg N B) hNegB_A hNegB_id
  -- BCH: `∃ Z ∈ ε F_1 ⊗ A_N` with `exp Z = exp X ∘ exp(-B) = W`:
  obtain ⟨Z, hZ_A, hZ_id, hZ_exp0⟩ := hBCH.2.2.1.2.1 N U hU hUc X (f1JetNeg N B) hX_A hX_id hNegB_A hNegB_id
  -- Skew-adjointness `Z^* = -Z`:
  have hNegZ_A : ∀ r ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N r (f1JetNeg N Z)) := fun r hr => by
    have hEq : f1JetCoeff N r (f1JetNeg N Z) = f1ZSmul (-1) (f1JetCoeff N r Z) := by
      ext e y p; rw [hJetNeg]; unfold f1ZSmul; ring
    rw [hEq]; exact hZA.2.2.2.2.1 U 1 (-1) _ (hZ_A r hr)
  have hNegZ_id : f1JetInIdeal N U (f1JetNeg N Z) := fun d q hq => by rw [hJetNeg, hZ_id d q hq, neg_zero]
  have hE_Z := hBCH.2.1.2.2.1 N U hU hUc Z hZ_A hZ_id
  have hE_nZ := hBCH.2.1.2.2.1 N U hU hUc (f1JetNeg N Z) hNegZ_A hNegZ_id
  have hExpB_adj : f1JetEqOn N U (f1JetAdjoint N (N : ℤ) (f1JetExp N B)) (f1JetExp N (f1JetNeg N B)) := fun d q hq => by
    rw [hBCH.2.1.2.2.2.2.2 N U hU hUc B hB_A hB_id d q hq, vertexExp_congr hBCH hU hB_skew d q hq]
  have hExpnB_adj : f1JetEqOn N U (f1JetAdjoint N (N : ℤ) (f1JetExp N (f1JetNeg N B))) (f1JetExp N B) := by
    have hsk : f1JetEqOn N U (f1JetAdjoint N 1 (f1JetNeg N B)) B := by
      rw [s1JetEqOn_iff_coeff N]; intro k hk d q hq
      unfold f1JetAdjoint; rw [clockCoeffOfCoeffs hBasic N k hk]
      have h1 : f1ZEqOn U (f1JetCoeff N k (f1JetNeg N B)) (f1ZSmul (-1) (f1JetCoeff N k B)) := fun e z _ => by
        rw [hJetNeg]; unfold f1ZSmul; ring
      rw [hZP.2.1 U hU hUc 1 _ _ h1 d q hq,
        hZP.2.2.2.2.2.2.2.2.2.2.2.2.2 1 U hU hUc (-1) _ (fun l => ((hB_A k hk).2.2.2.1 l).1) d q hq]
      have h2 := (s1JetEqOn_iff_coeff N).mp hB_skew k hk d q hq
      unfold f1JetAdjoint at h2; rw [clockCoeffOfCoeffs hBasic N k hk, hJetNeg] at h2
      unfold f1ZSmul; rw [h2]; ring
    intro d q hq
    rw [hBCH.2.1.2.2.2.2.2 N U hU hUc (f1JetNeg N B) hNegB_A hNegB_id d q hq, vertexExp_congr hBCH hU hsk d q hq]
  have hExpX_adj : f1JetEqOn N U (f1JetAdjoint N (N : ℤ) (f1JetExp N X)) (f1JetExp N (f1JetNeg N X)) := fun d q hq => by
    rw [hBCH.2.1.2.2.2.2.2 N U hU hUc X hX_A hX_id d q hq, vertexExp_congr hBCH hU hX_skew d q hq]
  have hZ_skew : f1JetEqOn N U (f1JetAdjoint N 1 Z) (f1JetNeg N Z) := by
    have hAdjZ_A := hBCH.1.2.2.2.2.2.2.2.2.1 N 1 U Z hZ_A
    have hAdjZ_id : f1JetInIdeal N U (f1JetAdjoint N 1 Z) := by
      intro d q hq
      unfold f1JetAdjoint
      rw [clockCoeffOfCoeffs hBasic N 0 (Nat.zero_le N),
        hZP.2.1 U hU hUc 1 _ f1ZZero hZ_id d q hq]
      exact hAdjZero d q hq
    -- Show `exp(Z^*) = exp(Z)^* = exp(B) ∘ exp(-X) = exp(-Z)`:
    have hExpZ_adj_prod : f1JetEqOn N U (f1JetProd N (N : ℤ) (N : ℤ) (f1JetExp N (f1JetAdjoint N 1 Z)) (f1JetExp N Z)) (f1JetOne N) := by
      have h1 : f1JetEqOn N U (f1JetExp N (f1JetAdjoint N 1 Z))
          (f1JetProd N (N : ℤ) (N : ℤ) (f1JetExp N B) (f1JetExp N (f1JetNeg N X))) := fun d q hq => by
        rw [← hBCH.2.1.2.2.2.2.2 N U hU hUc Z hZ_A hZ_id d q hq]
        have hEqAdj : f1JetEqOn N U (f1JetAdjoint N (N : ℤ) (f1JetExp N Z))
            (f1JetAdjoint N (N : ℤ) (f1JetProd N (N : ℤ) (N : ℤ) (f1JetExp N X) (f1JetExp N (f1JetNeg N B)))) := by
          rw [s1JetEqOn_iff_coeff N]; intro k hk e z hz
          unfold f1JetAdjoint; rw [clockCoeffOfCoeffs hBasic N k hk, clockCoeffOfCoeffs hBasic N k hk]
          exact hZP.2.1 U hU hUc (N : ℤ) _ _ ((s1JetEqOn_iff_coeff N).mp hZ_exp0 k hk) e z hz
        rw [hEqAdj d q hq]
        have hProdA := hBCH.1.2.2.2.2.2.2.2.1 N (N : ℤ) (N : ℤ) U hU hUc _ _ hE_X hE_nB
        have hEqOrd : f1JetEqOn N U
            (f1JetAdjoint N (N : ℤ) (f1JetProd N (N : ℤ) (N : ℤ) (f1JetExp N X) (f1JetExp N (f1JetNeg N B))))
            (f1JetAdjoint N ((N : ℤ) + (N : ℤ)) (f1JetProd N (N : ℤ) (N : ℤ) (f1JetExp N X) (f1JetExp N (f1JetNeg N B)))) := by
          rw [s1JetEqOn_iff_coeff N]; intro k hk e z hz
          unfold f1JetAdjoint; rw [clockCoeffOfCoeffs hBasic N k hk, clockCoeffOfCoeffs hBasic N k hk]
          have hCA : f1ZIsAnalytic (N : ℤ) U (f1JetCoeff N k (f1JetProd N (N : ℤ) (N : ℤ) (f1JetExp N X) (f1JetExp N (f1JetNeg N B)))) :=
            hZA.2.2.2.2.2.2.2.2.2.1 U (N : ℤ) _ _ (hE_Z k hk) ((s1JetEqOn_iff_coeff N).mp hZ_exp0 k hk)
          exact ((h1b U (N : ℤ) ((N : ℤ) + (N : ℤ)) 0 0 _ f1ZOne (by omega) le_rfl hCA (hZA.2.1 U hU hUc)).2.1 e z hz).symm
        rw [hEqOrd d q hq, hBCH.1.2.2.2.2.2.2.1 N U hU hUc (N : ℤ) (N : ℤ) _ _ hE_X hE_nB d q hq,
          hBCH.1.1 N U hU (N : ℤ) (N : ℤ) _ _ _ _ hExpnB_adj hExpX_adj d q hq]
      have hP1A : ∀ r ≤ N, f1ZIsAnalytic (N : ℤ) U (f1JetCoeff N r (f1JetProd N (N : ℤ) (N : ℤ) (f1JetExp N B) (f1JetExp N (f1JetNeg N X)))) :=
        fun r hr => hZA.2.2.2.2.2.2.2.2.2.1 U (N : ℤ) _ _ (hBCH.2.1.2.2.1 N U hU hUc _ hAdjZ_A hAdjZ_id r hr)
          ((s1JetEqOn_iff_coeff N).mp h1 r hr)
      intro d q hq
      rw [hBCH.1.1 N U hU (N : ℤ) (N : ℤ) _ _ _ _ h1 hZ_exp0 d q hq,
        ← hBCH.1.2.1 N U hU (N : ℤ) ((N : ℤ) + (N : ℤ)) (N : ℤ) ((N : ℤ) + (N : ℤ)) (by omega) (by omega) _ _ hP1A
          (fun r hr => hZA.2.2.2.2.2.2.2.2.2.1 U (N : ℤ) _ _ (hE_Z r hr) ((s1JetEqOn_iff_coeff N).mp hZ_exp0 r hr)) d q hq,
        hBCH.1.2.2.1 N U hU hUc (N : ℤ) (N : ℤ) ((N : ℤ) + (N : ℤ)) _ _ _ hE_B hE_nX
          (hBCH.1.2.2.2.2.2.2.2.1 N (N : ℤ) (N : ℤ) U hU hUc _ _ hE_X hE_nB) d q hq,
        hBCH.1.1 N U hU (N : ℤ) ((N : ℤ) + ((N : ℤ) + (N : ℤ))) _ _ _ _ (fun _ _ _ => rfl)
          (fun e z hz => (hBCH.1.2.2.1 N U hU hUc (N : ℤ) (N : ℤ) (N : ℤ) _ _ _ hE_nX hE_X hE_nB e z hz).symm) d q hq]
      have hMid : f1JetEqOn N U (f1JetProd N ((N : ℤ) + (N : ℤ)) (N : ℤ) (f1JetProd N (N : ℤ) (N : ℤ) (f1JetExp N (f1JetNeg N X)) (f1JetExp N X)) (f1JetExp N (f1JetNeg N B)))
          (f1JetExp N (f1JetNeg N B)) := fun e z hz => by
        rw [hBCH.1.1 N U hU _ _ _ (f1JetOne N) _ _ (hBCH.2.1.2.2.2.2.1 N U hU hUc X hX_A hX_id) (fun _ _ _ => rfl) e z hz,
          hBCH.1.2.1 N U hU 0 ((N : ℤ) + (N : ℤ)) (N : ℤ) (N : ℤ) (by omega) le_rfl (f1JetOne N) _
            (hBCH.1.2.2.2.2.2.2.2.2.2.1 N U hU hUc) hE_nB e z hz,
          hBCH.1.2.2.2.1 N U hU hUc (N : ℤ) _ hE_nB e z hz]
      rw [show (N : ℤ) + ((N : ℤ) + (N : ℤ)) = ((N : ℤ) + (N : ℤ)) + (N : ℤ) by ring,
        hBCH.1.1 N U hU (N : ℤ) _ _ _ _ _ (fun _ _ _ => rfl) hMid d q hq,
        hBCH.1.2.1 N U hU (N : ℤ) (N : ℤ) (N : ℤ) _ le_rfl (by omega) _ _ hE_B hE_nB d q hq,
        hBCH.2.1.2.2.2.1 N U hU hUc B hB_A hB_id d q hq]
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
  exact ⟨Z,hZ_A,hZ_id,hZ_skew,hZ_exp0⟩

set_option maxHeartbeats 750000 in
theorem S_9_7_prescribed_frame_old_edge_unit_v1_v1
    (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1) (hBasic : T_5_jet_coeff_basic) :
    T_9_7_prescribed_frame_old_edge_unit_v1 := by
  intro N U W r R Xi Xj B hU hUc hW hWc hLoc hXi hXiI hXiS hXj hXjI hXjS hB hBI hBS
  obtain ⟨hBneg,hBnegI,hBnegS⟩ := frameNegSkew hF1 hBasic hW hWc B hB hBI hBS
  obtain ⟨Y,hY,hYI,hYS,hYExp⟩ :=
    frameSkewBCH hF1 hBCH hBasic N W hW hWc (f1JetNeg N B) Xj hBneg hBnegI hBnegS hXj hXjI hXjS
  let Z := f1JetExtend N r Y
  have hExt := hBCH.2.2.2.1 N W U r R hLoc
  have hZ : s1JetAna N 1 U Z := hExt.2.1 1 Y hY
  have hZI : f1JetInIdeal N U Z := hExt.2.2.1 Y hYI
  have hZS : f1JetEqOn N U (f1JetAdjoint N 1 Z) (f1JetNeg N Z) := by
    intro d q hq
    exact (hExt.2.2.2.2.2.2.1 1 Y hY d q hq).symm.trans
      ((hExt.1 _ _ hYS d q hq).trans (hExt.2.2.2.2.1 Y d q hq))
  obtain ⟨hZneg,hZnegI,hZnegS⟩ := frameNegSkew hF1 hBasic hU hUc Z hZ hZI hZS
  obtain ⟨X,hX,hXI,hXS,hXExp⟩ :=
    frameSkewBCH hF1 hBCH hBasic N U hU hUc Xi (f1JetNeg N Z) hXi hXiI hXiS hZneg hZnegI hZnegS
  have hNegNeg : f1JetNeg N (f1JetNeg N Z) = Z := by
    funext d y p
    exact neg_neg _
  rw [hNegNeg] at hXExp
  have hZExp : f1JetEqOn N U (f1JetExp N Z)
      (f1JetExtend N r (f1JetProd N N N (f1JetExp N (f1JetNeg N B)) (f1JetExp N (f1JetNeg N Xj)))) := by
    intro d q hq
    exact (hExt.2.2.2.2.2.2.2.1 Y hY hYI d q hq).symm.trans (hExt.1 _ _ hYExp d q hq)
  have hP := hBCH.1.1 N U hU N N (f1JetExp N Xi) (f1JetExp N Xi) _ _ (fun _ _ _ => rfl) hZExp
  exact ⟨X,hX,hXI,hXS,fun d q hq => (hXExp d q hq).trans (hP d q hq)⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
