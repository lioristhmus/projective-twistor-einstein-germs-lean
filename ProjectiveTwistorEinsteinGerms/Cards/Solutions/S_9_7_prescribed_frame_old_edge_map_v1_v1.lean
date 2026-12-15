module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_prescribed_frame_old_edge_map_v1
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

open Amplitude Metric Set Filter
open scoped BigOperators Topology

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

private theorem vertexAdComp (hBCH : T_f_1_jet_bch_v1) (N : ℕ) (U : Set F1PhasePt)
    (ho : IsOpen U) (hc : f1IsConic U) :
∀ (m1 m2 m3 : ℤ) (A A' B B' X : F1JetSym N),
    0 ≤ m1 → 0 ≤ m2 →
    (∀ r ≤ N, f1ZIsAnalytic m1 U (f1JetCoeff N r A)) →
    (∀ r ≤ N, f1ZIsAnalytic m1 U (f1JetCoeff N r A')) →
    (∀ r ≤ N, f1ZIsAnalytic m2 U (f1JetCoeff N r B)) →
    (∀ r ≤ N, f1ZIsAnalytic m2 U (f1JetCoeff N r B')) →
    (∀ r ≤ N, f1ZIsAnalytic m3 U (f1JetCoeff N r X)) →
    f1JetEqOn N U
      (f1JetAd N m1 (m2 + m3 + m2) A A' (f1JetAd N m2 m3 B B' X))
      (f1JetAd N (m1 + m2) m3 (f1JetProd N m1 m2 A B) (f1JetProd N m2 m1 B' A') X) := by
  intro m1 m2 m3 A A' B B' X _ _ hA hA' hB hB' hX d q hq
  have hBX := hBCH.1.2.2.2.2.2.2.2.1 N m2 m3 U ho hc B X hB hX
  have hBXB := hBCH.1.2.2.2.2.2.2.2.1 N (m2 + m3) m2 U ho hc _ B' hBX hB'
  have hBA' := hBCH.1.2.2.2.2.2.2.2.1 N m2 m1 U ho hc B' A' hB' hA'
  unfold f1JetAd
  rw [hBCH.1.2.2.1 N U ho hc m1 (m2 + m3 + m2) m1 A _ A' hA hBXB hA' d q hq,
    hBCH.1.1 N U ho m1 (m2 + m3 + m2 + m1) A A _ _ (fun _ _ _ => rfl)
      (hBCH.1.2.2.1 N U ho hc (m2 + m3) m2 m1 _ B' A' hBX hB' hA') d q hq,
    show m2 + m3 + m2 + m1 = m2 + m3 + (m2 + m1) by ring,
    ← hBCH.1.2.2.1 N U ho hc m1 (m2 + m3) (m2 + m1) A _ _ hA hBX hBA' d q hq,
    hBCH.1.1 N U ho (m1 + (m2 + m3)) (m2 + m1) _ _ _ _
      (fun e z hz => (hBCH.1.2.2.1 N U ho hc m1 m2 m3 A B X hA hB hX e z hz).symm)
      (fun _ _ _ => rfl) d q hq,
    show m1 + (m2 + m3) = (m1 + m2) + m3 by ring,
    show m2 + m1 = m1 + m2 by ring]

private theorem vertexAnalyticExpAd (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1)
    {N : ℕ} {U : Set F1PhasePt} (ho : IsOpen U) (hc : f1IsConic U) (m : ℤ)
    {B P : F1JetSym N} (hB : s1JetAna N 1 U B) (hId : f1JetInIdeal N U B)
    (hP : s1JetAna N m U P) :
    s1JetAna N m U (f1JetAd N N m (f1JetExp N B) (f1JetExp N (f1JetNeg N B)) P) := by
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hStep,hSum⟩ := hBCH.2.2.1.1 N m U ho hc B P hB hId hP
  let ad := fun Y => f1JetSub N (f1JetProd N 1 m B Y) (f1JetProd N m 1 Y B)
  let F := fun d y p => ∑ j ∈ Finset.range (N+1), ((j.factorial : ℂ))⁻¹ • (ad^[j]) P d y p
  intro k hk
  have he : f1JetCoeff N k F = fun d y p => ∑ j ∈ Finset.range (N+1),
      f1ZSmul ((j.factorial : ℂ))⁻¹ (f1JetCoeff N k ((ad^[j]) P)) d y p := by
    funext d y p
    unfold F f1JetCoeff f1ZSmul
    simp only [map_sum, map_smul,Polynomial.finsetSum_coeff,Polynomial.coeff_smul,smul_eq_mul]
  have hFA : f1ZIsAnalytic m U (f1JetCoeff N k F) := by
    rw [he]
    exact hZA.2.2.2.2.2.2.1 ℕ (Finset.range (N+1)) U ho hc m _ fun j _ =>
      hZA.2.2.2.2.1 U m _ _ ((hStep j).1 k hk)
  exact hZA.2.2.2.2.2.2.2.2.2.1 U m _ _ hFA
    (fun d q hq => ((s1JetEqOn_iff_coeff N).1 hSum k hk d q hq).symm)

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

private theorem analyticReplace (hF1 : T_f_1_local_model_v1) {N : ℕ} {m : ℤ}
    {U : Set F1PhasePt} {P Q : F1JetSym N}
    (hA : s1JetAna N m U P) (h : f1JetEqOn N U P Q) : s1JetAna N m U Q := by
  intro k hk
  exact hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1 U m _ _ (hA k hk)
    ((s1JetEqOn_iff_coeff N).1 h k hk)

private theorem adCongr (hBCH : T_f_1_jet_bch_v1) {N : ℕ} {U : Set F1PhasePt} (ho : IsOpen U)
    (m n : ℤ) {A A' B B' P P' : F1JetSym N}
    (ha : f1JetEqOn N U A A') (hb : f1JetEqOn N U B B') (hp : f1JetEqOn N U P P') :
    f1JetEqOn N U (f1JetAd N m n A B P) (f1JetAd N m n A' B' P') :=
  hBCH.1.1 N U ho (m+n) m _ _ _ _ (hBCH.1.1 N U ho m n _ _ _ _ ha hp) hb

private theorem adHigherInput (hBCH : T_f_1_jet_bch_v1) {N : ℕ} {U : Set F1PhasePt}
    (ho : IsOpen U) (hc : f1IsConic U) (m n n' : ℤ) (hn : n ≤ n')
    (A B P : F1JetSym N) (ha : s1JetAna N m U A) (hb : s1JetAna N m U B)
    (hp : s1JetAna N n U P) :
    f1JetEqOn N U (f1JetAd N m n A B P) (f1JetAd N m n' A B P) := by
  have hProd := hBCH.1.2.2.2.2.2.2.2.1 N m n U ho hc A P ha hp
  have hOrd := hBCH.1.2.1 N U ho
  unfold f1JetAd
  intro d q hq
  exact (hOrd (m+n) (m+n') m m (by omega) le_rfl _ _ hProd hb d q hq).symm.trans
    (hBCH.1.1 N U ho (m+n') m _ _ _ _
      (fun e z hz => (hOrd m m n n' le_rfl hn A P ha hp e z hz).symm)
      (fun _ _ _ => rfl) d q hq)

private theorem adHigherUnit (hBCH : T_f_1_jet_bch_v1) {N : ℕ} {U : Set F1PhasePt}
    (ho : IsOpen U) (hc : f1IsConic U) (m m' n : ℤ) (hm : m ≤ m')
    (A B P : F1JetSym N) (ha : s1JetAna N m U A) (hb : s1JetAna N m U B)
    (hp : s1JetAna N n U P) :
    f1JetEqOn N U (f1JetAd N m n A B P) (f1JetAd N m' n A B P) := by
  have hProd := hBCH.1.2.2.2.2.2.2.2.1 N m n U ho hc A P ha hp
  have hOrd := hBCH.1.2.1 N U ho
  unfold f1JetAd
  intro d q hq
  exact (hOrd (m+n) (m'+n) m m' (by omega) hm _ _ hProd hb d q hq).symm.trans
    (hBCH.1.1 N U ho (m'+n) m' _ _ _ _
      (fun e z hz => (hOrd m m' n n hm le_rfl A P ha hp e z hz).symm)
      (fun _ _ _ => rfl) d q hq)

private theorem adExtension (hBCH : T_f_1_jet_bch_v1) {N : ℕ} {U W : Set F1PhasePt}
    (ho : IsOpen U) (r : F1ZSym → F1ZSym) (R : (F1PhasePt → ℂ) → F1PhasePt → ℂ)
    (hr : f1IsLocalOpMap W U r R) (m n : ℤ) (A B P : F1JetSym N)
    (hoW : IsOpen W) (hcW : f1IsConic W)
    (ha : s1JetAna N m W A) (hb : s1JetAna N m W B) (hp : s1JetAna N n W P) :
    f1JetEqOn N U (f1JetExtend N r (f1JetAd N m n A B P))
      (f1JetAd N m n (f1JetExtend N r A) (f1JetExtend N r B) (f1JetExtend N r P)) := by
  have hExt := hBCH.2.2.2.1 N W U r R hr
  have hE := hExt.2.2.2.2.2.1
  have hAP := hBCH.1.2.2.2.2.2.2.2.1 N m n W hoW hcW A P ha hp
  intro d q hq
  exact (hE (m+n) m _ _ hAP hb d q hq).trans
    (hBCH.1.1 N U ho (m+n) m _ _ _ _ (hE m n A P ha hp) (fun _ _ _ => rfl) d q hq)

private theorem expAdjoint (hBCH : T_f_1_jet_bch_v1) {N : ℕ} {U : Set F1PhasePt}
    (ho : IsOpen U) (hc : f1IsConic U) {X : F1JetSym N}
    (ha : s1JetAna N 1 U X) (hi : f1JetInIdeal N U X)
    (hs : f1JetEqOn N U (f1JetAdjoint N 1 X) (f1JetNeg N X)) :
    f1JetEqOn N U (f1JetAdjoint N N (f1JetExp N X)) (f1JetExp N (f1JetNeg N X)) :=
  fun d q hq => (hBCH.2.1.2.2.2.2.2 N U ho hc X ha hi d q hq).trans
    (vertexExp_congr hBCH ho hs d q hq)

set_option maxHeartbeats 1350000 in
theorem S_9_7_prescribed_frame_old_edge_map_v1_v1
    (hGen : T_9_7_prescribed_frame_old_edge_unit_v1)
    (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1) (hBasic : T_5_jet_coeff_basic) :
    T_9_7_prescribed_frame_old_edge_map_v1 := by
  intro N U W r R Vi Vj Xi Xj B hoU hcU hoW hcW hr hAi hIi hSi hAj hIj hSj hAb hIb hSb hi hj
  obtain ⟨X,hAx,hIx,hSx,hX⟩ := hGen N U W r R Xi Xj B hoU hcU hoW hcW hr
    hAi hIi hSi hAj hIj hSj hAb hIb hSb
  obtain ⟨hAnj,hInj,hSnj⟩ := frameNegSkew hF1 hBasic hoW hcW Xj hAj hIj hSj
  obtain ⟨hAnb,hInb,hSnb⟩ := frameNegSkew hF1 hBasic hoW hcW B hAb hIb hSb
  have hAdjJ : f1JetEqOn N W (f1JetExp N (f1JetNeg N Xj)) (f1JetAdjoint N N Vj) := by
    intro d q hq
    exact (expAdjoint hBCH hoW hcW hAj hIj hSj d q hq).symm.trans
      (vertexAdjoint_congr hF1 hBasic hoW hcW (m := N) hj d q hq)
  have hExt := hBCH.2.2.2.1 N W U r R hr
  have hXv : f1JetEqOn N U (f1JetExp N X) (f1JetProd N N N Vi
        (f1JetExtend N r (f1JetProd N N N (f1JetExp N (f1JetNeg N B)) (f1JetAdjoint N N Vj)))) := by
    intro d q hq
    exact (hX d q hq).trans
      (hBCH.1.1 N U hoU N N _ _ _ _ hi
        (hExt.1 _ _ (hBCH.1.1 N W hoW N N _ _ _ _ (fun _ _ _ => rfl) hAdjJ)) d q hq)
  refine ⟨X,hAx,hIx,hSx,hXv,?_⟩
  intro m Q hQ Qj Qi
  let K := f1JetExp N (f1JetNeg N B)
  let K' := f1JetExp N B
  let J := f1JetExp N (f1JetNeg N Xj)
  let J' := f1JetExp N Xj
  let W₁ := f1JetProd N N N K J
  let W₂ := f1JetProd N N N J' K'
  let U₁ := f1JetProd N N (N+N) Vi (f1JetExtend N r W₁)
  let U₂ := f1JetProd N (N+N) N (f1JetExtend N r W₂) (f1JetAdjoint N N Vi)
  have hK : s1JetAna N N W K := hBCH.2.1.2.2.1 N W hoW hcW _ hAnb hInb
  have hK' : s1JetAna N N W K' := hBCH.2.1.2.2.1 N W hoW hcW _ hAb hIb
  have hJ : s1JetAna N N W J := hBCH.2.1.2.2.1 N W hoW hcW _ hAnj hInj
  have hJ' : s1JetAna N N W J' := hBCH.2.1.2.2.1 N W hoW hcW _ hAj hIj
  have hVi : s1JetAna N N U Vi := analyticReplace hF1 (hBCH.2.1.2.2.1 N U hoU hcU _ hAi hIi) hi
  have hVi' := hBCH.1.2.2.2.2.2.2.2.2.1 N N U Vi hVi
  have hQjEq : f1JetEqOn N W (f1JetAd N N m J J' Q) Qj :=
    adCongr hBCH hoW N m hAdjJ hj (fun _ _ _ => rfl)
  have hQj : s1JetAna N m W Qj := by
    have hn : f1JetNeg N (f1JetNeg N Xj) = Xj := by funext d y p; exact neg_neg _
    have h := vertexAnalyticExpAd hF1 hBCH hoW hcW m hAnj hInj hQ
    rw [hn] at h
    exact analyticReplace hF1 h hQjEq
  have hBare : s1JetAna N m W (f1JetAd N N m K K' Qj) := by
    have hn : f1JetNeg N (f1JetNeg N B) = B := by funext d y p; exact neg_neg _
    have h := vertexAnalyticExpAd hF1 hBCH hoW hcW m hAnb hInb hQj
    rwa [hn] at h
  have hQi : s1JetAna N m U Qi := hExt.2.1 m _ hBare
  have hWc : f1JetEqOn N W (f1JetAd N N m K K' Qj)
      (f1JetAd N (N+N) m W₁ W₂ Q) := by
    have hHigh := adHigherInput hBCH hoW hcW N m (N+m+N) (by omega) K K' Qj hK hK' hQj
    have hChange := adCongr hBCH hoW N (N+m+N) (A := K) (B := K') (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun d q hq => (hQjEq d q hq).symm)
    have hComp := vertexAdComp hBCH N W hoW hcW N N m K K' J J' Q
      (by positivity) (by positivity) hK hK' hJ hJ' hQ
    exact fun d q hq => (hHigh d q hq).trans ((hChange d q hq).trans (hComp d q hq))
  have hW₁ := hBCH.1.2.2.2.2.2.2.2.1 N N N W hoW hcW K J hK hJ
  have hW₂ := hBCH.1.2.2.2.2.2.2.2.1 N N N W hoW hcW J' K' hJ' hK'
  have hW₁' := hExt.2.1 (N+N) W₁ hW₁
  have hW₂' := hExt.2.1 (N+N) W₂ hW₂
  have hQR := hExt.2.1 m Q hQ
  have hQiEq : f1JetEqOn N U Qi
      (f1JetAd N (N+N) m (f1JetExtend N r W₁) (f1JetExtend N r W₂) (f1JetExtend N r Q)) := by
    intro d q hq
    exact (hExt.1 _ _ hWc d q hq).trans
      (adExtension hBCH hoU r R hr (N+N) m W₁ W₂ Q hoW hcW hW₁ hW₂ hQ d q hq)
  have hTogether : f1JetEqOn N U (f1JetAd N N m Vi (f1JetAdjoint N N Vi) Qi)
      (f1JetAd N (N+(N+N)) m U₁ U₂ (f1JetExtend N r Q)) := by
    have hHi := adHigherInput hBCH hoU hcU N m ((N+N)+m+(N+N)) (by omega) _ _
      Qi hVi hVi' hQi
    have hCh := adCongr hBCH hoU N ((N+N)+m+(N+N)) (A := Vi) (B := f1JetAdjoint N N Vi)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) hQiEq
    have hCo := vertexAdComp hBCH N U hoU hcU N (N+N) m Vi (f1JetAdjoint N N Vi)
      (f1JetExtend N r W₁) (f1JetExtend N r W₂) (f1JetExtend N r Q)
      (by positivity) (by positivity) hVi hVi' hW₁' hW₂' hQR
    exact fun d q hq => (hHi d q hq).trans ((hCh d q hq).trans (hCo d q hq))
  obtain ⟨Y, hYa, hYi, hYe⟩ :=
    hBCH.2.2.1.2.1 N W hoW hcW (f1JetNeg N B) (f1JetNeg N Xj) hAnb hInb hAnj hInj
  have hW₁N : s1JetAna N N W W₁ :=
    analyticReplace hF1 (hBCH.2.1.2.2.1 N W hoW hcW Y hYa hYi) hYe
  have hU₁Eq : f1JetEqOn N U (f1JetExp N X) U₁ := by
    intro d q hq
    exact (hX d q hq).trans
      ((hBCH.1.1 N U hoU N N _ _ _ _ hi (fun _ _ _ => rfl) d q hq).trans
        (hBCH.1.2.1 N U hoU N N N (N+N) le_rfl (by omega) _ _ hVi
          (hExt.2.1 N W₁ hW₁N) d q hq).symm)
  have hNegNeg (X : F1JetSym N) : f1JetNeg N (f1JetNeg N X) = X := by
    funext d y p
    exact neg_neg _
  have hKStar : f1JetEqOn N W (f1JetAdjoint N N K) K' := by
    have h := expAdjoint hBCH hoW hcW hAnb hInb hSnb
    rwa [hNegNeg] at h
  have hJStar : f1JetEqOn N W (f1JetAdjoint N N J) J' := by
    have h := expAdjoint hBCH hoW hcW hAnj hInj hSnj
    rwa [hNegNeg] at h
  have hWStar : f1JetEqOn N W (f1JetAdjoint N (N+N) W₁) W₂ := by
    intro d q hq
    exact (hBCH.1.2.2.2.2.2.2.1 N W hoW hcW N N K J hK hJ d q hq).trans
      (hBCH.1.1 N W hoW N N _ _ _ _ hJStar hKStar d q hq)
  have hExtStar : f1JetEqOn N U (f1JetAdjoint N (N+N) (f1JetExtend N r W₁))
      (f1JetExtend N r W₂) := by
    intro d q hq
    exact (hExt.2.2.2.2.2.2.1 (N+N) W₁ hW₁ d q hq).symm.trans
      (hExt.1 _ _ hWStar d q hq)
  have hUStar : f1JetEqOn N U (f1JetAdjoint N (N+(N+N)) U₁) U₂ := by
    intro d q hq
    exact (hBCH.1.2.2.2.2.2.2.1 N U hoU hcU N (N+N) Vi _ hVi hW₁' d q hq).trans
      (hBCH.1.1 N U hoU (N+N) N _ _ _ _ hExtStar (fun _ _ _ => rfl) d q hq)
  have hExpX : s1JetAna N N U (f1JetExp N X) := hBCH.2.1.2.2.1 N U hoU hcU X hAx hIx
  have hAdjBound : f1JetEqOn N U (f1JetAdjoint N N (f1JetExp N X))
      (f1JetAdjoint N (N+(N+N)) (f1JetExp N X)) := by
    refine (s1JetEqOn_iff_coeff N).2 fun k hk => ?_
    unfold f1JetAdjoint
    rw [clockCoeffOfCoeffs hBasic N k hk,clockCoeffOfCoeffs hBasic N k hk]
    have h := (hF1.2.1 U N (N+(N+N)) N N _ _ (by omega) le_rfl (hExpX k hk) (hExpX k hk)).2.1
    exact fun d q hq => (h d q hq).symm
  have hU₂Eq : f1JetEqOn N U (f1JetExp N (f1JetNeg N X)) U₂ := by
    have hStar := expAdjoint hBCH hoU hcU hAx hIx hSx
    have hChange := vertexAdjoint_congr hF1 hBasic hoU hcU (m := N+(N+N)) hU₁Eq
    exact fun d q hq => (hStar d q hq).symm.trans
      ((hAdjBound d q hq).trans ((hChange d q hq).trans (hUStar d q hq)))
  obtain ⟨hAnx,hInx,_⟩ := frameNegSkew hF1 hBasic hoU hcU X hAx hIx hSx
  have hExpNX : s1JetAna N N U (f1JetExp N (f1JetNeg N X)) :=
    hBCH.2.1.2.2.1 N U hoU hcU _ hAnx hInx
  have hHigh := adHigherUnit hBCH hoU hcU N (N+(N+N)) m (by omega) _ _ _ hExpX hExpNX hQR
  have hReplace := adCongr hBCH hoU (N+(N+N)) m hU₁Eq hU₂Eq
    (show f1JetEqOn N U (f1JetExtend N r Q) (f1JetExtend N r Q) from fun _ _ _ => rfl)
  exact fun d q hq => (hHigh d q hq).trans ((hReplace d q hq).trans (hTogether d q hq).symm)

end ProjectiveTwistorEinsteinGerms.Cards

end
