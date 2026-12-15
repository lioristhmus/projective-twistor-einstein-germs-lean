module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_old_edge_same_analytic_inverse_on_window_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_outer
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_defect_and_constant_v1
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

private theorem vertexPrincipalAnalytic {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic 0 U P) : AnalyticOnNhd ℂ (f1Principal 0 P) U := by
  have he : f1Principal 0 P = f1Piece (f1ToDrop 0 P) 0 := by
    funext q
    change P 0 q.1 q.2 = P (0 - ((0 : ℕ) : ℤ)) q.1 q.2
    rw [Nat.cast_zero,sub_zero]
  rw [he]
  exact (hP.2.2.2.1 0).1

private theorem finiteSeriesAnalytic {N : ℕ} {U : Set F1PhasePt} {P : F1JetSym N}
    (hP : ∀ k ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N k P)) {q : F1PhasePt} (hq : q ∈ U) :
    AnalyticAt ℂ (fun x : ℂ × F1PhasePt => ∑ k ∈ Finset.range (N+1),
      x.1 ^ k * f1Principal 0 (f1JetCoeff N k P) x.2) (0,q) := by
  refine Finset.analyticAt_fun_sum _ fun k hk => ?_
  have hn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hs : AnalyticAt ℂ (fun x : ℂ × F1PhasePt => x.2) (0,q) := analyticAt_snd
  have hAdd : AnalyticAt ℂ (f1Principal 0 (f1JetCoeff N k P) ∘ fun x : ℂ × F1PhasePt => x.2)
      (0,q) := (vertexPrincipalAnalytic (hP k hn) q hq).comp hs
  exact (analyticAt_fst.pow k).fun_mul hAdd

private theorem finiteSeriesJet (hCal : T_5_ft14_step_jet_calculus_v1)
    (hPow : T_5_ft13_defect_and_constant_v1) (N : ℕ) (P : F1JetSym N) (q : F1PhasePt) :
    jetTrunc N (fun a => ∑ k ∈ Finset.range (N+1), a ^ k *
      f1Principal 0 (f1JetCoeff N k P) q) = f1JetPrincipal N 0 P q := by
  obtain ⟨_,_,hConst,_,_,_,hMul,_,_,hSum,_⟩ := hCal.1
  have ho (k : ℕ) : AnalyticAt ℂ (fun a : ℂ => a ^ k) 0 := analyticAt_id.pow k
  rw [hSum N (Finset.range (N+1)) (fun k a => a^k * f1Principal 0 (f1JetCoeff N k P) q)
    (fun k _ => (ho k).fun_mul analyticAt_const)]
  unfold f1JetPrincipal
  conv_rhs => rw [← vertexOfCoeffs N P]
  unfold f1JetOfCoeffs
  refine Finset.sum_congr rfl fun k _ => ?_
  have hC : AnalyticAt ℂ (fun _ : ℂ => f1Principal 0 (f1JetCoeff N k P) q) 0 :=
    analyticAt_const
  rw [hMul N (ho k) hC,hConst N,hPow.2.2.2.2.2.1,Algebra.smul_def,mul_comm]
  rfl

private theorem finiteOuterCongruence (hComp : T_6_jet_multivariate_comp_outer)
    (hCal : T_5_ft14_step_jet_calculus_v1) (N : ℕ)
    (F G : ℂ × F1PhasePt → ℂ) (Y : ℂ → F1PhasePt) (hY : AnalyticAt ℂ Y 0)
    (hF : AnalyticAt ℂ F (0,Y 0)) (hG : AnalyticAt ℂ G (0,Y 0))
    (hEq : ∀ᶠ w in 𝓝 (Y 0), jetTrunc N (fun a => F (a,w)) = jetTrunc N (fun a => G (a,w))) :
    jetTrunc N (fun a => F (a,Y a)) = jetTrunc N (fun a => G (a,Y a)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hCoeff,_,_⟩ := hCal.1
  exact hComp F1PhasePt N F G Y hY hF hG (hEq.mono fun _ hw => (hCoeff N _ _).1 hw)

private theorem oldAdCancel (hBCH : T_f_1_jet_bch_v1) (N : ℕ) {U : Set F1PhasePt}
    (ho : IsOpen U) (hc : f1IsConic U) (m : ℤ) (A B Q : F1JetSym N)
    (hA : s1JetAna N N U A) (hB : s1JetAna N N U B) (hQ : s1JetAna N m U Q)
    (hInner : s1JetAna N m U (f1JetAd N N m B A Q))
    (hOne : f1JetEqOn N U (f1JetProd N N N A B) (f1JetOne N)) :
    f1JetEqOn N U (f1JetAd N N m A B (f1JetAd N N m B A Q)) Q := by
  have hHi := adHigherInput hBCH ho hc N m (N+m+N) (by omega) A B _ hA hB hInner
  have hComp := vertexAdComp hBCH N U ho hc N N m A B B A Q
    (by positivity) (by positivity) hA hB hB hA hQ
  have hSub := adCongr hBCH ho (N+N) m hOne hOne
    (show f1JetEqOn N U Q Q from fun _ _ _ => rfl)
  have hOneA : s1JetAna N 0 U (f1JetOne N) := hBCH.1.2.2.2.2.2.2.2.2.2.1 N U ho hc
  have hb := hBCH.1.2.1 N U ho
  have hLeft : f1JetEqOn N U (f1JetProd N (N+N) m (f1JetOne N) Q) Q := by
    intro d q hq
    rw [hb 0 (N+N) m m (by omega) le_rfl _ _ hOneA hQ d q hq]
    exact hBCH.1.2.2.2.1 N U ho hc m Q hQ d q hq
  have hId : f1JetEqOn N U (f1JetAd N (N+N) m (f1JetOne N) (f1JetOne N) Q) Q := by
    intro d q hq
    unfold f1JetAd
    rw [hBCH.1.1 N U ho (N+N+m) (N+N) _ _ _ _ hLeft (fun _ _ _ => rfl) d q hq,
      hb m (N+N+m) 0 (N+N) (by omega) (by omega) _ _ hQ hOneA d q hq]
    exact hBCH.1.2.2.2.2.1 N U ho hc m Q hQ d q hq
  exact fun d q hq => (hHi d q hq).trans ((hComp d q hq).trans ((hSub d q hq).trans (hId d q hq)))

private theorem oldLiftInverse (hBasic : T_5_jet_coeff_basic) {N : ℕ} {U : Set F1PhasePt}
    (r s : F1ZSym → F1ZSym) (m : ℤ) (Q : F1JetSym N) (hQ : s1JetAna N m U Q)
    (hInv : ∀ m P, f1ZIsAnalytic m U P → f1ZEqOn U (r (s P)) P) :
    f1JetEqOn N U (f1JetExtend N r (f1JetExtend N s Q)) Q := by
  refine (s1JetEqOn_iff_coeff N).2 fun n hn => ?_
  unfold f1JetExtend
  rw [clockCoeffOfCoeffs hBasic N n hn,clockCoeffOfCoeffs hBasic N n hn]
  exact hInv m _ (hQ n hn)

set_option maxHeartbeats 1450000 in
theorem S_9_7_old_edge_same_analytic_inverse_on_window_v1_v1
    (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1) (hBasic : T_5_jet_coeff_basic)
    (hCal : T_5_ft14_step_jet_calculus_v1) (hPow : T_5_ft13_defect_and_constant_v1)
    (hOuter : T_6_jet_multivariate_comp_outer) :
    T_9_7_old_edge_same_analytic_inverse_on_window_v1 := by
  intro N U V Utest Vtest r s R S B A Ainv Binv old rev Test hoU hcU hoV hcV hoUtest huTest hvTest hr hs hRS hSR
    hBA hBI hBS hTest hPath
  have hExtR := hBCH.2.2.2.1 N V U r R hr
  have hExtS := hBCH.2.2.2.1 N U V s S hs
  let B' := f1JetExtend N s B
  have hB'A : s1JetAna N 1 V B' := hExtS.2.1 1 B hBA
  have hB'I : f1JetInIdeal N V B' := hExtS.2.2.1 B hBI
  have hB'S : f1JetEqOn N V (f1JetAdjoint N 1 B') (f1JetNeg N B') := by
    intro d q hq
    exact (hExtS.2.2.2.2.2.2.1 1 B hBA d q hq).symm.trans
      ((hExtS.1 _ _ hBS d q hq).trans (hExtS.2.2.2.2.1 B d q hq))
  obtain ⟨hBdA,hBdI,hBdS⟩ := frameNegSkew hF1 hBasic hoV hcV B' hB'A hB'I hB'S
  obtain ⟨hNegA,hNegI,_⟩ := frameNegSkew hF1 hBasic hoU hcU B hBA hBI hBS
  have hNN (X : F1JetSym N) : f1JetNeg N (f1JetNeg N X) = X := by
    funext d q w
    exact neg_neg _
  let Uplus := f1JetExp N B
  let Uminus := f1JetExp N (f1JetNeg N B)
  have hPlus : s1JetAna N N U Uplus := hBCH.2.1.2.2.1 N U hoU hcU B hBA hBI
  have hMinus : s1JetAna N N U Uminus := hBCH.2.1.2.2.1 N U hoU hcU _ hNegA hNegI
  have hAdPlus (m : ℤ) (Q : F1JetSym N) (hQ : s1JetAna N m U Q) :
      s1JetAna N m U (f1JetAd N N m Uplus Uminus Q) :=
    vertexAnalyticExpAd hF1 hBCH hoU hcU m hBA hBI hQ
  have hAdMinus (m : ℤ) (Q : F1JetSym N) (hQ : s1JetAna N m U Q) :
      s1JetAna N m U (f1JetAd N N m Uminus Uplus Q) := by
    have hh := vertexAnalyticExpAd hF1 hBCH hoU hcU m hNegA hNegI hQ
    rw [hNN] at hh
    exact hh
  have hRevExp : f1JetEqOn N V (f1JetExp N Binv) (f1JetExtend N s Uminus) := by
    intro d q hq
    exact (vertexExp_congr hBCH hoV (fun d q hq => (hExtS.2.2.2.2.1 B d q hq).symm) d q hq).trans
      (hExtS.2.2.2.2.2.2.2.1 _ hNegA hNegI d q hq).symm
  have hRevExp' : f1JetEqOn N V (f1JetExp N (f1JetNeg N Binv)) (f1JetExtend N s Uplus) := by
    have he : f1JetNeg N Binv = B' := hNN B'
    rw [he]
    exact fun d q hq => (hExtS.2.2.2.2.2.2.2.1 B hBA hBI d q hq).symm
  have hRevMap (m : ℤ) (Q : F1JetSym N) (hQ : s1JetAna N m U Q) :
      f1JetEqOn N V (rev m Q) (f1JetExtend N s (f1JetAd N N m Uminus Uplus Q)) := by
    have hPair := adCongr hBCH hoV N m hRevExp hRevExp'
      (show f1JetEqOn N V (f1JetExtend N s Q) (f1JetExtend N s Q) from fun _ _ _ => rfl)
    have hConj := adExtension hBCH hoV s S hs N m Uminus Uplus Q hoU hcU hMinus hPlus hQ
    exact fun d q hq => (hPair d q hq).trans (hConj d q hq).symm
  have hRevA (m : ℤ) (Q : F1JetSym N) (hQ : s1JetAna N m U Q) : s1JetAna N m V (rev m Q) :=
    vertexAnalyticExpAd hF1 hBCH hoV hcV m hBdA hBdI (hExtS.2.1 m Q hQ)
  have hRoundF (m : ℤ) (Q : F1JetSym N) (hQ : s1JetAna N m U Q) :
      f1JetEqOn N U (old m (rev m Q)) Q := by
    let Q' := f1JetAd N N m Uminus Uplus Q
    have he := hExtR.1 _ _ (hRevMap m Q hQ)
    have hi := oldLiftInverse hBasic r s m Q' (hAdMinus m Q hQ) hRS
    have hbar : f1JetEqOn N U (f1JetExtend N r (rev m Q)) Q' :=
      fun d q hq => (he d q hq).trans (hi d q hq)
    have hChange := adCongr hBCH hoU N m (A := Uplus) (B := Uminus)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) hbar
    have hOne := hBCH.2.1.2.2.2.1 N U hoU hcU B hBA hBI
    have hCanc := oldAdCancel hBCH N hoU hcU m Uplus Uminus Q hPlus hMinus hQ (hAdMinus m Q hQ) hOne
    exact fun d q hq => (hChange d q hq).trans (hCanc d q hq)
  have hRoundR (m : ℤ) (Q : F1JetSym N) (hQ : s1JetAna N m V Q) :
      f1JetEqOn N V (rev m (old m Q)) Q := by
    let Q' := f1JetExtend N r Q
    have hQ' := hExtR.2.1 m Q hQ
    have hOldA : s1JetAna N m U (old m Q) := hAdPlus m Q' hQ'
    have hAct := hRevMap m (old m Q) hOldA
    have hOne := hBCH.2.1.2.2.2.2.1 N U hoU hcU B hBA hBI
    have hCancel := oldAdCancel hBCH N hoU hcU m Uminus Uplus Q' hMinus hPlus hQ' hOldA hOne
    have hLift := hExtS.1 _ _ hCancel
    have hId := oldLiftInverse hBasic s r m Q hQ hSR
    exact fun d q hq => (hAct d q hq).trans ((hLift d q hq).trans (hId d q hq))
  refine ⟨hBdA,hBdI,hBdS,hRevExp,hRoundF,hRoundR,?_⟩
  intro Q hQ v hv
  let w := fun ε => Ainv ε v
  let Qr := rev 0 Q
  have hQr : s1JetAna N 0 V Qr := hRevA 0 Q hQ
  obtain ⟨hwU,hwA,hA,hEq⟩ := hPath v hv
  have hLine : AnalyticAt ℂ w 0 :=
    hwA.comp (g := fun x : ℂ × F1PhasePt => Ainv x.1 x.2) (f := fun ε : ℂ => (ε,v))
      (analyticAt_id.prod analyticAt_const)
  let F := fun x : ℂ × F1PhasePt => Test Q x.1 x.2
  let G := fun x : ℂ × F1PhasePt => Test Qr x.1 (A x.1 x.2)
  have hFA : AnalyticAt ℂ F (0,w 0) := finiteSeriesAnalytic hQ (huTest hwU)
  have hGA : AnalyticAt ℂ G (0,w 0) :=
    (finiteSeriesAnalytic hQr (hvTest hv)).comp_of_eq (analyticAt_fst.prod hA)
      (Prod.ext rfl hEq.self_of_nhds)
  have hNear : ∀ᶠ u in 𝓝 (w 0), u ∈ Utest := hoUtest.mem_nhds hwU
  have hGerm : ∀ᶠ u in 𝓝 (w 0), jetTrunc N (fun ε => F (ε,u)) = jetTrunc N (fun ε => G (ε,u)) :=
    hNear.mono fun u hu => (finiteSeriesJet hCal hPow N Q u).trans
      ((hRoundF 0 Q hQ 0 u (huTest hu)).symm.trans (hTest Qr hQr u hu))
  have hMove := finiteOuterCongruence hOuter hCal N F G w hLine hFA hGA hGerm
  have hStraight := hCal.1.2.1 N (hEq.mono fun ε he => congrArg (Test Qr ε) he)
  exact ((hMove.trans hStraight).trans (finiteSeriesJet hCal hPow N Qr v)).symm

end ProjectiveTwistorEinsteinGerms.Cards

end
