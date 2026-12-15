module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_analytic_old_edge_normalized_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_7_fund_unit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_7_jet_equiv_v1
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

private theorem s6Family_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} (hΩ : IsOpen Ω) {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) :
    f4FamilyIsAnalytic m Ω U (fun _ => P) := by
  refine ⟨⟨hΩ, hP.2.1, hP.2.2.1, fun _ _ => hP.1,
    fun r => ⟨fun x hx => ((hP.2.2.2.1 r).1 x.2 hx.2).comp ((ContinuousLinearMap.snd ℂ E F1PhasePt).analyticAt x),
      fun _ _ => (hP.2.2.2.1 r).2⟩⟩,
    fun S K _ _ hK hKU => ?_⟩
  obtain ⟨M, A, hG⟩ := hP.2.2.2.2 K hK hKU
  exact ⟨M, A, hG.1, hG.2.1, fun _ _ => hG⟩

/-- Helper: `f4FamilyIsAnalytic` congruence under pointwise `f1ZEqOn U`. -/
private theorem f7ParamJetEval (hCal : T_5_ft14_step_jet_calculus_v1)
    (hPow : T_5_ft13_defect_and_constant_v1) (N : ℕ) (F : ℂ → F1ZSym) (d : ℤ) (q : F1PhasePt) :
    f4ParamJet N 0 F d q.1 q.2 = jetTrunc N (fun a => F a d q.1 q.2) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hTaylor,_⟩ := hCal.2.1
  obtain ⟨_,_,hConst,_,_,_,hMul,_,_,hSum,_⟩ := hCal.1
  let f := fun a => F a d q.1 q.2
  let b := fun n => ampTaylorCoeff f n
  change (∑ n ∈ Finset.range (N+1), b n • parameter N ^ n) = jetTrunc N f
  have hTerm (n : ℕ) : AnalyticAt ℂ (fun a => b n * a ^ n) 0 :=
    analyticAt_const.fun_mul (analyticAt_id.pow n)
  rw [← hTaylor N f,hSum N (Finset.range (N+1)) (fun n a => b n * a ^ n) (fun n _ => hTerm n)]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hc : AnalyticAt ℂ (fun _ : ℂ => b n) 0 := analyticAt_const
  have hn : AnalyticAt ℂ (fun a : ℂ => a ^ n) 0 := analyticAt_id.pow n
  rw [hMul N hc hn,hConst N,hPow.2.2.2.2.2.1,Algebra.smul_def]

private theorem f7ConstJetCongr (hBasic : T_5_jet_coeff_basic) {N : ℕ} {U : Set F1PhasePt}
    {P Q : F1ZSym} (h : f1ZEqOn U P Q) :
    f1JetEqOn N U (f1JetOfCoeffs N fun n => if n = 0 then P else f1ZZero)
      (f1JetOfCoeffs N fun n => if n = 0 then Q else f1ZZero) := by
  refine (s1JetEqOn_iff_coeff N).2 fun n hn => ?_
  rw [clockCoeffOfCoeffs hBasic N n hn,clockCoeffOfCoeffs hBasic N n hn]
  split_ifs
  · exact h
  · exact fun _ _ _ => rfl

private theorem f7ZeroScale (P : F1ZSym) : f1ZSmul 0 P = f1ZZero := by
  funext d y p
  simp [f1ZSmul,f1ZZero]

private theorem f7ConstReference (hBasic : T_5_jet_coeff_basic) {N : ℕ} {U V : Set F1PhasePt}
    {r : F1ZSym → F1ZSym} {R : (F1PhasePt → ℂ) → F1PhasePt → ℂ}
    (h : f1IsLocalOpMap V U r R) (Q : F1ZSym) :
    f1JetEqOn N U (f1JetExtend N r (f1JetOfCoeffs N fun n => if n = 0 then Q else f1ZZero))
      (f1JetOfCoeffs N fun n => if n = 0 then r Q else f1ZZero) := by
  refine (s1JetEqOn_iff_coeff N).2 fun n hn d q hq => ?_
  unfold f1JetExtend
  rw [clockCoeffOfCoeffs hBasic N n hn,clockCoeffOfCoeffs hBasic N n hn,
    clockCoeffOfCoeffs hBasic N n hn]
  split_ifs
  · rfl
  · simpa only [f7ZeroScale] using h.2.2.2.1 (0 : ℂ) f1ZZero d q hq

set_option maxHeartbeats 1650000 in
theorem S_9_7_analytic_old_edge_normalized_equivalence_v1_v1
    (hFund : T_f_7_fund_unit_v1) (hEquiv : T_f_7_jet_equiv_v1)
    (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1)
    (hBasic : T_5_jet_coeff_basic) (hCal : T_5_ft14_step_jet_calculus_v1)
    (hPow : T_5_ft13_defect_and_constant_v1) :
    T_9_7_analytic_old_edge_normalized_equivalence_v1 := by
  intro E hE hCE N R_a Ω μ U V r s R φ B E_cl A X b U_an W old hR hμ hoU hcU hsU hr hs hrs
    hTransport hB hSkew hPhase hXA hXI hXS hOld
  let const := fun P : F1ZSym => f1JetOfCoeffs N fun n => if n = 0 then P else f1ZZero
  have hFund' := hFund.1 N R_a U (fun a => B a μ) hR hsU hB hSkew
  obtain ⟨_,_,_,_,_,⟨Y,hYA,hYI,hYS,hYexp⟩,hJet⟩ := hFund'
  have hAna (m : ℤ) (Q : F1ZSym) (hQ : f1ZIsAnalytic m V Q) :
      f1JetEqOn N U (f4ParamJet N 0 (fun a => φ a μ m Q))
        (f1JetAd N N m U_an (f1JetAdjoint N N U_an) (const (r Q))) := by
    have hRQ := (hr.2.2.2.2.1 m Q hQ).1
    obtain ⟨hFormal,hInit,hOde⟩ := hTransport.2.1 m μ (fun _ => Q) hμ
      (s6Family_const isOpen_ball hQ)
    apply hJet m (r Q) (fun a => φ a μ m Q) hRQ hFormal.1 hInit
    intro a ha d hd q hq
    have hD : (fun e y p => deriv (fun _ : ℂ => Q e y p) a) = f1ZZero := by
      funext e y p
      simp [f1ZZero]
    have hZero : φ a μ m f1ZZero d q.1 q.2 = 0 := by
      have hh := (hTransport.2.2 a μ ha hμ).2.2.2.1 m 0 Q Q hQ hQ
      simpa only [f7ZeroScale,f1ZZero] using hh.2 d q hq
    have he := hOde a ha d hd q hq
    rw [hD,hZero,add_zero] at he
    exact he
  have hPrincip (Q : F1ZSym) (hQ : f1ZIsAnalytic 0 V Q) (q : F1PhasePt) (hq : q ∈ U) :
      f1JetPrincipal N 0 (f4ParamJet N 0 (fun a => φ a μ 0 Q)) q =
        jetTrunc N (fun a => f1Principal 0 Q (A a q)) := by
    change f4ParamJet N 0 (fun a => φ a μ 0 Q) 0 q.1 q.2 = _
    rw [f7ParamJetEval hCal hPow N]
    apply hCal.1.2.1 N
    filter_upwards [ball_mem_nhds (0 : ℂ) hR] with a ha
    exact ((hTransport.2.2 a μ ha hμ).2.2.2.2.2.2.1 0 Q hQ q hq).trans
      (hPhase a ha q hq (f1Principal 0 Q))
  have hTests (l : Fin 3) (q : F1PhasePt) (hq : q ∈ U) :
      f1JetPrincipal N 0 (f1JetAd N N 0 U_an (f1JetAdjoint N N U_an) (const (f1ZCoordY l))) q =
        f1JetPrincipal N 0
          (f1JetAd N N 0 (f1JetExp N X) (f1JetExp N (f1JetNeg N X)) (const (f1ZCoordY l))) q := by
    let Q := s (f1ZCoordY l)
    have hQ : f1ZIsAnalytic 0 V Q := hs l
    have hCoord : f1JetEqOn N U (const (r Q)) (const (f1ZCoordY l)) :=
      f7ConstJetCongr hBasic (hrs l)
    have hAnalyticCoord := adCongr hBCH hoU N 0 (A := U_an) (B := f1JetAdjoint N N U_an)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) hCoord
    have hId := f7ConstReference hBasic (N := N) hr Q
    have hOldCoord := adCongr hBCH hoU N 0 (A := f1JetExp N X) (B := f1JetExp N (f1JetNeg N X))
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun d q hq => (hId d q hq).trans (hCoord d q hq))
    exact (hAnalyticCoord 0 q hq).symm.trans
      ((hAna 0 Q hQ 0 q hq).symm.trans ((hPrincip Q hQ q hq).trans
        ((hOld Q hQ q hq).symm.trans (hOldCoord 0 q hq))))
  obtain ⟨hWA,hWN,hWU,hWF,hWInv⟩ := hEquiv.1 N U U_an Y X hoU hcU
    hYA hYI hYS hYexp hXA hXI hXS hTests
  refine ⟨hWA,hWN,hWU,hWF,hWInv,?_⟩
  intro m Q hQ
  let Xplus := f1JetExp N X
  let Xminus := f1JetExp N (f1JetNeg N X)
  let Q₀ := f1JetExtend N r (const Q)
  let Wadj := f1JetAdjoint N 0 W
  let Qold := old m (const Q)
  have hQConst : s1JetAna N m V (const Q) := by
    intro n hn
    unfold const
    rw [clockCoeffOfCoeffs hBasic N n hn]
    split_ifs
    · exact hQ
    · exact hF1.2.2.2.2.2.2.2.2.2.2.1.1 V hQ.2.1 hQ.2.2.1 m
  have hR' := hBCH.2.2.2.1 N V U r R hr
  have hQ₀A := hR'.2.1 m (const Q) hQConst
  have hOldA : s1JetAna N m U Qold := vertexAnalyticExpAd hF1 hBCH hoU hcU m hXA hXI hQ₀A
  have hXA₁ : s1JetAna N N U Xplus := hBCH.2.1.2.2.1 N U hoU hcU _ hXA hXI
  obtain ⟨hNXA,hNXI,_⟩ := frameNegSkew hF1 hBasic hoU hcU X hXA hXI hXS
  have hXAN : s1JetAna N N U Xminus := hBCH.2.1.2.2.1 N U hoU hcU _ hNXA hNXI
  have hWAdj := hBCH.1.2.2.2.2.2.2.2.2.1 N 0 U W hWA
  have hFirst := adHigherInput hBCH hoU hcU 0 m (N+m+N) (by omega)
    W Wadj Qold hWA hWAdj hOldA
  have hTogether := vertexAdComp hBCH N U hoU hcU 0 N m W Wadj Xplus Xminus Q₀
    le_rfl (by positivity) hWA hWAdj hXA₁ hXAN hQ₀A
  have hReplace := adCongr hBCH hoU (0+N) m hWF hWInv (f7ConstReference hBasic (N := N) hr Q)
  intro d q hq
  have hChange := hFirst d q hq
  have hEq := (hChange.trans ((hTogether d q hq).trans (hReplace d q hq))).symm
  exact (hAna m Q hQ d q hq).trans (by simpa only [zero_add] using hEq)

end ProjectiveTwistorEinsteinGerms.Cards

end
