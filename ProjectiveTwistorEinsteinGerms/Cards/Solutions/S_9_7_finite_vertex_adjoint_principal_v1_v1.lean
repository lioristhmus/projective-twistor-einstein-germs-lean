module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_vertex_adjoint_principal_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_vertex_moving_principal_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_jet_bch_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_defect_and_constant_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_outer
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

private theorem vertexOrderZeroComp (hBCH : T_f_1_jet_bch_v1) (N : ℕ) (U : Set F1PhasePt)
    (ho : IsOpen U) (hc : f1IsConic U) (V VAdj P Q : F1JetSym N)
    (hV : s1JetAna N N U V) (hVA : s1JetAna N N U VAdj) (hP : s1JetAna N 0 U P)
    (hQ : s1JetAna N 0 U Q) (hEq : f1JetEqOn N U Q (f1JetAd N N 0 VAdj V P))
    (hU : f1JetEqOn N U (f1JetProd N N N V VAdj) (f1JetOne N)) :
    f1JetEqOn N U (f1JetAd N N 0 V VAdj Q) P := by
  have hProdA := hBCH.1.2.2.2.2.2.2.2.1
  have hOrd := hBCH.1.2.1 N U ho
  have hCongr := hBCH.1.1 N U ho
  let m : ℤ := (N : ℤ) + 0 + (N : ℤ)
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hLeftOrd := hOrd N N 0 m (le_refl _) hm V Q hV hQ
  have hLeftA := hProdA N N 0 U ho hc V Q hV hQ
  have hMid1 : f1JetEqOn N U (f1JetAd N N 0 V VAdj Q) (f1JetAd N N m V VAdj Q) := by
    intro d q hq
    unfold f1JetAd
    exact (hOrd (N + 0) (N + m) N N (by omega) le_rfl _ _ hLeftA hVA d q hq).symm.trans
      (hCongr (N+m) N _ _ VAdj VAdj (fun e z hz => (hLeftOrd e z hz).symm) (fun _ _ _ => rfl) d q hq)
  have hMid2 : f1JetEqOn N U (f1JetAd N N m V VAdj Q)
      (f1JetAd N N m V VAdj (f1JetAd N N 0 VAdj V P)) := by
    unfold f1JetAd
    exact hCongr (N+m) N _ _ VAdj VAdj
      (hCongr N m V V _ _ (fun _ _ _ => rfl) hEq) (fun _ _ _ => rfl)
  have hComp := vertexAdComp hBCH N U ho hc N N 0 V VAdj VAdj V P (by positivity) (by positivity)
    hV hVA hVA hV hP
  have hOneA : s1JetAna N 0 U (f1JetOne N) :=
    hBCH.1.2.2.2.2.2.2.2.2.2.1 N U ho hc
  intro d q hq
  rw [hMid1 d q hq,hMid2 d q hq,hComp d q hq]
  unfold f1JetAd
  have hLeft : f1JetEqOn N U (f1JetProd N ((N : ℤ) + N) 0 (f1JetProd N N N V VAdj) P) P := by
    intro e z hz
    rw [hCongr ((N : ℤ)+N) 0 _ _ P P hU (fun _ _ _ => rfl) e z hz,
      hOrd 0 ((N : ℤ)+N) 0 0 (by positivity) le_rfl _ _ hOneA hP e z hz]
    exact hBCH.1.2.2.2.1 N U ho hc 0 P hP e z hz
  rw [hCongr ((N : ℤ)+N+0) ((N : ℤ)+N) _ _ _ _ hLeft hU d q hq,
    hOrd 0 ((N : ℤ)+N+0) 0 ((N : ℤ)+N) (by positivity) (by positivity) _ _ hP hOneA d q hq]
  exact hBCH.1.2.2.2.2.1 N U ho hc 0 P hP d q hq

private theorem vertexPrincipalAnalytic {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic 0 U P) : AnalyticOnNhd ℂ (f1Principal 0 P) U := by
  have he : f1Principal 0 P = f1Piece (f1ToDrop 0 P) 0 := by
    funext q
    change P 0 q.1 q.2 = P (0 - ((0 : ℕ) : ℤ)) q.1 q.2
    rw [Nat.cast_zero,sub_zero]
  rw [he]
  exact (hP.2.2.2.1 0).1

set_option maxHeartbeats 1450000 in
theorem S_9_7_finite_vertex_adjoint_principal_v1_v1
    (hMotion : T_9_7_finite_vertex_moving_principal_v1)
    (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1)
    (hBasic : T_5_jet_coeff_basic) (hCal : T_5_ft14_step_jet_calculus_v1)
    (hPow : T_5_ft13_defect_and_constant_v1) (hComp : T_6_jet_multivariate_comp_outer) :
    T_9_7_finite_vertex_adjoint_principal_v1 := by
  intro N U O r Φ Ψ V X VAdj C hr ho hc hoO hcO hOU hΦ hΨ hId hUndo hV hUnit hX hXI hXS hXV hPr P hP Q
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hAdj := hBCH.1.2.2.2.2.2.2.2.2.1
  have hVA : s1JetAna N N U VAdj := hAdj N N U V hV
  have hCN (k : ℕ) (hk : k ≤ N) : f1JetCoeff N k (C P) =
      if k = 0 then P else f1ZZero := clockCoeffOfCoeffs hBasic N k hk _
  have hCP : s1JetAna N 0 U (C P) := by
    intro k hk
    rw [hCN k hk]
    split_ifs
    · exact hP
    · exact hZA.1 U ho hc 0
  have hNegCoef (k : ℕ) :
      f1JetCoeff N k (f1JetNeg N X) = f1ZSmul (-1) (f1JetCoeff N k X) := by
    funext d y p
    unfold f1JetCoeff f1JetNeg f1ZSmul
    rw [map_neg,Polynomial.coeff_neg,neg_one_mul]
  have hXN : s1JetAna N 1 U (f1JetNeg N X) := fun k hk => by
    rw [hNegCoef k]
    exact hZA.2.2.2.2.1 U 1 _ _ (hX k hk)
  have hNI : f1JetInIdeal N U (f1JetNeg N X) := by
    intro d q hq
    rw [hNegCoef 0]
    change (-1 : ℂ) * f1JetCoeff N 0 X d q.1 q.2 = 0
    rw [hXI d q hq,mul_zero]
  have hXVInv : f1JetEqOn N U (f1JetExp N (f1JetNeg N X)) VAdj := by
    have hAE := hBCH.2.1.2.2.2.2.2 N U ho hc X hX hXI
    have hAdjXY := vertexAdjoint_congr hF1 hBasic ho hc (m := N) hXV
    have hExpEq := vertexExp_congr hBCH ho hXS
    exact fun d q hq => (hExpEq d q hq).symm.trans
      ((hAE d q hq).symm.trans (hAdjXY d q hq))
  have hEqQ : f1JetEqOn N U
      (f1JetAd N N 0 (f1JetExp N (f1JetNeg N X)) (f1JetExp N X) (C P)) Q := by
    unfold Q f1JetAd
    exact hBCH.1.1 N U ho (N+0) N _ _ _ _ (hBCH.1.1 N U ho N 0 _ _ (C P) (C P) hXVInv
      (fun _ _ _ => rfl)) hXV
  have hE := vertexAnalyticExpAd hF1 hBCH ho hc 0 hXN hNI hCP
  have hNegNeg : f1JetNeg N (f1JetNeg N X) = X := by
    funext d y p
    exact neg_neg _
  rw [hNegNeg] at hE
  have hQA : s1JetAna N 0 U Q := fun k hk =>
    hZA.2.2.2.2.2.2.2.2.2.1 U 0 _ _ (hE k hk) ((s1JetEqOn_iff_coeff N).1 hEqQ k hk)
  have hCancel : f1JetEqOn N U (f1JetAd N N 0 V VAdj Q) (C P) :=
    vertexOrderZeroComp hBCH N U ho hc V VAdj (C P) Q hV hVA hCP hQA (fun _ _ _ => rfl) hUnit.2
  refine ⟨hQA,?_⟩
  let obs := f1Principal 0 P
  let f := fun k => f1Principal 0 (f1JetCoeff N k Q)
  let F := fun x : ℂ × F1PhasePt => ∑ k ∈ Finset.range (N+1), x.1 ^ k * f k x.2
  let G := fun x : ℂ × F1PhasePt => F (x.1,Ψ x.1 x.2)
  have hObs : AnalyticOnNhd ℂ obs U := vertexPrincipalAnalytic hP
  have hfa (k : ℕ) (hk : k ≤ N) : AnalyticOnNhd ℂ (f k) U :=
    vertexPrincipalAnalytic (hQA k hk)
  have hFA (w : F1PhasePt) (hw : w ∈ U) : AnalyticAt ℂ F (0,w) := by
    refine Finset.analyticAt_fun_sum _ fun k hk => ?_
    have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hs : AnalyticAt ℂ (fun x : ℂ × F1PhasePt => x.2) (0,w) := analyticAt_snd
    have hkComp : AnalyticAt ℂ (f k ∘ fun x : ℂ × F1PhasePt => x.2) (0,w) :=
      (hfa k hkn w hw).comp hs
    exact (analyticAt_fst.pow k).fun_mul hkComp
  obtain ⟨_,_,hConst,_,_,_,hMul,_,_,hSum,_,_,_,hEq,_,_⟩ := hCal.1
  have hJet (Y : ℂ → F1PhasePt) (hY : AnalyticAt ℂ Y 0) (hy : Y 0 ∈ U) :
      jetTrunc N (fun ε => F (ε,Y ε)) =
        ∑ k ∈ Finset.range (N+1), parameter N ^ k * jetTrunc N (fun ε => f k (Y ε)) := by
    have hCompA (k : ℕ) (hk : k ≤ N) : AnalyticAt ℂ (fun ε => f k (Y ε)) 0 :=
      (hfa k hk (Y 0) hy).comp hY
    have hPowA (k : ℕ) : AnalyticAt ℂ (fun ε : ℂ => ε ^ k) 0 := analyticAt_id.pow k
    unfold F
    rw [hSum N (Finset.range (N+1)) (fun k ε => ε ^ k * f k (Y ε)) (fun k hk =>
      (hPowA k).fun_mul (hCompA k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hMul N (hPowA k) (hCompA k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))),hPow.2.2.2.2.2.1]
  have hScalarConst (w : F1PhasePt) :
      f1JetPrincipal N 0 (C P) w = algebraMap ℂ (JetAlgebra N) (obs w) := by
    change (∑ k ∈ Finset.range (N+1),
      (if k = 0 then P else f1ZZero) 0 w.1 w.2 • parameter N ^ k) = _
    rw [Finset.sum_eq_single 0]
    · simp [obs,f1Principal,Algebra.smul_def]
    · intro k _ hk
      simp [hk,f1ZZero]
    · intro h
      exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ N))).elim
  have hSeries (w : F1PhasePt) (hw : w ∈ O) :
      jetTrunc N (fun ε => G (ε,w)) = jetTrunc N (fun _ => obs w) := by
    have hW0 : Ψ 0 w ∈ U := (hId w hw).2.symm ▸ hOU hw
    have hΨw : AnalyticAt ℂ (fun ε => Ψ ε w) 0 :=
      (hΨ (0,w) ⟨mem_ball_self hr,hw⟩).comp (f := fun ε : ℂ => (ε,w))
        (analyticAt_id.prod analyticAt_const)
    have hVSmall (k : ℕ) (hk : k ≤ N) : f1ZIsAnalytic N O (f1JetCoeff N k V) := by
      have h := hV k hk
      exact ⟨fun e he q hq => h.1 e he q (hOU hq),hoO,hcO,
        (fun j => ⟨(h.2.2.2.1 j).1.mono hOU,fun q hq t ht => (h.2.2.2.1 j).2 q (hOU hq) t ht⟩),
        fun K hK hKO => h.2.2.2.2 K hK (hKO.trans hOU)⟩
    have hMov := hMotion N O U Ψ V VAdj hoO hcO hOU hVSmall
      hPr (fun k => f1JetCoeff N k Q) hQA w hw
    rw [vertexOfCoeffs N Q] at hMov
    have hC0 : f1JetPrincipal N 0 (f1JetAd N N 0 V VAdj Q) w =
        f1JetPrincipal N 0 (C P) w := hCancel 0 w (hOU hw)
    rw [hC0,hScalarConst w] at hMov
    exact (hJet (fun ε => Ψ ε w) hΨw hW0).trans (hMov.symm.trans (hConst N _).symm)
  intro w hw
  have hw0 := hId w hw
  let Y := fun ε => Φ ε w
  have hY : AnalyticAt ℂ Y 0 := (hΦ (0,w) ⟨mem_ball_self hr,hw⟩).comp
    (f := fun ε : ℂ => (ε,w)) (analyticAt_id.prod analyticAt_const)
  have hY0 : Y 0 = w := hw0.1
  have hGA : AnalyticAt ℂ G (0,w) :=
    (hFA w (hOU hw)).comp_of_eq (analyticAt_fst.prod (hΨ (0,w) ⟨mem_ball_self hr,hw⟩))
      (Prod.ext rfl hw0.2)
  have hNear : ∀ᶠ x in 𝓝 w, x ∈ O := hoO.mem_nhds hw
  have hs : AnalyticAt ℂ (fun x : ℂ × F1PhasePt => x.2) (0,w) := analyticAt_snd
  have hOG : AnalyticAt ℂ (obs ∘ fun x : ℂ × F1PhasePt => x.2) (0,w) :=
    (hObs w (hOU hw)).comp hs
  have hMove := hComp F1PhasePt N G (fun x => obs x.2) Y hY
    (by rw [hY0]; exact hGA)
    (by rw [hY0]; exact hOG)
    (by rw [hY0]; exact hNear.mono fun q hq => (hEq N _ _).1 (hSeries q hq))
  have hLeft : jetTrunc N (fun ε => G (ε,Y ε)) = jetTrunc N (fun ε => F (ε,w)) := by
    apply hCal.1.2.1 N
    filter_upwards [ball_mem_nhds (0 : ℂ) hr] with ε hε
    change F (ε, Ψ ε (Φ ε w)) = F (ε,w)
    rw [hUndo ε hε w hw]
  have hFin : jetTrunc N (fun ε => F (ε,w)) = f1JetPrincipal N 0 Q w := by
    refine (hJet (fun _ => w) analyticAt_const (hOU hw)).trans ?_
    unfold f1JetPrincipal
    rw [← vertexOfCoeffs N Q]
    unfold f1JetOfCoeffs
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hConst N,Algebra.smul_def,mul_comm]
    rfl
  exact (hLeft.trans hFin).symm.trans hMove

end ProjectiveTwistorEinsteinGerms.Cards

end
