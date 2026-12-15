module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_selected_old_edge_with_inverse_windows_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_selected_finite_vertex_two_actions_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_flat_phase_good_sector_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_h5_fixed_reference_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_k5_reference_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_finite_phase_square_from_selected_witnesses_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_corrected_raw_edge_actual_principal_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_corrected_stage_log_skew_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_to_launch_forgetful_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_prescribed_frame_old_edge_map_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_old_frame_vertex_principal_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_jet_bch_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_defect_and_constant_v1
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set Metric
open scoped Topology BigOperators

private theorem h5PhaseToContact_scale (q : F1PhasePt) (c : ℂ) (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext a
  fin_cases a <;> simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private theorem h5PhaseToContact_analytic (q : F1PhasePt) (hq : q.2 0 ≠ 0) :
    AnalyticAt ℂ f1PhaseToContact q := by
  have hy (i : Fin 3) : AnalyticAt ℂ (fun z : F1PhasePt => z.1 i) q :=
    ((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
  have hp (i : Fin 3) : AnalyticAt ℂ (fun z : F1PhasePt => z.2 i) q :=
    ((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
  apply analyticAt_pi_iff.mpr
  intro a
  fin_cases a
  · exact hy 0
  · exact hy 1
  · exact (hp 1).div (hp 0) hq
  · exact (hp 2).div (hp 0) hq
  · exact hy 2

private theorem h5PhaseOver_open {V : Set P9Pt} (hV : IsOpen V) : IsOpen (h5PhaseOver V) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  have hp0 : ContinuousAt (fun z : F1PhasePt => z.2 0) q :=
    ((ContinuousLinearMap.proj (R := ℂ) 0).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).continuous.continuousAt
  exact (hp0.eventually_ne hq.1).and
    ((h5PhaseToContact_analytic q hq.1).continuousAt.eventually (hV.mem_nhds hq.2))

private theorem h5PhaseOver_conic (V : Set P9Pt) : f1IsConic (h5PhaseOver V) := by
  intro q hq c hc
  exact ⟨mul_ne_zero hc hq.1, (h5PhaseToContact_scale q c hc).symm ▸ hq.2⟩

private def correctedSection (z : P9Pt) : F1PhasePt := f1ContactToPhase z 1

private def correctedScale (b : ℂ) (q : F1PhasePt) : F1PhasePt := (q.1,b • q.2)

private theorem correctedSectionProjected (z : P9Pt) : f1PhaseToContact (correctedSection z) = z := by
  funext i
  fin_cases i <;> simp [correctedSection, f1PhaseToContact, f1ContactToPhase]

private theorem correctedSectionAnalytic (z : P9Pt) : AnalyticAt ℂ correctedSection z := by
  let pr (j : Fin 5) : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj j
  change AnalyticAt ℂ (fun w : P9Pt =>
    ((![w 0, w 1, w 4] : F1Coord), (![1, 1 * w 2, 1 * w 3] : F1Coord))) z
  refine AnalyticAt.prod ?_ ?_
  · refine AnalyticAt.pi (f := fun j (w : P9Pt) => (![w 0, w 1, w 4] : F1Coord) j) fun j => ?_
    fin_cases j
    · exact (pr 0).analyticAt z
    · exact (pr 1).analyticAt z
    · exact (pr 4).analyticAt z
  · refine AnalyticAt.pi (f := fun j (w : P9Pt) => (![1, 1 * w 2, 1 * w 3] : F1Coord) j) fun j => ?_
    fin_cases j
    · exact analyticAt_const
    · exact analyticAt_const.fun_mul ((pr 2).analyticAt z)
    · exact analyticAt_const.fun_mul ((pr 3).analyticAt z)

private theorem correctedScaleFromSection (q : F1PhasePt) (hq : q ∈ f1ConicSector) :
    correctedScale (q.2 0) (correctedSection (f1PhaseToContact q)) = q := by
  apply Prod.ext
  · funext i
    fin_cases i <;> simp [correctedScale, correctedSection, f1ContactToPhase, f1PhaseToContact]
  · funext i
    fin_cases i <;> simp [correctedScale, correctedSection, f1ContactToPhase, f1PhaseToContact,
      smul_eq_mul, mul_div_cancel₀ _ hq]

private theorem correctedSectionGood (z : P9Pt) : correctedSection z ∈ f1ConicSector := by
  change (1 : ℂ) ≠ 0
  exact one_ne_zero

private theorem correctedScaleSectionChart {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    correctedScale (q.2 0)⁻¹ q = correctedSection (f1PhaseToContact q) := by
  have he := congrArg (correctedScale (q.2 0)⁻¹) (correctedScaleFromSection q hq)
  simpa [correctedScale, smul_smul, inv_mul_cancel₀ hq] using he.symm

private theorem h5PhaseToContact_contactToPhase (x : P9Pt) (t : ℂ) (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase x t) = x := by
  funext a
  fin_cases a <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private theorem rawEdgeLift_analytic (p : P9Pt × ℂ) :
    AnalyticAt ℂ (fun x : P9Pt × ℂ => f1ContactToPhase x.1 x.2) p := by
  have hf (i : Fin 5) : AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 i) p :=
    ((ContinuousLinearMap.proj i : P9Pt →L[ℂ] ℂ).analyticAt p.1).comp analyticAt_fst
  have hg : AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2) p := analyticAt_snd
  change AnalyticAt ℂ (fun x : P9Pt × ℂ =>
    ((![x.1 0, x.1 1, x.1 4] : F1Coord), (![x.2, x.2 * x.1 2, x.2 * x.1 3] : F1Coord))) p
  refine AnalyticAt.prod ?_ ?_
  · refine AnalyticAt.pi (f := fun i (x : P9Pt × ℂ) => (![x.1 0, x.1 1, x.1 4] : F1Coord) i) fun j => ?_
    fin_cases j
    · exact hf 0
    · exact hf 1
    · exact hf 4
  · refine AnalyticAt.pi (f := fun i (x : P9Pt × ℂ) => (![x.2, x.2 * x.1 2, x.2 * x.1 3] : F1Coord) i) fun j => ?_
    fin_cases j
    · exact hg
    · exact hg.fun_mul (hf 2)
    · exact hg.fun_mul (hf 3)

private theorem correctedOfCoeffs (N : ℕ) (P : F1JetSym N) :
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
    rw [← correctedOfCoeffs N P, ← correctedOfCoeffs N Q]
    unfold f1JetOfCoeffs
    refine Finset.sum_congr rfl fun k hk => ?_
    dsimp only
    rw [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) d q hq]

private def s1JetAna (N : ℕ) (m : ℤ) (U : Set F1PhasePt) (P : F1JetSym N) : Prop :=
  ∀ r ≤ N, f1ZIsAnalytic m U (f1JetCoeff N r P)

private theorem rawEdgeExpAd_analytic (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1)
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


private theorem vertexPrincipalAnalytic {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic 0 U P) : AnalyticOnNhd ℂ (f1Principal 0 P) U := by
  have he : f1Principal 0 P = f1Piece (f1ToDrop 0 P) 0 := by
    funext q
    change P 0 q.1 q.2 = P (0 - ((0 : ℕ) : ℤ)) q.1 q.2
    rw [Nat.cast_zero,sub_zero]
  rw [he]
  exact (hP.2.2.2.1 0).1


private theorem localFramePhase_analytic {P : ℂ → P9Pt → P9Pt} {c : ℂ → P9Pt → ℂ}
    {q : F1PhasePt} (hq : q ∈ f1ConicSector)
    (hP : AnalyticAt ℂ (fun x : ℂ × P9Pt => P x.1 x.2) (0,f1PhaseToContact q))
    (hc : AnalyticAt ℂ (fun x : ℂ × P9Pt => c x.1 x.2) (0,f1PhaseToContact q))
    (hn : c 0 (f1PhaseToContact q) ≠ 0) :
    AnalyticAt ℂ (fun v : ℂ × F1PhasePt => f1ContactSymplect (P v.1) (c v.1) v.2) (0,q) := by
  let pr := fun v : ℂ × F1PhasePt => (v.1, f1PhaseToContact v.2)
  have hSnd : AnalyticAt ℂ (fun x : ℂ × F1PhasePt => x.2) (0,q) := analyticAt_snd
  have hProj : AnalyticAt ℂ (fun x : ℂ × F1PhasePt => f1PhaseToContact x.2) (0,q) :=
    (h5PhaseToContact_analytic q hq).comp (g := f1PhaseToContact) (f := fun x : ℂ × F1PhasePt => x.2) hSnd
  have hpr : AnalyticAt ℂ pr (0,q) := analyticAt_fst.prod hProj
  let f := fun v : ℂ × F1PhasePt => P v.1 (f1PhaseToContact v.2)
  let g := fun v : ℂ × F1PhasePt => (c v.1 (f1PhaseToContact v.2))⁻¹ * v.2.2 0
  have hf : AnalyticAt ℂ f (0,q) := hP.comp (g := fun x : ℂ × P9Pt => P x.1 x.2) (f := pr) hpr
  have hc' : AnalyticAt ℂ (fun v : ℂ × F1PhasePt => c v.1 (f1PhaseToContact v.2)) (0,q) :=
    hc.comp (g := fun x : ℂ × P9Pt => c x.1 x.2) (f := pr) hpr
  have hq' : AnalyticAt ℂ (fun v : ℂ × F1PhasePt => v.2.2 0) (0,q) :=
    (((ContinuousLinearMap.proj (R := ℂ) 0 : F1Coord →L[ℂ] ℂ).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).comp
      (ContinuousLinearMap.snd ℂ ℂ F1PhasePt)).analyticAt (0,q)
  have hg : AnalyticAt ℂ g (0,q) := (hc'.inv hn).fun_mul hq'
  exact (rawEdgeLift_analytic (f (0,q),g (0,q))).comp
    (g := fun x : P9Pt × ℂ => f1ContactToPhase x.1 x.2) (f := fun v => (f v,g v)) (hf.prod hg)

private theorem movingFiniteSeries (hCal : T_5_ft14_step_jet_calculus_v1)
    (hPow : T_5_ft13_defect_and_constant_v1) (N : ℕ) (a : ℕ → ℂ → ℂ)
    (ha : ∀ b ≤ N, AnalyticAt ℂ (a b) 0) :
    (∑ b ∈ Finset.range (N+1), parameter N ^ b * jetTrunc N (a b)) =
      jetTrunc N (fun ε => ∑ b ∈ Finset.range (N+1), ε ^ b * a b ε) := by
  obtain ⟨_,_,_,_,_,_,hMul,_,_,hSum,_⟩ := hCal.1
  have hpow (b : ℕ) : AnalyticAt ℂ (fun ε : ℂ => ε ^ b) 0 := analyticAt_id.pow b
  rw [hSum N (Finset.range (N+1)) (fun b ε => ε ^ b * a b ε)
    (fun b hb => (hpow b).fun_mul (ha b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))))]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [hMul N (hpow b) (ha b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))), hPow.2.2.2.2.2.1]

private theorem h5ScalarAd_analytic_mono {m : ℤ} {U U' : Set F1PhasePt} {P : F1ZSym}
    (ho : IsOpen U) (hc : f1IsConic U) (hsub : U ⊆ U')
    (hP : f1ZIsAnalytic m U' P) : f1ZIsAnalytic m U P :=
  ⟨fun d hd q hq => hP.1 d hd q (hsub hq), ho, hc,
    fun r => ⟨(hP.2.2.2.1 r).1.mono hsub,
      fun q hq c hc' => (hP.2.2.2.1 r).2 q (hsub hq) c hc'⟩,
    fun K hK hKU => hP.2.2.2.2 K hK (hKU.trans hsub)⟩

private theorem expAdjoint (hBCH : T_f_1_jet_bch_v1) {N : ℕ} {U : Set F1PhasePt}
    (ho : IsOpen U) (hc : f1IsConic U) {X : F1JetSym N}
    (ha : s1JetAna N 1 U X) (hi : f1JetInIdeal N U X)
    (hs : f1JetEqOn N U (f1JetAdjoint N 1 X) (f1JetNeg N X)) :
    f1JetEqOn N U (f1JetAdjoint N N (f1JetExp N X)) (f1JetExp N (f1JetNeg N X)) :=
  fun d q hq => (hBCH.2.1.2.2.2.2.2 N U ho hc X ha hi d q hq).trans
    (vertexExp_congr hBCH ho hs d q hq)

private theorem vertexAdjointAnalytic (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1)
    (hBasic : T_5_jet_coeff_basic) {N : ℕ} {U : Set F1PhasePt} (ho : IsOpen U) (hc : f1IsConic U)
    {V K Q : F1JetSym N} (hK : s1JetAna N 1 U K) (hKI : f1JetInIdeal N U K)
    (hKS : f1JetEqOn N U (f1JetAdjoint N 1 K) (f1JetNeg N K))
    (hV : f1JetEqOn N U (f1JetExp N K) V) (hQ : s1JetAna N 0 U Q) :
    s1JetAna N 0 U (f1JetAd N N 0 (f1JetAdjoint N N V) V Q) := by
  obtain ⟨hNegA,hNegI,_⟩ := frameNegSkew hF1 hBasic ho hc K hK hKI hKS
  have hAnalytic := rawEdgeExpAd_analytic hF1 hBCH ho hc 0 hNegA hNegI hQ
  have hNegNeg : f1JetNeg N (f1JetNeg N K) = K := by funext d y p; exact neg_neg _
  rw [hNegNeg] at hAnalytic
  have hAdj := expAdjoint hBCH ho hc hK hKI hKS
  have hvstar := vertexAdjoint_congr hF1 hBasic ho hc (m := N) hV
  exact analyticReplace hF1 hAnalytic
    (adCongr hBCH ho N 0 (fun d q hq => (hAdj d q hq).symm.trans (hvstar d q hq)) hV
      (show f1JetEqOn N U Q Q from fun _ _ _ => rfl))

set_option maxHeartbeats 2000000 in
theorem S_9_7_selected_old_edge_with_inverse_windows_v4_v1
    (hVertex : T_9_7_selected_finite_vertex_two_actions_v1)
    (hGood : T_9_7_flat_phase_good_sector_v1)
    (hRefPhase : T_9_7_h5_fixed_reference_phase_v1)
    (hRef : T_h_5_k5_reference_family_v1)
    (hPhaseSquare : T_9_7_actual_finite_phase_square_from_selected_witnesses_v1)
    (hRaw : T_9_7_corrected_raw_edge_actual_principal_v1)
    (hLog : T_9_7_corrected_stage_log_skew_v1)
    (hForget : T_5_9_to_launch_forgetful_v1)
    (hMap : T_9_7_prescribed_frame_old_edge_map_v1)
    (hCompose : T_9_7_old_frame_vertex_principal_composition_v1)
    (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1)
    (hBasic : T_5_jet_coeff_basic) (hRes : T_6_jet_trunc_residue)
    (hCal : T_5_ft14_step_jet_calculus_v1) (hPow : T_5_ft13_defect_and_constant_v1) :
    T_9_7_selected_old_edge_with_inverse_windows_v4 := by
  intro k P a E F W J N p L A S Y C D Z c hPres hW hJ hFR hFull hp hWit hH
  have hBase := hFull.1.2.2 hp
  have hC : IsFiniteContactStage C := (hFR.1.1.1.2.2.2 p hBase).1 N
  have hStrict := (hFR.1.2 p hBase N).1
  have hRead := hStrict.1.1
  have hRawLaw := hStrict.2.1
  have hLift := hWit.1
  have hReg := hWit.2.2.2.2.2.2.2.1
  have hValid := hPhaseSquare P a E F W J N p L A S Y hPres hW hJ hFR hFull hp hWit hH
  have hV := hVertex P a E F N p L A S Y hFR hFull hp hWit (by
    intro i z hz
    obtain ⟨hChart, hPoint, hTime0, _, hTime, hHit, hSlope, hScale, hNor,
      hNor0, hG, hM⟩ := hH i z hz
    exact ⟨hChart, hPoint, hTime0, hTime, hHit, hSlope, hScale, hNor, hNor0, hG, hM⟩)
  classical
  let extendI := fun i z => if h : z ∈ C.chart i then Classical.choose (hV i z h) else Prod.snd
  refine ⟨extendI,?_⟩
  intro Φ Ψ H V i j z hij hCore q hq hqz R r z' B normalized U₀ W₀ hoU₀ hoW₀ hcU₀ hcW₀ hsU₀ hsW₀ hqU₀ hwW₀
  let rawP := fun ε y => (L.raw ε).2.2.1 i j y
  let rawC := fun ε y => (L.raw ε).2.2.2.2.1 i j y
  let raw := fun ε => f1ContactSymplect (rawP ε) (rawC ε)
  let w := R q
  have hw : w ∈ f1ConicSector := hsW₀ hwW₀
  have hwz : f1PhaseToContact w = z' := by
    have hn : ((k5Multiplier i j (f1PhaseToContact q))⁻¹ * q.2 0) ≠ 0 := hw
    exact (h5PhaseToContact_contactToPhase _ _ hn).trans (congrArg (k5Transition i j) hqz)
  obtain ⟨δ, R₀, hδ, hR₀, hTube⟩ := hC.1
  have inChart (l : K5Chart) (x : P9Pt) (hx : CompactModelSky x) : x ∈ C.chart l :=
    hTube l ⟨by simpa [hx.1.1] using hδ, by simpa [hx.1.2.1] using hδ,
      by simpa [hx.1.2.2] using hδ, hx.2.1.trans_lt hR₀, hx.2.2.trans_lt hR₀⟩
  have hz := inChart i z hCore.1
  have hz' := inChart j z' hCore.2.2
  have hOv := hC.2.2.2.1 i j z hz hCore.1.1 hCore.2.1 hz'
  have hResPt : (fun l => residue N (C.point i j z l)) = z' := by
    funext l
    have h0 := congrArg (residue N) (hRead.2.2.2.2 i j z hOv l).2
    change residue N (C.point i j z l) =
      residue N (jetTrunc N (fun ε => ((E.readout N p).lift.raw ε).2.2.1 i j z l)) at h0
    rw [hRes N] at h0
    exact h0.trans (congrArg (fun v : P9Pt => v l) (hRawLaw.2.2 i j z hOv))
  have hOv' : z' ∈ C.overlap j i := by
    rw [← hResPt]
    exact (hC.2.2.2.2.2.1 i j z hOv).1
  have hVj := (Classical.choose_spec (hV j z' hz')) w hw hwz
  obtain ⟨rj, hrj, Oj, Oj', hoOj, hcOj, hwOj, hjSub, hoOj', hcOj', hwOj', hjSub',
    _, hΦj, hΨj, hInvJ, hIniJ, _, hVuJ, hKj, _, _, hjAction⟩ := hVj.2.2 W₀ hoW₀ hcW₀ hsW₀ hwW₀
  obtain ⟨Kj,hKjA,hKjI,hKjS,hKjE⟩ := hKj
  have hVjDef : extendI j z' = Classical.choose (hV j z' hz') := dite_eq_left hz'
  let G := C.overlap j i ∩ correctedSection ⁻¹' Oj'
  let WG := h5PhaseOver G
  have hSect : Continuous correctedSection := continuous_iff_continuousAt.mpr
    fun z => (correctedSectionAnalytic z).continuousAt
  have hoG : IsOpen G := (hC.2.1 j i).1.inter (hoOj'.preimage hSect)
  have hwG : w ∈ WG := by
    refine ⟨hw,?_⟩
    change f1PhaseToContact w ∈ C.overlap j i ∩ correctedSection ⁻¹' Oj'
    rw [hwz]
    refine ⟨hOv',?_⟩
    have hs := hcOj' w hwOj' (w.2 0)⁻¹ (inv_ne_zero hw)
    change correctedSection z' ∈ Oj'
    rw [← hwz, ← correctedScaleSectionChart hw]
    exact hs
  have hWGj : WG ⊆ Oj' := by
    intro v hv
    have he := correctedScaleFromSection v hv.1
    rw [← he]
    exact hcOj' _ hv.2.2 _ hv.1
  have hWGO : WG ⊆ Oj := hWGj.trans hjSub'
  have hoWG := h5PhaseOver_open hoG
  have hcWG := h5PhaseOver_conic G
  let Ui := (U₀ ∩ h5PhaseOver (C.overlap i j)) ∩ R ⁻¹' WG
  have hgUi : Ui ⊆ f1ConicSector := fun _ hx => hsU₀ hx.1.1
  have hqUi : q ∈ Ui := ⟨⟨hqU₀, ⟨hq,hqz.symm ▸ hOv⟩⟩, hwG⟩
  have hoUi : IsOpen Ui := by
    rw [isOpen_iff_mem_nhds]
    intro v hv
    have hRcont := (hGood.2.2 i j v (hgUi hv) hv.2.1).2
    have hLocalS : ∀ᶠ v' in 𝓝 v, v' ∈ U₀ ∩ h5PhaseOver (C.overlap i j) :=
      (hoU₀.inter (h5PhaseOver_open (hC.2.1 i j).1)).mem_nhds hv.1
    exact hLocalS.and (hRcont.eventually (hoWG.mem_nhds hv.2))
  have hcUi : f1IsConic Ui := by
    intro v hv b hb
    refine ⟨⟨hcU₀ v hv.1.1 b hb,h5PhaseOver_conic _ v hv.1.2 b hb⟩,?_⟩
    change R (v.1,b • v.2) ∈ WG
    have he : R (v.1,b • v.2) = ((R v).1, b • (R v).2) := hGood.2.1 i j v b hb
    rw [he]
    exact hcWG _ hv.2 b hb
  let E₀ := fun (f : F1PhasePt → ℂ) q => f (R q)
  have hLocal {U : Set F1PhasePt} (ho : IsOpen U) (hc : f1IsConic U) (hSub : U ⊆ Ui) :
      f4IsAnalyticLocalOpMap WG U r E₀ := by
    have hEq : EqOn (h5TrialRefPhase i j) R U := fun v hv =>
      hRefPhase i j v (hgUi (hSub hv)) (hRawLaw.2.1 i j (hSub hv).1.2.2)
    have hRefMap : MapsTo (h5TrialRefPhase i j) U WG := by
      intro v hv
      rw [hEq hv]
      exact (hSub hv).2
    obtain ⟨⟨hA,hOne,hAdd,hScale,hPrincipal,hProd,hAdj⟩,hFam⟩ :=
      hRef.2.1 i j WG U hoWG ho hcWG hc (fun _ h => h.1) hRefMap (by
        intro v hv hNe
        exact (hRawLaw.2.1 i j (hSub hv).1.2.2).1 hNe)
    refine ⟨⟨hA,hOne,hAdd,hScale,?_,hProd,hAdj⟩,hFam⟩
    intro m p hp
    obtain ⟨hpA,hpP⟩ := hPrincipal m p hp
    exact ⟨hpA, fun v hv => (hpP v hv).trans (congrArg (f1Principal m p) (hEq hv))⟩
  have hVi := (Classical.choose_spec (hV i z hz)) q hq hqz
  obtain ⟨ri,hri,Oi,Oi',hoOi,hcOi,hqOi,hiSub,hoOi',hcOi',hqOi',hiSub',
    _,hΦi,hΨi,hInverse,hIniI,_,hVuI,hKi,_,hiAction,_⟩ := hVi.2.2 Ui hoUi hcUi hgUi hqUi
  obtain ⟨Ki,hKiA,hKiI,hKiS,hKiE⟩ := hKi
  have hViDef : extendI i z = Classical.choose (hV i z hz) := dite_eq_left hz
  have hKiE' : f1JetEqOn N Oi (f1JetExp N Ki) (V i z) := by simpa only [V,H,Ψ,hViDef] using hKiE
  have hKjE' : f1JetEqOn N Oj (f1JetExp N Kj) (V j z') := by simpa only [V,H,Ψ,hVjDef] using hKjE
  have hLocI := hLocal hoOi hcOi hiSub
  have hLocUi := hLocal hoUi hcUi (Subset.rfl : Ui ⊆ Ui)
  obtain ⟨_,_,hBsA,hBsI,hBsS,_,_⟩ := hLog P a E (hForget.1 P k a E hFR) p hBase N i j
  have hWGRev : WG ⊆ h5PhaseOver (C.overlap j i) := fun _ h => ⟨h.1,h.2.1⟩
  obtain ⟨Bold,hBA,hBI,hBS,hExp,hEdge⟩ := hMap N Oi WG r E₀ (V i z) (V j z') Ki Kj B
    hoOi hcOi hoWG hcWG hLocI.1 hKiA hKiI hKiS
    (fun n hn => h5ScalarAd_analytic_mono hoWG hcWG hWGO (hKjA n hn)) (fun d v hv => hKjI d v (hWGO hv))
    (fun d v hv => hKjS d v (hWGO hv)) (fun n hn => h5ScalarAd_analytic_mono hoWG hcWG hWGRev (hBsA n hn))
    (fun d v hv => hBsI d v (hWGRev hv)) (fun d v hv => hBsS d v (hWGRev hv))
    hKiE' (fun d v hv => hKjE' d v (hWGO hv))
  refine ⟨Oi,G,Bold,hoOi,hcOi,hqOi,fun _ h => (hiSub h).1.1,fun _ h => (hiSub h).1.2,
    hoG,fun _ h => h.1, hWGO.trans hjSub, hwG,fun _ h => (hiSub h).2, hLocI,
    hBA,hBI,hBS,hExp,hEdge,?_,?_⟩
  · refine ⟨Oi',Oj',ri,rj,hqOi',hiSub',hWGj,?_,?_⟩
    · refine ⟨hoOi',hcOi',hri,?_,?_,hΦi,?_,?_,?_⟩
      · simpa only [Ψ,hViDef] using hInverse
      · intro v hv
        simpa only [Ψ,hViDef] using hIniI v hv
      · simpa only [Ψ,hViDef] using hΨi
      · simpa only [V,H,Ψ,hViDef] using
          (show f1JetIsUnitary N N Oi' _ from
            ⟨fun d w hw => hVuI.1 d w (hiSub' hw),fun d w hw => hVuI.2 d w (hiSub' hw)⟩)
      · refine ⟨Ki,fun n hn => h5ScalarAd_analytic_mono hoOi' hcOi' hiSub' (hKiA n hn),?_,?_⟩
        · exact fun d v hv => hKiI d v (hiSub' hv)
        · exact fun d v hv => hKiE' d v (hiSub' hv)
    · refine ⟨hoOj',hcOj',hrj,?_,?_,hΦj,?_,?_,?_⟩
      · simpa only [Ψ,hVjDef] using hInvJ
      · intro v hv
        simpa only [Ψ,hVjDef] using hIniJ v hv
      · simpa only [Ψ,hVjDef] using hΨj
      · simpa only [V,H,Ψ,hVjDef] using
          (show f1JetIsUnitary N N Oj' _ from
            ⟨fun d w hw => hVuJ.1 d w (hjSub' hw),fun d w hw => hVuJ.2 d w (hjSub' hw)⟩)
      · refine ⟨Kj,fun n hn => h5ScalarAd_analytic_mono hoOj' hcOj' hjSub' (hKjA n hn),?_,?_⟩
        · exact fun d v hv => hKjI d v (hjSub' hv)
        · exact fun d v hv => hKjE' d v (hjSub' hv)
  have hRaw0 (v : F1PhasePt) (hv : v ∈ Ui) : raw 0 v = R v := by
    have hOvV := hv.1.2.2
    have hPt : rawP 0 (f1PhaseToContact v) = k5Transition i j (f1PhaseToContact v) := by
      simpa only [rawP, ← hLift] using hRawLaw.2.2 i j (f1PhaseToContact v) hOvV
    have hC0 : rawC 0 (f1PhaseToContact v) = k5Multiplier i j (f1PhaseToContact v) := by
      simpa only [rawC, ← hLift] using (hRawLaw.1.1 i j (f1PhaseToContact v) hOvV).2
    change f1ContactToPhase (rawP 0 (f1PhaseToContact v)) ((rawC 0 (f1PhaseToContact v))⁻¹ * v.2 0) = R v
    rw [hPt,hC0]
    rfl
  have hRawAn (v : F1PhasePt) (hv : v ∈ Ui) :
      AnalyticAt ℂ (fun x : ℂ × F1PhasePt => raw x.1 x.2) (0,v) := by
    apply localFramePhase_analytic (hgUi hv)
    · refine AnalyticAt.pi fun l => ?_
      simpa only [rawP,← hLift] using (hRead.2.2.2.2 i j _ hv.1.2.2 l).1
    · simpa only [rawC,← hLift] using (hRawLaw.1.1 i j _ hv.1.2.2).1
    · have hn : raw 0 v ∈ f1ConicSector := (hRaw0 v hv).symm ▸ hv.2.1
      change ((rawC 0 (f1PhaseToContact v))⁻¹ * v.2 0) ≠ 0 at hn
      intro hzero
      rw [hzero,inv_zero,zero_mul] at hn
      exact hn rfl
  have hQSquare : ∀ᶠ v in 𝓝 q, ∀ l : Fin 3,
      jetTrunc N (fun ε => (Φ j ε (raw ε v)).1 l) =
        jetTrunc N (fun ε => (normalized ε (Φ i ε v)).1 l) ∧
      jetTrunc N (fun ε => (Φ j ε (raw ε v)).2 l) =
        jetTrunc N (fun ε => (normalized ε (Φ i ε v)).2 l) := by
    have hProj := (h5PhaseToContact_analytic q hq).continuousAt
    rw [ContinuousAt, hqz] at hProj
    filter_upwards [hProj.eventually (hValid i j z hCore), hoUi.mem_nhds hqUi] with v hV hv l
    exact ⟨(hV v (hgUi hv) rfl).1 l,(hV v (hgUi hv) rfl).2 l⟩
  have normZero (v : F1PhasePt) (hv : v ∈ Oi')
      (he : ∀ l : Fin 3,
       jetTrunc N (fun ε => (Φ j ε (raw ε v)).1 l) =
         jetTrunc N (fun ε => (normalized ε (Φ i ε v)).1 l) ∧
       jetTrunc N (fun ε => (Φ j ε (raw ε v)).2 l) =
         jetTrunc N (fun ε => (normalized ε (Φ i ε v)).2 l)) :
      normalized 0 v = R v := by
    have hvr := hWGj (hiSub (hiSub' hv)).2
    have h0a : Φ i 0 v = v := (hIniI v hv).1
    have h0b : Φ j 0 (R v) = R v := (hIniJ (R v) hvr).1
    have hr := hRaw0 v (hiSub (hiSub' hv))
    apply Prod.ext <;> funext l
    · have h := congrArg (residue N) (he l).1
      rw [hRes N,hRes N,hr,h0a,h0b] at h
      exact h.symm
    · have h := congrArg (residue N) (he l).2
      rw [hRes N,hRes N,hr,h0a,h0b] at h
      exact h.symm
  have hNormAn : AnalyticAt ℂ (fun x : ℂ × F1PhasePt => normalized x.1 x.2) (0,q) := by
    have hzCore (s : Fin 5) : z ∈ D.core (.contact i j s) :=
      ((hFull.2.1 N (.contact i j s)).2.2 (p,z)
        ((hFull.2.1 N (.contact i j s)).2.1 ⟨hp,hCore⟩)).2
    have hmCore : z ∈ D.core (.multiplier i j false) :=
      ((hFull.2.1 N (.multiplier i j false)).2.2 (p,z)
        ((hFull.2.1 N (.multiplier i j false)).2.1 ⟨hp,hCore⟩)).2
    obtain ⟨margin, hm, hParent⟩ := (hFull.2.2 N p hp).1.2.2.2.2.2.2.2.2
    let p₀ : GenerationParam 0 := 0
    let σ := fun x : ℂ × P9Pt => (p₀,x)
    have hσ : AnalyticAt ℂ σ (0,z) := analyticAt_const.prod analyticAt_id
    have hc0 : Y 0 (.multiplier i j false) z ≠ 0 := by
      have he := normZero q hqOi' hQSquare.self_of_nhds
      have hn : normalized 0 q ∈ f1ConicSector := he.symm ▸ hw
      change ((Y 0 (.multiplier i j false) (f1PhaseToContact q))⁻¹ * q.2 0) ≠ 0 at hn
      rw [hqz] at hn
      intro hzero
      rw [hzero,inv_zero,zero_mul] at hn
      exact hn rfl
    apply localFramePhase_analytic (P := fun ε => storedPoint (Y ε) i j)
      (c := fun ε => Y ε (.multiplier i j false)) hq
    · rw [hqz]
      refine AnalyticAt.pi fun l => ?_
      have ha := hReg (.contact i j l) (p₀,0,z) ⟨mem_univ _,mem_closedBall_self le_rfl,
        (hParent _).2.2.1 (hzCore l)⟩
      exact ha.comp (f := σ) hσ
    · rw [hqz]
      have ha := hReg (.multiplier i j false) (p₀,0,z) ⟨mem_univ _,mem_closedBall_self le_rfl,
        (hParent _).2.2.1 hmCore⟩
      exact ha.comp (f := σ) hσ
    · rwa [hqz]
  have hNear : ∀ᶠ v in 𝓝 q, v ∈ Oi' := hoOi'.mem_nhds hqOi'
  have hAnalyticNear : ∀ᶠ v in 𝓝 q,
      AnalyticAt ℂ (fun x : ℂ × F1PhasePt => normalized x.1 x.2) (0,v) := by
    have ht : ContinuousAt (fun v : F1PhasePt => ((0 : ℂ),v)) q :=
      continuousAt_const.prodMk continuousAt_id
    exact ht.eventually hNormAn.eventually_analyticAt
  filter_upwards [hNear,hQSquare,hQSquare.eventually_nhds,hAnalyticNear] with v hv he hNearSquare hvA
  refine ⟨hiSub' hv,?_⟩
  intro Q hQ
  let Qj := f1JetAd N N 0 (f1JetAdjoint N N (V j z')) (V j z') Q
  let Qi := f1JetExtend N r
    (f1JetAd N N 0 (f1JetExp N (f1JetNeg N B)) (f1JetExp N B) Qj)
  have hQj : s1JetAna N 0 Oj Qj :=
    vertexAdjointAnalytic hF1 hBCH hBasic hoOj hcOj hKjA hKjI hKjS hKjE'
      (fun n hn => h5ScalarAd_analytic_mono hoOj hcOj hjSub (hQ n hn))
  obtain ⟨hQi, hBare⟩ := hRaw P a E N p i j L hFR hBase hij hRead hRawLaw hLift Ui G r
    hoG (fun _ h => h.1) (fun _ h => h.1.2) (fun _ h => h.2) hLocUi.1 Qj
    (fun n hn => h5ScalarAd_analytic_mono hoWG hcWG hWGO (hQj n hn))
  have hRight : ∀ u ∈ WG, f1JetPrincipal N 0 Qj u = jetTrunc N (fun ε =>
      ∑ n ∈ Finset.range (N+1), ε ^ n * f1Principal 0 (f1JetCoeff N n Q) (Φ j ε u)) := by
    intro u hu
    have hu' := hWGj hu
    have ha := hjAction (fun n => f1JetCoeff N n Q) hQ u hu'
    rw [correctedOfCoeffs N Q] at ha
    have ha' : f1JetPrincipal N 0 Qj u = ∑ n ∈ Finset.range (N+1), parameter N ^ n *
        jetTrunc N (fun ε => f1Principal 0 (f1JetCoeff N n Q) (Φ j ε u)) := by
      simpa only [Qj,V,H,Ψ,hVjDef] using ha
    refine ha'.trans (movingFiniteSeries hCal hPow N _ fun n hn => ?_)
    have hPhi := hΦj (0,u) ⟨mem_ball_self hrj,hu'⟩
    have hAt := hPhi.comp (g := fun x : ℂ × F1PhasePt => Φ j x.1 x.2) (f := fun a : ℂ => (a,u)) (analyticAt_id.prod analyticAt_const)
    have hZero := (hIniJ u hu').1
    exact (vertexPrincipalAnalytic (hQ n hn) u (hjSub (hjSub' hu'))).comp_of_eq hAt hZero
  have hLeft : f1JetPrincipal N 0 (f1JetAd N N 0 (V i z) (f1JetAdjoint N N (V i z)) Qi) v =
      jetTrunc N (fun ε => ∑ n ∈ Finset.range (N+1),
        ε ^ n * f1Principal 0 (f1JetCoeff N n Qi) (Ψ i z ε v)) := by
    have ha := hiAction (fun n => f1JetCoeff N n Qi) hQi v hv
    rw [correctedOfCoeffs N Qi] at ha
    have ha' : f1JetPrincipal N 0 (f1JetAd N N 0 (V i z) (f1JetAdjoint N N (V i z)) Qi) v =
        ∑ n ∈ Finset.range (N+1), parameter N ^ n *
          jetTrunc N (fun ε => f1Principal 0 (f1JetCoeff N n Qi) (Ψ i z ε v)) := by
      simpa only [V,H,Ψ,hViDef] using ha
    refine ha'.trans (movingFiniteSeries hCal hPow N _ fun n hn => ?_)
    have hPsi : AnalyticAt ℂ (fun x : ℂ × F1PhasePt => Ψ i z x.1 x.2) (0,v) := by
      simpa only [Ψ,hViDef] using hΨi (0,v) ⟨mem_ball_self hri,hv⟩
    have hAt := hPsi.comp (g := fun x : ℂ × F1PhasePt => Ψ i z x.1 x.2) (f := fun a : ℂ => (a,v)) (analyticAt_id.prod analyticAt_const)
    have hZero : Ψ i z 0 v = v := by simpa only [Ψ,hViDef] using (hIniI v hv).2
    exact (vertexPrincipalAnalytic (hQi n hn) v (hiSub (hiSub' hv))).comp_of_eq hAt hZero
  have hvUi := hiSub (hiSub' hv)
  have hvWG : R v ∈ WG := hvUi.2
  have hvJ := hWGj hvWG
  have hInv0 : Ψ i z 0 v = v := by simpa only [Ψ,hViDef] using (hIniI v hv).2
  have hInvAn : AnalyticAt ℂ (fun x : ℂ × F1PhasePt => Ψ i z x.1 x.2) (0,v) := by
    simpa only [Ψ,hViDef] using hΨi (0,v) ⟨mem_ball_self hri,hv⟩
  have hUndo : ∀ᶠ ε in 𝓝 (0 : ℂ), Φ i ε (Ψ i z ε v) = v := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hri] with ε hε
    simpa only [Ψ,hViDef] using (hInverse ε hε v hv).2
  have hTest := hCompose N Ui WG v (R v) (Φ i) (Ψ i z) (Φ j) raw normalized (V i z) (V j z') B r Q
    hoUi hoWG hvUi hvWG (hIniI v hv).1 hInv0 (hRaw0 v hvUi) (hIniJ (R v) hvJ).1 (normZero v hv he)
    (hΦi (0,v) ⟨mem_ball_self hri,hv⟩) hInvAn (hRawAn v hvUi)
    (hΦj (0,R v) ⟨mem_ball_self hrj,hvJ⟩) hvA hUndo
    (fun n hn => h5ScalarAd_analytic_mono hoWG hcWG (hWGO.trans hjSub) (hQ n hn)) (fun n hn => h5ScalarAd_analytic_mono hoWG hcWG hWGO (hQj n hn))
    hQi hRight hBare hLeft hNearSquare
  exact (hEdge 0 Q (fun n hn => h5ScalarAd_analytic_mono hoWG hcWG (hWGO.trans hjSub) (hQ n hn)) 0 v (hiSub' hv)).trans hTest

end ProjectiveTwistorEinsteinGerms.Cards

end
