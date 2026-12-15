module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_old_operator_triple_on_stored_overlap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_jet_bch_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import Mathlib.Algebra.Polynomial.Eval.Coeff

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_phase_cocycle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_flat_phase_good_sector_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_k5_reference_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_prescribed_frame_old_edge_map_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_old_triple_normalized_from_tests_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_defect_and_constant_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_outer

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter Metric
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

private theorem expAdjoint (hBCH : T_f_1_jet_bch_v1) {N : ℕ} {U : Set F1PhasePt}
    (ho : IsOpen U) (hc : f1IsConic U) {X : F1JetSym N}
    (ha : s1JetAna N 1 U X) (hi : f1JetInIdeal N U X)
    (hs : f1JetEqOn N U (f1JetAdjoint N 1 X) (f1JetNeg N X)) :
    f1JetEqOn N U (f1JetAdjoint N N (f1JetExp N X)) (f1JetExp N (f1JetNeg N X)) :=
  fun d q hq => (hBCH.2.1.2.2.2.2.2 N U ho hc X ha hi d q hq).trans
    (vertexExp_congr hBCH ho hs d q hq)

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

private theorem s7CoordY_isAnalytic {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) (s : Fin 3) :
    f1ZIsAnalytic 0 U (f1ZCoordY s) := by
  refine ⟨fun d hd q _ => by unfold f1ZCoordY f1OfDrop; rw [ite_eq_right (by omega)],
    hU, hUc, fun r => ⟨fun q _ => by
      unfold f1Piece f1ToDrop f1ZCoordY f1OfDrop f1DropQ0
      have hEq : (fun z : F1PhasePt => if 0 - (r : ℤ) ≤ 0 then if (0 - (0 - (r : ℤ))).toNat = 0 then z.1 s else 0 else 0) =
          fun z => if r = 0 then z.1 s else 0 := by
        ext z; rw [ite_eq_left (by omega : 0 - (r : ℤ) ≤ 0), show (0 - (0 - (r : ℤ))).toNat = r by omega]
      rw [hEq]; by_cases hr : r = 0
      · simp only [hr, ↓reduceIte]
        exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) s).comp
          (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
      · simp only [hr, ↓reduceIte]; exact analyticAt_const,
    fun q _ c _ => by
      unfold f1Piece f1ToDrop f1ZCoordY f1OfDrop f1DropQ0
      rw [ite_eq_left (by omega : 0 - (r : ℤ) ≤ 0), show (0 - (0 - (r : ℤ))).toNat = r by omega]
      cases r <;> simp⟩,
    fun K hK _ => by
      by_cases hne : K.Nonempty
      · have hc : ContinuousOn (fun q : F1PhasePt => ‖q.1 s‖) K :=
          (((continuous_apply s).comp continuous_fst).norm).continuousOn
        obtain ⟨q0, _, hq0⟩ := hK.exists_isMaxOn hne hc
        refine ⟨‖q0.1 s‖, 1, norm_nonneg _, one_pos, fun r q hq => ?_⟩
        unfold f1ToDrop f1ZCoordY f1OfDrop f1DropQ0
        rw [ite_eq_left (by omega : 0 - (r : ℤ) ≤ 0), show (0 - (0 - (r : ℤ))).toNat = r by omega]
        cases r with
        | zero => simpa using isMaxOn_iff.mp hq0 q hq
        | succ r => simp only [Nat.succ_ne_zero, ↓reduceIte, norm_zero]; positivity
      · refine ⟨0, 1, le_rfl, one_pos, fun r q hq => absurd ⟨q, hq⟩ hne⟩⟩

/-- Helper: `f1ZProd m n f1ZZero Q = 0` and `f1ZProd m n P f1ZZero = 0`. -/
private theorem tripleFormal {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (h : f1ZIsAnalytic m U P) : f1ZIsFormalAnalytic m U P :=
  ⟨h.2.1,h.2.2.1,h.1,h.2.2.2.1⟩

private theorem tripleUnitAd (hBCH : T_f_1_jet_bch_v1)
    {N : ℕ} {U : Set F1PhasePt} (ho : IsOpen U) (hc : f1IsConic U)
    (Q : F1JetSym N) (hQ : s1JetAna N 0 U Q) :
    f1JetEqOn N U (f1JetAd N N 0 (f1JetOne N) (f1JetOne N) Q) Q := by
  have hOne := hBCH.1.2.2.2.2.2.2.2.2.2.1 N U ho hc
  have hBounds := hBCH.1.2.1 N U ho
  have hL : f1JetEqOn N U (f1JetProd N N 0 (f1JetOne N) Q) Q := by
    intro d q hq
    rw [hBounds 0 N 0 0 (by omega) le_rfl _ _ hOne hQ d q hq]
    exact hBCH.1.2.2.2.1 N U ho hc 0 _ hQ d q hq
  unfold f1JetAd
  intro d q hq
  rw [hBCH.1.1 N U ho (N+0) N _ _ _ _ hL (fun _ _ _ => rfl) d q hq,
    hBounds 0 (N+0) 0 N (by omega) (by omega) _ _ hQ hOne d q hq]
  exact hBCH.1.2.2.2.2.1 N U ho hc 0 _ hQ d q hq

set_option maxHeartbeats 1800000 in
theorem S_9_7_old_operator_triple_on_stored_overlap_v1_v1
    (hCocycle : T_9_7_stored_phase_cocycle_v1)
    (hGood : T_9_7_flat_phase_good_sector_v1)
    (hRef : T_h_5_k5_reference_family_v1)
    (hMap : T_9_7_prescribed_frame_old_edge_map_v1)
    (hTriple : T_9_7_old_triple_normalized_from_tests_v1)
    (hCal : T_5_ft14_step_jet_calculus_v1) (hPow : T_5_ft13_defect_and_constant_v1)
    (hOuter : T_6_jet_multivariate_comp_outer)
    (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1)
    (hBasic : T_5_jet_coeff_basic) :
    T_9_7_old_operator_triple_on_stored_overlap_v1 := by
  intro k P a W B p N i j l U V Z Bij Bjl Bil r R A Op Test ha hB hp
    hoU hcU hsU hoV hcV hsV hoZ hcZ hsZ hIJ hJL hIL hLI hChart
    hBij hIij hSij hBjl hIjl hSjl hBil hIil hSil hPath hTestIJ hTestJL hTestIL C
  let U2 := f1JetProd N N N (f1JetExp N Bij) (f1JetExtend N (r i j) (f1JetExp N Bjl))
  let O : F1JetSym N := fun _ _ _ => 0
  have hNegO : f1JetNeg N O = O := by funext d q w; simp [f1JetNeg,O]
  obtain ⟨hOA,hOI,hOS⟩ := tripleJetZeroData hF1 hBasic N V hoV hcV
  obtain ⟨hnBjl,hnIjl,hnSjl⟩ := frameNegSkew hF1 hBasic hoV hcV Bjl hBjl hIjl hSjl
  have hNNjl : f1JetNeg N (f1JetNeg N Bjl) = Bjl := by funext d q w; exact neg_neg _
  obtain ⟨X,hXA,hXI,hXS,hXexp,hAct⟩ :=
    hMap N U V (r i j) (fun f q => f (R i j q)) (f1JetExp N Bij) (f1JetExp N O)
      Bij O (f1JetNeg N Bjl) hoU hcU hoV hcV hIJ hBij hIij hSij hOA hOI hOS hnBjl hnIjl hnSjl
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  have hO1 : f1JetEqOn N V (f1JetExp N O) (f1JetOne N) := tripleExpZero hBCH N V hoV hcV
  have hOadj0 := expAdjoint hBCH hoV hcV hOA hOI hOS
  rw [hNegO] at hOadj0
  have hOadj : f1JetEqOn N V (f1JetAdjoint N N (f1JetExp N O)) (f1JetOne N) :=
    fun d q hq => (hOadj0 d q hq).trans (hO1 d q hq)
  have hEij := hBCH.2.2.2.1 N V U (r i j) (fun f q => f (R i j q)) hIJ
  have hEjl := hBCH.2.2.2.1 N Z V (r j l) (fun f q => f (R j l q)) hJL
  have hEil := hBCH.2.2.2.1 N Z U (r i l) (fun f q => f (R i l q)) hIL
  have hW1 : f1JetEqOn N V (f1JetProd N N N (f1JetExp N Bjl)
      (f1JetAdjoint N N (f1JetExp N O))) (f1JetExp N Bjl) := by
    have hE := hBCH.2.1.2.2.1 N V hoV hcV Bjl hBjl hIjl
    have hOne := hBCH.1.2.2.2.2.2.2.2.2.2.1 N V hoV hcV
    intro d q hq
    rw [hBCH.1.1 N V hoV N N _ _ _ _ (fun _ _ _ => rfl) hOadj d q hq,
      hBCH.1.2.1 N V hoV N N 0 N le_rfl (by omega) _ _ hE hOne d q hq]
    exact hBCH.1.2.2.2.2.1 N V hoV hcV N _ hE d q hq
  rw [hNNjl] at hXexp
  have hXU₂ : f1JetEqOn N U (f1JetExp N X) U2 := by
    intro d q hq
    exact (hXexp d q hq).trans
      (hBCH.1.1 N U hoU N N _ _ _ _ (fun _ _ _ => rfl) (hEij.1 _ _ hW1) d q hq)
  have hU₂star : f1JetEqOn N U (f1JetAdjoint N N U2) (f1JetExp N (f1JetNeg N X)) := by
    intro d q hq
    exact (vertexAdjoint_congr hF1 hBasic hoU hcU (m := N) hXU₂ d q hq).symm.trans
      (expAdjoint hBCH hoU hcU hXA hXI hXS d q hq)
  have hCompAct (Q : F1JetSym N) (hQ : s1JetAna N 0 Z Q) :
      f1JetEqOn N U (f1FiniteOverlapMap N (r i j) X 0 (f1JetExtend N (r j l) Q))
        (Op i j Bij (Op j l Bjl Q)) := by
    let Q₀ := f1JetExtend N (r j l) Q
    let Q₁ := f1JetAd N N 0 (f1JetAdjoint N N (f1JetExp N O)) (f1JetExp N O) Q₀
    have hQ₀ := hEjl.2.1 0 Q hQ
    have hQ₁ : f1JetEqOn N V Q₁ Q₀ := by
      intro d q hq
      exact (adCongr hBCH hoV N 0 hOadj hO1 (show f1JetEqOn N V Q₀ Q₀ from fun _ _ _ => rfl) d q hq).trans
        (tripleUnitAd hBCH hoV hcV Q₀ hQ₀ d q hq)
    have hBare : f1JetEqOn N V
        (f1JetAd N N 0 (f1JetExp N Bjl) (f1JetExp N (f1JetNeg N Bjl)) Q₁)
        (Op j l Bjl Q) :=
      adCongr hBCH hoV N 0 (fun _ _ _ => rfl) (fun _ _ _ => rfl) hQ₁
    have hAct' := hAct 0 Q₀ hQ₀
    dsimp only at hAct'
    rw [hNNjl] at hAct'
    have hA := expAdjoint hBCH hoU hcU hBij hIij hSij
    intro d q hq
    exact (hAct' d q hq).trans
      (adCongr hBCH hoU N 0 (fun _ _ _ => rfl) hA (hEij.1 _ _ hBare) d q hq)
  have hRefTri (Q : F1JetSym N) (hQ : s1JetAna N 0 Z Q) :
      f1JetEqOn N U (f1JetExtend N (r i j) (f1JetExtend N (r j l) Q))
        (f1JetExtend N (r i l) Q) := by
    refine (s1JetEqOn_iff_coeff N).2 fun n hn d q hq => ?_
    unfold f1JetExtend
    rw [clockCoeffOfCoeffs hBasic N n hn,clockCoeffOfCoeffs hBasic N n hn,
      clockCoeffOfCoeffs hBasic N n hn]
    exact hRef.2.2 i j l Z 0 _ (tripleFormal (hQ n hn)) d q
      ⟨(hChart q hq).1,fun hn => (hChart q hq).2 (hn.elim Or.inl (fun a => Or.inr (Or.inl a)))⟩
  have hCompTest (Q : F1JetSym N) (hQ : s1JetAna N 0 Z Q) :
      ∀ q ∈ U, f1JetPrincipal N 0 (Op i j Bij (Op j l Bjl Q)) q =
        f1JetPrincipal N 0 (Op i l Bil Q) q := by
    intro q hq
    let Qj := Op j l Bjl Q
    have hQj : s1JetAna N 0 V Qj :=
      vertexAnalyticExpAd hF1 hBCH hoV hcV 0 hBjl hIjl (hEjl.2.1 0 Q hQ)
    let v := fun ε => A i j ε q
    let g := fun x : ℂ × F1PhasePt => Test Qj x.1 x.2
    let f := fun x : ℂ × F1PhasePt => Test Q x.1 (A j l x.1 x.2)
    obtain ⟨hvV,hA,hJ,hvZ,hDomain⟩ := hPath q hq
    have hv : AnalyticAt ℂ v 0 :=
      hA.comp (g := fun x : ℂ × F1PhasePt => A i j x.1 x.2) (f := fun ε : ℂ => (ε,q))
        (analyticAt_id.prod analyticAt_const)
    have hAeq : ∀ᶠ ε in 𝓝 (0 : ℂ), A j l ε (v ε) = A i l ε q := by
      filter_upwards [hDomain] with ε hε
      exact ((hCocycle P a W B ha hB p hp ε hε.1).2.2 i j l q
        ⟨hsU hq,hε.2.1⟩ ⟨hε.2.2.1,hε.2.2.2⟩).2
    have hZ₀ : A j l 0 (v 0) = A i l 0 q := hAeq.self_of_nhds
    have hTestD : AnalyticAt ℂ (fun x : ℂ × F1PhasePt => Test Q x.1 x.2) (0,A i l 0 q) :=
      finiteSeriesAnalytic hQ hvZ
    have hg : AnalyticAt ℂ g (0,v 0) := finiteSeriesAnalytic hQj hvV
    have hf : AnalyticAt ℂ f (0,v 0) :=
      hTestD.comp_of_eq (analyticAt_fst.prod hJ) (Prod.ext rfl hZ₀)
    have hNearV : ∀ᶠ w in 𝓝 (v 0), w ∈ V := hoV.mem_nhds hvV
    have hSame : ∀ᶠ w in 𝓝 (v 0), jetTrunc N (fun ε => g (ε,w)) = jetTrunc N (fun ε => f (ε,w)) :=
      hNearV.mono fun w hw =>
        (finiteSeriesJet hCal hPow N Qj w).trans (hTestJL Q hQ w hw)
    have hTransport := finiteOuterCongruence hOuter hCal N g f v hv hg hf hSame
    have hReplace := hCal.1.2.1 N (hAeq.mono fun ε h => congrArg (Test Q ε) h)
    exact (hTestIJ Qj hQj q hq).trans (hTransport.trans (hReplace.trans (hTestIL Q hQ q hq).symm))
  have hSector : IsOpen f1ConicSector ∧ f1IsConic f1ConicSector := by
    have h := hGood.1 Set.univ isOpen_univ
    have he : {q ∈ f1ConicSector | f1PhaseToContact q ∈ (Set.univ : Set P9Pt)} = f1ConicSector := by
      ext q
      simp
    change IsOpen {q ∈ f1ConicSector | f1PhaseToContact q ∈ (Set.univ : Set P9Pt)} ∧
      f1IsConic {q ∈ f1ConicSector | f1PhaseToContact q ∈ (Set.univ : Set P9Pt)} at h
    rwa [he] at h
  apply hTriple N U V (r i j) (fun f q => f (R i j q)) Bij Bjl Bil hoU hcU hoV hcV hIJ
    hBij hIij hSij hBjl hIjl hSjl hBil hIil hSil
  intro s q hq Ys
  let Q := f1JetOfCoeffs N fun n => if n = 0 then r l i (f1ZCoordY s) else f1ZZero
  have hY := s7CoordY_isAnalytic hSector.1 hSector.2 s
  have hYI := (hLI.2.2.2.2.1 0 _ hY).1
  have hQ : s1JetAna N 0 Z Q := by
    intro n hn
    unfold Q
    rw [clockCoeffOfCoeffs hBasic N n hn]
    split_ifs
    · exact hYI
    · exact hF1.2.2.2.2.2.2.2.2.2.2.1.1 Z hoZ hcZ 0
  have hRet : f1JetEqOn N U (f1JetExtend N (r i l) Q) Ys := by
    refine (s1JetEqOn_iff_coeff N).2 fun n hn d q' hq' => ?_
    unfold f1JetExtend Q Ys
    rw [clockCoeffOfCoeffs hBasic N n hn,clockCoeffOfCoeffs hBasic N n hn,
      clockCoeffOfCoeffs hBasic N n hn]
    by_cases h0 : n = 0
    · rw [ite_eq_left h0,ite_eq_left h0]
      have hDiag : h5TrialRefPhase i i q' ∈ f1ConicSector := by
        simpa [h5TrialRefPhase] using hsU hq'
      have hret := hRef.2.2 i l i f1ConicSector 0 _ (tripleFormal hY) d q'
        ⟨hDiag, fun hn => (hChart q' hq').2 (Or.inr (Or.inr (hn.elim id Ne.symm)))⟩
      exact hret.trans (congrArg (fun F : F1ZSym => F d q'.1 q'.2) (congrFun (hRef.1 i) (f1ZCoordY s)))
    · rw [ite_eq_right h0,ite_eq_right h0]
      have hzero : f1ZSmul 0 f1ZZero = f1ZZero := by funext d y p; simp [f1ZSmul,f1ZZero]
      have hh := hIL.2.2.2.1 0 f1ZZero d q' hq'
      simpa only [hzero,f1ZSmul,zero_mul,f1ZZero] using hh
  have hExt0 := hRefTri Q hQ
  have hAd1 : f1JetEqOn N U (f1JetAd N N 0 U2 (f1JetAdjoint N N U2) Ys)
      (f1FiniteOverlapMap N (r i j) X 0 (f1JetExtend N (r j l) Q)) :=
    adCongr hBCH hoU N 0 (fun d q hq => (hXU₂ d q hq).symm) hU₂star
      (fun d q hq => ((hExt0 d q hq).trans (hRet d q hq)).symm)
  have hAd2 : f1JetEqOn N U (Op i l Bil Q)
      (f1JetAd N N 0 (f1JetExp N Bil) (f1JetExp N (f1JetNeg N Bil)) Ys) :=
    adCongr hBCH hoU N 0 (fun _ _ _ => rfl) (fun _ _ _ => rfl) hRet
  exact (hAd1 0 q hq).trans ((hCompAct Q hQ 0 q hq).trans
    ((hCompTest Q hQ q hq).trans (hAd2 0 q hq)))

end ProjectiveTwistorEinsteinGerms.Cards

end
