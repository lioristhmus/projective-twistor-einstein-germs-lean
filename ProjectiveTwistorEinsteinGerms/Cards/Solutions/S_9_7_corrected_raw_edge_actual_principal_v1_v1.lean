module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_corrected_raw_edge_actual_principal_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_corrected_source_moving_observation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_corrected_stage_log_skew_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_to_launch_forgetful_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_jet_bch_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_lift_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_4_strict_source_tractor_v2
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set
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

private theorem vertexPrincipalAnalytic {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic 0 U P) : AnalyticOnNhd ℂ (f1Principal 0 P) U := by
  have he : f1Principal 0 P = f1Piece (f1ToDrop 0 P) 0 := by
    funext q
    change P 0 q.1 q.2 = P (0 - ((0 : ℕ) : ℤ)) q.1 q.2
    rw [Nat.cast_zero,sub_zero]
  rw [he]
  exact (hP.2.2.2.1 0).1

private theorem h5JetCoeff_neg (M r : ℕ) (B : F1JetSym M) :
    f1JetCoeff M r (f1JetNeg M B) = f1ZSmul (-1) (f1JetCoeff M r B) := by
  funext d y p
  let c := (Polynomial.lcoeff ℂ r).comp (coefficientPolynomial M)
  change c (-(B d y p)) = (-1 : ℂ) * c (B d y p)
  simp

set_option maxHeartbeats 1300000 in
theorem S_9_7_corrected_raw_edge_actual_principal_v1_v1
    (hOld : T_9_7_corrected_source_moving_observation_v1)
    (hSkew : T_9_7_corrected_stage_log_skew_v1) (hLegacy : T_5_9_to_launch_forgetful_v1)
    (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1)
    (hCal : T_5_ft14_step_jet_calculus_v1) (hLift : T_6_jet_lift_analytic)
    (hTruncLift : T_6_jet_trunc_lift) (hComp : T_6_jet_multivariate_comp_congruent) :
    T_9_7_corrected_raw_edge_actual_principal_v1 := by
  intro k P a E N p i j L C G B R raw hFR hp hij hRead hSc hL U D r hd hD hu hR hLoc Q hQ A
  let V := h5PhaseOver D
  let J := f1JetAd N N 0 (f1JetExp N (f1JetNeg N B)) (f1JetExp N B) Q
  let f := fun b (w : P9Pt) => f1Principal 0 (f1JetCoeff N b Q) (correctedSection w)
  let F := fun x : ℂ × P9Pt => ∑ b ∈ Finset.range (N+1), x.1 ^ b * f b x.2
  have hV := h5PhaseOver_open hd
  have hc := h5PhaseOver_conic D
  have hSub : V ⊆ h5PhaseOver (C.overlap j i) := fun q hq => ⟨hq.1,hD hq.2⟩
  have hB := hSkew P a E (hLegacy.1 P k a E hFR) p hp N i j
  have hZA := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hNB (b : ℕ) (hb : b ≤ N) :
      f1ZIsAnalytic 1 V (f1JetCoeff N b (f1JetNeg N B)) := by
    rw [h5JetCoeff_neg]
    have h := hB.2.2.1 b hb
    have h' : f1ZIsAnalytic 1 V (f1JetCoeff N b B) :=
      ⟨fun d hd w hw => h.1 d hd w (hSub hw),hV,hc,
        fun k => ⟨(h.2.2.2.1 k).1.mono hSub,fun w hw t ht => (h.2.2.2.1 k).2 w (hSub hw) t ht⟩,
        fun K hK hKV => h.2.2.2.2 K hK (hKV.trans hSub)⟩
    exact hZA.2.2.2.2.1 V 1 (-1) _ h'
  have hNI : f1JetInIdeal N V (f1JetNeg N B) := by
    intro d q hq
    rw [h5JetCoeff_neg]
    change (-1 : ℂ) * f1JetCoeff N 0 B d q.1 q.2 = 0
    rw [hB.2.2.2.1 d q (hSub hq),mul_zero]
  have hNegNeg : f1JetNeg N (f1JetNeg N B) = B := by
    funext d x y
    exact neg_neg _
  have hJA : s1JetAna N 0 V J := by
    have h := rawEdgeExpAd_analytic hF1 hBCH hV hc 0 hNB hNI hQ
    rw [hNegNeg] at h
    exact h
  have hExt := hBCH.2.2.2.1 N V U r (fun f q => f (R q)) hLoc
  refine ⟨hExt.2.1 0 J hJA,?_⟩
  intro q hq
  have hAtR : f1JetPrincipal N 0 A q = f1JetPrincipal N 0 J (R q) := by
    refine (hExt.2.2.2.2.2.2.2.2 0 J hJA q hq).trans ?_
    unfold f1JetExtendScalar f1JetPrincipal
    change f1JetOfCoeffs N (fun b => f1JetCoeff N b J) 0 (R q).1 (R q).2 = J 0 (R q).1 (R q).2
    rw [correctedOfCoeffs N J]
  let z := f1PhaseToContact q
  let y := k5Transition i j z
  have hz : z ∈ C.overlap i j := (hu hq).2
  have hRmem : R q ∈ V := hR hq
  have hτR : (k5Multiplier i j z)⁻¹ * q.2 0 ≠ 0 := hRmem.1
  have hRproj : f1PhaseToContact (R q) = y := h5PhaseToContact_contactToPhase y _ hτR
  have hDy : y ∈ D := hRproj ▸ hRmem.2
  have hOldQ := hOld P a E N p i j z (R q) hFR hp hij hz hRmem.1 hRproj D hd hD hDy Q hQ
  let γ := fun ε => (L.raw ε).2.2.1 i j z
  let m := fun ε => (L.raw ε).2.2.2.2.1 i j z
  let τ := fun ε => (m ε)⁻¹ * q.2 0
  let pw := fun ε d => jetLift N (C.point i j z d) ε
  have hLraw (ε : ℂ) : L.raw ε = G.lift.raw ε :=
    congrArg (fun R : RawSourceOpticalLift => R.raw ε) hL
  have hRawPoint (b : Fin 5) :
      AnalyticAt ℂ (fun x : ℂ × P9Pt => (L.raw x.1).2.2.1 i j x.2 b) (0,z) ∧
      C.point i j z b = jetTrunc N (fun ε => γ ε b) := by
    have h := hRead.2.2.2.2 i j z hz b
    have hEq : (fun x : ℂ × P9Pt => (L.raw x.1).2.2.1 i j x.2 b) =
        fun x => (G.lift.raw x.1).2.2.1 i j x.2 b := by
      funext x; rw [hLraw x.1]
    rw [hEq]
    refine ⟨h.1,?_⟩
    exact h.2.trans (congrArg (jetTrunc N) (funext fun ε =>
      congrArg (fun u => u.2.2.1 i j z b) (hLraw ε).symm))
  have hγ0 : γ 0 = y := by
    unfold γ y
    rw [hLraw 0]
    exact hSc.2.2 i j z hz
  have hγA : AnalyticAt ℂ γ 0 := by
    apply AnalyticAt.pi
    intro b
    exact (hRawPoint b).1.comp (f := fun ε : ℂ => (ε,z))
      (analyticAt_id.prod analyticAt_const)
  have hmA : AnalyticAt ℂ m 0 := by
    have hmEq : m = fun ε => (G.lift.raw ε).2.2.2.2.1 i j z := by
      funext ε; change (L.raw ε).2.2.2.2.1 i j z = _
      rw [hLraw ε]
    rw [hmEq]
    exact (hSc.1.1 i j z hz).1.comp (f := fun ε : ℂ => (ε,z))
      (analyticAt_id.prod analyticAt_const)
  have hm0 : m 0 = k5Multiplier i j z := by
    unfold m
    rw [hLraw 0]
    exact (hSc.1.1 i j z hz).2
  have hm0ne : m 0 ≠ 0 := by
    intro h
    have he : k5Multiplier i j z = 0 := hm0.symm.trans h
    exact hτR (by rw [he,inv_zero,zero_mul])
  have hτA : AnalyticAt ℂ τ 0 := (hmA.inv hm0ne).mul analyticAt_const
  have hRawA : AnalyticAt ℂ (fun ε => raw ε q) 0 := by
    have hA := (rawEdgeLift_analytic (γ 0,τ 0)).comp (f := fun ε : ℂ => (γ ε,τ ε)) (hγA.prod hτA)
    exact hA
  have hRaw0 : raw 0 q = R q := by
    change f1ContactToPhase (γ 0) ((m 0)⁻¹ * q.2 0) = _
    rw [hγ0,hm0]
    unfold R f1ContactSymplect z
    rfl
  have hRawNear : ∀ᶠ ε in 𝓝 (0 : ℂ), raw ε q ∈ V :=
    hRawA.continuousAt.eventually (show V ∈ 𝓝 (raw 0 q) by rw [hRaw0]; exact hV.mem_nhds hRmem)
  have hFa : AnalyticAt ℂ F (0,y) := by
    apply Finset.analyticAt_fun_sum
    intro b hb
    have hbn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hSec : correctedSection y ∈ V := ⟨correctedSectionGood y,(correctedSectionProjected y).symm ▸ hDy⟩
    have hf : AnalyticAt ℂ (f b) y :=
      (vertexPrincipalAnalytic (hQ b hbn) _ hSec).comp (correctedSectionAnalytic y)
    have hs : AnalyticAt ℂ (fun x : ℂ × P9Pt => x.2) (0,y) := analyticAt_snd
    have hf' : AnalyticAt ℂ (f b ∘ fun x : ℂ × P9Pt => x.2) (0,y) := hf.comp hs
    exact (analyticAt_fst.pow b).fun_mul hf'
  have hpwA : AnalyticAt ℂ pw 0 := AnalyticAt.pi fun b => hLift N (C.point i j z b) 0
  have hTrunc : jetTruncVec N γ = jetTruncVec N pw := by
    funext b
    unfold jetTruncVec
    rw [hTruncLift N (C.point i j z b)]
    exact (hRawPoint b).2.symm
  have hGeom := hComp (Fin 5) N F F γ pw hγA hpwA
    (hγ0.symm ▸ hFa) (hγ0.symm ▸ hFa) (Filter.Eventually.of_forall fun _ => rfl) hTrunc
  have hEnd : jetTrunc N (fun ε => F (ε,γ ε)) =
      jetTrunc N (fun ε => ∑ b ∈ Finset.range (N+1),
            ε ^ b * f1Principal 0 (f1JetCoeff N b Q) (raw ε q)) := by
    apply hCal.1.2.1 N
    filter_upwards [hRawNear] with ε hε
    unfold F
    refine Finset.sum_congr rfl fun b hb => congrArg (fun u : ℂ => ε ^ b * u) ?_
    have hbn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    let w := raw ε q
    have hwτ : τ ε ≠ 0 := hε.1
    have hwPr : f1PhaseToContact w = γ ε := h5PhaseToContact_contactToPhase _ _ hwτ
    have hPr : f1Piece (f1ToDrop 0 (f1JetCoeff N b Q)) 0 =
        f1Principal 0 (f1JetCoeff N b Q) := by
      funext w
      change f1JetCoeff N b Q (0-((0 : ℕ) : ℤ)) w.1 w.2 = f1JetCoeff N b Q 0 w.1 w.2
      rw [Nat.cast_zero,sub_zero]
    have hh := (hQ b hbn).2.2.2.1 0
    have hh' := hh.2 w hε (w.2 0)⁻¹ (inv_ne_zero hε.1)
    change f1Piece (f1ToDrop 0 (f1JetCoeff N b Q)) 0 (w.1,(w.2 0)⁻¹ • w.2) =
      (w.2 0)⁻¹ ^ ((0 : ℤ) - ((0 : ℕ) : ℤ)) * f1Piece (f1ToDrop 0 (f1JetCoeff N b Q)) 0 w at hh'
    rw [hPr,Nat.cast_zero,sub_zero,zpow_zero,one_mul] at hh'
    rw [show (w.1,(w.2 0)⁻¹ • w.2) = correctedSection (f1PhaseToContact w) from
      correctedScaleSectionChart hε.1,hwPr] at hh'
    exact hh'
  exact hAtR.trans (hOldQ.trans (hGeom.symm.trans hEnd))

end ProjectiveTwistorEinsteinGerms.Cards

end

