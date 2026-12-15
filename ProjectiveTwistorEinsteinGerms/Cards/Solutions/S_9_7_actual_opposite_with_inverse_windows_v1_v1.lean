module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_opposite_with_inverse_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_selected_old_edge_with_inverse_windows_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_old_edge_same_analytic_inverse_on_window_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_f4_tested_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_phase_cocycle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_selected_normalized_phase_agrees_analytic_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_flat_phase_good_sector_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_h5_fixed_reference_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_k5_reference_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_jet_bch_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_defect_and_constant_v1
public import Mathlib.Algebra.Polynomial.Eval.Coeff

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

private theorem h5ScalarAd_analytic_mono {m : ℤ} {U U' : Set F1PhasePt} {P : F1ZSym}
    (ho : IsOpen U) (hc : f1IsConic U) (hsub : U ⊆ U')
    (hP : f1ZIsAnalytic m U' P) : f1ZIsAnalytic m U P :=
  ⟨fun d hd q hq => hP.1 d hd q (hsub hq), ho, hc,
    fun r => ⟨(hP.2.2.2.1 r).1.mono hsub,
      fun q hq c hc' => (hP.2.2.2.1 r).2 q (hsub hq) c hc'⟩,
    fun K hK hKU => hP.2.2.2.2 K hK (hKU.trans hsub)⟩

private theorem vertexPrincipalAnalytic {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic 0 U P) : AnalyticOnNhd ℂ (f1Principal 0 P) U := by
  have he : f1Principal 0 P = f1Piece (f1ToDrop 0 P) 0 := by
    funext q
    change P 0 q.1 q.2 = P (0 - ((0 : ℕ) : ℤ)) q.1 q.2
    rw [Nat.cast_zero,sub_zero]
  rw [he]
  exact (hP.2.2.2.1 0).1

private abbrev PhaseIndex := Fin 3 ⊕ Fin 3

private def phaseAsCoordinates (q : F1PhasePt) : PhaseIndex → ℂ :=
  Sum.elim q.1 q.2

private def phaseOfCoordinates (w : PhaseIndex → ℂ) : F1PhasePt :=
  ((fun i => w (Sum.inl i)),(fun i => w (Sum.inr i)))

private theorem phaseAsCoordinates_analytic (q : F1PhasePt) : AnalyticAt ℂ phaseAsCoordinates q := by
  let y (i : Fin 3) : F1Coord →L[ℂ] ℂ := ContinuousLinearMap.proj i
  apply AnalyticAt.pi
  intro r
  cases r with
  | inl i => exact ((y i).analyticAt _).comp analyticAt_fst
  | inr i => exact ((y i).analyticAt _).comp analyticAt_snd

private theorem phaseOfCoordinates_analytic (w : PhaseIndex → ℂ) :
    AnalyticAt ℂ phaseOfCoordinates w := by
  apply AnalyticAt.prod
  · apply AnalyticAt.pi
    intro i
    exact (ContinuousLinearMap.proj (R := ℂ) (Sum.inl i : PhaseIndex)).analyticAt w
  · apply AnalyticAt.pi
    intro i
    exact (ContinuousLinearMap.proj (R := ℂ) (Sum.inr i : PhaseIndex)).analyticAt w

private theorem phaseCoordinates_roundTrip (q : F1PhasePt) :
    phaseOfCoordinates (phaseAsCoordinates q) = q := by
  apply Prod.ext <;> funext a <;> rfl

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
  conv_rhs => rw [← correctedOfCoeffs N P]
  unfold f1JetOfCoeffs
  refine Finset.sum_congr rfl fun k _ => ?_
  have hC : AnalyticAt ℂ (fun _ : ℂ => f1Principal 0 (f1JetCoeff N k P) q) 0 :=
    analyticAt_const
  rw [hMul N (ho k) hC,hConst N,hPow.2.2.2.2.2.1,Algebra.smul_def,mul_comm]
  rfl

private theorem oldJetSeriesPhase (hInner : T_6_jet_multivariate_comp_congruent)
    (hRes : T_6_jet_trunc_residue) {N : ℕ} {W : Set F1PhasePt} {Q : F1JetSym N}
    (hQ : ∀ k ≤ N, f1ZIsAnalytic 0 W (f1JetCoeff N k Q)) {F G : ℂ → F1PhasePt}
    (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0) (hw : G 0 ∈ W)
    (hP : ∀ l : Fin 3, jetTrunc N (fun ε => (F ε).1 l) = jetTrunc N (fun ε => (G ε).1 l))
    (hM : ∀ l : Fin 3, jetTrunc N (fun ε => (F ε).2 l) = jetTrunc N (fun ε => (G ε).2 l)) :
    jetTrunc N (fun ε => ∑ k ∈ Finset.range (N+1), ε ^ k *
      f1Principal 0 (f1JetCoeff N k Q) (F ε)) =
    jetTrunc N (fun ε => ∑ k ∈ Finset.range (N+1), ε ^ k *
      f1Principal 0 (f1JetCoeff N k Q) (G ε)) := by
  let F' := fun ε => phaseAsCoordinates (F ε)
  let G' := fun ε => phaseAsCoordinates (G ε)
  have hFA : AnalyticAt ℂ F' 0 := (phaseAsCoordinates_analytic (F 0)).comp (f := F) hF
  have hGA : AnalyticAt ℂ G' 0 := (phaseAsCoordinates_analytic (G 0)).comp (f := G) hG
  have he : jetTruncVec N F' = jetTruncVec N G' := by
    funext l
    cases l with
    | inl l => exact hP l
    | inr l => exact hM l
  have h0 : F 0 = G 0 := by
    apply Prod.ext <;> funext l
    · have h := congrArg (residue N) (hP l)
      rwa [hRes N,hRes N] at h
    · have h := congrArg (residue N) (hM l)
      rwa [hRes N,hRes N] at h
  let S := fun x : ℂ × F1PhasePt =>
    ∑ k ∈ Finset.range (N+1), x.1 ^ k * f1Principal 0 (f1JetCoeff N k Q) x.2
  let T := fun x : ℂ × (PhaseIndex → ℂ) => S (x.1,phaseOfCoordinates x.2)
  have hS : AnalyticAt ℂ S (0,G 0) := finiteSeriesAnalytic hQ hw
  have hT : AnalyticAt ℂ T (0,F' 0) := by
    have hSnd : AnalyticAt ℂ (fun x : ℂ × (PhaseIndex → ℂ) => x.2) (0,F' 0) := analyticAt_snd
    have hc : AnalyticAt ℂ (fun x : ℂ × (PhaseIndex → ℂ) => phaseOfCoordinates x.2) (0,F' 0) :=
      (phaseOfCoordinates_analytic (F' 0)).comp (g := phaseOfCoordinates) (f := fun x : ℂ × (PhaseIndex → ℂ) => x.2) hSnd
    have hEq : phaseOfCoordinates (F' 0) = G 0 := (phaseCoordinates_roundTrip (F 0)).trans h0
    exact hS.comp_of_eq (analyticAt_fst.prod hc) (Prod.ext rfl hEq)
  have h := hInner PhaseIndex N T T F' G' hFA hGA hT hT (Filter.Eventually.of_forall fun _ => rfl) he
  simpa only [T,S,F',G',phaseCoordinates_roundTrip] using h

private theorem contactLiftRadial (P : P9Pt → P9Pt) (c : P9Pt → ℂ)
    (q : F1PhasePt) (b : ℂ) (hb : b ≠ 0) :
    f1ContactSymplect P c (q.1,b • q.2) =
      ((f1ContactSymplect P c q).1, b • (f1ContactSymplect P c q).2) := by
  unfold f1ContactSymplect
  rw [h5PhaseToContact_scale q b hb]
  apply Prod.ext
  · rfl
  · funext l
    fin_cases l <;> simp [f1ContactToPhase,smul_eq_mul] <;> ring

private theorem contactSectionRadial (v : F1PhasePt) (t : ℂ) (ht : t ≠ 0) (hv : v ∈ f1ConicSector) :
    let w := f1ContactToPhase (f1PhaseToContact v) t
    (w.1,(v.2 0 / t) • w.2) = v := by
  apply Prod.ext
  · funext l
    fin_cases l <;> simp [f1ContactToPhase,f1PhaseToContact]
  · have hv0 : v.2 0 ≠ 0 := hv
    funext l
    fin_cases l <;> simp [f1ContactToPhase,f1PhaseToContact,smul_eq_mul] <;>
      field_simp [ht,hv0]

private theorem orderZeroPrincipalRadial (hCal : T_5_ft14_step_jet_calculus_v1)
    (hPow : T_5_ft13_defect_and_constant_v1) {N : ℕ} {U : Set F1PhasePt} {Q : F1JetSym N}
    (hQ : ∀ k ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N k Q)) {w : F1PhasePt} (hw : w ∈ U)
    (b : ℂ) (hb : b ≠ 0) :
    f1JetPrincipal N 0 Q (w.1,b • w.2) = f1JetPrincipal N 0 Q w := by
  rw [← finiteSeriesJet hCal hPow N Q (w.1,b • w.2),← finiteSeriesJet hCal hPow N Q w]
  refine congrArg (jetTrunc N) (funext fun ε => Finset.sum_congr rfl fun n hn => ?_)
  have hh := (hQ n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).2.2.2.1 0
  have he := hh.2 w hw b hb
  change f1Principal 0 (f1JetCoeff N n Q) (w.1,b • w.2) =
    b ^ ((0 : ℤ) - (0 : ℕ)) * f1Principal 0 (f1JetCoeff N n Q) w at he
  rw [he]
  simp

private def StrongOldPhase : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k)
    (W : CartanGenerationWitness k) (J : CartanMetricJets k)
    (Bn : AnalyticGenerationNormalization k)
    (N : ℕ) (p : GenerationParam k) (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
    (S : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ),
    let C := E.stage N p
    let D := F.domain N p
    let Z := fun i ε w => storedMoser (Y ε) i true (L.chartToPhysical ε i w)
    let c := fun i ε w => generationHilbertFrameSign i /
      (L.affineSlope ε i w * Y ε (.moserMultiplier i false) (Z i ε w))
    IsGenerationPresentation P →
    IsCartanGenerationWitness P a W → IsCartanMetricJets a W J →
    HasFixedRuleSec5Transcript P a E →
    IsFullFiniteSourceNormalizationV2 P a E F →
    p ∈ storedJetComparisonBase F Bn →
    IsLaunchAnalyticNormalization P a W Bn → StoredTupleAgreementStrictV2 a F Bn →
    IsFiniteSixComponentProlongationWitness P a E F N p L A S Y →
    (∀ i, ∀ z ∈ C.chart i,
      let x := ft2RayBase i z
      z ∈ D.chart i ∧ x ∈ ball (0 : MPt) D.pointRadius ∧
      L.physicalHitTime 0 i z = 0 ∧
      L.chartToPhysical 0 i z = generationFlatToPhysical z ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.physicalHitTime v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.chartToPhysical v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.affineSlope v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.projectedVelocityScale v.1 i v.2) (0, z) ∧
      AnalyticAt ℂ (fun v : ℂ × MPt => L.toNormal v.1 v.2) (0, x) ∧
      L.toNormal 0 x = x ∧
      (∀ b c : Index, AnalyticAt ℂ (fun v : ℂ × MPt => L.metric v.1 v.2 b c) (0, x) ∧
        AnalyticAt ℂ (fun v : ℂ × MPt => A.frame v.1 v.2 b c) (0, x)) ∧
      L.chartToPhysical 0 i =ᶠ[𝓝 z] storedMoser (Y 0) i false) →
    ∃ I : K5Chart → P9Pt → ℂ × P9Pt → P9Pt,
      let Φ := fun i ε => f1ContactSymplect (Z i ε) (c i ε)
      let Ψ := fun i z ε =>
        f1ContactSymplect (fun w => I i z (ε,w)) (fun w => (c i ε (I i z (ε,w)))⁻¹)
      let H := fun i z (x : ℂ × F1PhasePt) =>
        let w := Ψ i z x.1 x.2
        ∑ r : Fin 3, (Φ i x.1 w).2 r *
          (fderiv ℂ (fun y : ℂ × F1PhasePt => Φ i y.1 y.2) (x.1,w) (1,0)).1 r
      let V := fun i z => f4FiniteFundUnit N
        (fun r => f1OfDrop 1 (f1SkewLift (fun w => ampTaylorCoeff (fun a => -H i z (a,w)) r)))
      ∀ i j z, P.independent i j → CompactModelSkyOverlap i j z →
      ∀ q : F1PhasePt, q ∈ f1ConicSector → f1PhaseToContact q = z →
      let R := f1ContactSymplect (k5Transition i j) (k5Multiplier i j)
      let r := h5K5RefOp i j
      let z' := k5Transition i j z
      let B := f1JetSkewOfLog N (C.logCoeff i j)
      let phase := fun ε => f1ContactSymplect (storedPoint (Bn.Y p ε) i j)
        (Bn.Y p ε (.multiplier i j false))
      ∀ U₀ W₀ : Set F1PhasePt, IsOpen U₀ → IsOpen W₀ →
      f1IsConic U₀ → f1IsConic W₀ → U₀ ⊆ f1ConicSector → W₀ ⊆ f1ConicSector →
      q ∈ U₀ → R q ∈ W₀ → EqOn (phase 0) R U₀ →
      ∃ (U : Set F1PhasePt) (G : Set P9Pt) (Bold : F1JetSym N),
        IsOpen U ∧ f1IsConic U ∧ q ∈ U ∧ U ⊆ U₀ ∧ U ⊆ h5PhaseOver (C.overlap i j) ∧
        IsOpen G ∧ G ⊆ C.overlap j i ∧ h5PhaseOver G ⊆ W₀ ∧ R q ∈ h5PhaseOver G ∧
        MapsTo R U (h5PhaseOver G) ∧
        f4IsAnalyticLocalOpMap (h5PhaseOver G) U r (fun f q => f (R q)) ∧
        (∀ n ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N n Bold)) ∧
        f1JetInIdeal N U Bold ∧ f1JetEqOn N U (f1JetAdjoint N 1 Bold) (f1JetNeg N Bold) ∧
        (f1JetEqOn N U (f1JetExp N Bold) (f1JetProd N N N (V i z)
          (f1JetExtend N r (f1JetProd N N N (f1JetExp N (f1JetNeg N B))
            (f1JetAdjoint N N (V j z')))))) ∧
        (∀ (m : ℤ) (Q : F1JetSym N), (∀ n ≤ N, f1ZIsAnalytic m (h5PhaseOver G) (f1JetCoeff N n Q)) →
          let Qj := f1JetAd N N m (f1JetAdjoint N N (V j z')) (V j z') Q
          let Qi := f1JetExtend N r
            (f1JetAd N N m (f1JetExp N (f1JetNeg N B)) (f1JetExp N B) Qj)
          f1JetEqOn N U (f1FiniteOverlapMap N r Bold m Q)
            (f1JetAd N N m (V i z) (f1JetAdjoint N N (V i z)) Qi)) ∧
        (let Admits := fun i z (D : Set F1PhasePt) (s : ℝ) =>
          IsOpen D ∧ f1IsConic D ∧ 0 < s ∧
          (∀ a ∈ ball (0 : ℂ) s, ∀ v ∈ D,
            Ψ i z a (Φ i a v) = v ∧ Φ i a (Ψ i z a v) = v) ∧
          (∀ v ∈ D, Φ i 0 v = v ∧ Ψ i z 0 v = v) ∧
          AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => Φ i x.1 x.2) (ball (0 : ℂ) s ×ˢ D) ∧
          AnalyticOnNhd ℂ (fun x : ℂ × F1PhasePt => Ψ i z x.1 x.2) (ball (0 : ℂ) s ×ˢ D) ∧
          f1JetIsUnitary N N D (V i z) ∧
          ∃ K : F1JetSym N, (∀ n ≤ N, f1ZIsAnalytic 1 D (f1JetCoeff N n K)) ∧
            f1JetInIdeal N D K ∧ f1JetEqOn N D (f1JetExp N K) (V i z)
        ∃ (U' G' : Set F1PhasePt) (s s' : ℝ),
          q ∈ U' ∧ U' ⊆ U ∧ h5PhaseOver G ⊆ G' ∧
          Admits i z U' s ∧ Admits j z' G' s' ∧
          ∃ O : Set F1PhasePt, IsOpen O ∧ f1IsConic O ∧ q ∈ O ∧ O ⊆ U' ∧
          ∀ v ∈ O, AnalyticAt ℂ (fun x : ℂ × F1PhasePt => phase x.1 x.2) (0,v) ∧
            ∀ (Q : F1JetSym N), (∀ n ≤ N, f1ZIsAnalytic 0 W₀ (f1JetCoeff N n Q)) →
              f1JetPrincipal N 0 (f1FiniteOverlapMap N r Bold 0 Q) v =
                jetTrunc N (fun ε => ∑ n ∈ Finset.range (N+1),
                  ε ^ n * f1Principal 0 (f1JetCoeff N n Q) (phase ε v)))

set_option maxHeartbeats 1350000 in
private theorem strongOldPhase
    (hOld : T_9_7_selected_old_edge_with_inverse_windows_v4)
    (hPhase : T_9_7_selected_normalized_phase_agrees_analytic_v1)
    (hInner : T_6_jet_multivariate_comp_congruent) (hRes : T_6_jet_trunc_residue)
    (hCal : T_5_ft14_step_jet_calculus_v1) (hPow : T_5_ft13_defect_and_constant_v1)
    (hF1 : T_f_1_local_model_v1) (hBCH : T_f_1_jet_bch_v1) :
    StrongOldPhase := by
  intro k P a E F W J Bn N p L A S Y C D Z c hPres hW hJ hFR hFull hp hBn hSame hWit hH
  obtain ⟨I,hI⟩ := hOld P a E F W J N p L A S Y hPres hW hJ hFR hFull hp.1 hWit hH
  refine ⟨I,?_⟩
  intro Φ Ψ H V i j z hi hz q hq hqz R r z' B phase U₀ W₀ hoU₀ hoW₀ hcU₀ hcW₀ hsU₀ hsW₀ hqU₀ hwW₀ hZero
  obtain ⟨U,G,Bold,hoU,hcU,hqU,hU₀,hRaw,hoG,hG,hGW₀,hRG,hMap,hRef,hBA,hBI,hBS,hExp,hExact,hWin,hOldTest⟩ :=
    hI i j z hi hz q hq hqz U₀ W₀ hoU₀ hoW₀ hcU₀ hcW₀ hsU₀ hsW₀ hqU₀ hwW₀
  refine ⟨U,G,Bold,hoU,hcU,hqU,hU₀,hRaw,hoG,hG,hGW₀,hRG,hMap,hRef,hBA,hBI,hBS,hExp,hExact,?_⟩
  obtain ⟨U',G',s,s',hqU',hU'U,hGG',hi',hj'⟩ := hWin
  refine ⟨U',G',s,s',hqU',hU'U,hGG',hi',hj',?_⟩
  let phaseF := fun ε => f1ContactSymplect (storedPoint (Y ε) i j)
    (Y ε (.multiplier i j false))
  let Op := f1FiniteOverlapMap N r Bold 0
  let AForm := fun v : ℂ × F1PhasePt => phase v.1 v.2
  obtain ⟨δ,hδ,hLocal⟩ := Metric.eventually_nhds_iff.mp
    (hPhase P a E F W Bn N p L A S Y hFull hBn hSame hp hWit i j z hz)
  have hNearP : ∀ᶠ v in 𝓝 q, f1PhaseToContact v ∈ ball z δ := by
    have ht := (h5PhaseToContact_analytic q hq).continuousAt
    rw [ContinuousAt,hqz] at ht
    exact ht.eventually (ball_mem_nhds z hδ)
  have hNearU' : ∀ᶠ v in 𝓝 q, v ∈ U' := hi'.1.mem_nhds hqU'
  have hTest : ∀ᶠ v in 𝓝 q, v ∈ U' ∧
    ∀ (Q : F1JetSym N), (∀ n ≤ N, f1ZIsAnalytic 0 W₀ (f1JetCoeff N n Q)) →
      f1JetPrincipal N 0 (Op Q) v = jetTrunc N (fun ε => ∑ n ∈ Finset.range (N+1),
        ε ^ n * f1Principal 0 (f1JetCoeff N n Q) (phase ε v)) := by
    filter_upwards [hOldTest,hNearP,hNearU'] with v hv hzv hv'
    have hv0 := hsU₀ (hU₀ hv.1)
    obtain ⟨hFa,hBa,hP,hM⟩ := hLocal hzv v hv0 rfl
    refine ⟨hv',fun Q hQ => (hv.2 Q hQ).trans ?_⟩
    have hAtF : AnalyticAt ℂ (fun ε => phaseF ε v) 0 :=
      hFa.comp (g := fun x : ℂ × F1PhasePt => phaseF x.1 x.2) (f := fun ε : ℂ => (ε,v))
        (analyticAt_id.prod analyticAt_const)
    have hAtG : AnalyticAt ℂ (fun ε => phase ε v) 0 :=
      hBa.comp (g := AForm) (f := fun ε : ℂ => (ε,v)) (analyticAt_id.prod analyticAt_const)
    have hImage : phase 0 v ∈ W₀ := (hZero (hU₀ hv.1)).symm ▸ hGW₀ (hMap hv.1)
    exact oldJetSeriesPhase hInner hRes hQ hAtF hAtG hImage hP hM
  obtain ⟨ρ, hρ, hBall⟩ := Metric.eventually_nhds_iff.mp hTest
  let t := q.2 0
  let slice := fun x : P9Pt => f1ContactToPhase x t
  have ht : t ≠ 0 := hq
  have hSliceA (x : P9Pt) : AnalyticAt ℂ slice x :=
    (rawEdgeLift_analytic (x,t)).comp
      (g := fun u : P9Pt × ℂ => f1ContactToPhase u.1 u.2) (f := fun x : P9Pt => (x,t))
      (analyticAt_id.prod analyticAt_const)
  have hSliceC : Continuous slice := continuous_iff_continuousAt.mpr fun x => (hSliceA x).continuousAt
  let D' := ball z δ ∩ slice ⁻¹' ball q ρ
  let O := h5PhaseOver D'
  have hDO : IsOpen D' := isOpen_ball.inter (isOpen_ball.preimage hSliceC)
  have hqO : q ∈ O := by
    refine ⟨hq,?_⟩
    change f1PhaseToContact q ∈ ball z δ ∩ slice ⁻¹' ball q ρ
    refine ⟨hqz.symm ▸ mem_ball_self hδ,?_⟩
    have hq' := contactSectionRadial q t ht hq
    change slice (f1PhaseToContact q) ∈ ball q ρ
    change ((slice (f1PhaseToContact q)).1,(t/t) • (slice (f1PhaseToContact q)).2) = q at hq'
    rw [div_self ht,one_smul] at hq'
    have he : slice (f1PhaseToContact q) = q := (Prod.eta _).symm.trans hq'
    rw [he]
    exact mem_ball_self hρ
  have hOU : O ⊆ U' := by
    intro v hv
    let w := slice (f1PhaseToContact v)
    have hw := (hBall hv.2.2).1
    have he := contactSectionRadial v t ht hv.1
    exact he ▸ hi'.2.1 w hw (v.2 0 / t) (div_ne_zero hv.1 ht)
  refine ⟨O,h5PhaseOver_open hDO,h5PhaseOver_conic D',hqO,hOU,?_⟩
  intro v hv
  let w := slice (f1PhaseToContact v)
  let b := v.2 0 / t
  have hb : b ≠ 0 := div_ne_zero hv.1 ht
  have hvw : (w.1,b • w.2) = v := contactSectionRadial v t ht hv.1
  have hw := hBall hv.2.2
  have hwGood : w ∈ f1ConicSector := ht
  have hwz : f1PhaseToContact w = f1PhaseToContact v :=
    h5PhaseToContact_contactToPhase _ _ ht
  obtain ⟨_,hWPhase,_,_⟩ := hLocal hv.2.1 w hwGood hwz
  obtain ⟨_,hVPhase,_,_⟩ := hLocal hv.2.1 v hv.1 rfl
  refine ⟨hVPhase,?_⟩
  intro Q hQ
  have hGana (n : ℕ) (hn : n ≤ N) : f1ZIsAnalytic 0 (h5PhaseOver G) (f1JetCoeff N n Q) :=
    h5ScalarAd_analytic_mono (h5PhaseOver_open hoG) (h5PhaseOver_conic G) hGW₀ (hQ n hn)
  have hCut := hBCH.2.2.2.1 N (h5PhaseOver G) U r (fun f q => f (R q)) hRef.1
  have hOpA : s1JetAna N 0 U (Op Q) :=
    rawEdgeExpAd_analytic hF1 hBCH hoU hcU 0 hBA hBI (hCut.2.1 0 Q hGana)
  have hLeft : f1JetPrincipal N 0 (Op Q) v = f1JetPrincipal N 0 (Op Q) w := by
    rw [← hvw]
    exact orderZeroPrincipalRadial hCal hPow hOpA (hU'U hw.1) b hb
  have hImage : phase 0 w ∈ W₀ := (hZero (hU₀ (hU'U hw.1))).symm ▸ hGW₀ (hMap (hU'U hw.1))
  have hTf : ContinuousAt (fun ε : ℂ => phase ε w) 0 :=
    (hWPhase.comp (g := AForm) (f := fun ε : ℂ => (ε,w))
      (analyticAt_id.prod analyticAt_const)).continuousAt
  have hIm := hTf.eventually (hoW₀.mem_nhds hImage)
  have hRight : (fun ε => ∑ n ∈ Finset.range (N+1), ε ^ n *
      f1Principal 0 (f1JetCoeff N n Q) (phase ε w)) =ᶠ[𝓝 (0 : ℂ)]
      (fun ε => ∑ n ∈ Finset.range (N+1), ε ^ n *
        f1Principal 0 (f1JetCoeff N n Q) (phase ε v)) := by
    filter_upwards [hIm] with ε hε
    have hScale : phase ε v = ((phase ε w).1,b • (phase ε w).2) := by
      rw [← hvw]
      exact contactLiftRadial _ _ w b hb
    rw [hScale]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hh := (hQ n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).2.2.2.1 0
    have he := hh.2 (phase ε w) hε b hb
    change f1Principal 0 (f1JetCoeff N n Q) ((phase ε w).1,b • (phase ε w).2) =
      b ^ ((0 : ℤ) - (0 : ℕ)) * f1Principal 0 (f1JetCoeff N n Q) (phase ε w) at he
    rw [he]
    simp
  exact hLeft.trans ((hw.2 Q hQ).trans (hCal.1.2.1 N hRight))

private theorem selectedTriple_analytic_mono {m : ℤ} {U U' : Set F1PhasePt} {P : F1ZSym}
    (ho : IsOpen U) (hc : f1IsConic U) (hsub : U ⊆ U')
    (hP : f1ZIsAnalytic m U' P) : f1ZIsAnalytic m U P :=
  ⟨fun d hd q hq => hP.1 d hd q (hsub hq), ho, hc,
    fun r => ⟨(hP.2.2.2.1 r).1.mono hsub,
      fun q hq c hc' => (hP.2.2.2.1 r).2 q (hsub hq) c hc'⟩,
    fun K hK hKU => hP.2.2.2.2 K hK (hKU.trans hsub)⟩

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

private theorem adCongr (hBCH : T_f_1_jet_bch_v1) {N : ℕ} {U : Set F1PhasePt} (ho : IsOpen U)
    (m n : ℤ) {A A' B B' P P' : F1JetSym N}
    (ha : f1JetEqOn N U A A') (hb : f1JetEqOn N U B B') (hp : f1JetEqOn N U P P') :
    f1JetEqOn N U (f1JetAd N m n A B P) (f1JetAd N m n A' B' P') :=
  hBCH.1.1 N U ho (m+n) m _ _ _ _ (hBCH.1.1 N U ho m n _ _ _ _ ha hp) hb

private theorem oppositePreimage (hGood : T_9_7_flat_phase_good_sector_v1) (i j : K5Chart)
    {U W : Set F1PhasePt} (hoU : IsOpen U) (hcU : f1IsConic U) (hU : U ⊆ f1ConicSector)
    (hoW : IsOpen W) (hcW : f1IsConic W) (hW : W ⊆ f1ConicSector) :
    let A₀ := f1ContactSymplect (k5Transition i j) (k5Multiplier i j)
    IsOpen (U ∩ A₀ ⁻¹' W) ∧ f1IsConic (U ∩ A₀ ⁻¹' W) := by
  intro A₀
  constructor
  · rw [isOpen_iff_mem_nhds]
    intro v hv
    have hNear : ∀ᶠ w in 𝓝 v, w ∈ U := hoU.mem_nhds hv.1
    have ha := (hGood.2.2 i j v (hU hv.1) (hW hv.2)).2
    exact hNear.and (ha.eventually (hoW.mem_nhds hv.2))
  · intro v hv b hb
    refine ⟨hcU _ hv.1 b hb,?_⟩
    change A₀ (v.1,b • v.2) ∈ W
    have he : A₀ (v.1,b • v.2) = ((A₀ v).1,b • (A₀ v).2) := hGood.2.1 i j v b hb
    rw [he]
    exact hcW _ hv.2 b hb

set_option maxHeartbeats 1800000 in
theorem S_9_7_actual_opposite_with_inverse_windows_v1_v1
    (hOld : T_9_7_selected_old_edge_with_inverse_windows_v4)
    (hInverse : T_9_7_old_edge_same_analytic_inverse_on_window_v1)
    (hParents : T_9_7_stored_f4_tested_parents_v1)
    (hCocycle : T_9_7_stored_phase_cocycle_v1)
    (hPhase : T_9_7_selected_normalized_phase_agrees_analytic_v1)
    (hGood : T_9_7_flat_phase_good_sector_v1)
    (hReference : T_9_7_h5_fixed_reference_phase_v1)
    (hRef : T_h_5_k5_reference_family_v1)
    (hFlat : T_5_flat_charts_cocycle)
    (hBCH : T_f_1_jet_bch_v1) (hInner : T_6_jet_multivariate_comp_congruent)
    (hRes : T_6_jet_trunc_residue) (hCal : T_5_ft14_step_jet_calculus_v1)
    (hPow : T_5_ft13_defect_and_constant_v1) (hF1 : T_f_1_local_model_v1) :
    T_9_7_actual_opposite_with_inverse_windows_v1 := by
  intro k P a E F W J Bn ℓ ℓMax K Cc N p L Aphys S Y C D Z c ha hP hW hJ hFR hFull hp hBn hSame hWit hH
  let α : ℝ := (1 + Bn.Tc) / 2
  have hα1 : 1 < α := by have h := hBn.1.2.2.1; dsimp [α]; linarith
  have hαB : α < Bn.Tc := by have h := hBn.1.2.2.1; dsimp [α]; linarith
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hpB : p ∈ Bn.nearby := hBn.1.1.2.1 hp
  have hpFB : p ∈ storedJetComparisonBase F Bn := ⟨hFull.1.2.1 hp,hpB⟩
  let Q := fun _ _ : K5Chart => (univ : Set P9Pt)
  obtain ⟨Ω,Opar,O,O3par,O3,O4,hΩ,hRet,hSub,hPar,hPair,h3par,h3,h4⟩ :=
    hParents P a W Bn ℓ ℓMax K Cc ha hP hW hBn α hα1 hαB
      (fun _ => univ) Q (fun _ => ⟨isOpen_univ,subset_univ _⟩) (fun _ _ => ⟨isOpen_univ,subset_univ _⟩)
  have hpΩ := hRet hp
  obtain ⟨I,hI⟩ := strongOldPhase hOld hPhase hInner hRes hCal hPow hF1 hBCH P a E F W J Bn N p L Aphys S Y hP hW hJ hFR hFull hpFB hBn.1 hSame hWit hH
  refine ⟨I,?_⟩
  intro Φ Ψ H V i j z hij hz q hq hqz R₀ z' r s A Ainv B U₀ W₀ hoU₀ hcU₀ hsU₀ hoW₀ hcW₀ hsW₀ hqU₀ hwW₀
  let S₀ := f1ContactSymplect (k5Transition j i) (k5Multiplier j i)
  let w := R₀ q
  let tube := fun D : Set P9Pt => {q ∈ f1ConicSector | f1PhaseToContact q ∈ D}
  have hw : w ∈ f1ConicSector := hsW₀ hwW₀
  have hwz : f1PhaseToContact w = z' := by
    let t := (k5Multiplier i j z)⁻¹ * q.2 0
    have hp0 : ((k5Multiplier i j (f1PhaseToContact q))⁻¹ * q.2 0) ≠ 0 := hw
    rw [hqz] at hp0
    have he : w = f1ContactToPhase z' t := by
      change f1ContactToPhase (k5Transition i j (f1PhaseToContact q))
        ((k5Multiplier i j (f1PhaseToContact q))⁻¹ * q.2 0) = _
      rw [hqz]
    have ht : t ≠ 0 := hp0
    rw [he]
    funext m
    fin_cases m
    · rfl
    · rfl
    · exact mul_div_cancel_left₀ _ ht
    · exact mul_div_cancel_left₀ _ ht
    · rfl
  have hz' : CompactModelSkyOverlap j i z' := by
    have he := hFlat.2.1 i j z hz.2.1
    refine ⟨hz.2.2,he.1,?_⟩
    change CompactModelSky (k5Transition j i (k5Transition i j z))
    rw [he.2]
    exact hz.1
  obtain ⟨δ,hδ,hWindow⟩ := Metric.eventually_nhds_iff.mp
    (hPhase P a E F W Bn N p L Aphys S Y hFull hBn.1 hSame hpFB hWit j i z' hz')
  let Upre := U₀ ∩ tube (O i j)
  let Wpre := W₀ ∩ tube (O j i ∩ ball z' δ)
  have hoUpre : IsOpen Upre := hoU₀.inter (hGood.1 _ (hPair i j).1).1
  have hcUpre : f1IsConic Upre :=
    fun v hv b hb => ⟨hcU₀ _ hv.1 b hb, (hGood.1 _ (hPair i j).1).2 _ hv.2 b hb⟩
  have hoWpre : IsOpen Wpre := hoW₀.inter (hGood.1 _ ((hPair j i).1.inter isOpen_ball)).1
  have hcWpre : f1IsConic Wpre :=
    fun v hv b hb => ⟨hcW₀ _ hv.1 b hb, (hGood.1 _ ((hPair j i).1.inter isOpen_ball)).2 _ hv.2 b hb⟩
  have hsUpre : Upre ⊆ f1ConicSector := fun _ h => h.2.1
  have hsWpre : Wpre ⊆ f1ConicSector := fun _ h => h.2.1
  have hqUpre : q ∈ Upre := ⟨hqU₀,hq,hqz.symm ▸ (hPair i j).2.1 hz⟩
  have hwWpre : w ∈ Wpre := ⟨hwW₀,hw,hwz.symm ▸ ⟨(hPair j i).2.1 hz',mem_ball_self hδ⟩⟩
  have hZeroU : EqOn (A 0) R₀ Upre := fun _ h => (hPair i j).2.2.2.1 p hpΩ h.2
  have hZeroW : EqOn (Ainv 0) S₀ Wpre :=
    fun _ h => (hPair j i).2.2.2.1 p hpΩ ⟨h.2.1,h.2.2.1⟩
  obtain ⟨U,G,X,hoU,hcU,hqU,hUpre,_,hoG,_,hGWpre,hwG,hMap,_,hXA,hXI,hXS,hUexp,_,
    Ui,Gj,τ,τ',hqUi,hUi,hGj,hiWin,hjWin,O₁,hoO₁,hcO₁,hqO₁,hO₁',hOTest⟩ :=
    hI i j z hij hz q hq hqz Upre Wpre hoUpre hoWpre hcUpre hcWpre hsUpre hsWpre hqUpre hwWpre hZeroU
  have hO₁ := hO₁'.trans hUi
  let WG := h5PhaseOver G
  let U₁ := O₁
  let W₁ := WG ∩ S₀ ⁻¹' U₁
  have hoWG := (hGood.1 G hoG).1
  have hcWG := (hGood.1 G hoG).2
  have hO1pre := hO₁.trans hUpre
  have hsU₁ : U₁ ⊆ f1ConicSector := hO1pre.trans hsUpre
  have hWs : WG ⊆ f1ConicSector := fun _ h => h.1
  have hsW₁ : W₁ ⊆ f1ConicSector := fun _ h => h.1.1
  have hW1 := oppositePreimage hGood j i hoWG hcWG hWs hoO₁ hcO₁ hsU₁
  have hoW₁ : IsOpen W₁ := hW1.1
  have hcW₁ : f1IsConic W₁ := hW1.2
  have hU₁_zero : EqOn (A 0) R₀ U₁ := fun v hv => hZeroU (hO1pre hv)
  have hW₁_zero : EqOn (Ainv 0) S₀ W₁ := fun v hv => hZeroW (hGWpre hv.1)
  have hS (R : ℂ) (hR : R ∈ Metric.closedBall (0 : ℂ) α) : R ∈ Metric.closedBall (0 : ℂ) Bn.Tc :=
    closedBall_subset_closedBall hαB.le hR
  have hInvAtR (v : F1PhasePt) (hv : v ∈ U₁) : S₀ (R₀ v) = v := by
    have hDom := ((hPair i j).2.2.2.2 p hpΩ 0 (mem_closedBall_self hα0.le) v (hO1pre hv).2).1
    have hh := (((hCocycle P a W Bn ha hBn.1 p hpB 0 (hS 0 (mem_closedBall_self hα0.le))).2.1
      i j v ⟨hsU₁ hv,hDom⟩).2.1)
    change Ainv 0 (A 0 v) = v at hh
    rw [hU₁_zero hv,hZeroW (hGWpre (hMap (hO₁ hv)))] at hh
    exact hh
  have hForwardMap : MapsTo R₀ U₁ W₁ := by
    intro v hv
    refine ⟨hMap (hO₁ hv),?_⟩
    change S₀ (R₀ v) ∈ U₁
    rwa [hInvAtR v hv]
  have hwW₁ : w ∈ W₁ := hForwardMap hqO₁
  have hReverseMap : MapsTo S₀ W₁ U₁ := fun _ h => h.2
  have phaseEq {U' V' : Set F1PhasePt} (i j : K5Chart) (hu : U' ⊆ f1ConicSector)
      (hv : V' ⊆ f1ConicSector)
      (hMap : MapsTo (f1ContactSymplect (k5Transition i j) (k5Multiplier i j)) U' V') :
      EqOn (h5TrialRefPhase i j) (f1ContactSymplect (k5Transition i j) (k5Multiplier i j)) U' :=
    fun v hv' => hReference i j v (hu hv') (hGood.2.2 i j v (hu hv') (hv (hMap hv'))).1
  have he := phaseEq i j hsU₁ hsW₁ hForwardMap
  have hf := phaseEq j i hsW₁ hsU₁ hReverseMap
  have hTgtPi (u : F1PhasePt) (hu : u ∈ U₁) : i.1 ≠ j.1 → u.1 2 ≠ 0 :=
    (hGood.2.2 i j u (hsU₁ hu) (hsW₁ (hForwardMap hu))).1.1
  have hSrcPi (v : F1PhasePt) (hv : v ∈ W₁) : j.1 ≠ i.1 → v.1 2 ≠ 0 :=
    (hGood.2.2 j i v (hsW₁ hv) (hsU₁ (hReverseMap hv))).1.1
  have hRRef : f1IsLocalOpMap W₁ U₁ r (fun f v => f (h5TrialRefPhase i j v)) :=
    (hRef.2.1 i j W₁ U₁ hoW₁ hoO₁ hcW₁ hcO₁ hsW₁
      (fun u hu => by rw [he hu]; exact hForwardMap hu) hTgtPi).1
  have hSRef : f1IsLocalOpMap U₁ W₁ s (fun f v => f (h5TrialRefPhase j i v)) :=
    (hRef.2.1 j i U₁ W₁ hoO₁ hoW₁ hcO₁ hcW₁ hsU₁
      (fun u hu => by rw [hf hu]; exact hReverseMap hu) hSrcPi).1
  have formal {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym} (h : f1ZIsAnalytic m U P) :
      f1ZIsFormalAnalytic m U P := ⟨h.2.1,h.2.2.1,h.1,h.2.2.2.1⟩
  have hRefR : ∀ m P, f1ZIsAnalytic m U₁ P → f1ZEqOn U₁ (r (s P)) P := by
    intro m P hP d u hu
    have hh := hRef.2.2 i j i U₁ m P (formal hP) d u
      ⟨by simpa [h5TrialRefPhase] using hu,fun hn => hTgtPi u hu (hn.elim id Ne.symm)⟩
    exact hh.trans (congrArg (fun P : F1ZSym => P d u.1 u.2) (congrFun (hRef.1 i) P))
  have hRefS : ∀ m P, f1ZIsAnalytic m W₁ P → f1ZEqOn W₁ (s (r P)) P := by
    intro m P hP d u hu
    have hh := hRef.2.2 j i j W₁ m P (formal hP) d u
      ⟨by simpa [h5TrialRefPhase] using hu,fun hn => hSrcPi u hu (hn.elim id Ne.symm)⟩
    exact hh.trans (congrArg (fun P : F1ZSym => P d u.1 u.2) (congrFun (hRef.1 j) P))
  obtain ⟨U₂,G₂,X₂,hoU₂,hcU₂,hqU₂,hU₂,_,_,_,_,_,_,_,hXA₂,hXI₂,hXS₂,hExp₂,_,
    Ui₂,_,_,_,_,hUi₂,_,_,_,Utest,hoUt,hcUt,hqUt,hUt',hTest₂⟩ :=
    hI i j z hij hz q hq hqz U₁ W₁ hoO₁ hoW₁ hcO₁ hcW₁ hsU₁ hsW₁ hqO₁ hwW₁ hU₁_zero
  have hUt := hUt'.trans hUi₂
  have hUtU := hUt.trans hU₂
  have hUtOld := hUtU.trans hO₁
  have hXon : f1JetEqOn N Utest X X₂ := by
    apply hBCH.2.2.1.2.2 N Utest hoUt hcUt X X₂
      (fun n hn => selectedTriple_analytic_mono hoUt hcUt hUtOld (hXA n hn))
      (fun d v hv => hXI d v (hUtOld hv))
      (fun n hn => selectedTriple_analytic_mono hoUt hcUt hUt (hXA₂ n hn))
      (fun d v hv => hXI₂ d v (hUt hv))
    exact fun d v hv => (hUexp d v (hUtOld hv)).trans (hExp₂ d v (hUt hv)).symm
  have hNegOn : f1JetEqOn N Utest (f1JetNeg N X) (f1JetNeg N X₂) :=
    fun d v hv => congrArg Neg.neg (hXon d v hv)
  have hTest : ∀ Q : F1JetSym N, (∀ n ≤ N, f1ZIsAnalytic 0 W₁ (f1JetCoeff N n Q)) →
      ∀ v ∈ Utest, f1JetPrincipal N 0 (f1FiniteOverlapMap N r X 0 Q) v =
        jetTrunc N (fun ε => ∑ n ∈ Finset.range (N+1),
          ε ^ n * f1Principal 0 (f1JetCoeff N n Q) (A ε v)) := by
    intro Q hQ v hv
    have heq := adCongr hBCH hoUt N 0 (vertexExp_congr hBCH hoUt hXon)
      (vertexExp_congr hBCH hoUt hNegOn)
      (show f1JetEqOn N Utest (f1JetExtend N r Q) (f1JetExtend N r Q) from fun _ _ _ => rfl)
    exact (heq 0 v hv).trans ((hTest₂ v hv).2 Q hQ)
  let Wtest := W₁ ∩ S₀ ⁻¹' Utest
  have hWtest := oppositePreimage hGood j i hoW₁ hcW₁ hsW₁ hoUt hcUt (hUtU.trans hsU₁)
  have hwWt : w ∈ Wtest := by
    refine ⟨hwW₁,?_⟩
    change S₀ (R₀ q) ∈ Utest
    rwa [hInvAtR q hqO₁]
  have hPath (v : F1PhasePt) (hv : v ∈ Wtest) :
      Ainv 0 v ∈ Utest ∧ AnalyticAt ℂ (fun x : ℂ × F1PhasePt => Ainv x.1 x.2) (0,v) ∧
      AnalyticAt ℂ (fun x : ℂ × F1PhasePt => A x.1 x.2) (0,Ainv 0 v) ∧
      (∀ᶠ ε in 𝓝 (0 : ℂ), A ε (Ainv ε v) = v) := by
    have hvP := hGWpre hv.1.1
    have hv' : Ainv 0 v ∈ Utest := (hW₁_zero hv.1).symm ▸ hv.2
    refine ⟨hv',(hWindow hvP.2.2.2 v hvP.2.1 rfl).2.1,(hTest₂ _ hv').1,?_⟩
    filter_upwards [closedBall_mem_nhds (0 : ℂ) hα0] with ε hε
    have hDom := ((hPair j i).2.2.2.2 p hpΩ ε hε v ⟨hvP.2.1,hvP.2.2.1⟩).1
    exact ((hCocycle P a W Bn ha hBn.1 p hpB ε (hS ε hε)).2.1 j i v ⟨hvP.2.1,hDom⟩).2.1
  obtain ⟨hXrevA,hXrevI,hXrevS,hXrevExp,hIdent,hIdent',hReverse⟩ :=
    hInverse N U₁ W₁ Utest Wtest r s (fun f v => f (h5TrialRefPhase i j v))
      (fun f v => f (h5TrialRefPhase j i v)) X A Ainv hoO₁ hcO₁ hoW₁ hcW₁ hoUt hUtU (fun _ h => h.1)
      hRRef hSRef hRefR hRefS (fun n hn => selectedTriple_analytic_mono hoO₁ hcO₁ hO₁ (hXA n hn))
      (fun d v hv => hXI d v (hO₁ hv)) (fun d v hv => hXS d v (hO₁ hv)) hTest hPath
  exact ⟨U₁,W₁,Utest,Wtest,X,hoO₁,hcO₁,hO1pre.trans (fun _ h => h.1),
    hoW₁,hcW₁,fun _ h => (hGWpre h.1).1,hoUt,hcUt,hqUt,hUtU,hWtest.1,hWtest.2,hwWt,fun _ h => h.1,
    hForwardMap,hReverseMap,hRRef,hSRef,fun v hv => (hTest₂ v hv).1,fun v hv => (hPath v hv).2.1,
    fun n hn => selectedTriple_analytic_mono hoO₁ hcO₁ hO₁ (hXA n hn),
    fun d v hv => hXI d v (hO₁ hv),fun d v hv => hXS d v (hO₁ hv),
    hXrevA,hXrevI,hXrevS,fun d v hv => hUexp d v (hO₁ hv),hXrevExp,
    ⟨Ui,Gj,τ,τ',hO₁',fun _ hv => hGj hv.1,hiWin,hjWin⟩,hIdent,hIdent',hTest,hReverse⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
