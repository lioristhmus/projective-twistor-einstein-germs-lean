module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_1_single_P_real_and_chiral_families_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_1_diagram_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_metric_level
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_contour_rep_independent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_marked_isometry_uniqueness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_record_fixed_mark_invariant
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_marked_einstein_germ_congr
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_2_chiral_limits_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_real_bridge
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_record_reality_equiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_prop84_generation
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Tactic.Linarith

/-!
# Proof of `T_2_1_single_P_real_and_chiral_families_v1` (`S_2_1_single_P_real_and_chiral_families_v1_v1`)

Lightweight Stage-1 assembly (zero `T_6_1` and zero `T_6_3` dependency, zero `Cards.Closed.*` or
`Cards.Solutions.*` imports) establishing both `HasSinglePLorentzRealFamilyCommonDomain P` and
`HasSinglePChiralAxisFamilyAlignment P` for any single presentation `P` satisfying
`IsP59RepairPresentation P`, `HasSinglePRoundTrip P`, and `HasSinglePConditionedDiagramCommonDomain P`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

private def ofRealVecCLM_RC (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i =>
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) i)

private def physCoordCLM_RC : RealPoint →L[ℝ] Point :=
  (PhysicalFrame.complexFrameEquiv.toLinearMap.toContinuousLinearMap.restrictScalars ℝ).comp
    (ofRealVecCLM_RC 4)

private def realToMetricArgCLM_RC (k : ℕ) :
    ((Fin k → ℝ) × ℝ × RealPoint) →L[ℝ] (GenerationParam k × ℂ × Point) :=
  (ofRealVecCLM_RC k).prodMap (Complex.ofRealCLM.prodMap physCoordCLM_RC)

private theorem analyticAt_finset_sum_rc {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℂ) {x : E}
    (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) x) :
    AnalyticAt ℝ (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (analyticAt_const : AnalyticAt ℝ (fun _ : E => (0 : ℂ)) x)
  | @insert a s ha ih =>
    have hEq : (fun y => ∑ i ∈ insert a s, f i y) =
        fun y => f a y + ∑ i ∈ s, f i y := by
      funext y
      exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem ofReal_re_eq_of_star_eq_rc {z : ℂ} (hz : star z = z) : ((z.re : ℝ) : ℂ) = z := by
  have him : z.im = 0 := by
    have h1 := congrArg Complex.im hz
    simp only [Complex.star_def, Complex.conj_im] at h1
    linarith
  apply Complex.ext
  · rfl
  · simp [him]

private theorem recordConjMinus_real_smul_rc (hRecReal : T_8_4_record_reality_equiv)
    (r : ℕ) (t : ℝ) (U : Spinor.FreePlus ℂ r) :
    recordConjMinus r ((t : ℂ) • U) = (t : ℂ) • recordConjMinus r U := by
  apply Spinor.mixedComponent_ext ℂ
  intro j a
  rw [hRecReal.2.1 r ((t : ℂ) • U) j a, map_smul, map_smul, hRecReal.2.1 r U j a]
  simp only [smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]

private theorem germInput_gen_records_rc
    (hMetric : T_2_4_metric_level)
    (hResRepInd : T_3_1_residue_contour_rep_independent)
    (Λ : ℂ) (g : MetricField) (hg : IsMarkedEinsteinGerm Λ g)
    (δ ρ : ℝ) (hOrig : IsOriginalInput (germInput Λ g δ ρ)) :
    generationPlus (germInput Λ g δ ρ) = germPlusRecord Λ g ∧
    generationMinus (germInput Λ g δ ρ) = germMinusRecord Λ g := by
  obtain ⟨hfp, hfm, _⟩ := (hMetric Λ).2.1 g hg
  have hRefl2 : CechCohomologous 2 δ ρ (residueEncoderPlus (germPlusRecord Λ g))
      δ ρ (residueEncoderPlus (germPlusRecord Λ g)) :=
    ⟨δ, ρ, hOrig.1.1, hOrig.1.2.1, le_rfl, le_rfl, le_rfl, le_rfl,
      fun _ => 0, fun _ => 0, differentiableOn_const 0, differentiableOn_const 0,
      fun p _ => by simp [cechDiff]⟩
  have hRefl6 : CechCohomologous (-6) δ ρ (residueEncoderMinus (germMinusRecord Λ g))
      δ ρ (residueEncoderMinus (germMinusRecord Λ g)) :=
    ⟨δ, ρ, hOrig.2.1, hOrig.2.2.1, le_rfl, le_rfl, le_rfl, le_rfl,
      fun _ => 0, fun _ => 0, differentiableOn_const 0, differentiableOn_const 0,
      fun p _ => by simp [cechDiff]⟩
  obtain ⟨_, _, _, hp⟩ := hResRepInd.1.2 (germPlusRecord Λ g) hfp δ ρ
    (residueEncoderPlus (germPlusRecord Λ g)) δ ρ hOrig.1 hRefl2
  obtain ⟨_, _, _, hm⟩ := hResRepInd.2.2 (germMinusRecord Λ g) hfm δ ρ
    (residueEncoderMinus (germMinusRecord Λ g)) δ ρ hOrig.2 hRefl6
  exact ⟨funext hp, funext hm⟩

private theorem real_family_part1_rc
    (hCore : T_2_1_diagram_core_v1)
    (hMetric : T_2_4_metric_level)
    (hResRepInd : T_3_1_residue_contour_rep_independent)
    (hUniq : T_4_1_marked_isometry_uniqueness)
    (hRealBridge : T_8_4_real_bridge)
    (hRecReal : T_8_4_record_reality_equiv) :
    ∀ (P₀ : GenerationPresentation) (k : ℕ) (a : GenerationInput k)
      (realBase realRetained : Set (Fin k → ℝ)) (Tb Tin : ℝ)
      (W : CartanGenerationWitness k)
      (V E U C : Type) [Fintype V] [Fintype E] [Fintype U] [Fintype C]
      (D : ConditionedDiagramData k V E U C),
      1 < Tb → Tb < Tin →
      IsLorentzRealGenerationFamily a realBase realRetained →
      W.Tb = Tb → W.Tin = Tin →
      IsCartanGenerationWitness P₀ a W →
      IsRealCompatibleDiagram a Tin realBase D →
      let gR : (Fin k → ℝ) → ℝ → RealMetricField :=
        fun s t => restrictToRealMetric (W.metric (ofRealVec s) (t : ℂ))
      let ΩR : Set ((Fin k → ℝ) × ℝ) := realBase ×ˢ Metric.ball (0 : ℝ) Tin
      ∃ rReal : ℝ, 0 < rReal ∧ rReal ≤ W.radius ∧
        (∀ u ∈ Metric.ball (0 : RealPoint) rReal,
          PhysicalFrame.coordinatesToPoint (ofRealVec u) ∈ Metric.ball (0 : Point) W.radius) ∧
        (∀ i j : Fin 4,
          AnalyticOnNhd ℝ
            (fun v : (Fin k → ℝ) × ℝ × RealPoint => gR v.1 v.2.1 v.2.2 i j)
            (realBase ×ˢ (Metric.ball (0 : ℝ) Tin ×ˢ Metric.ball (0 : RealPoint) rReal))) ∧
        (∀ s ∈ realBase, ∀ t ∈ Metric.closedBall (0 : ℝ) Tb,
          IsLorentzRealGerm (W.metric (ofRealVec s) (t : ℂ)) ∧
          IsMarkedRealLorentzEinsteinGerm (t * (a.label (ofRealVec s)).re) (gR s t) ∧
          IsComplexificationOf (W.metric (ofRealVec s) (t : ℂ)) (gR s t)) ∧
        (∀ s ∈ realBase,
          IsLorentzRealGerm (W.metric (ofRealVec s) 1) ∧
          IsMarkedRealLorentzEinsteinGerm ((a.label (ofRealVec s)).re) (gR s 1) ∧
          IsComplexificationOf (W.metric (ofRealVec s) 1) (gR s 1) ∧
          (∀ (gR' : RealMetricField) (g' : MetricField) (δ₀ ρ₀ : ℝ),
            IsMarkedRealLorentzEinsteinGerm ((a.label (ofRealVec s)).re) gR' →
            IsComplexificationOf g' gR' →
            IsOriginalInput (germInput (((a.label (ofRealVec s)).re : ℝ) : ℂ) g' δ₀ ρ₀) →
            OriginalInputEquiv
              (germInput (((a.label (ofRealVec s)).re : ℝ) : ℂ) g' δ₀ ρ₀)
              (a.input (ofRealVec s)) →
            RealFixedMarkIsometric (gR s 1) gR' ∧ RealFixedMarkIsometric gR' (gR s 1))) ∧
        (∀ e : E,
          AnalyticOnNhd ℝ
            (fun x : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.src e)) → ℝ) =>
              realStepEval D x.1.1 x.1.2 (.fwd e) x.2)
            (ΩR ×ˢ realSliceSet (D.parent (D.src e))) ∧
          AnalyticOnNhd ℝ
            (fun x : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.tgt e)) → ℝ) =>
              realStepEval D x.1.1 x.1.2 (.bwd e) x.2)
            (ΩR ×ˢ realSliceSet (D.parent (D.tgt e))) ∧
          ∀ s ∈ realBase, ∀ t ∈ Metric.ball (0 : ℝ) Tin,
            (∀ x ∈ realSliceSet (D.core (D.src e)),
              realStepEval D s t (.fwd e) x ∈ realSliceSet (D.parent (D.tgt e)) ∧
              realStepEval D s t (.bwd e) (realStepEval D s t (.fwd e) x) = x) ∧
            (∀ y ∈ realSliceSet (D.core (D.tgt e)),
              realStepEval D s t (.bwd e) y ∈ realSliceSet (D.parent (D.src e)) ∧
              realStepEval D s t (.fwd e) (realStepEval D s t (.bwd e) y) = y)) ∧
        (∀ c : C,
          rReal ≤ D.compBuf c ∧
          AnalyticOnNhd ℝ
            (fun x : ((Fin k → ℝ) × ℝ) × (Fin (D.dim (D.compStart c)) → ℝ) =>
              realPathEval D x.1.1 x.1.2 (D.compPath c) x.2)
            (ΩR ×ˢ realSliceSet (D.compDomain c)) ∧
          ∀ s ∈ realBase, ∀ t ∈ Metric.ball (0 : ℝ) Tin,
            ∀ x ∈ realSliceSet (D.compDomain c),
              ofRealVec (realPathEval D s t (D.compPath c) x) =
                pathEval D (ofRealVec s) (t : ℂ) (D.compPath c) (ofRealVec x) ∧
              Metric.ball (realPathEval D s t (D.compPath c) x) rReal ⊆
                realSliceSet (D.parent (D.compEnd c)) ∧
              Metric.closedBall (realPathEval D s t (D.compPath c) x) (rReal / 2) ⊆
                realSliceSet (D.parent (D.compEnd c))) := by
  intro P₀ k a realBase realRetained Tb Tin W V E U C _ _ _ _ D hTb1 _hTbTin hRealFam
    hWTb hWTin hWCartan hRealDiag
  rcases hRealFam with ⟨ha, hRealBaseOpen, _hRetComp, _hRetNe, _hRetSub, hBaseSub, _hRetBaseSub,
    hLabelReal, hInReal⟩
  obtain ⟨rBuf, _uMin, _MDiag, hrBuf, _huMin, _hMDiag0,
    _hVert, _hEdgeBnd, _hUnitP, hCompP, _hDiagDeriv, _hDiagJet, hDiagReal⟩ :=
    hCore k a Tin V E U C D ha hRealDiag.1
  obtain ⟨_hRE, _hRU, _hRC, hCompatOut⟩ := hDiagReal realBase hRealBaseOpen hBaseSub
  obtain ⟨hRealEdge, hRealComp⟩ := hCompatOut hRealDiag
  have hWRad : 0 < W.radius := hWCartan.2.2.1
  let C_frame : ℝ := ‖physCoordCLM_RC‖ + 1
  have hCframePos : 0 < C_frame := by linarith [norm_nonneg physCoordCLM_RC]
  let rReal : ℝ := min rBuf (min W.radius (W.radius / C_frame))
  have hrReal : 0 < rReal := lt_min hrBuf (lt_min hWRad (div_pos hWRad hCframePos))
  have hrBufLe : rReal ≤ rBuf := min_le_left _ _
  have hrWLe : rReal ≤ W.radius := (min_le_right _ _).trans (min_le_left _ _)
  have hrDivLe : rReal ≤ W.radius / C_frame := (min_le_right _ _).trans (min_le_right _ _)
  have hCoordBall : ∀ u ∈ Metric.ball (0 : RealPoint) rReal,
      PhysicalFrame.coordinatesToPoint (ofRealVec u) ∈ Metric.ball (0 : Point) W.radius := by
    intro u hu
    have huNorm : ‖u‖ < rReal := by simpa only [Metric.mem_ball, dist_zero_right] using hu
    rw [Metric.mem_ball, dist_zero_right]
    change ‖physCoordCLM_RC u‖ < W.radius
    calc
      ‖physCoordCLM_RC u‖ ≤ ‖physCoordCLM_RC‖ * ‖u‖ := physCoordCLM_RC.le_opNorm u
      _ ≤ C_frame * ‖u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg u)
      _ < C_frame * (W.radius / C_frame) :=
        mul_lt_mul_of_pos_left (huNorm.trans_le hrDivLe) hCframePos
      _ = W.radius := mul_div_cancel₀ W.radius hCframePos.ne'
  have hRealPt : ∀ s ∈ realBase, ∀ t ∈ Metric.closedBall (0 : ℝ) Tb,
      IsLorentzRealGerm (W.metric (ofRealVec s) (t : ℂ)) ∧
      IsMarkedRealLorentzEinsteinGerm (t * (a.label (ofRealVec s)).re)
        (restrictToRealMetric (W.metric (ofRealVec s) (t : ℂ))) ∧
      IsComplexificationOf (W.metric (ofRealVec s) (t : ℂ))
        (restrictToRealMetric (W.metric (ofRealVec s) (t : ℂ))) := by
    intro s hs t ht
    have hp : ofRealVec s ∈ a.base := hBaseSub ⟨s, hs, rfl⟩
    have htC : (t : ℂ) ∈ Metric.closedBall (0 : ℂ) W.Tb := by
      rw [hWTb, Metric.mem_closedBall, dist_zero_right, Complex.norm_real]
      simpa only [Metric.mem_closedBall, dist_zero_right] using ht
    obtain ⟨hWEin, hWNorm, _, _, _, _, _, _, _, _, hWp, hWm⟩ :=
      hWCartan.2.2.2.2.2 (ofRealVec s) hp (t : ℂ) htC
    have hLabEq : ((a.label (ofRealVec s)).re : ℂ) = a.label (ofRealVec s) :=
      ofReal_re_eq_of_star_eq_rc (hLabelReal s hs)
    have hProdEq : ((t * (a.label (ofRealVec s)).re : ℝ) : ℂ) = (t : ℂ) * a.label (ofRealVec s) := by
      rw [Complex.ofReal_mul, hLabEq]
    rcases hInReal s hs with ⟨hOrig, Up, δ, ρ', hUp, _hEnc, hEqA⟩
    have hUm : ResidueFactorialMinus (fun r => recordConjMinus r (Up r)) :=
      (hRecReal.2.2.2.2.1 Up).mp hUp
    have hGenP : ∀ r : ℕ, generationPlus (a.input (ofRealVec s)) r = Up r :=
      (hResRepInd.1.2 Up hUp _ _ _ δ ρ' hOrig.1 hEqA.1).choose_spec.2.2
    have hGenM : ∀ r : ℕ, generationMinus (a.input (ofRealVec s)) r = recordConjMinus r (Up r) :=
      (hResRepInd.2.2 (fun r => recordConjMinus r (Up r)) hUm _ _ _ δ ρ' hOrig.2 hEqA.2).choose_spec.2.2
    have hRecPair : IsLorentzRealRecordPair ((t : ℂ) * a.label (ofRealVec s))
        (germPlusRecord ((t : ℂ) * a.label (ofRealVec s)) (W.metric (ofRealVec s) (t : ℂ)))
        (germMinusRecord ((t : ℂ) * a.label (ofRealVec s)) (W.metric (ofRealVec s) (t : ℂ))) := by
      refine ⟨?_, fun r => ?_⟩
      · rw [← hProdEq, Complex.star_def, Complex.conj_ofReal]
      · rw [hWp, hWm]
        dsimp only
        rw [hGenP r, hGenM r, recordConjMinus_real_smul_rc hRecReal r t (Up r)]
    have hLorReal : IsLorentzRealGerm (W.metric (ofRealVec s) (t : ℂ)) :=
      (hRecReal.2.2.2.2.2.2.1 ((t : ℂ) * a.label (ofRealVec s))
        (W.metric (ofRealVec s) (t : ℂ)) W.radius hWNorm).mpr hRecPair
    rw [← hProdEq] at hWEin
    obtain ⟨hRealEin, hComp⟩ :=
      hRealBridge.2.1 (t * (a.label (ofRealVec s)).re) (W.metric (ofRealVec s) (t : ℂ))
        hWEin hLorReal
    exact ⟨hLorReal, hRealEin, hComp⟩
  refine ⟨rReal, hrReal, hrWLe, hCoordBall, ?_, hRealPt, ?_, hRealEdge, ?_⟩
  · intro i j v hv
    have hvC : realToMetricArgCLM_RC k v ∈
        a.base ×ˢ (Metric.ball (0 : ℂ) W.Tin ×ˢ Metric.ball (0 : Point) W.radius) := by
      refine ⟨hBaseSub ⟨v.1, hv.1, rfl⟩, ?_, hCoordBall v.2.2 hv.2.2⟩
      rw [hWTin, Metric.mem_ball, dist_zero_right]
      change ‖(v.2.1 : ℂ)‖ < Tin
      have ht : ‖v.2.1‖ < Tin := by simpa only [Metric.mem_ball, dist_zero_right] using hv.2.1
      simpa only [Complex.norm_real] using ht
    have hEntry (a' b : Index) : AnalyticAt ℝ
        (fun w : (Fin k → ℝ) × ℝ × RealPoint =>
          W.metric (ofRealVec w.1) (w.2.1 : ℂ)
            (PhysicalFrame.coordinatesToPoint (ofRealVec w.2.2)) a' b) v :=
      ((hWCartan.2.2.2.1 a' b (realToMetricArgCLM_RC k v) hvC).restrictScalars).comp
        ((realToMetricArgCLM_RC k).analyticAt v)
    have hPhys : AnalyticAt ℝ
        (fun w : (Fin k → ℝ) × ℝ × RealPoint =>
          toPhysMetric (W.metric (ofRealVec w.1) (w.2.1 : ℂ)) (ofRealVec w.2.2) i j) v := by
      change AnalyticAt ℝ (fun w : (Fin k → ℝ) × ℝ × RealPoint =>
        ∑ b : Index, (∑ a' : Index, physFrameMatrix a' i *
          W.metric (ofRealVec w.1) (w.2.1 : ℂ)
            (PhysicalFrame.coordinatesToPoint (ofRealVec w.2.2)) a' b) *
          physFrameMatrix b j) v
      refine analyticAt_finset_sum_rc Finset.univ _ fun b _ => ?_
      refine (analyticAt_finset_sum_rc Finset.univ _ fun a' _ => ?_).mul analyticAt_const
      exact analyticAt_const.mul (hEntry a' b)
    exact (Complex.reCLM.analyticAt _).comp hPhys
  · intro s hs
    have h1Tb : (1 : ℝ) ∈ Metric.closedBall (0 : ℝ) Tb := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_one]
      exact hTb1.le
    obtain ⟨hLor1, hEin1, hComp1⟩ := hRealPt s hs 1 h1Tb
    simp only [Complex.ofReal_one, one_mul] at hLor1 hEin1 hComp1
    refine ⟨hLor1, hEin1, hComp1, fun gR' g' δ₀ ρ₀ hEin' hComp' hOrig' hEq' => ?_⟩
    have hp : ofRealVec s ∈ a.base := hBaseSub ⟨s, hs, rfl⟩
    have h1C : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) W.Tb := by
      rw [hWTb, Metric.mem_closedBall, dist_zero_right, norm_one]
      exact hTb1.le
    obtain ⟨hWEin1, _, _, _, _, _, _, _, _, _, hWp1, hWm1⟩ :=
      hWCartan.2.2.2.2.2 (ofRealVec s) hp 1 h1C
    have hLabEq : ((a.label (ofRealVec s)).re : ℂ) = a.label (ofRealVec s) :=
      ofReal_re_eq_of_star_eq_rc (hLabelReal s hs)
    simp only [one_mul, one_smul] at hWEin1 hWp1 hWm1
    rw [← hLabEq] at hWEin1 hWp1 hWm1
    have hg'Ein : IsMarkedEinsteinGerm (((a.label (ofRealVec s)).re : ℝ) : ℂ) g' :=
      hRealBridge.2.2.2.1 ((a.label (ofRealVec s)).re) g' gR' hEin' hComp'
    have hDec' := germInput_gen_records_rc hMetric hResRepInd
      (((a.label (ofRealVec s)).re : ℝ) : ℂ) g' hg'Ein δ₀ ρ₀ hOrig'
    have hOrigA := ha.2.2.2.2.1 (ofRealVec s) hp
    have hEqP : germPlusRecord (((a.label (ofRealVec s)).re : ℝ) : ℂ) g' =
        generationPlus (a.input (ofRealVec s)) := by
      funext r
      rw [← hDec'.1]
      exact (hResRepInd.1.1 _ _ _ _ _ _ hOrig'.1 hOrigA.1 hEq'.1).choose_spec.2.2 r
    have hEqM : germMinusRecord (((a.label (ofRealVec s)).re : ℝ) : ℂ) g' =
        generationMinus (a.input (ofRealVec s)) := by
      funext r
      rw [← hDec'.2]
      exact (hResRepInd.2.1 _ _ _ _ _ _ hOrig'.2 hOrigA.2 hEq'.2).choose_spec.2.2 r
    have hIso1 : FixedMarkIsometric (W.metric (ofRealVec s) 1) g' :=
      hUniq (((a.label (ofRealVec s)).re : ℝ) : ℂ) (W.metric (ofRealVec s) 1) g'
        hWEin1 hg'Ein (hWp1.trans hEqP.symm) (hWm1.trans hEqM.symm)
    have hIso2 : FixedMarkIsometric g' (W.metric (ofRealVec s) 1) :=
      hUniq (((a.label (ofRealVec s)).re : ℝ) : ℂ) g' (W.metric (ofRealVec s) 1)
        hg'Ein hWEin1 (hEqP.trans hWp1.symm) (hEqM.trans hWm1.symm)
    have hIff1 := hRealBridge.2.2.2.2.2.2 ((a.label (ofRealVec s)).re)
      (restrictToRealMetric (W.metric (ofRealVec s) 1)) gR'
      (W.metric (ofRealVec s) 1) g' hEin1 hEin' hComp1 hComp'
    have hIff2 := hRealBridge.2.2.2.2.2.2 ((a.label (ofRealVec s)).re)
      gR' (restrictToRealMetric (W.metric (ofRealVec s) 1))
      g' (W.metric (ofRealVec s) 1) hEin' hEin1 hComp' hComp1
    exact ⟨hIff1.mpr hIso1, hIff2.mpr hIso2⟩
  · intro c
    obtain ⟨hAnC, hPtC⟩ := hRealComp c
    have hhalf : rReal / 2 ≤ rBuf / 2 := by linarith
    refine ⟨hrBufLe.trans (hCompP c).1, hAnC, fun s hs t ht x hx => ?_⟩
    obtain ⟨hComm, hBall, hCBall⟩ := hPtC s hs t ht x hx
    exact ⟨hComm, (Metric.ball_subset_ball hrBufLe).trans hBall,
      (Metric.closedBall_subset_closedBall hhalf).trans hCBall⟩

theorem S_2_1_single_P_real_and_chiral_families_v1_v1
    (hCore : T_2_1_diagram_core_v1)
    (hMetric : T_2_4_metric_level)
    (hResRepInd : T_3_1_residue_contour_rep_independent)
    (hUniq : T_4_1_marked_isometry_uniqueness)
    (hRecInv : T_4_1_record_fixed_mark_invariant)
    (hGermCongr : T_4_3_marked_einstein_germ_congr)
    (hChiralCore : T_8_2_chiral_limits_core_v1)
    (hRealBridge : T_8_4_real_bridge)
    (hRecReal : T_8_4_record_reality_equiv)
    (hProp84Gen : T_8_4_prop84_generation) :
    T_2_1_single_P_real_and_chiral_families_v1 := by
  intro P _hP hRT hCondDiag
  constructor
  · -- Part A: HasSinglePLorentzRealFamilyCommonDomain P
    have hPart1 := real_family_part1_rc hCore hMetric hResRepInd hUniq hRealBridge hRecReal
    refine ⟨hPart1, ?_⟩
    have hFamCommon := hCondDiag.2
    intro k a realBase realRetained Tc Tb Tin V E U C _ _ _ _ D hTc1 hTcTb hTbTin hRealFam hRealDiag
    have hTb1 : 1 < Tb := hTc1.trans hTcTb
    obtain ⟨_E_tr, _F_norm, _hFamV3, _hFixedRule, _hNonCirc, _hFullFin, _hFin6, hFamAtT⟩ :=
      hFamCommon k a hRealFam.1
    obtain ⟨W, B, _ℓ, _ℓMax, _K_opt, _Cc, _r₀, _M_rec, _X_rec, _G_spin, _F_spin,
      U_common, rCommon, _uCommon, _MCommon,
      hUOpen, hURet, _hUBase, _hUF, hUB, hrCommon, _huCommon, _hMCommon, _hrWLe, hrBDLe, _hrℓLe,
      _huHalf, hWProp61, hBTc, _hUnifNorm, _hShrink, _hAgree, _hSixComp, hRayAtOne, _hRest⟩ :=
      hFamAtT Tc Tb Tin hTc1 hTcTb hTbTin V E U C D hRealDiag.1
    obtain ⟨rReal0, hrReal0, hrReal0W, _hCoordBall, hGRAnalytic, hRealPt, hRealOne,
      hRealEdge, hRealComp⟩ :=
      hPart1 P k a realBase realRetained Tb Tin W V E U C D hTb1 hTbTin hRealFam
        hWProp61.2.2.1 hWProp61.2.2.2.1 hWProp61.2.2.2.2.1 hRealDiag
    let realU : Set (Fin k → ℝ) := realBase ∩ (ofRealVecCLM_RC k) ⁻¹' U_common
    let rReal : ℝ := min rReal0 rCommon
    have hRealUOpen : IsOpen realU :=
      hRealFam.2.1.inter (hUOpen.preimage (ofRealVecCLM_RC k).continuous)
    have hRealURet : realRetained ⊆ realU := by
      intro s hs
      exact ⟨hRealFam.2.2.2.2.1 hs, hURet (hRealFam.2.2.2.2.2.2.1 ⟨s, hs, rfl⟩)⟩
    have hRealUSub : realU ⊆ realBase := Set.inter_subset_left
    have hRealUB : ofRealVec '' realU ⊆ B.nearby := by
      rintro _ ⟨s, hs, rfl⟩
      exact hUB hs.2
    have hrReal : 0 < rReal := lt_min hrReal0 hrCommon
    have hrRealLe0 : rReal ≤ rReal0 := min_le_left _ _
    have hrRealLeC : rReal ≤ rCommon := min_le_right _ _
    refine ⟨W, B, realU, rReal, hRealUOpen, hRealURet, hRealUSub, hRealUB, hrReal,
      hrRealLe0.trans hrReal0W, hrRealLeC.trans hrBDLe, hWProp61, hBTc, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      exact (hGRAnalytic i j).mono
        (Set.prod_mono hRealUSub (Set.prod_mono Subset.rfl (Metric.ball_subset_ball hrRealLe0)))
    · intro s hs t ht
      exact hRealPt s (hRealUSub hs) t ht
    · intro s hs
      have hsBase : s ∈ realBase := hRealUSub hs
      have hRay := (hRayAtOne (ofRealVec s) hs.2).1
      obtain ⟨hLor1, hEin1, hComp1, hAgree1⟩ := hRealOne s hsBase
      obtain ⟨gR_gen, g_gen, ρ_gen, hEinG, _hEinGC, hNormG, hCompG, _hResG, δ₀, ρ₀, hOrigG, hEqG⟩ :=
        hProp84Gen.2 ((a.label (ofRealVec s)).re) (a.input (ofRealVec s))
          (hRealFam.2.2.2.2.2.2.2.2 s hsBase)
      obtain ⟨hIso1, hIso2⟩ := hAgree1 gR_gen g_gen δ₀ ρ₀ hEinG hCompG hOrigG hEqG
      exact ⟨hRay, hLor1, hEin1, hComp1, hAgree1,
        gR_gen, g_gen, ρ_gen, hEinG, hNormG, hCompG, ⟨δ₀, ρ₀, hOrigG, hEqG⟩, hIso1, hIso2⟩
    · intro e
      obtain ⟨hFwdA, hBwdA, hEdgePt⟩ := hRealEdge e
      exact ⟨hFwdA.mono (Set.prod_mono (Set.prod_mono hRealUSub Subset.rfl) Subset.rfl),
        hBwdA.mono (Set.prod_mono (Set.prod_mono hRealUSub Subset.rfl) Subset.rfl),
        fun s hs t ht => hEdgePt s (hRealUSub hs) t ht⟩
    · intro c
      obtain ⟨hBufC, hAnC, hPtC⟩ := hRealComp c
      have hhalf : rReal / 2 ≤ rReal0 / 2 := by linarith
      refine ⟨hrRealLe0.trans hBufC,
        hAnC.mono (Set.prod_mono (Set.prod_mono hRealUSub Subset.rfl) Subset.rfl),
        fun s hs t ht x hx => ?_⟩
      obtain ⟨hComm, hBall, hCBall⟩ := hPtC s (hRealUSub hs) t ht x hx
      exact ⟨hComm, (Metric.ball_subset_ball hrRealLe0).trans hBall,
        (Metric.closedBall_subset_closedBall hhalf).trans hCBall⟩
  · -- Part B: HasSinglePChiralAxisFamilyAlignment P
    obtain ⟨hClause1a, _, _, hClause2b, _, hClause3b, _⟩ := hChiralCore
    intro k a Tc Tb Tin hTc1 hTcTb hTbTin ha
    obtain ⟨_, _, _, _, _, _, _, hStageFam⟩ := hRT.1 k a ha
    obtain ⟨⟨W, hWProp61⟩, hBOfW⟩ := hStageFam Tc Tb Tin hTc1 hTcTb hTbTin
    obtain ⟨B, _, _, _, _, hBTc, _, _, _, ⟨⟨U_B, _, _, hUBOpen, hUBRet, hUBSub, _⟩, _, _⟩, hRayScale⟩ :=
      hBOfW W hWProp61
    let U_common : Set (GenerationParam k) := U_B ∩ a.base
    have hUOpen : IsOpen U_common := hUBOpen.inter ha.1
    have hURet : a.retained ⊆ U_common := Set.subset_inter hUBRet ha.2.2.2.1
    have hUSubB : U_common ⊆ B.nearby := Set.inter_subset_left.trans hUBSub
    have hUSubBase : U_common ⊆ a.base := Set.inter_subset_right
    have hWCartan : IsCartanGenerationWitness P a W := hWProp61.2.2.2.2.1
    have hWTb : W.Tb = Tb := hWProp61.2.2.1
    have hGenRay : ∀ p ∈ U_common, IsGeneratedRayAtOne a W B p :=
      fun p hp => (hRayScale p (hUSubB hp)).1
    have h1Tb : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) W.Tb := by
      rw [hWTb, Metric.mem_closedBall, dist_zero_right, norm_one]
      linarith
    refine ⟨W, B, U_common, hUOpen, hURet, hUSubB, hWProp61, hBTc, hGenRay, ?_, ?_, ?_⟩
    · -- Pure positive chiral axis
      intro hPureP
      have hWPos : ∀ p ∈ a.base, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tb,
          IsPurePositiveChiralRecord (ε * a.label p) (W.metric p ε) ∧
          IsSelfDualWeylOn (ε * a.label p) (W.metric p ε) W.radius (W.frame p ε) := by
        intro p hp ε hε
        have hε' : ε ∈ Metric.closedBall (0 : ℂ) W.Tb := by rwa [hWTb]
        obtain ⟨_, hWNorm, hWFrame, _, _, _, _, _, _, _, _, hWm⟩ := hWCartan.2.2.2.2.2 p hp ε hε'
        have hgm0 : ∀ r : ℕ, generationMinus (a.input p) r = 0 :=
          (hClause2b (a.input p) (ha.2.2.2.2.1 p hp)).1.mp (hPureP p hp)
        have hRecP : IsPurePositiveChiralRecord (ε * a.label p) (W.metric p ε) := by
          intro r
          rw [congrFun hWm r, hgm0 r, smul_zero]
        exact ⟨hRecP, (hClause1a (ε * a.label p) (W.metric p ε) W.radius (W.frame p ε)
          hWNorm hWFrame).1.mp hRecP⟩
      refine ⟨hWPos, fun p hp g hRec => ?_⟩
      obtain ⟨_, _, _, g₀, _, hgUniq, hg₀Ein, hIsoVia, _, _, _, _, _, _, _⟩ := hGenRay p hp
      have heq : g =ᶠ[𝓝 (0 : Point)] g₀ := hgUniq g hRec
      have hgEin : IsMarkedEinsteinGerm (a.label p) g := hGermCongr (a.label p) g g₀ heq hg₀Ein
      have hW1Ein : IsMarkedEinsteinGerm (a.label p) (W.metric p 1) := by
        simpa only [one_mul] using (hWCartan.2.2.2.2.2 p (hUSubBase hp) 1 h1Tb).1
      have hIsoW : FixedMarkIsometric g (W.metric p 1) :=
        ⟨RayHom.base (B.comparison p 1), hIsoVia.1, hIsoVia.2.1, hIsoVia.2.2.1,
          hIsoVia.2.2.2.trans heq.symm⟩
      have hgmW : germMinusRecord (a.label p) g = germMinusRecord (a.label p) (W.metric p 1) :=
        (hRecInv (a.label p) g (W.metric p 1) hgEin hW1Ein hIsoW).2
      have hW1Pos : IsPurePositiveChiralRecord (a.label p) (W.metric p 1) := by
        have h1' : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) Tb := by rwa [← hWTb]
        simpa only [one_mul] using (hWPos p (hUSubBase hp) 1 h1').1
      refine ⟨fun r => ?_, hIsoW⟩
      rw [congrFun hgmW r, hW1Pos r]
    · -- Pure negative chiral axis
      intro hPureN
      have hWNeg : ∀ p ∈ a.base, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tb,
          IsPureNegativeChiralRecord (ε * a.label p) (W.metric p ε) ∧
          IsAntiSelfDualWeylOn (ε * a.label p) (W.metric p ε) W.radius (W.frame p ε) := by
        intro p hp ε hε
        have hε' : ε ∈ Metric.closedBall (0 : ℂ) W.Tb := by rwa [hWTb]
        obtain ⟨_, hWNorm, hWFrame, _, _, _, _, _, _, _, hWp, _⟩ := hWCartan.2.2.2.2.2 p hp ε hε'
        have hgp0 : ∀ r : ℕ, generationPlus (a.input p) r = 0 :=
          (hClause2b (a.input p) (ha.2.2.2.2.1 p hp)).2.mp (hPureN p hp)
        have hRecN : IsPureNegativeChiralRecord (ε * a.label p) (W.metric p ε) := by
          intro r
          rw [congrFun hWp r, hgp0 r, smul_zero]
        exact ⟨hRecN, (hClause1a (ε * a.label p) (W.metric p ε) W.radius (W.frame p ε)
          hWNorm hWFrame).2.1.mp hRecN⟩
      refine ⟨hWNeg, fun p hp g hRec => ?_⟩
      obtain ⟨_, _, _, g₀, _, hgUniq, hg₀Ein, hIsoVia, _, _, _, _, _, _, _⟩ := hGenRay p hp
      have heq : g =ᶠ[𝓝 (0 : Point)] g₀ := hgUniq g hRec
      have hgEin : IsMarkedEinsteinGerm (a.label p) g := hGermCongr (a.label p) g g₀ heq hg₀Ein
      have hW1Ein : IsMarkedEinsteinGerm (a.label p) (W.metric p 1) := by
        simpa only [one_mul] using (hWCartan.2.2.2.2.2 p (hUSubBase hp) 1 h1Tb).1
      have hIsoW : FixedMarkIsometric g (W.metric p 1) :=
        ⟨RayHom.base (B.comparison p 1), hIsoVia.1, hIsoVia.2.1, hIsoVia.2.2.1,
          hIsoVia.2.2.2.trans heq.symm⟩
      have hgpW : germPlusRecord (a.label p) g = germPlusRecord (a.label p) (W.metric p 1) :=
        (hRecInv (a.label p) g (W.metric p 1) hgEin hW1Ein hIsoW).1
      have hW1Neg : IsPureNegativeChiralRecord (a.label p) (W.metric p 1) := by
        have h1' : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) Tb := by rwa [← hWTb]
        simpa only [one_mul] using (hWNeg p (hUSubBase hp) 1 h1').1
      refine ⟨fun r => ?_, hIsoW⟩
      rw [congrFun hgpW r, hW1Neg r]
    · -- Double-chiral zero input: constant curvature & Λ = 0 flat limit
      intro hDbl
      have hCC : ∀ p ∈ a.base, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tb,
          IsConstantCurvatureOn (ε * a.label p) (W.metric p ε) W.radius (W.frame p ε) := by
        intro p hp ε hε
        have hε' : ε ∈ Metric.closedBall (0 : ℂ) W.Tb := by rwa [hWTb]
        obtain ⟨_, hWNorm, hWFrame, _, _, _, _, _, _, _, hWp, hWm⟩ := hWCartan.2.2.2.2.2 p hp ε hε'
        have hOrig := ha.2.2.2.2.1 p hp
        have hgp0 : ∀ r : ℕ, generationPlus (a.input p) r = 0 :=
          (hClause2b (a.input p) hOrig).2.mp ⟨hOrig, (hDbl p hp).2.1⟩
        have hgm0 : ∀ r : ℕ, generationMinus (a.input p) r = 0 :=
          (hClause2b (a.input p) hOrig).1.mp ⟨hOrig, (hDbl p hp).2.2⟩
        have hRecP : IsPurePositiveChiralRecord (ε * a.label p) (W.metric p ε) := fun r => by
          rw [congrFun hWm r, hgm0 r, smul_zero]
        have hRecN : IsPureNegativeChiralRecord (ε * a.label p) (W.metric p ε) := fun r => by
          rw [congrFun hWp r, hgp0 r, smul_zero]
        exact (hClause1a (ε * a.label p) (W.metric p ε) W.radius (W.frame p ε)
          hWNorm hWFrame).2.2.mp ⟨hRecP, hRecN⟩
      refine ⟨hCC, fun p hp hLab0 => ?_⟩
      obtain ⟨hW1Ein, _, _, _, _, _, _, _, _, _, hWp, hWm⟩ := hWCartan.2.2.2.2.2 p hp 1 h1Tb
      have hOrig := ha.2.2.2.2.1 p hp
      have hgp0 : ∀ r : ℕ, generationPlus (a.input p) r = 0 :=
        (hClause2b (a.input p) hOrig).2.mp ⟨hOrig, (hDbl p hp).2.1⟩
      have hgm0 : ∀ r : ℕ, generationMinus (a.input p) r = 0 :=
        (hClause2b (a.input p) hOrig).1.mp ⟨hOrig, (hDbl p hp).2.2⟩
      rw [hLab0, mul_zero] at hW1Ein hWp hWm
      have hRecP : IsPurePositiveChiralRecord 0 (W.metric p 1) := fun r => by
        rw [congrFun hWm r, hgm0 r, smul_zero]
      have hRecN : IsPureNegativeChiralRecord 0 (W.metric p 1) := fun r => by
        rw [congrFun hWp r, hgp0 r, smul_zero]
      exact hClause3b.2.2.2.2.2.2.2 (W.metric p 1) hW1Ein hRecP hRecN

end ProjectiveTwistorEinsteinGerms.Cards

end
