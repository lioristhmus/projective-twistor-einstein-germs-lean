module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_1_single_P_conditioned_diagrams_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_1_diagram_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_correspondence
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_family
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_contour_family_radius
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_contour_rep_independent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_uniform_normal_spin_domains
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_cartan_family_uniform_geometry_v1
public import Mathlib.Tactic.Linarith

/-!
# Proof of `T_2_1_single_P_conditioned_diagrams_v1` (`S_2_1_single_P_conditioned_diagrams_v1_v1`)

Lightweight Stage-1 assembly (zero `T_6_3` dependency, zero `Cards.Closed.*` or `Cards.Solutions.*`
imports) lifting any fixed presentation `P` carrying `HasSinglePRoundTrip P` to the full
Definition 2.1 conditioned finite diagram common-domain and finite Taylor jet package
`HasSinglePConditionedDiagramCommonDomain P`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField
open scoped Topology BigOperators

private theorem exists_max_fin_cd {d : ℕ} (f : Fin (d + 1) → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m : Fin (d + 1), f m ≤ M := by
  refine ⟨∑ m : Fin (d + 1), max (f m) 0,
    Finset.sum_nonneg (fun _ _ => le_max_right _ _), fun m => ?_⟩
  exact (le_max_left (f m) 0).trans
    (Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ m))

private theorem cech_subset_chart_cd {δ₁ ρ₁ δ₂ ρ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hρ : ρ₁ ≤ ρ₂) :
    cechChartDomain δ₁ ρ₁ ⊆ cechChartDomain δ₂ ρ₂ := by
  intro q hq
  exact ⟨hq.1.trans_le hδ, hq.2.trans_le hρ⟩

private theorem cech_subset_overlap_cd {δ₁ ρ₁ δ₂ ρ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hρ : ρ₁ ≤ ρ₂) :
    cechOverlapDomain δ₁ ρ₁ ⊆ cechOverlapDomain δ₂ ρ₂ := by
  intro q hq
  exact ⟨⟨hq.1.1.trans_le hδ, hq.1.2.trans_le hρ⟩, hq.2.1,
    ⟨hq.2.2.1.trans_le hδ, hq.2.2.2.trans_le hρ⟩⟩

private theorem shrink_markedNormalEinstein_cd {Λ : ℂ} {g : MetricField} {r ρ : ℝ}
    (hr : 0 < r) (hle : r ≤ ρ) (hg : IsMarkedNormalEinsteinOn Λ g ρ) :
    IsMarkedNormalEinsteinOn Λ g r :=
  ⟨hr, hg.2.1, fun x hx => hg.2.2 x (Metric.ball_subset_ball hle hx)⟩

private theorem shrink_radialFrame_cd {g : MetricField} {E : Point → Matrix Index Index ℂ} {r ρ : ℝ}
    (hle : r ≤ ρ) (hE : IsRadialFrameOn g ρ E) :
    IsRadialFrameOn g r E :=
  ⟨hE.1, fun x hx => hE.2 x (Metric.ball_subset_ball hle hx)⟩

private theorem diff_slice_second_cd {k : ℕ} {T : Set (GenerationParam k)} {U : Set CechPt}
    {f : GenerationParam k → CechPt → ℂ}
    (hf : DifferentiableOn ℂ (fun q : GenerationParam k × CechPt => f q.1 q.2) (T ×ˢ U))
    {p : GenerationParam k} (hp : p ∈ T) :
    DifferentiableOn ℂ (f p) U := by
  have hPair : DifferentiableOn ℂ (fun q : CechPt => (p, q)) U :=
    (differentiableOn_const p).prodMk differentiableOn_id
  exact hf.comp hPair (fun q hq => ⟨hp, hq⟩)

theorem S_2_1_single_P_conditioned_diagrams_v1_v1
    (hCore : T_2_1_diagram_core_v1)
    (hResCorr : T_3_1_residue_correspondence)
    (hResFam : T_3_1_residue_family)
    (hContourFam : T_3_1_residue_contour_family_radius)
    (hResRepInd : T_3_1_residue_contour_rep_independent)
    (hUniformSpin : T_4_1_uniform_normal_spin_domains)
    (hProp61 : T_6_1_cartan_family_uniform_geometry_v1) :
    T_2_1_single_P_conditioned_diagrams_v1 := by
  intro P _hP hRT
  refine ⟨hRT.2.2.1, ?_⟩
  intro k a ha
  -- Unified §5 finite execution & normalization chosen once per family `a`
  obtain ⟨E_tr, F_norm, hFamV3, hFixedRule, hNonCirc, hFullFin, hFin6, hAnalytic⟩ :=
    hRT.1 k a ha
  refine ⟨E_tr, F_norm, hFamV3, hFixedRule, hNonCirc, hFullFin, hFin6, ?_⟩
  intro Tc Tb Tin hTc1 hTcTb hTbTin V E U C _ _ _ _ D hD
  have hTb1 : 1 < Tb := hTc1.trans hTcTb
  have hTcTin : Tc < Tin := hTcTb.trans hTbTin
  -- (A) Conditioned finite diagram core bounds
  obtain ⟨rBuf, uMin, MDiag, hrBuf, huMin, hMDiag0,
    hVert, hEdgeBound, hUnitProp, hCompProp, hDiagDeriv, hDiagJet, _hDiagReal⟩ :=
    hCore k a Tin V E U C D ha hD
  -- (B) Proposition 6.1 Cartan family uniform geometry on this exact P
  obtain ⟨r₀, M_rec, X_rec, _S_ten, _ρSlice, _rVertFlow, _rChart, _rSubm, _rSliceSubm,
    _ΦVert, _eQuot, _eQuotInv, _qQuot, W, _χ, _ψ, _rNorm, _rInv, _δGraph, _CGraph, _rQuot,
    hP61Body⟩ :=
    hProp61 Tb Tin hTb1 hTbTin P k a ha
  rcases hP61Body with
    ⟨hr₀, hM_rec0, hX_rec, hX_rec_pt, _hZ_bound,
     _hρSlice, _hρSliceLe, _hSInvLe, _hrVF, _hrVFLe, _hrCh, _hrChLe, _hrSub, _hrSubLe,
     _hrSlSub, _h1, _h2, _h3, _hSU, _hSCol, _hαJ, _hαIJ, _hΦV, _heQ, _heQI, _hqQ, _hChartAll,
     _hrNorm, _hrNormLe, _hrInv, _hrInvLe, hWTb, hWTin, hWCartan, hWCartanT,
     _hχA, _hψA, hWGeoA, hWParA, _hWParInvA, _hNormAll, hP61Deriv, _hTrAll, _hRest6⟩
  have hWProp61 : IsProp61AnalyticWitness P a Tb Tin W :=
    ⟨hTb1, hTbTin, hWTb, hWTin, hWCartan, hWCartanT, hWGeoA, hWParA⟩
  have hWRad : 0 < W.radius := hWCartan.2.2.1
  -- (C) Proposition 4.1 uniform normal spin-domain family on a.base
  obtain ⟨ρSpin, hρSpin, _hSpinPt, hSpinFam⟩ := hUniformSpin r₀ M_rec hr₀ hM_rec0
  obtain ⟨G_spin, F_spin, hGSpinA, hFSpinA, hSpinAll⟩ :=
    hSpinFam (GenerationParam k) a.base X_rec hX_rec (fun p hp => (hX_rec_pt p hp).1)
  -- (D) Unified §6 analytic normalization & ε = 1 ray/scale directly from HasSinglePUnifiedGeneration
  obtain ⟨B, ℓ, ℓMax, K_opt, Cc, hBTc, hUnifNorm, hShrink, hAgree, hSixComp, hRayScale⟩ :=
    (hAnalytic Tc Tb Tin hTc1 hTcTb hTbTin).2 W hWProp61
  obtain ⟨U_B, rUnif, M_I, hUBOpen, hUBRet, hUBSub, hrUnif, hrUnifLe, _hMI0, _⟩ := hSixComp.1
  have hℓPos : 0 < ℓ := hUnifNorm.2.1
  have hBDPos : 0 < B.D.pointRadius := hrUnif.trans_le hrUnifLe
  -- (E) Theorem 3.1 bounded-input normal form, residue family, and contour radius
  have hBddRadius : ∃ rBdd : ℝ, 0 < rBdd ∧
      (IsBoundedGenerationInput a →
        ∃ (δ' ρ' δContour : ℝ)
          (Up : GenerationParam k → (r : ℕ) → Spinor.FreePlus ℂ r)
          (Um : GenerationParam k → (r : ℕ) → Spinor.FreeMinus ℂ r)
          (aNP aSP aNM aSM : GenerationParam k → CechPt → ℂ),
          0 < δ' ∧ 1 < ρ' ∧ 0 < δContour ∧ rBdd ≤ δContour ∧
          IsResidueHoloPlusFamily k a.base Up ∧
          IsResidueHoloMinusFamily k a.base Um ∧
          DifferentiableOn ℂ (fun q : GenerationParam k × CechPt => aNP q.1 q.2)
            (a.base ×ˢ cechChartDomain δ' ρ') ∧
          DifferentiableOn ℂ (fun q : GenerationParam k × CechPt => aSP q.1 q.2)
            (a.base ×ˢ cechChartDomain δ' ρ') ∧
          DifferentiableOn ℂ (fun q : GenerationParam k × CechPt => aNM q.1 q.2)
            (a.base ×ˢ cechChartDomain δ' ρ') ∧
          DifferentiableOn ℂ (fun q : GenerationParam k × CechPt => aSM q.1 q.2)
            (a.base ×ˢ cechChartDomain δ' ρ') ∧
          ∀ p ∈ a.base,
            (∀ q ∈ cechOverlapDomain δ' ρ',
              HasSum (fun n : ℕ => cechNormalTerm 2 (residuePlusArray (Up p)) n q)
                ((a.input p).1.2.2 q - cechDiff 2 (aNP p) (aSP p) q) ∧
              HasSum (fun n : ℕ => cechNormalTerm (-6) (residueMinusArray (Um p)) n q)
                ((a.input p).2.2.2 q - cechDiff (-6) (aNM p) (aSM p) q)) ∧
            (∀ (A : Fin 4 → Fin 2) (n : ℕ),
              ContDiffOn ℂ n (fun x => residueFlatContourPlus (a.input p).1.2.2 x A)
                (Metric.ball (0 : ResidueFlatPoint) δContour) ∧
              ContDiffOn ℂ n (fun x => residueFlatContourMinus (a.input p).2.2.2 x A)
                (Metric.ball (0 : ResidueFlatPoint) δContour)) ∧
            (∀ r : ℕ, generationPlus (a.input p) r = Up p r ∧
              generationMinus (a.input p) r = Um p r)) := by
    by_cases hBdd : IsBoundedGenerationInput a
    · rcases hBdd with ⟨δ, ρ, _M_in, hRad, hFamP, hFamM, _hLabD, _hSpinD, _hBnds⟩
      obtain ⟨δ₁, ρ₁, hδ₁, hρ₁, hδ₁le, hρ₁le, Up, aNP, aSP, hUpFam, haNP, haSP, _hMP, hSumP⟩ :=
        hResFam.1.1 k a.base δ ρ (fun p => (a.input p).1.2.2) hFamP
      obtain ⟨δ₂, ρ₂, hδ₂, hρ₂, hδ₂le, hρ₂le, Um, aNM, aSM, hUmFam, haNM, haSM, _hMM, hSumM⟩ :=
        hResFam.2.1 k a.base δ ρ (fun p => (a.input p).2.2.2) hFamM
      obtain ⟨_UpC, _hUpCFam, hContP⟩ :=
        (hContourFam.1 k a.base δ ρ (fun p => (a.input p).1.2.2) hFamP).1
      obtain ⟨_UmC, _hUmCFam, hContM⟩ :=
        (hContourFam.1 k a.base δ ρ (fun p => (a.input p).2.2.2) hFamM).2
      have hδpos : 0 < δ := lt_of_lt_of_le hδ₁ hδ₁le
      let δ' : ℝ := min δ₁ δ₂
      let ρ' : ℝ := min ρ₁ ρ₂
      let δContour : ℝ := δ / 2
      have hδ' : 0 < δ' := lt_min hδ₁ hδ₂
      have hρ' : 1 < ρ' := lt_min hρ₁ hρ₂
      have hδC : 0 < δContour := half_pos hδpos
      have hSubChart1 : a.base ×ˢ cechChartDomain δ' ρ' ⊆ a.base ×ˢ cechChartDomain δ₁ ρ₁ :=
        Set.prod_mono Subset.rfl (cech_subset_chart_cd (min_le_left _ _) (min_le_left _ _))
      have hSubChart2 : a.base ×ˢ cechChartDomain δ' ρ' ⊆ a.base ×ˢ cechChartDomain δ₂ ρ₂ :=
        Set.prod_mono Subset.rfl (cech_subset_chart_cd (min_le_right _ _) (min_le_right _ _))
      have hSubOv1 : cechOverlapDomain δ' ρ' ⊆ cechOverlapDomain δ₁ ρ₁ :=
        cech_subset_overlap_cd (min_le_left _ _) (min_le_left _ _)
      have hSubOv2 : cechOverlapDomain δ' ρ' ⊆ cechOverlapDomain δ₂ ρ₂ :=
        cech_subset_overlap_cd (min_le_right _ _) (min_le_right _ _)
      refine ⟨δContour, hδC, fun _ =>
        ⟨δ', ρ', δContour, Up, Um, aNP, aSP, aNM, aSM,
          hδ', hρ', hδC, le_rfl, hUpFam, hUmFam,
          haNP.mono hSubChart1, haSP.mono hSubChart1,
          haNM.mono hSubChart2, haSM.mono hSubChart2, fun p hp => ?_⟩⟩
      refine ⟨fun q hq => ⟨hSumP p hp q (hSubOv1 hq), hSumM p hp q (hSubOv2 hq)⟩,
        fun A n => ⟨(hContP p hp).1 A n, (hContM p hp).1 A n⟩, fun r => ?_⟩
      have hInP : IsCechRep δ ρ (a.input p).1.2.2 := by
        have hOrig := (ha.2.2.2.2.1 p hp).1
        have hEqR := hRad p hp
        unfold IsCechClassRep at hOrig
        rw [hEqR.1, hEqR.2.1] at hOrig
        exact hOrig
      have hInM : IsCechRep δ ρ (a.input p).2.2.2 := by
        have hOrig := (ha.2.2.2.2.1 p hp).2
        have hEqR := hRad p hp
        unfold IsCechClassRep at hOrig
        rw [hEqR.2.2.1, hEqR.2.2.2] at hOrig
        exact hOrig
      have hUpFact : ResidueFactorialPlus (Up p) := by
        obtain ⟨C, R₀, hC, hR₀, hBnd⟩ := hUpFam.2.1
        exact ⟨C, R₀, hC, hR₀, hBnd p hp⟩
      have hUmFact : ResidueFactorialMinus (Um p) := by
        obtain ⟨C, R₀, hC, hR₀, hBnd⟩ := hUmFam.2.1
        exact ⟨C, R₀, hC, hR₀, hBnd p hp⟩
      obtain ⟨δeP, ρeP, hEncP, hSumEncP⟩ := hResCorr.1.2.2 (Up p) hUpFact
      obtain ⟨δeM, ρeM, hEncM, hSumEncM⟩ := hResCorr.2.2.2 (Um p) hUmFact
      have hCohP : CechCohomologous 2 δ ρ (a.input p).1.2.2 δeP ρeP (residueEncoderPlus (Up p)) := by
        refine ⟨min δ₁ δeP, min ρ₁ ρeP, lt_min hδ₁ hEncP.1, lt_min hρ₁ hEncP.2.1,
          (min_le_left _ _).trans hδ₁le, min_le_right _ _,
          (min_le_left _ _).trans hρ₁le, min_le_right _ _,
          aNP p, aSP p,
          (diff_slice_second_cd haNP hp).mono (cech_subset_chart_cd (min_le_left _ _) (min_le_left _ _)),
          (diff_slice_second_cd haSP hp).mono (cech_subset_chart_cd (min_le_left _ _) (min_le_left _ _)),
          fun q hq => ?_⟩
        have h1 := hSumP p hp q
          (cech_subset_overlap_cd (min_le_left _ _) (min_le_left _ _) hq)
        have h2 := hSumEncP q
          (cech_subset_overlap_cd (min_le_right _ _) (min_le_right _ _) hq)
        have heq := h1.unique h2
        linear_combination heq
      have hCohM : CechCohomologous (-6) δ ρ (a.input p).2.2.2 δeM ρeM (residueEncoderMinus (Um p)) := by
        refine ⟨min δ₂ δeM, min ρ₂ ρeM, lt_min hδ₂ hEncM.1, lt_min hρ₂ hEncM.2.1,
          (min_le_left _ _).trans hδ₂le, min_le_right _ _,
          (min_le_left _ _).trans hρ₂le, min_le_right _ _,
          aNM p, aSM p,
          (diff_slice_second_cd haNM hp).mono (cech_subset_chart_cd (min_le_left _ _) (min_le_left _ _)),
          (diff_slice_second_cd haSM hp).mono (cech_subset_chart_cd (min_le_left _ _) (min_le_left _ _)),
          fun q hq => ?_⟩
        have h1 := hSumM p hp q
          (cech_subset_overlap_cd (min_le_left _ _) (min_le_left _ _) hq)
        have h2 := hSumEncM q
          (cech_subset_overlap_cd (min_le_right _ _) (min_le_right _ _) hq)
        have heq := h1.unique h2
        linear_combination heq
      have hGP := (hResRepInd.1.2 (Up p) hUpFact δ ρ (a.input p).1.2.2 δeP ρeP hInP hCohP).choose_spec.2.2 r
      have hGM := (hResRepInd.2.2 (Um p) hUmFact δ ρ (a.input p).2.2.2 δeM ρeM hInM hCohM).choose_spec.2.2 r
      exact ⟨hGP, hGM⟩
    · exact ⟨1, one_pos, fun h => False.elim (hBdd h)⟩
  obtain ⟨rBdd, hrBdd, hBddOut⟩ := hBddRadius
  -- (F) Combine common open neighborhood, common radius, unit margin, and upper bound
  let U_common : Set (GenerationParam k) := F_norm.nearby ∩ U_B
  let rCommon : ℝ := min rBuf (min W.radius (min B.D.pointRadius (min ℓ (min ρSpin rBdd))))
  let uCommon : ℝ := min uMin (1 / 2 : ℝ)
  let MCommon : ℝ := max MDiag (max M_rec M_I)
  have hUOpen : IsOpen U_common := hFamV3.1.inter hUBOpen
  have hURet : a.retained ⊆ U_common := Set.subset_inter hFamV3.2.1 hUBRet
  have hUBase : U_common ⊆ a.base :=
    Set.inter_subset_left.trans (subset_closure.trans hFamV3.2.2.1)
  have hUF : U_common ⊆ F_norm.nearby := Set.inter_subset_left
  have hUB : U_common ⊆ B.nearby := Set.inter_subset_right.trans hUBSub
  have hrCommon : 0 < rCommon :=
    lt_min hrBuf (lt_min hWRad (lt_min hBDPos (lt_min hℓPos (lt_min hρSpin hrBdd))))
  have huCommon : 0 < uCommon := lt_min huMin (by norm_num)
  have hMCommon : 0 ≤ MCommon := le_max_of_le_left hMDiag0
  have hrBufLe : rCommon ≤ rBuf := min_le_left _ _
  have hrWLe : rCommon ≤ W.radius := (min_le_right _ _).trans (min_le_left _ _)
  have hrBDLe : rCommon ≤ B.D.pointRadius :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrℓLe : rCommon ≤ ℓ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrSpinLe : rCommon ≤ ρSpin :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hrBddLe : rCommon ≤ rBdd :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have huMinLe : uCommon ≤ uMin := min_le_left _ _
  have huHalfLe : uCommon ≤ (1 / 2 : ℝ) := min_le_right _ _
  refine ⟨W, B, ℓ, ℓMax, K_opt, Cc, r₀, M_rec, X_rec, G_spin, F_spin,
    U_common, rCommon, uCommon, MCommon,
    hUOpen, hURet, hUBase, hUF, hUB, hrCommon, huCommon, hMCommon, hrWLe, hrBDLe, hrℓLe, huHalfLe,
    hWProp61, hBTc, hUnifNorm, hShrink, hAgree,
    hSixComp, fun p hp => hRayScale p (hUB hp), hr₀, hM_rec0, hX_rec, hX_rec_pt,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- G_spin analytic on a.base × ball 0 rCommon
    intro i j
    exact (hGSpinA i j).mono (Set.prod_mono Subset.rfl (Metric.ball_subset_ball hrSpinLe))
  · -- F_spin analytic on a.base × ball 0 rCommon
    intro i j
    exact (hFSpinA i j).mono (Set.prod_mono Subset.rfl (Metric.ball_subset_ball hrSpinLe))
  · -- Prop 4.1 normal/radial properties shrunk to rCommon
    intro p hp
    obtain ⟨hEin, hNorm, hRad, hRec⟩ := hSpinAll p hp
    have hSc : scalarField (toFamily r₀ (X_rec p)) = a.label p := (hX_rec_pt p hp).2.1
    have hFr := (hX_rec_pt p hp).2.2
    rw [hSc] at hEin hNorm hRec
    refine ⟨hEin, shrink_markedNormalEinstein_cd hrCommon hrSpinLe hNorm,
      shrink_radialFrame_cd hrSpinLe hRad, fun r => ?_⟩
    simpa only [hFr r] using hRec r
  · -- Vertex buffers shrunk to rCommon
    intro v
    obtain ⟨h1, h2, h3, h4⟩ := hVert v
    have hhalf : rCommon / 2 ≤ rBuf / 2 := by linarith
    exact ⟨hrBufLe.trans h1, hrBufLe.trans h2,
      fun z hz => (Metric.closedBall_subset_closedBall hhalf).trans (h3 z hz),
      fun z hz => (Metric.closedBall_subset_closedBall hhalf).trans (h4 z hz)⟩
  · -- Edge bounds dominated by MCommon
    intro e
    exact (hEdgeBound e).trans (le_max_left _ _)
  · -- Units dominated by (uCommon, MCommon)
    intro u
    obtain ⟨hlow, hup, hinvA, hpt⟩ := hUnitProp u
    refine ⟨huMinLe.trans hlow, hup.trans (le_max_left _ _), hinvA, fun p hp ε hε z hz => ?_⟩
    obtain ⟨hne, hmul, hnorm⟩ := hpt p hp ε hε z hz
    exact ⟨hne, hmul, hnorm.trans (inv_anti₀ huCommon huMinLe)⟩
  · -- Specified finite composites shrunk to rCommon
    intro c
    obtain ⟨hrc, hA, hpt⟩ := hCompProp c
    have hhalf : rCommon / 2 ≤ rBuf / 2 := by linarith
    refine ⟨hrBufLe.trans hrc, hA, fun p hp ε hε z hz => ?_⟩
    exact ⟨(Metric.ball_subset_ball hrBufLe).trans (hpt p hp ε hε z hz).1,
      (Metric.closedBall_subset_closedBall hhalf).trans (hpt p hp ε hε z hz).2⟩
  · -- Theorem 3.1 bounded input family
    intro hBdd
    obtain ⟨δ', ρ', δContour, Up, Um, aNP, aSP, aNM, aSM,
      hδ', hρ', hδC, hrBddC, hUpFam, hUmFam, haNP, haSP, haNM, haSM, hAll⟩ := hBddOut hBdd
    exact ⟨δ', ρ', δContour, Up, Um, aNP, aSP, aNM, aSM,
      hδ', hρ', hδC, hrBddLe.trans hrBddC, hUpFam, hUmFam, haNP, haSP, haNM, haSM, hAll⟩
  · -- Simultaneous order-d derivative bounds (a.label + diagram + Prop 6.1)
    intro d K Kc hK hKc
    obtain ⟨CdDiag, hCdDiag0, hCdDiag⟩ := hDiagDeriv Tc hTc1 hTcTin d K Kc hK hKc
    have hP61Each : ∀ m : Fin (d + 1), ∃ Cm : ℝ, 0 ≤ Cm ∧
        ∀ q ∈ a.retained ×ˢ Metric.closedBall (0 : ℂ) Tb,
          (∀ x ∈ Metric.ball (0 : Point) (W.radius / 2), ∀ i j : Index,
            ‖iteratedFDeriv ℂ m.val (fun v : (GenerationParam k × ℂ) × Point =>
              W.metric v.1.1 v.1.2 v.2 i j) (q, x)‖ ≤ Cm ∧
            ‖iteratedFDeriv ℂ m.val (fun v : (GenerationParam k × ℂ) × Point =>
              (W.metric v.1.1 v.1.2 v.2)⁻¹ i j) (q, x)‖ ≤ Cm ∧
            ‖iteratedFDeriv ℂ m.val (fun v : (GenerationParam k × ℂ) × Point =>
              W.frame v.1.1 v.1.2 v.2 i j) (q, x)‖ ≤ Cm ∧
            ‖iteratedFDeriv ℂ m.val (fun v : (GenerationParam k × ℂ) × Point =>
              (W.frame v.1.1 v.1.2 v.2)⁻¹ i j) (q, x)‖ ≤ Cm) ∧
          (∀ u ∈ flowDom (W.chartRadius / 2) (W.velocityBound / 2) (W.timeRadius / 2),
            ‖iteratedFDeriv ℂ m.val (fun v : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
              W.geodesic v.1.1 v.1.2 v.2.1 v.2.2.1 v.2.2.2) (q, u)‖ ≤ Cm ∧
            ∀ l n : Fin 6,
              ‖iteratedFDeriv ℂ m.val (fun v : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
                W.parallelTractor v.1.1 v.1.2 v.2.1 v.2.2.1 v.2.2.2 l n) (q, u)‖ ≤ Cm ∧
              ‖iteratedFDeriv ℂ m.val (fun v : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
                (W.parallelTractor v.1.1 v.1.2 v.2.1 v.2.2.1 v.2.2.2)⁻¹ l n) (q, u)‖ ≤ Cm) := by
      intro m
      obtain ⟨Cm, hCm0, _h4a, h4b⟩ := hP61Deriv m.val
      refine ⟨Cm, hCm0, fun q hq => ?_⟩
      obtain ⟨_, _, _, _, _, hMet, hGeo⟩ := h4b q hq
      exact ⟨hMet, hGeo⟩
    choose Cm _hCm0 hCm using hP61Each
    obtain ⟨MP61, _hMP610, hMP61⟩ := exists_max_fin_cd Cm
    let Cd : ℝ := max CdDiag MP61
    have hCd0 : 0 ≤ Cd := le_max_of_le_left hCdDiag0
    have hhalfW : rCommon / 2 ≤ W.radius / 2 := by linarith
    refine ⟨Cd, hCd0, fun m hm => ?_⟩
    obtain ⟨hDLab, hDRest⟩ := hCdDiag m hm
    refine ⟨fun p hp => (hDLab p hp).trans (le_max_left _ _), fun p hp ε hε => ?_⟩
    obtain ⟨hDE, hDU, hDC⟩ := hDRest p hp ε hε
    have hεTb : ε ∈ Metric.closedBall (0 : ℂ) Tb := Metric.closedBall_subset_closedBall hTcTb.le hε
    obtain ⟨hWMet, hWGeo⟩ := hCm ⟨m, Nat.lt_succ_of_le hm⟩ (p, ε) ⟨hp, hεTb⟩
    have hCmLe : Cm ⟨m, Nat.lt_succ_of_le hm⟩ ≤ Cd :=
      (hMP61 ⟨m, Nat.lt_succ_of_le hm⟩).trans (le_max_right _ _)
    refine ⟨fun e => ⟨fun z hz => (hDE e).1 z hz |>.trans (le_max_left _ _),
        fun w hw => (hDE e).2 w hw |>.trans (le_max_left _ _)⟩,
      fun u z hz => ⟨(hDU u z hz).1.trans (le_max_left _ _),
        (hDU u z hz).2.trans (le_max_left _ _)⟩,
      fun c z hz => (hDC c z hz).trans (le_max_left _ _),
      fun x hx i j => ?_, fun u hu => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hWMet x (Metric.ball_subset_ball hhalfW hx) i j
      exact ⟨h1.trans hCmLe, h2.trans hCmLe, h3.trans hCmLe, h4.trans hCmLe⟩
    · obtain ⟨h1, h2⟩ := hWGeo u hu
      exact ⟨h1.trans hCmLe, fun l n => ⟨(h2 l n).1.trans hCmLe, (h2 l n).2.trans hCmLe⟩⟩
  · -- 1D JetAlgebra d compatibility (including a.label)
    intro d γp γε hγp hγε hγp0 hγε0
    obtain ⟨hJU, hJE, hJC, hJLab⟩ := hDiagJet d γp γε hγp hγε hγp0 hγε0
    refine ⟨fun u z hz hz0 => ?_, hJE, hJC, hJLab⟩
    obtain ⟨hmul, hres⟩ := hJU u z hz hz0
    exact ⟨hmul, huMinLe.trans hres⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
