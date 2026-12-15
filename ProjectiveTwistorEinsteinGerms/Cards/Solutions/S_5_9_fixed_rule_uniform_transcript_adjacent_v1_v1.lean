module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_fixed_rule_uniform_transcript_adjacent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_fixed_rule_s1_step_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_fixed_rule_s5_s6_step_adjacent_stage_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_actual_defect_to_schouten_class_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_family_base_and_pt_step_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_family_holo_tools_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_family_moser_graph_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_family_repair_op_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_family_s4_step_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_base_stage_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus

/-!
# Proof of Block I-A Card A8 (`S_5_9_family_uniform_transcript_v1_v1`)

Assembles the full family-uniform V2 strict §5 execution transcript (`HasFamilyUniformSec5TranscriptV2`)
and fixed `N`-independent precompact open neighborhood `U ⊇ a.retained` with stage-wise
`IsFamilyUniformStageData`, strictly without Cartan witness `W` or nonlinear Einstein solvers.
Combines Cards A1, A2, A3, A4, A6, A7, and A8a inside the global family-step induction
`T_5_ft14_base_stage_v1.2.2.2.1` (`sec5_transcript_exists_of_family_steps_out`).
-/

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

private class P59A8Hyp (P : Prop) : Prop where
  out : P

private abbrev hBasePt [h : P59A8Hyp T_5_9_family_base_and_pt_step_v1] :
    T_5_9_family_base_and_pt_step_v1 := h.out
private abbrev hHolo [h : P59A8Hyp T_5_9_family_holo_tools_v1] :
    T_5_9_family_holo_tools_v1 := h.out
private abbrev hMoser [h : P59A8Hyp T_5_9_family_moser_graph_v1] :
    T_5_9_family_moser_graph_v1 := h.out
private abbrev hRepOp [h : P59A8Hyp T_5_9_family_repair_op_v1] :
    T_5_9_family_repair_op_v1 := h.out
private abbrev hS1 [h : P59A8Hyp T_5_9_fixed_rule_s1_step_v1] :
    T_5_9_fixed_rule_s1_step_v1 := h.out
private abbrev hS4 [h : P59A8Hyp T_5_9_family_s4_step_v1] :
    T_5_9_family_s4_step_v1 := h.out
private abbrev hS56 [h : P59A8Hyp T_5_9_fixed_rule_s5_s6_step_adjacent_stage_v1] :
    T_5_9_fixed_rule_s5_s6_step_adjacent_stage_v1 := h.out
private abbrev hT55 [h : P59A8Hyp T_5_5_actual_defect_to_schouten_class_v1] :
    T_5_5_actual_defect_to_schouten_class_v1 := h.out
private abbrev hBase [h : P59A8Hyp T_5_ft14_base_stage_v1] :
    T_5_ft14_base_stage_v1 := h.out
private abbrev hIdCalc [h : P59A8Hyp T_5_ideal_calculus] :
    T_5_ideal_calculus := h.out

/-! ## Section 1: Monotonicity and stage-shrinking helpers -/

private theorem p59_u8_tube_mono {δ₁ δ₂ r₁ r₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hr : r₁ ≤ r₂) :
    k5Tube δ₁ r₁ ⊆ k5Tube δ₂ r₂ := fun _ hz =>
  ⟨hz.1.trans_le hδ, hz.2.1.trans_le hδ, hz.2.2.1.trans_le hδ,
    hz.2.2.2.1.trans_le hr, hz.2.2.2.2.trans_le hr⟩

private theorem p59_u8_ov_mono {δ₁ δ₂ r₁ r₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hr : r₁ ≤ r₂)
    (i j : K5Chart) :
    supplementTubeOverlap δ₁ r₁ i j ⊆ supplementTubeOverlap δ₂ r₂ i j := fun _ hz =>
  ⟨p59_u8_tube_mono hδ hr hz.1, hz.2.1, p59_u8_tube_mono hδ hr hz.2.2⟩

private theorem p59_u8_cubicGauge_mono [P59A8Hyp T_5_ideal_calculus]
    {U V : Set P9Pt} (hU : IsOpen U) (hV : IsOpen V) (hsub : V ⊆ U)
    {f : P9Pt → ℂ} (hf : f ∈ k5CubicGauge U) :
    f ∈ k5CubicGauge V :=
  (hIdCalc 5 k5NormalIdx U hU).2.2.2.2.2.2.2.2.2.2.1 3 f V hV hsub hf

private theorem p59_u8_stage_shrink_V {k N : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {V W : Set (GenerationParam k)} {δ R rPt rDir η : ℝ}
    {S : GenerationParam k → GenerationStage N × SourceStageReadout}
    (hS : IsFamilyUniformStageData P a V δ R rPt rDir η S)
    (hW : IsOpen W) (hWV : W ⊆ V) :
    IsFamilyUniformStageData P a W δ R rPt rDir η S := by
  rcases hS with ⟨_, hVb, hδ, hR1, hR3, hrPt, hrDir, hη, hInv, hRad, hTube, hPos,
    hDen1, hGrFlat, hGr4, hLogD, hPtD, hGrD, hDenD, hRawA, hDenA⟩
  exact ⟨hW, hWV.trans hVb, hδ, hR1, hR3, hrPt, hrDir, hη,
    fun p hp => hInv p (hWV hp), fun p hp => hRad p (hWV hp), fun p hp => hTube p (hWV hp),
    fun h1 p hp => hPos h1 p (hWV hp), fun p hp => hDen1 p (hWV hp),
    fun p hp => hGrFlat p (hWV hp), fun p hp => hGr4 p (hWV hp),
    fun i j m hm => (hLogD i j m hm).mono (Set.prod_mono hWV Subset.rfl),
    fun i j q l hl => (hPtD i j q l hl).mono (Set.prod_mono hWV Subset.rfl),
    fun i l hl => (hGrD i l hl).mono (Set.prod_mono hWV Subset.rfl),
    fun l hl => (hDenD l hl).mono (Set.prod_mono hWV Subset.rfl),
    fun a₁ b₁ => (hRawA a₁ b₁).mono (Set.prod_mono hWV Subset.rfl),
    hDenA.mono (Set.prod_mono hWV Subset.rfl)⟩

private theorem p59_u8_stage_shrink_rPt {k N : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {V : Set (GenerationParam k)} {δ R rPt rPt' rDir η : ℝ}
    {S : GenerationParam k → GenerationStage N × SourceStageReadout}
    (hS : IsFamilyUniformStageData P a V δ R rPt rDir η S)
    (hrPt' : 0 < rPt') (hle : rPt' ≤ rPt) :
    IsFamilyUniformStageData P a V δ R rPt' rDir η S := by
  rcases hS with ⟨hV, hVb, hδ, hR1, hR3, _, hrDir, hη, hInv, hRad, hTube, hPos,
    hDen1, hGrFlat, hGr4, hLogD, hPtD, hGrD, hDenD, hRawA, hDenA⟩
  have hsub : ball (0 : MPt) rPt' ⊆ ball (0 : MPt) rPt := ball_subset_ball hle
  exact ⟨hV, hVb, hδ, hR1, hR3, hrPt', hrDir, hη, hInv,
    fun p hp => ⟨hle.trans (hRad p hp).1, (hRad p hp).2⟩, hTube, hPos,
    fun p hp x hx => hDen1 p hp x (hsub hx),
    fun p hp x hx => hGrFlat p hp x (hsub hx),
    fun p hp x hx => hGr4 p hp x (hsub hx),
    hLogD, hPtD,
    fun i l hl => (hGrD i l hl).mono (Set.prod_mono Subset.rfl (Set.prod_mono hsub Subset.rfl)),
    fun l hl => (hDenD l hl).mono (Set.prod_mono Subset.rfl hsub),
    fun a₁ b₁ => (hRawA a₁ b₁).mono (Set.prod_mono Subset.rfl (Set.prod_mono Subset.rfl hsub)),
    hDenA.mono (Set.prod_mono Subset.rfl (Set.prod_mono Subset.rfl hsub))⟩

private theorem p59_u8_stage_congr {k N : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {V : Set (GenerationParam k)} {δ R rPt rDir η : ℝ}
    {S₁ S₂ : GenerationParam k → GenerationStage N × SourceStageReadout}
    (hS : IsFamilyUniformStageData P a V δ R rPt rDir η S₁)
    (heq : ∀ p ∈ V, S₁ p = S₂ p) :
    IsFamilyUniformStageData P a V δ R rPt rDir η S₂ := by
  rcases hS with ⟨hV, hVb, hδ, hR1, hR3, hrPt, hrDir, hη, hInv, hRad, hTube, hPos,
    hDen1, hGrFlat, hGr4, hLogD, hPtD, hGrD, hDenD, hRawA, hDenA⟩
  refine ⟨hV, hVb, hδ, hR1, hR3, hrPt, hrDir, hη,
    fun p hp => heq p hp ▸ hInv p hp, fun p hp => heq p hp ▸ hRad p hp,
    fun p hp => heq p hp ▸ hTube p hp, fun h1 p hp => heq p hp ▸ hPos h1 p hp,
    fun p hp => heq p hp ▸ hDen1 p hp, fun p hp => heq p hp ▸ hGrFlat p hp,
    fun p hp => heq p hp ▸ hGr4 p hp,
    fun i j m hm => (hLogD i j m hm).congr fun v hv => by rw [heq v.1 hv.1],
    fun i j q l hl => (hPtD i j q l hl).congr fun v hv => by rw [heq v.1 hv.1],
    fun i l hl => (hGrD i l hl).congr fun v hv => by rw [heq v.1 hv.1],
    fun l hl => (hDenD l hl).congr fun v hv => by rw [heq v.1 hv.1],
    fun a₁ b₁ => ?_, ?_⟩
  · intro v hv
    refine (hRawA a₁ b₁ v hv).congr ?_
    filter_upwards [(hV.prod (isOpen_ball.prod isOpen_ball)).mem_nhds hv] with u hu
    rw [heq u.1 hu.1]
  · intro v hv
    refine (hDenA v hv).congr ?_
    filter_upwards [(hV.prod (isOpen_ball.prod isOpen_ball)).mem_nhds hv] with u hu
    rw [heq u.1 hu.1]

private theorem p59_u8_graph_shrink_V {k N : ℕ} {P : GenerationPresentation}
    {V W : Set (GenerationParam k)} {δ r rPt rDir ρ₀ : ℝ}
    {S : GenerationParam k → GenerationStage (N + 1)}
    (hG : IsFamilyUniformGraphData P V δ r rPt rDir ρ₀ S) (hWV : W ⊆ V) :
    IsFamilyUniformGraphData P W δ r rPt rDir ρ₀ S := by
  rcases hG with ⟨⟨hδ, hr, hDom, hFin, hPt, hCG, hRes, hLogD, hPtD⟩,
    hrPt, hrDir, hρ₀, hHyp, hGr4, hGrD⟩
  exact ⟨⟨hδ, hr, fun p hp => hDom p (hWV hp), fun p hp => hFin p (hWV hp),
      fun p hp => hPt p (hWV hp), fun p hp => hCG p (hWV hp), fun p hp => hRes p (hWV hp),
      fun i j m hm => (hLogD i j m hm).mono (Set.prod_mono hWV Subset.rfl),
      fun i j q l hl => (hPtD i j q l hl).mono (Set.prod_mono hWV Subset.rfl)⟩,
    hrPt, hrDir, hρ₀, fun p hp => hHyp p (hWV hp), fun p hp => hGr4 p (hWV hp),
    fun i l hl => (hGrD i l hl).mono (Set.prod_mono hWV Subset.rfl)⟩

private theorem p59_u8_stepRepair_shrink_trial [P59A8Hyp T_5_ideal_calculus]
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {p : GenerationParam k} {N : ℕ}
    {previous : GenerationStage N} {zeroLift trial0 : GenerationStage (N + 1)}
    {D_trial : K5Chart → K5Chart → K5Chart → P9Pt → ℂ}
    {chart' : K5Chart → Set P9Pt} {overlap' : K5Chart → K5Chart → Set P9Pt}
    {g' : K5Chart → MPt → K5Dir → JetAlgebra (N + 1)}
    (h1 : Sec5StepRepair P a p previous
      ⟨{ trial0 with trialDefect := D_trial }, sec5JunkReadout, zeroLift, trial0,
        sec5JunkReadout, sec5JunkStage (N + 1), sec5JunkReadout⟩)
    (hfin' : IsFiniteContactStage { trial0 with chart := chart', overlap := overlap', graph := g' })
    (hch_sub : ∀ i, chart' i ⊆ trial0.chart i)
    (hov_sub : ∀ i j, overlap' i j ⊆ trial0.overlap i j) :
    let trial' : GenerationStage (N + 1) :=
      { trial0 with chart := chart', overlap := overlap', graph := g' }
    Sec5StepRepair P a p previous
      ⟨{ trial' with trialDefect := D_trial }, sec5JunkReadout, zeroLift, trial',
        sec5JunkReadout, sec5JunkStage (N + 1), sec5JunkReadout⟩ := by
  intro trial'
  obtain ⟨hunrep, hfin0, -, hrep_cg, hrep_coc, hlog_t, hpt_t, -, hov_p, hch_p, hN0⟩ := h1
  obtain ⟨hu_sub, hu_log, hu_N0, hu_ind, hu_inv, hu_def⟩ := hunrep
  refine ⟨⟨fun i j => (hov_sub i j).trans (hu_sub i j),
    fun i j hij z hz => hu_log i j hij z (hov_sub j i hz),
    fun h0 => ⟨fun z hz => (hu_N0 h0).1 z (hov_sub _ _ hz),
      fun z hz => (hu_N0 h0).2 z (hov_sub _ _ hz)⟩,
    fun i j hij z hz q => hu_ind i j hij z (hov_sub i j hz) q,
    fun i j z hz q => hu_inv i j z (hov_sub i j hz) q,
    fun i j l x hx1 hx2 hx3 => hu_def i j l x (hov_sub i j hx1) (hov_sub i l hx2) (hov_sub j l hx3)⟩,
    hfin', fun _ _ => Subset.rfl,
    fun i j => p59_u8_cubicGauge_mono (hfin0.2.1 j i).1 (hfin'.2.1 j i).1 (hov_sub j i) (hrep_cg i j),
    fun i j l z hz1 hz2 hw => hrep_coc i j l z (hov_sub i j hz1) (hov_sub i l hz2) (hov_sub j l hw),
    fun i j hij z hz => hlog_t i j hij z (hov_sub j i hz),
    fun i j hij z hz q => hpt_t i j hij z (hov_sub i j hz) q,
    fun _ => Subset.rfl,
    fun i j => (hov_sub i j).trans (hov_p i j),
    fun i => (hch_sub i).trans (hch_p i),
    fun h0 i j hij =>
      p59_u8_cubicGauge_mono (hfin0.2.1 j i).1 (hfin'.2.1 j i).1 (hov_sub j i) (hN0 h0 i j hij)⟩

private theorem p59_u8_stepRepair_shrink_next [P59A8Hyp T_5_ideal_calculus]
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {p : GenerationParam k} {N : ℕ}
    {previous : GenerationStage N} {O O' : Sec5StepOutput N}
    (h1 : Sec5StepRepair P a p previous O)
    (hzero : O'.zeroLift = O.zeroLift)
    (htrial : O'.trial = O.trial)
    (hdef : O'.next.trialDefect = O.next.trialDefect)
    (hopen_prev : ∀ i j, IsOpen (O.next.overlap i j))
    (hopen_new : ∀ i j, IsOpen (O'.next.overlap i j))
    (hch_sub : ∀ i, O'.next.chart i ⊆ O.next.chart i)
    (hov_sub : ∀ i j, O'.next.overlap i j ⊆ O.next.overlap i j) :
    Sec5StepRepair P a p previous O' := by
  obtain ⟨hunrep, hfin_t, hov_t, hrep_cg, hrep_coc, hlog_t, hpt_t, hch_t, hov_p, hch_p, hN0⟩ := h1
  obtain ⟨hu_sub, hu_log, hu_N0, hu_ind, hu_inv, hu_def⟩ := hunrep
  refine ⟨⟨fun i j => (hov_sub i j).trans (hzero ▸ hu_sub i j),
    fun i j hij z hz => hzero ▸ hu_log i j hij z (hov_sub j i hz),
    fun h0 => ⟨fun z hz => hzero ▸ (hu_N0 h0).1 z (hov_sub _ _ hz),
      fun z hz => hzero ▸ (hu_N0 h0).2 z (hov_sub _ _ hz)⟩,
    fun i j hij z hz q => hzero ▸ hu_ind i j hij z (hov_sub i j hz) q,
    fun i j z hz q => hzero ▸ hu_inv i j z (hov_sub i j hz) q,
    fun i j l x hx1 hx2 hx3 => by
      rw [hdef, hzero]
      exact hu_def i j l x (hov_sub i j hx1) (hov_sub i l hx2) (hov_sub j l hx3)⟩,
    htrial ▸ hfin_t,
    fun i j => (hov_sub i j).trans (htrial ▸ hov_t i j),
    fun i j => by
      rw [hdef]
      exact p59_u8_cubicGauge_mono (hopen_prev j i) (hopen_new j i) (hov_sub j i) (hrep_cg i j),
    fun i j l z hz1 hz2 hw => by
      rw [hdef]
      exact hrep_coc i j l z (hov_sub i j hz1) (hov_sub i l hz2) (hov_sub j l hw),
    fun i j hij z hz => by
      rw [htrial, hzero, hdef]
      exact hlog_t i j hij z (hov_sub j i hz),
    fun i j hij z hz q => by
      rw [htrial] at hz ⊢
      exact hpt_t i j hij z hz q,
    fun i => (hch_sub i).trans (htrial ▸ hch_t i),
    fun i j => (hov_sub i j).trans (hov_p i j),
    fun i => (hch_sub i).trans (hch_p i),
    fun h0 i j hij => by
      rw [hzero]
      exact p59_u8_cubicGauge_mono (hopen_prev j i) (hopen_new j i) (hov_sub j i)
        (hN0 h0 i j hij)⟩

private theorem p59_u8_correctedAtlas_shrink_next [P59A8Hyp T_5_ideal_calculus]
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {p : GenerationParam k} {N : ℕ}
    {previous : GenerationStage N} {zeroLift trial next0 : GenerationStage (N + 1)}
    {T : SourceStageReadout}
    {chart' : K5Chart → Set P9Pt} {overlap' : K5Chart → K5Chart → Set P9Pt}
    {g' : K5Chart → MPt → K5Dir → JetAlgebra (N + 1)}
    (h4 : Sec5StepCorrectedAtlas P a p previous
      ⟨next0, sec5JunkReadout, zeroLift, trial, T, sec5JunkStage (N + 1), sec5JunkReadout⟩)
    (hfin' : IsFiniteContactStage { next0 with chart := chart', overlap := overlap', graph := g' })
    (hov_sub : ∀ i j, overlap' i j ⊆ next0.overlap i j) :
    let next' : GenerationStage (N + 1) :=
      { next0 with chart := chart', overlap := overlap', graph := g' }
    Sec5StepCorrectedAtlas P a p previous
      ⟨next', sec5JunkReadout, zeroLift, trial, T, sec5JunkStage (N + 1), sec5JunkReadout⟩ := by
  intro next'
  obtain ⟨hsum, hlow, hfin0, hpt, hcg, hseed⟩ := h4
  refine ⟨fun i j hij z hz => hsum i j hij z (hov_sub j i hz),
    fun i j hij z hz n hn => hlow i j hij z (hov_sub j i hz) n hn,
    hfin',
    fun i j hij z hz q => hpt i j hij z (hov_sub i j hz) q,
    fun i j n => p59_u8_cubicGauge_mono (hfin0.2.1 j i).1 (hfin'.2.1 j i).1 (hov_sub j i) (hcg i j n),
    fun h0 => ⟨fun z hz => (hseed h0).1 z (hov_sub _ _ hz),
      fun z hz => (hseed h0).2 z (hov_sub _ _ hz)⟩⟩

/-! ## Section 2: Uniform-on-`V₅` induction step wiring A3 → A4 → A6 → A4 → A7 -/

/-- Non-circular Theorem 5.5 connection stated directly on a single step output `O`. -/
private def P59NonCircularStepAt {k N : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (p : GenerationParam k) (O : Sec5StepOutput N) : Prop :=
  ∃ (r_pt r_dir ρ₀ R : ℝ) (d_trial : ℂ → MPt → ℂ),
    HasSec5StageTrialTheorem55Hyp P O.trial O.trialReadout r_pt r_dir ρ₀ R d_trial ∧
    HasNonCircularTrialOpticalClass R O.trial O.trialReadout ∧
    (∀ n : ℕ,
      let m := n + 2
      let r_m := trialActualDefectCochain N (strictTrialRebundle O.trial O.trialReadout) m
      ∃ hr : WKernelZ1 R m r_m,
        ∀ E_iso : WWeightedH1 R m ≃ₗ[ℂ] D5Q m,
          (∀ (r : wKernelCocycles R m) (A : d5SymTF n) (u : WChart0),
            WConnects R m r A.1 u → E_iso (Submodule.Quotient.mk r) = Submodule.Quotient.mk A) →
          E_iso (Submodule.Quotient.mk (⟨r_m, hr⟩ : wKernelCocycles R m)) = O.next.opticalClass m ∧
          d5SymbolD m (E_iso (Submodule.Quotient.mk (⟨r_m, hr⟩ : wKernelCocycles R m))) = 0) ∧
    ∀ (E_iso : ∀ n : ℕ, WWeightedH1 R (n + 2) ≃ₗ[ℂ] D5Q (n + 2)),
      (∀ (n : ℕ) (r : wKernelCocycles R (n + 2)) (A : d5SymTF n) (u : WChart0),
        WConnects R (n + 2) r A.1 u → E_iso n (Submodule.Quotient.mk r) = Submodule.Quotient.mk A) →
      ∀ (hr : ∀ n : ℕ, WKernelZ1 R (n + 2)
          (trialActualDefectCochain N (strictTrialRebundle O.trial O.trialReadout) (n + 2))),
        ∀ i j, P.independent i j → ∀ z ∈ O.next.overlap j i,
          HasSum
            (fun n : ℕ =>
              let r_m := trialActualDefectCochain N (strictTrialRebundle O.trial O.trialReadout) (n + 2)
              let cls_nc : D5Q (n + 2) :=
                E_iso n (Submodule.Quotient.mk (⟨r_m, hr n⟩ : wKernelCocycles R (n + 2)))
              P.liftCorrection (n + 2)
                (-d5L (n + 2) cls_nc + d5Iota (n + 2)
                  ((if N = 0 then
                    (generationPlus (a.input p) (n + 2 - 2),
                     generationMinus (a.input p) (n + 2 - 2))
                    else 0) - O.next.trialRecord (n + 2))) i j z)
            (O.next.logCoeff i j (N + 1) z - O.trial.logCoeff i j (N + 1) z)

private theorem p59_u8_mk_nonCircular_step [P59A8Hyp T_5_5_actual_defect_to_schouten_class_v1]
    {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {p : GenerationParam k}
    {C_prev : GenerationStage N} {O : Sec5StepOutput N}
    {r_pt r_dir ρ₀ R : ℝ} {d_trial : ℂ → MPt → ℂ}
    (hStep : IsSec5Step P a p C_prev O)
    (hHyp : HasSec5StageTrialTheorem55Hyp P O.trial O.trialReadout r_pt r_dir ρ₀ R d_trial)
    (hOpt : ∀ m, O.next.opticalClass m = Submodule.Quotient.mk (ft3TrialSchoutenOf N O.trialReadout.lift.rawMetric m)) :
    P59NonCircularStepAt P a p O := by
  obtain ⟨hP, hGr, hCG, hDen, hDen0, hCan, hSch0, hR1, hTube⟩ := hHyp
  obtain ⟨hNC, _⟩ := hT55.1 O.trial d_trial O.trialReadout hP hGr hCG hDen hDen0 hCan hSch0 hR1 hTube
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hHasSum, _⟩ := hStep.2.1
  refine ⟨r_pt, r_dir, ρ₀, R, d_trial,
    ⟨hP, hGr, hCG, hDen, hDen0, hCan, hSch0, hR1, hTube⟩, hNC, ?_, ?_⟩
  · intro n
    obtain ⟨hr, hE⟩ := hNC.2.2 n
    refine ⟨hr, fun E_iso hConn => ?_⟩
    obtain ⟨hEq, hSym⟩ := hE E_iso hConn
    exact ⟨hEq.trans (hOpt (n + 2)).symm, hSym⟩
  · intro E_iso hConn hr i j hij z hz
    refine (hHasSum i j hij z hz).congr_fun fun n => ?_
    obtain ⟨hr0, hE⟩ := hNC.2.2 n
    have hEq := (hE (E_iso n) (hConn n)).1
    change P.liftCorrection (n + 2)
        (-d5L (n + 2) (E_iso n (Submodule.Quotient.mk
          (⟨trialActualDefectCochain N (strictTrialRebundle O.trial O.trialReadout) (n + 2), hr0⟩ :
            wKernelCocycles R (n + 2)))) +
          d5Iota (n + 2)
            ((if N = 0 then
              (generationPlus (a.input p) (n + 2 - 2),
               generationMinus (a.input p) (n + 2 - 2))
              else 0) - O.next.trialRecord (n + 2))) i j z =
      P.liftCorrection (n + 2)
        (-d5L (n + 2) (O.next.opticalClass (n + 2)) +
          d5Iota (n + 2)
            ((if N = 0 then
              (generationPlus (a.input p) (n + 2 - 2),
               generationMinus (a.input p) (n + 2 - 2))
              else 0) - O.next.trialRecord (n + 2))) i j z
    rw [hEq, ← hOpt (n + 2)]

private theorem p59_u8_uniform_step
    [P59A8Hyp T_5_9_family_holo_tools_v1]
    [P59A8Hyp T_5_9_family_moser_graph_v1]
    [P59A8Hyp T_5_9_fixed_rule_s1_step_v1]
    [P59A8Hyp T_5_9_family_s4_step_v1]
    [P59A8Hyp T_5_9_fixed_rule_s5_s6_step_adjacent_stage_v1]
    [P59A8Hyp T_5_5_actual_defect_to_schouten_class_v1]
    [P59A8Hyp T_5_ideal_calculus]
    {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {U V : Set (GenerationParam k)} {δ R rPt rDir η : ℝ}
    {S : GenerationParam k → GenerationStage N × SourceStageReadout}
    (hP : IsP59RepairPresentation P) (hIn : IsGenerationInput a)
    (hUc : IsCompact (closure U)) (hUV : closure U ⊆ V)
    (hS : IsFamilyUniformStageData P a V δ R rPt rDir η S) :
    ∃ (V₅ : Set (GenerationParam k)) (δ_n r_n rPt_out r_dir_n η_out : ℝ)
      (O_unif : GenerationParam k → Sec5StepOutput N),
      IsOpen V₅ ∧ closure U ⊆ V₅ ∧ V₅ ⊆ a.base ∧
      IsFamilyUniformStageData P a V₅ δ_n r_n rPt_out r_dir_n η_out
        (fun p => ((O_unif p).next, (O_unif p).nextReadout)) ∧
      ∀ p ∈ V₅,
        IsSec5Step P a p (S p).1 (O_unif p) ∧
        IsAnalyticSourceReadout (O_unif p).trial (O_unif p).trialReadout ∧
        IsAnalyticSourceReadout (O_unif p).beforeConstant (O_unif p).beforeConstantReadout ∧
        IsStrictSourceContactMultiplierV2 (O_unif p).beforeConstant (O_unif p).beforeConstantReadout ∧
        (∀ i, (O_unif p).beforeConstant.chart i = (O_unif p).next.chart i) ∧
        (∀ i j, (O_unif p).beforeConstant.overlap i j = (O_unif p).next.overlap i j) ∧
        (N = 0 → ∀ i j, P.independent i j → ∀ z ∈ (O_unif p).next.overlap j i,
          (O_unif p).zeroLift.logCoeff i j 1 z = p59FirstLiftLog (a.input p) i j z) ∧
        (∀ x ∈ Metric.ball (0 : MPt) (O_unif p).trialReadout.pointRadius,
          (∀ i (q : K5Dir), ‖q‖ < (O_unif p).trialReadout.directionRadius →
            residue (N + 1) ((O_unif p).trial.graph i x q) = ft2FlatScalar i x q) ∧
          ∀ a₁ b₁ : Bool,
            (O_unif p).trial.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
              algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) ∧
        (∀ i j,
          (∀ q : Fin 5, JetHolomorphicOn (N + 1) (fun z => (O_unif p).zeroLift.point i j z q)
            ((O_unif p).next.overlap i j)) ∧
          ∀ z ∈ (O_unif p).next.overlap i j,
            (fun q => residue (N + 1) ((O_unif p).zeroLift.point i j z q)) = k5Transition i j z) ∧
        P59NonCircularStepAt P a p (O_unif p) ∧
        (∀ x ∈ Metric.ball (0 : MPt) (O_unif p).nextReadout.pointRadius, ∀ i : K5Chart,
          ∀ q ∈ Metric.ball (0 : K5Dir) (O_unif p).nextReadout.directionRadius,
            restriction N ((O_unif p).next.graph i x q) = (S p).1.graph i x q) ∧
        ∀ x : MPt, restriction N ((O_unif p).next.density x) = (S p).1.density x := by
  have hV_open : IsOpen V := hS.1
  obtain ⟨V₁, hV₁_o, hUV₁, hV₁V, hV₁_c⟩ := hHolo.1 hUc hV_open hUV
  obtain ⟨V₂, hV₂_o, hUV₂, hV₂V₁, hV₂_c⟩ := hHolo.1 hUc hV₁_o hUV₁
  obtain ⟨V₃, hV₃_o, hUV₃, hV₃V₂, hV₃_c⟩ := hHolo.1 hUc hV₂_o hUV₂
  obtain ⟨V₄, hV₄_o, hUV₄, hV₄V₃, hV₄_c⟩ := hHolo.1 hUc hV₃_o hUV₃
  obtain ⟨V₅, hV₅_o, hUV₅, hV₅V₄, hV₅_c⟩ := hHolo.1 hUc hV₄_o hUV₄
  have hV₁subV : V₁ ⊆ V := subset_closure.trans hV₁V
  have hV₂subV₁ : V₂ ⊆ V₁ := subset_closure.trans hV₂V₁
  have hV₃subV₂ : V₃ ⊆ V₂ := subset_closure.trans hV₃V₂
  have hV₄subV₃ : V₄ ⊆ V₃ := subset_closure.trans hV₄V₃
  have hV₅subV₄ : V₅ ⊆ V₄ := subset_closure.trans hV₅V₄
  have hSV₁ := p59_u8_stage_shrink_V hS hV₁_o hV₁subV
  have hSV₂ := p59_u8_stage_shrink_V hSV₁ hV₂_o hV₂subV₁
  have hSV₃ := p59_u8_stage_shrink_V hSV₂ hV₃_o hV₃subV₂
  have hSV₄ := p59_u8_stage_shrink_V hSV₃ hV₄_o hV₄subV₃
  -- Step A3: S-1 on V₁
  obtain ⟨δ_t0, r_t0, zeroLift, trial0, D_trial, _, hδ_t0_le, _, hr_t0_le, hr_t0_3,
    hTr0_c, hTr0_log, hTr0_N0, hTr0_zlHol, hTr0_rep⟩ := hS1 hP hIn hV₁_o hV₁_c hV₁V hS
  -- Step A4 (first): Moser graph on V₂
  obtain ⟨δ_t, r_t, g_trial, r_pt_t, r_dir_t, ρ₀_t, hδ_t, hδ_t_le0, hr_t1, hr_t_le0, hr_pt_t_le, _,
    hTr_g, hTr_restr⟩ :=
    hMoser hP hV₂_o hV₂_c hV₂V₁ hSV₁ hTr0_c hδ_t0_le hr_t0_le hTr0_log
  let trial : GenerationParam k → GenerationStage (N + 1) := fun p =>
    { trial0 p with
      chart := fun _ => k5Tube δ_t r_t
      overlap := supplementTubeOverlap δ_t r_t
      graph := g_trial p }
  have hTr_ch_sub : ∀ p ∈ V₂, ∀ i, (trial p).chart i ⊆ (trial0 p).chart i := fun p hp i => by
    show k5Tube δ_t r_t ⊆ (trial0 p).chart i
    rw [(hTr0_c.2.2.1 p (hV₂subV₁ hp)).1]
    exact p59_u8_tube_mono hδ_t_le0 hr_t_le0
  have hTr_ov_sub : ∀ p ∈ V₂, ∀ i j, (trial p).overlap i j ⊆ (trial0 p).overlap i j := fun p hp i j => by
    show supplementTubeOverlap δ_t r_t i j ⊆ (trial0 p).overlap i j
    rw [(hTr0_c.2.2.1 p (hV₂subV₁ hp)).2]
    exact p59_u8_ov_mono hδ_t_le0 hr_t_le0 i j
  have hTr_rep : ∀ p ∈ V₂, Sec5StepRepair P a p (S p).1
      ⟨{ trial p with trialDefect := D_trial p }, sec5JunkReadout,
        zeroLift p, trial p, sec5JunkReadout, sec5JunkStage (N + 1), sec5JunkReadout⟩ := fun p hp =>
    p59_u8_stepRepair_shrink_trial (hTr0_rep p (hV₂subV₁ hp)) (hTr_g.1.2.2.2.1 p hp)
      (hTr_ch_sub p hp) (hTr_ov_sub p hp)
  have hTr_log : ∀ p ∈ V₂, ∀ i j, P.independent i j → ∀ z ∈ (trial p).overlap j i, ∀ t ≤ N,
      (trial p).logCoeff i j t z = (S p).1.logCoeff i j t z := fun p hp i j hij z hz t ht =>
    hTr0_log p (hV₂subV₁ hp) i j hij z (hTr_ov_sub p hp j i hz) t ht
  have hTr_N0 : N = 0 → ∀ p ∈ V₂, D_trial p = 0 ∧
      (∀ z ∈ (trial p).overlap (false, false) (true, false),
        (trial p).logCoeff (true, false) (false, false) 1 z = generationInitialPlus (a.input p) z) ∧
      (∀ z ∈ (trial p).overlap (false, false) (false, true),
        (trial p).logCoeff (false, true) (false, false) 1 z = generationInitialMinus (a.input p) z) :=
    fun h0 p hp =>
      ⟨(hTr0_N0 h0 p (hV₂subV₁ hp)).1,
       fun z hz => (hTr0_N0 h0 p (hV₂subV₁ hp)).2.1 z (hTr_ov_sub p hp _ _ hz),
       fun z hz => (hTr0_N0 h0 p (hV₂subV₁ hp)).2.2.1 z (hTr_ov_sub p hp _ _ hz)⟩
  -- Step A6: S-4 optical contact correction on V₃
  obtain ⟨e, next0, T_read, H, _, he_le, hNext0_c, hNext0_log, hNext0_all⟩ :=
    hS4 hP hIn hV₃_o hV₃_c hV₃V₂ hSV₂ hTr_g (hδ_t_le0.trans hδ_t0_le) (hr_t_le0.trans hr_t0_le)
      (hr_t_le0.trans_lt hr_t0_3) hr_pt_t_le hTr_restr hTr_log hTr_rep hTr_N0
  -- Step A4 (second): Moser graph on V₄ (shrink rPt to r_pt_t so r_pt_n ≤ r_pt_t!)
  have hSV₃_pt := p59_u8_stage_shrink_rPt hSV₃ hTr_g.2.1 hr_pt_t_le
  obtain ⟨δ_n, r_n, g_next, r_pt_n, r_dir_n, ρ₀_n, hδ_n, hδ_n_le_e, hr_n1, hr_n_le, hr_pt_n_le, _,
    hNext_g, hNext_restr⟩ :=
    hMoser hP hV₄_o hV₄_c hV₄V₃ hSV₃_pt hNext0_c (he_le.trans (hδ_t_le0.trans hδ_t0_le))
      (hr_t_le0.trans hr_t0_le) hNext0_log
  let next_g : GenerationParam k → GenerationStage (N + 1) := fun p =>
    { next0 p with
      chart := fun _ => k5Tube δ_n r_n
      overlap := supplementTubeOverlap δ_n r_n
      graph := g_next p }
  have hNext_ch_sub : ∀ p ∈ V₄, ∀ i, (next_g p).chart i ⊆ (next0 p).chart i := fun p hp i => by
    show k5Tube δ_n r_n ⊆ (next0 p).chart i
    rw [(hNext0_c.2.2.1 p (hV₄subV₃ hp)).1]
    exact p59_u8_tube_mono hδ_n_le_e hr_n_le
  have hNext_ov_sub : ∀ p ∈ V₄, ∀ i j, (next_g p).overlap i j ⊆ (next0 p).overlap i j := fun p hp i j => by
    show supplementTubeOverlap δ_n r_n i j ⊆ (next0 p).overlap i j
    rw [(hNext0_c.2.2.1 p (hV₄subV₃ hp)).2]
    exact p59_u8_ov_mono hδ_n_le_e hr_n_le i j
  have hTr_g_V₄ := p59_u8_graph_shrink_V hTr_g (hV₄subV₃.trans hV₃subV₂)
  -- Step A7: S-5 & S-6 + V2 tractor on V₅
  obtain ⟨O_unif, rPt_out, η_out, _, _, _, hStage_out, hStep_out⟩ :=
    hS56 hP hIn hV₅_o hV₅_c hV₅V₄ hSV₄ hTr_g_V₄ hNext_g
      (hδ_n_le_e.trans he_le) (hδ_t_le0.trans hδ_t0_le) hr_n_le (hr_t_le0.trans hr_t0_le)
      (hr_t_le0.trans_lt hr_t0_3) hr_pt_n_le hr_pt_t_le
      (fun p hp => hTr_restr p (hV₃subV₂ (hV₄subV₃ hp)))
      hNext_restr
      (fun p hp => by
        obtain ⟨_, _, _, hStored, hTcan, hRep, hTread, hTcurv, hCAtl, hHcg, hHpt, hHsum⟩ :=
          hNext0_all p (hV₄subV₃ hp)
        refine ⟨hStored, hTcan,
          p59_u8_stepRepair_shrink_next hRep rfl rfl rfl
            (fun i j => ((hNext0_c.2.2.2.1 p (hV₄subV₃ hp)).2.1 i j).1)
            (fun i j => ((hNext_g.1.2.2.2.1 p hp).2.1 i j).1)
            (hNext_ch_sub p hp) (hNext_ov_sub p hp),
          hTread, hTcurv,
          p59_u8_correctedAtlas_shrink_next hCAtl (hNext_g.1.2.2.2.1 p hp) (hNext_ov_sub p hp),
          fun i j => p59_u8_cubicGauge_mono ((hNext0_c.2.2.2.1 p (hV₄subV₃ hp)).2.1 j i).1
            ((hNext_g.1.2.2.2.1 p hp).2.1 j i).1 (hNext_ov_sub p hp j i) (hHcg i j),
          fun i j z hz d => hHpt i j z (hNext_ov_sub p hp i j hz) d,
          fun i j w hw => hHsum i j w (hNext_ov_sub p hp j i hw)⟩)
  refine ⟨V₅, δ_n, r_n, rPt_out, r_dir_n, η_out, O_unif,
    hV₅_o, hUV₅, hStage_out.2.1, hStage_out, fun p hp => ?_⟩
  have hst := hStep_out p hp
  have hp4 : p ∈ V₄ := hV₅subV₄ hp
  have hp3 : p ∈ V₃ := hV₄subV₃ hp4
  have hp2 : p ∈ V₂ := hV₃subV₂ hp3
  have hp1 : p ∈ V₁ := hV₂subV₁ hp2
  have hNx_ov_sub : ∀ i j, (O_unif p).next.overlap i j ⊆ (trial0 p).overlap i j := fun i j z hz => by
    have h1 : (O_unif p).next.overlap = supplementTubeOverlap δ_n r_n :=
      (hStage_out.2.2.2.2.2.2.2.2.2.2.2.1 (Nat.succ_le_succ (Nat.zero_le N)) p hp).2
    rw [h1] at hz
    exact hTr_ov_sub p hp2 i j ((hNext0_all p hp3).2.1 i j (hNext_ov_sub p hp4 i j hz))
  have hTr_rad := (hNext0_all p hp3).2.2.2.2.1
  have hZL_eq : (O_unif p).zeroLift = zeroLift p := hst.2.2.2.2.2.2.1
  have hTrG_eq : (O_unif p).trial.graph = (trial p).graph := hst.2.2.2.2.2.2.2.1
  have hTrR_eq : (O_unif p).trialReadout = T_read p := hst.2.2.2.2.2.2.2.2.1
  have h55_hyp := hst.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hOpt_eq : ∀ m, (O_unif p).next.opticalClass m =
      Submodule.Quotient.mk (ft3TrialSchoutenOf N (O_unif p).trialReadout.lift.rawMetric m) := fun m => by
    rw [hst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hTrR_eq, hTr_rad.2.2.2.2.2.2.1]
    exact ((hNext0_all p hp3).2.2.2.1 m).2.1
  refine ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2.1,
    fun h0 i j hij z hz => by
      rw [hZL_eq]
      exact (hTr0_N0 h0 p hp1).2.2.2 i j hij z (hNx_ov_sub j i hz),
    fun x hx => ?_,
    fun i j => ?_,
    p59_u8_mk_nonCircular_step hst.1 h55_hyp hOpt_eq,
    hst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · rw [hTrR_eq, hTr_rad.1] at hx
    refine ⟨fun i q _ => ?_, fun a₁ b₁ => ?_⟩
    · rw [hTrG_eq]; exact (hTr_g.2.2.2.2.1 p hp2).2.2.2.2.2.2.2.1 i x hx q
    · rw [hTrG_eq]; exact hTr_g.2.2.2.2.2.1 p hp2 x hx a₁ b₁
  · rw [hZL_eq]
    exact ⟨fun q l => ((hTr0_zlHol p hp1 i j).1 q l).mono (hNx_ov_sub i j),
      fun z hz => (hTr0_zlHol p hp1 i j).2 z (hNx_ov_sub i j hz)⟩

/-! ## Section 3: Main Block I-A assembly -/

@[expose] public section

theorem S_5_9_fixed_rule_uniform_transcript_adjacent_v1_v1
    (h_s1 : T_5_9_fixed_rule_s1_step_v1)
    (h_s56 : T_5_9_fixed_rule_s5_s6_step_adjacent_stage_v1)
    (h_t55 : T_5_5_actual_defect_to_schouten_class_v1)
    (h_basept : T_5_9_family_base_and_pt_step_v1)
    (h_holo : T_5_9_family_holo_tools_v1)
    (h_moser : T_5_9_family_moser_graph_v1)
    (h_repop : T_5_9_family_repair_op_v1)
    (h_s4 : T_5_9_family_s4_step_v1)
    (h_base : T_5_ft14_base_stage_v1)
    (h_id : T_5_ideal_calculus) :
    T_5_9_fixed_rule_uniform_transcript_adjacent_v1 := by
  classical
  have : P59A8Hyp T_5_9_family_base_and_pt_step_v1 := ⟨h_basept⟩
  have : P59A8Hyp T_5_9_family_holo_tools_v1 := ⟨h_holo⟩
  have : P59A8Hyp T_5_9_family_moser_graph_v1 := ⟨h_moser⟩
  have : P59A8Hyp T_5_9_family_repair_op_v1 := ⟨h_repop⟩
  have : P59A8Hyp T_5_9_fixed_rule_s1_step_v1 := ⟨h_s1⟩
  have : P59A8Hyp T_5_9_family_s4_step_v1 := ⟨h_s4⟩
  have : P59A8Hyp T_5_9_fixed_rule_s5_s6_step_adjacent_stage_v1 := ⟨h_s56⟩
  have : P59A8Hyp T_5_5_actual_defect_to_schouten_class_v1 := ⟨h_t55⟩
  have : P59A8Hyp T_5_ft14_base_stage_v1 := ⟨h_base⟩
  have : P59A8Hyp T_5_ideal_calculus := ⟨h_id⟩
  obtain ⟨P, hP⟩ := hRepOp
  refine ⟨P, hP, fun {k} a hIn => ?_⟩
  obtain ⟨U, hU_o, hretU, hUbase, hUc⟩ := hHolo.1 hIn.2.1 hIn.1 hIn.2.2.2.1
  let J : (N : ℕ) → (GenerationParam k → GenerationStage N × SourceStageReadout) → Prop :=
    fun N S =>
      (∀ p ∈ a.base,
        IsFT14MoserStageInvariant P a p (S p).1 (S p).2 ∧
        IsStrictCorrectedSourceStageV2 (a.label p) (a.input p) (S p).1 (S p).2) ∧
      ∃ (V : Set (GenerationParam k)) (δ R rPt rDir η : ℝ),
        IsOpen V ∧ closure U ⊆ V ∧ V ⊆ a.base ∧
        IsFamilyUniformStageData P a V δ R rPt rDir η S
  let Q : (N : ℕ) → GenerationParam k → GenerationStage N → SourceStageReadout →
      Sec5StepOutput N → Prop :=
    fun N p previous _ O =>
      IsAnalyticSourceReadout O.trial O.trialReadout ∧
      IsAnalyticSourceReadout O.beforeConstant O.beforeConstantReadout ∧
      IsStrictSourceContactMultiplierV2 O.beforeConstant O.beforeConstantReadout ∧
      (∀ i, O.beforeConstant.chart i = O.next.chart i) ∧
      (∀ i j, O.beforeConstant.overlap i j = O.next.overlap i j) ∧
      (p ∈ U →
        (N = 0 → ∀ i j, P.independent i j → ∀ z ∈ O.next.overlap j i,
          O.zeroLift.logCoeff i j 1 z = p59FirstLiftLog (a.input p) i j z) ∧
        (∀ x ∈ Metric.ball (0 : MPt) O.trialReadout.pointRadius,
          (∀ i (q : K5Dir), ‖q‖ < O.trialReadout.directionRadius →
            residue (N + 1) (O.trial.graph i x q) = ft2FlatScalar i x q) ∧
          ∀ a₁ b₁ : Bool,
            O.trial.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
              algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) ∧
        (∀ i j,
          (∀ q : Fin 5, JetHolomorphicOn (N + 1) (fun z => O.zeroLift.point i j z q)
            (O.next.overlap i j)) ∧
          ∀ z ∈ O.next.overlap i j,
            (fun q => residue (N + 1) (O.zeroLift.point i j z q)) = k5Transition i j z) ∧
        P59NonCircularStepAt P a p O ∧
        (∀ x ∈ Metric.ball (0 : MPt) O.nextReadout.pointRadius, ∀ i : K5Chart,
          ∀ q ∈ Metric.ball (0 : K5Dir) O.nextReadout.directionRadius,
            restriction N (O.next.graph i x q) = previous.graph i x q) ∧
        ∀ x : MPt, restriction N (O.next.density x) = previous.density x)
  have hBaseInd : ∃ S : GenerationParam k → GenerationStage 0 × SourceStageReadout,
      (∀ p ∈ a.base, IsSec5BaseStage P a p (S p).1 (S p).2) ∧ J 0 S := by
    obtain ⟨S₀, hS₀_u, hS₀_all⟩ := hBasePt.1 hP hIn
    exact ⟨S₀, fun p hp => (hS₀_all p hp).1,
      ⟨fun p hp => (hS₀_all p hp).2, a.base, 1 / 16, 2, 1, 2, 1, hIn.1, hUbase, Subset.rfl, hS₀_u⟩⟩
  have hStepInd : ∀ (N : ℕ) (S : GenerationParam k → GenerationStage N × SourceStageReadout),
      (∀ p ∈ a.base, IsSec5StageInvariant P a p (S p).1 (S p).2) → J N S →
      ∃ O : GenerationParam k → Sec5StepOutput N,
        (∀ p ∈ a.base, IsSec5Step P a p (S p).1 (O p) ∧ Q N p (S p).1 (S p).2 (O p)) ∧
        J (N + 1) (fun p => ((O p).next, (O p).nextReadout)) := by
    intro N S _ hJ
    obtain ⟨hPtInv, V, δ, R, rPt, rDir, η, _, hUV, _, hSU⟩ := hJ
    obtain ⟨V₅, δ_n, r_n, rPt_out, r_dir_n, η_out, O_unif, hV₅_o, hUV₅, hV₅_b, hStage_out, hStep_out⟩ :=
      p59_u8_uniform_step hP hIn hUc hUV hSU
    have hExPt : ∀ p : GenerationParam k, ∃ O : Sec5StepOutput N,
        p ∈ a.base →
        IsSec5Step P a p (S p).1 O ∧
        IsFT14MoserStageInvariant P a p O.next O.nextReadout ∧
        IsStrictCorrectedSourceStageV2 (a.label p) (a.input p) O.next O.nextReadout ∧
        IsAnalyticSourceReadout O.trial O.trialReadout ∧
        IsAnalyticSourceReadout O.beforeConstant O.beforeConstantReadout ∧
        IsStrictSourceContactMultiplierV2 O.beforeConstant O.beforeConstantReadout ∧
        (∀ i, O.beforeConstant.chart i = O.next.chart i) ∧
        (∀ i j, O.beforeConstant.overlap i j = O.next.overlap i j) := fun p => by
      by_cases hp : p ∈ a.base
      · obtain ⟨O, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hBasePt.2 hP hIn hp (hPtInv p hp).1
        exact ⟨O, fun _ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩
      · exact ⟨sec5JunkOutput N, fun h => absurd h hp⟩
    choose O_pt hO_pt using hExPt
    let O : GenerationParam k → Sec5StepOutput N := fun p =>
      if p ∈ V₅ then O_unif p else O_pt p
    have hO_eq : ∀ p ∈ V₅, ((O_unif p).next, (O_unif p).nextReadout) = ((O p).next, (O p).nextReadout) :=
      fun p hp => by simp [O, hp]
    refine ⟨O, fun p hp => ?_, ⟨fun p hp => ?_, V₅, δ_n, r_n, rPt_out, r_dir_n, η_out,
      hV₅_o, hUV₅, hV₅_b, p59_u8_stage_congr hStage_out hO_eq⟩⟩
    · by_cases h5 : p ∈ V₅
      · simp only [O, h5, ↓reduceIte]
        have hst := hStep_out p h5
        exact ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2.1,
          fun _ => hst.2.2.2.2.2.2⟩
      · simp only [O, h5, ↓reduceIte]
        have hpt := hO_pt p hp
        exact ⟨hpt.1, hpt.2.2.2.1, hpt.2.2.2.2.1, hpt.2.2.2.2.2.1, hpt.2.2.2.2.2.2.1,
          hpt.2.2.2.2.2.2.2, fun hpU => absurd (hUV₅ (subset_closure hpU)) h5⟩
    · by_cases h5 : p ∈ V₅
      · simp only [O, h5, ↓reduceIte]
        exact hStage_out.2.2.2.2.2.2.2.2.1 p h5
      · simp only [O, h5, ↓reduceIte]
        exact ⟨(hO_pt p hp).2.1, (hO_pt p hp).2.2.1⟩
  obtain ⟨E, hE, hSupp, hJ_all, hOut⟩ := hBase.2.2.2.1 P hP.1 a J Q hBaseInd hStepInd
  have hStageU : ∀ N : ℕ, ∃ (δ R rPt rDir η : ℝ),
      IsFamilyUniformStageData P a U δ R rPt rDir η (fun p => (E.stage N p, E.readout N p)) := fun N => by
    obtain ⟨_, V, δ, R, rPt, rDir, η, _, hUV, _, hSV⟩ := hJ_all N
    exact ⟨δ, R, rPt, rDir, η, p59_u8_stage_shrink_V hSV hU_o (subset_closure.trans hUV)⟩
  have hStrictV2 : HasStrictSec5ExecutionTranscriptV2 P a E := by
    refine ⟨hE, fun p hp N => ?_⟩
    obtain ⟨O, ⟨_, _, hMult2, hCh, hOv, _⟩, hOn, _, _, _, _, hOb, hObr⟩ := hOut p hp N
    refine ⟨((hJ_all N).1 p hp).2, ?_, ?_, ?_⟩
    · rwa [← hOb, ← hObr]
    · intro i; rw [← hOb, ← hOn]; exact hCh i
    · intro i j; rw [← hOb, ← hOn]; exact hOv i j
  have hAnAll : HasAnalyticSec5Readouts a E := fun p hp N => by
    obtain ⟨O, ⟨hAnT, hAnK, _, _, _, _⟩, _, _, _, hOt, hOtr, hOb, hObr⟩ := hOut p hp N
    refine ⟨((hJ_all N).1 p hp).1.2.2.2.2.2.1, ?_, ?_⟩
    · rwa [← hOt, ← hOtr]
    · rwa [← hOb, ← hObr]
  have hMkAll : HasMarkedReadoutMetrics a E := fun p hp N =>
    ((hJ_all N).1 p hp).1.2.2.2.2.2.2
  have hFamUnif : HasFamilyUniformSec5TranscriptV2 P a E := by
    refine ⟨hStrictV2, hAnAll, hMkAll, fun N => ?_⟩
    obtain ⟨δ, R, rPt, rDir, η, hSU⟩ := hStageU N
    rcases hSU with ⟨_, hUb, hδ, hR1, _, hrPt, hrDir, hη, _, hRad, hTube, _, _, _, _, _, _, _, _, hRawA, hDenA⟩
    exact ⟨U, rPt, rDir, δ, R, hU_o, hretU, hUb, hrPt, hrDir, hδ, hR1,
      fun p hp => ⟨(hRad p hp).1, (hRad p hp).2, (hTube p hp).1⟩,
      fun a₁ b₁ => ⟨η, hη, hRawA a₁ b₁⟩, ⟨η, hη, hDenA⟩⟩
  have hFixedU : ∀ p ∈ U,
      (∀ i j, P.independent i j → ∀ z ∈ (E.stage 1 p).overlap j i,
        (E.zeroLift 0 p).logCoeff i j 1 z = p59FirstLiftLog (a.input p) i j z) ∧
      ∀ N : ℕ,
        (∀ x ∈ Metric.ball (0 : MPt) (E.trialReadout N p).pointRadius,
          (∀ i (q : K5Dir), ‖q‖ < (E.trialReadout N p).directionRadius →
            residue (N + 1) ((E.trial N p).graph i x q) = ft2FlatScalar i x q) ∧
          ∀ a₁ b₁ : Bool,
            (E.trial N p).graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
              algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) ∧
        (∀ i j,
          (∀ q : Fin 5, JetHolomorphicOn (N + 1) (fun z => (E.zeroLift N p).point i j z q)
            ((E.stage (N + 1) p).overlap i j)) ∧
          ∀ z ∈ (E.stage (N + 1) p).overlap i j,
            (fun q => residue (N + 1) ((E.zeroLift N p).point i j z q)) = k5Transition i j z) := by
    intro p hpU
    have hpB : p ∈ a.base := hUbase (subset_closure hpU)
    refine ⟨?_, fun N => ?_⟩
    · obtain ⟨O, hQ, hOn, _, hOzl, _, _, _, _⟩ := hOut p hpB 0
      rw [← hOzl, ← hOn]
      exact (hQ.2.2.2.2.2 hpU).1 rfl
    · obtain ⟨O, hQ, hOn, _, hOzl, hOt, hOtr, _, _⟩ := hOut p hpB N
      rw [← hOt, ← hOtr, ← hOzl, ← hOn]
      exact ⟨(hQ.2.2.2.2.2 hpU).2.1, (hQ.2.2.2.2.2 hpU).2.2.1⟩
  have hNC_U : ∀ p ∈ U, ∀ N : ℕ, HasNonCircularSec5TrialStageAt P a E N p := by
    intro p hpU N
    have hpB : p ∈ a.base := hUbase (subset_closure hpU)
    obtain ⟨O, hQ, hOn, _, _, hOt, hOtr, _, _⟩ := hOut p hpB N
    unfold HasNonCircularSec5TrialStageAt
    rw [← hOt, ← hOtr, ← hOn]
    exact (hQ.2.2.2.2.2 hpU).2.2.2.1
  refine ⟨E, U, hU_o, hretU, hUbase, hUc, hFamUnif, hSupp, hStageU, hFixedU, hNC_U, ?_⟩
  intro p hpU N
  have hpB : p ∈ a.base := hUbase (subset_closure hpU)
  obtain ⟨O, hQ, hOn, hOnr, _, _, _, _, _⟩ := hOut p hpB N
  rw [← hOn, ← hOnr]
  exact (hQ.2.2.2.2.2 hpU).2.2.2.2

end

end ProjectiveTwistorEinsteinGerms.Cards

end
