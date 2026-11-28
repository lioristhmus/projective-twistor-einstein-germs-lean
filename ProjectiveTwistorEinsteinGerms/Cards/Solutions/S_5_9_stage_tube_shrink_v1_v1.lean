module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_stage_tube_shrink_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Algebra.Field

/-!
# Proof of `T_5_9_stage_tube_shrink_v1` (Block I-C Card C1)

Monotone tube shrinking `p59ShrinkTranscriptTubes E δ R` preserves every clause of
`HasFamilyUniformSec5TranscriptV2` and `HasSec5TranscriptSupplementCore` without changing
`E.readout`, `E.trial`, `E.trialReadout`, `E.zeroLift`, or `E.beforeConstantReadout`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set
open scoped Topology BigOperators

private theorem c1_isOpen_k5Tube (δ R : ℝ) : IsOpen (k5Tube δ R) := by
  have hc : ∀ q : Fin 5, Continuous (fun x : P9Pt => ‖x q‖) := fun q =>
    (continuous_apply q).norm
  have h0 : IsOpen {x : P9Pt | ‖x 0‖ < δ} := isOpen_lt (hc 0) continuous_const
  have h1 : IsOpen {x : P9Pt | ‖x 1‖ < δ} := isOpen_lt (hc 1) continuous_const
  have h3 : IsOpen {x : P9Pt | ‖x 3‖ < δ} := isOpen_lt (hc 3) continuous_const
  have h2 : IsOpen {x : P9Pt | ‖x 2‖ < R} := isOpen_lt (hc 2) continuous_const
  have h4 : IsOpen {x : P9Pt | ‖x 4‖ < R} := isOpen_lt (hc 4) continuous_const
  exact h0.inter (h1.inter (h3.inter (h2.inter h4)))

private theorem c1_k5Tube_mono {δ₁ δ₂ R₁ R₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hR : R₁ ≤ R₂) :
    k5Tube δ₁ R₁ ⊆ k5Tube δ₂ R₂ := fun _ hx =>
  ⟨hx.1.trans_le hδ, hx.2.1.trans_le hδ, hx.2.2.1.trans_le hδ,
   hx.2.2.2.1.trans_le hR, hx.2.2.2.2.trans_le hR⟩

private theorem c1_isOpen_k5Overlap (i j : K5Chart) : IsOpen (k5Overlap i j) := by
  have h1 : IsOpen {x : P9Pt | i.1 ≠ j.1 → x 4 ≠ 0} := by
    by_cases h : i.1 = j.1
    · have : {x : P9Pt | i.1 ≠ j.1 → x 4 ≠ 0} = Set.univ := by ext x; simp [h]
      rw [this]; exact isOpen_univ
    · have : {x : P9Pt | i.1 ≠ j.1 → x 4 ≠ 0} = (fun x : P9Pt => x 4) ⁻¹' {w : ℂ | w ≠ 0} := by
        ext x; simp [h]
      rw [this]; exact isOpen_ne.preimage (continuous_apply (4 : Fin 5))
  have h2 : IsOpen {x : P9Pt | i.2 ≠ j.2 → x 2 ≠ 0} := by
    by_cases h : i.2 = j.2
    · have : {x : P9Pt | i.2 ≠ j.2 → x 2 ≠ 0} = Set.univ := by ext x; simp [h]
      rw [this]; exact isOpen_univ
    · have : {x : P9Pt | i.2 ≠ j.2 → x 2 ≠ 0} = (fun x : P9Pt => x 2) ⁻¹' {w : ℂ | w ≠ 0} := by
        ext x; simp [h]
      rw [this]; exact isOpen_ne.preimage (continuous_apply (2 : Fin 5))
  exact h1.inter h2

private theorem c1_continuousAt_k5FlipKappa {x : P9Pt} (hx2 : x 2 ≠ 0) :
    ContinuousAt k5FlipKappa x := by
  rw [continuousAt_pi]
  intro q
  fin_cases q
  · exact (continuous_apply (1 : Fin 5)).continuousAt
  · exact (continuous_apply (0 : Fin 5)).continuousAt
  · exact ((continuous_apply (2 : Fin 5)).continuousAt).inv₀ hx2
  · exact ((continuous_apply (3 : Fin 5)).continuousAt).div
      ((continuous_apply (2 : Fin 5)).continuousAt) hx2
  · exact (continuous_apply (4 : Fin 5)).continuousAt

private theorem c1_continuousAt_k5FlipPi {x : P9Pt} (hx4 : x 4 ≠ 0) :
    ContinuousAt k5FlipPi x := by
  rw [continuousAt_pi]
  intro q
  fin_cases q
  · exact ((continuous_apply (0 : Fin 5)).continuousAt).div
      ((continuous_apply (4 : Fin 5)).continuousAt) hx4
  · exact ((continuous_apply (1 : Fin 5)).continuousAt).div
      ((continuous_apply (4 : Fin 5)).continuousAt) hx4
  · exact (continuous_apply (2 : Fin 5)).continuousAt
  · have h0 : ContinuousAt (fun p : P9Pt => p 0) x := (continuous_apply (0 : Fin 5)).continuousAt
    have h1 : ContinuousAt (fun p : P9Pt => p 1) x := (continuous_apply (1 : Fin 5)).continuousAt
    have h2 : ContinuousAt (fun p : P9Pt => p 2) x := (continuous_apply (2 : Fin 5)).continuousAt
    have h3 : ContinuousAt (fun p : P9Pt => p 3) x := (continuous_apply (3 : Fin 5)).continuousAt
    have h4 : ContinuousAt (fun p : P9Pt => p 4) x := (continuous_apply (4 : Fin 5)).continuousAt
    exact ((h0.add (h2.mul h1)).add (h4.mul h3)).neg
  · exact ((continuous_apply (4 : Fin 5)).continuousAt).inv₀ hx4

private theorem c1_continuousAt_k5Transition {i j : K5Chart} {x : P9Pt} (hx : x ∈ k5Overlap i j) :
    ContinuousAt (k5Transition i j) x := by
  by_cases h2 : i.2 = j.2 <;> by_cases h1 : i.1 = j.1
  · have heq : k5Transition i j = id := funext fun y => by simp [k5Transition, h2, h1]
    rw [heq]; exact continuousAt_id
  · have heq : k5Transition i j = k5FlipPi := funext fun y => by simp [k5Transition, h2, h1]
    rw [heq]; exact c1_continuousAt_k5FlipPi (hx.1 h1)
  · have heq : k5Transition i j = k5FlipKappa := funext fun y => by simp [k5Transition, h2, h1]
    rw [heq]; exact c1_continuousAt_k5FlipKappa (hx.2 h2)
  · have heq : k5Transition i j = k5FlipPi ∘ k5FlipKappa :=
      funext fun y => by simp [k5Transition, h2, h1]
    rw [heq]
    have h4 : k5FlipKappa x 4 ≠ 0 := hx.1 h1
    exact (c1_continuousAt_k5FlipPi h4).comp (c1_continuousAt_k5FlipKappa (hx.2 h2))

private theorem c1_isOpen_supplementTubeOverlap (δ R : ℝ) (i j : K5Chart) :
    IsOpen (supplementTubeOverlap δ R i j) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have h1 : k5Tube δ R ∈ 𝓝 x := (c1_isOpen_k5Tube δ R).mem_nhds hx.1
  have h2 : k5Overlap i j ∈ 𝓝 x := (c1_isOpen_k5Overlap i j).mem_nhds hx.2.1
  have h3 : k5Transition i j ⁻¹' k5Tube δ R ∈ 𝓝 x :=
    (c1_continuousAt_k5Transition hx.2.1).preimage_mem_nhds
      ((c1_isOpen_k5Tube δ R).mem_nhds hx.2.2)
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
  exact ⟨hy1, hy2, hy3⟩

private theorem c1_supplementTubeOverlap_mono {δ₁ δ₂ R₁ R₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hR : R₁ ≤ R₂)
    (i j : K5Chart) : supplementTubeOverlap δ₁ R₁ i j ⊆ supplementTubeOverlap δ₂ R₂ i j :=
  fun _ hx => ⟨c1_k5Tube_mono hδ hR hx.1, hx.2.1, c1_k5Tube_mono hδ hR hx.2.2⟩

private theorem c1_supplementTubeOverlap_self (cocycle : T_5_flat_charts_cocycle)
    (δ R : ℝ) (i : K5Chart) : supplementTubeOverlap δ R i i = k5Tube δ R := by
  ext x
  have h := cocycle.1 i x
  simp [supplementTubeOverlap, h.1, h.2.1]

private theorem c1_residue_point_eq (jetRes : T_6_jet_trunc_residue)
    {N : ℕ} {C : GenerationStage N} {R : SourceStageReadout}
    (hread : IsSourceStageReadout C R) (hmul : IsStrictSourceContactMultiplierV2 C R)
    {i j : K5Chart} {z : P9Pt} (hz : z ∈ C.overlap i j) :
    (fun q => residue N (C.point i j z q)) = k5Transition i j z := by
  funext q
  have hpt := (hread.2.2.2.2 i j z hz q).2
  rw [hpt, jetRes N]
  exact congrFun (hmul.2.2 i j z hz) q

private theorem c1_shrink_contact_stage (cocycle : T_5_flat_charts_cocycle)
    (jetRes : T_6_jet_trunc_residue)
    {N : ℕ} {C : GenerationStage N} {R : SourceStageReadout} {δ R' : ℝ}
    (hδ : 0 < δ) (hR' : 1 < R')
    (hC : IsFiniteContactStage C) (hread : IsSourceStageReadout C R)
    (hmul : IsStrictSourceContactMultiplierV2 C R) :
    IsFiniteContactStage (p59ShrinkStageTubes C δ R') := by
  obtain ⟨hTube, hOpen, hDiag, hSky, hHolo, hInv, hTrip⟩ := hC
  obtain ⟨δ₀, R₀, hδ₀, hR₀, hTube₀⟩ := hTube
  refine ⟨⟨min δ₀ δ, min R₀ R', lt_min hδ₀ hδ, lt_min hR₀ hR', fun i z hz =>
      ⟨hTube₀ i (c1_k5Tube_mono (min_le_left _ _) (min_le_left _ _) hz),
       c1_k5Tube_mono (min_le_right _ _) (min_le_right _ _) hz⟩⟩,
    fun i j => ⟨(hOpen i j).1.inter (c1_isOpen_supplementTubeOverlap δ R' i j),
      fun z hz => ⟨(hOpen i j).2 hz.1, hz.2.1⟩⟩,
    fun i => ⟨by
      change C.overlap i i ∩ supplementTubeOverlap δ R' i i = C.chart i ∩ k5Tube δ R'
      rw [(hDiag i).1, c1_supplementTubeOverlap_self cocycle],
      fun z hz q => (hDiag i).2 z hz.1 q⟩,
    fun i j z hz hSkyz hOv hTr =>
      ⟨hSky i j z hz.1 hSkyz hOv hTr.1, hz.2, hOv, hTr.2⟩,
    fun i j q k => (hHolo i j q k).mono inter_subset_left,
    fun i j z hz => ?_, fun i j l z hz hres => ?_⟩
  · have hres_eq := c1_residue_point_eq jetRes hread hmul hz.1
    refine ⟨⟨(hInv i j z hz.1).1, ?_⟩, (hInv i j z hz.1).2⟩
    change (fun q => residue N (C.point i j z q)) ∈ supplementTubeOverlap δ R' j i
    rw [hres_eq]
    have hcc := cocycle.2.1 i j z hz.2.2.1
    exact ⟨hz.2.2.2, hcc.1, by rw [hcc.2]; exact hz.2.1⟩
  · have hres_eq := c1_residue_point_eq jetRes hread hmul hz.1
    have htr := hTrip i j l z hz.1 hres.1
    refine ⟨⟨htr.1, ?_⟩, htr.2⟩
    have hj : k5Transition i j z ∈ supplementTubeOverlap δ R' j l := by
      have hres2 : (fun q => residue N (C.point i j z q)) ∈ supplementTubeOverlap δ R' j l := hres.2
      rwa [hres_eq] at hres2
    have hcomp := cocycle.2.2.1 i j l z hz.2.2.1 hj.2.1
    exact ⟨hz.2.1, hcomp.1, by rw [← hcomp.2.1]; exact hj.2.2⟩

private theorem c1_shrink_cubic_gauge (idealCalc : T_5_ideal_calculus)
    {U U' : Set P9Pt} (hU : IsOpen U) (hU' : IsOpen U') (hsub : U' ⊆ U) {f : P9Pt → ℂ}
    (hf : f ∈ k5CubicGauge U) : f ∈ k5CubicGauge U' :=
  (idealCalc 5 k5NormalIdx U hU).2.2.2.2.2.2.2.2.2.2.1 3 f U' hU' hsub hf

private theorem c1_shrink_stage_readout {N : ℕ} {C : GenerationStage N} {R : SourceStageReadout}
    {δ R' : ℝ} (h : IsSourceStageReadout C R) :
    IsSourceStageReadout (p59ShrinkStageTubes C δ R') R := by
  obtain ⟨hr, hR, hinc, han, hpt⟩ := h
  refine ⟨hr, hR, ⟨hinc.1, hinc.2.1, fun i j x hx q hq ho m =>
      hinc.2.2.1 i j x hx q hq ho.1 m,
    hinc.2.2.2.1, fun i z hz q => hinc.2.2.2.2.1 i z hz.1 q,
    fun i j z hz => hinc.2.2.2.2.2 i j z hz.1⟩, han,
    fun i j z hz q => hpt i j z hz.1 q⟩

private theorem c1_shrink_corrected_v2 {N : ℕ} {Λ : ℂ} {a : OriginalInputRep}
    {C : GenerationStage N} {R : SourceStageReadout} {δ R' : ℝ}
    (h : IsStrictCorrectedSourceStageV2 Λ a C R) :
    IsStrictCorrectedSourceStageV2 Λ a (p59ShrinkStageTubes C δ R') R := by
  obtain ⟨⟨hread, hfin, hsel, haff, hden, hric, hrec⟩,
    ⟨⟨hm1, hm2, hm3, hm4⟩, hm5, hm6⟩, ⟨⟨hsel1, hsel2⟩, hsel3⟩, ⟨⟨haff1, haff2⟩, haff3⟩⟩ := h
  refine ⟨⟨c1_shrink_stage_readout hread,
      ⟨(c1_shrink_stage_readout hread).2.2.1, hfin.2.1,
        fun i j z hz q => hfin.2.2 i j z hz.1 q⟩,
      fun i z hz => hsel i z hz.1,
      fun i j z hz => haff i j z hz.1,
      hden, hric, hrec⟩,
    ⟨⟨fun i j z hz => hm1 i j z hz.1,
      fun i j z hz v => hm2 i j z hz.1 v,
      fun i z hz => hm3 i z hz.1,
      fun i j l z hz1 hz2 hz3 => hm4 i j l z hz1.1 hz2.1 hz3.1⟩,
     fun i j _ hz => hm5 i j hz.1,
     fun i j z hz => hm6 i j z hz.1⟩,
    ⟨⟨fun i z hz => hsel1 i z hz.1, fun i z hz => hsel2 i z hz.1⟩,
     fun i z hz t ht => by
       refine hsel3 i z ?_ t ht
       rcases hz with hz | hz
       · exact Or.inl hz.1
       · rcases mem_iUnion.mp hz with ⟨j, hj⟩
         exact Or.inr (mem_iUnion.mpr ⟨j, hj.1⟩)⟩,
    ⟨⟨fun i j z hz => haff1 i j z hz.1,
      ⟨fun i j z hz => haff2.1 i j z hz.1,
       fun i z hz => haff2.2.1 i z hz.1,
       fun i j l z hz1 hz2 hz3 => haff2.2.2 i j l z hz1.1 hz2.1 hz3.1⟩⟩,
     fun i z hz => by
       obtain ⟨U, hU1, hU2⟩ := haff3 i z hz.1
       exact ⟨U, hU1, fun j hj => hU2 j hj.1⟩⟩⟩

private theorem c1_shrink_analytic_readout {N : ℕ} {C : GenerationStage N} {R : SourceStageReadout}
    {δ R' : ℝ} (h : IsAnalyticSourceReadout C R) :
    IsAnalyticSourceReadout (p59ShrinkStageTubes C δ R') R := by
  have heval : ∀ i, readoutRayEvalBase (p59ShrinkStageTubes C δ R') i ⊆ readoutRayEvalBase C i := by
    intro i z hz
    rcases hz with hz | hz
    · exact Or.inl hz.1
    · rcases mem_iUnion.mp hz with ⟨j, hj⟩
      exact Or.inr (mem_iUnion.mpr ⟨j, hj.1⟩)
  have hbase : ∀ i, readoutRayBase (p59ShrinkStageTubes C δ R') R i ⊆ readoutRayBase C R i := by
    intro i z hz
    rcases hz with hz | hz
    · exact Or.inl (heval i hz)
    · rcases mem_iUnion.mp hz with ⟨j, x, hx, hxq⟩
      exact Or.inr (mem_iUnion.mpr ⟨j, x, hx.1, hxq⟩)
  exact ⟨h.1, fun i j x hx q hq ho => h.2.1 i j x hx q hq ho.1,
    h.2.2.1, fun i z hz t ht => h.2.2.2.1 i z (heval i hz) t ht,
    fun i z hz => h.2.2.2.2.1 i z (hbase i hz),
    fun i j z hz => h.2.2.2.2.2.1 i j z hz.1,
    fun i z hz q => h.2.2.2.2.2.2 i z hz.1 q⟩

private theorem c1_shrink_contact_mul_v2 {N : ℕ} {C : GenerationStage N} {R : SourceStageReadout}
    {δ R' : ℝ} (h : IsStrictSourceContactMultiplierV2 C R) :
    IsStrictSourceContactMultiplierV2 (p59ShrinkStageTubes C δ R') R :=
  ⟨⟨fun i j z hz => h.1.1 i j z hz.1,
    fun i j z hz v => h.1.2.1 i j z hz.1 v,
    fun i z hz => h.1.2.2.1 i z hz.1,
    fun i j l z hz1 hz2 hz3 => h.1.2.2.2 i j l z hz1.1 hz2.1 hz3.1⟩,
   fun i j _ hz => h.2.1 i j hz.1,
   fun i j z hz => h.2.2 i j z hz.1⟩

/-- Proof of `T_5_9_stage_tube_shrink_v1` (Block I-C Card C1). -/
theorem S_5_9_stage_tube_shrink_v1_v1
    (cocycle : T_5_flat_charts_cocycle)
    (idealCalc : T_5_ideal_calculus)
    (jetRes : T_6_jet_trunc_residue) :
    T_5_9_stage_tube_shrink_v1 := by
  intro k P a E δ R hFam hSupp hMono
  obtain ⟨⟨⟨hExec, hTrans⟩, hStrict⟩, hAn, hMark, hUnif⟩ := hFam
  dsimp only
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, hMark, ?_⟩, ?_, rfl,
    fun _ _ _ _ hz => hz.2, fun _ _ _ _ _ hz => hz.2⟩
  · -- IsSec5SourceExecution
    refine ⟨hExec.1, hExec.2.1, hExec.2.2.1, fun p hp => ?_⟩
    have hep := hExec.2.2.2 p hp
    refine ⟨fun N => c1_shrink_contact_stage cocycle jetRes (hMono N).1 (hMono N).2.1
        (hep.1 N) (hStrict p hp N).1.1.1 (hStrict p hp N).1.2.1,
      fun i j z hz q => hep.2.1 i j z hz.1 q,
      hep.2.2.1,
      fun z hz => hep.2.2.2.1 z hz.1,
      fun z hz => hep.2.2.2.2.1 z hz.1,
      fun N i j hind z hz q => hep.2.2.2.2.2.1 N i j hind z hz.1 q,
      fun N i j n => c1_shrink_cubic_gauge idealCalc ((hep.1 N).2.1 j i).1
        (((hep.1 N).2.1 j i).1.inter (c1_isOpen_supplementTubeOverlap (δ N) (R N) j i))
        inter_subset_left (hep.2.2.2.2.2.2.1 N i j n),
      fun N => ?_⟩
    have hst := hep.2.2.2.2.2.2.2 N
    exact ⟨fun i j z hz => ⟨hst.1 i j hz.1, c1_supplementTubeOverlap_mono
          (hMono N).2.2.1 (hMono N).2.2.2 i j hz.2⟩,
      fun i z hz => ⟨hst.2.1 i hz.1, c1_k5Tube_mono (hMono N).2.2.1 (hMono N).2.2.2 hz.2⟩,
      fun i j hind z hz n hn => hst.2.2.1 i j hind z hz.1 n hn,
      fun i z hz q => hst.2.2.2.1 i z hz.1 q,
      hst.2.2.2.2.1, hst.2.2.2.2.2.1, hst.2.2.2.2.2.2⟩
  · -- HasSec5ExecutionTranscript second part
    intro p hp N
    have ht := hTrans p hp N
    have hOp := ((hExec.2.2.2 p hp).1 (N + 1)).2.1
    refine ⟨(c1_shrink_corrected_v2 (hStrict p hp N).1).1,
      (c1_shrink_corrected_v2 (hStrict p hp (N + 1)).1).1,
      ⟨fun i j z hz => ht.2.2.1.1 i j hz.1,
       fun i j hind z hz => ht.2.2.1.2.1 i j hind z hz.1,
       fun hN0 => ⟨fun z hz => (ht.2.2.1.2.2.1 hN0).1 z hz.1,
         fun z hz => (ht.2.2.1.2.2.1 hN0).2 z hz.1⟩,
       fun i j hind z hz q => ht.2.2.1.2.2.2.1 i j hind z hz.1 q,
       fun i j z hz q => ht.2.2.1.2.2.2.2.1 i j z hz.1 q,
       fun i j k' x hx1 hx2 hx3 => ht.2.2.1.2.2.2.2.2 i j k' x hx1.1 hx2.1 hx3.1⟩,
      ht.2.2.2.1, ht.2.2.2.2.1,
      fun i j z hz => ht.2.2.2.2.2.1 i j hz.1,
      fun i j => c1_shrink_cubic_gauge idealCalc (hOp j i).1
        ((hOp j i).1.inter (c1_isOpen_supplementTubeOverlap (δ (N + 1)) (R (N + 1)) j i))
        inter_subset_left (ht.2.2.2.2.2.2.1 i j),
      fun i j k' z hz1 hz2 hz3 => ht.2.2.2.2.2.2.2.1 i j k' z hz1.1 hz2.1 hz3.1,
      fun i j hind z hz => ht.2.2.2.2.2.2.2.2.1 i j hind z hz.1,
      ht.2.2.2.2.2.2.2.2.2.1,
      fun i => ⟨fun z hz => (ht.2.2.2.2.2.2.2.2.2.2.1 i).1 hz.1,
        fun z hz q => (ht.2.2.2.2.2.2.2.2.2.2.1 i).2 z hz.1 q⟩,
      ht.2.2.2.2.2.2.2.2.2.2.2.1,
      ht.2.2.2.2.2.2.2.2.2.2.2.2.1,
      ht.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fun i j hind z hz => ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j hind z hz.1,
      c1_shrink_stage_readout ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fun i j => ⟨fun z hz => ⟨(ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j).1 hz.1, hz.2⟩,
        fun z hz q => (ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j).2 z hz.1 q⟩,
      ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fun i j z hz q => ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j z hz.1 q,
      ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · -- HasStrictSec5ExecutionTranscriptV2 second part
    intro p hp N
    refine ⟨c1_shrink_corrected_v2 (hStrict p hp N).1,
      c1_shrink_contact_mul_v2 (hStrict p hp N).2.1,
      fun i => by
        change (E.beforeConstant N p).chart i ∩ k5Tube (δ (N + 1)) (R (N + 1)) =
          (E.stage (N + 1) p).chart i ∩ k5Tube (δ (N + 1)) (R (N + 1))
        rw [(hStrict p hp N).2.2.1 i],
      fun i j => by
        change (E.beforeConstant N p).overlap i j ∩ supplementTubeOverlap (δ (N + 1)) (R (N + 1)) i j =
          (E.stage (N + 1) p).overlap i j ∩ supplementTubeOverlap (δ (N + 1)) (R (N + 1)) i j
        rw [(hStrict p hp N).2.2.2 i j]⟩
  · -- HasAnalyticSec5Readouts
    intro p hp N
    exact ⟨c1_shrink_analytic_readout (hAn p hp N).1,
      (hAn p hp N).2.1,
      c1_shrink_analytic_readout (hAn p hp N).2.2⟩
  · -- HasFamilyUniformSec5TranscriptV2 uniform tubes
    intro N
    obtain ⟨U, rPt, rDir, δTube, RTube, hUo, hretU, hUb, hrPt, hrDir, hδT, hRT, hTube, hMet, hDen⟩ :=
      hUnif N
    refine ⟨U, rPt, rDir, min δTube (δ N), min RTube (R N), hUo, hretU, hUb, hrPt, hrDir,
      lt_min hδT (hMono N).1, lt_min hRT (hMono N).2.1, fun p hp => ?_, hMet, hDen⟩
    refine ⟨(hTube p hp).1, (hTube p hp).2.1, fun i z hz =>
      ⟨(hTube p hp).2.2 i (c1_k5Tube_mono (min_le_left _ _) (min_le_left _ _) hz),
       c1_k5Tube_mono (min_le_right _ _) (min_le_right _ _) hz⟩⟩
  · -- HasSec5TranscriptSupplementCore
    refine ⟨hSupp.1, fun p hp i j hind => ?_⟩
    have hOp := ((hExec.2.2.2 p hp).1 1).2.1 j i
    exact c1_shrink_cubic_gauge idealCalc hOp.1
      (hOp.1.inter (c1_isOpen_supplementTubeOverlap (δ 1) (R 1) j i))
      inter_subset_left (hSupp.2 p hp i j hind)

end ProjectiveTwistorEinsteinGerms.Cards

end
