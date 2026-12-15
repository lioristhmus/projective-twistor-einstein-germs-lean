module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_aff_germ_cancellation_and_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m1_moving_domain_restr_and_shadow_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m3a_moving_ref_eval_and_iso_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Basic Atlas, Sky, and Phase Utilities -/

private lemma h3m3a_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h3m3a_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloAtlas 5 O.UY O.OY O.phiY := (h3m3a_cal hO).1.1

private lemma h3m3a_sky0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W1, hW1n, hW1o, hW1cov⟩
  rcases (h3m3a_cal hO).1.2.2.1 with ⟨W2, hW2n, hW2hol⟩
  rcases hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨W3, hW3n, hW3o, hW3mod, _⟩
  rcases _root_.mem_nhds_iff.mp (Filter.inter_mem hW2n (h3m3a_cal hO).1.2.2.2) with ⟨W4, hW4s, hW4o, h04⟩
  exact ⟨W1 ∩ W3 ∩ W4, Filter.inter_mem (Filter.inter_mem hW1n hW3n) (hW4o.mem_nhds h04),
    (hW1o.inter hW3o).inter hW4o, fun ab1 ab2 y hy => hW2hol ab1 ab2 y ⟨(hW4s hy.1.2).1, hy.2⟩,
    fun x hx => ⟨(hW4s hx.2).2, hW1cov x hx.1.1, hW3mod x hx.1.2⟩⟩

private lemma h3m3a_modAt {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hSky : h4HasLocalSkyModuleDataV1 O x) : OpIsLocallyStandardModuleAtV2 O x := by
  rcases hSky with ⟨W, hWn, _, _, hW⟩; exact (hW x (mem_of_mem_nhds hWn)).2.2

private lemma h3m3a_same_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p : ι × P9Pt} (hp : p.2 ∈ U p.1) :
    AtlasSame O φ p p := ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩

private lemma h3m3a_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h3m3a_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨h.1, by rw [← h.2, h1.2, h2.2]⟩

private lemma h3m3a_in_coord {ι : Type} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    {p : ι × P9Pt} {i : ι} (h : AtlasInChart O p i) : AtlasSame O φ p (i, atlasCoord φ p i) := ⟨h, rfl⟩

private lemma h3m3a_cY_ne_zero {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) (y : P9Pt) (hy : y ∈ O.OY i j) :
    O.cY i j y ≠ 0 := by
  intro h0
  have h := (h3m3a_cal hO).1.2.1.1.2.2 i j i y hy ((h3m3a_at hO).2.2.2.2.1 i j hy)
  have h1 : O.cY i i y = 1 := (h3m3a_cal hO).1.2.1.1.2.1 i y (((h3m3a_at hO).2.1 i j).2 hy)
  dsimp only [opToCalibratedAffine] at h; rw [h0, mul_zero, h1] at h; exact one_ne_zero h.symm

private lemma h3m3a_p2c_c2p (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext k; fin_cases k <;> simp [f1PhaseToContact, f1ContactToPhase, ht]

private lemma h3m3a_p2c_scale (q : F1PhasePt) {s : ℂ} (hs : s ≠ 0) :
    f1PhaseToContact (q.1, s • q.2) = f1PhaseToContact q := by
  funext k; fin_cases k <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hs]

private lemma h3m3a_cont_c2p : Continuous (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2) := by
  unfold f1ContactToPhase
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun k => ?_; fin_cases k <;> dsimp
    · exact (continuous_apply 0).comp continuous_fst
    · exact (continuous_apply 1).comp continuous_fst
    · exact (continuous_apply 4).comp continuous_fst
  · refine continuous_pi fun k => ?_; fin_cases k <;> dsimp
    · exact continuous_snd
    · exact continuous_snd.mul ((continuous_apply 2).comp continuous_fst)
    · exact continuous_snd.mul ((continuous_apply 3).comp continuous_fst)

private lemma h3m3a_contOn_p2c {S : Set F1PhasePt} (hS : ∀ q ∈ S, q.2 0 ≠ 0) :
    ContinuousOn f1PhaseToContact S := by
  refine continuousOn_pi.mpr fun k => ?_; fin_cases k
  · exact ((continuous_apply 0).comp continuous_fst).continuousOn
  · exact ((continuous_apply 1).comp continuous_fst).continuousOn
  · exact (((continuous_apply 1).comp continuous_snd).continuousOn).div
      (((continuous_apply 0).comp continuous_snd).continuousOn) hS
  · exact (((continuous_apply 2).comp continuous_snd).continuousOn).div
      (((continuous_apply 0).comp continuous_snd).continuousOn) hS
  · exact ((continuous_apply 2).comp continuous_fst).continuousOn

private lemma h3m3a_sym_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hO : IsOpen V) (hC : f1IsConic V) (hSub : V ⊆ U) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hSub hq), hO, hC,
   fun r => ⟨(hP.2.2.2.1 r).1.mono hSub, fun q hq s hs => (hP.2.2.2.1 r).2 q (hSub hq) s hs⟩,
   fun K hK hKsub => hP.2.2.2.2 K hK (hKsub.trans hSub)⟩

private lemma h3m3a_atlasMap_open_cont {ι κ : Type}
    {U2 : κ → Set P9Pt} {O1 : ι → ι → Set P9Pt} {O2 : κ → κ → Set P9Pt}
    {φ1 : ι → ι → P9Pt → P9Pt} {φ2 : κ → κ → P9Pt → P9Pt}
    {V1 : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hA2 : IsHoloAtlas 5 U2 O2 φ2) (hV1 : ∀ i, IsOpen (V1 i))
    (hMap : IsAtlasMapOn O1 φ1 O2 φ2 V1 f) (i : ι) (j : κ) :
    IsOpen {y | y ∈ V1 i ∧ AtlasInChart O2 (f (i, y)) j} ∧
    ContinuousOn (fun y => atlasCoord φ2 (f (i, y)) j)
      {y | y ∈ V1 i ∧ AtlasInChart O2 (f (i, y)) j} := by
  have hLoc : ∀ y, y ∈ V1 i → AtlasInChart O2 (f (i, y)) j →
      (∀ᶠ y' in 𝓝 y, y' ∈ V1 i ∧ AtlasInChart O2 (f (i, y')) j) ∧
      ContinuousAt (fun y' => atlasCoord φ2 (f (i, y')) j) y := by
    intro y hy hIn
    rcases hMap.2 (i, y) hy with ⟨j0, hIn0, hDiff⟩
    have hCont0 := hDiff.continuousAt
    have hInO : atlasCoord φ2 (f (i, y)) j0 ∈ O2 j0 j :=
      (h3m3a_same_trans hA2 (h3m3a_same_symm hA2 (h3m3a_in_coord hIn0.self_of_nhds)) (h3m3a_in_coord hIn)).1
    have hEv : ∀ᶠ y' in 𝓝 y, y' ∈ V1 i ∧ AtlasInChart O2 (f (i, y')) j0 ∧
        atlasCoord φ2 (f (i, y')) j0 ∈ O2 j0 j :=
      Filter.Eventually.and ((hV1 i).mem_nhds hy)
        (hIn0.and (hCont0.preimage_mem_nhds ((hA2.2.1 j0 j).1.mem_nhds hInO)))
    refine ⟨hEv.mono fun y' ⟨hy', h0', hO'⟩ =>
      ⟨hy', (h3m3a_same_trans hA2 (h3m3a_in_coord h0')
        (⟨hO', rfl⟩ : AtlasSame O2 φ2 (j0, atlasCoord φ2 (f (i, y')) j0)
          (j, φ2 j0 j (atlasCoord φ2 (f (i, y')) j0)))).1⟩, ?_⟩
    have hComp : ContinuousAt (fun y' => φ2 j0 j (atlasCoord φ2 (f (i, y')) j0)) y :=
      ContinuousAt.comp (g := φ2 j0 j) (f := fun y' => atlasCoord φ2 (f (i, y')) j0)
        ((hA2.2.2.2.1 j0 j).continuousOn.continuousAt ((hA2.2.1 j0 j).1.mem_nhds hInO)) hCont0
    exact hComp.congr (hEv.mono fun y' ⟨_, h0', hO'⟩ =>
      (hA2.2.2.2.2.2.2.1 (f (i, y')).1 j0 j (f (i, y')).2 h0' hO').2)
  exact ⟨isOpen_iff_mem_nhds.mpr fun y hy => (hLoc y hy.1 hy.2).1,
    fun y hy => (hLoc y hy.1 hy.2).2.continuousWithinAt⟩

/-! ### Section 2: Clause (1) — Moving Intermediate Refinement Near `x2` -/

private lemma h3m3a_near_mid_of_to {Lam : ℂ} {ι α β : Type} [Fintype α] [Fintype β]
    {O : IndependentOperatorTuple ι} {O_A : IndependentOperatorTuple α}
    {O_C : IndependentOperatorTuple β}
    {rA : α → ι} {pA : β → α} {h_toA : CalibratedAffineHom ι α} {x2 : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hOA : IsIndependentOperatorObjectV2 Lam O_A)
    (hOC : IsIndependentOperatorObjectV2 Lam O_C)
    (hRefAC : IsOpFiniteRefinementV2 O_A O_C pA)
    (hSkyA : h4HasLocalSkyModuleDataV1 O_A x2) (hSkyC : h4HasLocalSkyModuleDataV1 O_C x2)
    (hNearA : h4IsOpRefinementNear O O_A rA x2) (hNearC : h4IsOpRefinementNear O O_C (rA ∘ pA) x2)
    (hTAt : h_toA.Vtgt = O_A.UY) (hTAi : h_toA.fInv = fun p => (rA p.1, p.2))
    (hTAc : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O_A) h_toA) :
    h4IsOpRefinementNear O_A O_C pA x2 := by
  have hAO := h3m3a_at hO; have hAA := h3m3a_at hOA; have hAC := h3m3a_at hOC
  filter_upwards [hNearA, hNearC, hSkyA.choose_spec.1, hSkyC.choose_spec.1] with x hNA hNC hSA hSC
  have hModA := (hSkyA.choose_spec.2.2.2 x hSA).2.2
  have hModC := (hSkyC.choose_spec.2.2.2 x hSC).2.2
  have hQsame : ∀ ab1 ab2 z b, AtlasInChart O_C.OY (O_C.Q x ab1 ab2 z) b →
      AtlasSame O_A.OY O_A.phiY (pA b, atlasCoord O_C.phiY (O_C.Q x ab1 ab2 z) b) (O_A.Q x ab1 ab2 z) ∧
      O_C.tau x ab1 ab2 z b = O_A.tau x ab1 ab2 z (pA b) := by
    intro ab1 ab2 z b hb
    set y := atlasCoord O_C.phiY (O_C.Q x ab1 ab2 z) b
    have hyA : y ∈ O_A.UY (pA b) := (hRefAC.1 b).2.1 ((hAC.2.1 b _).2 (hAC.2.2.2.2.1 _ b hb))
    have hNCb := (hNC.1 ab1 ab2 z).2 b hb
    rcases (hNA.1 ab1 ab2 z).1 with ⟨a, ha, haS⟩
    set ya := atlasCoord O_A.phiY (O_A.Q x ab1 ab2 z) a
    have hyaA : ya ∈ O_A.UY a := (hAA.2.1 a _).2 (hAA.2.2.2.2.1 _ a ha)
    have hM1 : AtlasMapsTo O_A.OY O_A.phiY O.OY O.phiY h_toA.Vtgt h_toA.fInv (pA b, y) (O.Q x ab1 ab2 z) :=
      ⟨(pA b, y), h3m3a_same_refl hAA hyA, hTAt ▸ hyA, by rw [hTAi]; exact hNCb.1⟩
    have hM2 : AtlasMapsTo O_A.OY O_A.phiY O.OY O.phiY h_toA.Vtgt h_toA.fInv (a, ya) (O.Q x ab1 ab2 z) :=
      ⟨(a, ya), h3m3a_same_refl hAA hyaA, hTAt ▸ hyaA, by rw [hTAi]; exact haS⟩
    rcases hTAc.2.2.2.2.2.2.2.2.1 _ _ hM1 with ⟨p1, hp1S, hp1V, hp1F⟩
    rcases hTAc.2.2.2.2.2.2.2.2.1 _ _ hM2 with ⟨p2, hp2S, hp2V, hp2F⟩
    have hS12 := hTAc.2.2.2.2.2.1.1 p1 p2 hp1V hp2V (h3m3a_same_trans hAO (h3m3a_same_symm hAO hp1S) hp2S)
    have hSameA : AtlasSame O_A.OY O_A.phiY (pA b, y) (O_A.Q x ab1 ab2 z) :=
      h3m3a_same_trans hAA (h3m3a_same_symm hAA hp1F)
        (h3m3a_same_trans hAA hS12 (h3m3a_same_trans hAA hp2F (h3m3a_same_symm hAA (h3m3a_in_coord ha))))
    have hInA : AtlasInChart O_A.OY (O_A.Q x ab1 ab2 z) (pA b) := (h3m3a_same_symm hAA hSameA).1
    exact ⟨hSameA, hNCb.2.trans ((hNA.1 ab1 ab2 z).2 (pA b) hInA).2.symm⟩
  have hModSub : ∀ b, O_C.modDom x b ⊆ O_A.modDom x (pA b) := fun b pt hpt => by
    have hC := (hModC.2.1 b pt.1 pt.2).mp hpt
    exact (hModA.2.1 (pA b) pt.1 pt.2).mpr ⟨hC.1, by rw [← (hRefAC.1 b).1]; exact (h3m3a_same_symm hAA (hQsame _ _ pt.1 b hC.2).1).1⟩
  refine ⟨fun ab1 ab2 z => ⟨let ⟨b, hb, _⟩ := (hNC.1 ab1 ab2 z).1; ⟨b, hb, (hQsame ab1 ab2 z b hb).1⟩, hQsame ab1 ab2 z⟩,
    hNC.2.1, hModSub, fun b U W m d P v hL hP hv => ?_, fun b1 b2 Ws Wt d v hOv hv => ?_,
    fun b q => (hNC.2.2.2.2.2 b q).trans (hNA.2.2.2.2.2 (pA b) q).symm⟩
  · have hLA : OpModDomLiftsInto O_A x (pA b) U W :=
      ⟨hL.1, hL.2.1, hL.2.2.1.trans (hRefAC.1 b).2.2, hL.2.2.2.1, hL.2.2.2.2.1,
       hL.2.2.2.2.2.1.trans (hModSub b), fun pt hpt => by
         have hC := (hModC.2.1 b pt.1 pt.2).mp (hL.2.2.2.2.2.1 hpt)
         have hEq : atlasCoord O_A.phiY (O_A.Q x (O_A.modPatch (pA b)).1 (O_A.modPatch (pA b)).2 pt.1) (pA b) =
             atlasCoord O_C.phiY (O_C.Q x (O_C.modPatch b).1 (O_C.modPatch b).2 pt.1) b := by
           rw [← (hRefAC.1 b).1]; exact (h3m3a_same_symm hAA (hQsame _ _ pt.1 b hC.2).1).2
         exact ⟨by rw [← (hRefAC.1 b).1]; exact (h3m3a_same_symm hAA (hQsame _ _ pt.1 b hC.2).1).1,
           by rw [hEq]; exact (hL.2.2.2.2.2.2 pt hpt).2⟩⟩
    intro d' pt hpt
    exact (hNC.2.2.2.1 b U W m d P v hL hP hv d' pt hpt).trans
      (hNA.2.2.2.1 (pA b) U W m d P v hLA hP hv d' pt hpt).symm
  · have hOvA : OpModOvPair O_A x (pA b1) (pA b2) Ws Wt := by
      have hSubOv : ∀ u1 u2, opModDomOv O_C x u1 u2 ⊆ opModDomOv O_A x (pA u1) (pA u2) := fun u1 u2 pt hpt => by
        have hMP1 := (hRefAC.1 u1).1; have hMP2 := (hRefAC.1 u2).1
        have hS1 := (hQsame _ _ pt.1 u1 hpt.2.2.2.1).1; have hS2 := (hQsame _ _ pt.1 u2 hpt.2.2.2.2.1).1
        have hEq1 : atlasCoord O_A.phiY (O_A.Q x (O_A.modPatch (pA u1)).1 (O_A.modPatch (pA u1)).2 pt.1) (pA u1) =
            atlasCoord O_C.phiY (O_C.Q x (O_C.modPatch u1).1 (O_C.modPatch u1).2 pt.1) u1 := by
          rw [← hMP1]; exact (h3m3a_same_symm hAA hS1).2
        exact ⟨hModSub u1 hpt.1, by rw [← hMP1, ← hMP2]; exact hpt.2.1,
          by rw [← hMP1, ← hMP2]; exact hpt.2.2.1,
          by rw [← hMP1]; exact (h3m3a_same_symm hAA hS1).1, by rw [← hMP1]; exact (h3m3a_same_symm hAA hS2).1,
          by rw [hEq1]; exact (hRefAC.2.1 u1 u2).2 hpt.2.2.2.2.2.1,
          by rw [← hMP1, ← hMP2]; exact hModSub u2 hpt.2.2.2.2.2.2⟩
      exact ⟨hOv.1, hOv.2.1, hOv.2.2.1.trans (hSubOv b2 b1), hOv.2.2.2.1, hOv.2.2.2.2.1,
        hOv.2.2.2.2.2.1.trans (hSubOv b1 b2),
        fun pt hpt => by rw [← (hRefAC.1 b1).1, ← (hRefAC.1 b2).1]; exact hOv.2.2.2.2.2.2 pt hpt⟩
    intro d' pt hpt
    exact (hNC.2.2.2.2.1 b1 b2 Ws Wt d v hOv hv d' pt hpt).trans
      (hNA.2.2.2.2.1 (pA b1) (pA b2) Ws Wt d v hOvA hv d' pt hpt).symm

/-! ### Section 3: Clause (2) — Moving Refinement-Composition Evaluation -/

private lemma h3m3a_ref_comp_eval
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1' : IndependentOperatorTuple α} {O2' : IndependentOperatorTuple β}
    {r1 : α → ι} {r2 : β → κ}
    {h_from1 : CalibratedAffineHom α ι} {h_to2 : CalibratedAffineHom κ β}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h_O : CalibratedAffineHom ι κ} {h : CalibratedAffineHom α β} {s : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1' : IsIndependentOperatorObjectV2 Lam O1') (hO2' : IsIndependentOperatorObjectV2 Lam O2')
    (hR1 : IsOpFiniteRefinementV2 O1 O1' r1) (hR2 : IsOpFiniteRefinementV2 O2 O2' r2)
    (hFV : h_from1.Vsrc = O1'.UY) (hFF : h_from1.f = fun p => (r1 p.1, p.2))
    (hFc : IsCalibratedAffineComparison (opToCalibratedAffine O1') (opToCalibratedAffine O1) h_from1)
    (hTV : h_to2.Vtgt = O2'.UY) (hTI : h_to2.fInv = fun p => (r2 p.1, p.2))
    (hTc : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2') h_to2)
    (hhO : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h_O s)
    (hh : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1') (opToCalibratedAffine O2') rho E phi psi h s)
    {W : α → Set P9Pt}
    (hWMaps : ∀ p q, AtlasIn O1'.OY O1'.phiY W p →
      (AtlasMapsTo O1'.OY O1'.phiY O2'.OY O2'.phiY h.Vsrc h.f p q ↔
        AtlasMapsTo O1'.OY O1'.phiY O2'.OY O2'.phiY
          (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1 h_O) h_to2).Vsrc
          (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1 h_O) h_to2).f p q))
    (hWUnit : ∀ i1 i2 j y1 y2, y1 ∈ h.Vsrc i1 →
      y2 ∈ (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1 h_O) h_to2).Vsrc i2 →
      AtlasIn O1'.OY O1'.phiY W (i1, y1) → AtlasSame O1'.OY O1'.phiY (i1, y1) (i2, y2) →
      AtlasInChart O2'.OY (h.f (i1, y1)) j →
      AtlasInChart O2'.OY ((h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1 h_O) h_to2).f (i2, y2)) j →
      (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1 h_O) h_to2).unit i2 j y2 * O1'.cY i1 i2 y1 =
        h.unit i1 j y1)
    {a : α} {b : β} {y w : P9Pt} {i0 : ι} {y0 : P9Pt}
    (hyV : y ∈ h.Vsrc a) (hwV : w ∈ h.Vtgt b) (hwTo : w ∈ h_to2.Vsrc (r2 b))
    (hyW : AtlasIn O1'.OY O1'.phiY W (a, y))
    (hy0V : y0 ∈ h_O.Vsrc i0) (hSame0 : AtlasSame O1.OY O1.phiY (r1 a, y) (i0, y0)) :
    (AtlasSame O1'.OY O1'.phiY (h.fInv (b, w)) (a, y) ↔
      AtlasSame O2.OY O2.phiY (h_O.f (i0, y0)) (r2 b, w)) ∧
    (AtlasSame O2.OY O2.phiY (h_O.f (i0, y0)) (r2 b, w) →
      h.unit a b y = h_O.unit i0 (r2 b) y0 * O1.cY (r1 a) i0 y) := by
  have hA1 := h3m3a_at hO1; have hA2 := h3m3a_at hO2; have hA1' := h3m3a_at hO1'; have hA2' := h3m3a_at hO2'
  let C1 := opToCalibratedAffine O1; let C2 := opToCalibratedAffine O2
  let h_mid := h4CompAffHom C1 h_from1 h_O; let h_comp := h4CompAffHom C2 h_mid h_to2
  have hyU : y ∈ O1'.UY a := (hh.2.2.2.2.1.1 a).2 hyV
  have hwU : w ∈ O2'.UY b := (hh.2.2.2.2.2.1.1 b).2 hwV
  have hEx1 : ∃ i1 : ι, AtlasInChart O1.OY (h_from1.f (a, y)) i1 ∧
      atlasCoord O1.phiY (h_from1.f (a, y)) i1 ∈ h_O.Vsrc i1 :=
    ⟨i0, by rw [hFF]; exact hSame0.1, by rw [hFF]; simpa [atlasCoord, hSame0.2] using hy0V⟩
  have hyMid : y ∈ h_mid.Vsrc a := ⟨hFV ▸ hyU, hEx1⟩
  let i1 := hEx1.choose
  have hFFp : h_from1.f (a, y) = (r1 a, y) := congrFun hFF (a, y)
  have hi1In : AtlasInChart O1.OY (r1 a, y) i1 := hFFp ▸ hEx1.choose_spec.1
  let y1 := atlasCoord O1.phiY (r1 a, y) i1
  have hy1V : y1 ∈ h_O.Vsrc i1 := by
    change atlasCoord O1.phiY (r1 a, y) i1 ∈ h_O.Vsrc i1; rw [← hFFp]; exact hEx1.choose_spec.2
  have hMidF : h_mid.f (a, y) = h_O.f (i1, y1) := by
    dsimp only [h_mid, h4CompAffHom, C1, opToCalibratedAffine]
    split_ifs
    congr 1; exact Prod.ext rfl (by simp [hFFp, y1, i1])
  have hSame10 : AtlasSame O1.OY O1.phiY (i1, y1) (i0, y0) :=
    h3m3a_same_trans hA1 (h3m3a_same_symm hA1 (h3m3a_in_coord hi1In)) hSame0
  have hF10 : AtlasSame O2.OY O2.phiY (h_O.f (i1, y1)) (h_O.f (i0, y0)) :=
    hhO.2.2.2.2.2.2.1.1 (i1, y1) (i0, y0) hy1V hy0V hSame10
  have hFromU : h_from1.unit a i1 y = O1.cY (r1 a) i1 y := by
    have h1 := hAffGerm.2.2.2.2.2.1.1 hO1 hO1' hR1 hFV hFF hFc hyU
    have hInSelf : AtlasInChart O1.OY (h_from1.f (a, y)) (r1 a) := by
      rw [hFF]; exact (h3m3a_same_refl hA1 ((hR1.1 a).2.1 hyU)).1
    have hCoc := (hFc.2.2.2.2.2.2.2.2.2.2.2.1 a a (r1 a) i1 y y (hFV ▸ hyU) (hFV ▸ hyU)
      (h3m3a_same_refl hA1' hyU) hInSelf (by rw [hFF]; exact hi1In)).1
    have hc1' : O1'.cY a a y = 1 := (h3m3a_cal hO1').1.2.1.1.2.1 a y hyU
    have hCoord : atlasCoord O1.phiY (h_from1.f (a, y)) (r1 a) = y := by
      rw [hFF]; exact (hA1.2.2.1 (r1 a)).2 y ((hR1.1 a).2.1 hyU)
    dsimp only [opToCalibratedAffine] at hCoc; rw [hc1', mul_one, hCoord, h1, mul_one] at hCoc; exact hCoc
  have hFwd : AtlasSame O2.OY O2.phiY (h_O.f (i0, y0)) (r2 b, w) →
      AtlasSame O1'.OY O1'.phiY (h.fInv (b, w)) (a, y) ∧ h.unit a b y = h_O.unit i0 (r2 b) y0 * O1.cY (r1 a) i0 y := by
    intro hF0
    have hFMidW : AtlasSame O2.OY O2.phiY (h_mid.f (a, y)) (r2 b, w) := by rw [hMidF]; exact h3m3a_same_trans hA2 hF10 hF0
    have hEx2 : ∃ j1 : κ, AtlasInChart O2.OY (h_mid.f (a, y)) j1 ∧ atlasCoord O2.phiY (h_mid.f (a, y)) j1 ∈ h_to2.Vsrc j1 :=
      ⟨r2 b, hFMidW.1, by simpa [atlasCoord, hFMidW.2] using hwTo⟩
    have hyComp : y ∈ h_comp.Vsrc a := ⟨hyMid, hEx2⟩
    let j1 := hEx2.choose; have hj1In := hEx2.choose_spec.1; let w1 := atlasCoord O2.phiY (h_mid.f (a, y)) j1
    have hSameW1 := h3m3a_same_trans hA2 (h3m3a_same_symm hA2 hFMidW) (h3m3a_in_coord hj1In)
    have hTo2 := hAffGerm.2.2.2.2.2.1.2.2.1 hO2 hO2' hR2 hTV hTI hTc hwU hSameW1.1 (by simpa [hSameW1.2] using hEx2.choose_spec.2)
    have hCompF : AtlasSame O2'.OY O2'.phiY (h_comp.f (a, y)) (b, w) := by
      dsimp only [h_comp, h4CompAffHom, C2, opToCalibratedAffine]
      simp only [hEx2, ↓reduceDIte]; simpa [w1, hSameW1.2] using hTo2.1
    have hMapH := (hWMaps (a, y) (b, w) hyW).mpr ⟨(a, y), h3m3a_same_refl hA1' hyU, hyComp, hCompF⟩
    rcases hh.2.2.2.2.2.2.2.2.1 _ _ hMapH with ⟨q0, hq0S, hq0V, hq0I⟩
    have hInvSame := h3m3a_same_trans hA1' (hh.2.2.2.2.2.2.2.1.1 (b, w) q0 hwV hq0V hq0S) hq0I
    have hInH : AtlasInChart O2'.OY (h.f (a, y)) b := by
      rcases hMapH with ⟨p0, hp0S, hp0V, hp0F⟩
      exact (h3m3a_same_trans hA2' (hh.2.2.2.2.2.2.1.1 (a, y) p0 hyV hp0V hp0S) hp0F).1
    have hUnitEq := hWUnit a a b y y hyV hyComp hyW (h3m3a_same_refl hA1' hyU) hInH hCompF.1
    have hc1'a : O1'.cY a a y = 1 := (h3m3a_cal hO1').1.2.1.1.2.1 a y hyU
    rw [hc1'a, mul_one] at hUnitEq
    have hCompU : h_comp.unit a b y = O2.cY j1 (r2 b) w1 * (h_O.unit i1 j1 y1 * O1.cY (r1 a) i1 y) := by
      have hStep1 : h_comp.unit a b y = h_to2.unit j1 b w1 * h_mid.unit a j1 y := by
        dsimp only [h_comp, h4CompAffHom, C2, opToCalibratedAffine]
        split_ifs; rfl
      have hStep2 : h_mid.unit a j1 y = h_O.unit i1 j1 y1 * h_from1.unit a i1 y := by
        dsimp only [h_mid, h4CompAffHom, C1, opToCalibratedAffine]
        split_ifs
        have hY1 : atlasCoord O1.phiY (h_from1.f (a, y)) i1 = y1 := by simp [hFFp, y1]
        change h_O.unit i1 j1 (atlasCoord O1.phiY (h_from1.f (a, y)) i1) * h_from1.unit a i1 y = _
        rw [hY1]
      have hT : h_to2.unit j1 b w1 = O2.cY j1 (r2 b) w1 := by simpa [w1, hSameW1.2] using hTo2.2
      rw [hStep1, hStep2, hT, hFromU]
    have hCocO := (hhO.2.2.2.2.2.2.2.2.2.2.2.2.1 i1 i0 j1 (r2 b) y1 y0 hy1V hy0V hSame10 (hMidF ▸ hj1In) hF0.1).1
    have hW1Eq : atlasCoord O2.phiY (h_O.f (i1, y1)) j1 = w1 := by simp [w1, hMidF]
    dsimp only [opToCalibratedAffine] at hCocO; rw [hW1Eq] at hCocO
    have hC1Coc : O1.cY i1 i0 y1 * O1.cY (r1 a) i1 y = O1.cY (r1 a) i0 y :=
      (h3m3a_cal hO1).1.2.1.1.2.2 (r1 a) i1 i0 y hi1In hSame10.1
    refine ⟨hInvSame, ?_⟩
    rw [← hUnitEq, hCompU]
    calc O2.cY j1 (r2 b) w1 * (h_O.unit i1 j1 y1 * O1.cY (r1 a) i1 y)
        = (O2.cY j1 (r2 b) w1 * h_O.unit i1 j1 y1) * O1.cY (r1 a) i1 y := by ring
      _ = (h_O.unit i0 (r2 b) y0 * O1.cY i1 i0 y1) * O1.cY (r1 a) i1 y := by rw [← hCocO]
      _ = h_O.unit i0 (r2 b) y0 * (O1.cY i1 i0 y1 * O1.cY (r1 a) i1 y) := by ring
      _ = h_O.unit i0 (r2 b) y0 * O1.cY (r1 a) i0 y := by rw [hC1Coc]
  refine ⟨⟨?_, fun hF0 => (hFwd hF0).1⟩, fun hF0 => (hFwd hF0).2⟩
  intro hInv
  have hMapH := hh.2.2.2.2.2.2.2.2.2.1 _ _ ⟨(b, w), h3m3a_same_refl hA2' hwU, hwV, hInv⟩
  rcases (hWMaps (a, y) (b, w) hyW).mp hMapH with ⟨p0, hp0S, ⟨⟨_, hEx1p⟩, hEx2p⟩, hp0F⟩
  let i1p := hEx1p.choose; let y1p := atlasCoord O1.phiY (h_from1.f p0) i1p
  let j1p := hEx2p.choose; let w1p := atlasCoord O2.phiY (h_mid.f p0) j1p
  have hMidFp : h_mid.f p0 = h_O.f (i1p, y1p) := by
    dsimp only [h_mid, h4CompAffHom, C1, opToCalibratedAffine]
    split_ifs with h1'
    · rfl
    · exact absurd hEx1p h1'
  have hCompFp : h_comp.f p0 = h_to2.f (j1p, w1p) := by
    dsimp only [h_comp, h4CompAffHom, C2, opToCalibratedAffine]
    split_ifs with h2'
    · rfl
    · exact absurd hEx2p h2'
  have hP0Same : AtlasSame O1.OY O1.phiY (i1p, y1p) (i0, y0) := by
    have hS := h3m3a_same_symm hA1' hp0S
    have hR : AtlasSame O1.OY O1.phiY (r1 p0.1, p0.2) (r1 a, y) :=
      ⟨(hR1.2.1 p0.1 a).1 hS.1, (hR1.2.2.2.2.2.2.1 p0.1 a p0.2 hS.1).1.symm.trans hS.2⟩
    have hFFp0 : h_from1.f p0 = (r1 p0.1, p0.2) := congrFun hFF p0
    have hIn1p : AtlasInChart O1.OY (r1 p0.1, p0.2) i1p := hFFp0 ▸ hEx1p.choose_spec.1
    have hy1pEq : y1p = atlasCoord O1.phiY (r1 p0.1, p0.2) i1p := by simp [y1p, hFFp0]
    rw [hy1pEq]
    exact h3m3a_same_trans hA1 (h3m3a_same_symm hA1 (h3m3a_in_coord hIn1p)) (h3m3a_same_trans hA1 hR hSame0)
  have hF0p : AtlasSame O2.OY O2.phiY (h_O.f (i0, y0)) (j1p, w1p) := by
    have h1 := hhO.2.2.2.2.2.2.1.1 (i0, y0) (i1p, y1p) hy0V hEx1p.choose_spec.2 (h3m3a_same_symm hA1 hP0Same)
    have h2 : AtlasSame O2.OY O2.phiY (h_O.f (i1p, y1p)) (j1p, w1p) := by
      rw [← hMidFp]; exact h3m3a_in_coord hEx2p.choose_spec.1
    exact h3m3a_same_trans hA2 h1 h2
  rcases hTc.2.2.2.2.2.2.2.1 _ _ ⟨(j1p, w1p), h3m3a_same_refl hA2 ((hTc.2.2.2.1.1 j1p).2 hEx2p.choose_spec.2),
    hEx2p.choose_spec.2, hCompFp ▸ hp0F⟩ with ⟨q0, hq0S, hq0V, hq0I⟩
  have hToInv : AtlasSame O2.OY O2.phiY (r2 b, w) (j1p, w1p) := by
    have hTIp : h_to2.fInv (b, w) = (r2 b, w) := congrFun hTI (b, w)
    rw [← hTIp]; exact h3m3a_same_trans hA2 (hTc.2.2.2.2.2.2.1.1 (b, w) q0 (hTV ▸ hwU) hq0V hq0S) hq0I
  exact h3m3a_same_trans hA2 hF0p (h3m3a_same_symm hA2 hToInv)

/-! ### Section 4: Clause (3) — Source-`id` Refinement Domain & Module Transfer -/

private lemma h3m3a_src_id_restr_facts {Lam : ℂ} {m n : ℕ}
    {O1_C O1_E : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {cC : OpPhysicalComparison (Fin m) (Fin n)} {hE : CalibratedAffineHom (Fin m) (Fin n)}
    (hO1C : IsIndependentOperatorObjectV2 Lam O1_C) (hO1E : IsIndependentOperatorObjectV2 Lam O1_E)
    (hO2C : IsIndependentOperatorObjectV2 Lam O2_C)
    (hR1CE : IsOpFiniteRefinementV2 O1_C O1_E id)
    (hArrC : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C) rho E phi psi cC.affHom cC.spin)
    (hEb : hE.base = cC.affHom.base)
    (hVs : ∀ a, hE.Vsrc a ⊆ O1_E.UY a ∩ cC.affHom.Vsrc a)
    (hVt : ∀ b, hE.Vtgt b ⊆ O2_C.UY b ∩ cC.affHom.Vtgt b)
    (hFI : ∀ b w, w ∈ hE.Vtgt b → AtlasSame O1_C.OY O1_C.phiY (cC.affHom.fInv (b, w)) (hE.fInv (b, w)))
    (hMp : ∀ p q, AtlasMapsTo O1_E.OY O1_E.phiY O2_C.OY O2_C.phiY hE.Vsrc hE.f p q →
      AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY cC.affHom.Vsrc cC.affHom.f p q)
    (hU : ∀ a b, hE.unit a b = cC.affHom.unit a b) :
    (∀ a b q, q ∈ opCompDtgt O1_E O2_C hE a b →
      q ∈ opCompDtgt O1_C O2_C cC.affHom a b ∧ opCompPhaseMap O1_E hE a b q = opCompPhaseMap O1_C cC.affHom a b q) ∧
    (∀ a1 a2 b1 b2 q, q ∈ opCompDov O1_E O2_C hE a1 a2 b1 b2 → q ∈ opCompDov O1_C O2_C cC.affHom a1 a2 b1 b2) ∧
    (∀ a1 a2 a3 b1 b2 b3 q, q ∈ opCompD3 O1_E O2_C hE a1 a2 a3 b1 b2 b3 → q ∈ opCompD3 O1_C O2_C cC.affHom a1 a2 a3 b1 b2 b3) ∧
    (∀ a b Ws Wt, OpCompModPair O1_E O2_C hE a b Ws Wt → OpCompModPair O1_C O2_C cC.affHom a b Ws Wt) ∧
    (∀ a1 a2 b1 b2, opCompModDovV2 O1_E O2_C hE a1 a2 b1 b2 ⊆ opCompModDovV2 O1_C O2_C cC.affHom a1 a2 b1 b2) := by
  have hA1C := h3m3a_at hO1C; have hA2C := h3m3a_at hO2C
  have hEb0 : hE.base 0 = cC.affHom.base 0 := congrFun hEb 0
  have hDt : ∀ a b q, q ∈ opCompDtgt O1_E O2_C hE a b →
      q ∈ opCompDtgt O1_C O2_C cC.affHom a b ∧ opCompPhaseMap O1_E hE a b q = opCompPhaseMap O1_C cC.affHom a b q := by
    intro a b q hq
    have hInE : AtlasInChart O1_C.OY (hE.fInv (b, f1PhaseToContact q)) a := (hR1CE.2.1 _ a).1 hq.2.2.1
    have hCoordE : atlasCoord O1_E.phiY (hE.fInv (b, f1PhaseToContact q)) a =
        atlasCoord O1_C.phiY (hE.fInv (b, f1PhaseToContact q)) a := (hR1CE.2.2.2.2.2.2.1 _ a _ hq.2.2.1).1
    have hInC := h3m3a_same_trans hA1C (hFI b _ hq.2.1) (h3m3a_in_coord hInE)
    have hInC2 : atlasCoord O1_C.phiY (cC.affHom.fInv (b, f1PhaseToContact q)) a =
        atlasCoord O1_C.phiY (hE.fInv (b, f1PhaseToContact q)) a := hInC.2
    have hPhEq : opCompPhaseMap O1_E hE a b q = opCompPhaseMap O1_C cC.affHom a b q := by
      unfold opCompPhaseMap; dsimp only; rw [hCoordE, ← hInC2, hU]
    exact ⟨⟨hq.1, (hVt b hq.2.1).2, hInC.1, hPhEq ▸ (hR1CE.1 a).2.2 hq.2.2.2⟩, hPhEq⟩
  have hDov : ∀ a1 a2 b1 b2 q, q ∈ opCompDov O1_E O2_C hE a1 a2 b1 b2 → q ∈ opCompDov O1_C O2_C cC.affHom a1 a2 b1 b2 := by
    intro a1 a2 b1 b2 q hq
    have hY12 := (hO2C.2.2.2.2.2.1 b1 b2).1 hq.1
    have hP2cS : f1PhaseToContact (f1ContactSymplect (O2_C.phiY b1 b2) (O2_C.cY b1 b2) q) = O2_C.phiY b1 b2 (f1PhaseToContact q) :=
      h3m3a_p2c_c2p _ (mul_ne_zero (inv_ne_zero (h3m3a_cY_ne_zero hO2C b1 b2 _ hY12))
        ((hO2C.2.2.2.2.1 b1).1 ((hO2C.1.2.1 b1 b2).2.2 hq.1)))
    have hD1 := hDt a1 b1 q ⟨(hO2C.1.2.1 b1 b2).2.2 hq.1, hq.2.1, hq.2.2.2.1, (hO1E.1.2.1 a1 a2).2.2 hq.2.2.2.2.2.1⟩
    have hD2 := hDt a2 b2 (f1ContactSymplect (O2_C.phiY b1 b2) (O2_C.cY b1 b2) q)
      ⟨(hO2C.1.2.1 b2 b1).2.2 ((hO2C.2.2.2.2.2.1 b1 b2).2 hq.1),
        by rw [hP2cS]; exact hq.2.2.1, by rw [hP2cS]; exact hq.2.2.2.2.1, hq.2.2.2.2.2.2⟩
    exact ⟨hq.1, hD1.1.2.1, (hVt b2 hq.2.2.1).2, hD1.1.2.2.1, by rw [← hP2cS]; exact hD2.1.2.2.1,
      hD1.2 ▸ (hR1CE.2.1 a1 a2).2 hq.2.2.2.2.2.1, hD2.1.2.2.2⟩
  have hD3 : ∀ a1 a2 a3 b1 b2 b3 q, q ∈ opCompD3 O1_E O2_C hE a1 a2 a3 b1 b2 b3 →
      q ∈ opCompD3 O1_C O2_C cC.affHom a1 a2 a3 b1 b2 b3 := by
    intro a1 a2 a3 b1 b2 b3 q hq
    have hIn1 := h3m3a_same_trans hA1C (hFI b1 _ hq.2.1) (h3m3a_in_coord ((hR1CE.2.1 _ a1).1 hq.2.2.2.2.1))
    have hIn2 := h3m3a_same_trans hA1C (hFI b2 _ hq.2.2.1) (h3m3a_in_coord ((hR1CE.2.1 _ a2).1 hq.2.2.2.2.2.1))
    have hIn3 := h3m3a_same_trans hA1C (hFI b3 _ hq.2.2.2.1) (h3m3a_in_coord ((hR1CE.2.1 _ a3).1 hq.2.2.2.2.2.2.1))
    have hCoordE1 : atlasCoord O1_E.phiY (hE.fInv (b1, f1PhaseToContact q)) a1 =
        atlasCoord O1_C.phiY (hE.fInv (b1, f1PhaseToContact q)) a1 := (hR1CE.2.2.2.2.2.2.1 _ a1 _ hq.2.2.2.2.1).1
    have hIn12 : atlasCoord O1_C.phiY (cC.affHom.fInv (b1, f1PhaseToContact q)) a1 =
        atlasCoord O1_C.phiY (hE.fInv (b1, f1PhaseToContact q)) a1 := hIn1.2
    have hPh1 : opCompPhaseMap O1_E hE a1 b1 q = opCompPhaseMap O1_C cC.affHom a1 b1 q := by
      unfold opCompPhaseMap; dsimp only; rw [hCoordE1, ← hIn12, hU]
    exact ⟨hq.1, (hVt b1 hq.2.1).2, (hVt b2 hq.2.2.1).2, (hVt b3 hq.2.2.2.1).2,
      hIn1.1, hIn2.1, hIn3.1, hPh1 ▸ hR1CE.2.2.1 a1 a2 a3 hq.2.2.2.2.2.2.2⟩
  have hMapsQ : ∀ a b q1 q2, AtlasMapsTo O1_E.OY O1_E.phiY O2_C.OY O2_C.phiY hE.Vsrc hE.f
      (O1_E.Q 0 (O1_E.modPatch a).1 (O1_E.modPatch a).2 q1) (O2_C.Q (hE.base 0) (O2_C.modPatch b).1 (O2_C.modPatch b).2 q2) →
      AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY cC.affHom.Vsrc cC.affHom.f
      (O1_C.Q 0 (O1_C.modPatch a).1 (O1_C.modPatch a).2 q1) (O2_C.Q (cC.affHom.base 0) (O2_C.modPatch b).1 (O2_C.modPatch b).2 q2) := by
    intro a b q1 q2 hM
    rcases ((hR1CE.2.2.2.2.1.self_of_nhds) (O1_E.modPatch a).1 (O1_E.modPatch a).2 q1).1 with ⟨a', ha', ha'S⟩
    have hMP1 : O1_C.modPatch a = O1_E.modPatch a := (hR1CE.1 a).1.symm
    have hS1 : AtlasSame O1_C.OY O1_C.phiY (O1_C.Q 0 (O1_C.modPatch a).1 (O1_C.modPatch a).2 q1)
        (O1_E.Q 0 (O1_E.modPatch a).1 (O1_E.modPatch a).2 q1) := by
      rw [hMP1]; exact h3m3a_same_trans hA1C (h3m3a_same_symm hA1C ha'S)
        (h3m3a_same_symm hA1C ⟨(hR1CE.2.1 _ a').1 ha', (hR1CE.2.2.2.2.2.2.1 _ a' _ ha').1.symm⟩)
    rcases hMp _ _ hM with ⟨p0, hp0S, hp0V, hp0F⟩
    exact ⟨p0, h3m3a_same_trans hA1C hS1 hp0S, hp0V, hEb0 ▸ hp0F⟩
  have hDsrc : ∀ a b, opCompModDsrc O1_E O2_C hE a b ⊆ opCompModDsrc O1_C O2_C cC.affHom a b := fun a b pt hpt => by
    have hMP1 : O1_C.modPatch a = O1_E.modPatch a := (hR1CE.1 a).1.symm
    have hSym := h3m3a_same_symm hA1C (((hR1CE.2.2.2.2.1.self_of_nhds) _ _ pt.1).2 a hpt.2.1).1
    set yE := atlasCoord O1_E.phiY (O1_E.Q 0 (O1_E.modPatch a).1 (O1_E.modPatch a).2 pt.1) a
    have hSym2 : atlasCoord O1_C.phiY (O1_C.Q 0 (O1_E.modPatch a).1 (O1_E.modPatch a).2 pt.1) a = yE := by
      simpa [atlasCoord, id_eq] using hSym.2
    rcases hMp _ _ ⟨(a, yE), h3m3a_same_refl (h3m3a_at hO1E) (hVs a hpt.2.2.1).1, hpt.2.2.1, h3m3a_in_coord hpt.2.2.2.1⟩ with
      ⟨p0, hp0S, hp0V, hp0F⟩
    have hSF := h3m3a_same_trans hA2C (hArrC.2.2.2.2.2.2.1.1 (a, yE) p0 (hVs a hpt.2.2.1).2 hp0V hp0S) hp0F
    have hSF2 : atlasCoord O2_C.phiY (cC.affHom.f (a, yE)) b = atlasCoord O2_C.phiY (hE.f (a, yE)) b := hSF.2
    exact ⟨((hR1CE.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds).1 a) hpt.1, by rw [hMP1]; exact hSym.1,
      by rw [hMP1, hSym2]; exact (hVs a hpt.2.2.1).2, by rw [hMP1, hSym2]; exact hSF.1,
      by rw [hMP1, hSym2, hSF2, ← hU]; exact (hDt a b _ hpt.2.2.2.2).1⟩
  have hDtgt : ∀ a b, opCompModDtgt O1_E O2_C hE a b ⊆ opCompModDtgt O1_C O2_C cC.affHom a b := fun a b pt' hpt' =>
    ⟨hEb0 ▸ hpt'.1, hEb0 ▸ hpt'.2.1, (hDt a b _ (hEb0 ▸ hpt'.2.2)).1⟩
  have hDtgtV2 : ∀ a b, opCompModDtgtV2 O1_E O2_C hE a b ⊆ opCompModDtgtV2 O1_C O2_C cC.affHom a b := fun a b pt' ⟨h1, q, hq, hM⟩ =>
    ⟨hDtgt a b h1, q, hDsrc a b hq, hMapsQ a b q pt'.1 hM⟩
  have hDsrcV2 : ∀ a b, opCompModDsrcV2 O1_E O2_C hE a b ⊆ opCompModDsrcV2 O1_C O2_C cC.affHom a b := fun a b pt ⟨h1, q', hq', hM⟩ =>
    ⟨hDsrc a b h1, q', hDtgt a b hq', hMapsQ a b pt.1 q' hM⟩
  refine ⟨hDt, hDov, hD3, fun a b Ws Wt hP => ⟨hP.1, hP.2.1, hP.2.2.1.trans (hDsrcV2 a b),
      hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1.trans (hDtgtV2 a b),
      fun pt' hpt' => let ⟨q1, hq1, hM⟩ := hP.2.2.2.2.2.2 pt' hpt'; ⟨q1, hq1, hMapsQ a b q1 pt'.1 hM⟩⟩,
    fun a1 a2 b1 b2 pt hpt => ⟨⟨hDtgt a1 b1 hpt.1.1, hpt.1.2.1, hpt.1.2.2.1, hEb0 ▸ hpt.1.2.2.2.1,
      hDtgt a2 b2 hpt.1.2.2.2.2.1, hDov a1 a2 b1 b2 _ (hEb0 ▸ hpt.1.2.2.2.2.2)⟩,
      hDtgtV2 a1 b1 hpt.2.1, hDtgtV2 a2 b2 hpt.2.2⟩⟩

/-! ### Section 5: Clause (4) — Same-`(kOp, TOp, FMod, spin)` Moving 2-Isomorphism -/

private lemma h3m3a_f1ZAdjoint_one (hf1 : T_f_1_local_model_v1) : f1ZAdjoint 0 f1ZOne = f1ZOne := by
  funext d y p; unfold f1ZAdjoint f1ToDrop f1ZOne f1OfDrop
  by_cases hd : d ≤ 0
  · simp only [hd, ↓reduceIte]
    have hTo : (fun (r : ℕ) (y' p' : F1Coord) =>
        if (0 : ℤ) - (r : ℤ) ≤ 0 then f1DropOne (0 - (0 - (r : ℤ))).toNat y' p' else 0) = f1DropOne := by
      funext r y' p'; simp
    rw [hTo]; exact hf1.2.2.2.2.2.2.2.2.2.1.2.2.2.2 (0 - d).toNat (y, p)
  · simp [hd]

private lemma h3m3a_iso_same_kTF (hf1 : T_f_1_local_model_v1)
    (hh3m1 : T_j_6e_h3m1_moving_domain_restr_and_shadow_v1)
    {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {cA cB : OpPhysicalComparison ι κ}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => cA.affHom.base 0) rt)
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hSky2 : h4HasLocalSkyModuleDataV1 O2 (cA.affHom.base 0))
    (hB0 : cB.affHom.base 0 = cA.affHom.base 0) (hSpin : cB.spin = cA.spin)
    (hk : cB.kOp = cA.kOp) (hT : cB.TOp = cA.TOp) (hF : cB.FMod = cA.FMod)
    (hcA : IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi cA Cs Ct)
    (hArrB : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi cB.affHom cB.spin)
    (hCovBS : ∀ a b z i, AtlasInChart O1.OY (O1.Q 0 a b z) i → atlasCoord O1.phiY (O1.Q 0 a b z) i ∈ cB.affHom.Vsrc i)
    (hCovBT : ∀ a b z j, AtlasInChart O2.OY (O2.Q (cA.affHom.base 0) a b z) j → atlasCoord O2.phiY (O2.Q (cA.affHom.base 0) a b z) j ∈ cB.affHom.Vtgt j)
    (hInvB : ∀ a b z, ∃ a' b' z', AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY cB.affHom.Vtgt cB.affHom.fInv
      (O2.Q (cA.affHom.base 0) a b z) (O1.Q 0 a' b' z'))
    (hGerm : CalibratedAffineComparisonGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) cA.affHom cB.affHom) :
    OpPhysicalHomEquivV2 O1 O2 cA cB := by
  have hA1 := h3m3a_at hO1; have hA2 := h3m3a_at hO2
  rcases hh3m1.2.1 hO1 hO2 hSky2 rfl hB0 hcA.1 (hSpin ▸ hArrB) hcA.2.2.1 hCovBS
      (fun a b z j hj => (hcA.2.2.2.1 a b z j hj).1) hCovBT hInvB hGerm with
    ⟨W_tgt, hW_tgtO, hW_tgtCov, hW_tgtEq⟩
  let W_op : ι → κ → Set F1PhasePt := fun i j =>
    (opCompDtgt O1 O2 cB.affHom i j ∩
      {q | atlasCoord O1.phiY (cB.affHom.fInv (j, f1PhaseToContact q)) i ∈ cA.affHom.Vsrc i ∩ cB.affHom.Vsrc i}) ∩
      f1PhaseToContact ⁻¹' W_tgt j
  have hAdj1 := h3m3a_f1ZAdjoint_one hf1
  have hW_oc : ∀ i j, IsOpen (W_op i j) ∧ f1IsConic (W_op i j) := by
    intro i j
    have hP2c := h3m3a_contOn_p2c (fun q (hq : q ∈ O2.UOp j) => (hO2.2.2.2.2.1 j).1 hq)
    have hInvOC := h3m3a_atlasMap_open_cont hA1 (fun k => (hArrB.2.2.2.2.2.1.1 k).1) hArrB.2.2.2.2.2.2.2.1 j i
    have hS1a : IsOpen (O2.UOp j ∩ f1PhaseToContact ⁻¹' {w | w ∈ cB.affHom.Vtgt j ∧ AtlasInChart O1.OY (cB.affHom.fInv (j, w)) i}) :=
      hP2c.isOpen_inter_preimage (hO2.1.1 j).1 hInvOC.1
    have hC1 : ContinuousOn (fun q => atlasCoord O1.phiY (cB.affHom.fInv (j, f1PhaseToContact q)) i)
        (O2.UOp j ∩ f1PhaseToContact ⁻¹' {w | w ∈ cB.affHom.Vtgt j ∧ AtlasInChart O1.OY (cB.affHom.fInv (j, w)) i}) :=
      hInvOC.2.comp (hP2c.mono Set.inter_subset_left) (fun _ h => h.2)
    let S1 := (O2.UOp j ∩ f1PhaseToContact ⁻¹' {w | w ∈ cB.affHom.Vtgt j ∧ AtlasInChart O1.OY (cB.affHom.fInv (j, w)) i}) ∩
      (fun q => atlasCoord O1.phiY (cB.affHom.fInv (j, f1PhaseToContact q)) i) ⁻¹' (cA.affHom.Vsrc i ∩ cB.affHom.Vsrc i)
    have hS1o : IsOpen S1 := hC1.isOpen_inter_preimage hS1a ((hcA.1.2.2.2.2.1.1 i).1.inter (hArrB.2.2.2.2.1.1 i).1)
    have hMapsU : MapsTo (fun q => atlasCoord O1.phiY (cB.affHom.fInv (j, f1PhaseToContact q)) i) S1
        {y | y ∈ cB.affHom.Vsrc i ∧ AtlasInChart O2.OY (cB.affHom.f (i, y)) j} := by
      intro q hq
      have hM : AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY cB.affHom.Vtgt cB.affHom.fInv (j, f1PhaseToContact q)
          (i, atlasCoord O1.phiY (cB.affHom.fInv (j, f1PhaseToContact q)) i) :=
        ⟨(j, f1PhaseToContact q), h3m3a_same_refl hA2 ((hArrB.2.2.2.2.2.1.1 j).2 hq.1.2.1),
          hq.1.2.1, h3m3a_in_coord hq.1.2.2⟩
      rcases hArrB.2.2.2.2.2.2.2.2.2.1 _ _ hM with ⟨p0, hp0S, hp0V, hp0F⟩
      exact ⟨hq.2.2, (h3m3a_same_trans hA2 (hArrB.2.2.2.2.2.2.1.1 _ p0 hq.2.2 hp0V hp0S) hp0F).1⟩
    have hContPh : ContinuousOn (opCompPhaseMap O1 cB.affHom i j) S1 :=
      h3m3a_cont_c2p.comp_continuousOn ((hC1.mono Set.inter_subset_left).prodMk
        (((hArrB.2.2.2.2.2.2.2.2.2.2.1 i j).1.continuousOn.comp (hC1.mono Set.inter_subset_left) hMapsU).mul
          ((continuous_apply 0).comp continuous_snd).continuousOn))
    have hEq1 : opCompDtgt O1 O2 cB.affHom i j ∩
        {q | atlasCoord O1.phiY (cB.affHom.fInv (j, f1PhaseToContact q)) i ∈ cA.affHom.Vsrc i ∩ cB.affHom.Vsrc i} =
        S1 ∩ opCompPhaseMap O1 cB.affHom i j ⁻¹' O1.UOp i := by
      ext q; simp [opCompDtgt, S1, and_assoc, and_left_comm, and_comm]
    have hO1' : IsOpen (opCompDtgt O1 O2 cB.affHom i j ∩
        {q | atlasCoord O1.phiY (cB.affHom.fInv (j, f1PhaseToContact q)) i ∈ cA.affHom.Vsrc i ∩ cB.affHom.Vsrc i}) := by
      rw [hEq1]; exact hContPh.isOpen_inter_preimage hS1o (hO1.1.1 i).1
    refine ⟨(hP2c.mono fun _ h => h.1.1).isOpen_inter_preimage hO1' (hW_tgtO j).1,
      fun q hq s hs => by
        have hP2cS := h3m3a_p2c_scale q hs
        have hPhS : opCompPhaseMap O1 cB.affHom i j (q.1, s • q.2) =
            ((opCompPhaseMap O1 cB.affHom i j q).1, s • (opCompPhaseMap O1 cB.affHom i j q).2) := by
          ext k <;> (fin_cases k <;> simp [opCompPhaseMap, f1ContactToPhase, hP2cS] <;> ring)
        exact ⟨⟨⟨(hO2.1.1 j).2 q hq.1.1.1 s hs, by rw [hP2cS]; exact hq.1.1.2.1,
          by rw [hP2cS]; exact hq.1.1.2.2.1, by rw [hPhS]; exact (hO1.1.1 i).2 _ hq.1.1.2.2.2 s hs⟩,
          by change atlasCoord O1.phiY (cB.affHom.fInv (j, f1PhaseToContact (q.1, s • q.2))) i ∈
               cA.affHom.Vsrc i ∩ cB.affHom.Vsrc i
             rw [hP2cS]; exact hq.1.2⟩,
          by change f1PhaseToContact (q.1, s • q.2) ∈ W_tgt j; rw [hP2cS]; exact hq.2⟩⟩
  have hW_subA : ∀ i j q, q ∈ W_op i j →
      q ∈ opCompDtgt O1 O2 cA.affHom i j ∧ opCompPhaseMap O1 cA.affHom i j q = opCompPhaseMap O1 cB.affHom i j q := by
    intro i j q hq
    rcases hW_tgtEq i j (f1PhaseToContact q) hq.2 hq.1.1.2.2.1 hq.1.2.1 hq.1.2.2 with ⟨hInA, hCeq, hUeq⟩
    have hPhEq : opCompPhaseMap O1 cA.affHom i j q = opCompPhaseMap O1 cB.affHom i j q := by
      simp only [opCompPhaseMap, hCeq, hUeq]
    exact ⟨⟨hq.1.1.1, ((hW_tgtO j).2 hq.2).1, hInA, hPhEq ▸ hq.1.1.2.2.2⟩, hPhEq⟩
  refine ⟨fun _ _ => f1ZOne, ⟨hGerm, hSpin.symm⟩, W_op,
    fun i j => ⟨(hW_oc i j).1, (hW_oc i j).2, fun q hq => ⟨(hW_subA i j q hq).1, hq.1.1⟩,
      fun q hq => (hW_subA i j q hq).2⟩,
    fun i j ab1 ab2 z ab1' ab2' z' t' ht' hp hp' hpA hpB hp'A hp'B hMA hMB => by
      have hSky1 := (h3m3a_sky0 hO1).choose_spec.2.2.2 0 (mem_of_mem_nhds (h3m3a_sky0 hO1).choose_spec.1)
      have hSky2At := hSky2.choose_spec.2.2.2 (cA.affHom.base 0) (mem_of_mem_nhds hSky2.choose_spec.1)
      have hM' : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY cB.affHom.Vsrc cB.affHom.f
          (i, atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i) (j, atlasCoord O2.phiY (O2.Q (cA.affHom.base 0) ab1' ab2' z') j) := by
        rcases hMB with ⟨p0, h1, h2, h3⟩
        exact ⟨p0, h3m3a_same_trans hA1 (h3m3a_same_symm hA1 (h3m3a_in_coord hp)) h1, h2,
          h3m3a_same_trans hA2 h3 (h3m3a_in_coord hp')⟩
      rcases hArrB.2.2.2.2.2.2.2.2.1 _ _ hM' with ⟨q0, hq0S, hq0V, hq0I⟩
      have hS := h3m3a_same_trans hA1 (hArrB.2.2.2.2.2.2.2.1.1 _ q0 hp'B hq0V hq0S) hq0I
      have hInF : AtlasInChart O2.OY (cB.affHom.f (i, atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i)) j := by
        rcases hM' with ⟨p0, h1, h2, h3⟩; exact (h3m3a_same_trans hA2 (hArrB.2.2.2.2.2.2.1.1 _ p0 hpB h2 h1) h3).1
      have hUnz := (hArrB.2.2.2.2.2.2.2.2.2.2.2.1 i _ j hpB hInF).1
      have hS2 : atlasCoord O1.phiY (cB.affHom.fInv (j, atlasCoord O2.phiY (O2.Q (cA.affHom.base 0) ab1' ab2' z') j)) i =
          atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i := hS.2
      have hPh : opCompPhaseMap O1 cB.affHom i j (f1ContactToPhase (atlasCoord O2.phiY (O2.Q (cA.affHom.base 0) ab1' ab2' z') j) t') =
          f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i) (cB.affHom.unit i j (atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i) * t') := by
        unfold opCompPhaseMap; dsimp only; rw [h3m3a_p2c_c2p _ ht', hS2]; rfl
      refine ⟨⟨⟨(hSky2At.2.1 ab1' ab2' z' t' ht').1 j hp', by rw [h3m3a_p2c_c2p _ ht']; exact hp'B,
        by rw [h3m3a_p2c_c2p _ ht']; exact hS.1,
        by rw [hPh]; exact (hSky1.2.1 ab1 ab2 z _ (mul_ne_zero hUnz ht')).1 i hp⟩, ?_⟩, ?_⟩
      · change atlasCoord O1.phiY (cB.affHom.fInv (j, f1PhaseToContact _)) i ∈ cA.affHom.Vsrc i ∩ cB.affHom.Vsrc i
        rw [h3m3a_p2c_c2p _ ht', hS2]; exact ⟨hpA, hpB⟩
      · change f1PhaseToContact _ ∈ W_tgt j; rw [h3m3a_p2c_c2p _ ht']; exact hW_tgtCov ab1' ab2' z' j hp',
    fun i j => by
      have hf1_6 := hf1.2.2.2.2.2.2.2.2.2.2.1
      have hf1_7 := hf1.2.2.2.2.2.2.2.2.2.2.2
      have hOneAn := hf1_6.2.1 (W_op i j) (hW_oc i j).1 (hW_oc i j).2
      refine ⟨hOneAn,
        ⟨fun d hd _ _ => by simp [f1ZOne, f1OfDrop, hd], fun _ _ => by simp [f1ZOne, f1OfDrop, f1DropOne]⟩,
        fun d q hq => by rw [hAdj1]; exact hf1_7.2.2.2.1 (W_op i j) 0 f1ZOne hOneAn d q hq,
        fun d q hq => by rw [hAdj1]; exact hf1_7.2.2.2.2.1 (W_op i j) 0 f1ZOne hOneAn d q hq,
        fun Vs Vt h1 h2 h3 h4 h5 h6 h7 _ m A hA d q hq => by
          rw [hk, hAdj1]
          have hAnA : f1ZIsAnalytic m Vt (cA.kOp i j A) :=
            ((hcA.2.2.2.2.1 i j Vs Vt h1 h2 h3 h4 h5 (h6.trans fun q' hq' => (hW_subA i j q' hq').1) h7).2.2.2.2.1 m A hA).1
          have hL := hf1_7.2.2.2.1 Vt m (cA.kOp i j A) hAnA
          have hR := hf1_7.2.2.2.2.1 Vt m (f1ZProd 0 m f1ZOne (cA.kOp i j A))
            (by simpa using hf1_6.2.2.2.2.2.2.2.1 Vt 0 m f1ZOne (cA.kOp i j A) (h3m3a_sym_mono hOneAn h4 h5 h6) hAnA)
          exact (hL d q hq).symm.trans (hR d q hq).symm,
        fun Ws Wt hPA _ hSub d v hv => by
          rw [hF]
          have hvT : opModIsAnalytic d Wt (cA.FMod i j v) := ((hcA.2.2.2.2.2.2.2.1 i j).1 Ws Wt hPA).2.2.2 d v hv
          have hLift : OpModDomLiftsInto O2 (cA.affHom.base 0) j (W_op i j) Wt :=
            ⟨(hW_oc i j).1, (hW_oc i j).2, fun _ hq => hq.1.1.1, hPA.2.2.2.1, hPA.2.2.2.2.1,
             fun _ hpt => (hPA.2.2.2.2.2.1 hpt).1.1, fun pt hpt => ⟨(hPA.2.2.2.2.2.1 hpt).1.2.1, (hSub hpt).2⟩⟩
          exact fun d' pt hpt => ((h3m3a_modAt hSky2).2.2.2.2.2.2.1 j (W_op i j) Wt d _ hLift hvT d' pt hpt).symm⟩,
    fun i1 i2 j1 j2 d q hq => by
      rw [hT]
      have hf1_7 := hf1.2.2.2.2.2.2.2.2.2.2.2
      have hAnT := (hcA.2.2.2.2.2.1 i1 i2 j1 j2).1
      have hDov := hq.1.1
      have hPhi1 : f1ZEqOn (O2.OOp j1 j2) (O2.phiOp j1 j2 f1ZOne) f1ZOne :=
        (hO2.2.1 j1 j2 (O2.UOp j2) (O2.OOp j1 j2) (hO2.1.1 j2).1 (hO2.1.1 j2).2 Subset.rfl
          (hO2.1.2.1 j1 j2).1 (hO2.1.2.1 j1 j2).2.1 Subset.rfl
          (fun _ h => (hO2.1.2.1 j2 j1).2.2 ((hO2.2.2.2.2.2.1 j1 j2).2 h))).2.1
      have hR := hf1_7.2.2.2.2.1 (opCompDov O1 O2 cA.affHom i1 i2 j1 j2) 0
        (cA.TOp i1 i2 j1 j2) hAnT d q hDov
      have hL := hf1_7.2.2.2.1 (opCompDov O1 O2 cA.affHom i1 i2 j1 j2) 0
        (cA.TOp i1 i2 j1 j2) hAnT d q hDov
      have hCong := hf1_7.1 (opCompDov O1 O2 cA.affHom i1 i2 j1 j2) hAnT.2.1 0 0
        (cA.TOp i1 i2 j1 j2) (cA.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 f1ZOne) f1ZOne
        (fun _ _ _ => rfl) (fun d' q' hq' => hPhi1 d' q' hq'.1) d q hDov
      exact hCong.trans (hR.trans hL.symm)⟩

/-! ### Section 6: Main Theorem -/

theorem S_j_6e_h3m3a_moving_ref_eval_and_iso_v1_v1
    (hf1 : T_f_1_local_model_v1)
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hh3m1 : T_j_6e_h3m1_moving_domain_restr_and_shadow_v1) :
    T_j_6e_h3m3a_moving_ref_eval_and_iso_v1 :=
  ⟨fun hO hOA hOC hRefAC hSkyA hSkyC hNearA hNearC hTAt hTAi hTAc =>
     h3m3a_near_mid_of_to hO hOA hOC hRefAC hSkyA hSkyC hNearA hNearC hTAt hTAi hTAc,
   fun hO1 hO2 hO1' hO2' hR1 hR2 hFV hFF hFc hTV hTI hTc hhO hh _ hWMaps hWUnit _ _ _ _ _ _ hyV hwV hwTo hyW hy0V hSame0 =>
     h3m3a_ref_comp_eval hAffGerm hO1 hO2 hO1' hO2' hR1 hR2 hFV hFF hFc hTV hTI hTc hhO hh hWMaps hWUnit hyV hwV hwTo hyW hy0V hSame0,
   fun hO1C hO1E hO2C hR1CE hArrC hEb hVs hVt hFI hMp hU =>
     h3m3a_src_id_restr_facts hO1C hO1E hO2C hR1CE hArrC hEb hVs hVt hFI hMp hU,
   fun Cs Ct => h3m3a_iso_same_kTF hf1 hh3m1 Cs Ct⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
