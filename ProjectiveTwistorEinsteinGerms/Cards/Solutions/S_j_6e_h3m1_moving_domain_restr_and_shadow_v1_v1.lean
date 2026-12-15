module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_faithfulness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m1_moving_domain_restr_and_shadow_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Basic Atlas, Sky, and Phase Utilities -/

private lemma h3m1_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h3m1_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloAtlas 5 O.UY O.OY O.phiY := (h3m1_cal hO).1.1

private lemma h3m1_locMod {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleV2 O := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h3m1_sky0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W1, hW1n, hW1o, hW1cov⟩
  rcases (h3m1_cal hO).1.2.2.1 with ⟨W2, hW2n, hW2hol⟩
  rcases h3m1_locMod hO with ⟨W3, hW3n, hW3o, hW3mod, _⟩
  rcases _root_.mem_nhds_iff.mp (Filter.inter_mem hW2n (h3m1_cal hO).1.2.2.2) with ⟨W4, hW4s, hW4o, h04⟩
  exact ⟨W1 ∩ W3 ∩ W4, Filter.inter_mem (Filter.inter_mem hW1n hW3n) (hW4o.mem_nhds h04),
    (hW1o.inter hW3o).inter hW4o, fun ab1 ab2 y hy => hW2hol ab1 ab2 y ⟨(hW4s hy.1.2).1, hy.2⟩,
    fun x hx => ⟨(hW4s hx.2).2, hW1cov x hx.1.1, hW3mod x hx.1.2⟩⟩

private lemma h3m1_modAt {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hSky : h4HasLocalSkyModuleDataV1 O x) : OpIsLocallyStandardModuleAtV2 O x := by
  rcases hSky with ⟨W, hWn, _, _, hW⟩
  exact (hW x (mem_of_mem_nhds hWn)).2.2

private lemma h3m1_same_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p : ι × P9Pt} (hp : p.2 ∈ U p.1) :
    AtlasSame O φ p p :=
  ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩

private lemma h3m1_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h3m1_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨h.1, by rw [← h.2, h1.2, h2.2]⟩

private lemma h3m1_in_coord {ι : Type} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    {p : ι × P9Pt} {i : ι} (h : AtlasInChart O p i) : AtlasSame O φ p (i, atlasCoord φ p i) :=
  ⟨h, rfl⟩

private lemma h3m1_cY_ne_zero {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) (y : P9Pt) (hy : y ∈ O.OY i j) :
    O.cY i j y ≠ 0 := by
  intro h0
  have h := (h3m1_cal hO).1.2.1.1.2.2 i j i y hy ((h3m1_at hO).2.2.2.2.1 i j hy)
  have h1 : O.cY i i y = 1 := (h3m1_cal hO).1.2.1.1.2.1 i y (((h3m1_at hO).2.1 i j).2 hy)
  dsimp only [opToCalibratedAffine] at h; rw [h0, mul_zero, h1] at h; exact one_ne_zero h.symm

private lemma h3m1_conic_sector {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i : ι) :
    ∀ q ∈ O.UOp i, q.2 0 ≠ 0 := fun _ hq => (hO.2.2.2.2.1 i).1 hq

private lemma h3m1_sym_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hO : IsOpen V) (hC : f1IsConic V) (hSub : V ⊆ U) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hSub hq), hO, hC,
   fun r => ⟨(hP.2.2.2.1 r).1.mono hSub, fun q hq s hs => (hP.2.2.2.1 r).2 q (hSub hq) s hs⟩,
   fun K hK hKsub => hP.2.2.2.2 K hK (hKsub.trans hSub)⟩

private lemma h3m1_p2c_c2p (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext k; fin_cases k <;> simp [f1PhaseToContact, f1ContactToPhase, ht]

private lemma h3m1_p2c_scale (q : F1PhasePt) {s : ℂ} (hs : s ≠ 0) :
    f1PhaseToContact (q.1, s • q.2) = f1PhaseToContact q := by
  funext k; fin_cases k <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hs]

private lemma h3m1_cont_c2p : Continuous (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2) := by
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

private lemma h3m1_contOn_p2c {S : Set F1PhasePt} (hS : ∀ q ∈ S, q.2 0 ≠ 0) :
    ContinuousOn f1PhaseToContact S := by
  refine continuousOn_pi.mpr fun k => ?_; fin_cases k
  · exact ((continuous_apply 0).comp continuous_fst).continuousOn
  · exact ((continuous_apply 1).comp continuous_fst).continuousOn
  · exact (((continuous_apply 1).comp continuous_snd).continuousOn).div
      (((continuous_apply 0).comp continuous_snd).continuousOn) hS
  · exact (((continuous_apply 2).comp continuous_snd).continuousOn).div
      (((continuous_apply 0).comp continuous_snd).continuousOn) hS
  · exact ((continuous_apply 2).comp continuous_fst).continuousOn

private lemma h3m1_symp_contOn {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) :
    ContinuousOn (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.OOp i j) := by
  have hP2c := h3m1_contOn_p2c (fun q (hq : q ∈ O.OOp i j) =>
    h3m1_conic_sector hO i q ((hO.1.2.1 i j).2.2 hq))
  have hMaps : MapsTo f1PhaseToContact (O.OOp i j) (O.OY i j) := (hO.2.2.2.2.2.1 i j).1
  have hPhi := ((h3m1_at hO).2.2.2.1 i j).continuousOn.comp hP2c hMaps
  have hc := ((h3m1_cal hO).1.2.1.1.1 i j).continuousOn.comp hP2c hMaps
  have hcNz : ∀ q ∈ O.OOp i j, O.cY i j (f1PhaseToContact q) ≠ 0 :=
    fun q hq => h3m1_cY_ne_zero hO i j _ (hMaps hq)
  exact h3m1_cont_c2p.comp_continuousOn
    (hPhi.prodMk ((hc.inv₀ hcNz).mul ((continuous_apply 0).comp continuous_snd).continuousOn))

private lemma h3m1_p1p1_same_Q {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hSky : h4HasLocalSkyModuleDataV1 O x)
    {a1 b1 a2 b2 : Bool} {z1 z2 : ℂ × ℂ} (hP : P1P1Same a1 b1 z1 a2 b2 z2) :
    AtlasSame O.OY O.phiY (O.Q x a1 b1 z1) (O.Q x a2 b2 z2) :=
  (hSky.choose_spec.2.2.2 x (mem_of_mem_nhds hSky.choose_spec.1)).1.1 a1 b1 z1 a2 b2 z2 hP

private lemma h3m1_sky_self_in {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hSky : h4HasLocalSkyModuleDataV1 O x) (a b : Bool) (z : ℂ × ℂ) :
    AtlasInChart O.OY (O.Q x a b z) (O.Q x a b z).1 :=
  (h3m1_p1p1_same_Q hSky ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1

private lemma h3m1_atlasMap_open_cont {ι κ : Type}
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
    have hCont0 : ContinuousAt (fun y' => atlasCoord φ2 (f (i, y')) j0) y := hDiff.continuousAt
    have hIn0y : AtlasInChart O2 (f (i, y)) j0 := hIn0.self_of_nhds
    have hInO : atlasCoord φ2 (f (i, y)) j0 ∈ O2 j0 j :=
      (h3m1_same_trans hA2 (h3m1_same_symm hA2 (h3m1_in_coord hIn0y)) (h3m1_in_coord hIn)).1
    have hEv : ∀ᶠ y' in 𝓝 y, y' ∈ V1 i ∧ AtlasInChart O2 (f (i, y')) j0 ∧
        atlasCoord φ2 (f (i, y')) j0 ∈ O2 j0 j :=
      Filter.Eventually.and ((hV1 i).mem_nhds hy)
        (hIn0.and (hCont0.preimage_mem_nhds ((hA2.2.1 j0 j).1.mem_nhds hInO)))
    refine ⟨hEv.mono fun y' ⟨hy', h0', hO'⟩ =>
      ⟨hy', (h3m1_same_trans hA2 (h3m1_in_coord h0')
        (⟨hO', rfl⟩ : AtlasSame O2 φ2 (j0, atlasCoord φ2 (f (i, y')) j0)
          (j, φ2 j0 j (atlasCoord φ2 (f (i, y')) j0)))).1⟩, ?_⟩
    have hComp : ContinuousAt (fun y' => φ2 j0 j (atlasCoord φ2 (f (i, y')) j0)) y :=
      ContinuousAt.comp (g := φ2 j0 j) (f := fun y' => atlasCoord φ2 (f (i, y')) j0)
        ((hA2.2.2.2.1 j0 j).continuousOn.continuousAt ((hA2.2.1 j0 j).1.mem_nhds hInO)) hCont0
    exact hComp.congr (hEv.mono fun y' ⟨_, h0', hO'⟩ =>
      (hA2.2.2.2.2.2.2.1 (f (i, y')).1 j0 j (f (i, y')).2 h0' hO').2)
  exact ⟨isOpen_iff_mem_nhds.mpr fun y hy => (hLoc y hy.1 hy.2).1,
    fun y hy => (hLoc y hy.1 hy.2).2.continuousWithinAt⟩

private lemma h3m1_atlasIn_preimage_open {ι κ : Type}
    {U2 : κ → Set P9Pt} {O1 : ι → ι → Set P9Pt} {O2 : κ → κ → Set P9Pt}
    {φ1 : ι → ι → P9Pt → P9Pt} {φ2 : κ → κ → P9Pt → P9Pt}
    {V1 : ι → Set P9Pt} {V2 : κ → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hA2 : IsHoloAtlas 5 U2 O2 φ2) (hV1 : ∀ i, IsOpen (V1 i)) (hV2 : ∀ j, IsOpen (V2 j))
    (hMap : IsAtlasMapOn O1 φ1 O2 φ2 V1 f) (i : ι) :
    IsOpen {y | y ∈ V1 i ∧ AtlasIn O2 φ2 V2 (f (i, y))} := by
  refine isOpen_iff_mem_nhds.mpr fun y ⟨hy1, q, hqS, hqV⟩ => ?_
  have hOC := h3m1_atlasMap_open_cont hA2 hV1 hMap i q.1
  let W := {y' | y' ∈ V1 i ∧ AtlasInChart O2 (f (i, y')) q.1} ∩
    (fun y' => atlasCoord φ2 (f (i, y')) q.1) ⁻¹' V2 q.1
  have hWo : IsOpen W := hOC.2.isOpen_inter_preimage hOC.1 (hV2 q.1)
  have hyW : y ∈ W := ⟨⟨hy1, hqS.1⟩, by simpa [atlasCoord, hqS.2] using hqV⟩
  exact mem_nhds_iff.mpr ⟨W, fun y' hy' => ⟨hy'.1.1, (q.1, atlasCoord φ2 (f (i, y')) q.1),
    h3m1_in_coord hy'.1.2, hy'.2⟩, hWo, hyW⟩

private lemma h3m1_sky_atlasIn_nhds {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    {x0 : MPt} (hO : IsIndependentOperatorObjectV2 Lam O)
    (hSky : h4HasLocalSkyModuleDataV1 O x0) {V : ι → Set P9Pt}
    (hVo : ∀ i, IsOpen (V i))
    (hCov : ∀ a b z i, AtlasInChart O.OY (O.Q x0 a b z) i → atlasCoord O.phiY (O.Q x0 a b z) i ∈ V i) :
    ∀ᶠ x in 𝓝 x0, ∀ a b z, AtlasIn O.OY O.phiY V (O.Q x a b z) := by
  have hA := h3m1_at hO
  rcases hSky with ⟨W, hWn, hWo, hHol, hW⟩
  have hPerPatch : ∀ (ab1 ab2 : Bool), ∀ᶠ x in 𝓝 x0,
      ∀ z : ℂ × ℂ, ‖z.1‖ ≤ 1 → ‖z.2‖ ≤ 1 → AtlasIn O.OY O.phiY V (O.Q x ab1 ab2 z) := by
    intro ab1 ab2
    let K : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
    have hKc : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
    have hLoc : ∀ z ∈ K, ∃ (Ux : Set MPt) (Uz : Set (ℂ × ℂ)),
        IsOpen Ux ∧ x0 ∈ Ux ∧ IsOpen Uz ∧ z ∈ Uz ∧
        ∀ x ∈ Ux, ∀ z' ∈ Uz, AtlasIn O.OY O.phiY V (O.Q x ab1 ab2 z') := by
      intro z _
      rcases hHol ab1 ab2 (x0, z) ⟨mem_of_mem_nhds hWn, trivial⟩ with ⟨j, hIn, hDiff⟩
      have hV0 : atlasCoord O.phiY (O.Q x0 ab1 ab2 z) j ∈ V j := hCov ab1 ab2 z j hIn.self_of_nhds
      have hEv : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x0, z),
          AtlasInChart O.OY (O.Q p.1 ab1 ab2 p.2) j ∧
            atlasCoord O.phiY (O.Q p.1 ab1 ab2 p.2) j ∈ V j :=
        hIn.and (hDiff.continuousAt.preimage_mem_nhds ((hVo j).mem_nhds hV0))
      rcases mem_nhds_prod_iff.mp hEv with ⟨Ux0, hUx0, Uz0, hUz0, hProd⟩
      rcases _root_.mem_nhds_iff.mp hUx0 with ⟨Ux, hUxSub, hUxo, hxUx⟩
      rcases _root_.mem_nhds_iff.mp hUz0 with ⟨Uz, hUzSub, hUzo, hzUz⟩
      exact ⟨Ux, Uz, hUxo, hxUx, hUzo, hzUz, fun x hx z' hz' =>
        let hP := hProd (show (x, z') ∈ Ux0 ×ˢ Uz0 from ⟨hUxSub hx, hUzSub hz'⟩)
        ⟨(j, atlasCoord O.phiY (O.Q x ab1 ab2 z') j), h3m1_in_coord hP.1, hP.2⟩⟩
    choose Ux Uz hUxo hxUx hUzo hzUz hGood using hLoc
    rcases hKc.elim_finite_subcover (fun z : K => Uz z.1 z.2) (fun z => hUzo z.1 z.2)
        (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hzUz z hz⟩) with ⟨s, hs⟩
    let Uall : Set MPt := ⋂ z ∈ s, Ux z.1 z.2
    have hUall_o : IsOpen Uall := isOpen_biInter_finset fun z _ => hUxo z.1 z.2
    have hxUall : x0 ∈ Uall := Set.mem_biInter fun z _ => hxUx z.1 z.2
    filter_upwards [hUall_o.mem_nhds hxUall] with x hx z hz1 hz2
    have hzK : z ∈ K := ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hz1,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hz2⟩
    rcases Set.mem_iUnion₂.mp (hs hzK) with ⟨z0, hz0s, hzUz0⟩
    exact hGood z0.1 z0.2 x (Set.mem_iInter₂.mp hx z0 hz0s) z hzUz0
  have hAll4 : ∀ᶠ x in 𝓝 x0, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      ‖z.1‖ ≤ 1 → ‖z.2‖ ≤ 1 → AtlasIn O.OY O.phiY V (O.Q x ab1 ab2 z) := by
    filter_upwards [hPerPatch false false, hPerPatch false true, hPerPatch true false, hPerPatch true true] with
      x hff hft htf htt ab1 ab2 z hz1 hz2
    cases ab1 <;> cases ab2
    · exact hff z hz1 hz2
    · exact hft z hz1 hz2
    · exact htf z hz1 hz2
    · exact htt z hz1 hz2
  filter_upwards [hAll4, hWn] with x hx hxw ab1 ab2 z
  have hCompat := (hW x hxw).1.1
  by_cases h1 : ‖z.1‖ ≤ 1
  · by_cases h2 : ‖z.2‖ ≤ 1
    · exact hx ab1 ab2 z h1 h2
    · have hz20 : z.2 ≠ 0 := by intro h0; rw [h0, norm_zero] at h2; linarith
      have h2' : ‖z.2⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_not_ge h2)
      rcases hx ab1 (!ab2) (z.1, z.2⁻¹) h1 h2' with ⟨q, hqS, hqV⟩
      have hGlue : AtlasSame O.OY O.phiY (O.Q x ab1 ab2 z) (O.Q x ab1 (!ab2) (z.1, z.2⁻¹)) :=
        hCompat ab1 ab2 z ab1 (!ab2) (z.1, z.2⁻¹)
          ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨by cases ab2 <;> decide, hz20, rfl⟩⟩
      exact ⟨q, h3m1_same_trans hA hGlue hqS, hqV⟩
  · have hz10 : z.1 ≠ 0 := by intro h0; rw [h0, norm_zero] at h1; linarith
    have h1' : ‖z.1⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_not_ge h1)
    have hGlue1 : AtlasSame O.OY O.phiY (O.Q x ab1 ab2 z) (O.Q x (!ab1) ab2 (z.1⁻¹, z.2)) :=
      hCompat ab1 ab2 z (!ab1) ab2 (z.1⁻¹, z.2)
        ⟨Or.inr ⟨by cases ab1 <;> decide, hz10, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    by_cases h2 : ‖z.2‖ ≤ 1
    · rcases hx (!ab1) ab2 (z.1⁻¹, z.2) h1' h2 with ⟨q, hqS, hqV⟩
      exact ⟨q, h3m1_same_trans hA hGlue1 hqS, hqV⟩
    · have hz20 : z.2 ≠ 0 := by intro h0; rw [h0, norm_zero] at h2; linarith
      have h2' : ‖z.2⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_not_ge h2)
      rcases hx (!ab1) (!ab2) (z.1⁻¹, z.2⁻¹) h1' h2' with ⟨q, hqS, hqV⟩
      have hGlue2 : AtlasSame O.OY O.phiY (O.Q x (!ab1) ab2 (z.1⁻¹, z.2))
          (O.Q x (!ab1) (!ab2) (z.1⁻¹, z.2⁻¹)) :=
        hCompat (!ab1) ab2 (z.1⁻¹, z.2) (!ab1) (!ab2) (z.1⁻¹, z.2⁻¹)
          ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨by cases ab2 <;> decide, hz20, rfl⟩⟩
      exact ⟨q, h3m1_same_trans hA hGlue1 (h3m1_same_trans hA hGlue2 hqS), hqV⟩

/-! ### Section 2: Clause (1) — Moving Pure `(Vsrc, Vtgt)` Restriction and `OpPhysicalHomEquivV2` -/

private lemma h3m1_pure_domain_restr {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {c : OpPhysicalComparison ι κ}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2)
      (fun _ => c.affHom.base 0) rt)
    (V1 : ι → Set P9Pt) (V2 : κ → Set P9Pt)
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hSky2 : h4HasLocalSkyModuleDataV1 O2 (c.affHom.base 0))
    (hc : IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c Cs Ct)
    (hV1 : ∀ i, IsOpen (V1 i) ∧ V1 i ⊆ c.affHom.Vsrc i)
    (hV2 : ∀ j, IsOpen (V2 j) ∧ V2 j ⊆ c.affHom.Vtgt j)
    (hCov1 : ∀ a b z i, AtlasInChart O1.OY (O1.Q 0 a b z) i →
      atlasCoord O1.phiY (O1.Q 0 a b z) i ∈ V1 i)
    (hCov2 : ∀ a b z j, AtlasInChart O2.OY (O2.Q (c.affHom.base 0) a b z) j →
      atlasCoord O2.phiY (O2.Q (c.affHom.base 0) a b z) j ∈ V2 j) :
    ∃ (h' : CalibratedAffineHom ι κ) (hb : h'.base = c.affHom.base),
      h'.f = c.affHom.f ∧ h'.fInv = c.affHom.fInv ∧
      h'.unit = c.affHom.unit ∧ h'.shift = c.affHom.shift ∧
      (∀ i, h'.Vsrc i ⊆ V1 i) ∧ (∀ j, h'.Vtgt j ⊆ V2 j) ∧
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2)
        (h', c.spin) (c.affHom, c.spin) ∧
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi
        { c with affHom := h' } Cs
        ((congrFun hb.symm 0) ▸ Ct) := by
  have hA1 := h3m1_at hO1; have hA2 := h3m1_at hO2
  have hArr := hc.1
  let h := c.affHom
  have hMapF : IsAtlasMapOn O1.OY O1.phiY O2.OY O2.phiY V1 h.f :=
    ⟨fun p q hp hq => hArr.2.2.2.2.2.2.1.1 p q ((hV1 p.1).2 hp) ((hV1 q.1).2 hq),
     fun p hp => hArr.2.2.2.2.2.2.1.2 p ((hV1 p.1).2 hp)⟩
  have hMapI : IsAtlasMapOn O2.OY O2.phiY O1.OY O1.phiY V2 h.fInv :=
    ⟨fun p q hp hq => hArr.2.2.2.2.2.2.2.1.1 p q ((hV2 p.1).2 hp) ((hV2 q.1).2 hq),
     fun p hp => hArr.2.2.2.2.2.2.2.1.2 p ((hV2 p.1).2 hp)⟩
  let Vsrc' : ι → Set P9Pt := fun i => {y | y ∈ V1 i ∧ AtlasIn O2.OY O2.phiY V2 (h.f (i, y))}
  let Vtgt' : κ → Set P9Pt := fun j => {w | w ∈ V2 j ∧ AtlasIn O1.OY O1.phiY V1 (h.fInv (j, w))}
  let h' : CalibratedAffineHom ι κ := { h with Vsrc := Vsrc', Vtgt := Vtgt' }
  have hVs_o : ∀ i, IsOpen (Vsrc' i) := fun i =>
    h3m1_atlasIn_preimage_open hA2 (fun k => (hV1 k).1) (fun k => (hV2 k).1) hMapF i
  have hVt_o : ∀ j, IsOpen (Vtgt' j) := fun j =>
    h3m1_atlasIn_preimage_open hA1 (fun k => (hV2 k).1) (fun k => (hV1 k).1) hMapI j
  have hVs_sub : ∀ i, Vsrc' i ⊆ h.Vsrc i := fun i _ hy => (hV1 i).2 hy.1
  have hVt_sub : ∀ j, Vtgt' j ⊆ h.Vtgt j := fun j _ hw => (hV2 j).2 hw.1
  have hCov1' : ∀ a b z i, AtlasInChart O1.OY (O1.Q 0 a b z) i →
      atlasCoord O1.phiY (O1.Q 0 a b z) i ∈ Vsrc' i := by
    intro a b z i hi
    refine ⟨hCov1 a b z i hi, ?_⟩
    rcases hArr.2.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨r1, r2, hr⟩
    rcases (hr a b z).1 with ⟨p0, hp0S, hp0V, hp0F⟩
    have hSameF : AtlasSame O2.OY O2.phiY (h.f (i, atlasCoord O1.phiY (O1.Q 0 a b z) i))
        (O2.Q (h.base 0) (r1 a z.1).1 (r2 b z.2).1 ((r1 a z.1).2, (r2 b z.2).2)) :=
      h3m1_same_trans hA2 (hArr.2.2.2.2.2.2.1.1 _ p0 ((hV1 i).2 (hCov1 a b z i hi)) hp0V
        (h3m1_same_trans hA1 (h3m1_same_symm hA1 (h3m1_in_coord hi)) hp0S)) hp0F
    let q2 := O2.Q (h.base 0) (r1 a z.1).1 (r2 b z.2).1 ((r1 a z.1).2, (r2 b z.2).2)
    have hj : AtlasInChart O2.OY q2 q2.1 := h3m1_sky_self_in hSky2 _ _ _
    exact ⟨(q2.1, atlasCoord O2.phiY q2 q2.1),
      h3m1_same_trans hA2 hSameF (h3m1_in_coord hj), hCov2 _ _ _ q2.1 hj⟩
  have hCov2' : ∀ a b z j, AtlasInChart O2.OY (O2.Q (h.base 0) a b z) j →
      atlasCoord O2.phiY (O2.Q (h.base 0) a b z) j ∈ Vtgt' j := by
    intro a b z j hj
    refine ⟨hCov2 a b z j hj, ?_⟩
    rcases hc.2.2.2.2.2.2.2.2.2.2 with ⟨cover, hCover, _⟩
    rcases hCover a b z with ⟨R, _, w, hP1, hWin⟩
    have hMapR := (R.P.spec.2.2.2.2.2.2.2.1 ![w.1, w.2] (R.in_parent hWin)).2.2
    rcases hArr.2.2.2.2.2.2.2.2.1 _ _ hMapR with ⟨q0, hq0S, hq0V, hq0I⟩
    have hSameT : AtlasSame O2.OY O2.phiY (j, atlasCoord O2.phiY (O2.Q (h.base 0) a b z) j) q0 :=
      h3m1_same_trans hA2 (h3m1_same_symm hA2 (h3m1_in_coord hj))
        (h3m1_same_trans hA2 (h3m1_p1p1_same_Q hSky2 hP1) hq0S)
    have hSameI := h3m1_same_trans hA1
      (hArr.2.2.2.2.2.2.2.1.1 _ q0 ((hV2 j).2 (hCov2 a b z j hj)) hq0V hSameT) hq0I
    let p1 := O1.Q 0 (O1.modPatch R.P.i).1 (O1.modPatch R.P.i).2
      (R.P.angle ![w.1, w.2] 0, R.P.angle ![w.1, w.2] 1)
    have hi : AtlasInChart O1.OY p1 p1.1 := h3m1_sky_self_in (h3m1_sky0 hO1) _ _ _
    exact ⟨(p1.1, atlasCoord O1.phiY p1 p1.1),
      h3m1_same_trans hA1 hSameI (h3m1_in_coord hi), hCov1 _ _ _ p1.1 hi⟩
  have hNb1' : IsAtlasNbhd O1.UY O1.OY O1.phiY Vsrc' {p | ∃ a b z, p = O1.Q 0 a b z} :=
    ⟨fun i => ⟨hVs_o i, (hVs_sub i).trans (hArr.2.2.2.2.1.1 i).2⟩, by
      rintro p ⟨a, b, z, rfl⟩
      have hi := h3m1_sky_self_in (h3m1_sky0 hO1) a b z
      exact ⟨((O1.Q 0 a b z).1, atlasCoord O1.phiY (O1.Q 0 a b z) (O1.Q 0 a b z).1),
        h3m1_in_coord hi, hCov1' a b z _ hi⟩⟩
  have hNb2' : IsAtlasNbhd O2.UY O2.OY O2.phiY Vtgt' {q | ∃ a b z, q = O2.Q (h.base 0) a b z} :=
    ⟨fun j => ⟨hVt_o j, (hVt_sub j).trans (hArr.2.2.2.2.2.1.1 j).2⟩, by
      rintro q ⟨a, b, z, rfl⟩
      have hj := h3m1_sky_self_in hSky2 a b z
      exact ⟨((O2.Q (h.base 0) a b z).1, atlasCoord O2.phiY (O2.Q (h.base 0) a b z) (O2.Q (h.base 0) a b z).1),
        h3m1_in_coord hj, hCov2' a b z _ hj⟩⟩
  have hMapF' : IsAtlasMapOn O1.OY O1.phiY O2.OY O2.phiY Vsrc' h.f :=
    ⟨fun p q hp hq => hArr.2.2.2.2.2.2.1.1 p q (hVs_sub p.1 hp) (hVs_sub q.1 hq),
     fun p hp => hArr.2.2.2.2.2.2.1.2 p (hVs_sub p.1 hp)⟩
  have hMapI' : IsAtlasMapOn O2.OY O2.phiY O1.OY O1.phiY Vtgt' h.fInv :=
    ⟨fun p q hp hq => hArr.2.2.2.2.2.2.2.1.1 p q (hVt_sub p.1 hp) (hVt_sub q.1 hq),
     fun p hp => hArr.2.2.2.2.2.2.2.1.2 p (hVt_sub p.1 hp)⟩
  have hFwdInv : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY Vsrc' h.f p q →
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY Vtgt' h.fInv q p := by
    rintro p q ⟨p0, hp0S, hp0V, hp0F⟩
    rcases hp0V.2 with ⟨q0, hq0S, hq0V2⟩
    rcases hArr.2.2.2.2.2.2.2.2.1 p0 q0
        ⟨p0, h3m1_same_refl hA1 ((hArr.2.2.2.2.1.1 p0.1).2 (hVs_sub p0.1 hp0V)), hVs_sub p0.1 hp0V, hq0S⟩ with
      ⟨q1, hq1S, hq1V, hq1I⟩
    have hq0I : AtlasSame O1.OY O1.phiY (h.fInv q0) p0 :=
      h3m1_same_trans hA1 (hArr.2.2.2.2.2.2.2.1.1 q0 q1 ((hV2 q0.1).2 hq0V2) hq1V hq1S) hq1I
    exact ⟨q0, h3m1_same_trans hA2 (h3m1_same_symm hA2 hp0F) hq0S,
      ⟨hq0V2, p0, hq0I, hp0V.1⟩, h3m1_same_trans hA1 hq0I (h3m1_same_symm hA1 hp0S)⟩
  have hInvFwd : ∀ p q, AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY Vtgt' h.fInv q p →
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY Vsrc' h.f p q := by
    rintro p q ⟨q0, hq0S, hq0V, hq0I⟩
    rcases hq0V.2 with ⟨p0, hp0S, hp0V1⟩
    rcases hArr.2.2.2.2.2.2.2.2.2.1 p0 q0
        ⟨q0, h3m1_same_refl hA2 ((hArr.2.2.2.2.2.1.1 q0.1).2 (hVt_sub q0.1 hq0V)), hVt_sub q0.1 hq0V, hp0S⟩ with
      ⟨p1, hp1S, hp1V, hp1F⟩
    have hp0F : AtlasSame O2.OY O2.phiY (h.f p0) q0 :=
      h3m1_same_trans hA2 (hArr.2.2.2.2.2.2.1.1 p0 p1 ((hV1 p0.1).2 hp0V1) hp1V hp1S) hp1F
    exact ⟨p0, h3m1_same_trans hA1 (h3m1_same_symm hA1 hq0I) hp0S,
      ⟨hp0V1, q0, hp0F, hq0V.1⟩, h3m1_same_trans hA2 hp0F (h3m1_same_symm hA2 hq0S)⟩
  have hSkyNhds := h3m1_sky_atlasIn_nhds hO1 (h3m1_sky0 hO1) hVs_o hCov1'
  have hArr' : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho E phi psi h' c.spin := by
    refine ⟨hArr.1, hArr.2.1, hArr.2.2.1, hArr.2.2.2.1, hNb1', hNb2', hMapF', hMapI',
      hFwdInv, hInvFwd,
      fun i j => ⟨(hArr.2.2.2.2.2.2.2.2.2.2.1 i j).1.mono (fun _ hy => ⟨hVs_sub i hy.1, hy.2⟩),
        (hArr.2.2.2.2.2.2.2.2.2.2.1 i j).2.mono (fun _ hy => ⟨hVs_sub i hy.1, hy.2⟩)⟩,
      fun i y j hy hIn => hArr.2.2.2.2.2.2.2.2.2.2.2.1 i y j (hVs_sub i hy) hIn,
      fun i i2 j j2 y y2 hy hy2 => hArr.2.2.2.2.2.2.2.2.2.2.2.2.1 i i2 j j2 y y2 (hVs_sub i hy) (hVs_sub i2 hy2),
      ?_⟩
    filter_upwards [hArr.2.2.2.2.2.2.2.2.2.2.2.2.2, hSkyNhds] with x hx hInx
    rcases hx with ⟨r1, r2, hr⟩
    refine ⟨r1, r2, fun ab1 ab2 z => ?_⟩
    rcases hr ab1 ab2 z with ⟨hM, hTau⟩
    rcases hInx ab1 ab2 z with ⟨p0, hp0S, hp0V⟩
    rcases hM with ⟨p1, hp1S, hp1V, hp1F⟩
    refine ⟨⟨p0, hp0S, hp0V, h3m1_same_trans hA2
        (hArr.2.2.2.2.2.2.1.1 p0 p1 (hVs_sub p0.1 hp0V) hp1V
          (h3m1_same_trans hA1 (h3m1_same_symm hA1 hp0S) hp1S)) hp1F⟩,
      fun i j hi hy hInF hj => hTau i j hi (hVs_sub i hy) hInF hj⟩
  have hGermEq : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      (h', c.spin) (h, c.spin) := by
    refine ⟨⟨EventuallyEq.rfl, Vsrc', hNb1',
      fun p hp => ⟨hp, let ⟨p0, hp0S, hp0V⟩ := hp; ⟨p0, hp0S, hVs_sub p0.1 hp0V⟩⟩,
      fun p q hp => ⟨fun ⟨p0, hp0S, hp0V, hp0F⟩ => ⟨p0, hp0S, hVs_sub p0.1 hp0V, hp0F⟩,
        fun ⟨p1, hp1S, hp1V, hp1F⟩ => by
          rcases hp with ⟨p0, hp0S, hp0V⟩
          exact ⟨p0, hp0S, hp0V, h3m1_same_trans hA2
            (hArr.2.2.2.2.2.2.1.1 p0 p1 (hVs_sub p0.1 hp0V) hp1V
              (h3m1_same_trans hA1 (h3m1_same_symm hA1 hp0S) hp1S)) hp1F⟩⟩,
      fun i i2 j y y2 hy hy2 _ hSame hIn1 hIn2 => ?_⟩, rfl⟩
    have hCoc := hArr.2.2.2.2.2.2.2.2.2.2.2.2.1 i i2 j j y y2 (hVs_sub i hy) hy2 hSame hIn1 hIn2
    have hC1 : O2.cY j j (atlasCoord O2.phiY (h.f (i, y)) j) = 1 :=
      (h3m1_cal hO2).1.2.1.1.2.1 j _ ((hA2.2.1 j _).2 (hA2.2.2.2.2.1 _ j hIn1))
    have hA0 : O2.u1Shift j j (atlasCoord O2.phiY (h.f (i, y)) j) = 0 :=
      (h3m1_cal hO2).2.2.2.1.2.1 j _ ((hA2.2.1 j _).2 (hA2.2.2.2.2.1 _ j hIn1))
    dsimp only [opToCalibratedAffine] at hCoc ⊢
    rw [hC1, one_mul, inv_one, one_mul, hA0, add_zero] at hCoc
    exact hCoc
  have hDtgtEq : ∀ i j, opCompDtgt O1 O2 h' i j = opCompDtgt O1 O2 h i j ∩ f1PhaseToContact ⁻¹' Vtgt' j := by
    intro i j; ext q; constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, hVt_sub j h2, h3, h4⟩, h2⟩
    · rintro ⟨⟨h1, _, h3, h4⟩, h2⟩; exact ⟨h1, h2, h3, h4⟩
  have hDtgtSub : ∀ i j, opCompDtgt O1 O2 h' i j ⊆ opCompDtgt O1 O2 h i j := fun i j q hq =>
    ⟨hq.1, hVt_sub j hq.2.1, hq.2.2.1, hq.2.2.2⟩
  have hDovEq : ∀ i1 i2 j1 j2, opCompDov O1 O2 h' i1 i2 j1 j2 =
      (opCompDov O1 O2 h i1 i2 j1 j2 ∩ f1PhaseToContact ⁻¹' Vtgt' j1) ∩
        (fun q => O2.phiY j1 j2 (f1PhaseToContact q)) ⁻¹' Vtgt' j2 := by
    intro i1 i2 j1 j2; ext q; constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨⟨⟨h1, hVt_sub j1 h2, hVt_sub j2 h3, h4, h5, h6, h7⟩, h2⟩, h3⟩
    · rintro ⟨⟨⟨h1, _, _, h4, h5, h6, h7⟩, h2⟩, h3⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have hDovOC : ∀ i1 i2 j1 j2, IsOpen (opCompDov O1 O2 h' i1 i2 j1 j2) ∧
      f1IsConic (opCompDov O1 O2 h' i1 i2 j1 j2) := by
    intro i1 i2 j1 j2
    have hT := (hc.2.2.2.2.2.1 i1 i2 j1 j2).1
    have hP2c := h3m1_contOn_p2c (fun q (hq : q ∈ opCompDov O1 O2 h i1 i2 j1 j2) =>
      h3m1_conic_sector hO2 j1 q ((hO2.1.2.1 j1 j2).2.2 hq.1))
    have hO1' := hP2c.isOpen_inter_preimage hT.2.1 (hVt_o j1)
    have hPhi : ContinuousOn (fun q => O2.phiY j1 j2 (f1PhaseToContact q))
        (opCompDov O1 O2 h i1 i2 j1 j2 ∩ f1PhaseToContact ⁻¹' Vtgt' j1) :=
      (hA2.2.2.2.1 j1 j2).continuousOn.comp (hP2c.mono Set.inter_subset_left)
        (fun _ hq => (hO2.2.2.2.2.2.1 j1 j2).1 hq.1.1)
    rw [hDovEq i1 i2 j1 j2]
    refine ⟨hPhi.isOpen_inter_preimage hO1' (hVt_o j2), fun q hq s hs =>
      ⟨⟨hT.2.2.1 q hq.1.1 s hs,
        by show f1PhaseToContact (q.1, s • q.2) ∈ Vtgt' j1; rw [h3m1_p2c_scale q hs]; exact hq.1.2⟩,
       by show O2.phiY j1 j2 (f1PhaseToContact (q.1, s • q.2)) ∈ Vtgt' j2
          rw [h3m1_p2c_scale q hs]; exact hq.2⟩⟩
  have hDovSub : ∀ i1 i2 j1 j2, opCompDov O1 O2 h' i1 i2 j1 j2 ⊆ opCompDov O1 O2 h i1 i2 j1 j2 :=
    fun i1 i2 j1 j2 q hq =>
      ⟨hq.1, hVt_sub j1 hq.2.1, hVt_sub j2 hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2⟩
  have hD3Sub : ∀ i1 i2 i3 j1 j2 j3, opCompD3 O1 O2 h' i1 i2 i3 j1 j2 j3 ⊆ opCompD3 O1 O2 h i1 i2 i3 j1 j2 j3 :=
    fun i1 i2 i3 j1 j2 j3 q hq =>
      ⟨hq.1, hVt_sub j1 hq.2.1, hVt_sub j2 hq.2.2.1, hVt_sub j3 hq.2.2.2.1,
       hq.2.2.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2⟩
  have hMapsSub : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY Vsrc' h.f p q →
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p q :=
    fun _ _ ⟨p0, h1, h2, h3⟩ => ⟨p0, h1, hVs_sub p0.1 h2, h3⟩
  have hMapsQ : ∀ ab1 ab2 z1 ab1' ab2' z2,
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f (O1.Q 0 ab1 ab2 z1) (O2.Q (h.base 0) ab1' ab2' z2) →
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY Vsrc' h.f (O1.Q 0 ab1 ab2 z1) (O2.Q (h.base 0) ab1' ab2' z2) := by
    intro ab1 ab2 z1 ab1' ab2' z2 ⟨p1, hp1S, hp1V, hp1F⟩
    have hi := h3m1_sky_self_in (h3m1_sky0 hO1) ab1 ab2 z1
    let i := (O1.Q 0 ab1 ab2 z1).1
    refine ⟨(i, atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z1) i), h3m1_in_coord hi, hCov1' ab1 ab2 z1 i hi, ?_⟩
    exact h3m1_same_trans hA2
      (hArr.2.2.2.2.2.2.1.1 _ p1 (hVs_sub i (hCov1' ab1 ab2 z1 i hi)) hp1V
        (h3m1_same_trans hA1 (h3m1_same_symm hA1 (h3m1_in_coord hi)) hp1S)) hp1F
  have hModSrc1 : ∀ i j, opCompModDsrc O1 O2 h' i j ⊆ opCompModDsrc O1 O2 h i j :=
    fun i j pt hpt => ⟨hpt.1, hpt.2.1, hVs_sub i hpt.2.2.1, hpt.2.2.2.1, hDtgtSub i j hpt.2.2.2.2⟩
  have hModTgt1 : ∀ i j, opCompModDtgt O1 O2 h' i j ⊆ opCompModDtgt O1 O2 h i j :=
    fun i j pt hpt => ⟨hpt.1, hpt.2.1, hDtgtSub i j hpt.2.2⟩
  have hModSrcSub : ∀ i j, opCompModDsrcV2 O1 O2 h' i j ⊆ opCompModDsrcV2 O1 O2 h i j :=
    fun i j pt hpt => ⟨hModSrc1 i j hpt.1, let ⟨q', hq'D, hq'M⟩ := hpt.2; ⟨q', hModTgt1 i j hq'D, hMapsSub _ _ hq'M⟩⟩
  have hModTgtSub : ∀ i j, opCompModDtgtV2 O1 O2 h' i j ⊆ opCompModDtgtV2 O1 O2 h i j :=
    fun i j pt hpt => ⟨hModTgt1 i j hpt.1, let ⟨q, hqD, hqM⟩ := hpt.2; ⟨q, hModSrc1 i j hqD, hMapsSub _ _ hqM⟩⟩
  have hPairSub : ∀ i j Ws Wt, OpCompModPair O1 O2 h' i j Ws Wt → OpCompModPair O1 O2 h i j Ws Wt :=
    fun i j Ws Wt hP => ⟨hP.1, hP.2.1, hP.2.2.1.trans (hModSrcSub i j),
      hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1.trans (hModTgtSub i j),
      fun pt hpt => let ⟨q1, hq1, hM⟩ := hP.2.2.2.2.2.2 pt hpt; ⟨q1, hq1, hMapsSub _ _ hM⟩⟩
  have hBiPairSub : ∀ i j Ws Wt, OpCompModBiPair O1 O2 h' i j Ws Wt → OpCompModBiPair O1 O2 h i j Ws Wt :=
    fun i j Ws Wt hB => ⟨hPairSub i j Ws Wt hB.1, fun pt hpt =>
      let ⟨q2, hq2, hM⟩ := hB.2 pt hpt; ⟨q2, hq2, hMapsSub _ _ hM⟩⟩
  have hModOvSub : ∀ i1 i2 j1 j2, opCompModDovV2 O1 O2 h' i1 i2 j1 j2 ⊆ opCompModDovV2 O1 O2 h i1 i2 j1 j2 :=
    fun i1 i2 j1 j2 pt hpt =>
      ⟨⟨hModTgt1 i1 j1 hpt.1.1, hpt.1.2.1, hpt.1.2.2.1, hpt.1.2.2.2.1,
        hModTgt1 i2 j2 hpt.1.2.2.2.2.1, hDovSub i1 i2 j1 j2 hpt.1.2.2.2.2.2⟩,
       hModTgtSub i1 j1 hpt.2.1, hModTgtSub i2 j2 hpt.2.2⟩
  have hModTgtPhaseEq : ∀ i j pt, pt ∈ h4ModTgtPhaseAtV1 O1 O2 h 0 i j → pt ∈ h4ModTgtPhaseAtV1 O1 O2 h' 0 i j := by
    intro i j pt hpt
    have htNz := ((h3m1_modAt hSky2).2.1 j pt.1 pt.2).mp hpt.1 |>.1
    refine ⟨hpt.1, hpt.2.1, ?_⟩
    rw [hDtgtEq i j]
    exact ⟨hpt.2.2, by show f1PhaseToContact _ ∈ Vtgt' j; rw [h3m1_p2c_c2p _ htNz]; exact hCov2' _ _ _ j hpt.2.1⟩
  have hModSrcAtEq : ∀ i j pt, pt ∈ h4ModSrcAtV1 O1 O2 h 0 i j → pt ∈ h4ModSrcAtV1 O1 O2 h' 0 i j := by
    intro i j pt ⟨hPh, q2, hq2Ph, hq2M⟩
    have htNz := ((h3m1_modAt (h3m1_sky0 hO1)).2.1 i pt.1 pt.2).mp hPh.1 |>.1
    have hUnz := (hArr.2.2.2.2.2.2.2.2.2.2.2.1 i _ j hPh.2.2.1 hPh.2.2.2.1).1
    have hSameQ2 : AtlasSame O2.OY O2.phiY (j, atlasCoord O2.phiY (h.f (i, atlasCoord O1.phiY
        (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 pt.1) i)) j)
        (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q2) := by
      rcases hq2M with ⟨p0, hp0S, hp0V, hp0F⟩
      exact h3m1_same_trans hA2 (h3m1_same_symm hA2 (h3m1_in_coord hPh.2.2.2.1))
        (h3m1_same_trans hA2 (hArr.2.2.2.2.2.2.1.1 _ p0 hPh.2.2.1 hp0V
          (h3m1_same_trans hA1 (h3m1_same_symm hA1 (h3m1_in_coord hPh.2.1)) hp0S)) hp0F)
    have hCoordEq : atlasCoord O2.phiY (h.f (i, atlasCoord O1.phiY
        (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 pt.1) i)) j =
        atlasCoord O2.phiY (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q2) j := by
      have hS := h3m1_same_trans hA2 hSameQ2 (h3m1_in_coord hq2Ph.2.1)
      exact ((hA2.2.2.1 j).2 _ ((hA2.2.1 j _).2 hS.1)).symm.trans hS.2
    refine ⟨⟨hPh.1, hPh.2.1, hCov1' _ _ _ i hPh.2.1, hPh.2.2.2.1, ?_⟩,
      q2, hModTgtPhaseEq i j (q2, pt.2) hq2Ph, hMapsQ _ _ _ _ _ _ hq2M⟩
    rw [hDtgtEq i j]
    exact ⟨hPh.2.2.2.2, by
      show f1PhaseToContact _ ∈ Vtgt' j
      rw [h3m1_p2c_c2p _ (mul_ne_zero (inv_ne_zero hUnz) htNz), hCoordEq]
      exact hCov2' _ _ _ j hq2Ph.2.1⟩
  have hModTgtAtEq : ∀ i j pt, pt ∈ h4ModTgtAtV1 O1 O2 h 0 i j → pt ∈ h4ModTgtAtV1 O1 O2 h' 0 i j := by
    intro i j pt ⟨hPh, q1, hq1Ph, hq1M⟩
    have hSrc := hModSrcAtEq i j (q1, pt.2) ⟨hq1Ph, pt.1, hPh, hq1M⟩
    exact ⟨hModTgtPhaseEq i j pt hPh, q1, hSrc.1, hMapsQ _ _ _ _ _ _ hq1M⟩
  let liftParent : H4FinitePhysicalParentV1 O1 O2 h c.kOp → H4FinitePhysicalParentV1 O1 O2 h' c.kOp := fun P =>
    { i := P.i, j := P.j, center := P.center, center_dom := hModTgtAtEq P.i P.j _ P.center_dom,
      radius := P.radius, source := P.source, forward := P.forward, reverse := P.reverse,
      angle := P.angle, angleInv := P.angleInv, lam := P.lam, J := P.J,
      phi1 := P.phi1, phi1Inv := P.phi1Inv, phi2 := P.phi2, phi2Inv := P.phi2Inv,
      phase := P.phase, iso1 := P.iso1, iso1Inv := P.iso1Inv, iso2 := P.iso2, iso2Inv := P.iso2Inv,
      transport := P.transport, transportInv := P.transportInv,
      spec := by
        have hS := P.spec
        refine ⟨hS.1, hS.2.1, hS.2.2.1,
          fun pt hpt => hModSrcAtEq P.i P.j pt (hS.2.2.2.1 hpt),
          fun pt hpt => hModTgtAtEq P.i P.j pt (hS.2.2.2.2.1 hpt),
          hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1,
          fun q hq => ⟨(hS.2.2.2.2.2.2.2.1 q hq).1, (hS.2.2.2.2.2.2.2.1 q hq).2.1,
            hMapsQ _ _ _ _ _ _ (hS.2.2.2.2.2.2.2.1 q hq).2.2⟩,
          hS.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.1,
          hS.2.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          fun V1' V2' h1 h2 h3 h4 h5 =>
            let hF := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 V1' V2' h1 h2 h3 h4 h5
            ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1,
              fun U1 U2 hL1 hL2 hU2 hMp => hF.2.2.2.2 U1 U2 hL1 hL2 (hU2.trans (hDtgtSub P.i P.j)) hMp⟩,
          hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ }
  let liftWin : H4RootedPhysicalSliceWindowV1 (h := h) (k := c.kOp) Cs Ct →
      H4RootedPhysicalSliceWindowV1 (h := h') (k := c.kOp) Cs Ct := fun R =>
    { P := liftParent R.P, s := R.s, t := R.t,
      source_index := R.source_index, target_index := R.target_index,
      source_base := R.source_base, target_base := R.target_base,
      center := R.center, radius := R.radius, positive_radius := R.positive_radius,
      in_parent := R.in_parent, in_target := R.in_target, in_source := R.in_source }
  rcases hc.2.2.2.2.2.2.2.2.2.2 with ⟨cover, hCover, hSlit⟩
  refine ⟨h', rfl, rfl, rfl, rfl, rfl, fun _ _ hy => hy.1, fun _ _ hw => hw.1, hGermEq,
    hArr', hc.2.1, hCov1', fun a b z j hj => ⟨hCov2' a b z j hj, (hc.2.2.2.1 a b z j hj).2⟩,
    fun i j V1' V2' h1 h2 h3 h4 h5 h6 h7 =>
      hc.2.2.2.2.1 i j V1' V2' h1 h2 h3 h4 h5 (h6.trans (hDtgtSub i j)) h7,
    fun i1 i2 j1 j2 => by
      have hT := hc.2.2.2.2.2.1 i1 i2 j1 j2
      exact ⟨h3m1_sym_mono hT.1 (hDovOC i1 i2 j1 j2).1 (hDovOC i1 i2 j1 j2).2 (hDovSub i1 i2 j1 j2),
        ⟨fun d hd q hq => hT.2.1.1 d hd q (hDovSub i1 i2 j1 j2 hq),
         fun q hq => hT.2.1.2 q (hDovSub i1 i2 j1 j2 hq)⟩,
        fun d q hq => hT.2.2.1 d q (hDovSub i1 i2 j1 j2 hq),
        fun d q hq => hT.2.2.2.1 d q (hDovSub i1 i2 j1 j2 hq),
        fun V_src V_tgt h1 h2 h3 h4 h5 h6 h7 =>
          hT.2.2.2.2 V_src V_tgt h1 h2 h3 h4 h5 (h6.trans (hDovSub i1 i2 j1 j2)) h7⟩,
    fun i1 i2 i3 j1 j2 j3 d q hq => hc.2.2.2.2.2.2.1 i1 i2 i3 j1 j2 j3 d q (hD3Sub i1 i2 i3 j1 j2 j3 hq),
    fun i j =>
      let hM := hc.2.2.2.2.2.2.2.1 i j
      ⟨fun Ws Wt hP => hM.1 Ws Wt (hPairSub i j Ws Wt hP),
       let ⟨inv, hInv⟩ := hM.2.1; ⟨inv, fun Ws Wt hB => hInv Ws Wt (hBiPairSub i j Ws Wt hB)⟩,
       fun Us Ut Ws Wt hP hLs hLt hSub hMp =>
         hM.2.2 Us Ut Ws Wt (hPairSub i j Ws Wt hP) hLs hLt (hSub.trans (hDtgtSub i j)) hMp⟩,
    fun i1 i2 j1 j2 Ws Wov hWs1 hWs2 hWov1 hWov2 hMp =>
      hc.2.2.2.2.2.2.2.2.1 i1 i2 j1 j2 Ws Wov hWs1
        (fun pt hpt => ⟨hModSrcSub i2 j2 (hWs2 hpt).1, (hWs2 hpt).2⟩) hWov1
        (hWov2.trans (hModOvSub i1 i2 j1 j2))
        (fun pt' hpt' q1 hM1 => hMp pt' hpt' q1 (hMapsQ _ _ _ _ _ _ hM1)),
    hc.2.2.2.2.2.2.2.2.2.1,
    ⟨cover.image liftWin, fun a b z => by
      rcases hCover a b z with ⟨R, hR, w, hP1, hW⟩
      exact ⟨liftWin R, Finset.mem_image_of_mem liftWin hR, w, hP1, hW⟩,
     fun R' hR' => by rcases Finset.mem_image.mp hR' with ⟨R, hR, rfl⟩; exact hSlit R hR⟩⟩

private lemma h3m1_equiv_pure_restr {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {c1 c2 : OpPhysicalComparison ι κ}
    {h1' h2' : CalibratedAffineHom ι κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hArr1 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho E phi psi c1.affHom c1.spin)
    (hArr2 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho E phi psi c2.affHom c2.spin)
    (hb1 : h1'.base = c1.affHom.base) (hf1 : h1'.f = c1.affHom.f) (hi1 : h1'.fInv = c1.affHom.fInv)
    (hu1 : h1'.unit = c1.affHom.unit) (hs1 : h1'.shift = c1.affHom.shift)
    (hVs1 : ∀ i, IsOpen (h1'.Vsrc i) ∧ h1'.Vsrc i ⊆ c1.affHom.Vsrc i)
    (hVt1 : ∀ j, IsOpen (h1'.Vtgt j) ∧ h1'.Vtgt j ⊆ c1.affHom.Vtgt j)
    (hCov1 : ∀ a b z i, AtlasInChart O1.OY (O1.Q 0 a b z) i →
      atlasCoord O1.phiY (O1.Q 0 a b z) i ∈ h1'.Vsrc i)
    (hb2 : h2'.base = c2.affHom.base) (hf2 : h2'.f = c2.affHom.f) (hi2 : h2'.fInv = c2.affHom.fInv)
    (hu2 : h2'.unit = c2.affHom.unit) (hs2 : h2'.shift = c2.affHom.shift)
    (hVs2 : ∀ i, IsOpen (h2'.Vsrc i) ∧ h2'.Vsrc i ⊆ c2.affHom.Vsrc i)
    (hVt2 : ∀ j, IsOpen (h2'.Vtgt j) ∧ h2'.Vtgt j ⊆ c2.affHom.Vtgt j)
    (hCov2 : ∀ a b z i, AtlasInChart O1.OY (O1.Q 0 a b z) i →
      atlasCoord O1.phiY (O1.Q 0 a b z) i ∈ h2'.Vsrc i)
    (hEq : OpPhysicalHomEquivV2 O1 O2 c1 c2) :
    OpPhysicalHomEquivV2 O1 O2 { c1 with affHom := h1' } { c2 with affHom := h2' } := by
  have hA1 := h3m1_at hO1; have hA2 := h3m1_at hO2
  rcases hEq with ⟨P, ⟨⟨hBaseEq, W, hWN, hWSub, hWMaps, hWUnit⟩, hSpinEq⟩, W_op, hW_prop, hW_cov, hW_P, hW_ov⟩
  have hPh1 : ∀ i j, opCompPhaseMap O1 h1' i j = opCompPhaseMap O1 c1.affHom i j := fun i j => by
    funext q; simp [opCompPhaseMap, hi1, hu1]
  have hPh2 : ∀ i j, opCompPhaseMap O1 h2' i j = opCompPhaseMap O1 c2.affHom i j := fun i j => by
    funext q; simp [opCompPhaseMap, hi2, hu2]
  have hDt1 : ∀ i j, opCompDtgt O1 O2 h1' i j = opCompDtgt O1 O2 c1.affHom i j ∩ f1PhaseToContact ⁻¹' h1'.Vtgt j := by
    intro i j; ext q; constructor
    · rintro ⟨a, b, c, d⟩; exact ⟨⟨a, (hVt1 j).2 b, by rwa [← hi1], by rwa [← hPh1 i j]⟩, b⟩
    · rintro ⟨⟨a, _, c, d⟩, b⟩; exact ⟨a, b, by rwa [hi1], by rwa [hPh1 i j]⟩
  have hDt2 : ∀ i j, opCompDtgt O1 O2 h2' i j = opCompDtgt O1 O2 c2.affHom i j ∩ f1PhaseToContact ⁻¹' h2'.Vtgt j := by
    intro i j; ext q; constructor
    · rintro ⟨a, b, c, d⟩; exact ⟨⟨a, (hVt2 j).2 b, by rwa [← hi2], by rwa [← hPh2 i j]⟩, b⟩
    · rintro ⟨⟨a, _, c, d⟩, b⟩; exact ⟨a, b, by rwa [hi2], by rwa [hPh2 i j]⟩
  have hDov1 : ∀ i1 i2 j1 j2, opCompDov O1 O2 h1' i1 i2 j1 j2 ⊆ opCompDov O1 O2 c1.affHom i1 i2 j1 j2 := by
    intro i1 i2 j1 j2 q ⟨a, b, c, d, e, f, g⟩
    exact ⟨a, (hVt1 j1).2 b, (hVt1 j2).2 c, by rwa [← hi1], by rwa [← hi1],
      by rwa [← hPh1 i1 j1], by rwa [← hPh1 i2 j2]⟩
  have hDov2 : ∀ i1 i2 j1 j2, opCompDov O1 O2 h2' i1 i2 j1 j2 ⊆ opCompDov O1 O2 c2.affHom i1 i2 j1 j2 := by
    intro i1 i2 j1 j2 q ⟨a, b, c, d, e, f, g⟩
    exact ⟨a, (hVt2 j1).2 b, (hVt2 j2).2 c, by rwa [← hi2], by rwa [← hi2],
      by rwa [← hPh2 i1 j1], by rwa [← hPh2 i2 j2]⟩
  let W' : ι → Set P9Pt := fun i => W i ∩ h1'.Vsrc i ∩ h2'.Vsrc i
  have hW'Nb : IsAtlasNbhd O1.UY O1.OY O1.phiY W' {p | ∃ a b z, p = O1.Q 0 a b z} :=
    ⟨fun i => ⟨((hWN.1 i).1.inter (hVs1 i).1).inter (hVs2 i).1,
       fun _ hy => (hWN.1 i).2 hy.1.1⟩, by
      rintro p ⟨a, b, z, rfl⟩
      rcases hWN.2 _ ⟨a, b, z, rfl⟩ with ⟨q, hqS, hqW⟩
      have hEqCoord : atlasCoord O1.phiY (O1.Q 0 a b z) q.1 = q.2 := hqS.2
      exact ⟨q, hqS, ⟨hqW, hEqCoord ▸ hCov1 a b z q.1 hqS.1⟩, hEqCoord ▸ hCov2 a b z q.1 hqS.1⟩⟩
  have hMaps1_eq : ∀ p q, AtlasIn O1.OY O1.phiY W' p →
      (AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h1'.Vsrc h1'.f p q ↔
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f p q) := by
    rintro p q ⟨p0, hp0S, hp0W⟩; constructor
    · rintro ⟨p1, hp1S, hp1V, hp1F⟩; exact ⟨p1, hp1S, (hVs1 p1.1).2 hp1V, hf1 ▸ hp1F⟩
    · rintro ⟨p1, hp1S, hp1V, hp1F⟩
      exact ⟨p0, hp0S, hp0W.1.2, by
        rw [hf1]; exact h3m1_same_trans hA2
          (hArr1.2.2.2.2.2.2.1.1 p0 p1 ((hVs1 p0.1).2 hp0W.1.2) hp1V
            (h3m1_same_trans hA1 (h3m1_same_symm hA1 hp0S) hp1S)) hp1F⟩
  have hMaps2_eq : ∀ p q, AtlasIn O1.OY O1.phiY W' p →
      (AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h2'.Vsrc h2'.f p q ↔
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c2.affHom.Vsrc c2.affHom.f p q) := by
    rintro p q ⟨p0, hp0S, hp0W⟩; constructor
    · rintro ⟨p1, hp1S, hp1V, hp1F⟩; exact ⟨p1, hp1S, (hVs2 p1.1).2 hp1V, hf2 ▸ hp1F⟩
    · rintro ⟨p1, hp1S, hp1V, hp1F⟩
      exact ⟨p0, hp0S, hp0W.2, by
        rw [hf2]; exact h3m1_same_trans hA2
          (hArr2.2.2.2.2.2.2.1.1 p0 p1 ((hVs2 p0.1).2 hp0W.2) hp1V
            (h3m1_same_trans hA1 (h3m1_same_symm hA1 hp0S) hp1S)) hp1F⟩
  have hGerm' : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      (h1', c1.spin) (h2', c2.spin) := by
    refine ⟨⟨by simpa [hb1, hb2] using hBaseEq, W', hW'Nb,
      fun p ⟨p0, hp0S, hp0W⟩ => ⟨⟨p0, hp0S, hp0W.1.2⟩, ⟨p0, hp0S, hp0W.2⟩⟩,
      fun p q hp => (hMaps1_eq p q hp).trans
        ((hWMaps p q (let ⟨p0, h1, h2⟩ := hp; ⟨p0, h1, h2.1.1⟩)).trans (hMaps2_eq p q hp).symm),
      fun i1 i2 j y1 y2 hy1 hy2 hp hSame hIn1 hIn2 => by
        have hU := hWUnit i1 i2 j y1 y2 ((hVs1 i1).2 hy1) ((hVs2 i2).2 hy2)
          (let ⟨p0, h1, h2⟩ := hp; ⟨p0, h1, h2.1.1⟩) hSame (hf1 ▸ hIn1) (hf2 ▸ hIn2)
        simpa [hu1, hu2, hs1, hs2] using hU⟩, hSpinEq⟩
  let W_op' : ι → κ → Set F1PhasePt := fun i j =>
    W_op i j ∩ f1PhaseToContact ⁻¹' (h1'.Vtgt j ∩ h2'.Vtgt j)
  have hWop'OC : ∀ i j, IsOpen (W_op' i j) ∧ f1IsConic (W_op' i j) := by
    intro i j
    have hP := hW_prop i j
    have hP2c := h3m1_contOn_p2c (fun q (hq : q ∈ W_op i j) => h3m1_conic_sector hO2 j q (hP.2.2.1 hq).1.1)
    exact ⟨hP2c.isOpen_inter_preimage hP.1 ((hVt1 j).1.inter (hVt2 j).1),
      fun q hq s hs => ⟨hP.2.1 q hq.1 s hs, by
        show f1PhaseToContact (q.1, s • q.2) ∈ h1'.Vtgt j ∩ h2'.Vtgt j
        rw [h3m1_p2c_scale q hs]; exact hq.2⟩⟩
  have hb10 : h1'.base 0 = c1.affHom.base 0 := congrFun hb1 0
  have hb20 : h2'.base 0 = c2.affHom.base 0 := congrFun hb2 0
  have hModPair1 : ∀ i j Ws Wt, OpCompModPair O1 O2 h1' i j Ws Wt → OpCompModPair O1 O2 c1.affHom i j Ws Wt := by
    intro i j Ws Wt hP
    have hD1 : ∀ pt ∈ opCompModDtgt O1 O2 h1' i j, pt ∈ opCompModDtgt O1 O2 c1.affHom i j := by
      intro pt ⟨h1, h2, h3⟩; rw [hDt1 i j] at h3
      exact ⟨hb10 ▸ h1, hb10 ▸ h2, hb10 ▸ h3.1⟩
    have hS1 : ∀ pt ∈ opCompModDsrc O1 O2 h1' i j, pt ∈ opCompModDsrc O1 O2 c1.affHom i j := by
      intro pt ⟨h1, h2, h3, h4, h5⟩; rw [hDt1 i j] at h5
      exact ⟨h1, h2, (hVs1 i).2 h3, hf1 ▸ h4, by simpa [hf1, hu1] using h5.1⟩
    refine ⟨hP.1, hP.2.1, fun pt hpt => ?_, hP.2.2.2.1, hP.2.2.2.2.1, fun pt hpt => ?_, fun pt hpt => ?_⟩
    · rcases hP.2.2.1 hpt with ⟨h1, q', h2, p0, hp0S, hp0V, hp0F⟩
      exact ⟨hS1 pt h1, q', hD1 _ h2, p0, hp0S, (hVs1 p0.1).2 hp0V, by simpa [hb10, hf1] using hp0F⟩
    · rcases hP.2.2.2.2.2.1 hpt with ⟨h1, q, h2, p0, hp0S, hp0V, hp0F⟩
      exact ⟨hD1 pt h1, q, hS1 _ h2, p0, hp0S, (hVs1 p0.1).2 hp0V, by simpa [hb10, hf1] using hp0F⟩
    · rcases hP.2.2.2.2.2.2 pt hpt with ⟨q, hq, p0, hp0S, hp0V, hp0F⟩
      exact ⟨q, hq, p0, hp0S, (hVs1 p0.1).2 hp0V, by simpa [hb10, hf1] using hp0F⟩
  have hModPair2 : ∀ i j Ws Wt, OpCompModPair O1 O2 h2' i j Ws Wt → OpCompModPair O1 O2 c2.affHom i j Ws Wt := by
    intro i j Ws Wt hP
    have hD2 : ∀ pt ∈ opCompModDtgt O1 O2 h2' i j, pt ∈ opCompModDtgt O1 O2 c2.affHom i j := by
      intro pt ⟨h1, h2, h3⟩; rw [hDt2 i j] at h3
      exact ⟨hb20 ▸ h1, hb20 ▸ h2, hb20 ▸ h3.1⟩
    have hS2 : ∀ pt ∈ opCompModDsrc O1 O2 h2' i j, pt ∈ opCompModDsrc O1 O2 c2.affHom i j := by
      intro pt ⟨h1, h2, h3, h4, h5⟩; rw [hDt2 i j] at h5
      exact ⟨h1, h2, (hVs2 i).2 h3, hf2 ▸ h4, by simpa [hf2, hu2] using h5.1⟩
    refine ⟨hP.1, hP.2.1, fun pt hpt => ?_, hP.2.2.2.1, hP.2.2.2.2.1, fun pt hpt => ?_, fun pt hpt => ?_⟩
    · rcases hP.2.2.1 hpt with ⟨h1, q', h2, p0, hp0S, hp0V, hp0F⟩
      exact ⟨hS2 pt h1, q', hD2 _ h2, p0, hp0S, (hVs2 p0.1).2 hp0V, by simpa [hb20, hf2] using hp0F⟩
    · rcases hP.2.2.2.2.2.1 hpt with ⟨h1, q, h2, p0, hp0S, hp0V, hp0F⟩
      exact ⟨hD2 pt h1, q, hS2 _ h2, p0, hp0S, (hVs2 p0.1).2 hp0V, by simpa [hb20, hf2] using hp0F⟩
    · rcases hP.2.2.2.2.2.2 pt hpt with ⟨q, hq, p0, hp0S, hp0V, hp0F⟩
      exact ⟨q, hq, p0, hp0S, (hVs2 p0.1).2 hp0V, by simpa [hb20, hf2] using hp0F⟩
  refine ⟨P, hGerm', W_op',
    fun i j => ⟨(hWop'OC i j).1, (hWop'OC i j).2,
      fun q hq => ⟨by rw [hDt1 i j]; exact ⟨((hW_prop i j).2.2.1 hq.1).1, hq.2.1⟩,
        by rw [hDt2 i j]; exact ⟨((hW_prop i j).2.2.1 hq.1).2, hq.2.2⟩⟩,
      fun q hq => by rw [hPh1, hPh2]; exact (hW_prop i j).2.2.2 q hq.1⟩,
    fun i j ab1 ab2 z ab1' ab2' z' t' ht' hp hp' h1s h2s h1t h2t hM1 hM2 => by
      have h1s' := (hVs1 i).2 h1s; have h2s' := (hVs2 i).2 h2s
      have h1t' := (hVt1 j).2 h1t; have h2t' := (hVt2 j).2 h2t
      have hM1' : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f
          (O1.Q 0 ab1 ab2 z) (O2.Q (c1.affHom.base 0) ab1' ab2' z') := by
        rcases hM1 with ⟨p0, a, b, c⟩; exact ⟨p0, a, (hVs1 p0.1).2 b, by simpa [hb10, hf1] using c⟩
      have hM2' : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c2.affHom.Vsrc c2.affHom.f
          (O1.Q 0 ab1 ab2 z) (O2.Q (c1.affHom.base 0) ab1' ab2' z') := by
        rcases hM2 with ⟨p0, a, b, c⟩; exact ⟨p0, a, (hVs2 p0.1).2 b, by simpa [hb10, hf2] using c⟩
      have hW1 := hW_cov i j ab1 ab2 z ab1' ab2' z' t' ht' hp (hb10 ▸ hp') h1s' h2s'
        (hb10 ▸ h1t') (hb10 ▸ h2t') hM1' hM2'
      refine ⟨by simpa [hb10] using hW1, ?_⟩
      show f1PhaseToContact _ ∈ h1'.Vtgt j ∩ h2'.Vtgt j
      rw [h3m1_p2c_c2p _ ht']; exact ⟨h1t, h2t⟩,
    fun i j => by
      have hPi := hW_P i j
      refine ⟨h3m1_sym_mono hPi.1 (hWop'OC i j).1 (hWop'OC i j).2 Set.inter_subset_left,
        ⟨fun d hd q hq => hPi.2.1.1 d hd q hq.1, fun q hq => hPi.2.1.2 q hq.1⟩,
        fun d q hq => hPi.2.2.1 d q hq.1, fun d q hq => hPi.2.2.2.1 d q hq.1,
        fun Vs Vt h1 h2 h3 h4 h5 h6 h7 h8 =>
          hPi.2.2.2.2.1 Vs Vt h1 h2 h3 h4 h5 (h6.trans Set.inter_subset_left)
            (by rwa [← hPh1 i j]) (by rwa [← hPh2 i j]),
        fun Ws Wt hP1 hP2 hSub => ?_⟩
      have h1' := hModPair1 i j Ws Wt hP1
      have h2' := hModPair2 i j Ws Wt hP2
      have hSub' : ∀ pt ∈ Wt, pt ∈ opCompModDtgtV2 O1 O2 c1.affHom i j ∩ opCompModDtgtV2 O1 O2 c2.affHom i j ∧
          f1ContactToPhase (atlasCoord O2.phiY (O2.Q (c1.affHom.base 0) (O2.modPatch j).1 (O2.modPatch j).2 pt.1) j) pt.2 ∈ W_op i j :=
        fun pt hpt => ⟨⟨h1'.2.2.2.2.2.1 hpt, h2'.2.2.2.2.2.1 hpt⟩, by simpa [hb1] using (hSub hpt).2.1⟩
      simpa [hb1] using hPi.2.2.2.2.2 Ws Wt h1' h2' hSub',
    fun i1 i2 j1 j2 d q hq =>
      hW_ov i1 i2 j1 j2 d q ⟨⟨hDov1 i1 i2 j1 j2 hq.1.1, hDov2 i1 i2 j1 j2 hq.1.2⟩, hq.2.1.1, hq.2.2.1⟩⟩

/-! ### Section 3: Clause (2) — Moving Target Germ-Agreement Neighborhood `W_tgt` -/

private lemma h3m1_germ_eq_tgt_nbhd {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h1 h2 : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin} {x2 : MPt}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (_hSky2 : h4HasLocalSkyModuleDataV1 O2 x2)
    (_hb1 : h1.base 0 = x2) (_hb2 : h2.base 0 = x2)
    (hh1 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h1 s)
    (hh2 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h2 s)
    (_hCov1S : ∀ a b z i, AtlasInChart O1.OY (O1.Q 0 a b z) i → atlasCoord O1.phiY (O1.Q 0 a b z) i ∈ h1.Vsrc i)
    (_hCov2S : ∀ a b z i, AtlasInChart O1.OY (O1.Q 0 a b z) i → atlasCoord O1.phiY (O1.Q 0 a b z) i ∈ h2.Vsrc i)
    (hCov1 : ∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j → atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h1.Vtgt j)
    (hCov2 : ∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j → atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h2.Vtgt j)
    (hInvSky : ∀ a b z, ∃ a' b' z', AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h2.Vtgt h2.fInv
      (O2.Q x2 a b z) (O1.Q 0 a' b' z'))
    (hEq : CalibratedAffineComparisonGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) h1 h2) :
    ∃ W_tgt : κ → Set P9Pt,
      (∀ j, IsOpen (W_tgt j) ∧ W_tgt j ⊆ h1.Vtgt j ∩ h2.Vtgt j) ∧
      (∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j → atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ W_tgt j) ∧
      (∀ i j w, w ∈ W_tgt j → AtlasInChart O1.OY (h2.fInv (j, w)) i →
        let y := atlasCoord O1.phiY (h2.fInv (j, w)) i
        y ∈ h1.Vsrc i → y ∈ h2.Vsrc i →
        AtlasInChart O1.OY (h1.fInv (j, w)) i ∧
        atlasCoord O1.phiY (h1.fInv (j, w)) i = y ∧
        h1.unit i j y = h2.unit i j y) := by
  have hA1 := h3m1_at hO1; have hA2 := h3m1_at hO2
  rcases hEq with ⟨_, W, hWN, _, hWMaps, hWUnit⟩
  let W_tgt : κ → Set P9Pt := fun j => {w ∈ h1.Vtgt j ∩ h2.Vtgt j | AtlasIn O1.OY O1.phiY W (h2.fInv (j, w))}
  refine ⟨W_tgt, fun j => ⟨?_, fun _ hw => hw.1⟩, ?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]; intro w ⟨⟨hw1, hw2⟩, q, hqS, hqW⟩
    have hOC := h3m1_atlasMap_open_cont hA1 (fun k => (hh2.2.2.2.2.2.1.1 k).1) hh2.2.2.2.2.2.2.2.1 j q.1
    have hSubO := hOC.2.isOpen_inter_preimage hOC.1 (hWN.1 q.1).1
    exact Filter.mem_of_superset (((hh1.2.2.2.2.2.1.1 j).1.inter hSubO).mem_nhds
        ⟨hw1, ⟨hw2, hqS.1⟩, by simpa [atlasCoord, hqS.2] using hqW⟩)
      fun w' hw' => ⟨⟨hw'.1, hw'.2.1.1⟩, (q.1, atlasCoord O1.phiY (h2.fInv (j, w')) q.1), h3m1_in_coord hw'.2.1.2, hw'.2.2⟩
  · intro a b z j hj
    have hw1 := hCov1 a b z j hj; have hw2 := hCov2 a b z j hj
    rcases hInvSky a b z with ⟨a', b', z', p0, hp0S, hp0V, hp0F⟩
    have hSameF := hh2.2.2.2.2.2.2.2.1.1 (j, atlasCoord O2.phiY (O2.Q x2 a b z) j) p0 hw2 hp0V
      (h3m1_same_trans hA2 (h3m1_same_symm hA2 (h3m1_in_coord hj)) hp0S)
    have hSameQ := h3m1_same_trans hA1 hSameF hp0F
    rcases hWN.2 (O1.Q 0 a' b' z') ⟨a', b', z', rfl⟩ with ⟨q, hqS, hqW⟩
    exact ⟨⟨hw1, hw2⟩, q, h3m1_same_trans hA1 hSameQ hqS, hqW⟩
  · dsimp only
    intro i j w ⟨⟨hw1, hw2⟩, hInW⟩ hInv2 hy1 hy2
    set y := atlasCoord O1.phiY (h2.fInv (j, w)) i
    have hMap2Inv : AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h2.Vtgt h2.fInv (j, w) (i, y) :=
      ⟨(j, w), h3m1_same_refl hA2 ((hh2.2.2.2.2.2.1.1 j).2 hw2), hw2, h3m1_in_coord hInv2⟩
    have hMap2 := hh2.2.2.2.2.2.2.2.2.2.1 _ _ hMap2Inv
    have hInWy : AtlasIn O1.OY O1.phiY W (i, y) := by
      rcases hInW with ⟨q, hqS, hqW⟩
      exact ⟨q, h3m1_same_trans hA1 (h3m1_same_symm hA1 (h3m1_in_coord hInv2)) hqS, hqW⟩
    have hMap1 := (hWMaps (i, y) (j, w) hInWy).mpr hMap2
    rcases hh1.2.2.2.2.2.2.2.2.1 _ _ hMap1 with ⟨q0, hq0S, hq0V, hq0F⟩
    have hS1 := h3m1_same_trans hA1 (hh1.2.2.2.2.2.2.2.1.1 (j, w) q0 hw1 hq0V hq0S) hq0F
    have hIn1j : AtlasInChart O2.OY (h1.f (i, y)) j := by
      rcases hMap1 with ⟨p0, hp0S, hp0V, hp0F⟩
      exact (h3m1_same_trans hA2 (hh1.2.2.2.2.2.2.1.1 (i, y) p0 hy1 hp0V hp0S) hp0F).1
    have hIn2j : AtlasInChart O2.OY (h2.f (i, y)) j := by
      rcases hMap2 with ⟨p0, hp0S, hp0V, hp0F⟩
      exact (h3m1_same_trans hA2 (hh2.2.2.2.2.2.2.1.1 (i, y) p0 hy2 hp0V hp0S) hp0F).1
    have hU := (hWUnit i i j y y hy1 hy2 hInWy (h3m1_same_refl hA1 ((hh1.2.2.2.2.1.1 i).2 hy1)) hIn1j hIn2j).1
    have hc1 : O1.cY i i y = 1 := (h3m1_cal hO1).1.2.1.1.2.1 i y ((hh1.2.2.2.2.1.1 i).2 hy1)
    dsimp only [opToCalibratedAffine] at hU; rw [hc1, mul_one] at hU
    exact ⟨hS1.1, hS1.2, hU.symm⟩

/-! ### Section 4: Clause (3) — Moving Shadow Upgrade (`j6eUniqueCompIsoWithShadow`) -/

private lemma h3m1_relLT_eq_one {ι κ : Type} (c1 c2 : OpPhysicalComparison ι κ)
    (hSpin : c1.spin = c2.spin) : j3RelativeLTMatrix c1 c2 = 1 := by
  unfold j3RelativeLTMatrix j3InducedLTMatrix
  rw [hSpin]
  have h1 : c2.spin.1.val * (c2.spin⁻¹).1.val = 1 := by
    change (c2.spin.1 : Matrix (Fin 2) (Fin 2) ℂ) * ((c2.spin.1⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 1
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have h2 : (c2.spin.2⁻¹.val).transpose * ((c2.spin⁻¹).2⁻¹.val).transpose = 1 := by
    rw [← Matrix.transpose_mul]
    have h2' : (c2.spin⁻¹).2⁻¹.val * c2.spin.2⁻¹.val = 1 := by
      have hInv2 : (c2.spin⁻¹).2 = c2.spin.2⁻¹ := rfl
      rw [hInv2, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    rw [h2', Matrix.transpose_one]
  have h1e : ∀ i j : Fin 2, c2.spin.1.val i 0 * (c2.spin⁻¹).1.val 0 j +
      c2.spin.1.val i 1 * (c2.spin⁻¹).1.val 1 j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := fun i j => by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h1 i) j
  have h2e : ∀ i j : Fin 2, (c2.spin.2⁻¹.val).transpose i 0 * ((c2.spin⁻¹).2⁻¹.val).transpose 0 j +
      (c2.spin.2⁻¹.val).transpose i 1 * ((c2.spin⁻¹).2⁻¹.val).transpose 1 j =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := fun i j => by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h2 i) j
  have hMul : i3FullSpinMatrix c2.spin * i3FullSpinMatrix c2.spin⁻¹ = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, i3FullSpinMatrix, i3Block4]
    all_goals first
      | simpa using h1e 0 0 | simpa using h1e 0 1 | simpa using h1e 1 0 | simpa using h1e 1 1
      | simpa using h2e 0 0 | simpa using h2e 0 1 | simpa using h2e 1 0 | simpa using h2e 1 1
  have hDet : IsUnit (i3FullSpinMatrix c2.spin).det :=
    isUnit_iff_exists_inv.mpr ⟨(i3FullSpinMatrix c2.spin⁻¹).det, by
      rw [← Matrix.det_mul, hMul, Matrix.det_one]⟩
  exact Matrix.mul_nonsing_inv _ hDet

private def h3m1_dgood {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (i : ι) (j : κ) : Set F1PhasePt :=
  {q ∈ opCompDtgt O1 O2 h i j | atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i ∈ h.Vsrc i}

private lemma h3m1_dgood_props {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hh : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h s)
    (i : ι) (j : κ) :
    IsOpen (h3m1_dgood O1 O2 h i j) ∧ f1IsConic (h3m1_dgood O1 O2 h i j) ∧
    ContinuousOn (opCompPhaseMap O1 h i j) (h3m1_dgood O1 O2 h i j) := by
  have hA1 := h3m1_at hO1; have hA2 := h3m1_at hO2
  have hP2c := h3m1_contOn_p2c (fun q (hq : q ∈ O2.UOp j) => h3m1_conic_sector hO2 j q hq)
  have hInvOC := h3m1_atlasMap_open_cont hA1 (fun k => (hh.2.2.2.2.2.1.1 k).1) hh.2.2.2.2.2.2.2.1 j i
  have hS1 : IsOpen (O2.UOp j ∩ f1PhaseToContact ⁻¹' {w | w ∈ h.Vtgt j ∧ AtlasInChart O1.OY (h.fInv (j, w)) i}) :=
    hP2c.isOpen_inter_preimage (hO2.1.1 j).1 hInvOC.1
  have hCoord1 : ContinuousOn (fun q => atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i)
      (O2.UOp j ∩ f1PhaseToContact ⁻¹' {w | w ∈ h.Vtgt j ∧ AtlasInChart O1.OY (h.fInv (j, w)) i}) :=
    hInvOC.2.comp (hP2c.mono Set.inter_subset_left) (fun _ hq => hq.2)
  let S0 := (O2.UOp j ∩ f1PhaseToContact ⁻¹' {w | w ∈ h.Vtgt j ∧ AtlasInChart O1.OY (h.fInv (j, w)) i}) ∩
    (fun q => atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i) ⁻¹' h.Vsrc i
  have hS0O : IsOpen S0 := hCoord1.isOpen_inter_preimage hS1 (hh.2.2.2.2.1.1 i).1
  have hMapsU : MapsTo (fun q => atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i) S0
      {y | y ∈ h.Vsrc i ∧ AtlasInChart O2.OY (h.f (i, y)) j} := by
    intro q hq
    have hM : AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv (j, f1PhaseToContact q)
        (i, atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i) :=
      ⟨(j, f1PhaseToContact q), h3m1_same_refl hA2 ((hh.2.2.2.2.2.1.1 j).2 hq.1.2.1), hq.1.2.1, h3m1_in_coord hq.1.2.2⟩
    rcases hh.2.2.2.2.2.2.2.2.2.1 _ _ hM with ⟨p0, hp0S, hp0V, hp0F⟩
    have hF := hh.2.2.2.2.2.2.1.1 (i, atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i) p0 hq.2 hp0V hp0S
    exact ⟨hq.2, (h3m1_same_trans hA2 hF hp0F).1⟩
  have hCont0 : ContinuousOn (opCompPhaseMap O1 h i j) S0 :=
    h3m1_cont_c2p.comp_continuousOn
      ((hCoord1.mono Set.inter_subset_left).prodMk
        (((hh.2.2.2.2.2.2.2.2.2.2.1 i j).1.continuousOn.comp (hCoord1.mono Set.inter_subset_left) hMapsU).mul
          ((continuous_apply 0).comp continuous_snd).continuousOn))
  have hEq : h3m1_dgood O1 O2 h i j = S0 ∩ opCompPhaseMap O1 h i j ⁻¹' O1.UOp i := by
    ext q; simp [h3m1_dgood, opCompDtgt, S0, and_assoc, and_left_comm, and_comm]
  refine ⟨by rw [hEq]; exact hCont0.isOpen_inter_preimage hS0O (hO1.1.1 i).1, ?_,
    by rw [hEq]; exact hCont0.mono Set.inter_subset_left⟩
  intro q hq s0 hs0
  have hP2cS := h3m1_p2c_scale q hs0
  have hPhS : opCompPhaseMap O1 h i j (q.1, s0 • q.2) =
      ((opCompPhaseMap O1 h i j q).1, s0 • (opCompPhaseMap O1 h i j q).2) := by
    ext k <;> (fin_cases k <;> simp [opCompPhaseMap, f1ContactToPhase, hP2cS] <;> ring)
  exact ⟨⟨(hO2.1.1 j).2 q hq.1.1 s0 hs0, by rw [hP2cS]; exact hq.1.2.1,
    by rw [hP2cS]; exact hq.1.2.2.1, by rw [hPhS]; exact (hO1.1.1 i).2 _ hq.1.2.2.2 s0 hs0⟩,
    by rw [hP2cS]; exact hq.2⟩

private lemma h3m1_mk_dgood {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin} {x2 : MPt}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hSky2 : h4HasLocalSkyModuleDataV1 O2 x2)
    (hh : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h s)
    {i : ι} {j : κ} {ab1 ab2 ab1' ab2' : Bool} {z z' : ℂ × ℂ} {t' : ℂ} (ht' : t' ≠ 0)
    (hp : AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) i)
    (hp' : AtlasInChart O2.OY (O2.Q x2 ab1' ab2' z') j)
    (hpV : atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i ∈ h.Vsrc i)
    (hp'V : atlasCoord O2.phiY (O2.Q x2 ab1' ab2' z') j ∈ h.Vtgt j)
    (hM : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f (O1.Q 0 ab1 ab2 z) (O2.Q x2 ab1' ab2' z')) :
    f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 ab1' ab2' z') j) t' ∈ h3m1_dgood O1 O2 h i j ∧
    atlasCoord O1.phiY (h.fInv (j, atlasCoord O2.phiY (O2.Q x2 ab1' ab2' z') j)) i =
      atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i := by
  have hA1 := h3m1_at hO1; have hA2 := h3m1_at hO2
  have hSky1 := (h3m1_sky0 hO1).choose_spec.2.2.2 0 (mem_of_mem_nhds (h3m1_sky0 hO1).choose_spec.1)
  have hSky2At := hSky2.choose_spec.2.2.2 x2 (mem_of_mem_nhds hSky2.choose_spec.1)
  have hM' : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (i, atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i) (j, atlasCoord O2.phiY (O2.Q x2 ab1' ab2' z') j) := by
    rcases hM with ⟨p0, hp0S, hp0V, hp0F⟩
    exact ⟨p0, h3m1_same_trans hA1 (h3m1_same_symm hA1 (h3m1_in_coord hp)) hp0S, hp0V,
      h3m1_same_trans hA2 hp0F (h3m1_in_coord hp')⟩
  rcases hh.2.2.2.2.2.2.2.2.1 _ _ hM' with ⟨q0, hq0S, hq0V, hq0F⟩
  have hS := h3m1_same_trans hA1 (hh.2.2.2.2.2.2.2.1.1 _ q0 hp'V hq0V hq0S) hq0F
  have hCoordEq : atlasCoord O1.phiY (h.fInv (j, atlasCoord O2.phiY (O2.Q x2 ab1' ab2' z') j)) i =
      atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i := hS.2
  have hInF : AtlasInChart O2.OY (h.f (i, atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i)) j := by
    rcases hM' with ⟨p0, hp0S, hp0V, hp0F⟩
    exact (h3m1_same_trans hA2 (hh.2.2.2.2.2.2.1.1 _ p0 hpV hp0V hp0S) hp0F).1
  have hUnz := (hh.2.2.2.2.2.2.2.2.2.2.2.1 i _ j hpV hInF).1
  have hPhEq : opCompPhaseMap O1 h i j (f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 ab1' ab2' z') j) t') =
      f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i)
        (h.unit i j (atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i) * t') := by
    unfold opCompPhaseMap; dsimp only; rw [h3m1_p2c_c2p _ ht', hCoordEq]; rfl
  have hU1 : opCompPhaseMap O1 h i j (f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 ab1' ab2' z') j) t') ∈ O1.UOp i := by
    rw [hPhEq]; exact (hSky1.2.1 ab1 ab2 z _ (mul_ne_zero hUnz ht')).1 i hp
  exact ⟨⟨⟨(hSky2At.2.1 ab1' ab2' z' t' ht').1 j hp', by rw [h3m1_p2c_c2p _ ht']; exact hp'V,
    by rw [h3m1_p2c_c2p _ ht']; exact hS.1, hU1⟩, by rw [h3m1_p2c_c2p _ ht', hCoordEq]; exact hpV⟩, hCoordEq⟩

private lemma h3m1_shadow_of_iso (hFaith : T_h_4c2c_rooted_faithfulness_v1)
    {Lam : ℂ} {ι κ αA βA αB βB : Type} [Fintype αA] [Fintype βA] [Fintype αB] [Fintype βB]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {cA cB : OpPhysicalComparison ι κ}
    {rsA rsB : MPt → ι → H3ModQ → Prop} {rtA rtB : MPt → κ → H3ModQ → Prop}
    (CsA : H1SlitProjectiveCalibrationAtlasV1 (α := αA) (fun _ => O1) (fun _ => (0 : MPt)) rsA)
    (CtA : H1SlitProjectiveCalibrationAtlasV1 (α := βA) (fun _ => O2) (fun _ => cA.affHom.base 0) rtA)
    (CsB : H1SlitProjectiveCalibrationAtlasV1 (α := αB) (fun _ => O1) (fun _ => (0 : MPt)) rsB)
    (CtB : H1SlitProjectiveCalibrationAtlasV1 (α := βB) (fun _ => O2) (fun _ => cB.affHom.base 0) rtB)
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hSky2 : h4HasLocalSkyModuleDataV1 O2 (cA.affHom.base 0))
    (hcA : IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi cA CsA CtA)
    (hcB : IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi cB CsB CtB)
    (hIso : OpPhysicalHomEquivV2 O1 O2 cA cB) :
    j6eUniqueCompIsoWithShadow O1 O2 cA cB := by
  rcases hIso with ⟨P, hP⟩
  have hUniq : j6eUniqueCompIso O1 O2 cA cB :=
    ⟨⟨P, hP⟩, fun P1 P2 h1 h2 =>
      let ⟨W_eq, hW1, hW2⟩ := hFaith.2.1 CsA CtA hO1 hO2 hcA h1 h2
      ⟨W_eq, ⟨fun i j => ⟨(hW1 i j).1, (hW1 i j).2.1, (hW1 i j).2.2.1⟩, hW2⟩, fun i j => (hW1 i j).2.2.2⟩⟩
  have hBase0 : cA.affHom.base 0 = cB.affHom.base 0 := hP.1.1.1.self_of_nhds
  have hSpinEq : cA.spin = cB.spin := hP.1.2
  have hOv : ∀ i1 i2 j1 j2, ∃ W_ov : Set F1PhasePt,
      j6eSkyCoversOv O1 O2 cA cB i1 i2 j1 j2 W_ov ∧
      J6NormalizedRepComparison W_ov (O2.phiOp j1 j2) (cB.TOp i1 i2 j1 j2) (cA.TOp i1 i2 j1 j2) (P i1 j1) (P i2 j2) := by
    intro i1 i2 j1 j2
    rcases hP with ⟨_, W_op, hW_prop, hW_cov, hW_P, hW_ov⟩
    have hDA := h3m1_dgood_props hO1 hO2 hcA.1 i1 j1
    have hDB := h3m1_dgood_props hO1 hO2 hcB.1 i1 j1
    let W_ov : Set F1PhasePt :=
      (W_op i1 j1 ∩ h3m1_dgood O1 O2 cA.affHom i1 j1 ∩ h3m1_dgood O1 O2 cB.affHom i1 j1) ∩
        O2.OOp j1 j2 ∩
        f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) ⁻¹' W_op i2 j2 ∩
        opCompPhaseMap O1 cA.affHom i1 j1 ⁻¹' O1.OOp i1 i2
    have hO1' := (((hW_prop i1 j1).1.inter hDA.1).inter hDB.1).inter (hO2.1.2.1 j1 j2).1
    have hO2' := ((h3m1_symp_contOn hO2 j1 j2).mono Set.inter_subset_right).isOpen_inter_preimage hO1' (hW_prop i2 j2).1
    have hO3' := (hDA.2.2.mono
      (Set.inter_subset_left.trans (Set.inter_subset_left.trans (Set.inter_subset_left.trans Set.inter_subset_right)))).isOpen_inter_preimage
      hO2' (hO1.1.2.1 i1 i2).1
    have hConic : f1IsConic W_ov := fun q hq s hs => by
      have hP2cS := h3m1_p2c_scale q hs
      have hS1 : f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) (q.1, s • q.2) =
          ((f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q).1,
            s • (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q).2) := by
        ext k <;> (fin_cases k <;> simp [f1ContactSymplect, f1ContactToPhase, hP2cS] <;> ring)
      have hS2 : opCompPhaseMap O1 cA.affHom i1 j1 (q.1, s • q.2) =
          ((opCompPhaseMap O1 cA.affHom i1 j1 q).1, s • (opCompPhaseMap O1 cA.affHom i1 j1 q).2) := by
        ext k <;> (fin_cases k <;> simp [opCompPhaseMap, f1ContactToPhase, hP2cS] <;> ring)
      exact ⟨⟨⟨⟨⟨(hW_prop i1 j1).2.1 q hq.1.1.1.1.1 s hs, hDA.2.1 q hq.1.1.1.1.2 s hs⟩,
        hDB.2.1 q hq.1.1.1.2 s hs⟩, (hO2.1.2.1 j1 j2).2.1 q hq.1.1.2 s hs⟩,
        by show f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) (q.1, s • q.2) ∈ W_op i2 j2
           rw [hS1]; exact (hW_prop i2 j2).2.1 _ hq.1.2 s hs⟩,
        by show opCompPhaseMap O1 cA.affHom i1 j1 (q.1, s • q.2) ∈ O1.OOp i1 i2
           rw [hS2]; exact (hO1.1.2.1 i1 i2).2.1 _ hq.2 s hs⟩
    have hSubDov : W_ov ⊆ opCompDov O1 O2 cA.affHom i1 i2 j1 j2 ∩ opCompDov O1 O2 cB.affHom i1 i2 j1 j2 := by
      intro q hq
      have hY := (hO2.2.2.2.2.2.1 j1 j2).1 hq.1.1.2
      have hP2cSymp : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) =
          O2.phiY j1 j2 (f1PhaseToContact q) :=
        h3m1_p2c_c2p _ (mul_ne_zero (inv_ne_zero (h3m1_cY_ne_zero hO2 j1 j2 _ hY))
          (h3m1_conic_sector hO2 j1 q ((hO2.1.2.1 j1 j2).2.2 hq.1.1.2)))
      have h1 := (hW_prop i1 j1).2.2.1 hq.1.1.1.1.1
      have h2 := (hW_prop i2 j2).2.2.1 hq.1.2
      have hPh := (hW_prop i1 j1).2.2.2 q hq.1.1.1.1.1
      exact ⟨⟨hq.1.1.2, h1.1.2.1, by rw [← hP2cSymp]; exact h2.1.2.1,
          h1.1.2.2.1, by rw [← hP2cSymp]; exact h2.1.2.2.1, hq.2, h2.1.2.2.2⟩,
        ⟨hq.1.1.2, h1.2.2.1, by rw [← hP2cSymp]; exact h2.2.2.1,
          h1.2.2.2.1, by rw [← hP2cSymp]; exact h2.2.2.2.1, hPh ▸ hq.2, h2.2.2.2.2⟩⟩
    have hSubW : W_ov ⊆ W_op i1 j1 := fun _ hq => hq.1.1.1.1.1
    refine ⟨W_ov, ⟨hO3', hConic, hSubDov, ?_⟩,
      ⟨h3m1_sym_mono (hW_P i1 j1).1 hO3' hConic hSubW,
       ⟨fun d hd q hq => (hW_P i1 j1).2.1.1 d hd q (hSubW hq), fun q hq => (hW_P i1 j1).2.1.2 q (hSubW hq)⟩,
       fun d q hq => (hW_P i1 j1).2.2.1 d q (hSubW hq),
       fun d q hq => (hW_P i1 j1).2.2.2.1 d q (hSubW hq)⟩,
      fun d q hq => hW_ov i1 i2 j1 j2 d q ⟨hSubDov hq, hq.1.1.1.1.1, hq.1.2⟩⟩
    intro ab1 ab2 z ab1' ab2' z' t' ht' p p' hp1 hp2 hp'1 hp'2 hMA hMB
    dsimp only [p, p'] at hp1 hp2 hp'1 hp'2 hMA hMB ⊢
    have hA1 := h3m1_at hO1; have hA2 := h3m1_at hO2
    have hSky1 := (h3m1_sky0 hO1).choose_spec.2.2.2 0 (mem_of_mem_nhds (h3m1_sky0 hO1).choose_spec.1)
    have hSky2At := hSky2.choose_spec.2.2.2 (cA.affHom.base 0) (mem_of_mem_nhds hSky2.choose_spec.1)
    have hp1A := hcA.2.2.1 ab1 ab2 z i1 hp1; have hp1B := hcB.2.2.1 ab1 ab2 z i1 hp1
    have hp2A := hcA.2.2.1 ab1 ab2 z i2 hp2; have hp2B := hcB.2.2.1 ab1 ab2 z i2 hp2
    have hp'1A := (hcA.2.2.2.1 ab1' ab2' z' j1 hp'1).1
    have hp'1B : atlasCoord O2.phiY (O2.Q (cA.affHom.base 0) ab1' ab2' z') j1 ∈ cB.affHom.Vtgt j1 := by
      have h0 := (hcB.2.2.2.1 ab1' ab2' z' j1 (hBase0 ▸ hp'1)).1; exact hBase0.symm ▸ h0
    have hp'2A := (hcA.2.2.2.1 ab1' ab2' z' j2 hp'2).1
    have hp'2B : atlasCoord O2.phiY (O2.Q (cA.affHom.base 0) ab1' ab2' z') j2 ∈ cB.affHom.Vtgt j2 := by
      have h0 := (hcB.2.2.2.1 ab1' ab2' z' j2 (hBase0 ▸ hp'2)).1; exact hBase0.symm ▸ h0
    have hInW1 := hW_cov i1 j1 ab1 ab2 z ab1' ab2' z' t' ht' hp1 hp'1 hp1A hp1B hp'1A hp'1B hMA hMB
    have hSame2 := h3m1_same_trans hA2 (h3m1_same_symm hA2 (h3m1_in_coord hp'1)) (h3m1_in_coord hp'2)
    have hc2Nz : O2.cY j1 j2 (atlasCoord O2.phiY (O2.Q (cA.affHom.base 0) ab1' ab2' z') j1) ≠ 0 :=
      h3m1_cY_ne_zero hO2 j1 j2 _ hSame2.1
    have ht2' : (O2.cY j1 j2 (atlasCoord O2.phiY (O2.Q (cA.affHom.base 0) ab1' ab2' z') j1))⁻¹ * t' ≠ 0 :=
      mul_ne_zero (inv_ne_zero hc2Nz) ht'
    have hSympEq : f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)
        (f1ContactToPhase (atlasCoord O2.phiY (O2.Q (cA.affHom.base 0) ab1' ab2' z') j1) t') =
        f1ContactToPhase (atlasCoord O2.phiY (O2.Q (cA.affHom.base 0) ab1' ab2' z') j2)
          ((O2.cY j1 j2 (atlasCoord O2.phiY (O2.Q (cA.affHom.base 0) ab1' ab2' z') j1))⁻¹ * t') := by
      unfold f1ContactSymplect; rw [h3m1_p2c_c2p _ ht', hSame2.2]; rfl
    have hInW2 : f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)
        (f1ContactToPhase (atlasCoord O2.phiY (O2.Q (cA.affHom.base 0) ab1' ab2' z') j1) t') ∈ W_op i2 j2 := by
      rw [hSympEq]; exact hW_cov i2 j2 ab1 ab2 z ab1' ab2' z' _ ht2' hp2 hp'2 hp2A hp2B hp'2A hp'2B hMA hMB
    have hD1A := h3m1_mk_dgood hO1 hO2 hSky2 hcA.1 ht' hp1 hp'1 hp1A hp'1A hMA
    have hD1B := h3m1_mk_dgood hO1 hO2 hSky2 hcB.1 ht' hp1 hp'1 hp1B hp'1B hMB
    have hInF : AtlasInChart O2.OY (cA.affHom.f (i1, atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i1)) j1 := by
      rcases hMA with ⟨p0, hp0S, hp0V, hp0F⟩
      exact (h3m1_same_trans hA2 (hcA.1.2.2.2.2.2.2.1.1 _ p0 hp1A hp0V
        (h3m1_same_trans hA1 (h3m1_same_symm hA1 (h3m1_in_coord hp1)) hp0S))
        (h3m1_same_trans hA2 hp0F (h3m1_in_coord hp'1))).1
    have hUnz := (hcA.1.2.2.2.2.2.2.2.2.2.2.2.1 i1 _ j1 hp1A hInF).1
    have hInO1 : opCompPhaseMap O1 cA.affHom i1 j1
        (f1ContactToPhase (atlasCoord O2.phiY (O2.Q (cA.affHom.base 0) ab1' ab2' z') j1) t') ∈ O1.OOp i1 i2 := by
      have hPhEq : opCompPhaseMap O1 cA.affHom i1 j1
          (f1ContactToPhase (atlasCoord O2.phiY (O2.Q (cA.affHom.base 0) ab1' ab2' z') j1) t') =
          f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i1)
            (cA.affHom.unit i1 j1 (atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i1) * t') := by
        unfold opCompPhaseMap; dsimp only; rw [h3m1_p2c_c2p _ ht', hD1A.2]; rfl
      rw [hPhEq]; exact (hSky1.2.1 ab1 ab2 z _ (mul_ne_zero hUnz ht')).2.1 i1 i2 hp1 hp2
    exact ⟨⟨⟨⟨⟨hInW1, hD1A.1⟩, hD1B.1⟩, (hSky2At.2.1 ab1' ab2' z' t' ht').2.1 j1 j2 hp'1 hp'2⟩, hInW2⟩, hInO1⟩
  exact ⟨P, hP, hUniq, h3m1_relLT_eq_one cA cB hSpinEq, hOv, fun i1 i2 j1 j2 l_i U_ij V_ij hEq => by
    rcases hOv i1 i2 j1 j2 with ⟨W_ov, hCov, hN⟩; exact ⟨W_ov, hCov, hEq ▸ hN⟩⟩

/-! ### Section 5: Main Theorem -/

theorem S_j_6e_h3m1_moving_domain_restr_and_shadow_v1_v1
    (hFaith : T_h_4c2c_rooted_faithfulness_v1) :
    T_j_6e_h3m1_moving_domain_restr_and_shadow_v1 :=
  ⟨⟨fun Cs Ct V1 V2 => h3m1_pure_domain_restr Cs Ct V1 V2,
    fun hO1 hO2 hArr1 hArr2 hb1 hf1 hi1 hu1 hs1 hVs1 hVt1 hCov1 hb2 hf2 hi2 hu2 hs2 hVs2 hVt2 hCov2 hEq =>
      h3m1_equiv_pure_restr hO1 hO2 hArr1 hArr2 hb1 hf1 hi1 hu1 hs1 hVs1 hVt1 hCov1
        hb2 hf2 hi2 hu2 hs2 hVs2 hVt2 hCov2 hEq⟩,
   fun hO1 hO2 hSky2 hb1 hb2 hh1 hh2 hC1S hC2S hC1T hC2T hInv hEq =>
     h3m1_germ_eq_tgt_nbhd hO1 hO2 hSky2 hb1 hb2 hh1 hh2 hC1S hC2S hC1T hC2T hInv hEq,
   fun CsA CtA CsB CtB => h3m1_shadow_of_iso hFaith CsA CtA CsB CtB⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
