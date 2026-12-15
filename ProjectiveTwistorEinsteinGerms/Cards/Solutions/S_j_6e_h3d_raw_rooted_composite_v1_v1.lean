module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_cover_and_anchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_comp_refinement_assembly_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m2_moving_root_reanchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_pasting_endpoint_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_fintype_anchored_canonical_slice_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_raw_rooted_composite_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma h3d_cal {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) :
    IsCalibratedAffineObject Λ (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h3d_sky0 {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W1, hW1n, hW1o, hW1cov⟩
  rcases (h3d_cal hO).1.2.2.1 with ⟨W2, hW2n, hW2hol⟩
  rcases hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨W3, hW3n, hW3o, hW3mod, _⟩
  rcases _root_.mem_nhds_iff.mp (Filter.inter_mem hW2n (h3d_cal hO).1.2.2.2) with ⟨W4, hW4s, hW4o, h04⟩
  exact ⟨W1 ∩ W3 ∩ W4, Filter.inter_mem (Filter.inter_mem hW1n hW3n) (hW4o.mem_nhds h04),
    (hW1o.inter hW3o).inter hW4o, fun ab1 ab2 y hy => hW2hol ab1 ab2 y ⟨(hW4s hy.1.2).1, hy.2⟩,
    fun x hx => ⟨(hW4s hx.2).2, hW1cov x hx.1.1, hW3mod x hx.1.2⟩⟩

private lemma h3d_near0 {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι}
    {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) : h4IsOpRefinementNear O O' ref 0 := by
  filter_upwards [hRef.2.2.2.2.1, hRef.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.1] with x h1 h2 h3
  exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩

private lemma h3d_at {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) : IsHoloAtlas 5 O.UY O.OY O.phiY := (h3d_cal hO).1.1

private lemma h3d_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h3d_in_coord {ι : Type} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    {p : ι × P9Pt} {i : ι} (h : AtlasInChart O p i) : AtlasSame O φ p (i, atlasCoord φ p i) :=
  ⟨h, rfl⟩

private lemma h3d_anc_fix {ι κ α₀ γ : Type} [Fintype κ] [Fintype α₀] [Fintype γ]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    {x y : MPt} (h1 h2 : y = x)
    {old : H4OriginalRootAtEndpointV1 (α := α₀) O x}
    {C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O') (fun _ => x)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom x b)}
    (hA : j6eRefRootSliceAnchoredTo ref old C) :
    j6eRefRootSliceAnchoredTo ref old
      (@Eq.rec MPt y (fun z _ => H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O') (fun _ => z)
          (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom z b))
        (h2.symm ▸ C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O') (fun _ => y)
          (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom y b)) x h1) := by
  cases h1; exact hA

private lemma h3d_comp_sameAt {ι κ μ α β γ : Type} [Fintype μ] [Fintype α] [Fintype β] [Fintype γ]
    {O0 : IndependentOperatorTuple ι} {O1 : IndependentOperatorTuple κ} {O2 : IndependentOperatorTuple μ}
    {ref1 : κ → ι} {ref2 : μ → κ} {x y : MPt} (h : y = x)
    {C0 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O0) (fun _ => x)
      (fun _ i q => (∃ a, ref1 a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O0.modDom x i)}
    {C1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O1) (fun _ => x)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom x b)}
    {C2 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O2) (fun _ => y)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom y b)}
    {old1 : β → α} {old2 : γ → β}
    (hR2 : IsOpFiniteRefinementV2 O1 O2 ref2) (hNear2 : h4IsOpRefinementNear O1 O2 ref2 x)
    (hSame1 : h4SameOriginalRootSliceV1 C0 C1 old1)
    (hS : (∀ a, (h.symm ▸ C1).index (old2 a) = ref2 (C2.index a)) ∧
      (∀ a, y ∈ (h.symm ▸ C1).X (old2 a) ∧ C2.V a ⊆ (h.symm ▸ C1).V (old2 a)) ∧
      (∀ a, C2.X a = Set.univ) ∧
      (∀ a s, C2.standard a s = (h.symm ▸ C1).standard (old2 a) y) ∧
      (∀ s, C2.flat s = (h.symm ▸ C1).flat y) ∧
      (∀ a s q, (C2.line a).frame.line (s, q) = ((h.symm ▸ C1).line (old2 a)).frame.line (y, q)) ∧
      (∀ a s q, (C2.line a).frame.relativeSquare (s, q) =
        ((h.symm ▸ C1).line (old2 a)).frame.relativeSquare (y, q)) ∧
      (∀ a s, (C2.line a).frame.baseFrame s = ((h.symm ▸ C1).line (old2 a)).frame.baseFrame y) ∧
      ∀ a s (hs : s ∈ C2.X a) p (hp : p ∈ h1SymbolCone (C2.V a)),
        ∃ (hs₀ : y ∈ (h.symm ▸ C1).X (old2 a)) (hp₀ : p ∈ h1SymbolCone ((h.symm ▸ C1).V (old2 a)))
          (e : H1RootGermV1 O2 y (C2.index a) p ≃ H1RootGermV1 O1 y ((h.symm ▸ C1).index (old2 a)) p),
          (∀ v, h1GermAngularReadV1 (C2.line a) s hs p hp v =
            h1GermAngularReadV1 ((h.symm ▸ C1).line (old2 a)) y hs₀ p hp₀ (e v)) ∧
          (∀ v : H1RootGermRepV1 O2 y (C2.index a) p,
            ∃ L : OpModDomLiftsInto O1 y ((h.symm ▸ C1).index (old2 a)) v.U v.W,
              e (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, L, v.at_point, v.rep⟩) ∧
          ∀ v : H1RootGermRepV1 O1 y ((h.symm ▸ C1).index (old2 a)) p,
            let U := v.U ∩ O2.UOp (C2.index a)
            let W := v.W ∩ O2.modDom y (C2.index a)
            ∃ (L : OpModDomLiftsInto O2 y (C2.index a) U W) (hW : p ∈ W)
              (hv : opModIsAnalytic 0 W v.rep.val),
              e.symm (Quot.mk _ v) = Quot.mk _ ⟨U, W, L, hW, ⟨v.rep.val, hv⟩⟩) :
    (∀ b, C1.index (old2 b) = ref2 ((h ▸ C2).index b)) ∧
    (∀ s, (h ▸ C2).flat s = C1.flat x) ∧
    h4SameOriginalRootSliceV1 C0 (h ▸ C2) (old1 ∘ old2) := by
  cases h
  refine ⟨hS.1, hS.2.2.2.2.1,
    fun b => ⟨(hSame1.1 (old2 b)).1, (hS.2.1 b).2.trans (hSame1.1 (old2 b)).2⟩,
    fun b s => (hS.2.2.2.1 b s).trans (hSame1.2.1 (old2 b) x),
    fun b s q => (hS.2.2.2.2.2.2.1 b s q).trans (hSame1.2.2.1 (old2 b) x q),
    fun b s => (hS.2.2.2.2.2.2.2.1 b s).trans (hSame1.2.2.2.1 (old2 b) x),
    fun b s hs p hp => ?_⟩
  rcases hS.2.2.2.2.2.2.2.2 b s hs p hp with ⟨hs1, hp1, e1, he1R, he1F, he1B⟩
  rcases hSame1.2.2.2.2 (old2 b) x hs1 p hp1 with ⟨hs0, hp0, e0, he0R, he0F, he0B⟩
  refine ⟨hs0, hp0, e1.trans e0, fun v => (he1R v).trans (he0R (e1 v)), fun v => ?_, fun v => ?_⟩
  · rcases he1F v with ⟨L1, hL1⟩; rcases he0F ⟨v.U, v.W, L1, v.at_point, v.rep⟩ with ⟨L0, hL0⟩
    exact ⟨L0, by simp [hL1, hL0]⟩
  · rcases he0B v with ⟨L0, hW0, hv0, hEq0⟩
    rcases he1B ⟨v.U ∩ O1.UOp (C1.index (old2 b)), v.W ∩ O1.modDom x (C1.index (old2 b)), L0, hW0, ⟨v.rep.val, hv0⟩⟩ with
      ⟨L1, hW1, hv1, hEq1⟩
    have hUsub : O2.UOp (C2.index b) ⊆ O1.UOp (C1.index (old2 b)) := by rw [hS.1 b]; exact (hR2.1 (C2.index b)).2.2
    have hWsub : O2.modDom x (C2.index b) ⊆ O1.modDom x (C1.index (old2 b)) := by rw [hS.1 b]; exact hNear2.self_of_nhds.2.2.1 (C2.index b)
    have hUeq : (v.U ∩ O1.UOp (C1.index (old2 b))) ∩ O2.UOp (C2.index b) = v.U ∩ O2.UOp (C2.index b) := by
      ext q; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hUsub h.2⟩, h.2⟩⟩
    have hWeq : (v.W ∩ O1.modDom x (C1.index (old2 b))) ∩ O2.modDom x (C2.index b) = v.W ∩ O2.modDom x (C2.index b) := by
      ext q; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hWsub h.2⟩, h.2⟩⟩
    refine ⟨hUeq ▸ hWeq ▸ L1, hWeq ▸ hW1, hWeq ▸ hv1, ?_⟩
    show e1.symm (e0.symm (Quot.mk _ v)) = _; rw [hEq0, hEq1]
    exact Quot.sound ⟨v.U ∩ O2.UOp (C2.index b), v.W ∩ O2.modDom x (C2.index b),
      hUeq ▸ hWeq ▸ L1, hWeq ▸ hW1, hUeq.symm.subset, Subset.rfl, hWeq.symm.subset, Subset.rfl,
      ⟨v.rep.val, hWeq ▸ hv1⟩, ⟨v.rep.val, hWeq ▸ hv1⟩, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl⟩

private lemma h3d_ref_id {Λ : ℂ} {ι : Type} [Fintype ι] {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) : IsOpFiniteRefinementV2 O O id :=
  ⟨fun _ => ⟨rfl, Subset.rfl, Subset.rfl⟩,
   fun _ _ => ⟨Subset.rfl, Subset.rfl⟩, fun _ _ _ => Subset.rfl, fun _ _ _ _ => Subset.rfl,
   by
     filter_upwards [(h3d_cal hO).1.2.2.2] with x hSkyx a b z
     have hSelf : AtlasInChart O.OY (O.Q x a b z) (O.Q x a b z).1 :=
       (hSkyx.1 a b z a b z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
     exact ⟨⟨(O.Q x a b z).1, hSelf, h3d_same_symm (h3d_at hO) (h3d_in_coord hSelf)⟩,
       fun k hk => ⟨h3d_same_symm (h3d_at hO) (h3d_in_coord hk), rfl⟩⟩,
   by
     rcases hO.2.2.2.2.2.2.2.2.1 with ⟨Wph, hWphN, _, hWph⟩
     filter_upwards [hWphN] with x hx a b z t ht
     exact ⟨(hWph x hx a b z t ht).1, (hWph x hx a b z t ht).2.1⟩,
   fun _ _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl,
   fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl,
   Filter.Eventually.of_forall fun _ =>
     ⟨fun _ => Subset.rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
      fun _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩,
   fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl,
   rfl, rfl, rfl, rfl⟩

private lemma h3d_near_id {Λ : ℂ} {ι : Type} [Fintype ι] {O : IndependentOperatorTuple ι} {x0 : MPt}
    (hO : IsIndependentOperatorObjectV2 Λ O) (hSky : h4HasLocalSkyModuleDataV1 O x0) :
    h4IsOpRefinementNear O O id x0 := by
  rcases hSky with ⟨Ws, hWsn, _, _, hWs⟩
  filter_upwards [hWsn] with x hx
  have hWx := hWs x hx
  exact ⟨fun a b z =>
    let hSelf : AtlasInChart O.OY (O.Q x a b z) (O.Q x a b z).1 :=
      (hWx.1.1 a b z a b z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
    ⟨⟨(O.Q x a b z).1, hSelf, h3d_same_symm (h3d_at hO) (h3d_in_coord hSelf)⟩,
      fun k hk => ⟨h3d_same_symm (h3d_at hO) (h3d_in_coord hk), rfl⟩⟩,
    fun a b z t ht => ⟨(hWx.2.1 a b z t ht).1, (hWx.2.1 a b z t ht).2.1⟩,
    fun _ => Subset.rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩

theorem S_j_6e_h3d_raw_rooted_composite_v1_v1
    (hCover : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hS2 : T_h_4c2c_moving_comp_refinement_assembly_v1)
    (hReanchor : T_j_6e_h3m2_moving_root_reanchor_v1)
    (hWindows : T_j_6e_h3d_pasting_endpoint_windows_v1)
    (hSlice : T_j_6e_h3d_fintype_anchored_canonical_slice_v1) :
    T_j_6e_h3d_raw_rooted_composite_v1 := by
  intro Can β hCan hβ Λ ι₃ α₃ _ _ O₃ root₃ hO₃ B₃ M₃
  have hWin₃ := hWindows Can β hCan hβ Λ O₃ root₃ hO₃
  rcases hWin₃ with ⟨δ₃, hδ₃, hδ₃_le, hUse₃⟩
  refine ⟨δ₃, hδ₃, hδ₃_le, ?_⟩
  intro ι₂ α₂ γ₂ γ₃ α₃' _ _ _ _ _ O₂ root₂ hO₂ g oldO₃_y3 r2g r3g C2_g C3_g
    B₂ M₂ y₃ hy hAnc2g hAnc3g hg
  have hWin₂ := hUse₃ O₂ root₂ hO₂ g oldO₃_y3 C2_g C3_g hy hAnc2g hAnc3g hg
  rcases hWin₂ with ⟨hyWin, _, _, δW, hδW, hδW_le, hUse₂⟩
  have hB₃ := hβ Λ O₃ root₃ hO₃
  have hB₂ := hβ Λ O₂ root₂ hO₂
  have hTail₃ := hB₃.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hTail₂ := hB₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hMov₃ := hTail₃.2.2.2.2.1
  have hMov₂ := hTail₂.2.2.2.2.1
  have hY := hMov₃ y₃ hyWin
  have hRadS2 := hS2.1 C2_g C3_g hO₂ hO₃ hB₂.1 hB₃.1
    hTail₂.2.2.2.2.2.2.2.1 hTail₃.2.2.2.2.2.2.2.1 hY.1 hY.2.1 hg
  rcases hRadS2 with ⟨δS, hδS, _, hBuild⟩
  refine ⟨min δW δS, lt_min hδW hδS, (min_le_left _ _).trans hδW_le, ?_⟩
  intro ι₁ α₁ σ₁ σ₂ α₂' α₃'' _ _ _ _ _ _ O₁ root₁ hO₁ f oldO₂_x2 oldO₃_x3 r1f r2f C1_f C2_f
    x₂ x₃ C_O₂ hx hAnc1f hAnc2f hf
  have hxW := Metric.ball_subset_ball (min_le_left δW δS) hx
  have hxS := Metric.ball_subset_ball (min_le_right δW δS) hx
  have hWin := hUse₂ O₁ root₁ hO₁ f oldO₂_x2 oldO₃_x3 C1_f C2_f hxW hAnc1f hAnc2f hf
  have hSky₁ : h4HasLocalSkyModuleDataV1 O₁ 0 := h3d_sky0 hO₁
  have hSky₂ : h4HasLocalSkyModuleDataV1 O₂ x₂ := (hMov₂ x₂ hWin.2.2.1).1
  have hSky₃ : h4HasLocalSkyModuleDataV1 O₃ x₃ := (hMov₃ x₃ hWin.2.2.2.2.2.1).1
  obtain ⟨k_gf_x3, C3_gf_x3, hAnc3, hStd3, hFlat3⟩ :=
    hSlice O₃ O₃ id x₃ oldO₃_x3 hO₃ hO₃ (h3d_ref_id hO₃)
      hSky₃ hSky₃ (h3d_near_id hO₃ hSky₃)
  rcases hAnc1f.2 with ⟨A1, old1f, hA1, hIdx1f, hFlat1f, hSame1f⟩
  rcases hAnc2f.2 with ⟨A2, old2f, hA2, _, hFlat2f, hSame2f⟩
  rcases hAnc3.2 with ⟨A3, old3f, hA3, hIdx3f, hFlat3f, hSame3f⟩
  have hStd1 := hCover.2.2.2.2.2.1 hO₁ hSky₁ root₁ A1 hA1 C1_f old1f hSame1f
  have hStd2 := hCover.2.2.2.2.2.1 hO₂ hSky₂ oldO₂_x2 A2 hA2 C2_f old2f hSame2f
  have hFl1 : C1_f.flat 0 ((false, false), false) f1CalibratedConePt = O₁.coneFrame 0 := by
    rw [hFlat1f 0, hA1.2.2.2.1 0]; exact root₁.reference
  have hFl2 : C2_f.flat x₂ ((false, false), false) f1CalibratedConePt = O₂.coneFrame x₂ := by
    rw [hFlat2f x₂, hA2.2.2.2.1 0]; exact oldO₂_x2.reference
  have hRaw := hBuild C1_f C2_f C3_gf_x3 hO₁ hxS hStd1 hStd2 hStd3 hAnc1f.1 hAnc2f.1
    (fun _ _ h => h) hFl1 hFl2 hFlat3 hf
  rcases hRaw with ⟨K, C2_gf_pb, M_gf, m, n, O1gf, O3gf, p1, p3, mid, h_from, h_to, c,
    γ₁, γ₃, fγ₁, fγ₃, hRaw⟩
  let _ : Fintype γ₁ := fγ₁
  let _ : Fintype γ₃ := fγ₃
  rcases hRaw with ⟨Cs_raw, Ct_raw, os, ot, hc0, hTrans, hSpin, hPhysical,
    hO1gf, hO3gf, hRef1, hRef3, hSkyGf3, hNear3, hFromBase, hFromVsrc, hFromF, hFrom, _,
    hToBase, hToVtgt, hToFinv, hTo, hCovTo, _, hSameSrc, hSameAtSrc, hSameAtTgt, _, _,
    hBase, hCS, hK, hT, hF, hGerm, hRootRaw, _, hGuard⟩
  have hSameSrc' := hCover.2.2.2.2.2.2.1 hRef1 (h3d_near0 hRef1)
    hSameAtSrc.1 hSame1f hSameSrc
  have hSameTgt' := h3d_comp_sameAt (x := x₃) (y := x₃) rfl hRef3 hNear3 hSame3f hSameAtTgt
  have hRootFin := hReanchor.2 Λ O₁ O₃ O1gf O3gf p1 p3 id id
    B₃.data.ρ_O M₃.E_can M₃.φ_can M₃.ψ_can x₃ c root₁ oldO₃_x3
    A1 A3 Cs_raw Ct_raw (old1f ∘ os) (old3f ∘ ot) hc0
    hO₁ hO₃ hO1gf hO3gf hRef1 hRef3 hSky₃ hSkyGf3 hNear3 hA1 hA3
    (fun a => (hIdx1f (os a)).trans (hSameAtSrc.1 a))
    (fun b => (hIdx3f (ot b)).trans (hSameTgt'.1 b))
    (fun y => (hSameAtSrc.2.2.2.2.1 y).trans (hFlat1f 0))
    (fun y => (hSameTgt'.2.1 y).trans (hFlat3f x₃))
    (fun _ _ h => h) (fun _ _ h => h) hSameSrc' hSameTgt'.2.2 hRootRaw
  rcases hRootFin with ⟨k1, k2, Cs, Ct, hCSanc, hCTanc, _, _, hCR⟩
  have hLift : j6eIsAnchoredRefLift O₁ O₃ O1gf O3gf p1 p3 B₃.data.ρ_O
      M₃.E_can M₃.φ_can M₃.ψ_can (h4CompAffHom C_O₂ f.affHom g.affHom) K x₃
      root₁ oldO₃_x3 c := by
    refine ⟨hBase, hCS, hSkyGf3, hNear3, hc0,
      ⟨h_from, h_to, hFromBase, hFromVsrc, hFromF, hFrom, hToBase, hToVtgt, hToFinv, hTo, hCovTo, hGerm⟩,
      k1, k2, Cs, hc0.symm ▸ Ct, hCSanc, ?_, hCR⟩
    exact h3d_anc_fix hc0 hc0 hCTanc
  exact ⟨K, hSpin, hPhysical, C2_gf_pb, k_gf_x3, C3_gf_x3, M_gf, m, n, O1gf, O3gf, p1, p3, mid, c,
    hTrans, hAnc3, hO1gf, hO3gf, hRef1, hRef3, hLift, hGuard, hK, hT, hF⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
