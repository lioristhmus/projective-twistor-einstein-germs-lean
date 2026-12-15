module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_chosen_chart_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_aff_germ_cancellation_and_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_refinement_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_cover_and_anchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m1_moving_domain_restr_and_shadow_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m2_moving_root_reanchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m3a_moving_ref_eval_and_iso_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m3b_moving_germ_comp_and_transfer_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m3c_src_id_rooted_transfer_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b2_moving_ref_germ_helpers_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b1_guarded_ref_restr_and_assoc_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_guarded_source_window_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/- The atlas identities and root restriction calculation are the local
parts of H3b1 needed for its fourth clause. -/

private lemma h3b1_cal {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Λ O) : IsCalibratedAffineObject Λ (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h3b1_at {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Λ O) : IsHoloAtlas 5 O.UY O.OY O.phiY := (h3b1_cal hO).1.1

private lemma h3b1_sky0 {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Λ O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W1, hW1n, hW1o, hW1cov⟩; rcases (h3b1_cal hO).1.2.2.1 with ⟨W2, hW2n, hW2hol⟩
  rcases hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨W3, hW3n, hW3o, hW3mod, _⟩
  rcases _root_.mem_nhds_iff.mp (Filter.inter_mem hW2n (h3b1_cal hO).1.2.2.2) with ⟨W4, hW4s, hW4o, h04⟩
  exact ⟨W1 ∩ W3 ∩ W4, Filter.inter_mem (Filter.inter_mem hW1n hW3n) (hW4o.mem_nhds h04),
    (hW1o.inter hW3o).inter hW4o, fun ab1 ab2 y hy => hW2hol ab1 ab2 y ⟨(hW4s hy.1.2).1, hy.2⟩,
    fun x hx => ⟨(hW4s hx.2).2, hW1cov x hx.1.1, hW3mod x hx.1.2⟩⟩

private lemma h3b1_near0 {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι} (hRef : IsOpFiniteRefinementV2 O O' ref) : h4IsOpRefinementNear O O' ref 0 := by
  filter_upwards [hRef.2.2.2.2.1, hRef.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.1] with x h1 h2 h3; exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩

private lemma h3b1_same_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p : ι × P9Pt} (hp : p.2 ∈ U p.1) : AtlasSame O φ p p := ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩

private lemma h3b1_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h3b1_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt} (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1); exact ⟨h.1, by rw [← h.2, h1.2, h2.2]⟩

private lemma h3b1_in_coord {ι : Type} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt} {p : ι × P9Pt} {i : ι} (h : AtlasInChart O p i) : AtlasSame O φ p (i, atlasCoord φ p i) := ⟨h, rfl⟩

private lemma h3b1_atlasIn_open {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt} {W : ι → Set P9Pt} (hA : IsHoloAtlas 5 U O φ) (hWo : ∀ k, IsOpen (W k)) (i : ι) : IsOpen {y ∈ U i | AtlasIn O φ W (i, y)} := by
  refine isOpen_iff_mem_nhds.mpr fun y ⟨_, q, hqS, hqW⟩ => ?_
  have hOpen : IsOpen (O i q.1 ∩ φ i q.1 ⁻¹' W q.1) := (hA.2.2.2.1 i q.1).continuousOn.isOpen_inter_preimage (hA.2.1 i q.1).1 (hWo q.1)
  exact _root_.mem_nhds_iff.mpr ⟨O i q.1 ∩ φ i q.1 ⁻¹' W q.1, fun y' hy' => ⟨(hA.2.1 i q.1).2 hy'.1, (q.1, φ i q.1 y'), ⟨hy'.1, rfl⟩, hy'.2⟩, hOpen, ⟨hqS.1, by simpa [hqS.2] using hqW⟩⟩

private lemma h3b1_comp_f {ι₁ ι₂ ι₃ : Type} (C₂ : CalibratedAffineTuple ι₂)
    (h12 : CalibratedAffineHom ι₁ ι₂) (h23 : CalibratedAffineHom ι₂ ι₃) (p : ι₁ × P9Pt)
    (hEx : ∃ j, AtlasInChart C₂.O (h12.f p) j ∧ atlasCoord C₂.phi (h12.f p) j ∈ h23.Vsrc j) :
    (h4CompAffHom C₂ h12 h23).f p = h23.f (hEx.choose, atlasCoord C₂.phi (h12.f p) hEx.choose) := by
  dsimp only [h4CompAffHom]; split_ifs; rfl

private lemma h3b1_comp_unit {ι₁ ι₂ ι₃ : Type} (C₂ : CalibratedAffineTuple ι₂)
    (h12 : CalibratedAffineHom ι₁ ι₂) (h23 : CalibratedAffineHom ι₂ ι₃) (i : ι₁) (k : ι₃) (y : P9Pt)
    (hEx : ∃ j, AtlasInChart C₂.O (h12.f (i, y)) j ∧ atlasCoord C₂.phi (h12.f (i, y)) j ∈ h23.Vsrc j) :
    (h4CompAffHom C₂ h12 h23).unit i k y =
      h23.unit hEx.choose k (atlasCoord C₂.phi (h12.f (i, y)) hEx.choose) * h12.unit i hEx.choose y := by
  dsimp only [h4CompAffHom]; split_ifs; rfl

private lemma h3b1_id_cmp {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) :
    IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O)
      (idCalibratedAffineHom (opToCalibratedAffine O)) := by
  have hC := h3b1_cal hO; have hA := h3b1_at hO
  have hIdHol : ∀ p : ι × P9Pt, p.2 ∈ O.UY p.1 →
      ∃ j, IsAtlasHolAt O.OY O.phiY (fun x => (p.1, x)) p.2 j := fun p hp =>
    ⟨p.1, Filter.mem_of_superset ((hA.1 p.1).mem_nhds hp) fun y hy => show y ∈ O.OY p.1 p.1 by rw [(hA.2.2.1 p.1).1]; exact hy,
      differentiableAt_id.congr_of_eventuallyEq
        (Filter.mem_of_superset ((hA.1 p.1).mem_nhds hp) fun y hy => (hA.2.2.1 p.1).2 y hy)⟩
  have hNb : IsAtlasNbhd O.UY O.OY O.phiY O.UY {p | ∃ a b z, p = O.Q 0 a b z} :=
    ⟨fun i => ⟨hA.1 i, Subset.rfl⟩, by
      rintro p ⟨a, b, z, rfl⟩
      have hSelf : AtlasInChart O.OY (O.Q 0 a b z) (O.Q 0 a b z).1 :=
        ((h3b1_sky0 hO).choose_spec.2.2.2 0 (mem_of_mem_nhds (h3b1_sky0 hO).choose_spec.1)).1.1
          a b z a b z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩ |>.1
      have hMem := (hA.2.1 _ _).2 hSelf
      exact ⟨O.Q 0 a b z, h3b1_same_refl hA hMem, hMem⟩⟩
  refine ⟨analyticAt_id, rfl, hasFDerivAt_id 0, hNb, hNb,
    ⟨fun _ _ _ _ h => h, hIdHol⟩, ⟨fun _ _ _ _ h => h, hIdHol⟩,
    fun _ _ ⟨p0, h1, h2, h3⟩ => ⟨p0, h3b1_same_symm hA h3, h2, h3b1_same_symm hA h1⟩,
    fun _ _ ⟨p0, h1, h2, h3⟩ => ⟨p0, h3b1_same_symm hA h3, h2, h3b1_same_symm hA h1⟩,
    fun i j => ⟨(hC.1.2.1.1.1 i j).mono fun _ hy => hy.2, (hC.2.2.2.1.1 i j).mono fun _ hy => hy.2⟩,
    fun i y j _ hIn => ⟨by
        intro h0
        have h := hC.1.2.1.1.2.2 i j i y hIn (hA.2.2.2.2.1 i j hIn)
        have h1 : O.cY i i y = 1 := hC.1.2.1.1.2.1 i y ((hA.2.1 i j).2 hIn)
        dsimp only [idCalibratedAffineHom, opToCalibratedAffine] at h0 h; rw [h0, mul_zero, h1] at h; exact one_ne_zero h.symm,
      fun v => hC.1.2.1.2.2.2.2 i j y hIn v⟩,
    fun i i2 j j2 y y2 _ _ hSame hIn1 hIn2 => by
      have hS1 : y ∈ O.OY i i2 := hSame.1; have hS2 : O.phiY i i2 y = y2 := hSame.2
      have hIn1' : y ∈ O.OY i j := hIn1; have hIn2' : y2 ∈ O.OY i2 j2 := hIn2
      have h1 := hC.1.2.1.1.2.2 i i2 j2 y hS1 (by change O.phiY i i2 y ∈ O.OY i2 j2; rw [hS2]; exact hIn2')
      have hIn12 : O.phiY i j y ∈ O.OY j j2 := (h3b1_same_trans hA (h3b1_same_symm hA (h3b1_in_coord hIn1))
        (h3b1_same_trans hA hSame (h3b1_in_coord hIn2))).1
      have h2 := hC.1.2.1.1.2.2 i j j2 y hIn1' hIn12
      have ha1 := hC.2.2.2.1.2.2 i i2 j2 y hS1 (by change O.phiY i i2 y ∈ O.OY i2 j2; rw [hS2]; exact hIn2')
      have ha2 := hC.2.2.2.1.2.2 i j j2 y hIn1' hIn12
      dsimp only [opToCalibratedAffine] at h1 h2 ha1 ha2
      dsimp only [idCalibratedAffineHom, opToCalibratedAffine, atlasCoord, id_eq]
      rw [← hS2]; exact ⟨by rw [h1, h2], by linear_combination ha2 - ha1⟩,
    ?_⟩
  filter_upwards [hC.1.2.2.2, hC.2.2.2.2.1] with x hx hLift
  refine ⟨fun a z => (a, z), fun b z => (b, z), fun ab1 ab2 z => ⟨?_, fun i j hi _ _ hjQ => ?_⟩⟩
  · have hMem := (hA.2.1 _ _).2 (hx.1 ab1 ab2 z ab1 ab2 z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
    exact ⟨O.Q x ab1 ab2 z, h3b1_same_refl hA hMem, hMem, h3b1_same_refl hA hMem⟩
  · exact hLift.2.2.2.1 ab1 ab2 z i j hi hjQ

private lemma h3b1_same_root_comp_at {ι₀ ι κ α β γ : Type} [Fintype κ] [Fintype α] [Fintype β] [Fintype γ]
    {O₀ : IndependentOperatorTuple ι₀} {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ}
    {x2 : MPt} {rA : MPt → ι₀ → H3ModQ → Prop} {rB : MPt → ι → H3ModQ → Prop} {rC : MPt → κ → H3ModQ → Prop}
    {CA : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O₀) (fun _ => x2) rA}
    {CB : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => x2) rB}
    {CC : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O') (fun _ => x2) rC}
    {old1 : β → α} {old2 : γ → β} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref)
    (hNear : h4IsOpRefinementNear O O' ref x2)
    (hSame1 : h4SameOriginalRootSliceV1 CA CB old1)
    (hIdx2 : ∀ c, CB.index (old2 c) = ref (CC.index c))
    (hX : ∀ c, x2 ∈ CB.X (old2 c) ∧ CC.V c ⊆ CB.V (old2 c))
    (hStd : ∀ c s, CC.standard c s = CB.standard (old2 c) x2)
    (hSq : ∀ c s q, (CC.line c).frame.relativeSquare (s, q) = (CB.line (old2 c)).frame.relativeSquare (x2, q))
    (hBf : ∀ c s, (CC.line c).frame.baseFrame s = (CB.line (old2 c)).frame.baseFrame x2)
    (hGerm : ∀ c s (hs : s ∈ CC.X c) p (hp : p ∈ h1SymbolCone (CC.V c)),
      ∃ (hs₀ : x2 ∈ CB.X (old2 c)) (hp₀ : p ∈ h1SymbolCone (CB.V (old2 c)))
        (e : H1RootGermV1 O' x2 (CC.index c) p ≃ H1RootGermV1 O x2 (CB.index (old2 c)) p),
        (∀ v, h1GermAngularReadV1 (CC.line c) s hs p hp v =
          h1GermAngularReadV1 (CB.line (old2 c)) x2 hs₀ p hp₀ (e v)) ∧
        (∀ v : H1RootGermRepV1 O' x2 (CC.index c) p,
          ∃ L : OpModDomLiftsInto O x2 (CB.index (old2 c)) v.U v.W,
            e (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, L, v.at_point, v.rep⟩) ∧
        ∀ v : H1RootGermRepV1 O x2 (CB.index (old2 c)) p,
          let U := v.U ∩ O'.UOp (CC.index c)
          let W := v.W ∩ O'.modDom x2 (CC.index c)
          ∃ (L : OpModDomLiftsInto O' x2 (CC.index c) U W) (hW : p ∈ W) (hv : opModIsAnalytic 0 W v.rep.val),
            e.symm (Quot.mk _ v) = Quot.mk _ ⟨U, W, L, hW, ⟨v.rep.val, hv⟩⟩) :
    h4SameOriginalRootSliceV1 CA CC (old1 ∘ old2) := by
  refine ⟨fun c => ⟨(hSame1.1 (old2 c)).1, (hX c).2.trans (hSame1.1 (old2 c)).2⟩,
    fun c s => (hStd c s).trans (hSame1.2.1 (old2 c) x2),
    fun c s q => (hSq c s q).trans (hSame1.2.2.1 (old2 c) x2 q),
    fun c s => (hBf c s).trans (hSame1.2.2.2.1 (old2 c) x2),
    fun c s hs p hp => ?_⟩
  rcases hGerm c s hs p hp with ⟨hsB, hpB, e1, he1R, he1F, he1B⟩
  rcases hSame1.2.2.2.2 (old2 c) x2 hsB p hpB with ⟨hsA, hpA, e2, he2R, he2F, he2B⟩
  refine ⟨hsA, hpA, e1.trans e2, fun v => (he1R v).trans (he2R (e1 v)), fun v => ?_, fun v => ?_⟩
  · rcases he1F v with ⟨L1, hL1⟩
    rcases he2F ⟨v.U, v.W, L1, v.at_point, v.rep⟩ with ⟨L2, hL2⟩
    exact ⟨L2, by simp [hL1, hL2]⟩
  · rcases he2B v with ⟨L2, hW2, hv2, hEq2⟩
    rcases he1B ⟨v.U ∩ O.UOp (CB.index (old2 c)), v.W ∩ O.modDom x2 (CB.index (old2 c)), L2, hW2, ⟨v.rep.val, hv2⟩⟩ with
      ⟨L1, hW1, hv1, hEq1⟩
    have hUeq : (v.U ∩ O.UOp (CB.index (old2 c))) ∩ O'.UOp (CC.index c) = v.U ∩ O'.UOp (CC.index c) := by
      ext q; constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, hIdx2 c ▸ (hRef.1 (CC.index c)).2.2 h2⟩, h2⟩
    have hWeq : (v.W ∩ O.modDom x2 (CB.index (old2 c))) ∩ O'.modDom x2 (CC.index c) = v.W ∩ O'.modDom x2 (CC.index c) := by
      ext q; constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, hIdx2 c ▸ (hNear.self_of_nhds).2.2.1 (CC.index c) h2⟩, h2⟩
    refine ⟨hUeq ▸ hWeq ▸ L1, hWeq ▸ hW1, hWeq ▸ hv1, ?_⟩
    show e1.symm (e2.symm (Quot.mk _ v)) = _
    rw [hEq2, hEq1]
    exact Quot.sound ⟨v.U ∩ O'.UOp (CC.index c), v.W ∩ O'.modDom x2 (CC.index c),
      hUeq ▸ hWeq ▸ L1, hWeq ▸ hW1, hUeq.symm.subset, Subset.rfl, hWeq.symm.subset, Subset.rfl,
      ⟨v.rep.val, hWeq ▸ hv1⟩, ⟨v.rep.val, hWeq ▸ hv1⟩, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl⟩

/-- First intersect the comparison domain with the given source windows.
The second restriction inside the affine germ agreement locus preserves
this inclusion. The final target restriction controls the phase map. -/
theorem S_9_12_guarded_source_window_v1_v1
    (hChosen : T_h_4c2c_chosen_chart_restriction_v1)
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hRefRestr : T_h_4c2c_refinement_restriction_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hh3m1 : T_j_6e_h3m1_moving_domain_restr_and_shadow_v1)
    (hh3m2 : T_j_6e_h3m2_moving_root_reanchor_v1)
    (hh3m3a : T_j_6e_h3m3a_moving_ref_eval_and_iso_v1)
    (hh3m3b : T_j_6e_h3m3b_moving_germ_comp_and_transfer_v1)
    (hh3m3c : T_j_6e_h3m3c_src_id_rooted_transfer_v1)
    (hh3b2 : T_j_6e_h3b2_moving_ref_germ_helpers_v1)
    (hh3b1 : T_j_6e_h3b1_guarded_ref_restr_and_assoc_v1) :
    T_9_12_guarded_source_window_v1 := by
  intro Λ ι₀ κ₀ κ α₀ β₀ γ₁ δ₁ _ _ _ _ _ m n₂ O₁₀ O₂₀ O₁ O₂ O₂' b1 b2 r2 h_to2
    ρ E φ ψ c oldS oldT r1c r2c Cs Ct Wsrc
  dsimp only
  intro hO₁₀ hO₂₀ hO₁ hO₂ hO₂' hR1₀ hR2₀ hR2 hSky2₀ hSky2 hSky2' hNear2₀ hNear2
    hT2b hT2t hT2i hT2c hT2cov hAncS hAncT hc hWin
  have hA1 := h3b1_at hO₁; have hA2 := h3b1_at hO₂; have hA2' := h3b1_at hO₂'
  rcases hAncS with ⟨hKeepS, CsA, old1A, hAnc1A, hIdx1A, hFl1A, hSame1A⟩
  rcases hAncT with ⟨hKeepT, CtA, old2A, hAnc2A, hIdx2A, hFl2A, hSame2A⟩
  let x2 := c.affHom.base 0
  let r0 : Fin m → Fin m := id
  let U₀ : Fin m → Set P9Pt := fun i => c.affHom.Vsrc (r0 i) ∩ Wsrc (r0 i)
  have hCov0 : h4c2c_chartsCoverSky O₁ 0 r0 U₀ := fun a b z => by
    rcases (h3b1_sky0 hO₁).choose_spec.2.2.2 0 (mem_of_mem_nhds (h3b1_sky0 hO₁).choose_spec.1) with ⟨_, _, hMod⟩
    rcases hMod.2.2.2.1 a b z with ⟨i, h1, h2, hIn⟩
    exact ⟨i, h1, h2, hIn,
      hc.2.2.1 (O₁.modPatch i).1 (O₁.modPatch i).2 (p1p1Coord (a, b) (O₁.modPatch i) z) i hIn,
      hWin.2 (O₁.modPatch i).1 (O₁.modPatch i).2 (p1p1Coord (a, b) (O₁.modPatch i) z) i hIn⟩
  rcases hChosen Λ (Fin m) m O₁ r0 U₀ hO₁
      (fun i => (hc.1.2.2.2.2.1.1 (r0 i)).1.inter (hWin.1 (r0 i)).1)
      (fun i _ hy => (hWin.1 (r0 i)).2 hy.2) hCov0 with ⟨R0⟩
  let O₁_r := R0.object
  have hO1r : IsIndependentOperatorObjectV2 Λ O₁_r := R0.independent
  have hR0 : IsOpFiniteRefinementV2 O₁ O₁_r r0 := R0.finite
  have hA1r := h3b1_at hO1r
  have hStdS : h4RootSliceStandardAtV1 Cs :=
    hCoverAnc.2.2.2.2.2.1 hO₁₀ (h3b1_sky0 hO₁₀) oldS CsA hAnc1A Cs old1A hSame1A
  have hStdT : h4RootSliceStandardAtV1 Ct :=
    hCoverAnc.2.2.2.2.2.1 hO₂₀ hSky2₀ oldT CtA hAnc2A Ct old2A hSame2A
  have hFlS0 : Cs.flat 0 ((false, false), false) f1CalibratedConePt = O₁.coneFrame 0 := by
    rw [hFl1A 0, hAnc1A.2.2.2.1 0, hR1₀.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact oldS.reference
  have hFlT0 : Ct.flat x2 ((false, false), false) f1CalibratedConePt = O₂.coneFrame x2 := by
    rw [hFl2A x2, hAnc2A.2.2.2.1 0, congrFun hR2₀.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x2]; exact oldT.reference
  rcases hRefRestr.2.1 Cs Ct hO₁ hO₂ hO1r hO₂' hR0 hR2 (h3b1_sky0 hO₁) hSky2 (h3b1_sky0 hO1r) hSky2'
      (h3b1_near0 hR0) hNear2 R0.fromBase (R0.fromSrc.trans R0.chart.symm) R0.fromMap R0.backward hT2b hT2t hT2i hT2c hT2cov
      (fun a _ hy => ((congrFun R0.chart a).le hy).1) hStdS hStdT
      (fun a q hq => hKeepS (r0 a) q (((h3b1_near0 hR0).self_of_nhds).2.2.1 a hq))
      (fun b q hq => hKeepT (r2 b) q ((hNear2.self_of_nhds).2.2.1 b hq))
      hFlS0 hFlT0 hc with
    ⟨c_r, γr, δr, fγr, fδr, Cs_r, Ct_r, old1_r, old2_r, hcr0,
      hcrBase, hcrSpin, hcrK, hcrT, hcrF, hcrGerm, hSameSr, hIdxSr, hFlSr,
      hIdxTr, hXTr, hStdTr, hFlTr, hSqTr, hBfTr, hGermTr, hcrRoot⟩
  let _ := fγr; let _ := fδr
  rcases hcrGerm.1 with ⟨_, W, hWn, _, hWm, hWu⟩
  let U_E : Fin m → Set P9Pt := fun a => c_r.affHom.Vsrc a ∩ {y ∈ O₁_r.UY a | AtlasIn O₁_r.OY O₁_r.phiY W (a, y)}
  have hUEo : ∀ a, IsOpen (U_E a) := fun a =>
    (hcrRoot.1.2.2.2.2.1.1 a).1.inter (h3b1_atlasIn_open hA1r (fun k => (hWn.1 k).1) a)
  have hUEsub : ∀ a, U_E a ⊆ O₁_r.UY a := fun a _ hy => hy.2.1
  have hCovE : h4c2c_chartsCoverSky O₁_r 0 id U_E := fun a b z => by
    rcases (h3b1_sky0 hO1r).choose_spec.2.2.2 0 (mem_of_mem_nhds (h3b1_sky0 hO1r).choose_spec.1) with ⟨_, _, hMod⟩
    rcases hMod.2.2.2.1 a b z with ⟨u, h1, h2, hIn⟩
    rcases hWn.2 _ ⟨(O₁_r.modPatch u).1, (O₁_r.modPatch u).2, p1p1Coord (a, b) (O₁_r.modPatch u) z, rfl⟩ with ⟨q, hqS, hqW⟩
    exact ⟨u, h1, h2, hIn, hcrRoot.2.2.1 (O₁_r.modPatch u).1 (O₁_r.modPatch u).2 (p1p1Coord (a, b) (O₁_r.modPatch u) z) u hIn,
      (hA1r.2.1 u _).2 (hA1r.2.2.2.2.1 _ u hIn),
      q, h3b1_same_trans hA1r (h3b1_same_symm hA1r (h3b1_in_coord hIn)) hqS, hqW⟩
  rcases hChosen Λ (Fin m) m O₁_r id U_E hO1r hUEo hUEsub hCovE with ⟨RE⟩
  let O₁_E := RE.object
  have hO1E : IsIndependentOperatorObjectV2 Λ O₁_E := RE.independent
  have hRE : IsOpFiniteRefinementV2 O₁_r O₁_E id := RE.finite
  have hR1OE : IsOpFiniteRefinementV2 O₁ O₁_E r0 := hAffGerm.1 hO₁ hO1r hO1E hR0 hRE
  have hA1E := h3b1_at hO1E
  -- Canonical h_from1_E : O₁_E → O₁ by H3b1, clause 3
  rcases hh3b1.2.2.1.1 O₁ O₁_r O₁_E r0 id R0.fromHom RE.fromHom hO₁ hO1r hO1E hR0 hRE
      R0.fromBase (R0.fromSrc.trans R0.chart.symm) R0.fromMap R0.backward
      RE.fromBase (RE.fromSrc.trans RE.chart.symm) RE.fromMap RE.backward with
    ⟨h_from1E, hFEb, hFEs, hFEf, hFEc⟩
  have hR2id : IsOpFiniteRefinementV2 O₂' O₂' id :=
    ⟨fun _ => ⟨rfl, Subset.rfl, Subset.rfl⟩,
     fun _ _ => ⟨Subset.rfl, Subset.rfl⟩,
     fun _ _ _ => Subset.rfl,
     fun _ _ _ _ => Subset.rfl,
     by
       filter_upwards [(h3b1_cal hO₂').1.2.2.2] with x hSkyx a b z
       have hSelf : AtlasInChart O₂'.OY (O₂'.Q x a b z) (O₂'.Q x a b z).1 :=
         (hSkyx.1 a b z a b z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
       exact ⟨⟨(O₂'.Q x a b z).1, hSelf, h3b1_same_symm hA2' (h3b1_in_coord hSelf)⟩,
         fun k hk => ⟨h3b1_same_symm hA2' (h3b1_in_coord hk), rfl⟩⟩,
     by
       rcases hO₂'.2.2.2.2.2.2.2.2.1 with ⟨Wph, hWphN, _, hWph⟩
       filter_upwards [hWphN] with x hx a b z t ht
       exact ⟨(hWph x hx a b z t ht).1, (hWph x hx a b z t ht).2.1⟩,
     fun _ _ _ _ => ⟨rfl, rfl, rfl⟩,
     fun _ _ _ => rfl,
     fun _ _ _ _ _ => rfl,
     fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
     fun _ _ _ _ _ _ => rfl,
     Filter.Eventually.of_forall fun _ =>
       ⟨fun _ => Subset.rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
        fun _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩,
     fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl,
     rfl, rfl, rfl, rfl⟩
  have hNear2id : h4IsOpRefinementNear O₂' O₂' id x2 := by
    rcases hSky2' with ⟨Ws, hWsn, _, _, hWs⟩
    filter_upwards [hWsn] with x hx
    have hWx := hWs x hx
    exact ⟨fun a b z =>
      let hSelf : AtlasInChart O₂'.OY (O₂'.Q x a b z) (O₂'.Q x a b z).1 :=
        (hWx.1.1 a b z a b z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
      ⟨⟨(O₂'.Q x a b z).1, hSelf, h3b1_same_symm hA2' (h3b1_in_coord hSelf)⟩,
        fun k hk => ⟨h3b1_same_symm hA2' (h3b1_in_coord hk), rfl⟩⟩,
      fun a b z t ht => ⟨(hWx.2.1 a b z t ht).1, (hWx.2.1 a b z t ht).2.1⟩,
      fun _ => Subset.rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
      fun _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
  let h_to2_id : CalibratedAffineHom (Fin n₂) (Fin n₂) := idCalibratedAffineHom (opToCalibratedAffine O₂')
  have hTidb : h_to2_id.base = id := rfl
  have hTidt : h_to2_id.Vtgt = O₂'.UY := rfl
  have hTidi : h_to2_id.fInv = fun p => (id p.1, p.2) := rfl
  have hTidc : IsCalibratedAffineComparison (opToCalibratedAffine O₂') (opToCalibratedAffine O₂') h_to2_id :=
    h3b1_id_cmp hO₂'
  have hTidcov : ∀ a b z j, AtlasInChart O₂'.OY (O₂'.Q x2 a b z) j →
      atlasCoord O₂'.phiY (O₂'.Q x2 a b z) j ∈ h_to2_id.Vsrc j :=
    fun _ _ _ j hj => (hA2'.2.1 j _).2 (hA2'.2.2.2.2.1 _ j hj)
  have hCrInvSky : ∀ a b z, ∃ a' b' z', AtlasMapsTo O₂'.OY O₂'.phiY O₁_r.OY O₁_r.phiY
      c_r.affHom.Vtgt c_r.affHom.fInv (O₂'.Q (c_r.affHom.base 0) a b z) (O₁_r.Q 0 a' b' z') := by
    intro a b z
    rcases hcrRoot.2.2.2.2.2.2.2.2.2.2 with ⟨cover, hCov, _⟩
    rcases hCov a b z with ⟨R, _, w, hP1, hWin⟩
    rcases hcrRoot.1.2.2.2.2.2.2.2.2.1 _ _ (R.P.spec.2.2.2.2.2.2.2.1 ![w.1, w.2] (R.in_parent hWin)).2.2 with
      ⟨q0, hq0S, hq0V, hq0I⟩
    have hP1S := ((hcr0.symm ▸ hSky2').choose_spec.2.2.2 (c_r.affHom.base 0)
      (mem_of_mem_nhds (hcr0.symm ▸ hSky2').choose_spec.1)).1.1
      a b z (O₂'.modPatch R.P.j).1 (O₂'.modPatch R.P.j).2 w hP1
    exact ⟨(O₁_r.modPatch R.P.i).1, (O₁_r.modPatch R.P.i).2,
      (R.P.angle ![w.1, w.2] 0, R.P.angle ![w.1, w.2] 1),
      q0, h3b1_same_trans hA2' hP1S hq0S, hq0V, hq0I⟩
  rcases hAffGerm.2.2.2.2.2.2 hO1r hO₂' hO1E hO₂' hRE hR2id (hcr0.symm ▸ hSky2') (h3b1_sky0 hO1E) (hcr0.symm ▸ hSky2')
      (h3b1_near0 hRE) (hcr0.symm ▸ hNear2id) RE.fromBase (RE.fromSrc.trans RE.chart.symm) RE.fromMap RE.backward
      hTidb hTidt hTidi hTidc (hcr0.symm ▸ hTidcov) hcrRoot.1 hcrRoot.2.2.1
      (fun a b z j hj => (hcrRoot.2.2.2.1 a b z j hj).1) hCrInvSky with
    ⟨hE, hEb, hEVs, hEVt, _, hEfInv, hEMaps, hEunit, hEArr, hECovS, hECovT, hEGerm⟩
  have hSameS_E_raw : h4SameOriginalRootSliceV1 CsA Cs_r (old1A ∘ old1_r) :=
    hCoverAnc.2.2.2.2.2.2.1 hR0 (h3b1_near0 hR0) hIdxSr hSame1A hSameSr
  have hSameT_E_raw : h4SameOriginalRootSliceV1 CtA Ct_r (old2A ∘ old2_r) :=
    h3b1_same_root_comp_at hR2 hNear2 hSame2A hIdxTr hXTr hStdTr hSqTr hBfTr hGermTr
  have hStdSr : h4RootSliceStandardAtV1 Cs_r :=
    hCoverAnc.2.2.2.2.2.1 hO₁₀ (h3b1_sky0 hO₁₀) oldS CsA hAnc1A Cs_r (old1A ∘ old1_r) hSameS_E_raw
  have hStdTr' : h4RootSliceStandardAtV1 Ct_r :=
    hCoverAnc.2.2.2.2.2.1 hO₂₀ hSky2₀ oldT CtA hAnc2A Ct_r (old2A ∘ old2_r) hSameT_E_raw
  have hFlSr0 : Cs_r.flat 0 ((false, false), false) f1CalibratedConePt = O₁_r.coneFrame 0 := by
    rw [hFlSr 0, hFlS0, congrFun hR0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 0]
  have hFlTr0 : Ct_r.flat x2 ((false, false), false) f1CalibratedConePt = O₂'.coneFrame x2 := by
    rw [hFlTr x2, hFlT0, congrFun hR2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x2]
  have hStdTr_cr : h4RootSliceStandardAtV1 (hcr0.symm ▸ Ct_r) := by
    have hCast : ∀ {y : MPt} (hy : y = c.affHom.base 0), h4RootSliceStandardAtV1 (hy.symm ▸ Ct_r) := by
      intro y hy; subst hy; exact hStdTr'
    exact hCast hcr0
  have hFlTr_cr : (hcr0.symm ▸ Ct_r).flat (c_r.affHom.base 0) ((false, false), false) f1CalibratedConePt =
      O₂'.coneFrame (c_r.affHom.base 0) := by
    have hCast : ∀ {y : MPt} (hy : y = c.affHom.base 0),
        (hy.symm ▸ Ct_r).flat y ((false, false), false) f1CalibratedConePt = O₂'.coneFrame y := by
      intro y hy; subst hy; exact hFlTr0
    exact hCast hcr0
  rcases hRefRestr.2.1 Cs_r (hcr0.symm ▸ Ct_r) hO1r hO₂' hO1E hO₂' hRE hR2id
      (h3b1_sky0 hO1r) (hcr0.symm ▸ hSky2') (h3b1_sky0 hO1E) (hcr0.symm ▸ hSky2')
      (h3b1_near0 hRE) (hcr0.symm ▸ hNear2id) RE.fromBase (RE.fromSrc.trans RE.chart.symm) RE.fromMap RE.backward
      hTidb hTidt hTidi hTidc (hcr0.symm ▸ hTidcov)
      (fun a => (congrFun RE.chart a).le.trans Set.inter_subset_left) hStdSr hStdTr_cr
      (fun a q hq => ((h3b1_near0 hRE).self_of_nhds).2.2.1 a hq)
      (fun b q hq => by simpa [hcr0] using hq) hFlSr0 hFlTr_cr hcrRoot with
    ⟨c_ref0, γe, δe, fγe, fδe, Cs_e0, Ct_e0, old1_e0, old2_e0, hce0,
      hceBase, hceSpin, hceK, hceT, hceF, hceGerm, hSameSe0, hIdxSe0, hFlSe0,
      hIdxTe0, hXTe0, hStdTe0, hFlTe0, hSqTe0, hBfTe0, hGermTe0, hceRoot⟩
  let _ := fγe; let _ := fδe
  have hSameSe : h4SameOriginalRootSliceV1 CsA Cs_e0 ((old1A ∘ old1_r) ∘ old1_e0) :=
    hCoverAnc.2.2.2.2.2.2.1 hRE (h3b1_near0 hRE) hIdxSe0 hSameS_E_raw hSameSe0
  have hce0' : c_ref0.affHom.base 0 = c.affHom.base 0 := hce0.trans hcr0
  have hReanchor : ∀ {y : MPt} (hy : y = c.affHom.base 0)
      (Ct_e : H1SlitProjectiveCalibrationAtlasV1 (α := δe) (fun _ : MPt => O₂') (fun _ => y)
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O₂'.modDom y b))
      (hce : c_ref0.affHom.base 0 = y),
      (∀ b, (hy.symm ▸ Ct_r).index (old2_e0 b) = id (Ct_e.index b)) →
      (∀ b, y ∈ (hy.symm ▸ Ct_r).X (old2_e0 b) ∧ Ct_e.V b ⊆ (hy.symm ▸ Ct_r).V (old2_e0 b)) →
      (∀ b s, Ct_e.standard b s = (hy.symm ▸ Ct_r).standard (old2_e0 b) y) →
      (∀ s, Ct_e.flat s = (hy.symm ▸ Ct_r).flat y) →
      (∀ b s q, (Ct_e.line b).frame.relativeSquare (s, q) = ((hy.symm ▸ Ct_r).line (old2_e0 b)).frame.relativeSquare (y, q)) →
      (∀ b s, (Ct_e.line b).frame.baseFrame s = ((hy.symm ▸ Ct_r).line (old2_e0 b)).frame.baseFrame y) →
      (∀ b s (hs : s ∈ Ct_e.X b) p (hp : p ∈ h1SymbolCone (Ct_e.V b)),
        ∃ (hs₀ : y ∈ (hy.symm ▸ Ct_r).X (old2_e0 b)) (hp₀ : p ∈ h1SymbolCone ((hy.symm ▸ Ct_r).V (old2_e0 b)))
          (e : H1RootGermV1 O₂' y (Ct_e.index b) p ≃ H1RootGermV1 O₂' y ((hy.symm ▸ Ct_r).index (old2_e0 b)) p),
          (∀ v, h1GermAngularReadV1 (Ct_e.line b) s hs p hp v =
            h1GermAngularReadV1 ((hy.symm ▸ Ct_r).line (old2_e0 b)) y hs₀ p hp₀ (e v)) ∧
          (∀ v : H1RootGermRepV1 O₂' y (Ct_e.index b) p,
            ∃ L : OpModDomLiftsInto O₂' y ((hy.symm ▸ Ct_r).index (old2_e0 b)) v.U v.W,
              e (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, L, v.at_point, v.rep⟩) ∧
          ∀ v : H1RootGermRepV1 O₂' y ((hy.symm ▸ Ct_r).index (old2_e0 b)) p,
            let U := v.U ∩ O₂'.UOp (Ct_e.index b)
            let W := v.W ∩ O₂'.modDom y (Ct_e.index b)
            ∃ (L : OpModDomLiftsInto O₂' y (Ct_e.index b) U W) (hW : p ∈ W) (hv : opModIsAnalytic 0 W v.rep.val),
              e.symm (Quot.mk _ v) = Quot.mk _ ⟨U, W, L, hW, ⟨v.rep.val, hv⟩⟩) →
      IsRootedOpPhysicalComparisonV1 O₁_E O₂' ρ E φ ψ c_ref0 Cs_e0 (hce.symm ▸ Ct_e) →
      ∃ (kE1 kE2 : ℕ)
        (Cs_E : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kE1) (fun _ : MPt => O₁_E)
          (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁_E.modDom 0 a))
        (Ct_E : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kE2) (fun _ : MPt => O₂')
          (fun _ => c.affHom.base 0) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O₂'.modDom (c.affHom.base 0) b)),
        j6eRefRootSliceAnchoredTo (b1 ∘ r0) oldS Cs_E ∧ j6eRefRootSliceAnchoredTo (b2 ∘ r2) oldT Ct_E ∧
        h4RootSliceStandardAtV1 Cs_E ∧ h4RootSliceStandardAtV1 Ct_E ∧
        IsRootedOpPhysicalComparisonV1 O₁_E O₂' ρ E φ ψ c_ref0 Cs_E ((hce.trans hy).symm ▸ Ct_E) := by
    rintro _ rfl Ct_e hce hI hX hSt hFl hSq hBf hG hRoot
    have hSameTe : h4SameOriginalRootSliceV1 CtA Ct_e (old2A ∘ (old2_r ∘ old2_e0)) := by
      refine h3b1_same_root_comp_at hR2 hNear2 hSame2A (fun b => by dsimp [Function.comp]; rw [hIdxTr, hI b]; rfl)
        (fun b => ⟨(hXTr (old2_e0 b)).1, (hX b).2.trans (hXTr (old2_e0 b)).2⟩)
        (fun b s => (hSt b s).trans (hStdTr (old2_e0 b) (c.affHom.base 0)))
        (fun b s q => (hSq b s q).trans (hSqTr (old2_e0 b) (c.affHom.base 0) q))
        (fun b s => (hBf b s).trans (hBfTr (old2_e0 b) (c.affHom.base 0))) (fun b s hs p hp => ?_)
      rcases hG b s hs p hp with ⟨hs1, hp1, e1, he1R, he1F, he1B⟩
      rcases hGermTr (old2_e0 b) (c.affHom.base 0) hs1 p hp1 with ⟨hs2, hp2, e2, he2R, he2F, he2B⟩
      refine ⟨hs2, hp2, e1.trans e2, fun v => (he1R v).trans (he2R (e1 v)), fun v => ?_, fun v => ?_⟩
      · rcases he1F v with ⟨L1, hL1⟩; rcases he2F ⟨v.U, v.W, L1, v.at_point, v.rep⟩ with ⟨L2, hL2⟩
        exact ⟨L2, by simp [hL1, hL2]⟩
      · rcases he2B v with ⟨L2, hW2, hv2, hEq2⟩
        rcases he1B ⟨v.U ∩ O₂'.UOp (Ct_r.index (old2_e0 b)), v.W ∩ O₂'.modDom (c.affHom.base 0) (Ct_r.index (old2_e0 b)), L2, hW2, ⟨v.rep.val, hv2⟩⟩ with
          ⟨L1, hW1, hv1, hEq1⟩
        have hIeq : Ct_r.index (old2_e0 b) = Ct_e.index b := hI b
        have hUeq : (v.U ∩ O₂'.UOp (Ct_r.index (old2_e0 b))) ∩ O₂'.UOp (Ct_e.index b) = v.U ∩ O₂'.UOp (Ct_e.index b) := by
          rw [hIeq, Set.inter_assoc, Set.inter_self]
        have hWeq : (v.W ∩ O₂'.modDom (c.affHom.base 0) (Ct_r.index (old2_e0 b))) ∩ O₂'.modDom (c.affHom.base 0) (Ct_e.index b) = v.W ∩ O₂'.modDom (c.affHom.base 0) (Ct_e.index b) := by
          rw [hIeq, Set.inter_assoc, Set.inter_self]
        refine ⟨hUeq ▸ hWeq ▸ L1, hWeq ▸ hW1, hWeq ▸ hv1, ?_⟩
        show e1.symm (e2.symm (Quot.mk _ v)) = _; rw [hEq2, hEq1]
        exact Quot.sound ⟨v.U ∩ O₂'.UOp (Ct_e.index b), v.W ∩ O₂'.modDom (c.affHom.base 0) (Ct_e.index b),
          hUeq ▸ hWeq ▸ L1, hWeq ▸ hW1, hUeq.symm.subset, Subset.rfl, hWeq.symm.subset, Subset.rfl,
          ⟨v.rep.val, hWeq ▸ hv1⟩, ⟨v.rep.val, hWeq ▸ hv1⟩, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl⟩
    let rt0 : MPt → Fin n₂ → H3ModQ → Prop := fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O₂'.modDom (c.affHom.base 0) b
    have hr0 : (fun (_ : MPt) b q => ((q 0, q 1), (1 : ℂ)) ∈ O₂'.modDom (c_ref0.affHom.base 0) b) = rt0 := by
      dsimp only [rt0]; rw [hce]
    have hCastRoot : IsRootedOpPhysicalComparisonV1 O₁_E O₂' ρ E φ ψ c_ref0 Cs_e0
        (@Eq.rec MPt (c.affHom.base 0)
          (fun z _ => H1SlitProjectiveCalibrationAtlasV1 (α := δe) (fun _ => O₂') (fun _ => z) rt0) Ct_e (c_ref0.affHom.base 0) hce.symm) := by
      have hC1 : ∀ {r1 r2 : MPt → Fin n₂ → H3ModQ → Prop} (hr : r1 = r2)
          (C0 : H1SlitProjectiveCalibrationAtlasV1 (α := δe) (fun _ => O₂') (fun _ => c_ref0.affHom.base 0) r1),
          IsRootedOpPhysicalComparisonV1 O₁_E O₂' ρ E φ ψ c_ref0 Cs_e0 C0 →
          IsRootedOpPhysicalComparisonV1 O₁_E O₂' ρ E φ ψ c_ref0 Cs_e0 (hr ▸ C0) := by rintro _ _ rfl _ h; exact h
      have hC2 : ∀ {z : MPt} (hz : z = c.affHom.base 0)
          (hr : (fun (_ : MPt) b q => ((q 0, q 1), (1 : ℂ)) ∈ O₂'.modDom z b) = rt0),
          hr ▸ (hz.symm ▸ Ct_e) = @Eq.rec MPt (c.affHom.base 0)
            (fun t _ => H1SlitProjectiveCalibrationAtlasV1 (α := δe) (fun _ => O₂') (fun _ => t) rt0) Ct_e z hz.symm := by
        rintro _ rfl _; rfl
      exact hC2 hce hr0 ▸ hC1 hr0 (hce.symm ▸ Ct_e) hRoot
    exact hh3m2.2 Λ O₁₀ O₂₀ O₁_E O₂' (b1 ∘ r0) (b2 ∘ r2) b1 b2 ρ E φ ψ (c.affHom.base 0) c_ref0 oldS oldT CsA CtA
      Cs_e0 Ct_e ((old1A ∘ old1_r) ∘ old1_e0) ((old2A ∘ old2_r) ∘ old2_e0) hce
      hO₁₀ hO₂₀ hO1E hO₂' (hAffGerm.1 hO₁₀ hO₁ hO1E hR1₀ hR1OE) (hAffGerm.1 hO₂₀ hO₂ hO₂' hR2₀ hR2)
      hSky2₀ hSky2' (hh3b2.2.2.2.1 hO₂ hR2 hNear2₀ hNear2) hAnc1A hAnc2A
      (fun a => by dsimp [Function.comp]; rw [hIdx1A, hIdxSr, hIdxSe0]; rfl)
      (fun b => by dsimp [Function.comp]; rw [hIdx2A, hIdxTr, hI b]; rfl)
      (fun s => by rw [hFlSe0, hFlSr, hFl1A]) (fun s => by rw [hFl s, hFlTr, hFl2A])
      (fun _ _ h => h) (fun _ _ h => h) hSameSe hSameTe hCastRoot
  rcases hReanchor hcr0 Ct_e0 hce0 hIdxTe0 hXTe0 hStdTe0 hFlTe0 hSqTe0 hBfTe0 hGermTe0 hceRoot with
    ⟨kE1, kE2, Cs_E, Ct_E, hAncSE, hAncTE, hStdSE, hStdTE, hcRefRoot⟩
  let c_E1 : OpPhysicalComparison (Fin m) (Fin n₂) := { c_r with affHom := hE }
  have hE0 : hE.base 0 = c.affHom.base 0 := (congrFun hEb 0).trans hcr0
  let hMidE := h4CompAffHom (opToCalibratedAffine O₁_r) RE.fromHom c_r.affHom
  let hTri := h4CompAffHom (opToCalibratedAffine O₂') hMidE h_to2_id
  have hTriUnitNz : ∀ i y j, y ∈ hTri.Vsrc i → AtlasInChart O₂'.OY (hTri.f (i, y)) j → hTri.unit i j y ≠ 0 := by
    intro i y j ⟨⟨hy1, hEx1⟩, hEx2⟩ hj
    have h1 := (RE.backward.2.2.2.2.2.2.2.2.2.2.1 i y hEx1.choose hy1 hEx1.choose_spec.1).1
    have hM := h3b1_comp_f (opToCalibratedAffine O₁_r) RE.fromHom c_r.affHom (i, y) hEx1
    have h2 := (hcrRoot.1.2.2.2.2.2.2.2.2.2.2.2.1 hEx1.choose _ hEx2.choose hEx1.choose_spec.2 (hM ▸ hEx2.choose_spec.1)).1
    have hR := h3b1_comp_f (opToCalibratedAffine O₂') hMidE h_to2_id (i, y) hEx2
    have h3 := (hTidc.2.2.2.2.2.2.2.2.2.2.1 hEx2.choose _ j hEx2.choose_spec.2 (hR ▸ hj)).1
    rw [h3b1_comp_unit (opToCalibratedAffine O₂') hMidE h_to2_id i j y hEx2,
      h3b1_comp_unit (opToCalibratedAffine O₁_r) RE.fromHom c_r.affHom i hEx2.choose y hEx1]
    exact mul_ne_zero h3 (mul_ne_zero h2 h1)
  have hTriWell : ∀ p q, p.2 ∈ hTri.Vsrc p.1 → q.2 ∈ hTri.Vsrc q.1 →
      AtlasSame O₁_E.OY O₁_E.phiY p q → AtlasSame O₂'.OY O₂'.phiY (hTri.f p) (hTri.f q) := by
    rintro ⟨pa, py⟩ ⟨qa, qy⟩ ⟨⟨hp1, hEx1p⟩, hEx2p⟩ ⟨⟨hq1, hEx1q⟩, hEx2q⟩ hS
    have hMp := h3b1_comp_f (opToCalibratedAffine O₁_r) RE.fromHom c_r.affHom (pa, py) hEx1p
    have hMq := h3b1_comp_f (opToCalibratedAffine O₁_r) RE.fromHom c_r.affHom (qa, qy) hEx1q
    have hRp := h3b1_comp_f (opToCalibratedAffine O₂') hMidE h_to2_id (pa, py) hEx2p
    have hRq := h3b1_comp_f (opToCalibratedAffine O₂') hMidE h_to2_id (qa, qy) hEx2q
    rw [hRp, hRq]
    have hS1 := h3b1_same_trans hA1r (h3b1_same_symm hA1r (h3b1_in_coord hEx1p.choose_spec.1))
      (h3b1_same_trans hA1r (RE.backward.2.2.2.2.2.1.1 (pa, py) (qa, qy) hp1 hq1 hS) (h3b1_in_coord hEx1q.choose_spec.1))
    have hS2 := h3b1_same_trans hA2' (h3b1_same_symm hA2' (h3b1_in_coord hEx2p.choose_spec.1))
      (h3b1_same_trans hA2' (by rw [hMp, hMq]; exact hcrRoot.1.2.2.2.2.2.2.1.1 _ _ hEx1p.choose_spec.2 hEx1q.choose_spec.2 hS1)
        (h3b1_in_coord hEx2q.choose_spec.1))
    exact hTidc.2.2.2.2.2.1.1 _ _ hEx2p.choose_spec.2 hEx2q.choose_spec.2 hS2
  have hGermRefE : CalibratedAffineComparisonGermEq (opToCalibratedAffine O₁_E) (opToCalibratedAffine O₂')
      c_ref0.affHom hE :=
    hAffGerm.2.1.2.2 (h3b1_cal hO1E) (h3b1_cal hO₂') hTriWell
      (fun i y j hy hj => (hEArr.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hj).1) hceGerm.1
      (hAffGerm.2.1.2.1 (h3b1_cal hO1E) hTriUnitNz hEGerm)
  have hEInvSky : ∀ a b z, ∃ a' b' z', AtlasMapsTo O₂'.OY O₂'.phiY O₁_E.OY O₁_E.phiY
      hE.Vtgt hE.fInv (O₂'.Q (c_ref0.affHom.base 0) a b z) (O₁_E.Q 0 a' b' z') := by
    intro a b z
    rcases hCrInvSky a b z with ⟨a', b', z', q0, hq0S, hq0V, hq0I⟩
    have hSelf : AtlasInChart O₂'.OY (O₂'.Q (c_r.affHom.base 0) a b z) (O₂'.Q (c_r.affHom.base 0) a b z).1 :=
      (((hcr0.symm ▸ hSky2').choose_spec.2.2.2 (c_r.affHom.base 0)
        (mem_of_mem_nhds (hcr0.symm ▸ hSky2').choose_spec.1)).1.1 a b z a b z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
    let j0 := (O₂'.Q (c_r.affHom.base 0) a b z).1
    let w0 := atlasCoord O₂'.phiY (O₂'.Q (c_r.affHom.base 0) a b z) j0
    have hw0E : w0 ∈ hE.Vtgt j0 := hECovT a b z j0 hSelf
    have hSameI : AtlasSame O₁_r.OY O₁_r.phiY (hE.fInv (j0, w0)) (O₁_r.Q 0 a' b' z') :=
      h3b1_same_trans hA1r (h3b1_same_symm hA1r (hEfInv j0 w0 hw0E))
        (h3b1_same_trans hA1r (hcrRoot.1.2.2.2.2.2.2.2.1.1 (j0, w0) q0 (hEVt j0 hw0E).2 hq0V
          (h3b1_same_trans hA2' (h3b1_same_symm hA2' (h3b1_in_coord hSelf)) hq0S)) hq0I)
    have hInE0 : AtlasInChart O₁_E.OY (O₁_E.Q 0 a' b' z') (O₁_E.Q 0 a' b' z').1 :=
      ((h3b1_sky0 hO1E).choose_spec.2.2.2 0 (mem_of_mem_nhds (h3b1_sky0 hO1E).choose_spec.1)).1.1 a' b' z' a' b' z'
        ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩ |>.1
    have hSameQ := (((h3b1_near0 hRE).self_of_nhds).1 a' b' z').2 _ hInE0 |>.1
    have hSE : AtlasSame O₁_r.OY O₁_r.phiY (hE.fInv (j0, w0)) (O₁_E.Q 0 a' b' z') :=
      h3b1_same_trans hA1r hSameI (h3b1_same_trans hA1r (h3b1_same_symm hA1r hSameQ)
        ⟨(hRE.2.1 _ _).1 (h3b1_same_symm hA1E (h3b1_in_coord hInE0)).1,
         (hRE.2.2.2.2.2.2.1 _ _ _ (h3b1_same_symm hA1E (h3b1_in_coord hInE0)).1).1.symm.trans
           (h3b1_same_symm hA1E (h3b1_in_coord hInE0)).2⟩)
    have hInUE : (hE.fInv (j0, w0)).2 ∈ O₁_E.UY (hE.fInv (j0, w0)).1 := by
      rcases hEArr.2.2.2.2.2.2.2.1.2 (j0, w0) hw0E with ⟨i0, hIn0, _⟩
      exact (hA1E.2.1 _ i0).2 hIn0.self_of_nhds
    have hSameE : AtlasSame O₁_E.OY O₁_E.phiY (hE.fInv (j0, w0)) (O₁_E.Q 0 a' b' z') := by
      have hV1 : (hE.fInv (j0, w0)).2 ∈ RE.fromHom.Vsrc (hE.fInv (j0, w0)).1 :=
        (RE.fromSrc.trans RE.chart.symm).symm ▸ hInUE
      have hV2 : (O₁_E.Q 0 a' b' z').2 ∈ RE.fromHom.Vsrc (O₁_E.Q 0 a' b' z').1 :=
        (RE.fromSrc.trans RE.chart.symm).symm ▸ ((hA1E.2.1 _ _).2 hInE0)
      have hM1 : AtlasMapsTo O₁_E.OY O₁_E.phiY O₁_r.OY O₁_r.phiY RE.fromHom.Vsrc RE.fromHom.f
          (hE.fInv (j0, w0)) (hE.fInv (j0, w0)) :=
        ⟨hE.fInv (j0, w0), h3b1_same_refl hA1E hInUE, hV1,
          by rw [RE.fromMap]; exact h3b1_same_refl hA1r ((hRE.1 _).2.1 hInUE)⟩
      have hM2 : AtlasMapsTo O₁_E.OY O₁_E.phiY O₁_r.OY O₁_r.phiY RE.fromHom.Vsrc RE.fromHom.f
          (O₁_E.Q 0 a' b' z') (hE.fInv (j0, w0)) :=
        ⟨O₁_E.Q 0 a' b' z', h3b1_same_refl hA1E ((hA1E.2.1 _ _).2 hInE0), hV2,
          by rw [RE.fromMap]; exact h3b1_same_symm hA1r hSE⟩
      rcases RE.backward.2.2.2.2.2.2.2.1 _ _ hM1 with ⟨q1, hq1S, hq1V, hq1I⟩
      rcases RE.backward.2.2.2.2.2.2.2.1 _ _ hM2 with ⟨q2, hq2S, hq2V, hq2I⟩
      exact h3b1_same_trans hA1E (h3b1_same_symm hA1E hq1I)
        (h3b1_same_trans hA1E (RE.backward.2.2.2.2.2.2.1.1 q1 q2 hq1V hq2V
          (h3b1_same_trans hA1r (h3b1_same_symm hA1r hq1S) hq2S)) hq2I)
    exact ⟨a', b', z', (j0, w0), by rw [hce0]; exact h3b1_in_coord hSelf, hw0E, hSameE⟩
  have hIsoRefE : OpPhysicalHomEquivV2 O₁_E O₂' c_ref0 c_E1 :=
    hh3m3a.2.2.2 Cs_E (hce0'.symm ▸ Ct_E) hO1E hO₂' (hce0'.symm ▸ hSky2')
      (hE0.trans hce0'.symm) hceSpin.symm
      (by funext a b; exact (hceK a b).symm)
      (by funext a1 a2 b1 b2; exact (hceT a1 a2 b1 b2).symm)
      (by funext a b; exact (hceF a b).symm)
      hcRefRoot (hceSpin ▸ hEArr) hECovS (fun a b z j hj => by
        change atlasCoord O₂'.phiY (O₂'.Q (c_ref0.affHom.base 0) a b z) j ∈ hE.Vtgt j
        rw [← (hE0.trans hce0'.symm), hEb] at hj ⊢; exact hECovT a b z j hj)
      hEInvSky hGermRefE
  have hFlSE : Cs_E.flat 0 ((false, false), false) f1CalibratedConePt = O₁_E.coneFrame 0 := by
    rcases hAncSE.2 with ⟨C0, _, hA0, _, hF0, _⟩
    rw [hF0 0, hA0.2.2.2.1 0, oldS.reference, congrFun hR1OE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 0, congrFun hR1₀.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 0]
  have hFlTE : Ct_E.flat x2 ((false, false), false) f1CalibratedConePt = O₂'.coneFrame x2 := by
    rcases hAncTE.2 with ⟨C0, _, hA0, _, hF0, _⟩
    rw [hF0 x2, hA0.2.2.2.1 0, oldT.reference, congrFun hR2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x2, congrFun hR2₀.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x2]
  have hcE1Root : IsRootedOpPhysicalComparisonV1 O₁_E O₂' ρ E φ ψ c_E1 Cs_E (hE0.symm ▸ Ct_E) := by
    have hCastC : ∀ {r1 r2 : MPt → Fin n₂ → H3ModQ → Prop} (hr : r1 = r2)
        (C : H1SlitProjectiveCalibrationAtlasV1 (α := δr) (fun _ : MPt => O₂') (fun _ => c_r.affHom.base 0) r1),
        IsRootedOpPhysicalComparisonV1 O₁_r O₂' ρ E φ ψ c_r Cs_r C →
        IsRootedOpPhysicalComparisonV1 O₁_r O₂' ρ E φ ψ c_r Cs_r (hr ▸ C) := by rintro _ _ rfl _ h; exact h
    let rC : MPt → Fin n₂ → H3ModQ → Prop := fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O₂'.modDom (c.affHom.base 0) b
    have hrEq : (fun (_ : MPt) (b : Fin n₂) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O₂'.modDom (c_r.affHom.base 0) b) = rC := by
      dsimp [rC]; rw [hcr0]
    have hEqAt : ∀ {y : MPt} (hy : y = c.affHom.base 0)
        (hr : (fun (_ : MPt) (b : Fin n₂) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O₂'.modDom y b) = rC),
        hr ▸ (hy.symm ▸ Ct_r) = @Eq.rec MPt (c.affHom.base 0)
          (fun z _ => H1SlitProjectiveCalibrationAtlasV1 (α := δr) (fun _ : MPt => O₂') (fun _ => z) rC) Ct_r y hy.symm := by
      rintro _ rfl _; rfl
    exact hh3m3c (x2 := c.affHom.base 0) (rTC := rC) Cs_r Ct_r Cs_E Ct_E hcr0 hE0 hce0' hO1r hO1E hO₂'
      hRE hSky2' hStdSE hStdTE hFlSE hFlTE (hEqAt hcr0 hrEq ▸ hCastC hrEq (hcr0.symm ▸ Ct_r) hcrRoot)
      hEArr hEb (fun a => (congrFun RE.chart a).le.trans Set.inter_subset_left) hEVs hEVt hEfInv
      (fun p q hM => hEMaps p q hM) hEunit hECovS (by simpa [hEb] using hECovT) hcRefRoot hIsoRefE
  let V2 : Fin n₂ → Set P9Pt := fun b => hE.Vtgt b ∩ c.affHom.Vtgt (r2 b) ∩ h_to2.Vsrc (r2 b)
  have hV2o : ∀ b, IsOpen (V2 b) ∧ V2 b ⊆ hE.Vtgt b := fun b =>
    ⟨((hEArr.2.2.2.2.2.1.1 b).1.inter (hc.1.2.2.2.2.2.1.1 (r2 b)).1).inter (hT2c.2.2.2.1.1 (r2 b)).1,
     fun _ hw => hw.1.1⟩
  have hV2cov : ∀ a b z j, AtlasInChart O₂'.OY (O₂'.Q (c_E1.affHom.base 0) a b z) j →
      atlasCoord O₂'.phiY (O₂'.Q (c_E1.affHom.base 0) a b z) j ∈ V2 j := fun a b z j hj => by
    have hj' : AtlasInChart O₂'.OY (O₂'.Q x2 a b z) j := by dsimp only [x2]; rw [← hE0]; exact hj
    have hSame := ((hNear2.self_of_nhds).1 a b z).2 j hj' |>.1
    have hIn2 : AtlasInChart O₂.OY (O₂.Q x2 a b z) (r2 j) := (h3b1_same_symm hA2 hSame).1
    have hEq2 : atlasCoord O₂.phiY (O₂.Q x2 a b z) (r2 j) = atlasCoord O₂'.phiY (O₂'.Q x2 a b z) j :=
      (h3b1_same_symm hA2 hSame).2
    have hEqE : atlasCoord O₂'.phiY (O₂'.Q (c_E1.affHom.base 0) a b z) j = atlasCoord O₂'.phiY (O₂'.Q x2 a b z) j := by
      change atlasCoord O₂'.phiY (O₂'.Q (hE.base 0) a b z) j = _; rw [hE0]
    refine ⟨⟨(hcE1Root.2.2.2.1 a b z j hj).1, ?_⟩, ?_⟩
    · rw [hEqE, ← hEq2]; exact (hc.2.2.2.1 a b z (r2 j) hIn2).1
    · rw [hEqE, ← hEq2]; exact hT2cov a b z (r2 j) hIn2
  rcases hh3m1.1.1 Cs_E (hE0.symm ▸ Ct_E) hE.Vsrc V2 hO1E hO₂' (hE0.symm ▸ hSky2') hcE1Root
      (fun a => ⟨(hEArr.2.2.2.2.1.1 a).1, Subset.rfl⟩) hV2o hcE1Root.2.2.1 hV2cov with
    ⟨hE', hE'b, hE'f, hE'fi, hE'u, hE's, hE'Vs, hE'Vt, hE'Germ, hcE'Root⟩
  let c_E : OpPhysicalComparison (Fin m) (Fin n₂) := { c_E1 with affHom := hE' }
  have hcE0 : c_E.affHom.base 0 = c.affHom.base 0 := (congrFun hE'b 0).trans hE0
  have hDtgt : ∀ a b, opCompDtgt O₁_E O₂' c_E.affHom a b ⊆ opCompDtgt O₁ O₂ c.affHom (r0 a) (r2 b) := by
    intro a b q ⟨hqU, hwVt, hInE, hPhE⟩
    set w := f1PhaseToContact q
    have hwV2 : w ∈ V2 b := hE'Vt b hwVt
    have hInE' : AtlasInChart O₁_E.OY (hE.fInv (b, w)) a := hE'fi ▸ hInE
    set y := atlasCoord O₁_E.phiY (hE.fInv (b, w)) a
    have hyUE : y ∈ O₁_E.UY a := (hA1E.2.1 a _).2 (hA1E.2.2.2.2.1 _ a hInE')
    have hyU_spec : y ∈ U_E a := (congrFun RE.chart a) ▸ hyUE
    have hyVr : y ∈ c_r.affHom.Vsrc a := hyU_spec.1
    have hyW : AtlasIn O₁_r.OY O₁_r.phiY W (a, y) := hyU_spec.2.2
    have hyVc : y ∈ c.affHom.Vsrc (r0 a) := ((congrFun R0.chart a).le ((hRE.1 a).2.1 hyUE)).1
    have hSameInvR : AtlasSame O₁_r.OY O₁_r.phiY (c_r.affHom.fInv (b, w)) (a, y) :=
      h3b1_same_trans hA1r (hEfInv b w hwV2.1.1)
        ⟨(hRE.2.1 _ a).1 hInE', (hRE.2.2.2.2.2.2.1 _ a _ hInE').1.symm⟩
    have hEval := hh3m3a.2.1 hO₁ hO₂ hO1r hO₂' hR0 hR2 (R0.fromSrc.trans R0.chart.symm) R0.fromMap R0.backward
      hT2t hT2i hT2c hc.1 (hcrSpin ▸ hcrRoot.1) hWm
      (fun i1 i2 j y1 y2 h1 h2 h3 h4 h5 h6 => (hWu i1 i2 j y1 y2 h1 h2 h3 h4 h5 h6).1)
      hyVr (hEVt b hwV2.1.1).2 hwV2.2 hyW hyVc (h3b1_same_refl hA1 (p := (r0 a, y)) ((hR0.1 a).2.1 ((hRE.1 a).2.1 hyUE)))
    have hF0 : AtlasSame O₂.OY O₂.phiY (c.affHom.f (r0 a, y)) (r2 b, w) := hEval.1.mp hSameInvR
    have hInvC : AtlasSame O₁.OY O₁.phiY (c.affHom.fInv (r2 b, w)) (r0 a, y) := by
      rcases hc.1.2.2.2.2.2.2.2.2.1 (r0 a, y) (r2 b, w)
        ⟨(r0 a, y), h3b1_same_refl hA1 ((hR0.1 a).2.1 ((hRE.1 a).2.1 hyUE)), hyVc, hF0⟩ with ⟨q0, hq0S, hq0V, hq0I⟩
      exact h3b1_same_trans hA1 (hc.1.2.2.2.2.2.2.2.1.1 (r2 b, w) q0 hwV2.1.2 hq0V hq0S) hq0I
    have hUnitEq : hE'.unit a b y = c.affHom.unit (r0 a) (r2 b) y := by
      have hc1 : O₁.cY (r0 a) (r0 a) y = 1 := (h3b1_cal hO₁).1.2.1.1.2.1 (r0 a) y ((hR0.1 a).2.1 ((hRE.1 a).2.1 hyUE))
      have hU2 : c_r.affHom.unit a b y = c.affHom.unit (r0 a) (r2 b) y * O₁.cY (r0 a) (r0 a) y := hEval.2 hF0
      rw [hE'u, hEunit a b]; dsimp only [id_eq]; rw [hU2, hc1, mul_one]
    have hPhEq : opCompPhaseMap O₁ c.affHom (r0 a) (r2 b) q = opCompPhaseMap O₁_E hE' a b q := by
      unfold opCompPhaseMap; dsimp only
      have hC1 : atlasCoord O₁.phiY (c.affHom.fInv (r2 b, w)) (r0 a) = y := hInvC.2
      have hC2 : atlasCoord O₁_E.phiY (hE'.fInv (b, w)) a = y := by rw [hE'fi]
      rw [hC1, hC2, hUnitEq]
    exact ⟨(hR2.1 b).2.2 hqU, hwV2.1.2, hInvC.1, hPhEq.symm ▸ (hR1OE.1 a).2.2 hPhE⟩
  have hGermFin : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O₁_E) (opToCalibratedAffine O₂')
      (c_E.affHom, c_E.spin)
      (h4CompAffHom (opToCalibratedAffine O₂) (h4CompAffHom (opToCalibratedAffine O₁) h_from1E c.affHom) h_to2, c.spin) := by
    have hG1 : CalibratedAffineComparisonGermEq (opToCalibratedAffine O₁_E) (opToCalibratedAffine O₂')
        hE' hTri :=
      hAffGerm.2.1.2.2 (h3b1_cal hO1E) (h3b1_cal hO₂') hEArr.2.2.2.2.2.2.1.1 hTriUnitNz hE'Germ.1 hEGerm
    have hG2 := hh3m3b.1 hO₁ hO₂ hO1r hO₂' hO1E hO₂' hR0 hR2 hRE hR2id hR1OE hR2
      hSky2 hSky2' hSky2' hNear2 hNear2id hNear2
      R0.fromBase (R0.fromSrc.trans R0.chart.symm) R0.fromMap R0.backward hT2b hT2t hT2i hT2c hT2cov
      RE.fromBase (RE.fromSrc.trans RE.chart.symm) RE.fromMap RE.backward hTidb hTidt hTidi hTidc hTidcov
      hFEb hFEs hFEf hFEc hT2b hT2t hT2i hT2c hT2cov
      hc.1 (hcrSpin ▸ hcrRoot.1) (hcrSpin ▸ hcE'Root.1)
      hcrRoot.2.2.1 (fun a b z j hj => by have h1 := (hcrRoot.2.2.2.1 a b z j (by rwa [hcr0])).1; rwa [hcr0] at h1)
      hcE'Root.2.2.1 (fun a b z j hj => by have h1 := (hcE'Root.2.2.2.1 a b z j (by rwa [hcE0])).1; rwa [hcE0] at h1)
      hcrGerm.1 hG1
    exact ⟨hG2, hcrSpin⟩
  have hCastRoot : IsRootedOpPhysicalComparisonV1 O₁_E O₂' ρ E φ ψ c_E Cs_E (hcE0.symm ▸ Ct_E) := by
    have hCast : ∀ {z y2 : MPt} (hy1 : z = y2) (hy2 : y2 = c.affHom.base 0) (hy3 : z = c.affHom.base 0)
        (P : ∀ {r}, H1SlitProjectiveCalibrationAtlasV1 (α := Fin kE2) (fun _ => O₂') (fun _ => z) r → Prop),
        P (@Eq.rec MPt y2 (fun w _ => H1SlitProjectiveCalibrationAtlasV1 (α := Fin kE2) (fun _ => O₂') (fun _ => w)
          (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O₂'.modDom y2 b)) (hy2.symm ▸ Ct_E) z hy1.symm) →
        P (hy3.symm ▸ Ct_E) := by
      rintro _ _ rfl rfl _ _ h; exact h
    exact hCast (congrFun hE'b 0) hE0 hcE0
      (fun C => IsRootedOpPhysicalComparisonV1 O₁_E O₂' ρ E φ ψ c_E Cs_E C) hcE'Root
  exact ⟨m, O₁_E, r0, h_from1E, c_E, kE1, kE2, Cs_E, Ct_E, hcE0,
    hO1E, hR1OE, hFEb, hFEs, hFEf, hFEc,
    hE'b.trans (hEb.trans hcrBase), hcrSpin, hcrK, hcrT, hcrF,
    hDtgt, hGermFin, hAncSE, hAncTE, hStdSE, hStdTE, hFlSE, hFlTE, hCastRoot,
    fun a _ hy => ((congrFun R0.chart a).le ((hRE.1 a).2.1 hy)).2⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
