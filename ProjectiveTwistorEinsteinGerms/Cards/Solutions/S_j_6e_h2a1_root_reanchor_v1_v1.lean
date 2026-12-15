module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_refined_slit_root_slice_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_chosen_chart_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_retained_incidence_root_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_faithfulness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_cover_and_anchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2a1_root_reanchor_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Basic Atlas, Operator, and Direct-Refinement Utilities -/

private lemma h2a1_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h2a1_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : IsHoloAtlas 5 O.UY O.OY O.phiY :=
  (h2a1_cal hO).1.1

private lemma h2a1_locMod {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : OpIsLocallyStandardModuleV2 O :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h2a1_mod0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : OpIsLocallyStandardModuleAtV2 O 0 :=
  let ⟨_, hWn, _, hMod, _⟩ := h2a1_locMod hO; hMod 0 (mem_of_mem_nhds hWn)

private lemma h2a1_sky0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W1, hW1n, hW1o, hW1cov⟩
  rcases (h2a1_cal hO).1.2.2.1 with ⟨W2, hW2n, hW2hol⟩
  rcases h2a1_locMod hO with ⟨W3, hW3n, hW3o, hW3mod, _⟩
  rcases _root_.mem_nhds_iff.mp (Filter.inter_mem hW2n (h2a1_cal hO).1.2.2.2) with ⟨W4, hW4s, hW4o, h04⟩
  exact ⟨W1 ∩ W3 ∩ W4, Filter.inter_mem (Filter.inter_mem hW1n hW3n) (hW4o.mem_nhds h04),
    (hW1o.inter hW3o).inter hW4o, fun ab1 ab2 y hy => hW2hol ab1 ab2 y ⟨(hW4s hy.1.2).1, hy.2⟩,
    fun x hx => ⟨(hW4s hx.2).2, hW1cov x hx.1.1, hW3mod x hx.1.2⟩⟩

private lemma h2a1_near0 {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) : h4IsOpRefinementNear O O' ref 0 := by
  filter_upwards [hRef.2.2.2.2.1, hRef.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.1] with x h1 h2 h3
  exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩

private lemma h2a1_same_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p : ι × P9Pt} (hp : p.2 ∈ U p.1) :
    AtlasSame O φ p p :=
  ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩

private lemma h2a1_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1,
   by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h2a1_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨h.1, by rw [← h.2, h1.2, h2.2]⟩

private lemma h2a1_in_coord {ι : Type} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    {p : ι × P9Pt} {i : ι} (h : AtlasInChart O p i) : AtlasSame O φ p (i, atlasCoord φ p i) :=
  ⟨h, rfl⟩

private lemma h2a1_oy_full_of_from {Lam : ℂ} {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hO' : IsIndependentOperatorObjectV2 Lam O')
    {h_from : CalibratedAffineHom κ ι}
    (hV : h_from.Vsrc = O'.UY) (hf : h_from.f = fun p => (ref p.1, p.2))
    (hC : IsCalibratedAffineComparison (opToCalibratedAffine O') (opToCalibratedAffine O) h_from) :
    ∀ a b, O.OY (ref a) (ref b) ∩ O'.UY a ∩ (O.phiY (ref a) (ref b)) ⁻¹' O'.UY b ⊆ O'.OY a b := by
  have hA := h2a1_at hO; have hA' := h2a1_at hO'
  intro a b y ⟨⟨hyO, hyUa⟩, hyUb⟩
  have hMapA : AtlasMapsTo O'.OY O'.phiY O.OY O.phiY h_from.Vsrc h_from.f (a, y) (ref a, y) :=
    ⟨(a, y), h2a1_same_refl hA' hyUa, by rw [hV]; exact hyUa,
      by rw [hf]; exact h2a1_same_refl hA ((hA.2.1 (ref a) (ref b)).2 hyO)⟩
  have hMapB : AtlasMapsTo O'.OY O'.phiY O.OY O.phiY h_from.Vsrc h_from.f
      (b, O.phiY (ref a) (ref b) y) (ref a, y) :=
    ⟨(b, O.phiY (ref a) (ref b) y), h2a1_same_refl hA' hyUb, by rw [hV]; exact hyUb,
      by rw [hf]; exact h2a1_same_symm hA ⟨hyO, rfl⟩⟩
  rcases hC.2.2.2.2.2.2.2.1 _ _ hMapA with ⟨q1, hq1S, hq1V, hq1F⟩
  rcases hC.2.2.2.2.2.2.2.1 _ _ hMapB with ⟨q2, hq2S, hq2V, hq2F⟩
  have hF := hC.2.2.2.2.2.2.1.1 q1 q2 hq1V hq2V (h2a1_same_trans hA (h2a1_same_symm hA hq1S) hq2S)
  exact (h2a1_same_trans hA' (h2a1_same_symm hA' hq1F) (h2a1_same_trans hA' hF hq2F)).1

private lemma h2a1_ref_maps_of_oy (hChosen : T_h_4c2c_chosen_chart_restriction_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    {Lam : ℂ} {ι : Type} {m : ℕ}
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple (Fin m)} {ref : Fin m → ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hO' : IsIndependentOperatorObjectV2 Lam O')
    (hRef : IsOpFiniteRefinementV2 O O' ref)
    (hFull : ∀ a b, O.OY (ref a) (ref b) ∩ O'.UY a ∩ (O.phiY (ref a) (ref b)) ⁻¹' O'.UY b ⊆ O'.OY a b) :
    ∃ (h_from : CalibratedAffineHom (Fin m) ι) (h_to : CalibratedAffineHom ι (Fin m)),
      h_from.base = id ∧ h_from.Vsrc = O'.UY ∧ h_from.f = (fun p => (ref p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O') (opToCalibratedAffine O) h_from ∧
      h_to.base = id ∧ h_to.Vtgt = O'.UY ∧ h_to.fInv = (fun p => (ref p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O') h_to ∧
      (∀ i, h_to.Vsrc i = {y ∈ O.UY i | ∃ a : Fin m, y ∈ O.OY i (ref a) ∧ O.phiY i (ref a) y ∈ O'.UY a}) := by
  have hA := h2a1_at hO; have hA' := h2a1_at hO'
  have hCov : h4c2c_chartsCoverSky O 0 ref O'.UY := by
    intro a b z
    rcases (h2a1_mod0 hO').2.2.2.1 a b z with ⟨j, h1, h2, hIn'⟩
    have hPatch := (hRef.1 j).1
    have hSame := ((hRef.2.2.2.2.1.self_of_nhds _ _ _).2 j hIn').1
    have hInO : AtlasInChart O.OY (O.Q 0 (O.modPatch (ref j)).1 (O.modPatch (ref j)).2
        (p1p1Coord (a, b) (O.modPatch (ref j)) z)) (ref j) := by
      rw [← hPatch]; exact (h2a1_same_symm hA hSame).1
    have hEq : atlasCoord O.phiY (O.Q 0 (O.modPatch (ref j)).1 (O.modPatch (ref j)).2
        (p1p1Coord (a, b) (O.modPatch (ref j)) z)) (ref j) =
        atlasCoord O'.phiY (O'.Q 0 (O'.modPatch j).1 (O'.modPatch j).2
          (p1p1Coord (a, b) (O'.modPatch j) z)) j := by
      rw [← hPatch]; exact (h2a1_same_symm hA hSame).2
    refine ⟨j, hPatch ▸ h1, hPatch ▸ h2, hInO, ?_⟩
    rw [hEq]; exact (hA'.2.1 j _).2 (hA'.2.2.2.2.1 _ j hIn')
  rcases hChosen Lam ι m O ref O'.UY hO (fun a => hA'.1 a) (fun a => (hRef.1 a).2.1) hCov with ⟨R⟩
  have hAR := h2a1_at R.independent
  have hOY : O'.OY = R.object.OY := by
    funext a b; ext y; constructor
    · intro hy
      have h1 : y ∈ O.OY (ref a) (ref b) := (hRef.2.1 a b).1 hy
      have hyU : y ∈ R.object.UY a := R.chart.symm ▸ (hA'.2.1 a b).2 hy
      have hphiU : O.phiY (ref a) (ref b) y ∈ R.object.UY b := by
        have h2 := hA'.2.2.2.2.1 a b hy
        rw [(hRef.2.2.2.2.2.2.1 a b y hy).1] at h2; exact R.chart.symm ▸ (hA'.2.1 b a).2 h2
      exact h2a1_oy_full_of_from hO R.independent (R.fromSrc.trans R.chart.symm) R.fromMap R.backward a b
        ⟨⟨h1, hyU⟩, hphiU⟩
    · intro hy
      have h1 : y ∈ O.OY (ref a) (ref b) := (R.finite.2.1 a b).1 hy
      have hyU : y ∈ O'.UY a := R.chart ▸ (hAR.2.1 a b).2 hy
      have hphiU : O.phiY (ref a) (ref b) y ∈ O'.UY b := by
        have h2 := hAR.2.2.2.2.1 a b hy
        rw [R.phi a b] at h2; exact R.chart ▸ (hAR.2.1 b a).2 h2
      exact hFull a b ⟨⟨h1, hyU⟩, hphiU⟩
  have hSameQ : ∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z,
      AtlasSame R.object.OY R.object.phiY (O'.Q x ab1 ab2 z) (R.object.Q x ab1 ab2 z) ∧
      ∀ a, AtlasInChart R.object.OY (R.object.Q x ab1 ab2 z) a →
        O'.tau x ab1 ab2 z a = R.object.tau x ab1 ab2 z a := by
    filter_upwards [hRef.2.2.2.2.1, R.finite.2.2.2.2.1] with x h1 h2 ab1 ab2 z
    rcases (h1 ab1 ab2 z).1 with ⟨a, ha, haSame⟩
    rcases (h2 ab1 ab2 z).1 with ⟨b, hb, hbSame⟩
    have hSameO := h2a1_same_trans hA haSame (h2a1_same_symm hA hbSame)
    have hInR : atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a ∈ R.object.OY a b :=
      h2a1_oy_full_of_from hO R.independent (R.fromSrc.trans R.chart.symm) R.fromMap R.backward a b
        ⟨⟨hSameO.1, R.chart.symm ▸ (hA'.2.1 a _).2 (hA'.2.2.2.2.1 _ a ha)⟩,
          by show O.phiY (ref a) (ref b) (atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) ∈ R.object.UY b
             rw [hSameO.2]; exact (hAR.2.1 b _).2 (hAR.2.2.2.2.1 _ b hb)⟩
    have hSameAB : AtlasSame R.object.OY R.object.phiY
        (a, atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) (b, atlasCoord R.object.phiY (R.object.Q x ab1 ab2 z) b) :=
      ⟨hInR, by rw [R.phi a b]; exact hSameO.2⟩
    have hQsame : AtlasSame R.object.OY R.object.phiY (O'.Q x ab1 ab2 z) (R.object.Q x ab1 ab2 z) := by
      have ha' : AtlasInChart R.object.OY (O'.Q x ab1 ab2 z) a := hOY ▸ ha
      have haCoord : atlasCoord R.object.phiY (O'.Q x ab1 ab2 z) a = atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a := by
        change R.object.phiY _ a _ = O'.phiY _ a _
        rw [R.phi _ a, (hRef.2.2.2.2.2.2.1 _ a _ ha).1]
      exact h2a1_same_trans hAR (haCoord ▸ h2a1_in_coord ha') (h2a1_same_trans hAR hSameAB (h2a1_same_symm hAR (h2a1_in_coord hb)))
    refine ⟨hQsame, fun c hc => ?_⟩
    have hc' : AtlasInChart O'.OY (O'.Q x ab1 ab2 z) c := by
      rw [hOY]; exact (h2a1_same_trans hAR hQsame (h2a1_in_coord hc)).1
    rw [((h1 ab1 ab2 z).2 c hc').2, ((h2 ab1 ab2 z).2 c hc).2]
  have hFromC : IsCalibratedAffineComparison (opToCalibratedAffine O') (opToCalibratedAffine O) R.fromHom :=
    hCoverAnc.2.2.2.2.1.1 R.independent hO' hO R.chart.symm hOY
      (fun a b y hy => by rw [(hRef.2.2.2.2.2.2.1 a b y (hOY.symm ▸ hy)).1, R.phi a b])
      (fun a b y hy => by rw [(hRef.2.2.2.2.2.2.1 a b y (hOY.symm ▸ hy)).2.1, (R.finite.2.2.2.2.2.2.1 a b y hy).2.1])
      (fun a b y hy => by rw [(hRef.2.2.2.2.2.2.1 a b y (hOY.symm ▸ hy)).2.2, (R.finite.2.2.2.2.2.2.1 a b y hy).2.2])
      (fun a y hy => by rw [hRef.2.2.2.2.2.2.2.1 a y (R.chart ▸ hy), R.finite.2.2.2.2.2.2.2.1 a y hy])
      hSameQ R.backward
  have hToC : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O') R.toHom :=
    hCoverAnc.2.2.2.2.1.2.1 hO R.independent hO' R.chart.symm hOY
      (fun a b y hy => by rw [(hRef.2.2.2.2.2.2.1 a b y (hOY.symm ▸ hy)).1, R.phi a b])
      (fun a b y hy => by rw [(hRef.2.2.2.2.2.2.1 a b y (hOY.symm ▸ hy)).2.1, (R.finite.2.2.2.2.2.2.1 a b y hy).2.1])
      (fun a b y hy => by rw [(hRef.2.2.2.2.2.2.1 a b y (hOY.symm ▸ hy)).2.2, (R.finite.2.2.2.2.2.2.1 a b y hy).2.2])
      (fun a y hy => by rw [hRef.2.2.2.2.2.2.2.1 a y (R.chart ▸ hy), R.finite.2.2.2.2.2.2.2.1 a y hy])
      hSameQ R.forward
  exact ⟨R.fromHom, R.toHom, R.fromBase, R.fromSrc, R.fromMap, hFromC,
    R.toBase, R.toTgt, R.toInv, hToC, R.toSrc⟩

/-! ### Section 2: Anchored `Fin`-Indexed Root Re-Anchoring -/

private def h2a1_reindex_atlas {ι α β : Type} [Fintype α] [Fintype β]
    {O : IndependentOperatorTuple ι} {x : MPt} {r : MPt → ι → H3ModQ → Prop}
    (N : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O) (fun _ : MPt => x) r)
    (e : β ≃ α) :
    H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ : MPt => O) (fun _ : MPt => x) r where
  index := fun b => N.index (e b)
  X := fun b => N.X (e b)
  V := fun b => N.V (e b)
  open_base := fun b => N.open_base (e b)
  open_angle := fun b => N.open_angle (e b)
  standard := fun b => N.standard (e b)
  line := fun b => N.line (e b)
  lift := fun b => N.lift (e b)
  cover := fun s i q h => let ⟨a, ha⟩ := N.cover s i q h; ⟨e.symm a, by simpa using ha⟩
  flat := N.flat
  flat_iso := fun s ⟨b, hb⟩ => N.flat_iso s ⟨e b, hb⟩
  square := fun b1 b2 => N.square (e b1) (e b2)
  angular := fun b1 b2 => N.angular (e b1) (e b2)

private lemma h2a1_same_reindex {ι κ α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ} {x : MPt → MPt} {y : MPt}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) x rs}
    {N : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => R) (fun _ => y) rt}
    {old : β → α} (hSame : h4SameOriginalRootSliceV1 C N old) (e : γ ≃ β) :
    h4SameOriginalRootSliceV1 C (h2a1_reindex_atlas N e) (old ∘ e) :=
  ⟨fun c => hSame.1 (e c), fun c s => hSame.2.1 (e c) s,
   fun c s q => hSame.2.2.1 (e c) s q, fun c s => hSame.2.2.2.1 (e c) s,
   fun c s hs p hp => hSame.2.2.2.2 (e c) s hs p hp⟩

private lemma h2a1_direct_anchored_root (hRetRoot : T_h_4c2c_moving_retained_incidence_root_atlas_v1)
    (hRefSlice : T_h_1_refined_slit_root_slice_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    {Lam : ℂ} {ι α₀ : Type} [Fintype α₀] {m : ℕ}
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple (Fin m)}
    (r : Fin m → ι) (old : H4OriginalRootAtEndpointV1 (α := α₀) O 0)
    (hO : IsIndependentOperatorObjectV2 Lam O) (hO' : IsIndependentOperatorObjectV2 Lam O')
    (hRef : IsOpFiniteRefinementV2 O O' r) :
    ∃ (k : ℕ)
      (N : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k) (fun _ => O') (fun _ => (0 : MPt))
        (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom 0 a)),
      j6eRefRootSliceAnchoredTo r old N ∧ h4RootSliceStandardAtV1 N ∧
      N.flat 0 ((false, false), false) f1CalibratedConePt = O'.coneFrame 0 := by
  rcases hRetRoot (x := 0) r (fun _ => 0) old.atlas rfl hO (h2a1_sky0 hO)
      old.standard old.rootAnalytic old.canonical old.canonicalBase
      (fun j q _ => old.cover (O.modPatch (r j)).1 (O.modPatch (r j)).2 (q 0, q 1)) with
    ⟨C, hC1, hC2, hC3, hC4, hC5, hC6, hC7, _⟩
  have hAnc : h4AnchoredEndpointRootV1 (C := old) r C := ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7⟩
  rcases hRefSlice (B := MPt) (E := MPt) (fun _ => O) (fun _ => (0 : MPt)) C 0 O' r
      (fun a q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom 0 a) (h2a1_at hO) hRef (h2a1_near0 hRef)
      (h2a1_mod0 hO) (h2a1_mod0 hO') (fun a => hO'.1.1 a)
      (fun a q hq => ⟨hq, ⟨a, rfl⟩, (hRef.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds).1 a hq⟩) with
    ⟨γ, fγ, Nraw, oldRaw, hIdx, hx, hV, _, hStd, hFl, _, hSq, hBf, _, _, hGerm⟩
  let _ : Fintype γ := fγ
  have hSameRaw : h4SameOriginalRootSliceV1 C Nraw oldRaw :=
    ⟨fun a => ⟨hx a, by rw [hV a]; exact Set.inter_subset_left⟩, hStd, hSq, hBf,
     fun a s hs p hp => ⟨hx a, ⟨(hV a ▸ hp.1).1, hp.2⟩, hGerm a s hs p hp⟩⟩
  let e : Fin (Fintype.card γ) ≃ γ := (Fintype.equivFin γ).symm
  let N := h2a1_reindex_atlas Nraw e
  have hSame : h4SameOriginalRootSliceV1 C N (oldRaw ∘ e) := h2a1_same_reindex hSameRaw e
  refine ⟨Fintype.card γ, N,
    ⟨fun _ _ h => h, C, oldRaw ∘ e, hAnc, fun a => hIdx (e a), hFl, hSame⟩,
    hCoverAnc.2.2.2.2.2.1 hO (h2a1_sky0 hO) old C hAnc N (oldRaw ∘ e) hSame, ?_⟩
  change Nraw.flat 0 ((false, false), false) f1CalibratedConePt = O'.coneFrame 0
  rw [hFl 0, hC4 0, hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  exact old.reference

private lemma h2a1_id_cover {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) {V : ι → Set P9Pt}
    (hV : ∀ a b z i, AtlasInChart O.OY (O.Q 0 a b z) i → atlasCoord O.phiY (O.Q 0 a b z) i ∈ V i) :
    h4c2c_chartsCoverSky O 0 id V := fun a b z => by
  rcases (h2a1_mod0 hO).2.2.2.1 a b z with ⟨j, h1, h2, hIn⟩
  exact ⟨j, h1, h2, hIn, hV _ _ _ j hIn⟩

private lemma h2a1_cone_open {V : Set H3ModQ} (hV : IsOpen V) : IsOpen (h1SymbolCone V) :=
  (hV.preimage (continuous_pi fun k => by
    fin_cases k; exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst)).inter
    (isOpen_ne.preimage continuous_snd)

private lemma h2a1_read_eq_anchored (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    {Lam : ℂ} {ι₀ α₁₀ νA γA γB : Type} [Fintype α₁₀] [Fintype νA] [Fintype γA] [Fintype γB] {m₀ : ℕ}
    {O : IndependentOperatorTuple ι₀} {O' : IndependentOperatorTuple (Fin m₀)}
    {r : Fin m₀ → ι₀} {rA : νA → ι₀}
    (old : H4OriginalRootAtEndpointV1 (α := α₁₀) O 0)
    (CA : H1SlitProjectiveCalibrationAtlasV1 (α := νA × α₁₀) (fun _ => O) (fun _ => (0 : MPt))
      (fun _ i q => (∃ a, rA a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 i))
    (CB : H1SlitProjectiveCalibrationAtlasV1 (α := Fin m₀ × α₁₀) (fun _ => O) (fun _ => (0 : MPt))
      (fun _ i q => (∃ b, r b = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 i))
    {kA kB : MPt → Fin m₀ → H3ModQ → Prop}
    (NA : H1SlitProjectiveCalibrationAtlasV1 (α := γA) (fun _ => O') (fun _ => (0 : MPt)) kA)
    (NB : H1SlitProjectiveCalibrationAtlasV1 (α := γB) (fun _ => O') (fun _ => (0 : MPt)) kB)
    (oA : γA → νA × α₁₀) (oB : γB → Fin m₀ × α₁₀)
    (hO : IsIndependentOperatorObjectV2 Lam O) (hRef : IsOpFiniteRefinementV2 O O' r)
    (hAA : h4AnchoredEndpointRootV1 (C := old) rA CA) (hAB : h4AnchoredEndpointRootV1 (C := old) r CB)
    (hSA : h4SameOriginalRootSliceV1 CA NA oA) (hIA : ∀ a, CA.index (oA a) = r (NA.index a))
    (hSB : h4SameOriginalRootSliceV1 CB NB oB) (hIB : ∀ b, CB.index (oB b) = r (NB.index b))
    {a : γA} {b : γB} (ha : (0 : MPt) ∈ NA.X a) (hb : (0 : MPt) ∈ NB.X b)
    (hEqIdx : NA.index a = NB.index b) {p : (ℂ × ℂ) × ℂ}
    (hpA : p ∈ h1SymbolCone (NA.V a)) (hpB : p ∈ h1SymbolCone (NB.V b))
    (wB : H1RootGermRepV1 O' 0 (NB.index b) p) :
    h1GermAngularReadV1 (NB.line b) 0 hb p hpB (Quot.mk _ wB) =
      h1GermAngularReadV1 (NA.line a) 0 ha p hpA (Quot.mk _ (hEqIdx.symm ▸ wB)) := by
  have hW : ∀ (i j : Fin m₀) (hEq : i = j) (w : H1RootGermRepV1 O' 0 j p),
      (hEq.symm ▸ w : H1RootGermRepV1 O' 0 i p).W = w.W ∧
      (hEq.symm ▸ w : H1RootGermRepV1 O' 0 i p).rep.val = w.rep.val := by
    rintro i _ rfl _; exact ⟨rfl, rfl⟩
  have hMod := h2a1_mod0 hO
  have hSubDom := (hRef.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds).1 (NB.index b)
  have hInDom : p ∈ O.modDom 0 (r (NB.index b)) := hSubDom (wB.lift.2.2.2.2.2.1 wB.at_point)
  have hInChart := ((hMod.2.1 (r (NB.index b)) p.1 p.2).mp hInDom).2
  have hSelf : ∀ q : ℂ × ℂ, p1p1Coord (O.modPatch (r (NB.index b))) (O.modPatch (r (NB.index b))) q = q := fun q => by
    ext <;> simp [p1p1Coord, p1FactorCoord]
  have hOvSelf : ∀ pt ∈ wB.W, pt ∈ opModDomOv O 0 (r (NB.index b)) (r (NB.index b)) := fun pt hpt => by
    have hD : pt ∈ O.modDom 0 (r (NB.index b)) := hSubDom (wB.lift.2.2.2.2.2.1 hpt)
    have hC := (hMod.2.1 (r (NB.index b)) pt.1 pt.2).mp hD
    have hPh := (h2a1_sky0 hO).choose_spec.2.2.2 0 (mem_of_mem_nhds (h2a1_sky0 hO).choose_spec.1)
    exact ⟨hD, fun h => (h rfl).elim, fun h => (h rfl).elim, hC.2, hC.2,
      (hPh.2.1 _ _ pt.1 pt.2 hC.1).2.1 _ _ hC.2 hC.2, by rw [hSelf]; exact hD⟩
  have hOvPair : OpModOvPair O 0 (r (NB.index b)) (r (NB.index b)) wB.W wB.W :=
    ⟨wB.lift.2.2.2.1, wB.lift.2.2.2.2.1, hOvSelf, wB.lift.2.2.2.1, wB.lift.2.2.2.2.1, hOvSelf,
     fun pt hpt => by rwa [hSelf]⟩
  have hTau := hMod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (r (NB.index b)) wB.W 0 wB.rep.val hOvPair wB.rep.property
  have hWcast := hW (NA.index a) (NB.index b) hEqIdx wB
  have hRatio := hCoverAnc.2.2.2.2.2.2.2 hO (h2a1_sky0 hO) old hAA hSA hIA hAB hSB hIB ha hb hpA hpB
    ⟨by rw [hEqIdx]; exact hSelf p.1, rfl⟩ (hEqIdx.symm ▸ wB) wB
    ⟨wB.W, wB.lift.2.2.2.1, wB.lift.2.2.2.2.1, wB.at_point, Subset.rfl, by rw [hEqIdx]; exact hOvSelf,
      fun pt hpt => by rw [hWcast.1, hEqIdx, hSelf]; exact hpt,
      fun d pt hpt => by rw [hWcast.2, hEqIdx]; exact (hTau d pt hpt).symm⟩
  rcases h2a1_locMod hO with ⟨W, hWn, _, _, _, _, hR1, _⟩
  have hOne : O.rootTrans (r (NB.index b)) (r (NA.index a)) 0
      (O.modPatch (r (NB.index b))).1 (O.modPatch (r (NB.index b))).2 p.1 = 1 := by
    rw [hEqIdx]; exact (hR1 (r (NB.index b)) _ _ 0 (mem_of_mem_nhds hWn) p.1 hInChart).1
  rw [hRatio, hOne, one_mul]

private lemma h2a1_cast_atlas_eq {ι γ : Type} [Fintype γ] {O : IndependentOperatorTuple ι}
    {x y : MPt} (h : y = x) {r : MPt → MPt → ι → H3ModQ → Prop}
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O) (fun _ : MPt => x) (r x)) :
    (h.symm ▸ A : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O) (fun _ : MPt => y) (r y)).index = A.index ∧
    (h.symm ▸ A : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O) (fun _ : MPt => y) (r y)).X = A.X ∧
    (h.symm ▸ A : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O) (fun _ : MPt => y) (r y)).V = A.V ∧
    (h.symm ▸ A : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O) (fun _ : MPt => y) (r y)).flat y = A.flat x := by
  subst h; exact ⟨rfl, rfl, rfl, rfl⟩

private lemma h2a1_single_read {ι₀ α' : Type} [Fintype α'] {O₀ : IndependentOperatorTuple ι₀}
    {r' : MPt → ι₀ → H3ModQ → Prop}
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := α') (fun _ : MPt => O₀) (fun _ : MPt => (0 : MPt)) r')
    (a : α') (hx : (0 : MPt) ∈ A.X a) {i₀ : ι₀} (hIdx : A.index a = i₀)
    {p₀ : (ℂ × ℂ) × ℂ} (hp : p₀ ∈ h1SymbolCone (A.V a)) (w : H1RootGermRepV1 O₀ 0 i₀ p₀) :
    h1GermAngularReadV1 (h4SingleRootSliceLineV1 A hx hIdx) 0 (Set.mem_singleton _) p₀ hp (Quot.mk _ w) =
    h1GermAngularReadV1 (A.line a) 0 hx p₀ hp (Quot.mk _ (hIdx ▸ w)) := by
  cases hIdx; rfl

private lemma h2a1_swap_anchored_roots
    (hRetRoot : T_h_4c2c_moving_retained_incidence_root_atlas_v1)
    (hRefSlice : T_h_1_refined_slit_root_slice_v1)
    (hGluing : T_h_4c2c_fixed_slice_designated_root_gluing_v1)
    (hFaith : T_h_4c2c_rooted_faithfulness_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    {Lam : ℂ} {ι κ α₀ β₀ ν₁ ν₂ γ₁ γ₂ : Type}
    [Fintype α₀] [Fintype β₀] [Fintype ν₁] [Fintype ν₂] [Fintype γ₁] [Fintype γ₂] {m n : ℕ}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1' : IndependentOperatorTuple (Fin m)} {O2' : IndependentOperatorTuple (Fin n)}
    (r1 : Fin m → ι) (r2 : Fin n → κ) (r1A : ν₁ → ι) (r2A : ν₂ → κ)
    (c : OpPhysicalComparison (Fin m) (Fin n))
    (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0)
    (oldT : H4OriginalRootAtEndpointV1 (α := β₀) O2 0)
    (CsA : H1SlitProjectiveCalibrationAtlasV1 (α := ν₁ × α₀) (fun _ => O1) (fun _ => (0 : MPt))
      (fun _ i q => (∃ a, r1A a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i))
    (CtA : H1SlitProjectiveCalibrationAtlasV1 (α := ν₂ × β₀) (fun _ => O2) (fun _ => (0 : MPt))
      (fun _ j q => (∃ b, r2A b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom 0 j))
    {r_s : MPt → Fin m → H3ModQ → Prop} {r_t : MPt → Fin n → H3ModQ → Prop}
    (Cs_raw : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ => O1') (fun _ => (0 : MPt)) r_s)
    (Ct_raw : H1SlitProjectiveCalibrationAtlasV1 (α := γ₂) (fun _ => O2') (fun _ => (0 : MPt)) r_t)
    (old1 : γ₁ → ν₁ × α₀) (old2 : γ₂ → ν₂ × β₀) (hc0 : c.affHom.base 0 = 0)
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1' : IsIndependentOperatorObjectV2 Lam O1') (hO2' : IsIndependentOperatorObjectV2 Lam O2')
    (hRef1 : IsOpFiniteRefinementV2 O1 O1' r1) (hRef2 : IsOpFiniteRefinementV2 O2 O2' r2)
    (hAnc1A : h4AnchoredEndpointRootV1 (C := oldS) r1A CsA)
    (hAnc2A : h4AnchoredEndpointRootV1 (C := oldT) r2A CtA)
    (hIdx1 : ∀ a, CsA.index (old1 a) = r1 (Cs_raw.index a))
    (hIdx2 : ∀ b, CtA.index (old2 b) = r2 (Ct_raw.index b))
    (hFl1 : ∀ s, Cs_raw.flat s = CsA.flat 0) (hFl2 : ∀ s, Ct_raw.flat s = CtA.flat 0)
    (hKeep1 : ∀ a q, ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a → r_s 0 a q)
    (hKeep2 : ∀ b q, ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom 0 b → r_t 0 b q)
    (hSame1 : h4SameOriginalRootSliceV1 CsA Cs_raw old1)
    (hSame2 : h4SameOriginalRootSliceV1 CtA Ct_raw old2)
    (hc : IsRootedOpPhysicalComparisonV1 O1' O2' 1 (fun _ => 1) id id c Cs_raw (hc0.symm ▸ Ct_raw)) :
    ∃ (k1 k2 : ℕ)
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k1) (fun _ => O1') (fun _ => (0 : MPt))
        (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a))
      (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k2) (fun _ => O2') (fun _ => (0 : MPt))
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom 0 b)),
      j6eRefRootSliceAnchoredTo r1 oldS Cs ∧ j6eRefRootSliceAnchoredTo r2 oldT Ct ∧
      h4RootSliceStandardAtV1 Cs ∧ h4RootSliceStandardAtV1 Ct ∧
      IsRootedOpPhysicalComparisonV1 O1' O2' 1 (fun _ => 1) id id c Cs (hc0.symm ▸ Ct) := by
  rcases h2a1_direct_anchored_root hRetRoot hRefSlice hCoverAnc r1 oldS hO1 hO1' hRef1 with
    ⟨k1, Cs, hAncS, hStdS, hFlS⟩
  rcases h2a1_direct_anchored_root hRetRoot hRefSlice hCoverAnc r2 oldT hO2 hO2' hRef2 with
    ⟨k2, Ct, hAncT, hStdT, hFlT⟩
  rcases hAncS.2 with ⟨Cs_O, oldS_d, hAncS_O, hIdxS_d, hFlS_d, hSameS_d⟩
  rcases hAncT.2 with ⟨Ct_O, oldT_d, hAncT_O, hIdxT_d, hFlT_d, hSameT_d⟩
  have hSlitAll := hFaith.2.2.2 Cs_raw (hc0.symm ▸ Ct_raw) (hc0.symm ▸ Ct_raw) hO1' hO2'
    (hc0.symm ▸ h2a1_sky0 hO2') (fun _ => rfl) hc
    (fun i j Ws Wt hP d v hv => ((hc.2.2.2.2.2.2.2.1 i j).1 Ws Wt hP).2.2.2 d v hv)
    (hFaith.2.2.1.1 Cs_raw (hc0.symm ▸ Ct_raw) hO1' hO2' hc)
  have hGl : h4HasSliceGluedModuleMapsV1 O1' O2' c.affHom c.kOp c.TOp Cs (hc0.symm ▸ Ct) := by
    have hT0 : ∀ (y : MPt) (hy : y = 0),
        h4RootSliceStandardAtV1 (hy.symm ▸ Ct) ∧
        (hy.symm ▸ Ct).flat y ((false, false), false) f1CalibratedConePt = O2'.coneFrame y := by
      rintro _ rfl; exact ⟨hStdT, hFlT⟩
    exact hGluing O1' O2' c.affHom c.spin c.kOp hO1' hO2' hc.1 hc.2.2.2.2.1 hc.1.1.continuousAt
      hc.1.2.2.2.2.2.2.2.2.2.2.2.2.2 (h2a1_sky0 hO1') (hc0.symm ▸ h2a1_sky0 hO2')
      (h2a1_id_cover hO1' hc.2.2.1)
      (by rw [hc0]; exact h2a1_id_cover hO2' (fun a b z j hj => by
        have := (hc.2.2.2.1 a b z j (by rwa [hc0])).1; rwa [hc0] at this))
      c.TOp hc.2.2.2.2.2.1 Cs (hc0.symm ▸ Ct) hStdS (hT0 _ hc0).1
      (fun _ _ _ hq => by simpa using hq.1.1)
      (fun _ _ _ hq => by simpa using hq.1.1)
      hFlS (hT0 _ hc0).2
  rcases hGl with ⟨cover, _, _, hCov, _⟩
  refine ⟨k1, k2, Cs, Ct, hAncS, hAncT, hStdS, hStdT,
    hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1, cover, hCov, ?_⟩
  intro R2 _
  have hR2spec := R2.P.spec
  have hOpenAngle : ContinuousOn R2.P.angle R2.P.target := hR2spec.2.2.2.2.2.1.continuousOn
  have hOpenAngleInv : ContinuousOn R2.P.angleInv R2.P.source := hR2spec.2.2.2.2.2.2.1.continuousOn
  refine ⟨?_, ?_⟩
  · intro q hq
    rcases Cs.lift R2.s 0 R2.source_base with ⟨Us0, hUs0⟩
    rcases (hc0.symm ▸ Ct).lift R2.t (c.affHom.base 0) R2.target_base with ⟨Ut0, hUt0⟩
    let Vt := R2.window ∩ R2.P.angle ⁻¹' (R2.P.source ∩ Cs.V R2.s)
    let Vs := R2.P.source ∩ R2.P.angleInv ⁻¹' Vt
    have hPreOpen : IsOpen Vt :=
      (hOpenAngle.mono R2.in_parent).isOpen_inter_preimage Metric.isOpen_ball (hR2spec.2.1.inter (Cs.open_angle R2.s))
    have hVsOpen : IsOpen Vs := hOpenAngleInv.isOpen_inter_preimage hR2spec.2.1 hPreOpen
    have hVsSub : Vs ⊆ R2.P.source ∩ Cs.V R2.s := fun u hu => by
      rw [← (hR2spec.2.2.2.2.2.2.2.2.1 u hu.1).2]; exact hu.2.2
    have hqMem : q ∈ Vt := ⟨hq, (hR2spec.2.2.2.2.2.2.2.1 q (R2.in_parent hq)).1, R2.in_source hq⟩
    have hLs : OpModDomLiftsInto O1' 0 R2.P.i Us0 (h1SymbolCone Vs) := by
      rw [← R2.source_index]
      exact ⟨hUs0.1, hUs0.2.1, hUs0.2.2.1, h2a1_cone_open hVsOpen,
        fun pt hpt => ⟨hpt.2, fun s hs => ⟨hpt.1, mul_ne_zero hs hpt.2⟩⟩,
        fun pt hpt => hUs0.2.2.2.2.2.1 ⟨(hVsSub hpt.1).2, hpt.2⟩,
        fun pt hpt => hUs0.2.2.2.2.2.2 pt ⟨(hVsSub hpt.1).2, hpt.2⟩⟩
    have hLt : OpModDomLiftsInto O2' (c.affHom.base 0) R2.P.j Ut0 (h1SymbolCone Vt) := by
      rw [← R2.target_index]
      exact ⟨hUt0.1, hUt0.2.1, hUt0.2.2.1, h2a1_cone_open hPreOpen,
        fun pt hpt => ⟨hpt.2, fun s hs => ⟨hpt.1, mul_ne_zero hs hpt.2⟩⟩,
        fun pt hpt => hUt0.2.2.2.2.2.1 ⟨R2.in_target hpt.1.1, hpt.2⟩,
        fun pt hpt => hUt0.2.2.2.2.2.2 pt ⟨R2.in_target hpt.1.1, hpt.2⟩⟩
    exact ⟨Vs, Vt, Us0, Ut0, hVsOpen, hPreOpen,
      ⟨(hR2spec.2.2.2.2.2.2.2.1 q (R2.in_parent hq)).1,
        by show R2.P.angleInv (R2.P.angle q) ∈ Vt
           rw [(hR2spec.2.2.2.2.2.2.2.1 q (R2.in_parent hq)).2.1]; exact hqMem⟩,
      hqMem, hVsSub, Set.inter_subset_left,
      fun u hu => ⟨hu.2.1, by show R2.P.angleInv (R2.P.angle u) ∈ Vt
                              rw [(hR2spec.2.2.2.2.2.2.2.1 u (R2.in_parent hu.1)).2.1]; exact hu⟩,
      fun _ hu => hu.2, hLs, hLt⟩
  · intro q hq Vs Vt hVsO hVs hVtO hVt hMap _ Us Ut Ls Lt Is It zs zt hzs hzt ps pt hps hpt hs ht v
    have hPair : OpCompModPair O1' O2' c.affHom R2.P.i R2.P.j (h1SymbolCone Vs) (h1SymbolCone Vt) := by
      refine ⟨Ls.2.2.2.1, Ls.2.2.2.2.1, fun u hu => hR2spec.2.2.2.1 ⟨(hVs hu.1).1, hu.2⟩,
        Lt.2.2.2.1, Lt.2.2.2.2.1, fun u hu => hR2spec.2.2.2.2.1 ⟨R2.in_parent (hVt hu.1), hu.2⟩, fun u hu => ?_⟩
      have hAng := hR2spec.2.2.2.2.2.2.2.1 ![u.1.1, u.1.2] (R2.in_parent (hVt hu.1))
      have hEq : ![R2.P.angle ![u.1.1, u.1.2] 0, R2.P.angle ![u.1.1, u.1.2] 1] = R2.P.angle ![u.1.1, u.1.2] := by
        funext k; fin_cases k <;> rfl
      exact ⟨(R2.P.angle ![u.1.1, u.1.2] 0, R2.P.angle ![u.1.1, u.1.2] 1), ⟨by simpa [hEq] using hMap hu.1, hu.2⟩,
        by simpa using hAng.2.2⟩
    have hf : opModIsAnalytic 0 (h1SymbolCone Vt) (c.FMod R2.P.i R2.P.j v.val) :=
      ((hc.2.2.2.2.2.2.2.1 R2.P.i R2.P.j).1 _ _ hPair).2.2.2 0 v.val v.property
    refine ⟨hf, ?_⟩
    have hqVt : q ∈ Vt := by
      have hqEq : ![pt.1.1, pt.1.2] = q := by funext k; fin_cases k <;> simp [hpt]
      simpa [hqEq] using ht.1
    have hAngQ : R2.P.angle q ∈ Vs := hMap hqVt
    have hDomS : ((R2.P.angle q 0, R2.P.angle q 1), (1 : ℂ)) ∈ O1'.modDom 0 R2.P.i :=
      Ls.2.2.2.2.2.1 ⟨by
        have hEq : ![R2.P.angle q 0, R2.P.angle q 1] = R2.P.angle q := by funext k; fin_cases k <;> rfl
        rw [hEq]; exact hAngQ, one_ne_zero⟩
    have hDomT : ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom 0 R2.P.j := by
      have h1 : ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom (c.affHom.base 0) R2.P.j :=
        Lt.2.2.2.2.2.1 ⟨by
          have hEq : ![q 0, q 1] = q := by funext k; fin_cases k <;> rfl
          change ![q 0, q 1] ∈ Vt; rw [hEq]; exact hqVt, one_ne_zero⟩
      exact (congrArg (fun x => ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom x R2.P.j) hc0).mp h1
    rcases Cs_raw.cover 0 R2.P.i (R2.P.angle q) (hKeep1 _ _ (by simpa using hDomS)) with ⟨s1, hs1Idx, hs1X, hs1V⟩
    rcases Ct_raw.cover 0 R2.P.j q (hKeep2 _ _ (by simpa using hDomT)) with ⟨t1, ht1Idx, ht1X, ht1V⟩
    have hGoodOpen : IsOpen (Vt ∩ Ct_raw.V t1 ∩ R2.P.angle ⁻¹' (Vs ∩ Cs_raw.V s1)) :=
      (hOpenAngle.mono (Set.inter_subset_left.trans (hVt.trans R2.in_parent))).isOpen_inter_preimage
        (hVtO.inter (Ct_raw.open_angle t1)) (hVsO.inter (Cs_raw.open_angle s1))
    rcases Metric.isOpen_iff.mp hGoodOpen q ⟨⟨hqVt, ht1V⟩, hAngQ, hs1V⟩ with ⟨r', hr'pos, hr'sub⟩
    have hCastRaw := h2a1_cast_atlas_eq (r := fun _ => r_t) hc0 Ct_raw
    have hCastCt := h2a1_cast_atlas_eq (r := fun z _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom z b) hc0 Ct
    let R1 : H4RootedPhysicalSliceWindowV1 (h := c.affHom) (k := c.kOp) Cs_raw (hc0.symm ▸ Ct_raw) :=
      { P := R2.P, s := s1, t := t1, source_index := hs1Idx,
        target_index := by rw [hCastRaw.1]; exact ht1Idx,
        source_base := hs1X,
        target_base := by rw [hCastRaw.2.1, hc0]; exact ht1X,
        center := q, radius := r', positive_radius := hr'pos,
        in_parent := fun u hu => R2.in_parent (hVt (hr'sub hu).1.1),
        in_target := fun u hu => by rw [hCastRaw.2.2.1]; exact (hr'sub hu).1.2,
        in_source := fun u hu => (hr'sub hu).2.2 }
    let Vt' := Metric.ball q r'; let Vs' := R2.P.source ∩ R2.P.angleInv ⁻¹' Vt'
    have hVs'O : IsOpen Vs' := hOpenAngleInv.isOpen_inter_preimage hR2spec.2.1 Metric.isOpen_ball
    have hVs'Sub : Vs' ⊆ Vs ∩ Cs_raw.V s1 := fun u hu => by
      rw [← (hR2spec.2.2.2.2.2.2.2.2.1 u hu.1).2]; exact (hr'sub hu.2).2
    have hVt'Sub : Vt' ⊆ Vt := fun u hu => (hr'sub hu).1.1
    have hLs' : OpModDomLiftsInto O1' 0 R2.P.i Us (h1SymbolCone Vs') :=
      ⟨Ls.1, Ls.2.1, Ls.2.2.1, h2a1_cone_open hVs'O,
       fun pt' hpt' => ⟨hpt'.2, fun s hs => ⟨hpt'.1, mul_ne_zero hs hpt'.2⟩⟩,
       fun pt' hpt' => Ls.2.2.2.2.2.1 ⟨(hVs'Sub hpt'.1).1, hpt'.2⟩,
       fun pt' hpt' => Ls.2.2.2.2.2.2 pt' ⟨(hVs'Sub hpt'.1).1, hpt'.2⟩⟩
    have hLt' : OpModDomLiftsInto O2' (c.affHom.base 0) R2.P.j Ut (h1SymbolCone Vt') :=
      ⟨Lt.1, Lt.2.1, Lt.2.2.1, h2a1_cone_open Metric.isOpen_ball,
       fun pt' hpt' => ⟨hpt'.2, fun s hs => ⟨hpt'.1, mul_ne_zero hs hpt'.2⟩⟩,
       fun pt' hpt' => Lt.2.2.2.2.2.1 ⟨hVt'Sub hpt'.1, hpt'.2⟩,
       fun pt' hpt' => Lt.2.2.2.2.2.2 pt' ⟨hVt'Sub hpt'.1, hpt'.2⟩⟩
    have hv' : opModIsAnalytic 0 (h1SymbolCone Vs') v.val := by
      have hSubH3 : opModToH3Set (h1SymbolCone Vs') ⊆ opModToH3Set (h1SymbolCone Vs) :=
        fun qt hqt => ⟨(hVs'Sub hqt.1).1, hqt.2⟩
      have hOpenH3 : IsOpen (opModToH3Set (h1SymbolCone Vs')) :=
        (h2a1_cone_open hVs'O).preimage
          (Continuous.prodMk (Continuous.prodMk ((continuous_apply 0).comp continuous_fst)
            ((continuous_apply 1).comp continuous_fst)) continuous_snd)
      exact ⟨fun d hd pt' hpt' => v.property.1 d hd pt' ⟨(hVs'Sub hpt'.1).1, hpt'.2⟩,
        hOpenH3, fun qt hqt s hs => ⟨hqt.1, mul_ne_zero hs hqt.2⟩,
        fun qt hqt => hqt.2,
        fun r => ⟨(v.property.2.2.2.2.1 r).1.mono hSubH3,
          fun qt hqt s hs => (v.property.2.2.2.2.1 r).2 qt (hSubH3 hqt) s hs⟩,
        fun K hK hKsub => v.property.2.2.2.2.2 K hK (hKsub.trans hSubH3)⟩
    have hps' : ps ∈ h1SymbolCone Vs' :=
      ⟨⟨(hVs hs.1).1, by
        have hEq : ![ps.1.1, ps.1.2] = R2.P.angle q := by funext k; fin_cases k <;> simp [hps]
        change R2.P.angleInv ![ps.1.1, ps.1.2] ∈ Metric.ball q r'
        rw [hEq, (hR2spec.2.2.2.2.2.2.2.1 q (R2.in_parent hq)).2.1]; exact Metric.mem_ball_self hr'pos⟩, hs.2⟩
    have hpt' : pt ∈ h1SymbolCone Vt' :=
      ⟨by
        have hEq : ![pt.1.1, pt.1.2] = q := by funext k; fin_cases k <;> simp [hpt]
        change ![pt.1.1, pt.1.2] ∈ Metric.ball q r'
        rw [hEq]; exact Metric.mem_ball_self hr'pos, ht.2⟩
    rcases (hSlitAll R1).2 q (Metric.mem_ball_self hr'pos) Vs' Vt' hVs'O
      (fun u hu => ⟨(hVs (hVs'Sub hu).1).1, (hVs'Sub hu).2⟩) Metric.isOpen_ball Subset.rfl
      (fun u hu => ⟨(hR2spec.2.2.2.2.2.2.2.1 u (R2.in_parent (hVt (hVt'Sub hu)))).1,
        by show R2.P.angleInv (R2.P.angle u) ∈ Vt'
           rw [(hR2spec.2.2.2.2.2.2.2.1 u (R2.in_parent (hVt (hVt'Sub hu)))).2.1]; exact hu⟩)
      (fun _ hu => hu.2) Us Ut hLs' hLt' Is It zs zt hzs hzt hps hpt hps' hpt' ⟨v.val, hv'⟩ with ⟨hf', hEq1, hEq2⟩
    have hFlatS : Cs.flat 0 = Cs_raw.flat 0 := by rw [hFlS_d 0, hAncS_O.2.2.2.1 0, hFl1 0, hAnc1A.2.2.2.1 0]
    have hFlatT : (hc0.symm ▸ Ct).flat (c.affHom.base 0) = (hc0.symm ▸ Ct_raw).flat (c.affHom.base 0) := by
      rw [hCastCt.2.2.2, hCastRaw.2.2.2, hFlT_d 0, hAncT_O.2.2.2.1 0, hFl2 0, hAnc2A.2.2.2.1 0]
    have hpsCs : ps ∈ h1SymbolCone (Cs.V R2.s) := ⟨(hVs hs.1).2, hs.2⟩
    have hpsRaw : ps ∈ h1SymbolCone (Cs_raw.V R1.s) := ⟨(hVs'Sub hps'.1).2, hps'.2⟩
    have hSrcEq :
        h1GermSlitReadV1 (h4SingleRootSliceLineV1 Cs R2.source_base R2.source_index)
          0 (Set.mem_singleton _) (Cs.flat 0) Is zs hpsCs (Quot.mk _ ⟨Us, _, Ls, hs, v⟩) =
        h1GermSlitReadV1 (h4SingleRootSliceLineV1 Cs_raw R1.source_base R1.source_index)
          0 (Set.mem_singleton _) (Cs_raw.flat 0) Is zs hpsRaw
          (Quot.mk _ ⟨Us, _, hLs', hps', ⟨v.val, hv'⟩⟩) := by
      have hRestr : (Quot.mk (H1RootGermRelV1 (O := O1') (x := 0) (i := R2.P.i) (p := ps))
          ⟨Us, _, Ls, hs, v⟩ : H1RootGermV1 O1' 0 R2.P.i ps) =
          Quot.mk _ ⟨Us, _, hLs', hps', ⟨v.val, hv'⟩⟩ :=
        Quot.sound ⟨Us, h1SymbolCone Vs', hLs', hps', Subset.rfl, Subset.rfl,
          fun u hu => ⟨(hVs'Sub hu.1).1, hu.2⟩, Subset.rfl, ⟨v.val, hv'⟩, ⟨v.val, hv'⟩,
          fun _ _ _ => rfl, fun _ _ _ => rfl, rfl⟩
      rw [hRestr]; unfold h1GermSlitReadV1; rw [hFlatS]; congr 1
      have hR_cs := h2a1_single_read Cs R2.s R2.source_base R2.source_index hpsCs ⟨Us, _, hLs', hps', ⟨v.val, hv'⟩⟩
      have hR_raw := h2a1_single_read Cs_raw R1.s R1.source_base R1.source_index hpsRaw ⟨Us, _, hLs', hps', ⟨v.val, hv'⟩⟩
      have hE := h2a1_read_eq_anchored hCoverAnc oldS CsA Cs_O Cs_raw Cs old1 oldS_d hO1 hRef1
        hAnc1A hAncS_O hSame1 hIdx1 hSameS_d hIdxS_d hs1X R2.source_base
        (hs1Idx.trans R2.source_index.symm) hpsRaw hpsCs
        (R2.source_index ▸ ⟨Us, _, hLs', hps', ⟨v.val, hv'⟩⟩)
      have hCastEq : ∀ (i0 i1 i2 : Fin m) (h1 : i1 = i0) (h2 : i2 = i0) (w : H1RootGermRepV1 O1' 0 i0 ps),
          ((h1.trans h2.symm).symm ▸ (h2 ▸ w) : H1RootGermRepV1 O1' 0 i1 ps) = (h1 ▸ w) := by
        rintro _ _ _ rfl rfl _; rfl
      rw [hCastEq _ _ _ hs1Idx R2.source_index _] at hE
      exact hR_cs.trans (hE.trans hR_raw.symm)
    have hTgtEq :
        h1GermSlitReadV1 (h4SingleRootSliceLineV1 (hc0.symm ▸ Ct) R2.target_base R2.target_index)
          (c.affHom.base 0) (Set.mem_singleton _) ((hc0.symm ▸ Ct).flat (c.affHom.base 0)) It zt
          ⟨R2.in_target (hVt ht.1), ht.2⟩ (Quot.mk _ ⟨Ut, _, Lt, ht, ⟨c.FMod R2.P.i R2.P.j v.val, hf⟩⟩) =
        h1GermSlitReadV1 (h4SingleRootSliceLineV1 (hc0.symm ▸ Ct_raw) R1.target_base R1.target_index)
          (c.affHom.base 0) (Set.mem_singleton _) ((hc0.symm ▸ Ct_raw).flat (c.affHom.base 0)) It zt
          ⟨R1.in_target hpt'.1, hpt'.2⟩ (Quot.mk _ ⟨Ut, _, hLt', hpt', ⟨c.FMod R2.P.i R2.P.j v.val, hf'⟩⟩) := by
      have hRestr : (Quot.mk (H1RootGermRelV1 (O := O2') (x := c.affHom.base 0) (i := R2.P.j) (p := pt))
          ⟨Ut, _, Lt, ht, ⟨c.FMod R2.P.i R2.P.j v.val, hf⟩⟩ : H1RootGermV1 O2' (c.affHom.base 0) R2.P.j pt) =
          Quot.mk _ ⟨Ut, _, hLt', hpt', ⟨c.FMod R2.P.i R2.P.j v.val, hf'⟩⟩ :=
        Quot.sound ⟨Ut, h1SymbolCone Vt', hLt', hpt', Subset.rfl, Subset.rfl,
          fun u hu => ⟨hVt'Sub hu.1, hu.2⟩, Subset.rfl, ⟨c.FMod R2.P.i R2.P.j v.val, hf'⟩,
          ⟨c.FMod R2.P.i R2.P.j v.val, hf'⟩, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl⟩
      rw [hRestr]; unfold h1GermSlitReadV1; rw [hFlatT]; congr 1
      have hTgtAux : ∀ (y : MPt) (hy : y = 0)
          (a2 : Fin k2) (ha2X : y ∈ (hy.symm ▸ Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k2)
            (fun _ : MPt => O2') (fun _ : MPt => y) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom y b)).X a2)
          (ha2Idx : (hy.symm ▸ Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k2)
            (fun _ : MPt => O2') (fun _ : MPt => y) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom y b)).index a2 = R2.P.j)
          (a1 : γ₂) (ha1X : y ∈ (hy.symm ▸ Ct_raw : H1SlitProjectiveCalibrationAtlasV1 (α := γ₂)
            (fun _ : MPt => O2') (fun _ : MPt => y) r_t).X a1)
          (ha1Idx : (hy.symm ▸ Ct_raw : H1SlitProjectiveCalibrationAtlasV1 (α := γ₂)
            (fun _ : MPt => O2') (fun _ : MPt => y) r_t).index a1 = R2.P.j)
          (hp2 : pt ∈ h1SymbolCone ((hy.symm ▸ Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k2)
            (fun _ : MPt => O2') (fun _ : MPt => y) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom y b)).V a2))
          (hp1 : pt ∈ h1SymbolCone ((hy.symm ▸ Ct_raw : H1SlitProjectiveCalibrationAtlasV1 (α := γ₂)
            (fun _ : MPt => O2') (fun _ : MPt => y) r_t).V a1))
          (w : H1RootGermRepV1 O2' y R2.P.j pt),
          h1GermAngularReadV1 (h4SingleRootSliceLineV1 (hy.symm ▸ Ct) ha2X ha2Idx)
            y (Set.mem_singleton _) pt hp2 (Quot.mk _ w) =
          h1GermAngularReadV1 (h4SingleRootSliceLineV1 (hy.symm ▸ Ct_raw) ha1X ha1Idx)
            y (Set.mem_singleton _) pt hp1 (Quot.mk _ w) := by
        rintro _ rfl a2 ha2X ha2Idx a1 ha1X ha1Idx hp2 hp1 w
        rw [h2a1_single_read Ct a2 ha2X ha2Idx, h2a1_single_read Ct_raw a1 ha1X ha1Idx]
        have hE := h2a1_read_eq_anchored hCoverAnc oldT CtA Ct_O Ct_raw Ct old2 oldT_d hO2 hRef2
          hAnc2A hAncT_O hSame2 hIdx2 hSameT_d hIdxT_d ha1X ha2X
          (ha1Idx.trans ha2Idx.symm) hp1 hp2 (ha2Idx ▸ w)
        have hCastEq : ∀ (i0 i1 i2 : Fin n) (h1 : i1 = i0) (h2 : i2 = i0) (w0 : H1RootGermRepV1 O2' 0 i0 pt),
            ((h1.trans h2.symm).symm ▸ (h2 ▸ w0) : H1RootGermRepV1 O2' 0 i1 pt) = (h1 ▸ w0) := by
          rintro _ _ _ rfl rfl _; rfl
        rw [hCastEq _ _ _ ha1Idx ha2Idx _] at hE
        exact hE
      exact hTgtAux (c.affHom.base 0) hc0 R2.t R2.target_base R2.target_index R1.t R1.target_base R1.target_index
        ⟨R2.in_target (hVt ht.1), ht.2⟩ ⟨R1.in_target hpt'.1, hpt'.2⟩
        ⟨Ut, _, hLt', hpt', ⟨c.FMod R2.P.i R2.P.j v.val, hf'⟩⟩
    rw [hSrcEq, hTgtEq, hFlatS, hFlatT]; exact ⟨hEq1, hEq2⟩

/-! ### Section 3: Main Theorem -/

theorem S_j_6e_h2a1_root_reanchor_v1_v1
    (hRefSlice : T_h_1_refined_slit_root_slice_v1)
    (hChosen : T_h_4c2c_chosen_chart_restriction_v1)
    (hRetRoot : T_h_4c2c_moving_retained_incidence_root_atlas_v1)
    (hGluing : T_h_4c2c_fixed_slice_designated_root_gluing_v1)
    (hFaith : T_h_4c2c_rooted_faithfulness_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1) :
    T_j_6e_h2a1_root_reanchor_v1 :=
  ⟨fun _ _ _ _ _ _ hO hO' hRef hFull => h2a1_ref_maps_of_oy hChosen hCoverAnc hO hO' hRef hFull,
   fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r1 r2 r1A r2A c oldS oldT CsA CtA _ _ Cs_raw Ct_raw
      old1 old2 hc0 hO1 hO2 hO1' hO2' hRef1 hRef2 hA1 hA2 hI1 hI2 hF1 hF2 hK1 hK2 hS1 hS2 hc =>
      h2a1_swap_anchored_roots hRetRoot hRefSlice hGluing hFaith hCoverAnc r1 r2 r1A r2A c oldS oldT
        CsA CtA Cs_raw Ct_raw old1 old2 hc0 hO1 hO2 hO1' hO2' hRef1 hRef2 hA1 hA2 hI1 hI2 hF1 hF2 hK1 hK2 hS1 hS2 hc⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
