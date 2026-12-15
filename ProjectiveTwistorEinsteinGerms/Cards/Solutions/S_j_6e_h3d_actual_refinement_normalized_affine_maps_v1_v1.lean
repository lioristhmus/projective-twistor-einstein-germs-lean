module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_chosen_chart_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_cover_and_anchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_comp_two_part_arrow_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_actual_refinement_normalized_affine_maps_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

private lemma h3dNorm_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h3dNorm_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : IsHoloAtlas 5 O.UY O.OY O.phiY :=
  (h3dNorm_cal hO).1.1

private lemma h3dNorm_locMod {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : OpIsLocallyStandardModuleV2 O :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h3dNorm_mod0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : OpIsLocallyStandardModuleAtV2 O 0 :=
  let ⟨_, hWn, _, hMod, _⟩ := h3dNorm_locMod hO; hMod 0 (mem_of_mem_nhds hWn)

private lemma h3dNorm_same_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p : ι × P9Pt} (hp : p.2 ∈ U p.1) :
    AtlasSame O φ p p :=
  ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩

private lemma h3dNorm_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1,
   by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h3dNorm_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨h.1, by rw [← h.2, h1.2, h2.2]⟩

private lemma h3dNorm_in_coord {ι : Type} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    {p : ι × P9Pt} {i : ι} (h : AtlasInChart O p i) : AtlasSame O φ p (i, atlasCoord φ p i) :=
  ⟨h, rfl⟩

private lemma h3dNorm_oy_full_of_from {Lam : ℂ} {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hO' : IsIndependentOperatorObjectV2 Lam O')
    {h_from : CalibratedAffineHom κ ι}
    (hV : h_from.Vsrc = O'.UY) (hf : h_from.f = fun p => (ref p.1, p.2))
    (hC : IsCalibratedAffineComparison (opToCalibratedAffine O') (opToCalibratedAffine O) h_from) :
    ∀ a b, O.OY (ref a) (ref b) ∩ O'.UY a ∩ (O.phiY (ref a) (ref b)) ⁻¹' O'.UY b ⊆ O'.OY a b := by
  have hA := h3dNorm_at hO; have hA' := h3dNorm_at hO'
  intro a b y ⟨⟨hyO, hyUa⟩, hyUb⟩
  have hMapA : AtlasMapsTo O'.OY O'.phiY O.OY O.phiY h_from.Vsrc h_from.f (a, y) (ref a, y) :=
    ⟨(a, y), h3dNorm_same_refl hA' hyUa, by rw [hV]; exact hyUa,
      by rw [hf]; exact h3dNorm_same_refl hA ((hA.2.1 (ref a) (ref b)).2 hyO)⟩
  have hMapB : AtlasMapsTo O'.OY O'.phiY O.OY O.phiY h_from.Vsrc h_from.f
      (b, O.phiY (ref a) (ref b) y) (ref a, y) :=
    ⟨(b, O.phiY (ref a) (ref b) y), h3dNorm_same_refl hA' hyUb, by rw [hV]; exact hyUb,
      by rw [hf]; exact h3dNorm_same_symm hA ⟨hyO, rfl⟩⟩
  rcases hC.2.2.2.2.2.2.2.1 _ _ hMapA with ⟨q1, hq1S, hq1V, hq1F⟩
  rcases hC.2.2.2.2.2.2.2.1 _ _ hMapB with ⟨q2, hq2S, hq2V, hq2F⟩
  have hF := hC.2.2.2.2.2.2.1.1 q1 q2 hq1V hq2V (h3dNorm_same_trans hA (h3dNorm_same_symm hA hq1S) hq2S)
  exact (h3dNorm_same_trans hA' (h3dNorm_same_symm hA' hq1F) (h3dNorm_same_trans hA' hF hq2F)).1

private lemma h3dNorm_ref_maps_of_oy (hChosen : T_h_4c2c_chosen_chart_restriction_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hShift : T_h_4c2c_moving_comp_two_part_arrow_v1)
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
      (∀ i, h_to.Vsrc i = {y ∈ O.UY i | ∃ a : Fin m, y ∈ O.OY i (ref a) ∧ O.phiY i (ref a) y ∈ O'.UY a}) ∧
      (∀ a i y, h_from.unit a i y = O.cY (ref a) i y ∧
        h_from.shift a i y = O.u1Shift (ref a) i y) ∧
      (∀ i a y, h_to.unit i a y = O.cY i (ref a) y ∧
        h_to.shift i a y = O.u1Shift i (ref a) y) := by
  have hA := h3dNorm_at hO; have hA' := h3dNorm_at hO'
  have hCov : h4c2c_chartsCoverSky O 0 ref O'.UY := by
    intro a b z
    rcases (h3dNorm_mod0 hO').2.2.2.1 a b z with ⟨j, h1, h2, hIn'⟩
    have hPatch := (hRef.1 j).1
    have hSame := ((hRef.2.2.2.2.1.self_of_nhds _ _ _).2 j hIn').1
    have hInO : AtlasInChart O.OY (O.Q 0 (O.modPatch (ref j)).1 (O.modPatch (ref j)).2
        (p1p1Coord (a, b) (O.modPatch (ref j)) z)) (ref j) := by
      rw [← hPatch]; exact (h3dNorm_same_symm hA hSame).1
    have hEq : atlasCoord O.phiY (O.Q 0 (O.modPatch (ref j)).1 (O.modPatch (ref j)).2
        (p1p1Coord (a, b) (O.modPatch (ref j)) z)) (ref j) =
        atlasCoord O'.phiY (O'.Q 0 (O'.modPatch j).1 (O'.modPatch j).2
          (p1p1Coord (a, b) (O'.modPatch j) z)) j := by
      rw [← hPatch]; exact (h3dNorm_same_symm hA hSame).2
    refine ⟨j, hPatch ▸ h1, hPatch ▸ h2, hInO, ?_⟩
    rw [hEq]; exact (hA'.2.1 j _).2 (hA'.2.2.2.2.1 _ j hIn')
  rcases hChosen Lam ι m O ref O'.UY hO (fun a => hA'.1 a) (fun a => (hRef.1 a).2.1) hCov with ⟨R⟩
  have hAR := h3dNorm_at R.independent
  have hOY : O'.OY = R.object.OY := by
    funext a b; ext y; constructor
    · intro hy
      have h1 : y ∈ O.OY (ref a) (ref b) := (hRef.2.1 a b).1 hy
      have hyU : y ∈ R.object.UY a := R.chart.symm ▸ (hA'.2.1 a b).2 hy
      have hphiU : O.phiY (ref a) (ref b) y ∈ R.object.UY b := by
        have h2 := hA'.2.2.2.2.1 a b hy
        rw [(hRef.2.2.2.2.2.2.1 a b y hy).1] at h2; exact R.chart.symm ▸ (hA'.2.1 b a).2 h2
      exact h3dNorm_oy_full_of_from hO R.independent (R.fromSrc.trans R.chart.symm) R.fromMap R.backward a b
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
    have hSameO := h3dNorm_same_trans hA haSame (h3dNorm_same_symm hA hbSame)
    have hInR : atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a ∈ R.object.OY a b :=
      h3dNorm_oy_full_of_from hO R.independent (R.fromSrc.trans R.chart.symm) R.fromMap R.backward a b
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
      exact h3dNorm_same_trans hAR (haCoord ▸ h3dNorm_in_coord ha') (h3dNorm_same_trans hAR hSameAB (h3dNorm_same_symm hAR (h3dNorm_in_coord hb)))
    refine ⟨hQsame, fun c hc => ?_⟩
    have hc' : AtlasInChart O'.OY (O'.Q x ab1 ab2 z) c := by
      rw [hOY]; exact (h3dNorm_same_trans hAR hQsame (h3dNorm_in_coord hc)).1
    rw [((h1 ab1 ab2 z).2 c hc').2, ((h2 ab1 ab2 z).2 c hc).2]
  obtain ⟨gTo, gFrom, _, hToBase, hFromBase, hFromSrc, hFromMap, hFromUnitShift, hToSrcEq,
    hToTgt, hToInv, hToUnitShift, hToCmp, hFromCmp, _⟩ :=
    hShift.1 hO (fun a => (hRef.1 a).2.1) R
  have hFromC : IsCalibratedAffineComparison (opToCalibratedAffine O') (opToCalibratedAffine O) gFrom :=
    hCoverAnc.2.2.2.2.1.1 R.independent hO' hO R.chart.symm hOY
      (fun a b y hy => by rw [(hRef.2.2.2.2.2.2.1 a b y (hOY.symm ▸ hy)).1, R.phi a b])
      (fun a b y hy => by rw [(hRef.2.2.2.2.2.2.1 a b y (hOY.symm ▸ hy)).2.1, (R.finite.2.2.2.2.2.2.1 a b y hy).2.1])
      (fun a b y hy => by rw [(hRef.2.2.2.2.2.2.1 a b y (hOY.symm ▸ hy)).2.2, (R.finite.2.2.2.2.2.2.1 a b y hy).2.2])
      (fun a y hy => by rw [hRef.2.2.2.2.2.2.2.1 a y (R.chart ▸ hy), R.finite.2.2.2.2.2.2.2.1 a y hy])
      hSameQ hFromCmp
  have hToC : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O') gTo :=
    hCoverAnc.2.2.2.2.1.2.1 hO R.independent hO' R.chart.symm hOY
      (fun a b y hy => by rw [(hRef.2.2.2.2.2.2.1 a b y (hOY.symm ▸ hy)).1, R.phi a b])
      (fun a b y hy => by rw [(hRef.2.2.2.2.2.2.1 a b y (hOY.symm ▸ hy)).2.1, (R.finite.2.2.2.2.2.2.1 a b y hy).2.1])
      (fun a b y hy => by rw [(hRef.2.2.2.2.2.2.1 a b y (hOY.symm ▸ hy)).2.2, (R.finite.2.2.2.2.2.2.1 a b y hy).2.2])
      (fun a y hy => by rw [hRef.2.2.2.2.2.2.2.1 a y (R.chart ▸ hy), R.finite.2.2.2.2.2.2.2.1 a y hy])
      hSameQ hToCmp
  refine ⟨gFrom, gTo, hFromBase, hFromSrc, hFromMap, hFromC,
    hToBase, hToTgt, hToInv, hToC, ?_, hFromUnitShift, hToUnitShift⟩
  exact fun i => (hToSrcEq i).trans (R.toSrc i)

theorem S_j_6e_h3d_actual_refinement_normalized_affine_maps_v1_v1
    (hChosen : T_h_4c2c_chosen_chart_restriction_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hShift : T_h_4c2c_moving_comp_two_part_arrow_v1) :
    T_j_6e_h3d_actual_refinement_normalized_affine_maps_v1 :=
  fun _ _ _ hO hR hRef hFull => h3dNorm_ref_maps_of_oy hChosen hCoverAnc hShift hO hR hRef hFull

end ProjectiveTwistorEinsteinGerms.Cards

end
