module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_canonical_refinement_moving_cover_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma dot_h4_ref_cal {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Λ O) : IsCalibratedAffineObject Λ (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma dot_h4_ref_same_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p : ι × P9Pt} (hp : p.2 ∈ U p.1) : AtlasSame O φ p p := ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩
private lemma dot_h4_ref_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩
private lemma dot_h4_ref_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt} (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1); exact ⟨h.1, by rw [← h.2, h1.2, h2.2]⟩
private lemma dot_h4_ref_in_coord {ι : Type} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt} {p : ι × P9Pt} {i : ι} (h : AtlasInChart O p i) : AtlasSame O φ p (i, atlasCoord φ p i) := ⟨h, rfl⟩
private lemma dot_h4_ref_atlasIn_open {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt} {W : ι → Set P9Pt} (hA : IsHoloAtlas 5 U O φ) (hWo : ∀ k, IsOpen (W k)) (i : ι) : IsOpen {y ∈ U i | AtlasIn O φ W (i, y)} := by
  refine isOpen_iff_mem_nhds.mpr fun y ⟨_, q, hqS, hqW⟩ => ?_
  have hOpen : IsOpen (O i q.1 ∩ φ i q.1 ⁻¹' W q.1) := (hA.2.2.2.1 i q.1).continuousOn.isOpen_inter_preimage (hA.2.1 i q.1).1 (hWo q.1)
  exact _root_.mem_nhds_iff.mpr ⟨O i q.1 ∩ φ i q.1 ⁻¹' W q.1, fun y' hy' => ⟨(hA.2.1 i q.1).2 hy'.1, (q.1, φ i q.1 y'), ⟨hy'.1, rfl⟩, hy'.2⟩, hOpen, ⟨hqS.1, by simpa [hqS.2] using hqW⟩⟩
private lemma dot_h4_ref_builder {Λ : ℂ} {ι α : Type} [Fintype α]
    (O : IndependentOperatorTuple ι) (O' : IndependentOperatorTuple α)
    (r : α → ι) (h_from : CalibratedAffineHom α ι)
    (hO : IsIndependentOperatorObjectV2 Λ O) (hO' : IsIndependentOperatorObjectV2 Λ O')
    (hR : IsOpFiniteRefinementV2 O O' r)
    (hFb : h_from.base = id) (hFs : h_from.Vsrc = O'.UY) (hFf : h_from.f = fun p => (r p.1, p.2))
    (hFc : IsCalibratedAffineComparison (opToCalibratedAffine O') (opToCalibratedAffine O) h_from) :
    ∃ h_to : CalibratedAffineHom ι α,
      h_to.base = id ∧ h_to.Vtgt = O'.UY ∧ h_to.fInv = (fun p => (r p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O') h_to ∧
      (∀ x, h4IsOpRefinementNear O O' r x →
        ∀ a b z j, AtlasInChart O.OY (O.Q x a b z) j →
          atlasCoord O.phiY (O.Q x a b z) j ∈ h_to.Vsrc j) := by
  have _ := hFb
  have hCO := dot_h4_ref_cal hO; have hCO' := dot_h4_ref_cal hO'
  have hA := hCO.1.1; have hA' := hCO'.1.1
  have hSameLift : ∀ {a a' : α} {w w' : P9Pt}, w ∈ O'.UY a → w' ∈ O'.UY a' →
      AtlasSame O.OY O.phiY (r a, w) (r a', w') → AtlasSame O'.OY O'.phiY (a, w) (a', w') := by
    intro a a' w w' hw hw' hS
    have hM1 : AtlasMapsTo O'.OY O'.phiY O.OY O.phiY h_from.Vsrc h_from.f (a, w) (r a, w) :=
      ⟨(a, w), dot_h4_ref_same_refl hA' hw, hFs.symm ▸ hw, by rw [hFf]; exact dot_h4_ref_same_refl hA ((hR.1 a).2.1 hw)⟩
    have hM2 : AtlasMapsTo O'.OY O'.phiY O.OY O.phiY h_from.Vsrc h_from.f (a', w') (r a, w) :=
      ⟨(a', w'), dot_h4_ref_same_refl hA' hw', hFs.symm ▸ hw', by rw [hFf]; exact dot_h4_ref_same_symm hA hS⟩
    rcases hFc.2.2.2.2.2.2.2.1 _ _ hM1 with ⟨q1, hq1S, hq1V, hq1I⟩
    rcases hFc.2.2.2.2.2.2.2.1 _ _ hM2 with ⟨q2, hq2S, hq2V, hq2I⟩
    exact dot_h4_ref_same_trans hA' (dot_h4_ref_same_symm hA' hq1I)
      (dot_h4_ref_same_trans hA' (hFc.2.2.2.2.2.2.1.1 q1 q2 hq1V hq2V (dot_h4_ref_same_trans hA (dot_h4_ref_same_symm hA hq1S) hq2S)) hq2I)
  let a0 : α := ((hR.2.2.2.2.1.self_of_nhds false false (0, 0)).1).choose
  let h_to : CalibratedAffineHom ι α :=
    { base := id
      Vsrc := fun j => ⋃ a : α, {y | y ∈ O.OY j (r a) ∧ O.phiY j (r a) y ∈ O'.UY a}
      Vtgt := O'.UY
      f := fun p =>
        if h : ∃ a : α, p.2 ∈ O.OY p.1 (r a) ∧ O.phiY p.1 (r a) p.2 ∈ O'.UY a then
          (h.choose, O.phiY p.1 (r h.choose) p.2)
        else (a0, p.2)
      fInv := fun p => (r p.1, p.2)
      unit := fun j a => O.cY j (r a)
      shift := fun j a => O.u1Shift j (r a) }
  have hFChar : ∀ j y, y ∈ h_to.Vsrc j → ∀ a : α, y ∈ O.OY j (r a) → O.phiY j (r a) y ∈ O'.UY a →
      AtlasSame O'.OY O'.phiY (h_to.f (j, y)) (a, O.phiY j (r a) y) := by
    intro j y _ a hOja hUja
    have hEx : ∃ k : α, y ∈ O.OY j (r k) ∧ O.phiY j (r k) y ∈ O'.UY k := ⟨a, hOja, hUja⟩
    have hf : h_to.f (j, y) = (hEx.choose, O.phiY j (r hEx.choose) y) := by dsimp only [h_to]; split_ifs; rfl
    rw [hf]
    exact hSameLift hEx.choose_spec.2 hUja
      (dot_h4_ref_same_trans hA
        (dot_h4_ref_same_symm hA (show AtlasSame O.OY O.phiY (j, y) (r hEx.choose, O.phiY j (r hEx.choose) y) from ⟨hEx.choose_spec.1, rfl⟩))
        (show AtlasSame O.OY O.phiY (j, y) (r a, O.phiY j (r a) y) from ⟨hOja, rfl⟩))
  have hFIn : ∀ j y b, y ∈ h_to.Vsrc j → AtlasInChart O'.OY (h_to.f (j, y)) b →
      y ∈ O.OY j (r b) ∧ atlasCoord O'.phiY (h_to.f (j, y)) b = O.phiY j (r b) y ∧ O.phiY j (r b) y ∈ O'.UY b := by
    intro j y b hy hb
    rcases Set.mem_iUnion.mp hy with ⟨a, hOja, hUja⟩
    have hS' : AtlasSame O'.OY O'.phiY (a, O.phiY j (r a) y) (b, atlasCoord O'.phiY (h_to.f (j, y)) b) :=
      dot_h4_ref_same_trans hA' (dot_h4_ref_same_symm hA' (hFChar j y hy a hOja hUja)) (dot_h4_ref_in_coord hb)
    have hSO : AtlasSame O.OY O.phiY (r a, O.phiY j (r a) y) (r b, atlasCoord O'.phiY (h_to.f (j, y)) b) :=
      ⟨(hR.2.1 a b).1 hS'.1, (hR.2.2.2.2.2.2.1 a b _ hS'.1).1.symm.trans hS'.2⟩
    have hSj : AtlasSame O.OY O.phiY (j, y) (r b, atlasCoord O'.phiY (h_to.f (j, y)) b) :=
      dot_h4_ref_same_trans hA (show AtlasSame O.OY O.phiY (j, y) (r a, O.phiY j (r a) y) from ⟨hOja, rfl⟩) hSO
    have hU : atlasCoord O'.phiY (h_to.f (j, y)) b ∈ O'.UY b := (hA'.2.1 b _).2 (hA'.2.2.2.2.1 _ b hb)
    exact ⟨hSj.1, hSj.2.symm, hSj.2 ▸ hU⟩
  have hCov : ∀ x, h4IsOpRefinementNear O O' r x → ∀ a b z j, AtlasInChart O.OY (O.Q x a b z) j → atlasCoord O.phiY (O.Q x a b z) j ∈ h_to.Vsrc j := by
    intro x hNear a b z j hj
    rcases (hNear.self_of_nhds.1 a b z).1 with ⟨k, hkIn, hkS⟩
    have hS : AtlasSame O.OY O.phiY (j, atlasCoord O.phiY (O.Q x a b z) j) (r k, atlasCoord O'.phiY (O'.Q x a b z) k) :=
      dot_h4_ref_same_trans hA (dot_h4_ref_same_symm hA (dot_h4_ref_in_coord hj)) (dot_h4_ref_same_symm hA hkS)
    exact Set.mem_iUnion.mpr ⟨k, hS.1, by rw [hS.2]; exact (hA'.2.1 k _).2 (hA'.2.2.2.2.1 _ k hkIn)⟩
  have hVsrcNb : IsAtlasNbhd O.UY O.OY O.phiY h_to.Vsrc {p | ∃ a b z, p = O.Q 0 a b z} :=
    ⟨fun j => ⟨isOpen_iUnion fun a =>
        (hA.2.2.2.1 j (r a)).continuousOn.isOpen_inter_preimage (hA.2.1 j (r a)).1 (hA'.1 a),
      fun _ hy => let ⟨_, h1, _⟩ := Set.mem_iUnion.mp hy; (hA.2.1 j _).2 h1⟩,
     by rintro _ ⟨a, b, z, rfl⟩
        rcases (hR.2.2.2.2.1.self_of_nhds a b z).1 with ⟨k, hkIn, hkS⟩
        have hwU : atlasCoord O'.phiY (O'.Q 0 a b z) k ∈ O'.UY k := (hA'.2.1 k _).2 (hA'.2.2.2.2.1 _ k hkIn)
        have hrr := dot_h4_ref_same_refl hA (p := (r k, atlasCoord O'.phiY (O'.Q 0 a b z) k)) ((hR.1 k).2.1 hwU)
        have hrr2 : O.phiY (r k) (r k) (atlasCoord O'.phiY (O'.Q 0 a b z) k) = atlasCoord O'.phiY (O'.Q 0 a b z) k := hrr.2
        exact ⟨(r k, atlasCoord O'.phiY (O'.Q 0 a b z) k), dot_h4_ref_same_symm hA hkS,
          Set.mem_iUnion.mpr ⟨k, hrr.1, by rw [hrr2]; exact hwU⟩⟩⟩
  have hMapF : IsAtlasMapOn O.OY O.phiY O'.OY O'.phiY h_to.Vsrc h_to.f := by
    refine ⟨fun ⟨j1, y1⟩ ⟨j2, y2⟩ hy1 hy2 hS => ?_, fun ⟨j, y⟩ hy => ?_⟩
    · rcases Set.mem_iUnion.mp hy1 with ⟨a1, hO1, hU1⟩
      rcases Set.mem_iUnion.mp hy2 with ⟨a2, hO2, hU2⟩
      exact dot_h4_ref_same_trans hA' (hFChar j1 y1 hy1 a1 hO1 hU1)
        (dot_h4_ref_same_trans hA' (hSameLift hU1 hU2 (dot_h4_ref_same_trans hA
          (dot_h4_ref_same_symm hA (show AtlasSame O.OY O.phiY (j1, y1) (r a1, O.phiY j1 (r a1) y1) from ⟨hO1, rfl⟩))
          (dot_h4_ref_same_trans hA hS (show AtlasSame O.OY O.phiY (j2, y2) (r a2, O.phiY j2 (r a2) y2) from ⟨hO2, rfl⟩))))
          (dot_h4_ref_same_symm hA' (hFChar j2 y2 hy2 a2 hO2 hU2)))
    · rcases Set.mem_iUnion.mp hy with ⟨a, hOa, hUa⟩
      have hOp : IsOpen {y' | y' ∈ O.OY j (r a) ∧ O.phiY j (r a) y' ∈ O'.UY a} :=
        (hA.2.2.2.1 j (r a)).continuousOn.isOpen_inter_preimage (hA.2.1 j (r a)).1 (hA'.1 a)
      have hEv : ∀ᶠ y' in 𝓝 y, y' ∈ O.OY j (r a) ∧ O.phiY j (r a) y' ∈ O'.UY a := hOp.mem_nhds ⟨hOa, hUa⟩
      refine ⟨a, by filter_upwards [hEv] with y' hy'; exact (hFChar j y' (Set.mem_iUnion.mpr ⟨a, hy'⟩) a hy'.1 hy'.2).1,
        ((hA.2.2.2.1 j (r a)).differentiableAt ((hA.2.1 j (r a)).1.mem_nhds hOa)).congr_of_eventuallyEq
          (by filter_upwards [hEv] with y' hy'; exact (hFChar j y' (Set.mem_iUnion.mpr ⟨a, hy'⟩) a hy'.1 hy'.2).2)⟩
  have hCmp : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O') h_to := by
    refine ⟨analyticAt_id, rfl, hasFDerivAt_id 0, hVsrcNb,
      by show IsAtlasNbhd (opToCalibratedAffine O').U O'.OY O'.phiY O'.UY _; rw [← hFs]; exact hFc.2.2.2.1,
      hMapF,
      by show IsAtlasMapOn O'.OY O'.phiY O.OY O.phiY O'.UY (fun p => (r p.1, p.2)); rw [← hFs, ← hFf]; exact hFc.2.2.2.2.2.1,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro p q ⟨⟨j, y⟩, hpS, hyV, hFq⟩
      rcases Set.mem_iUnion.mp hyV with ⟨a, hOa, hUa⟩
      exact ⟨(a, O.phiY j (r a) y), dot_h4_ref_same_trans hA' (dot_h4_ref_same_symm hA' hFq) (hFChar j y hyV a hOa hUa),
        hUa, dot_h4_ref_same_trans hA (dot_h4_ref_same_symm hA (show AtlasSame O.OY O.phiY (j, y) (r a, O.phiY j (r a) y) from ⟨hOa, rfl⟩)) (dot_h4_ref_same_symm hA hpS)⟩
    · rintro p q ⟨⟨a, w⟩, hqS, hwU, hIp⟩
      have hrr := dot_h4_ref_same_refl hA (p := (r a, w)) ((hR.1 a).2.1 hwU)
      have hrr2 : O.phiY (r a) (r a) w = w := hrr.2
      have hV : w ∈ h_to.Vsrc (r a) := Set.mem_iUnion.mpr ⟨a, hrr.1, by rw [hrr2]; exact hwU⟩
      exact ⟨(r a, w), dot_h4_ref_same_symm hA hIp, hV,
        dot_h4_ref_same_trans hA' (hFChar (r a) w hV a hrr.1 (by rw [hrr2]; exact hwU)) (by rw [hrr2]; exact dot_h4_ref_same_symm hA' hqS)⟩
    · intro j b
      have hSub : {y | y ∈ h_to.Vsrc j ∧ AtlasInChart O'.OY (h_to.f (j, y)) b} ⊆ O.OY j (r b) :=
        fun _ hy => (hFIn j _ b hy.1 hy.2).1
      exact ⟨(hCO.1.2.1.1.1 j (r b)).mono hSub, (hCO.2.2.2.1.1 j (r b)).mono hSub⟩
    · intro j y b hy hb
      have hIn := hFIn j y b hy hb
      have hNz : O.cY j (r b) y ≠ 0 := by
        intro h0; have h1 := hCO.1.2.1.1.2.2 j (r b) j y hIn.1 (hA.2.2.2.2.1 _ _ hIn.1)
        have hId : O.cY j j y = 1 := hCO.1.2.1.1.2.1 j y ((hA.2.1 _ _).2 hIn.1)
        dsimp only [opToCalibratedAffine] at h1; rw [h0, mul_zero, hId] at h1; exact one_ne_zero h1.symm
      have hOp : IsOpen {y' | y' ∈ O.OY j (r b) ∧ O.phiY j (r b) y' ∈ O'.UY b} :=
        (hA.2.2.2.1 j (r b)).continuousOn.isOpen_inter_preimage (hA.2.1 j (r b)).1 (hA'.1 b)
      have hEv : (fun y' => atlasCoord O'.phiY (h_to.f (j, y')) b) =ᶠ[𝓝 y] (fun y' => O.phiY j (r b) y') := by
        filter_upwards [hOp.mem_nhds ⟨hIn.1, hIn.2.2⟩] with y' hy'
        exact (hFChar j y' (Set.mem_iUnion.mpr ⟨b, hy'⟩) b hy'.1 hy'.2).2
      refine ⟨hNz, fun w => ?_⟩
      change O'.alphaY b (atlasCoord O'.phiY (h_to.f (j, y)) b) (fderiv ℂ (fun y' => atlasCoord O'.phiY (h_to.f (j, y')) b) y w) =
        O.cY j (r b) y * O.alphaY j y w
      rw [hIn.2.1, hEv.fderiv_eq, hR.2.2.2.2.2.2.2.1 b _ hIn.2.2]
      exact hCO.1.2.1.2.2.2.2 j (r b) y hIn.1 w
    · intro i i2 j j2 y y2 hy hy2 hS hIn1 hIn2
      have h1 := hFIn i y j hy hIn1; have h2 := hFIn i2 y2 j2 hy2 hIn2
      have hSj' : AtlasSame O'.OY O'.phiY (j, O.phiY i (r j) y) (j2, O.phiY i2 (r j2) y2) :=
        dot_h4_ref_same_trans hA' (dot_h4_ref_same_symm hA' (hFChar i y hy j h1.1 h1.2.2))
          (dot_h4_ref_same_trans hA' (hMapF.1 (i, y) (i2, y2) hy hy2 hS) (hFChar i2 y2 hy2 j2 h2.1 h2.2.2))
      have hRjj := hR.2.2.2.2.2.2.1 j j2 _ hSj'.1
      have hc1 : O.cY i2 (r j2) y2 * O.cY i i2 y = O.cY i (r j2) y := by
        have := hCO.1.2.1.1.2.2 i i2 (r j2) y hS.1 (by rw [hS.2]; exact h2.1); rwa [hS.2] at this
      have hc2 : O.cY (r j) (r j2) (O.phiY i (r j) y) * O.cY i (r j) y = O.cY i (r j2) y :=
        hCO.1.2.1.1.2.2 i (r j) (r j2) y h1.1 ((hR.2.1 j j2).1 hSj'.1)
      have ha1 : O.u1Shift i (r j2) y = O.u1Shift i2 (r j2) y2 + (O.cY i2 (r j2) y2)⁻¹ * O.u1Shift i i2 y := by
        have := hCO.2.2.2.1.2.2 i i2 (r j2) y hS.1 (by rw [hS.2]; exact h2.1); rwa [hS.2] at this
      have ha2 : O.u1Shift i (r j2) y = O.u1Shift (r j) (r j2) (O.phiY i (r j) y) + (O.cY (r j) (r j2) (O.phiY i (r j) y))⁻¹ * O.u1Shift i (r j) y :=
        hCO.2.2.2.1.2.2 i (r j) (r j2) y h1.1 ((hR.2.1 j j2).1 hSj'.1)
      dsimp only [h_to, opToCalibratedAffine]
      rw [h1.2.1, hRjj.2.1, hRjj.2.2]
      exact ⟨hc1.trans hc2.symm, by linear_combination ha2 - ha1⟩
    · filter_upwards [hR.2.2.2.2.1, hCO.2.2.2.2.1] with x hRx hLx
      refine ⟨fun a z => (a, z), fun b z => (b, z), fun a b z => ⟨?_, fun i j hi hy hInF hj => ?_⟩⟩
      · rcases (hRx a b z).1 with ⟨k, hkIn, hkS⟩
        have hwU : atlasCoord O'.phiY (O'.Q x a b z) k ∈ O'.UY k := (hA'.2.1 k _).2 (hA'.2.2.2.2.1 _ k hkIn)
        have hrr := dot_h4_ref_same_refl hA (p := (r k, atlasCoord O'.phiY (O'.Q x a b z) k)) ((hR.1 k).2.1 hwU)
        have hrr2 : O.phiY (r k) (r k) (atlasCoord O'.phiY (O'.Q x a b z) k) = atlasCoord O'.phiY (O'.Q x a b z) k := hrr.2
        have hVk : atlasCoord O'.phiY (O'.Q x a b z) k ∈ h_to.Vsrc (r k) :=
          Set.mem_iUnion.mpr ⟨k, hrr.1, by rw [hrr2]; exact hwU⟩
        exact ⟨(r k, atlasCoord O'.phiY (O'.Q x a b z) k), dot_h4_ref_same_symm hA hkS, hVk,
          dot_h4_ref_same_trans hA' (hFChar (r k) _ hVk k hrr.1 (by rw [hrr2]; exact hwU))
            (by rw [hrr2]; exact dot_h4_ref_same_symm hA' (dot_h4_ref_in_coord hkIn))⟩
      · have hRj := (hRx a b z).2 j hj
        dsimp only [h_to, opToCalibratedAffine, id_eq]
        rw [hRj.2]
        exact hLx.2.2.2.1 a b z i (r j) hi (dot_h4_ref_same_symm hA hRj.1).1
  exact ⟨h_to, rfl, rfl, rfl, hCmp, hCov⟩

theorem S_j_6e_h4e_canonical_refinement_moving_cover_v1_v1 : T_j_6e_h4e_canonical_refinement_moving_cover_v1 :=
  fun O O' r h_from => dot_h4_ref_builder O O' r h_from

end ProjectiveTwistorEinsteinGerms.Cards

end
