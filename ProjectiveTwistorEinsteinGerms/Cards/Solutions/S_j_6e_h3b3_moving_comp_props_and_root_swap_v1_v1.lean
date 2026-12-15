module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_aff_germ_cancellation_and_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_cover_and_anchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b1_guarded_ref_restr_and_assoc_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b3_moving_comp_props_and_root_swap_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma h3b_cal {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) :
    IsCalibratedAffineObject Λ (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h3b_sky0 {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W1, hW1n, hW1o, hW1cov⟩
  rcases (h3b_cal hO).1.2.2.1 with ⟨W2, hW2n, hW2hol⟩
  rcases hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨W3, hW3n, hW3o, hW3mod, _⟩
  rcases _root_.mem_nhds_iff.mp (Filter.inter_mem hW2n (h3b_cal hO).1.2.2.2) with ⟨W4, hW4s, hW4o, h04⟩
  exact ⟨W1 ∩ W3 ∩ W4, Filter.inter_mem (Filter.inter_mem hW1n hW3n) (hW4o.mem_nhds h04),
    (hW1o.inter hW3o).inter hW4o, fun ab1 ab2 y hy => hW2hol ab1 ab2 y ⟨(hW4s hy.1.2).1, hy.2⟩,
    fun x hx => ⟨(hW4s hx.2).2, hW1cov x hx.1.1, hW3mod x hx.1.2⟩⟩

private lemma h3b_near0 {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι}
    {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) : h4IsOpRefinementNear O O' ref 0 := by
  filter_upwards [hRef.2.2.2.2.1, hRef.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.1] with x h1 h2 h3
  exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩

private lemma h3b_arrow_radius_shrink {ι κ : Type}
    {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    {ρ₁ ρ₂ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hball : ψ (h.base 0) ∈ Metric.ball (0 : Point) ρ₁)
    (hArr : IsCalibratedAffinePhysicalArrow C₁ C₂ ρ₂ E φ ψ h s) :
    IsCalibratedAffinePhysicalArrow C₁ C₂ ρ₁ E φ ψ h s :=
  ⟨hArr.1, hball, hArr.2.2⟩

private lemma h3b_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h3b_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨h.1, by rw [← h.2, h1.2, h2.2]⟩

private lemma h3b_same_in_chart {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt} {k : ι}
    (hS : AtlasSame O φ p q) (hK : AtlasInChart O q k) :
    AtlasInChart O p k ∧ atlasCoord φ p k = atlasCoord φ q k := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 k p.2 hS.1 (by rw [hS.2]; exact hK)
  exact ⟨h.1, by unfold atlasCoord; rw [← h.2, hS.2]⟩

private lemma h3b_atlasMap_hol_at {ι κ : Type}
    {O1 : ι → ι → Set P9Pt} {φ1 : ι → ι → P9Pt → P9Pt}
    {U2 : κ → Set P9Pt} {O2 : κ → κ → Set P9Pt} {φ2 : κ → κ → P9Pt → P9Pt}
    {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hA2 : IsHoloAtlas 5 U2 O2 φ2) (hVo : ∀ i, IsOpen (V i))
    (hMap : IsAtlasMapOn O1 φ1 O2 φ2 V f) {i : ι} {y : P9Pt} {j : κ}
    (hy : y ∈ V i) (hIn : AtlasInChart O2 (f (i, y)) j) :
    (∀ᶠ y' in 𝓝 y, y' ∈ V i ∧ AtlasInChart O2 (f (i, y')) j) ∧
    DifferentiableAt ℂ (fun y' => atlasCoord φ2 (f (i, y')) j) y := by
  rcases hMap.2 (i, y) hy with ⟨j1, hEv1, hDiff1⟩
  have hIn1 : AtlasInChart O2 (f (i, y)) j1 := hEv1.self_of_nhds
  have h10 : atlasCoord φ2 (f (i, y)) j1 ∈ O2 j1 j :=
    (h3b_same_in_chart hA2
      (h3b_same_symm hA2 (⟨hIn1, rfl⟩ : AtlasSame O2 φ2 (f (i, y)) (j1, atlasCoord φ2 (f (i, y)) j1))) hIn).1
  have hEv10 : ∀ᶠ y' in 𝓝 y, atlasCoord φ2 (f (i, y')) j1 ∈ O2 j1 j :=
    hDiff1.continuousAt.preimage_mem_nhds ((hA2.2.1 j1 j).1.mem_nhds h10)
  have hEv : ∀ᶠ y' in 𝓝 y, y' ∈ V i ∧ AtlasInChart O2 (f (i, y')) j ∧
      atlasCoord φ2 (f (i, y')) j = φ2 j1 j (atlasCoord φ2 (f (i, y')) j1) := by
    filter_upwards [(hVo i).mem_nhds hy, hEv1, hEv10] with y' hy' hIn1' h10'
    have hT := hA2.2.2.2.2.2.2.1 (f (i, y')).1 j1 j (f (i, y')).2 hIn1' h10'
    exact ⟨hy', hT.1, hT.2.symm⟩
  refine ⟨hEv.mono fun _ h => ⟨h.1, h.2.1⟩, ?_⟩
  exact (((hA2.2.2.2.1 j1 j).differentiableAt ((hA2.2.1 j1 j).1.mem_nhds h10)).comp y hDiff1).congr_of_eventuallyEq
    (hEv.mono fun _ h => h.2.2)

private lemma h3b_comp_map_unit {Λ : ℂ} {ι₁ ι₂ ι₃ : Type}
    {C₁ : CalibratedAffineTuple ι₁} {C₂ : CalibratedAffineTuple ι₂} {C₃ : CalibratedAffineTuple ι₃}
    {h₁₂ : CalibratedAffineHom ι₁ ι₂} {h₂₃ : CalibratedAffineHom ι₂ ι₃}
    (hC₂ : IsCalibratedAffineObject Λ C₂)
    (hMap₁ : ∀ p q, p.2 ∈ h₁₂.Vsrc p.1 → q.2 ∈ h₁₂.Vsrc q.1 →
      AtlasSame C₁.O C₁.phi p q → AtlasSame C₂.O C₂.phi (h₁₂.f p) (h₁₂.f q))
    (hMap₂ : ∀ p q, p.2 ∈ h₂₃.Vsrc p.1 → q.2 ∈ h₂₃.Vsrc q.1 →
      AtlasSame C₂.O C₂.phi p q → AtlasSame C₃.O C₃.phi (h₂₃.f p) (h₂₃.f q))
    (hU₁ : ∀ i y j, y ∈ h₁₂.Vsrc i → AtlasInChart C₂.O (h₁₂.f (i, y)) j → h₁₂.unit i j y ≠ 0)
    (hU₂ : ∀ j w k, w ∈ h₂₃.Vsrc j → AtlasInChart C₃.O (h₂₃.f (j, w)) k → h₂₃.unit j k w ≠ 0) :
    let hC := h4CompAffHom C₂ h₁₂ h₂₃
    (∀ p q, p.2 ∈ hC.Vsrc p.1 → q.2 ∈ hC.Vsrc q.1 →
      AtlasSame C₁.O C₁.phi p q → AtlasSame C₃.O C₃.phi (hC.f p) (hC.f q)) ∧
    (∀ i y k, y ∈ hC.Vsrc i → AtlasInChart C₃.O (hC.f (i, y)) k → hC.unit i k y ≠ 0) := by
  let hC := h4CompAffHom C₂ h₁₂ h₂₃
  refine ⟨fun p q ⟨hp1, hEp⟩ ⟨hq1, hEq⟩ hS => ?_, fun i y k ⟨hy1, hEy⟩ hIn => ?_⟩
  · have hFp : hC.f p = h₂₃.f (hEp.choose, atlasCoord C₂.phi (h₁₂.f p) hEp.choose) := by
      dsimp only [hC, h4CompAffHom]; rw [dite_eq_left hEp]
    have hFq : hC.f q = h₂₃.f (hEq.choose, atlasCoord C₂.phi (h₁₂.f q) hEq.choose) := by
      dsimp only [hC, h4CompAffHom]; rw [dite_eq_left hEq]
    rw [hFp, hFq]
    exact hMap₂ _ _ hEp.choose_spec.2 hEq.choose_spec.2
      (h3b_same_trans hC₂.1.1 (h3b_same_symm hC₂.1.1 ⟨hEp.choose_spec.1, rfl⟩)
        (h3b_same_trans hC₂.1.1 (hMap₁ p q hp1 hq1 hS) ⟨hEq.choose_spec.1, rfl⟩))
  · have hFiy : hC.f (i, y) = h₂₃.f (hEy.choose, atlasCoord C₂.phi (h₁₂.f (i, y)) hEy.choose) := by
      dsimp only [hC, h4CompAffHom]; rw [dite_eq_left hEy]
    have hU : hC.unit i k y = h₂₃.unit hEy.choose k (atlasCoord C₂.phi (h₁₂.f (i, y)) hEy.choose) *
        h₁₂.unit i hEy.choose y := by
      dsimp only [hC, h4CompAffHom]; rw [dite_eq_left hEy]
    rw [hU]
    exact mul_ne_zero (hU₂ _ _ k hEy.choose_spec.2 (hFiy ▸ hIn)) (hU₁ i y hEy.choose hy1 hEy.choose_spec.1)

/-- Lightweight germ-calculus properties (`IsAtlasNbhd`, `IsAtlasMapOn`, `unit ≠ 0`, cocycle)
for right-composing a moving `IsCalibratedAffinePhysicalArrow` `h : C₁ → C₂` with a fixed-mark
`IsCalibratedAffineComparison` `h_to : C₂ → C₃` covering `C₂.Q (h.base 0)`. -/
private lemma h3b_comp_right_props {Λ : ℂ} {ι₁ ι₂ ι₃ : Type}
    {C₁ : CalibratedAffineTuple ι₁} {C₂ : CalibratedAffineTuple ι₂} {C₃ : CalibratedAffineTuple ι₃}
    {h : CalibratedAffineHom ι₁ ι₂} {h_to : CalibratedAffineHom ι₂ ι₃}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point} {s : FullSpinGroup.Spin}
    (_hC₁ : IsCalibratedAffineObject Λ C₁) (hC₂ : IsCalibratedAffineObject Λ C₂)
    (hC₃ : IsCalibratedAffineObject Λ C₃)
    (hArr : IsCalibratedAffinePhysicalArrow C₁ C₂ ρ E φ ψ h s)
    (hTo : IsCalibratedAffineComparison C₂ C₃ h_to)
    (hCov : ∀ a b z j, AtlasInChart C₂.O (C₂.Q (h.base 0) a b z) j →
      atlasCoord C₂.phi (C₂.Q (h.base 0) a b z) j ∈ h_to.Vsrc j) :
    let hC := h4CompAffHom C₂ h h_to
    IsAtlasNbhd C₁.U C₁.O C₁.phi hC.Vsrc {p | ∃ a b z, p = C₁.Q 0 a b z} ∧
    IsAtlasMapOn C₁.O C₁.phi C₃.O C₃.phi hC.Vsrc hC.f ∧
    (∀ i y k, y ∈ hC.Vsrc i → AtlasInChart C₃.O (hC.f (i, y)) k → hC.unit i k y ≠ 0) ∧
    (∀ i i' k k' y y', y ∈ hC.Vsrc i → y' ∈ hC.Vsrc i' →
      AtlasSame C₁.O C₁.phi (i, y) (i', y') → AtlasInChart C₃.O (hC.f (i, y)) k →
      AtlasInChart C₃.O (hC.f (i', y')) k' →
      hC.unit i' k' y' * C₁.c i i' y = C₃.c k k' (atlasCoord C₃.phi (hC.f (i, y)) k) * hC.unit i k y ∧
      (hC.unit i' k' y')⁻¹ * C₁.a i i' y + hC.shift i' k' y' =
        (C₃.c k k' (atlasCoord C₃.phi (hC.f (i, y)) k))⁻¹ * hC.shift i k y +
          C₃.a k k' (atlasCoord C₃.phi (hC.f (i, y)) k)) := by
  let hC := h4CompAffHom C₂ h h_to
  have hA2 := hC₂.1.1; have hA3 := hC₃.1.1
  have hMU := h3b_comp_map_unit hC₂ hArr.2.2.2.2.2.2.1.1 hTo.2.2.2.2.2.1.1
    (fun i y j hy hIn => (hArr.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1)
    (fun j w k hw hIn => (hTo.2.2.2.2.2.2.2.2.2.2.1 j w k hw hIn).1)
  have hOpen : ∀ i, IsOpen (hC.Vsrc i) := fun i => isOpen_iff_mem_nhds.mpr fun y ⟨hy1, j0, hInJ, hwV⟩ => by
    have hHol := h3b_atlasMap_hol_at hA2 (fun k => (hArr.2.2.2.2.1.1 k).1) hArr.2.2.2.2.2.2.1 hy1 hInJ
    filter_upwards [hHol.1, hHol.2.continuousAt.preimage_mem_nhds ((hTo.2.2.2.1.1 j0).1.mem_nhds hwV)] with y' hy' hw'
    exact ⟨hy'.1, j0, hy'.2, hw'⟩
  have hSub : ∀ i, hC.Vsrc i ⊆ C₁.U i := fun i _ hy => hArr.2.2.2.2.1.1 i |>.2 hy.1
  refine ⟨⟨fun i => ⟨hOpen i, hSub i⟩, ?_⟩, ⟨hMU.1, ?_⟩, hMU.2, ?_⟩
  · rintro p ⟨a, b, z, rfl⟩
    rcases hArr.2.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨r1, r2, hr⟩
    rcases (hr a b z).1 with ⟨p0, hp0S, hp0V, hp0F⟩
    set a' := (r1 a z.1).1; set b' := (r2 b z.2).1; set z' := ((r1 a z.1).2, (r2 b z.2).2)
    have hInSelf : AtlasInChart C₂.O (C₂.Q (h.base 0) a' b' z') (C₂.Q (h.base 0) a' b' z').1 := by
      have hMem := (hArr.2.2.2.2.2.1.2 _ ⟨a', b', z', rfl⟩)
      rcases hMem with ⟨q0, hq0S, _⟩
      exact (h3b_same_trans hA2 hq0S (h3b_same_symm hA2 hq0S)).1
    have hInP := (h3b_same_in_chart hA2 hp0F hInSelf).1
    have hEqP := (h3b_same_in_chart hA2 hp0F hInSelf).2
    exact ⟨p0, hp0S, hp0V, _, hInP, hEqP ▸ hCov a' b' z' _ hInSelf⟩
  · intro p ⟨hp1, hEp⟩
    set j0 := hEp.choose; set w0 := atlasCoord C₂.phi (h.f p) j0
    rcases hTo.2.2.2.2.2.1.2 (j0, w0) hEp.choose_spec.2 with ⟨k0, hInK, hDiffK⟩
    have hHol := h3b_atlasMap_hol_at hA2 (fun k => (hArr.2.2.2.2.1.1 k).1) hArr.2.2.2.2.2.2.1 hp1 hEp.choose_spec.1
    have hEv : ∀ᶠ y in 𝓝 p.2, y ∈ hC.Vsrc p.1 ∧ AtlasInChart C₂.O (h.f (p.1, y)) j0 ∧
        atlasCoord C₂.phi (h.f (p.1, y)) j0 ∈ h_to.Vsrc j0 ∧
        AtlasInChart C₃.O (h_to.f (j0, atlasCoord C₂.phi (h.f (p.1, y)) j0)) k0 := by
      filter_upwards [(hOpen p.1).mem_nhds ⟨hp1, hEp⟩, hHol.1,
        hHol.2.continuousAt.preimage_mem_nhds ((hTo.2.2.2.1.1 j0).1.mem_nhds hEp.choose_spec.2),
        hHol.2.continuousAt.preimage_mem_nhds hInK] with y h1 h2 h3 h4
      exact ⟨h1, h2.2, h3, h4⟩
    have hSameEv : ∀ᶠ y in 𝓝 p.2, AtlasSame C₃.O C₃.phi (hC.f (p.1, y)) (h_to.f (j0, atlasCoord C₂.phi (h.f (p.1, y)) j0)) :=
      hEv.mono fun y ⟨hyC, hInJ, hwV, _⟩ => by
        have hFy : hC.f (p.1, y) = h_to.f (hyC.2.choose, atlasCoord C₂.phi (h.f (p.1, y)) hyC.2.choose) := by
          dsimp only [hC, h4CompAffHom]; rw [dite_eq_left hyC.2]
        rw [hFy]
        exact hTo.2.2.2.2.2.1.1 _ _ hyC.2.choose_spec.2 hwV
          (h3b_same_trans hA2 (h3b_same_symm hA2 ⟨hyC.2.choose_spec.1, rfl⟩) ⟨hInJ, rfl⟩)
    have hCompDiff : DifferentiableAt ℂ (fun y => atlasCoord C₃.phi (h_to.f (j0, atlasCoord C₂.phi (h.f (p.1, y)) j0)) k0) p.2 :=
      DifferentiableAt.comp (g := fun w => atlasCoord C₃.phi (h_to.f (j0, w)) k0)
        (f := fun y => atlasCoord C₂.phi (h.f (p.1, y)) j0) p.2 hDiffK hHol.2
    refine ⟨k0, (hEv.and hSameEv).mono fun y ⟨⟨_, _, _, hK⟩, hS⟩ => (h3b_same_in_chart hA3 hS hK).1,
      hCompDiff.congr_of_eventuallyEq
        ((hEv.and hSameEv).mono fun y ⟨⟨_, _, _, hK⟩, hS⟩ => (h3b_same_in_chart hA3 hS hK).2)⟩
  · intro i i' k k' y y' ⟨hy1, hEy⟩ ⟨hy1', hEy'⟩ hS hInk hInk'
    set j1 := hEy.choose; set w1 := atlasCoord C₂.phi (h.f (i, y)) j1
    set j2 := hEy'.choose; set w2 := atlasCoord C₂.phi (h.f (i', y')) j2
    have hFy : hC.f (i, y) = h_to.f (j1, w1) := by dsimp only [hC, h4CompAffHom]; rw [dite_eq_left hEy]
    have hFy' : hC.f (i', y') = h_to.f (j2, w2) := by dsimp only [hC, h4CompAffHom]; rw [dite_eq_left hEy']
    have hUy : hC.unit i k y = h_to.unit j1 k w1 * h.unit i j1 y := by dsimp only [hC, h4CompAffHom]; rw [dite_eq_left hEy]
    have hUy' : hC.unit i' k' y' = h_to.unit j2 k' w2 * h.unit i' j2 y' := by dsimp only [hC, h4CompAffHom]; rw [dite_eq_left hEy']
    have hSy : hC.shift i k y = (h_to.unit j1 k w1)⁻¹ * h.shift i j1 y + h_to.shift j1 k w1 := by dsimp only [hC, h4CompAffHom]; rw [dite_eq_left hEy]
    have hSy' : hC.shift i' k' y' = (h_to.unit j2 k' w2)⁻¹ * h.shift i' j2 y' + h_to.shift j2 k' w2 := by dsimp only [hC, h4CompAffHom]; rw [dite_eq_left hEy']
    have hCoc1 := hArr.2.2.2.2.2.2.2.2.2.2.2.2.1 i i' j1 j2 y y' hy1 hy1' hS hEy.choose_spec.1 hEy'.choose_spec.1
    have hS12 : AtlasSame C₂.O C₂.phi (j1, w1) (j2, w2) :=
      h3b_same_trans hA2 (h3b_same_symm hA2 ⟨hEy.choose_spec.1, rfl⟩)
        (h3b_same_trans hA2 (hArr.2.2.2.2.2.2.1.1 (i, y) (i', y') hy1 hy1' hS) ⟨hEy'.choose_spec.1, rfl⟩)
    have hCoc2 := hTo.2.2.2.2.2.2.2.2.2.2.2.1 j1 j2 k k' w1 w2 hEy.choose_spec.2 hEy'.choose_spec.2 hS12 (hFy ▸ hInk) (hFy' ▸ hInk')
    rw [hFy, hUy, hUy', hSy, hSy']
    refine ⟨?_, ?_⟩
    · calc (h_to.unit j2 k' w2 * h.unit i' j2 y') * C₁.c i i' y
          = h_to.unit j2 k' w2 * (h.unit i' j2 y' * C₁.c i i' y) := by ring
        _ = (h_to.unit j2 k' w2 * C₂.c j1 j2 w1) * h.unit i j1 y := by rw [hCoc1.1]; ring
        _ = C₃.c k k' (atlasCoord C₃.phi (h_to.f (j1, w1)) k) * (h_to.unit j1 k w1 * h.unit i j1 y) := by rw [hCoc2.1]; ring
    · have hInv : (h_to.unit j2 k' w2 * h.unit i' j2 y')⁻¹ * C₁.a i i' y +
          ((h_to.unit j2 k' w2)⁻¹ * h.shift i' j2 y' + h_to.shift j2 k' w2) =
          (h_to.unit j2 k' w2)⁻¹ * ((h.unit i' j2 y')⁻¹ * C₁.a i i' y + h.shift i' j2 y') + h_to.shift j2 k' w2 := by
        rw [mul_inv]; ring
      rw [hInv, hCoc1.2]
      calc (h_to.unit j2 k' w2)⁻¹ * ((C₂.c j1 j2 w1)⁻¹ * h.shift i j1 y + C₂.a j1 j2 w1) + h_to.shift j2 k' w2
          = ((h_to.unit j2 k' w2 * C₂.c j1 j2 w1)⁻¹) * h.shift i j1 y +
            ((h_to.unit j2 k' w2)⁻¹ * C₂.a j1 j2 w1 + h_to.shift j2 k' w2) := by rw [mul_inv]; ring
        _ = (C₃.c k k' (atlasCoord C₃.phi (h_to.f (j1, w1)) k) * h_to.unit j1 k w1)⁻¹ * h.shift i j1 y +
            ((C₃.c k k' (atlasCoord C₃.phi (h_to.f (j1, w1)) k))⁻¹ * h_to.shift j1 k w1 +
              C₃.a k k' (atlasCoord C₃.phi (h_to.f (j1, w1)) k)) := by rw [hCoc2.1, hCoc2.2]
        _ = (C₃.c k k' (atlasCoord C₃.phi (h_to.f (j1, w1)) k))⁻¹ *
              ((h_to.unit j1 k w1)⁻¹ * h.shift i j1 y + h_to.shift j1 k w1) +
            C₃.a k k' (atlasCoord C₃.phi (h_to.f (j1, w1)) k) := by rw [mul_inv]; ring

/-- Lightweight germ-calculus properties (`IsAtlasNbhd`, `IsAtlasMapOn`, `unit ≠ 0`, cocycle,
and central-sky mapping) for left-composing a fixed-mark `IsCalibratedAffineComparison`
`h₁₂ : C₁ → C₂` (`base = id`) with a moving `IsCalibratedAffinePhysicalArrow` `h₂₃ : C₂ → C₃`. -/
private lemma h3b_comp_left_props {Λ : ℂ} {ι₁ ι₂ ι₃ : Type}
    {C₁ : CalibratedAffineTuple ι₁} {C₂ : CalibratedAffineTuple ι₂} {C₃ : CalibratedAffineTuple ι₃}
    {h₁₂ : CalibratedAffineHom ι₁ ι₂} {h₂₃ : CalibratedAffineHom ι₂ ι₃}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point} {s : FullSpinGroup.Spin}
    (hC₂ : IsCalibratedAffineObject Λ C₂) (hC₃ : IsCalibratedAffineObject Λ C₃)
    (h12 : IsCalibratedAffineComparison C₁ C₂ h₁₂) (h12b : h₁₂.base = id)
    (h23 : IsCalibratedAffinePhysicalArrow C₂ C₃ ρ E φ ψ h₂₃ s) :
    let hL := h4CompAffHom C₂ h₁₂ h₂₃
    IsAtlasNbhd C₁.U C₁.O C₁.phi hL.Vsrc {p | ∃ a b z, p = C₁.Q 0 a b z} ∧
    IsAtlasMapOn C₁.O C₁.phi C₃.O C₃.phi hL.Vsrc hL.f ∧
    (∀ i y k, y ∈ hL.Vsrc i → AtlasInChart C₃.O (hL.f (i, y)) k → hL.unit i k y ≠ 0) ∧
    (∀ i i' k k' y y', y ∈ hL.Vsrc i → y' ∈ hL.Vsrc i' →
      AtlasSame C₁.O C₁.phi (i, y) (i', y') → AtlasInChart C₃.O (hL.f (i, y)) k →
      AtlasInChart C₃.O (hL.f (i', y')) k' →
      hL.unit i' k' y' * C₁.c i i' y = C₃.c k k' (atlasCoord C₃.phi (hL.f (i, y)) k) * hL.unit i k y ∧
      (hL.unit i' k' y')⁻¹ * C₁.a i i' y + hL.shift i' k' y' =
        (C₃.c k k' (atlasCoord C₃.phi (hL.f (i, y)) k))⁻¹ * hL.shift i k y +
          C₃.a k k' (atlasCoord C₃.phi (hL.f (i, y)) k)) ∧
    (∀ a b z, ∃ a' b' z', AtlasMapsTo C₁.O C₁.phi C₃.O C₃.phi hL.Vsrc hL.f
      (C₁.Q 0 a b z) (C₃.Q (hL.base 0) a' b' z')) := by
  let hL := h4CompAffHom C₂ h₁₂ h₂₃
  have hA2 := hC₂.1.1; have hA3 := hC₃.1.1
  have hMU := h3b_comp_map_unit hC₂ h12.2.2.2.2.2.1.1 h23.2.2.2.2.2.2.1.1
    (fun i y j hy hIn => (h12.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1)
    (fun j w k hw hIn => (h23.2.2.2.2.2.2.2.2.2.2.2.1 j w k hw hIn).1)
  have hOpen : ∀ i, IsOpen (hL.Vsrc i) := fun i => isOpen_iff_mem_nhds.mpr fun y ⟨hy1, j0, hInJ, hwV⟩ => by
    have hHol := h3b_atlasMap_hol_at hA2 (fun k => (h12.2.2.2.1.1 k).1) h12.2.2.2.2.2.1 hy1 hInJ
    filter_upwards [hHol.1, hHol.2.continuousAt.preimage_mem_nhds ((h23.2.2.2.2.1.1 j0).1.mem_nhds hwV)] with y' hy' hw'
    exact ⟨hy'.1, j0, hy'.2, hw'⟩
  have hSub : ∀ i, hL.Vsrc i ⊆ C₁.U i := fun i _ hy => (h12.2.2.2.1.1 i).2 hy.1
  have hSkyMap : ∀ a b z, ∃ a' b' z', AtlasMapsTo C₁.O C₁.phi C₃.O C₃.phi hL.Vsrc hL.f
      (C₁.Q 0 a b z) (C₃.Q (hL.base 0) a' b' z') := by
    intro a b z
    rcases h12.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨r1, r2, hr1⟩
    rcases h23.2.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨s1, s2, hr2⟩
    rcases (hr1 a b z).1 with ⟨p0, hp0S, hp0V, hp0F⟩
    rw [h12b, id_eq] at hp0F
    set a1 := (r1 a z.1).1; set b1 := (r2 b z.2).1; set z1 := ((r1 a z.1).2, (r2 b z.2).2)
    rcases (hr2 a1 b1 z1).1 with ⟨q0, hq0S, hq0V, hq0F⟩
    have hS0 := h3b_same_trans hA2 hp0F hq0S
    have hp0L : p0.2 ∈ hL.Vsrc p0.1 := ⟨hp0V, q0.1, hS0.1, by rw [show atlasCoord C₂.phi (h₁₂.f p0) q0.1 = q0.2 from hS0.2]; exact hq0V⟩
    have hFp0 : hL.f p0 = h₂₃.f (hp0L.2.choose, atlasCoord C₂.phi (h₁₂.f p0) hp0L.2.choose) := by
      dsimp only [hL, h4CompAffHom]; rw [dite_eq_left hp0L.2]
    have hFsame : AtlasSame C₃.O C₃.phi (hL.f p0) (C₃.Q (hL.base 0) (s1 a1 z1.1).1 (s2 b1 z1.2).1 ((s1 a1 z1.1).2, (s2 b1 z1.2).2)) := by
      have hb0 : hL.base 0 = h₂₃.base 0 := by change h₂₃.base (h₁₂.base 0) = h₂₃.base 0; rw [h12b, id_eq]
      rw [hFp0, hb0]
      exact h3b_same_trans hA3
        (h23.2.2.2.2.2.2.1.1 _ q0 hp0L.2.choose_spec.2 hq0V (h3b_same_trans hA2 (h3b_same_symm hA2 ⟨hp0L.2.choose_spec.1, rfl⟩) hS0))
        hq0F
    exact ⟨(s1 a1 z1.1).1, (s2 b1 z1.2).1, ((s1 a1 z1.1).2, (s2 b1 z1.2).2), p0, hp0S, hp0L, hFsame⟩
  refine ⟨⟨fun i => ⟨hOpen i, hSub i⟩, fun p ⟨a, b, z, hp⟩ => by
      subst hp; rcases hSkyMap a b z with ⟨_, _, _, p0, h1, h2, _⟩; exact ⟨p0, h1, h2⟩⟩,
    ⟨hMU.1, ?_⟩, hMU.2, ?_, hSkyMap⟩
  · intro p ⟨hp1, hEp⟩
    set j0 := hEp.choose; set w0 := atlasCoord C₂.phi (h₁₂.f p) j0
    rcases h23.2.2.2.2.2.2.1.2 (j0, w0) hEp.choose_spec.2 with ⟨k0, hInK, hDiffK⟩
    have hHol := h3b_atlasMap_hol_at hA2 (fun k => (h12.2.2.2.1.1 k).1) h12.2.2.2.2.2.1 hp1 hEp.choose_spec.1
    have hEv : ∀ᶠ y in 𝓝 p.2, y ∈ hL.Vsrc p.1 ∧ AtlasInChart C₂.O (h₁₂.f (p.1, y)) j0 ∧
        atlasCoord C₂.phi (h₁₂.f (p.1, y)) j0 ∈ h₂₃.Vsrc j0 ∧
        AtlasInChart C₃.O (h₂₃.f (j0, atlasCoord C₂.phi (h₁₂.f (p.1, y)) j0)) k0 := by
      filter_upwards [(hOpen p.1).mem_nhds ⟨hp1, hEp⟩, hHol.1,
        hHol.2.continuousAt.preimage_mem_nhds ((h23.2.2.2.2.1.1 j0).1.mem_nhds hEp.choose_spec.2),
        hHol.2.continuousAt.preimage_mem_nhds hInK] with y h1 h2 h3 h4
      exact ⟨h1, h2.2, h3, h4⟩
    have hSameEv : ∀ᶠ y in 𝓝 p.2, AtlasSame C₃.O C₃.phi (hL.f (p.1, y)) (h₂₃.f (j0, atlasCoord C₂.phi (h₁₂.f (p.1, y)) j0)) :=
      hEv.mono fun y ⟨hyL, hInJ, hwV, _⟩ => by
        have hFy : hL.f (p.1, y) = h₂₃.f (hyL.2.choose, atlasCoord C₂.phi (h₁₂.f (p.1, y)) hyL.2.choose) := by
          dsimp only [hL, h4CompAffHom]; rw [dite_eq_left hyL.2]
        rw [hFy]
        exact h23.2.2.2.2.2.2.1.1 _ _ hyL.2.choose_spec.2 hwV
          (h3b_same_trans hA2 (h3b_same_symm hA2 ⟨hyL.2.choose_spec.1, rfl⟩) ⟨hInJ, rfl⟩)
    have hCompDiff : DifferentiableAt ℂ (fun y => atlasCoord C₃.phi (h₂₃.f (j0, atlasCoord C₂.phi (h₁₂.f (p.1, y)) j0)) k0) p.2 :=
      DifferentiableAt.comp (g := fun w => atlasCoord C₃.phi (h₂₃.f (j0, w)) k0)
        (f := fun y => atlasCoord C₂.phi (h₁₂.f (p.1, y)) j0) p.2 hDiffK hHol.2
    refine ⟨k0, (hEv.and hSameEv).mono fun y ⟨⟨_, _, _, hK⟩, hS⟩ => (h3b_same_in_chart hA3 hS hK).1,
      hCompDiff.congr_of_eventuallyEq
        ((hEv.and hSameEv).mono fun y ⟨⟨_, _, _, hK⟩, hS⟩ => (h3b_same_in_chart hA3 hS hK).2)⟩
  · intro i i' k k' y y' ⟨hy1, hEy⟩ ⟨hy1', hEy'⟩ hS hInk hInk'
    set j1 := hEy.choose; set w1 := atlasCoord C₂.phi (h₁₂.f (i, y)) j1
    set j2 := hEy'.choose; set w2 := atlasCoord C₂.phi (h₁₂.f (i', y')) j2
    have hFy : hL.f (i, y) = h₂₃.f (j1, w1) := by dsimp only [hL, h4CompAffHom]; rw [dite_eq_left hEy]
    have hFy' : hL.f (i', y') = h₂₃.f (j2, w2) := by dsimp only [hL, h4CompAffHom]; rw [dite_eq_left hEy']
    have hUy : hL.unit i k y = h₂₃.unit j1 k w1 * h₁₂.unit i j1 y := by dsimp only [hL, h4CompAffHom]; rw [dite_eq_left hEy]
    have hUy' : hL.unit i' k' y' = h₂₃.unit j2 k' w2 * h₁₂.unit i' j2 y' := by dsimp only [hL, h4CompAffHom]; rw [dite_eq_left hEy']
    have hSy : hL.shift i k y = (h₂₃.unit j1 k w1)⁻¹ * h₁₂.shift i j1 y + h₂₃.shift j1 k w1 := by dsimp only [hL, h4CompAffHom]; rw [dite_eq_left hEy]
    have hSy' : hL.shift i' k' y' = (h₂₃.unit j2 k' w2)⁻¹ * h₁₂.shift i' j2 y' + h₂₃.shift j2 k' w2 := by dsimp only [hL, h4CompAffHom]; rw [dite_eq_left hEy']
    have hCoc1 := h12.2.2.2.2.2.2.2.2.2.2.2.1 i i' j1 j2 y y' hy1 hy1' hS hEy.choose_spec.1 hEy'.choose_spec.1
    have hS12 : AtlasSame C₂.O C₂.phi (j1, w1) (j2, w2) :=
      h3b_same_trans hA2 (h3b_same_symm hA2 ⟨hEy.choose_spec.1, rfl⟩)
        (h3b_same_trans hA2 (h12.2.2.2.2.2.1.1 (i, y) (i', y') hy1 hy1' hS) ⟨hEy'.choose_spec.1, rfl⟩)
    have hCoc2 := h23.2.2.2.2.2.2.2.2.2.2.2.2.1 j1 j2 k k' w1 w2 hEy.choose_spec.2 hEy'.choose_spec.2 hS12 (hFy ▸ hInk) (hFy' ▸ hInk')
    rw [hFy, hUy, hUy', hSy, hSy']
    refine ⟨?_, ?_⟩
    · calc (h₂₃.unit j2 k' w2 * h₁₂.unit i' j2 y') * C₁.c i i' y
          = h₂₃.unit j2 k' w2 * (h₁₂.unit i' j2 y' * C₁.c i i' y) := by ring
        _ = (h₂₃.unit j2 k' w2 * C₂.c j1 j2 w1) * h₁₂.unit i j1 y := by rw [hCoc1.1]; ring
        _ = C₃.c k k' (atlasCoord C₃.phi (h₂₃.f (j1, w1)) k) * (h₂₃.unit j1 k w1 * h₁₂.unit i j1 y) := by rw [hCoc2.1]; ring
    · have hInv : (h₂₃.unit j2 k' w2 * h₁₂.unit i' j2 y')⁻¹ * C₁.a i i' y +
          ((h₂₃.unit j2 k' w2)⁻¹ * h₁₂.shift i' j2 y' + h₂₃.shift j2 k' w2) =
          (h₂₃.unit j2 k' w2)⁻¹ * ((h₁₂.unit i' j2 y')⁻¹ * C₁.a i i' y + h₁₂.shift i' j2 y') + h₂₃.shift j2 k' w2 := by
        rw [mul_inv]; ring
      rw [hInv, hCoc1.2]
      calc (h₂₃.unit j2 k' w2)⁻¹ * ((C₂.c j1 j2 w1)⁻¹ * h₁₂.shift i j1 y + C₂.a j1 j2 w1) + h₂₃.shift j2 k' w2
          = ((h₂₃.unit j2 k' w2 * C₂.c j1 j2 w1)⁻¹) * h₁₂.shift i j1 y +
            ((h₂₃.unit j2 k' w2)⁻¹ * C₂.a j1 j2 w1 + h₂₃.shift j2 k' w2) := by rw [mul_inv]; ring
        _ = (C₃.c k k' (atlasCoord C₃.phi (h₂₃.f (j1, w1)) k) * h₂₃.unit j1 k w1)⁻¹ * h₁₂.shift i j1 y +
            ((C₃.c k k' (atlasCoord C₃.phi (h₂₃.f (j1, w1)) k))⁻¹ * h₂₃.shift j1 k w1 +
              C₃.a k k' (atlasCoord C₃.phi (h₂₃.f (j1, w1)) k)) := by rw [hCoc2.1, hCoc2.2]
        _ = (C₃.c k k' (atlasCoord C₃.phi (h₂₃.f (j1, w1)) k))⁻¹ *
              ((h₂₃.unit j1 k w1)⁻¹ * h₁₂.shift i j1 y + h₂₃.shift j1 k w1) +
            C₃.a k k' (atlasCoord C₃.phi (h₂₃.f (j1, w1)) k) := by rw [mul_inv]; ring

private lemma h3b_germ_right
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    {Λ : ℂ} {ι₁ ι₂ ι₃ : Type}
    {C₁ : CalibratedAffineTuple ι₁} {C₂ : CalibratedAffineTuple ι₂} {C₃ : CalibratedAffineTuple ι₃}
    {h₁₂ h₁₂' : CalibratedAffineHom ι₁ ι₂} {h₂₃ : CalibratedAffineHom ι₂ ι₃}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point} {s : FullSpinGroup.Spin}
    (hC₁ : IsCalibratedAffineObject Λ C₁) (hC₂ : IsCalibratedAffineObject Λ C₂)
    (hC₃ : IsCalibratedAffineObject Λ C₃)
    (hArr₁ : IsCalibratedAffinePhysicalArrow C₁ C₂ ρ E φ ψ h₁₂ s)
    (hArr₁' : IsCalibratedAffinePhysicalArrow C₁ C₂ ρ E φ ψ h₁₂' s)
    (hh₂₃ : IsCalibratedAffineComparison C₂ C₃ h₂₃) (hb₂₃ : h₂₃.base = id)
    (hCov : ∀ a b z j, AtlasInChart C₂.O (C₂.Q (h₁₂.base 0) a b z) j →
      atlasCoord C₂.phi (C₂.Q (h₁₂.base 0) a b z) j ∈ h₂₃.Vsrc j)
    (hEq : CalibratedAffineComparisonGermEq C₁ C₂ h₁₂ h₁₂') :
    CalibratedAffineComparisonGermEq C₁ C₃ (h4CompAffHom C₂ h₁₂ h₂₃) (h4CompAffHom C₂ h₁₂' h₂₃) :=
  hAffGerm.2.2.2.1.2.2.2.1 hC₁ hC₂ hC₃ hb₂₃
    hArr₁.2.2.2.2.1 hArr₁'.2.2.2.2.1 hArr₁.2.2.2.2.2.2.1 hArr₁'.2.2.2.2.2.2.1
    hh₂₃.2.2.2.2.2.1 hh₂₃.2.2.2.1.1
    (fun a b z => let ⟨r1, r2, hr⟩ := hArr₁.2.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds
      ⟨(r1 a z.1).1, (r2 b z.2).1, ((r1 a z.1).2, (r2 b z.2).2), (hr a b z).1⟩)
    hCov
    (fun i y j hy hIn => (hArr₁.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1)
    (fun i y j hy hIn => (hArr₁'.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1)
    (fun j w k hw hIn => (hh₂₃.2.2.2.2.2.2.2.2.2.2.1 j w k hw hIn).1)
    hArr₁.2.2.2.2.2.2.2.2.2.2.2.2.1 hArr₁'.2.2.2.2.2.2.2.2.2.2.2.2.1
    hh₂₃.2.2.2.2.2.2.2.2.2.2.2.1 hEq


private lemma h3b_cone_open {V : Set H3ModQ} (hV : IsOpen V) : IsOpen (h1SymbolCone V) :=
  (hV.preimage (continuous_pi fun k => by fin_cases k <;> [exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst])).inter
    (isOpen_ne.preimage continuous_snd)

private lemma h3b_p1 (σ τ : P1P1Chart) (q : ℂ × ℂ) (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) :=
  ⟨by by_cases he : σ.1 = τ.1; · exact Or.inl ⟨he, by simp [p1p1Coord, p1FactorCoord, he]⟩
      · exact Or.inr ⟨he, h1 he, by simp [p1p1Coord, p1FactorCoord, he]⟩,
   by by_cases he : σ.2 = τ.2; · exact Or.inl ⟨he, by simp [p1p1Coord, p1FactorCoord, he]⟩
      · exact Or.inr ⟨he, h2 he, by simp [p1p1Coord, p1FactorCoord, he]⟩⟩

private lemma h3b_cinv (σ τ : P1P1Chart) (q : ℂ × ℂ) : p1p1Coord τ σ (p1p1Coord σ τ q) = q :=
  Prod.ext (by by_cases he : σ.1 = τ.1 <;> simp [p1p1Coord, p1FactorCoord, he, Ne.symm, inv_inv])
    (by by_cases he : σ.2 = τ.2 <;> simp [p1p1Coord, p1FactorCoord, he, Ne.symm, inv_inv])

private lemma h3b_cne (σ τ : P1P1Chart) (q : ℂ × ℂ) (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    (τ.1 ≠ σ.1 → (p1p1Coord σ τ q).1 ≠ 0) ∧ (τ.2 ≠ σ.2 → (p1p1Coord σ τ q).2 ≠ 0) :=
  ⟨fun h => by simp [p1p1Coord, p1FactorCoord, Ne.symm h, inv_ne_zero (h1 (Ne.symm h))],
   fun h => by simp [p1p1Coord, p1FactorCoord, Ne.symm h, inv_ne_zero (h2 (Ne.symm h))]⟩

private lemma h3b_phc (y : Fin 5 → ℂ) (t : ℂ) (ht : t ≠ 0) : f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext k; fin_cases k <;> simp [f1PhaseToContact, f1ContactToPhase, ht]

private lemma h3b_phs (y : Fin 5 → ℂ) (s t : ℂ) :
    f1ContactToPhase y (s * t) = ((f1ContactToPhase y t).1, s • (f1ContactToPhase y t).2) :=
  Prod.ext rfl (by ext k; fin_cases k <;> simp [f1ContactToPhase, mul_assoc])

private lemma h3b_ov_flip {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) (i j : ι) (pt : (ℂ × ℂ) × ℂ) (hpt : pt ∈ opModDomOv O 0 i j) :
    (p1p1Coord (O.modPatch i) (O.modPatch j) pt.1, pt.2) ∈ opModDomOv O 0 j i := by
  have hA := (h3b_cal hO).1.1; have hCon := (h3b_cal hO).1.2.1
  rcases h3b_sky0 hO with ⟨WO, hWOn, _, _, hWOat⟩
  obtain ⟨hSkyO, _, hModO⟩ := hWOat 0 (mem_of_mem_nhds hWOn)
  let σ := O.modPatch i; let τ := O.modPatch j
  have htne : pt.2 ≠ 0 := ((hModO.1 i).2 pt hpt.1).1
  have hS := hSkyO.1 σ.1 σ.2 pt.1 τ.1 τ.2 (p1p1Coord σ τ pt.1) (h3b_p1 σ τ pt.1 hpt.2.1 hpt.2.2.1)
  have hSi := h3b_same_trans hA (h3b_same_symm hA hS)
    (⟨hpt.2.2.2.1, rfl⟩ : AtlasSame O.OY O.phiY (O.Q 0 σ.1 σ.2 pt.1) (i, atlasCoord O.phiY (O.Q 0 σ.1 σ.2 pt.1) i))
  have hSj := h3b_same_trans hA (h3b_same_symm hA hS)
    (⟨hpt.2.2.2.2.1, rfl⟩ : AtlasSame O.OY O.phiY (O.Q 0 σ.1 σ.2 pt.1) (j, atlasCoord O.phiY (O.Q 0 σ.1 σ.2 pt.1) j))
  have hy : atlasCoord O.phiY (O.Q 0 σ.1 σ.2 pt.1) i ∈ O.OY i j := by
    simpa [h3b_phc _ pt.2 htne] using (hO.2.2.2.2.2.1 i j).1 hpt.2.2.2.2.2.1
  have hphi := (hA.2.2.2.2.2.2.1 _ i j _ hpt.2.2.2.1 hy).2.trans hSj.2.symm
  have hmap := (hO.2.2.2.2.2.1 i j).2 hpt.2.2.2.2.2.1
  have hsymp : f1ContactSymplect (O.phiY i j) (O.cY i j) (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 σ.1 σ.2 pt.1) i) pt.2) =
      f1ContactToPhase (O.phiY i j (atlasCoord O.phiY (O.Q 0 σ.1 σ.2 pt.1) i))
        ((O.cY i j (atlasCoord O.phiY (O.Q 0 σ.1 σ.2 pt.1) i))⁻¹ * pt.2) := by
    rw [f1ContactSymplect, h3b_phc _ pt.2 htne]; rfl
  rw [hsymp] at hmap
  have hcne : O.cY i j (atlasCoord O.phiY (O.Q 0 σ.1 σ.2 pt.1) i) ≠ 0 :=
    right_ne_zero_of_mul_eq_one ((hCon.1.2.2 i j i _ hy (hA.2.2.2.2.1 i j hy)).trans (hCon.1.2.1 i _ ((hA.2.1 i j).2 hy)))
  have hOji := (hO.1.2.1 j i).2.1 _ hmap _ hcne
  have hphi' : O.phiY i j (atlasCoord O.phiY (O.Q 0 σ.1 σ.2 pt.1) i) =
      atlasCoord O.phiY (O.Q 0 τ.1 τ.2 (p1p1Coord σ τ pt.1)) j := hphi
  rw [← h3b_phs, mul_inv_cancel_left₀ hcne, hphi'] at hOji
  exact ⟨hpt.2.2.2.2.2.2, (h3b_cne σ τ pt.1 hpt.2.1 hpt.2.2.1).1, (h3b_cne σ τ pt.1 hpt.2.1 hpt.2.2.1).2,
    hSj.1, hSi.1, hOji, by show (p1p1Coord τ σ (p1p1Coord σ τ pt.1), pt.2) ∈ O.modDom 0 i; rw [h3b_cinv]; exact hpt.1⟩

private lemma h3b_ov_open {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) (i j : ι) : IsOpen (opModDomOv O 0 i j) := by
  have hA := (h3b_cal hO).1.1
  rcases h3b_sky0 hO with ⟨WO, hWOn, _, hQholO, hWOat⟩
  have h0WO : (0 : MPt) ∈ WO := mem_of_mem_nhds hWOn
  have hModO := (hWOat 0 h0WO).2.2
  rw [isOpen_iff_mem_nhds]; intro pt hpt
  let σ := O.modPatch i; let τ := O.modPatch j
  rcases hQholO σ.1 σ.2 (0, pt.1) ⟨h0WO, trivial⟩ with ⟨k, hkEv, hkD⟩
  have hki := h3b_same_trans hA
    (h3b_same_symm hA (⟨hkEv.self_of_nhds, rfl⟩ : AtlasSame O.OY O.phiY (O.Q 0 σ.1 σ.2 pt.1) (k, atlasCoord O.phiY (O.Q 0 σ.1 σ.2 pt.1) k)))
    (⟨hpt.2.2.2.1, rfl⟩ : AtlasSame O.OY O.phiY (O.Q 0 σ.1 σ.2 pt.1) (i, atlasCoord O.phiY (O.Q 0 σ.1 σ.2 pt.1) i))
  have hCk : ContinuousAt (fun q : ℂ × ℂ => atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q) k) pt.1 :=
    hkD.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have hEvK : ∀ᶠ q in 𝓝 pt.1, AtlasInChart O.OY (O.Q 0 σ.1 σ.2 q) k :=
    (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun q : ℂ × ℂ => ((0 : MPt), q)) pt.1).eventually hkEv
  have hEvKI : ∀ᶠ q in 𝓝 pt.1, atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q) k ∈ O.OY k i :=
    hCk.eventually ((hA.2.1 k i).1.mem_nhds hki.1)
  have hEqI : (fun q => atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q) i) =ᶠ[𝓝 pt.1]
      (fun q => O.phiY k i (atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q) k)) := by
    filter_upwards [hEvK, hEvKI] with q h1 h2; exact (hA.2.2.2.2.2.2.1 _ k i _ h1 h2).2.symm
  have hki1 : atlasCoord O.phiY (O.Q 0 σ.1 σ.2 pt.1) k ∈ O.OY k i := hki.1
  have hCi : ContinuousAt (fun q : ℂ × ℂ => atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q) i) pt.1 :=
    (ContinuousAt.comp (g := O.phiY k i) (f := fun q : ℂ × ℂ => atlasCoord O.phiY (O.Q 0 σ.1 σ.2 q) k)
      ((hA.2.2.2.1 k i).differentiableAt ((hA.2.1 k i).1.mem_nhds hki1)).continuousAt hCk).congr hEqI.symm
  have hC2p : Continuous (fun yt : P9Pt × ℂ => f1ContactToPhase yt.1 yt.2) :=
    (continuous_pi fun r => by
      fin_cases r
      · exact (continuous_apply (0 : Fin 5)).comp continuous_fst
      · exact (continuous_apply (1 : Fin 5)).comp continuous_fst
      · exact (continuous_apply (4 : Fin 5)).comp continuous_fst).prodMk
    (continuous_pi fun r => by
      fin_cases r
      · exact continuous_snd
      · exact continuous_snd.mul ((continuous_apply (2 : Fin 5)).comp continuous_fst)
      · exact continuous_snd.mul ((continuous_apply (3 : Fin 5)).comp continuous_fst))
  have hCp1 : ContinuousAt (fun p : (ℂ × ℂ) × ℂ => (p1p1Coord σ τ p.1, p.2)) pt := by
    have h1 : ContinuousAt (fun q : ℂ × ℂ => p1FactorCoord σ.1 τ.1 q.1) pt.1 := by
      by_cases he : σ.1 = τ.1; · simpa [p1FactorCoord, he] using continuousAt_fst
      · simp only [p1FactorCoord, he, ↓reduceIte]; exact (continuousAt_inv₀ (hpt.2.1 he)).comp continuousAt_fst
    have h2 : ContinuousAt (fun q : ℂ × ℂ => p1FactorCoord σ.2 τ.2 q.2) pt.1 := by
      by_cases he : σ.2 = τ.2; · simpa [p1FactorCoord, he] using continuousAt_snd
      · simp only [p1FactorCoord, he, ↓reduceIte]; exact (continuousAt_inv₀ (hpt.2.2.1 he)).comp continuousAt_snd
    exact ((h1.prodMk h2).comp continuousAt_fst).prodMk continuousAt_snd
  have hij := (h3b_same_trans hA
    (h3b_same_symm hA (⟨hpt.2.2.2.1, rfl⟩ : AtlasSame O.OY O.phiY (O.Q 0 σ.1 σ.2 pt.1) (i, atlasCoord O.phiY (O.Q 0 σ.1 σ.2 pt.1) i)))
    (⟨hpt.2.2.2.2.1, rfl⟩ : AtlasSame O.OY O.phiY (O.Q 0 σ.1 σ.2 pt.1) (j, atlasCoord O.phiY (O.Q 0 σ.1 σ.2 pt.1) j))).1
  have hNe1 : ∀ᶠ p : (ℂ × ℂ) × ℂ in 𝓝 pt, σ.1 ≠ τ.1 → p.1.1 ≠ 0 := by
    by_cases h : σ.1 ≠ τ.1
    · filter_upwards [(isOpen_ne.preimage (continuous_fst.comp continuous_fst)).mem_nhds (hpt.2.1 h)] with p hp _; exact hp
    · exact Filter.Eventually.of_forall fun _ h' => absurd h' h
  have hNe2 : ∀ᶠ p : (ℂ × ℂ) × ℂ in 𝓝 pt, σ.2 ≠ τ.2 → p.1.2 ≠ 0 := by
    by_cases h : σ.2 ≠ τ.2
    · filter_upwards [(isOpen_ne.preimage (continuous_snd.comp continuous_fst)).mem_nhds (hpt.2.2.1 h)] with p hp _; exact hp
    · exact Filter.Eventually.of_forall fun _ h' => absurd h' h
  filter_upwards [(hModO.1 i).1.mem_nhds hpt.1, hNe1, hNe2,
    (hCi.comp continuousAt_fst).eventually ((hA.2.1 i j).1.mem_nhds hij),
    (hC2p.continuousAt.comp ((hCi.comp continuousAt_fst).prodMk continuousAt_snd)).eventually ((hO.1.2.1 i j).1.mem_nhds hpt.2.2.2.2.2.1),
    hCp1.eventually ((hModO.1 j).1.mem_nhds hpt.2.2.2.2.2.2)] with p hp1 hp2 hp3 hp4 hp5 hp6
  have hinI : AtlasInChart O.OY (O.Q 0 σ.1 σ.2 p.1) i := ((hModO.2.1 i p.1 p.2).mp hp1).2
  exact ⟨hp1, hp2, hp3, hinI, (hA.2.2.2.2.2.2.1 _ i j _ hinI hp4).1, hp5, hp6⟩

private lemma h3b_scale_ov {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) (i j : ι) (p : (ℂ × ℂ) × ℂ)
    (hp : p ∈ opModDomOv O 0 i j) (c : ℂ) (hc : c ≠ 0) :
    (p.1, c * p.2) ∈ opModDomOv O 0 i j := by
  have hModO := ((h3b_sky0 hO).choose_spec.2.2.2 0 (mem_of_mem_nhds (h3b_sky0 hO).choose_spec.1)).2.2
  exact ⟨((hModO.1 i).2 p hp.1).2 c hc, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
    by rw [h3b_phs]; exact (hO.1.2.1 i j).2.1 _ hp.2.2.2.2.2.1 c hc,
    ((hModO.1 j).2 _ hp.2.2.2.2.2.2).2 c hc⟩

private lemma h3b_dom_sub {Λ : ℂ} {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) (hRef : IsOpFiniteRefinementV2 O O' ref)
    (i j : κ) (pt : (ℂ × ℂ) × ℂ) (hpt : pt ∈ opModDomOv O' 0 i j) :
    pt ∈ opModDomOv O 0 (ref i) (ref j) := by
  have hA := (h3b_cal hO).1.1
  have hNear0 := (h3b_near0 hRef).self_of_nhds
  have hmi := (hRef.1 i).1; have hmj := (hRef.1 j).1
  have hSi := (hNear0.1 (O'.modPatch i).1 (O'.modPatch i).2 pt.1).2 i hpt.2.2.2.1 |>.1
  have hSj := (hNear0.1 (O'.modPatch i).1 (O'.modPatch i).2 pt.1).2 j hpt.2.2.2.2.1 |>.1
  refine ⟨hNear0.2.2.1 i hpt.1, by rw [← hmi, ← hmj]; exact hpt.2.1, by rw [← hmi, ← hmj]; exact hpt.2.2.1,
    by rw [← hmi]; exact (h3b_same_symm hA hSi).1, by rw [← hmi]; exact (h3b_same_symm hA hSj).1, ?_,
    by rw [← hmi, ← hmj]; exact hNear0.2.2.1 j hpt.2.2.2.2.2.2⟩
  have hEqCoord : atlasCoord O.phiY (O.Q 0 (O'.modPatch i).1 (O'.modPatch i).2 pt.1) (ref i) =
      atlasCoord O'.phiY (O'.Q 0 (O'.modPatch i).1 (O'.modPatch i).2 pt.1) i := (h3b_same_symm hA hSi).2
  rw [← hmi, hEqCoord]; exact (hRef.2.1 i j).2 hpt.2.2.2.2.2.1

/-- Shared core for swapping the source root atlas `Cs1 ↦ Cs2` on an `IsRootedOpPhysicalComparisonV1`
whenever `Cs2.flat 0 = Cs1.flat 0` and the angular reads coincide at matching indices. -/
private lemma h3b_swap_src_root_core
    (hGluing : T_h_4c2c_fixed_slice_designated_root_gluing_v1)
    (hh3b1 : T_j_6e_h3b1_guarded_ref_restr_and_assoc_v1)
    {Λ : ℂ} {α₁ β₂ : Type} [Fintype α₁] [Fintype β₂] {m n k2 : ℕ}
    {O₁' : IndependentOperatorTuple (Fin m)} {O₂' : IndependentOperatorTuple (Fin n)}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {c : OpPhysicalComparison (Fin m) (Fin n)}
    (Cs1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O₁') (fun _ => (0 : MPt))
      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁'.modDom 0 a))
    (Cs2 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k2) (fun _ => O₁') (fun _ => (0 : MPt))
      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁'.modDom 0 a))
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β₂) (fun _ => O₂') (fun _ => c.affHom.base 0)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O₂'.modDom (c.affHom.base 0) b))
    (hO₁' : IsIndependentOperatorObjectV2 Λ O₁') (hO₂' : IsIndependentOperatorObjectV2 Λ O₂')
    (hSky2' : h4HasLocalSkyModuleDataV1 O₂' (c.affHom.base 0))
    (hStd2 : h4RootSliceStandardAtV1 Cs2) (hStdT : h4RootSliceStandardAtV1 Ct)
    (hFl2 : Cs2.flat 0 ((false, false), false) f1CalibratedConePt = O₁'.coneFrame 0)
    (hFlT : Ct.flat (c.affHom.base 0) ((false, false), false) f1CalibratedConePt = O₂'.coneFrame (c.affHom.base 0))
    (hFlatEq : Cs2.flat 0 = Cs1.flat 0)
    (hReadEq : ∀ (s1 : α₁) (s2 : Fin k2) (hs1X : (0 : MPt) ∈ Cs1.X s1) (hs2X : (0 : MPt) ∈ Cs2.X s2)
      (hIdx : Cs2.index s2 = Cs1.index s1)
      (Vs' : Set H3ModQ) (Us : Set F1PhasePt) (ps : (ℂ × ℂ) × ℂ)
      (hLs' : OpModDomLiftsInto O₁' 0 (Cs2.index s2) Us (h1SymbolCone Vs'))
      (hps' : ps ∈ h1SymbolCone Vs') (hp1 : ps ∈ h1SymbolCone (Cs1.V s1)) (hp2 : ps ∈ h1SymbolCone (Cs2.V s2))
      (_hSub1 : Vs' ⊆ Cs1.V s1) (v : OpModSec) (hv' : opModIsAnalytic 0 (h1SymbolCone Vs') v),
      h1GermAngularReadV1 (Cs2.line s2) 0 hs2X ps hp2 (Quot.mk _ ⟨Us, _, hLs', hps', ⟨v, hv'⟩⟩) =
      h1GermAngularReadV1 (Cs1.line s1) 0 hs1X ps hp1 (Quot.mk _ (hIdx ▸ (⟨Us, _, hLs', hps', ⟨v, hv'⟩⟩ : H1RootGermRepV1 O₁' 0 (Cs2.index s2) ps))))
    (hc : IsRootedOpPhysicalComparisonV1 O₁' O₂' ρ E φ ψ c Cs1 Ct) :
    IsRootedOpPhysicalComparisonV1 O₁' O₂' ρ E φ ψ c Cs2 Ct := by
  have hMod1 := ((h3b_sky0 hO₁').choose_spec.2.2.2 0 (mem_of_mem_nhds (h3b_sky0 hO₁').choose_spec.1)).2.2
  have hMod2 := (hSky2'.choose_spec.2.2.2 (c.affHom.base 0) (mem_of_mem_nhds hSky2'.choose_spec.1)).2.2
  have hCovS : h4c2c_chartsCoverSky O₁' 0 id c.affHom.Vsrc := fun a b z => by
    rcases hMod1.2.2.2.1 a b z with ⟨i, h1, h2, hIn⟩
    exact ⟨i, h1, h2, hIn, hc.2.2.1 (O₁'.modPatch i).1 (O₁'.modPatch i).2 (p1p1Coord (a, b) (O₁'.modPatch i) z) i hIn⟩
  have hCovT : h4c2c_chartsCoverSky O₂' (c.affHom.base 0) id c.affHom.Vtgt := fun a b z => by
    rcases hMod2.2.2.2.1 a b z with ⟨j, h1, h2, hIn⟩
    exact ⟨j, h1, h2, hIn, (hc.2.2.2.1 (O₂'.modPatch j).1 (O₂'.modPatch j).2 (p1p1Coord (a, b) (O₂'.modPatch j) z) j hIn).1⟩
  rcases hGluing O₁' O₂' c.affHom c.spin c.kOp hO₁' hO₂' hc.1 hc.2.2.2.2.1 hc.1.1.continuousAt
      hc.1.2.2.2.2.2.2.2.2.2.2.2.2.2 (h3b_sky0 hO₁') hSky2' hCovS hCovT c.TOp hc.2.2.2.2.2.1
      Cs2 Ct hStd2 hStdT (fun _ _ _ h => h.1.1) (fun _ _ _ h => h.1.1) hFl2 hFlT with
    ⟨cover, _, _, hCovG, _, _⟩
  have hSlitAll := hh3b1.2.2.2.2 Cs1 Ct hO₁' hO₂' hSky2' hc
  refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1,
    cover, hCovG, fun R2 _ => ?_⟩
  have hR2spec := R2.P.spec
  have hOpenAngle : ContinuousOn R2.P.angle R2.P.target :=
    hR2spec.2.2.2.2.2.1.continuousOn
  have hOpenAngleInv : ContinuousOn R2.P.angleInv R2.P.source :=
    hR2spec.2.2.2.2.2.2.1.continuousOn
  refine ⟨fun q hq => ?_, fun q hq Vs Vt hVsO hVs hVtO hVt hMap _ Us Ut Ls Lt Is It zs zt hzs hzt hps hpt hs ht v => ?_⟩
  · have hP1 := hR2spec.2.2.2.2.2.2.2.1 q (R2.in_parent hq)
    have hAqEq : ![R2.P.angle q 0, R2.P.angle q 1] = R2.P.angle q := by ext k; fin_cases k <;> rfl
    have hDom : ((R2.P.angle q 0, R2.P.angle q 1), (1 : ℂ)) ∈ O₁'.modDom 0 R2.P.i :=
      (hR2spec.2.2.2.1 ⟨by simpa [h1SymbolCone, hAqEq] using hP1.1, one_ne_zero⟩).1.1
    rcases Cs1.cover 0 R2.P.i (R2.P.angle q) hDom with ⟨s1, hs1Idx, hs1X, hs1V⟩
    have hO : IsOpen (R2.window ∩ R2.P.angle ⁻¹' Cs1.V s1) :=
      (hOpenAngle.mono R2.in_parent).isOpen_inter_preimage Metric.isOpen_ball (Cs1.open_angle s1)
    rcases Metric.isOpen_iff.mp hO q ⟨hq, hs1V⟩ with ⟨r', hr'p, hr'sub⟩
    let R1 : H4RootedPhysicalSliceWindowV1 (h := c.affHom) (k := c.kOp) Cs1 Ct :=
      { P := R2.P, s := s1, t := R2.t, source_index := hs1Idx, target_index := R2.target_index,
        source_base := hs1X, target_base := R2.target_base, center := q, radius := r', positive_radius := hr'p,
        in_parent := fun u hu => R2.in_parent (hr'sub hu).1, in_target := fun u hu => R2.in_target (hr'sub hu).1,
        in_source := fun u hu => (hr'sub hu).2 }
    rcases (hSlitAll R1).1 q (Metric.mem_ball_self hr'p) with
      ⟨Vs, Vt, Us, Ut, hVsO, hVtO, hAngMem, hqMem, hVs, hVt, hMap, hMapInv, hLs, hLt⟩
    have hVt'O : IsOpen (Vt ∩ R2.P.angle ⁻¹' Cs2.V R2.s) :=
      (hOpenAngle.mono (hVt.trans R1.in_parent)).isOpen_inter_preimage hVtO (Cs2.open_angle R2.s)
    have hVs'O : IsOpen (Vs ∩ Cs2.V R2.s) := hVsO.inter (Cs2.open_angle R2.s)
    refine ⟨Vs ∩ Cs2.V R2.s, Vt ∩ R2.P.angle ⁻¹' Cs2.V R2.s, Us, Ut, hVs'O, hVt'O,
      ⟨hAngMem, R2.in_source hq⟩, ⟨hqMem, R2.in_source hq⟩,
      fun u hu => ⟨(hVs hu.1).1, hu.2⟩,
      fun u hu => (hr'sub (hVt hu.1)).1,
      fun u hu => ⟨hMap hu.1, hu.2⟩,
      fun u hu => ⟨hMapInv hu.1, by
        have hEq2 := (hR2spec.2.2.2.2.2.2.2.2.1 u (hVs hu.1).1).2
        change R2.P.angle (R2.P.angleInv u) ∈ Cs2.V R2.s
        rw [hEq2]; exact hu.2⟩,
      ⟨hLs.1, hLs.2.1, hLs.2.2.1, h3b_cone_open hVs'O,
       fun p hp => ⟨hp.2, fun s hs => ⟨hp.1, mul_ne_zero hs hp.2⟩⟩,
       fun p hp => hLs.2.2.2.2.2.1 ⟨hp.1.1, hp.2⟩, fun p hp => hLs.2.2.2.2.2.2 p ⟨hp.1.1, hp.2⟩⟩,
      ⟨hLt.1, hLt.2.1, hLt.2.2.1, h3b_cone_open hVt'O,
       fun p hp => ⟨hp.2, fun s hs => ⟨hp.1, mul_ne_zero hs hp.2⟩⟩,
       fun p hp => hLt.2.2.2.2.2.1 ⟨hp.1.1, hp.2⟩, fun p hp => hLt.2.2.2.2.2.2 p ⟨hp.1.1, hp.2⟩⟩⟩
  · let ps := h1RootOpMarkV1 Is zs; let pt := h1RootOpMarkV1 It zt
    have hPair : OpCompModPair O₁' O₂' c.affHom R2.P.i R2.P.j (h1SymbolCone Vs) (h1SymbolCone Vt) := by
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
      have hqEq : ![pt.1.1, pt.1.2] = q := by funext k; fin_cases k <;> simp [pt, hpt]
      rw [← hqEq]; exact ht.1
    have hAngQ : R2.P.angle q ∈ Vs := hMap hqVt
    have hDomS : ((R2.P.angle q 0, R2.P.angle q 1), (1 : ℂ)) ∈ O₁'.modDom 0 R2.P.i :=
      Ls.2.2.2.2.2.1 ⟨by
        have hEq : ![R2.P.angle q 0, R2.P.angle q 1] = R2.P.angle q := by funext k; fin_cases k <;> rfl
        rw [hEq]; exact hAngQ, one_ne_zero⟩
    rcases Cs1.cover 0 R2.P.i (R2.P.angle q) (by simpa using hDomS) with ⟨s1, hs1Idx, hs1X, hs1V⟩
    have hGoodO : IsOpen (Vt ∩ R2.P.angle ⁻¹' (Vs ∩ Cs1.V s1)) :=
      (hOpenAngle.mono (hVt.trans R2.in_parent)).isOpen_inter_preimage hVtO (hVsO.inter (Cs1.open_angle s1))
    rcases Metric.isOpen_iff.mp hGoodO q ⟨hqVt, hAngQ, hs1V⟩ with ⟨r', hr'p, hr'sub⟩
    let R1 : H4RootedPhysicalSliceWindowV1 (h := c.affHom) (k := c.kOp) Cs1 Ct :=
      { P := R2.P, s := s1, t := R2.t, source_index := hs1Idx, target_index := R2.target_index,
        source_base := hs1X, target_base := R2.target_base, center := q, radius := r', positive_radius := hr'p,
        in_parent := fun u hu => R2.in_parent (hVt (hr'sub hu).1),
        in_target := fun u hu => R2.in_target (hVt (hr'sub hu).1), in_source := fun u hu => (hr'sub hu).2.2 }
    let Vt' := Metric.ball q r'; let Vs' := R2.P.source ∩ R2.P.angleInv ⁻¹' Vt'
    have hVs'O : IsOpen Vs' := hOpenAngleInv.isOpen_inter_preimage hR2spec.2.1 Metric.isOpen_ball
    have hVs'Sub : Vs' ⊆ Vs ∩ Cs1.V s1 := fun u hu => by
      rw [← (hR2spec.2.2.2.2.2.2.2.2.1 u hu.1).2]; exact (hr'sub hu.2).2
    have hVt'Sub : Vt' ⊆ Vt := fun u hu => (hr'sub hu).1
    have hLs' : OpModDomLiftsInto O₁' 0 R2.P.i Us (h1SymbolCone Vs') :=
      ⟨Ls.1, Ls.2.1, Ls.2.2.1, h3b_cone_open hVs'O, fun p hp => ⟨hp.2, fun s hs => ⟨hp.1, mul_ne_zero hs hp.2⟩⟩,
       fun p hp => Ls.2.2.2.2.2.1 ⟨(hVs'Sub hp.1).1, hp.2⟩, fun p hp => Ls.2.2.2.2.2.2 p ⟨(hVs'Sub hp.1).1, hp.2⟩⟩
    have hLt' : OpModDomLiftsInto O₂' (c.affHom.base 0) R2.P.j Ut (h1SymbolCone Vt') :=
      ⟨Lt.1, Lt.2.1, Lt.2.2.1, h3b_cone_open Metric.isOpen_ball, fun p hp => ⟨hp.2, fun s hs => ⟨hp.1, mul_ne_zero hs hp.2⟩⟩,
       fun p hp => Lt.2.2.2.2.2.1 ⟨hVt'Sub hp.1, hp.2⟩, fun p hp => Lt.2.2.2.2.2.2 p ⟨hVt'Sub hp.1, hp.2⟩⟩
    have hv' : opModIsAnalytic 0 (h1SymbolCone Vs') v.val := by
      have hSubH3 : opModToH3Set (h1SymbolCone Vs') ⊆ opModToH3Set (h1SymbolCone Vs) := fun qt hqt => ⟨(hVs'Sub hqt.1).1, hqt.2⟩
      have hOpenH3 : IsOpen (opModToH3Set (h1SymbolCone Vs')) := (h3b_cone_open hVs'O).preimage
        (Continuous.prodMk (Continuous.prodMk ((continuous_apply 0).comp continuous_fst) ((continuous_apply 1).comp continuous_fst)) continuous_snd)
      exact ⟨fun d hd pt' hpt' => v.property.1 d hd pt' ⟨(hVs'Sub hpt'.1).1, hpt'.2⟩, hOpenH3,
        fun qt hqt s hs => ⟨hqt.1, mul_ne_zero hs hqt.2⟩, fun qt hqt => hqt.2,
        fun r => ⟨(v.property.2.2.2.2.1 r).1.mono hSubH3, fun qt hqt s hs => (v.property.2.2.2.2.1 r).2 qt (hSubH3 hqt) s hs⟩,
        fun K hK hKsub => v.property.2.2.2.2.2 K hK (hKsub.trans hSubH3)⟩
    have hps' : ps ∈ h1SymbolCone Vs' := ⟨⟨(hVs hs.1).1, by
      have hEq : ![ps.1.1, ps.1.2] = R2.P.angle q := by funext k; fin_cases k <;> simp [ps, hps]
      change R2.P.angleInv ![ps.1.1, ps.1.2] ∈ Metric.ball q r'
      rw [hEq, (hR2spec.2.2.2.2.2.2.2.1 q (R2.in_parent hq)).2.1]; exact Metric.mem_ball_self hr'p⟩, hs.2⟩
    have hpt' : pt ∈ h1SymbolCone Vt' := ⟨by
      have hEq : ![pt.1.1, pt.1.2] = q := by funext k; fin_cases k <;> simp [pt, hpt]
      change ![pt.1.1, pt.1.2] ∈ Metric.ball q r'; rw [hEq]; exact Metric.mem_ball_self hr'p, ht.2⟩
    rcases (hSlitAll R1).2 q (Metric.mem_ball_self hr'p) Vs' Vt' hVs'O
      (fun u hu => ⟨(hVs (hVs'Sub hu).1).1, (hVs'Sub hu).2⟩) Metric.isOpen_ball Subset.rfl
      (fun u hu => ⟨(hR2spec.2.2.2.2.2.2.2.1 u (R2.in_parent (hVt (hVt'Sub hu)))).1,
        by show R2.P.angleInv (R2.P.angle u) ∈ Vt'
           rw [(hR2spec.2.2.2.2.2.2.2.1 u (R2.in_parent (hVt (hVt'Sub hu)))).2.1]; exact hu⟩)
      (fun _ hu => hu.2) Us Ut hLs' hLt' Is It zs zt hzs hzt hps hpt hps' hpt' ⟨v.val, hv'⟩ with ⟨hf', hEq1, hEq2⟩
    have hRestrT : (Quot.mk (H1RootGermRelV1 (O := O₂') (x := c.affHom.base 0) (i := R2.P.j) (p := pt))
        ⟨Ut, _, Lt, ht, ⟨c.FMod R2.P.i R2.P.j v.val, hf⟩⟩ : H1RootGermV1 O₂' (c.affHom.base 0) R2.P.j pt) =
        Quot.mk _ ⟨Ut, _, hLt', hpt', ⟨c.FMod R2.P.i R2.P.j v.val, hf'⟩⟩ :=
      Quot.sound ⟨Ut, h1SymbolCone Vt', hLt', hpt', Subset.rfl, Subset.rfl,
        fun u hu => ⟨hVt'Sub hu.1, hu.2⟩, Subset.rfl, ⟨c.FMod R2.P.i R2.P.j v.val, hf'⟩,
        ⟨c.FMod R2.P.i R2.P.j v.val, hf'⟩, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl⟩
    have hRestrS : (Quot.mk (H1RootGermRelV1 (O := O₁') (x := 0) (i := R2.P.i) (p := ps))
        ⟨Us, _, Ls, hs, v⟩ : H1RootGermV1 O₁' 0 R2.P.i ps) =
        Quot.mk _ ⟨Us, _, hLs', hps', ⟨v.val, hv'⟩⟩ :=
      Quot.sound ⟨Us, h1SymbolCone Vs', hLs', hps', Subset.rfl, Subset.rfl,
        fun u hu => ⟨(hVs'Sub hu.1).1, hu.2⟩, Subset.rfl, ⟨v.val, hv'⟩, ⟨v.val, hv'⟩,
        fun _ _ _ => rfl, fun _ _ _ => rfl, rfl⟩
    have hSrcEq :
        h1GermSlitReadV1 (h4SingleRootSliceLineV1 Cs2 R2.source_base R2.source_index)
          0 (Set.mem_singleton _) (Cs2.flat 0) Is zs ⟨(hVs hs.1).2, hs.2⟩ (Quot.mk _ ⟨Us, _, Ls, hs, v⟩) =
        h1GermSlitReadV1 (h4SingleRootSliceLineV1 Cs1 R1.source_base R1.source_index)
          0 (Set.mem_singleton _) (Cs1.flat 0) Is zs ⟨(hVs'Sub hps'.1).2, hps'.2⟩
          (Quot.mk _ ⟨Us, _, hLs', hps', ⟨v.val, hv'⟩⟩) := by
      rw [hRestrS]; unfold h1GermSlitReadV1; rw [hFlatEq]; congr 1
      have hSingle : ∀ {α' : Type} [Fintype α'] (C : H1SlitProjectiveCalibrationAtlasV1 (α := α') (fun _ => O₁') (fun _ => (0 : MPt))
          (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁'.modDom 0 a)) (a : α') (haX : (0 : MPt) ∈ C.X a)
          {i0 : Fin m} (haIdx : C.index a = i0) {p : (ℂ × ℂ) × ℂ} {hp : p ∈ h1SymbolCone (C.V a)}
          (w : H1RootGermRepV1 O₁' 0 i0 p),
          h1GermAngularReadV1 (h4SingleRootSliceLineV1 C haX haIdx) 0 (Set.mem_singleton _) p hp (Quot.mk _ w) =
          h1GermAngularReadV1 (C.line a) 0 haX p hp (Quot.mk _ (haIdx ▸ w)) := by
        rintro _ _ C a haX _ rfl p hp w; rfl
      have hCastRead : ∀ {i0 : Fin m} (hEq2 : Cs2.index R2.s = i0) (hEq1 : Cs1.index s1 = i0)
          (L : OpModDomLiftsInto O₁' 0 i0 Us (h1SymbolCone Vs')),
          h1GermAngularReadV1 (Cs2.line R2.s) 0 R2.source_base ps ⟨(hVs hs.1).2, hs.2⟩
            (Quot.mk _ (hEq2 ▸ (⟨Us, _, L, hps', ⟨v.val, hv'⟩⟩ : H1RootGermRepV1 O₁' 0 i0 ps))) =
          h1GermAngularReadV1 (Cs1.line s1) 0 hs1X ps ⟨(hVs'Sub hps'.1).2, hps'.2⟩
            (Quot.mk _ (hEq1 ▸ (⟨Us, _, L, hps', ⟨v.val, hv'⟩⟩ : H1RootGermRepV1 O₁' 0 i0 ps))) := by
        rintro _ rfl hEq1 L
        exact hReadEq s1 R2.s hs1X R2.source_base hEq1.symm Vs' Us ps L hps'
          ⟨(hVs'Sub hps'.1).2, hps'.2⟩ ⟨(hVs hs.1).2, hs.2⟩ (fun u hu => (hVs'Sub hu).2) v.val hv'
      exact (hSingle Cs2 R2.s R2.source_base R2.source_index _).trans
        ((hCastRead R2.source_index hs1Idx hLs').trans (hSingle Cs1 R1.s R1.source_base R1.source_index _).symm)
    rw [hSrcEq, hRestrT, hFlatEq]; exact ⟨hEq1, hEq2⟩

/-- Swap the source root atlas `Cs1 ↦ Cs2` on an `IsRootedOpPhysicalComparisonV1` when both
`Cs1` and `Cs2` are `j6eRefRootSliceAnchoredTo r1 oldS`, keeping `Ct` completely fixed. -/
private lemma h3b_swap_src_root
    (hGluing : T_h_4c2c_fixed_slice_designated_root_gluing_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hh3b1 : T_j_6e_h3b1_guarded_ref_restr_and_assoc_v1)
    {Λ : ℂ} {ι α₀ : Type} [Fintype α₀] {m n k1 k2 kt : ℕ}
    {O₁ : IndependentOperatorTuple ι}
    {O₁' : IndependentOperatorTuple (Fin m)} {O₂' : IndependentOperatorTuple (Fin n)}
    {r1 : Fin m → ι} {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {c : OpPhysicalComparison (Fin m) (Fin n)}
    (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O₁ 0)
    (Cs1 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k1) (fun _ => O₁') (fun _ => (0 : MPt))
      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁'.modDom 0 a))
    (Cs2 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k2) (fun _ => O₁') (fun _ => (0 : MPt))
      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁'.modDom 0 a))
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kt) (fun _ => O₂') (fun _ => c.affHom.base 0)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O₂'.modDom (c.affHom.base 0) b))
    (hO₁ : IsIndependentOperatorObjectV2 Λ O₁) (hO₁' : IsIndependentOperatorObjectV2 Λ O₁')
    (hO₂' : IsIndependentOperatorObjectV2 Λ O₂')
    (hR1 : IsOpFiniteRefinementV2 O₁ O₁' r1)
    (hSky2' : h4HasLocalSkyModuleDataV1 O₂' (c.affHom.base 0))
    (hAnc1 : j6eRefRootSliceAnchoredTo r1 oldS Cs1) (hAnc2 : j6eRefRootSliceAnchoredTo r1 oldS Cs2)
    (hStd2 : h4RootSliceStandardAtV1 Cs2) (hStdT : h4RootSliceStandardAtV1 Ct)
    (hFl2 : Cs2.flat 0 ((false, false), false) f1CalibratedConePt = O₁'.coneFrame 0)
    (hFlT : Ct.flat (c.affHom.base 0) ((false, false), false) f1CalibratedConePt = O₂'.coneFrame (c.affHom.base 0))
    (hc : IsRootedOpPhysicalComparisonV1 O₁' O₂' ρ E φ ψ c Cs1 Ct) :
    IsRootedOpPhysicalComparisonV1 O₁' O₂' ρ E φ ψ c Cs2 Ct := by
  rcases hAnc1.2 with ⟨C1, old1, hA1, hIdx1, hFl1, hSame1⟩
  rcases hAnc2.2 with ⟨C2, old2, hA2, hIdx2, hFl2', hSame2⟩
  refine h3b_swap_src_root_core hGluing hh3b1 Cs1 Cs2 Ct hO₁' hO₂' hSky2' hStd2 hStdT hFl2 hFlT
    (by rw [hFl2' 0, hA2.2.2.2.1 0, hFl1 0, hA1.2.2.2.1 0]) ?_ hc
  intro s1 s2 hs1X hs2X hIdx Vs' Us ps hLs' hps' hp1 hp2 _ v hv'
  have hSky1At := (h3b_sky0 hO₁).choose_spec.2.2.2 0 (mem_of_mem_nhds (h3b_sky0 hO₁).choose_spec.1)
  have hModO := hSky1At.2.2
  have hSelfOv : ∀ (j : ι) (pt' : (ℂ × ℂ) × ℂ), pt' ∈ O₁.modDom 0 j → pt' ∈ opModDomOv O₁ 0 j j := fun j pt' hD => by
    have hIn := ((hModO.2.1 j pt'.1 pt'.2).mp hD).2
    have htne := ((hModO.1 j).2 pt' hD).1
    refine ⟨hD, fun h => absurd rfl h, fun h => absurd rfl h, hIn, hIn,
      (hSky1At.2.1 (O₁.modPatch j).1 (O₁.modPatch j).2 pt'.1 pt'.2 htne).2.1 j j hIn hIn,
      by simpa [p1p1Coord, p1FactorCoord] using hD⟩
  have hWov : ∃ W_ov, IsOpen W_ov ∧ (∀ pt' ∈ W_ov, pt'.2 ≠ 0 ∧ ∀ s0 : ℂ, s0 ≠ 0 → (pt'.1, s0 * pt'.2) ∈ W_ov) ∧
      ps ∈ W_ov ∧ W_ov ⊆ h1SymbolCone Vs' ∧ W_ov ⊆ opModDomOv O₁ 0 (r1 (Cs2.index s2)) (r1 (Cs1.index s1)) ∧
      (∀ pt' ∈ W_ov, (p1p1Coord (O₁.modPatch (r1 (Cs2.index s2))) (O₁.modPatch (r1 (Cs1.index s1))) pt'.1, pt'.2) ∈ h1SymbolCone Vs') ∧
      opModEqOn W_ov v (O₁.tauMod 0 (r1 (Cs2.index s2)) (r1 (Cs1.index s1)) v) := by
    have hWsubOv : h1SymbolCone Vs' ⊆ opModDomOv O₁ 0 (r1 (Cs2.index s2)) (r1 (Cs2.index s2)) := fun pt' hpt' =>
      hSelfOv (r1 (Cs2.index s2)) pt' ((h3b_near0 hR1).self_of_nhds.2.2.1 (Cs2.index s2) (hLs'.2.2.2.2.2.1 hpt'))
    refine ⟨h1SymbolCone Vs', hLs'.2.2.2.1, hLs'.2.2.2.2.1, hps', Subset.rfl,
      by rw [← hIdx]; exact hWsubOv,
      fun pt' hpt' => by rw [← hIdx]; simpa [p1p1Coord, p1FactorCoord] using hpt', ?_⟩
    rw [← hIdx]
    have hPair : OpModOvPair O₁ 0 (r1 (Cs2.index s2)) (r1 (Cs2.index s2)) (h1SymbolCone Vs') (h1SymbolCone Vs') :=
      ⟨hLs'.2.2.2.1, hLs'.2.2.2.2.1, hWsubOv, hLs'.2.2.2.1, hLs'.2.2.2.2.1, hWsubOv,
        fun pt' hpt' => by simpa [p1p1Coord, p1FactorCoord] using hpt'⟩
    exact fun d pt' hpt' => (hModO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (r1 (Cs2.index s2)) (h1SymbolCone Vs') 0 v hPair hv' d pt' hpt').symm
  have hCastW : ∀ {a b : Fin m} (h : a = b) (r : H1RootGermRepV1 O₁' 0 a ps),
      (h ▸ r).W = r.W ∧ (h ▸ r).rep.val = r.rep.val := by rintro _ _ rfl _; exact ⟨rfl, rfl⟩
  let r2 : H1RootGermRepV1 O₁' 0 (Cs2.index s2) ps := ⟨Us, _, hLs', hps', ⟨v, hv'⟩⟩
  let r1' : H1RootGermRepV1 O₁' 0 (Cs1.index s1) ps := hIdx ▸ r2
  have hr1W : r1'.W = h1SymbolCone Vs' := (hCastW hIdx r2).1
  have hr1Val : r1'.rep.val = v := (hCastW hIdx r2).2
  have hRatio := hCoverAnc.2.2.2.2.2.2.2 hO₁ (h3b_sky0 hO₁) oldS hA1 hSame1 hIdx1 hA2 hSame2 hIdx2
    hs1X hs2X hp1 hp2 ⟨by rw [hIdx]; simp [p1p1Coord, p1FactorCoord], rfl⟩
    r1' r2 (by simpa [r2, hr1W, hr1Val] using hWov)
  have hRT1 : O₁.rootTrans (r1 (Cs2.index s2)) (r1 (Cs1.index s1)) 0
      (O₁.modPatch (r1 (Cs2.index s2))).1 (O₁.modPatch (r1 (Cs2.index s2))).2 ps.1 = 1 := by
    rw [← hIdx]
    have hDom1 : ps ∈ O₁.modDom 0 (r1 (Cs2.index s2)) :=
      (h3b_near0 hR1).self_of_nhds.2.2.1 (Cs2.index s2) (hLs'.2.2.2.2.2.1 hps')
    have hIn1 := ((hModO.2.1 (r1 (Cs2.index s2)) ps.1 ps.2).mp hDom1).2
    have hU1 : atlasCoord O₁.phiY (O₁.Q 0 (O₁.modPatch (r1 (Cs2.index s2))).1 (O₁.modPatch (r1 (Cs2.index s2))).2 ps.1) (r1 (Cs2.index s2)) ∈ O₁.UY (r1 (Cs2.index s2)) :=
      ((h3b_cal hO₁).1.1.2.1 (r1 (Cs2.index s2)) _).2 ((h3b_cal hO₁).1.1.2.2.2.2.1 _ (r1 (Cs2.index s2)) hIn1)
    have hEqSky := hModO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (r1 (Cs2.index s2)) (r1 (Cs2.index s2)) ps (hSelfOv (r1 (Cs2.index s2)) ps hDom1)
    have hSkyNz : O₁.skyFrame 0 (r1 (Cs2.index s2)) ps.1 ≠ 0 :=
      (hModO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (r1 (Cs2.index s2)) ps hDom1).2
    have hC1 : O₁.cY (r1 (Cs2.index s2)) (r1 (Cs2.index s2))
        (atlasCoord O₁.phiY (O₁.Q 0 (O₁.modPatch (r1 (Cs2.index s2))).1 (O₁.modPatch (r1 (Cs2.index s2))).2 ps.1)
          (r1 (Cs2.index s2))) = 1 :=
      (h3b_cal hO₁).1.2.1.1.2.1 (r1 (Cs2.index s2)) _ hU1
    dsimp only at hEqSky; rw [hC1] at hEqSky
    have hEqSky' : 1 * O₁.skyFrame 0 (r1 (Cs2.index s2)) ps.1 =
        O₁.rootTrans (r1 (Cs2.index s2)) (r1 (Cs2.index s2)) 0 (O₁.modPatch (r1 (Cs2.index s2))).1 (O₁.modPatch (r1 (Cs2.index s2))).2 ps.1 *
          O₁.skyFrame 0 (r1 (Cs2.index s2)) ps.1 := by simpa [p1p1Coord, p1FactorCoord] using hEqSky
    exact (mul_right_cancel₀ hSkyNz hEqSky').symm
  rwa [hRT1, one_mul] at hRatio

private lemma h3b3_ref_orig_root {Λ : ℂ} {ι κ α₀ γ : Type} [Fintype κ] [Fintype α₀] [Fintype γ]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    {r : MPt → κ → H3ModQ → Prop}
    (old : H4OriginalRootAtEndpointV1 (α := α₀) O 0)
    (N : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O') (fun _ => (0 : MPt)) r)
    (hO : IsIndependentOperatorObjectV2 Λ O) (hO' : IsIndependentOperatorObjectV2 Λ O')
    (hRef : IsOpFiniteRefinementV2 O O' ref)
    (hStd : h4RootSliceStandardAtV1 N) (hAnc : j6eRefRootSliceAnchoredTo ref old N) :
    ∃ old' : H4OriginalRootAtEndpointV1 (α := γ) O' 0,
      old'.keep = r ∧ HEq old'.atlas N := by
  have hA := (h3b_cal hO).1.1
  rcases h3b_sky0 hO with ⟨WO, hWOn, _, _, hWOat⟩
  have hModO := (hWOat 0 (mem_of_mem_nhds hWOn)).2.2
  rcases h3b_sky0 hO' with ⟨WO', hWOn', _, _, hWOat'⟩
  have hModO' := (hWOat' 0 (mem_of_mem_nhds hWOn')).2.2
  have hNear0 := (h3b_near0 hRef).self_of_nhds
  refine ⟨{ keep := r, atlas := N, cover := ?_, standard := ?_, rootAnalytic := ?_, canonical := ?_, canonicalBase := ?_, reference := ?_ },
    rfl, HEq.rfl⟩
  · intro l m z; rcases hModO'.2.2.2.1 l m z with ⟨i, h1, h2, hIn⟩
    let q0 := p1p1Coord (l, m) (O'.modPatch i) z; let q : H3ModQ := ![q0.1, q0.2]
    have hdom : ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom 0 i := (hModO'.2.1 i (q 0, q 1) 1).mpr ⟨one_ne_zero, by simpa [q] using hIn⟩
    rcases N.cover 0 i q (hAnc.1 i q hdom) with ⟨a, hIdx, hXa, hqV⟩
    exact ⟨a, q, hXa, hqV, by rw [hIdx]; simpa [q, q0] using h3b_p1 (l, m) (O'.modPatch i) z h1 h2⟩
  · intro a hXa V hVo hVsub
    refine ⟨(hStd a hXa V hVo hVsub).1, (hStd a hXa V hVo hVsub).2, fun v w hv hw hEq d pt hpt => ?_⟩
    rcases hAnc.2 with ⟨C, oldN, hAncC, _, _, hSameN⟩
    rcases hOb : oldN a with ⟨n, a'⟩
    have hStdEq : N.standard a 0 = C.standard (n, a') 0 := hOb ▸ hSameN.2.1 a 0
    have hSubC : V ⊆ C.V (n, a') := hVsub.trans (hOb ▸ (hSameN.1 a).2)
    have h0Xa' : (0 : MPt) ∈ old.atlas.X a' := ((hAncC.2.2.1 n a' 0).mp (hOb ▸ (hSameN.1 a).1)).1
    let i := ref n; let j := old.atlas.index a'; let σ := O.modPatch i; let τ := O.modPatch j
    let W_tgt : Set ((ℂ × ℂ) × ℂ) := {p ∈ opModDomOv O 0 j i | (p1p1Coord τ σ p.1, p.2) ∈ h1SymbolCone V} ∩ h1SymbolCone (old.atlas.V a')
    have hWto : IsOpen W_tgt := by
      refine IsOpen.inter ?_ (h3b_cone_open (old.atlas.open_angle a'))
      rw [isOpen_iff_mem_nhds]; intro p hp
      have hCp : ContinuousAt (fun p' : (ℂ × ℂ) × ℂ => (p1p1Coord τ σ p'.1, p'.2)) p := by
        have h1 : ContinuousAt (fun q : ℂ × ℂ => p1FactorCoord τ.1 σ.1 q.1) p.1 := by
          by_cases he : τ.1 = σ.1; · simpa [p1FactorCoord, he] using continuousAt_fst
          · simp only [p1FactorCoord, he, ↓reduceIte]; exact (continuousAt_inv₀ (hp.1.2.1 he)).comp continuousAt_fst
        have h2 : ContinuousAt (fun q : ℂ × ℂ => p1FactorCoord τ.2 σ.2 q.2) p.1 := by
          by_cases he : τ.2 = σ.2; · simpa [p1FactorCoord, he] using continuousAt_snd
          · simp only [p1FactorCoord, he, ↓reduceIte]; exact (continuousAt_inv₀ (hp.1.2.2.1 he)).comp continuousAt_snd
        exact ((h1.prodMk h2).comp continuousAt_fst).prodMk continuousAt_snd
      filter_upwards [(h3b_ov_open hO j i).mem_nhds hp.1, hCp.eventually ((h3b_cone_open hVo).mem_nhds hp.2)] with p' h1 h2
      exact ⟨h1, h2⟩
    let V' : Set H3ModQ := {q | ((q 0, q 1), (1 : ℂ)) ∈ W_tgt}
    have hV'o : IsOpen V' := hWto.preimage (((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const)
    have hV'sub : V' ⊆ old.atlas.V a' := fun q hq => by
      have hqEq : ![q 0, q 1] = q := by ext k; fin_cases k <;> rfl
      simpa [h1SymbolCone, hqEq] using hq.2.1
    have hConeV' : h1SymbolCone V' = W_tgt := by
      ext p; constructor
      · intro hp
        have h1 : ((p.1.1, p.1.2), (1 : ℂ)) ∈ W_tgt := by simpa [V', h1SymbolCone] using hp.1
        exact ⟨⟨by simpa using h3b_scale_ov hO j i _ h1.1.1 p.2 hp.2, ⟨h1.1.2.1, hp.2⟩⟩, ⟨h1.2.1, hp.2⟩⟩
      · intro hp
        have ht : p.2 ≠ 0 := hp.2.2
        refine ⟨?_, ht⟩
        have h1 := h3b_scale_ov hO j i p hp.1.1 p.2⁻¹ (inv_ne_zero ht)
        rw [inv_mul_cancel₀ ht] at h1
        exact ⟨⟨h1, ⟨hp.1.2.1, one_ne_zero⟩⟩, ⟨hp.2.1, one_ne_zero⟩⟩
    have hOvPair : OpModOvPair O 0 j i (h1SymbolCone V) (h1SymbolCone V') := by
      refine ⟨h3b_cone_open hVo, fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩, fun p hp => ?_,
        h3b_cone_open hV'o, fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩,
        fun p hp => (hConeV' ▸ hp).1.1, fun p hp => (hConeV' ▸ hp).1.2⟩
      have hC := hAncC.2.1 n a' ▸ hSubC hp.1
      have h1 : ((p.1.1, p.1.2), (1 : ℂ)) ∈ opModDomOv O 0 i j := by simpa using hC.1
      simpa using h3b_scale_ov hO i j _ h1 p.2 hp.2
    have hTau := hModO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j i (h1SymbolCone V) (h1SymbolCone V') hOvPair
    have hOldEq := (old.standard a' h0Xa' V' hV'o hV'sub).2.2 _ _
      (hTau.2.2.2 0 v hv) (hTau.2.2.2 0 w hw) (hTau.1 0 v w hv hw hEq)
    have hPtOv : pt ∈ opModDomOv O 0 i j := hOvPair.2.2.1 hpt
    have hPtTgt : (p1p1Coord σ τ pt.1, pt.2) ∈ h1SymbolCone V' := by
      rw [hConeV']
      have hC := hAncC.2.1 n a' ▸ hSubC hpt.1
      exact ⟨⟨h3b_ov_flip hO i j pt hPtOv, by simpa [h3b_cinv] using hpt⟩, ⟨by simpa [h1ProjectiveAngleV1] using hC.2, hpt.2⟩⟩
    change N.standard a 0 v d pt.1 pt.2 = N.standard a 0 w d pt.1 pt.2
    rw [hStdEq, hAncC.2.2.2.2.2.1 n a' 0, hAncC.2.2.2.2.2.1 n a' 0]
    exact hOldEq d (p1p1Coord σ τ pt.1, pt.2) hPtTgt
  · intro i j
    have hEq : (fun q : H3ModQ => O'.rootTrans i j 0 (O'.modPatch i).1 (O'.modPatch i).2 (q 0, q 1)) =
        (fun q : H3ModQ => O.rootTrans (ref i) (ref j) 0 (O.modPatch (ref i)).1 (O.modPatch (ref i)).2 (q 0, q 1)) := by
      funext q; rw [(hRef.1 i).1, hRef.2.2.2.2.2.2.2.2.2.2.2.2.1]
    rw [hEq]; exact (old.rootAnalytic (ref i) (ref j)).mono fun q hq => h3b_dom_sub hO hRef i j _ hq
  · intro i j q hq
    have h := old.canonical (ref i) (ref j) q (h3b_dom_sub hO hRef i j _ hq)
    simpa [(hRef.1 i).1, hRef.2.2.2.2.2.2.2.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using h
  · intro i j k q hq
    have h3 : ((q 0, q 1), (1 : ℂ)) ∈ opModDom3 O 0 (ref i) (ref j) (ref k) := by
      have hmi := (hRef.1 i).1; have hmj := (hRef.1 j).1; have hmk := (hRef.1 k).1
      have hSi := ((hNear0.1 (O'.modPatch i).1 (O'.modPatch i).2 (q 0, q 1)).2 i hq.1.1.2.2.2.1).1
      have hSk := ((hNear0.1 (O'.modPatch i).1 (O'.modPatch i).2 (q 0, q 1)).2 k hq.2.2.2.2.2.1).1
      have hEqCoord : atlasCoord O.phiY (O.Q 0 (O.modPatch (ref i)).1 (O.modPatch (ref i)).2 (q 0, q 1)) (ref i) =
          atlasCoord O'.phiY (O'.Q 0 (O'.modPatch i).1 (O'.modPatch i).2 (q 0, q 1)) i := by
        rw [← hmi]; exact (h3b_same_symm hA hSi).2
      refine ⟨⟨h3b_dom_sub hO hRef i j _ hq.1.1, h3b_dom_sub hO hRef i k _ hq.1.2⟩,
        by rw [← hmi, ← hmk]; exact hq.2.1,
        by rw [← hmi, ← hmk]; exact hq.2.2.1,
        by rw [← hmi, ← hmj, ← hmk]; exact hq.2.2.2.1,
        by rw [← hmi, ← hmj, ← hmk]; exact hq.2.2.2.2.1,
        by rw [← hmi]; exact (h3b_same_symm hA hSk).1,
        by rw [hEqCoord]; exact hRef.2.2.1 i j k hq.2.2.2.2.2.2.1,
        by rw [← hmi, ← hmj]; exact h3b_dom_sub hO hRef j k _ hq.2.2.2.2.2.2.2⟩
    simpa [hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using old.canonicalBase (ref i) (ref j) (ref k) q h3
  · rcases hAnc.2 with ⟨C, _, hAncC, _, hFlN, _⟩
    rw [hFlN 0, hAncC.2.2.2.1 0, old.reference, hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]

private lemma h3b_swap_src_root_nested
    (hGluing : T_h_4c2c_fixed_slice_designated_root_gluing_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hh3b1 : T_j_6e_h3b1_guarded_ref_restr_and_assoc_v1)
    {Λ : ℂ} {ι μ α₀ γm α₁ β₂ : Type} [Fintype μ] [Fintype α₀] [Fintype γm] [Fintype α₁] [Fintype β₂]
    {m n k2 : ℕ}
    {O₁ : IndependentOperatorTuple ι} {O_mid : IndependentOperatorTuple μ}
    {O₁' : IndependentOperatorTuple (Fin m)} {O₂' : IndependentOperatorTuple (Fin n)}
    {b_mid : μ → ι} {r1 : Fin m → μ}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {c : OpPhysicalComparison (Fin m) (Fin n)}
    {rm : MPt → μ → H3ModQ → Prop}
    (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O₁ 0)
    (N_mid : H1SlitProjectiveCalibrationAtlasV1 (α := γm) (fun _ => O_mid) (fun _ => (0 : MPt)) rm)
    (old_mid : H4OriginalRootAtEndpointV1 (α := γm) O_mid 0)
    (Cs1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O₁') (fun _ => (0 : MPt))
      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁'.modDom 0 a))
    (Cs2 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k2) (fun _ => O₁') (fun _ => (0 : MPt))
      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁'.modDom 0 a))
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β₂) (fun _ => O₂') (fun _ => c.affHom.base 0)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O₂'.modDom (c.affHom.base 0) b))
    (hO₁ : IsIndependentOperatorObjectV2 Λ O₁) (hOmid : IsIndependentOperatorObjectV2 Λ O_mid)
    (hO₁' : IsIndependentOperatorObjectV2 Λ O₁') (hO₂' : IsIndependentOperatorObjectV2 Λ O₂')
    (hRmid : IsOpFiniteRefinementV2 O₁ O_mid b_mid) (_hR1 : IsOpFiniteRefinementV2 O_mid O₁' r1)
    (hSky2' : h4HasLocalSkyModuleDataV1 O₂' (c.affHom.base 0))
    (hKeep : old_mid.keep = rm) (hAtlas : HEq old_mid.atlas N_mid)
    (hAncMid : j6eRefRootSliceAnchoredTo b_mid oldS N_mid)
    (hAnc1 : j6eRefRootSliceAnchoredTo r1 old_mid Cs1)
    (hAnc2 : j6eRefRootSliceAnchoredTo (b_mid ∘ r1) oldS Cs2)
    (hStd2 : h4RootSliceStandardAtV1 Cs2) (hStdT : h4RootSliceStandardAtV1 Ct)
    (hFl2 : Cs2.flat 0 ((false, false), false) f1CalibratedConePt = O₁'.coneFrame 0)
    (hFlT : Ct.flat (c.affHom.base 0) ((false, false), false) f1CalibratedConePt = O₂'.coneFrame (c.affHom.base 0))
    (hc : IsRootedOpPhysicalComparisonV1 O₁' O₂' ρ E φ ψ c Cs1 Ct) :
    IsRootedOpPhysicalComparisonV1 O₁' O₂' ρ E φ ψ c Cs2 Ct := by
  have hMain : ∀ {rm' : MPt → μ → H3ModQ → Prop}
      (N_m : H1SlitProjectiveCalibrationAtlasV1 (α := γm) (fun _ => O_mid) (fun _ => (0 : MPt)) rm')
      (hK : old_mid.keep = rm') (hAt : HEq old_mid.atlas N_m),
      j6eRefRootSliceAnchoredTo b_mid oldS N_m →
      IsRootedOpPhysicalComparisonV1 O₁' O₂' ρ E φ ψ c Cs2 Ct := by
    intro rm' N_m hK hAt
    subst hK; cases hAt; intro hAncM
    rcases hAncM.2 with ⟨Cm, oldM, hAm, hIdxM, hFlM, hSameM⟩
    rcases hAnc1.2 with ⟨C1, old1, hA1, hIdx1, hFl1, hSame1⟩
    rcases hAnc2.2 with ⟨C2, old2, hA2, hIdx2, hFl2', hSame2⟩
    have hFlatEq : Cs2.flat 0 = Cs1.flat 0 := by
      rw [hFl2' 0, hA2.2.2.2.1 0, ← hAm.2.2.2.1 0, ← hFlM 0, ← hA1.2.2.2.1 0, ← hFl1 0]
    refine h3b_swap_src_root_core hGluing hh3b1 Cs1 Cs2 Ct hO₁' hO₂' hSky2' hStd2 hStdT hFl2 hFlT hFlatEq ?_ hc
    intro s1 s2 hs1X hs2X hIdx Vs' Us ps hLs' hps' hp1 hp2 _ v hv'
    rcases hO1s : old1 s1 with ⟨n1, a1⟩
    have hIeq : r1 n1 = r1 (Cs1.index s1) := by
      have h1 := hA1.1 n1 a1; have h2 := hIdx1 s1; rw [hO1s] at h2; exact h1.symm.trans h2
    have hModMid := ((h3b_sky0 hOmid).choose_spec.2.2.2 0 (mem_of_mem_nhds (h3b_sky0 hOmid).choose_spec.1)).2.2
    rcases hSame1.2.2.2.2 s1 0 hs1X ps hp1 with ⟨hsC1, hpC1, e1, he1R, he1F, _⟩
    have hCastIdx : ∀ {a b : Fin m} (h : a = b) (r : H1RootGermRepV1 O₁' 0 a ps),
        (h ▸ r).W = r.W ∧ (h ▸ r).rep.val = r.rep.val := by rintro _ _ rfl _; exact ⟨rfl, rfl⟩
    let r2 : H1RootGermRepV1 O₁' 0 (Cs2.index s2) ps := ⟨Us, _, hLs', hps', ⟨v, hv'⟩⟩
    let w1 : H1RootGermRepV1 O₁' 0 (Cs1.index s1) ps := hIdx ▸ r2
    rcases he1F w1 with ⟨L_C1, hLC1⟩
    have hw1_val : w1.rep.val = v := (hCastIdx hIdx r2).2
    have hw1_W : w1.W = h1SymbolCone Vs' := (hCastIdx hIdx r2).1
    have hC1_at : h1GermAngularReadV1 (Cs1.line s1) 0 hs1X ps hp1 (Quot.mk _ w1) =
        h1GermAngularReadV1 (C1.line (n1, a1)) 0 (hO1s ▸ hsC1) ps (hO1s ▸ hpC1)
          (Quot.mk _ ⟨w1.U, w1.W, hO1s ▸ L_C1, w1.at_point, w1.rep⟩) := by
      have hG : ∀ {p1 p2 : Fin m × γm} (hp : p1 = p2)
          (hx : (0 : MPt) ∈ C1.X p1) (hpV : ps ∈ h1SymbolCone (C1.V p1))
          (L : OpModDomLiftsInto O_mid 0 (C1.index p1) w1.U w1.W),
          h1GermAngularReadV1 (C1.line p1) 0 hx ps hpV (Quot.mk _ ⟨w1.U, w1.W, L, w1.at_point, w1.rep⟩) =
          h1GermAngularReadV1 (C1.line p2) 0 (hp ▸ hx) ps (hp ▸ hpV)
            (Quot.mk _ ⟨w1.U, w1.W, hp ▸ L, w1.at_point, w1.rep⟩) := by
        rintro _ _ rfl _ _ _; rfl
      rw [he1R, hLC1]; exact hG hO1s hsC1 hpC1 L_C1
    have h0Xa1 : (0 : MPt) ∈ old_mid.atlas.X a1 := ((hA1.2.2.1 n1 a1 0).mp (hO1s ▸ hsC1)).1
    let i_m := r1 n1; let j_m := old_mid.atlas.index a1
    let σ := O_mid.modPatch i_m; let τ := O_mid.modPatch j_m
    let W_src := h1SymbolCone (Vs' ∩ C1.V (n1, a1))
    have hWsrcEq : W_src = h1SymbolCone Vs' ∩ h1SymbolCone (C1.V (n1, a1)) := by
      ext p; simp [W_src, h1SymbolCone, and_assoc, and_left_comm, and_comm]
    have hWsrcO : IsOpen W_src := by rw [hWsrcEq]; exact hLs'.2.2.2.1.inter (h3b_cone_open (C1.open_angle (n1, a1)))
    have hWsrcC : ∀ p ∈ W_src, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W_src :=
      fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
    have hps_src : ps ∈ W_src := ⟨⟨hps'.1, (hO1s ▸ hpC1).1⟩, hps'.2⟩
    have hWsrc_ov : W_src ⊆ opModDomOv O_mid 0 i_m j_m := fun p hp => by
      have hC := hA1.2.1 n1 a1 ▸ hp.1.2
      have h1 : ((p.1.1, p.1.2), (1 : ℂ)) ∈ opModDomOv O_mid 0 i_m j_m := by simpa using hC.1
      simpa using h3b_scale_ov hOmid i_m j_m _ h1 p.2 hp.2
    let W_tgt : Set ((ℂ × ℂ) × ℂ) := {p ∈ opModDomOv O_mid 0 j_m i_m | (p1p1Coord τ σ p.1, p.2) ∈ W_src}
    have hWtgtO : IsOpen W_tgt := by
      rw [isOpen_iff_mem_nhds]; intro p hp
      have hCp : ContinuousAt (fun p' : (ℂ × ℂ) × ℂ => (p1p1Coord τ σ p'.1, p'.2)) p := by
        have h1 : ContinuousAt (fun q : ℂ × ℂ => p1FactorCoord τ.1 σ.1 q.1) p.1 := by
          by_cases he : τ.1 = σ.1; · simpa [p1FactorCoord, he] using continuousAt_fst
          · simp only [p1FactorCoord, he, ↓reduceIte]; exact (continuousAt_inv₀ (hp.1.2.1 he)).comp continuousAt_fst
        have h2 : ContinuousAt (fun q : ℂ × ℂ => p1FactorCoord τ.2 σ.2 q.2) p.1 := by
          by_cases he : τ.2 = σ.2; · simpa [p1FactorCoord, he] using continuousAt_snd
          · simp only [p1FactorCoord, he, ↓reduceIte]; exact (continuousAt_inv₀ (hp.1.2.2.1 he)).comp continuousAt_snd
        exact ((h1.prodMk h2).comp continuousAt_fst).prodMk continuousAt_snd
      filter_upwards [(h3b_ov_open hOmid j_m i_m).mem_nhds hp.1, hCp.eventually (hWsrcO.mem_nhds hp.2)] with p' h1 h2
      exact ⟨h1, h2⟩
    have hWtgtC : ∀ p ∈ W_tgt, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W_tgt := fun p hp =>
      ⟨((hModMid.1 j_m).2 p hp.1.1).1, fun c hc => ⟨h3b_scale_ov hOmid j_m i_m p hp.1 c hc, (hWsrcC _ hp.2).2 c hc⟩⟩
    let q_pt : (ℂ × ℂ) × ℂ := (p1p1Coord σ τ ps.1, ps.2)
    have hq_tgt : q_pt ∈ W_tgt := ⟨h3b_ov_flip hOmid i_m j_m ps (hWsrc_ov hps_src), by dsimp only [q_pt, σ, τ]; simpa [h3b_cinv] using hps_src⟩
    have hq_mid : q_pt ∈ h1SymbolCone (old_mid.atlas.V a1) := by
      have hC := hA1.2.1 n1 a1 ▸ (hO1s ▸ hpC1).1
      exact ⟨by simpa [q_pt, h1ProjectiveAngleV1] using hC.2, hps'.2⟩
    have hPair : OpModOvPair O_mid 0 i_m j_m W_tgt W_src :=
      ⟨hWtgtO, hWtgtC, fun p hp => hp.1, hWsrcO, hWsrcC, hWsrc_ov,
       fun p hp => ⟨h3b_ov_flip hOmid i_m j_m p (hWsrc_ov hp), by dsimp only [σ, τ]; simpa [h3b_cinv] using hp⟩⟩
    have hPairFlip : OpModOvPair O_mid 0 j_m i_m W_src W_tgt :=
      ⟨hWsrcO, hWsrcC, hWsrc_ov, hWtgtO, hWtgtC, fun p hp => hp.1, fun p hp => hp.2⟩
    have hv_src : opModIsAnalytic 0 W_src v := by
      have hSub : opModToH3Set W_src ⊆ opModToH3Set (h1SymbolCone Vs') := fun qt hqt => ⟨hqt.1.1, hqt.2⟩
      have hOpenH3 : IsOpen (opModToH3Set W_src) := hWsrcO.preimage
        (Continuous.prodMk (Continuous.prodMk ((continuous_apply 0).comp continuous_fst) ((continuous_apply 1).comp continuous_fst)) continuous_snd)
      exact ⟨fun d hd pt' hpt' => hv'.1 d hd pt' ⟨hpt'.1.1, hpt'.2⟩, hOpenH3,
        fun qt hqt s hs => ⟨hqt.1, mul_ne_zero hs hqt.2⟩, fun qt hqt => hqt.2,
        fun r => ⟨(hv'.2.2.2.2.1 r).1.mono hSub, fun qt hqt s hs => (hv'.2.2.2.2.1 r).2 qt (hSub hqt) s hs⟩,
        fun K hK hKsub => hv'.2.2.2.2.2 K hK (hKsub.trans hSub)⟩
    rcases hModMid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i_m j_m with ⟨inv, hInvAll⟩
    rcases hInvAll W_tgt W_src hPair hPairFlip with ⟨_, _, _, hInvAn, _, hInvEq⟩
    let v_mid : OpModSec := inv v
    have hv_mid : opModIsAnalytic 0 W_tgt v_mid := hInvAn 0 v hv_src
    have hv_back : opModIsAnalytic 0 W_src (O_mid.tauMod 0 i_m j_m v_mid) :=
      (hModMid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i_m j_m W_tgt W_src hPair).2.2.2 0 v_mid hv_mid
    have hEqMid : opModEqOn W_src (O_mid.tauMod 0 i_m j_m v_mid) v := hInvEq 0 v hv_src
    have hLmid : OpModDomLiftsInto O_mid 0 j_m (O_mid.UOp j_m) W_tgt :=
      ⟨(hOmid.1.1 j_m).1, (hOmid.1.1 j_m).2, Subset.rfl, hWtgtO, hWtgtC,
       fun p hp => hp.1.1, fun p hp => ⟨((hModMid.2.1 j_m p.1 p.2).mp hp.1.1).2, hModMid.2.2.1 j_m p hp.1.1⟩⟩
    let w_mid : H1RootGermRepV1 O_mid 0 j_m q_pt := ⟨O_mid.UOp j_m, W_tgt, hLmid, hq_tgt, ⟨v_mid, hv_mid⟩⟩
    have hCi_m : C1.index (n1, a1) = i_m := hA1.1 n1 a1
    have hLsrc : OpModDomLiftsInto O_mid 0 (C1.index (n1, a1)) (O_mid.UOp (C1.index (n1, a1))) W_src :=
      ⟨(hOmid.1.1 _).1, (hOmid.1.1 _).2, Subset.rfl, hWsrcO, hWsrcC,
       fun p hp => hCi_m.symm ▸ (hWsrc_ov hp).1,
       fun p hp => ⟨((hModMid.2.1 _ p.1 p.2).mp (hCi_m.symm ▸ (hWsrc_ov hp).1)).2,
         hModMid.2.2.1 _ p (hCi_m.symm ▸ (hWsrc_ov hp).1)⟩⟩
    let w_back : H1RootGermRepV1 O_mid 0 (C1.index (n1, a1)) ps :=
      ⟨O_mid.UOp (C1.index (n1, a1)), W_src, hLsrc, hps_src, ⟨O_mid.tauMod 0 i_m j_m v_mid, hv_back⟩⟩
    have hQuotEq : (Quot.mk (H1RootGermRelV1 (O := O_mid) (x := 0) (i := C1.index (n1, a1)) (p := ps))
        ⟨w1.U, w1.W, hO1s ▸ L_C1, w1.at_point, w1.rep⟩) =
        Quot.mk _ w_back := by
      have hLs0 : OpModDomLiftsInto O_mid 0 (C1.index (n1, a1)) w1.U W_src :=
        ⟨(hO1s ▸ L_C1).1, (hO1s ▸ L_C1).2.1, (hO1s ▸ L_C1).2.2.1, hWsrcO, hWsrcC,
         fun p hp => (hO1s ▸ L_C1).2.2.2.2.2.1 (hw1_W ▸ ⟨hp.1.1, hp.2⟩),
         fun p hp => (hO1s ▸ L_C1).2.2.2.2.2.2 p (hw1_W ▸ ⟨hp.1.1, hp.2⟩)⟩
      exact Quot.sound ⟨w1.U, W_src, hLs0, hps_src, Subset.rfl, (hO1s ▸ L_C1).2.2.1,
        fun p hp => hw1_W ▸ ⟨hp.1.1, hp.2⟩, Subset.rfl, ⟨v, hv_src⟩, ⟨v, hv_src⟩,
        fun d pt' hpt' => by rw [hw1_val], fun d pt' hpt' => hEqMid d pt' hpt', rfl⟩
    have hStep1 : h1GermAngularReadV1 (Cs1.line s1) 0 hs1X ps hp1 (Quot.mk _ w1) =
        O_mid.rootTrans i_m j_m 0 σ.1 σ.2 ps.1 *
          h1GermAngularReadV1 (old_mid.atlas.line a1) 0 h0Xa1 q_pt hq_mid (Quot.mk _ w_mid) := by
      rw [hC1_at, hQuotEq]
      exact hA1.2.2.2.2.2.2 n1 a1 0 (hO1s ▸ hsC1) ps q_pt (hO1s ▸ hpC1) hq_mid h0Xa1 rfl w_mid w_back rfl
    have hIdxEq : r1 (Cs2.index s2) = i_m := (congrArg r1 hIdx).trans hIeq.symm
    have hTauNear : opModEqOn W_src (O_mid.tauMod 0 i_m j_m v_mid) (O₁.tauMod 0 (b_mid i_m) (b_mid j_m) v_mid) :=
      (h3b_near0 hRmid).self_of_nhds.2.2.2.2.1 i_m j_m W_tgt W_src 0 v_mid hPair hv_mid
    have hStep2 := hCoverAnc.2.2.2.2.2.2.2 hO₁ (h3b_sky0 hO₁) oldS hAm hSameM hIdxM hA2 hSame2 hIdx2
      h0Xa1 hs2X hq_mid hp2
      ⟨by dsimp [Function.comp]; rw [hIdxEq, ← (hRmid.1 i_m).1, ← (hRmid.1 j_m).1], rfl⟩
      w_mid ⟨Us, _, hLs', hps', ⟨v, hv'⟩⟩
      ⟨W_src, hWsrcO, hWsrcC, hps_src, fun p hp => ⟨hp.1.1, hp.2⟩,
        fun p hp => by dsimp [Function.comp]; rw [hIdxEq]; exact h3b_dom_sub hO₁ hRmid i_m j_m p (hWsrc_ov hp),
        fun p hp => by dsimp [Function.comp]; rw [hIdxEq, ← (hRmid.1 i_m).1, ← (hRmid.1 j_m).1]; exact hPair.2.2.2.2.2.2 p hp,
        fun d pt' hpt' => by dsimp [Function.comp]; rw [hIdxEq]; exact (hEqMid d pt' hpt').symm.trans (hTauNear d pt' hpt')⟩
    rw [hStep1, hStep2]
    congr 1; dsimp only [Function.comp, σ, τ]; rw [hIdxEq, ← (hRmid.1 i_m).1, hRmid.2.2.2.2.2.2.2.2.2.2.2.2.1]
  exact hMain N_mid hKeep hAtlas hAncMid

/-! ### Section 2: Assembly -/

theorem S_j_6e_h3b3_moving_comp_props_and_root_swap_v1_v1
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hGluing : T_h_4c2c_fixed_slice_designated_root_gluing_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hh3b1 : T_j_6e_h3b1_guarded_ref_restr_and_assoc_v1) :
    T_j_6e_h3b3_moving_comp_props_and_root_swap_v1 :=
  ⟨fun hC2 hM1 hM2 hU1 hU2 => h3b_comp_map_unit hC2 hM1 hM2 hU1 hU2,
   fun hC1 hC2 hC3 hArr hTo hCov => h3b_comp_right_props hC1 hC2 hC3 hArr hTo hCov,
   fun hC2 hC3 h12 h12b h23 => h3b_comp_left_props hC2 hC3 h12 h12b h23,
   fun hC1 hC2 hC3 hA1 hA1' h23 hb23 hCov hEq => h3b_germ_right hAffGerm hC1 hC2 hC3 hA1 hA1' h23 hb23 hCov hEq,
   fun oldS Cs1 Cs2 Ct hO1 hO1' hO2' hR1 hSky2' hA1 hA2 hS2 hST hF2 hFT hc =>
     h3b_swap_src_root hGluing hCoverAnc hh3b1 oldS Cs1 Cs2 Ct hO1 hO1' hO2' hR1 hSky2' hA1 hA2 hS2 hST hF2 hFT hc,
   fun old N hO hO' hRef hStd hAnc => h3b3_ref_orig_root old N hO hO' hRef hStd hAnc,
   fun oldS N_mid old_mid Cs1 Cs2 Ct hO1 hOmid hO1' hO2' hRmid hR1 hSky2' hKeep hAtlas hAncMid hAnc1 hAnc2 hS2 hST hF2 hFT hc =>
     h3b_swap_src_root_nested hGluing hCoverAnc hh3b1 oldS N_mid old_mid Cs1 Cs2 Ct hO1 hOmid hO1' hO2' hRmid hR1 hSky2' hKeep hAtlas hAncMid hAnc1 hAnc2 hS2 hST hF2 hFT hc⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
