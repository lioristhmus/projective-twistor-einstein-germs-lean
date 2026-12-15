module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b1a_moving_right_assoc_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma h3b1_same_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p : ι × P9Pt} (hp : p.2 ∈ U p.1) :
    AtlasSame O φ p p := ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩

private lemma h3b1_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h3b1_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨h.1, by rw [← h.2, h1.2, h2.2]⟩

private lemma h3b1_in_coord {ι : Type} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    {p : ι × P9Pt} {i : ι} (h : AtlasInChart O p i) : AtlasSame O φ p (i, atlasCoord φ p i) := ⟨h, rfl⟩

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

private lemma h3b1_comp_shift {ι₁ ι₂ ι₃ : Type} (C₂ : CalibratedAffineTuple ι₂)
    (h12 : CalibratedAffineHom ι₁ ι₂) (h23 : CalibratedAffineHom ι₂ ι₃) (i : ι₁) (k : ι₃) (y : P9Pt)
    (hEx : ∃ j, AtlasInChart C₂.O (h12.f (i, y)) j ∧ atlasCoord C₂.phi (h12.f (i, y)) j ∈ h23.Vsrc j) :
    (h4CompAffHom C₂ h12 h23).shift i k y =
      (h23.unit hEx.choose k (atlasCoord C₂.phi (h12.f (i, y)) hEx.choose))⁻¹ * h12.shift i hEx.choose y +
        h23.shift hEx.choose k (atlasCoord C₂.phi (h12.f (i, y)) hEx.choose) := by
  dsimp only [h4CompAffHom]; split_ifs; rfl

private lemma h3b1_comp_assoc_moving_right {Λ : ℂ} {ι₁ ι₂ ι₃ ι₄ : Type}
    {C₁ : CalibratedAffineTuple ι₁} {C₂ : CalibratedAffineTuple ι₂}
    {C₃ : CalibratedAffineTuple ι₃} {C₄ : CalibratedAffineTuple ι₄}
    {h12 : CalibratedAffineHom ι₁ ι₂} {h23 : CalibratedAffineHom ι₂ ι₃}
    {h34 : CalibratedAffineHom ι₃ ι₄}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point} {s : FullSpinGroup.Spin}
    (hC₁ : IsCalibratedAffineObject Λ C₁) (hC₂ : IsCalibratedAffineObject Λ C₂)
    (hC₃ : IsCalibratedAffineObject Λ C₃) (hC₄ : IsCalibratedAffineObject Λ C₄)
    (hb12 : h12.base = id) (hh12 : IsCalibratedAffineComparison C₁ C₂ h12)
    (hh23 : IsCalibratedAffinePhysicalArrow C₂ C₃ ρ E φ ψ h23 s)
    (_hb34 : h34.base = id) (hh34 : IsCalibratedAffineComparison C₃ C₄ h34)
    (hCov34 : ∀ a b z j, AtlasInChart C₃.O (C₃.Q (h23.base 0) a b z) j →
      atlasCoord C₃.phi (C₃.Q (h23.base 0) a b z) j ∈ h34.Vsrc j) :
    CalibratedAffineComparisonGermEq C₁ C₄
      (h4CompAffHom C₂ h12 (h4CompAffHom C₃ h23 h34))
      (h4CompAffHom C₃ (h4CompAffHom C₂ h12 h23) h34) := by
  have hA1 := hC₁.1.1; have hA2 := hC₂.1.1; have hA3 := hC₃.1.1; have hA4 := hC₄.1.1
  let h24 := h4CompAffHom C₃ h23 h34
  let h13 := h4CompAffHom C₂ h12 h23
  let hL := h4CompAffHom C₂ h12 h24
  let hR := h4CompAffHom C₃ h13 h34
  have hBaseEq : hL.base =ᶠ[𝓝 (0 : MPt)] hR.base := by
    have : hL.base = hR.base := by
      funext x; change h34.base (h23.base (h12.base x)) = h34.base (h23.base (h12.base x)); rfl
    exact Filter.EventuallyEq.of_eq this
  -- Open neighborhood W of C₁.Q 0 inside both hL.Vsrc and hR.Vsrc.
  have hMapOpen : ∀ {α β : Type} {U2 : β → Set P9Pt} {O1 : α → α → Set P9Pt} {O2 : β → β → Set P9Pt}
      {φ1 : α → α → P9Pt → P9Pt} {φ2 : β → β → P9Pt → P9Pt}
      {V1 : α → Set P9Pt} {V2 : β → Set P9Pt} {f : α × P9Pt → β × P9Pt},
      IsHoloAtlas 5 U2 O2 φ2 → (∀ i, IsOpen (V1 i)) → (∀ j, IsOpen (V2 j)) →
      IsAtlasMapOn O1 φ1 O2 φ2 V1 f → ∀ i, IsOpen {y ∈ V1 i | AtlasIn O2 φ2 V2 (f (i, y))} := by
    intro α β U2 O1 O2 φ1 φ2 V1 V2 f hA hV1 hV2 hM i
    refine isOpen_iff_mem_nhds.mpr fun y ⟨hyV, q, hqS, hq2⟩ => ?_
    rcases hM.2 (i, y) hyV with ⟨j0, hIn0, hDiff⟩
    have hCont0 := hDiff.continuousAt
    have hInO : atlasCoord φ2 (f (i, y)) j0 ∈ O2 j0 q.1 :=
      (h3b1_same_trans hA (h3b1_same_symm hA (h3b1_in_coord hIn0.self_of_nhds)) hqS).1
    have hPhiEq : φ2 j0 q.1 (atlasCoord φ2 (f (i, y)) j0) = q.2 :=
      (h3b1_same_trans hA (h3b1_same_symm hA (h3b1_in_coord hIn0.self_of_nhds)) hqS).2
    have hComp : ContinuousAt (fun y' => φ2 j0 q.1 (atlasCoord φ2 (f (i, y')) j0)) y :=
      ContinuousAt.comp (g := φ2 j0 q.1) (f := fun y' => atlasCoord φ2 (f (i, y')) j0)
        ((hA.2.2.2.1 j0 q.1).continuousOn.continuousAt ((hA.2.1 j0 q.1).1.mem_nhds hInO)) hCont0
    have hEv := Filter.Eventually.and ((hV1 i).mem_nhds hyV)
      (Filter.Eventually.and hIn0
        (Filter.Eventually.and (hCont0.preimage_mem_nhds ((hA.2.1 j0 q.1).1.mem_nhds hInO))
          (hComp.preimage_mem_nhds ((hV2 q.1).mem_nhds (hPhiEq.symm ▸ hq2)))))
    exact hEv.mono fun y' ⟨hy', h0', hO', h2'⟩ =>
      ⟨hy', (q.1, φ2 j0 q.1 (atlasCoord φ2 (f (i, y')) j0)),
        h3b1_same_trans hA (h3b1_in_coord h0') ⟨hO', rfl⟩, h2'⟩
  let V2_good : ι₂ → Set P9Pt := fun j => {w ∈ h23.Vsrc j | AtlasIn C₃.O C₃.phi h34.Vsrc (h23.f (j, w))}
  have hV2o : ∀ j, IsOpen (V2_good j) :=
    hMapOpen hA3 (fun j => (hh23.2.2.2.2.1.1 j).1) (fun k => (hh34.2.2.2.1.1 k).1) hh23.2.2.2.2.2.2.1
  let W : ι₁ → Set P9Pt := fun i => {y ∈ h12.Vsrc i | AtlasIn C₂.O C₂.phi V2_good (h12.f (i, y))}
  have hWo : ∀ i, IsOpen (W i) := hMapOpen hA2 (fun i => (hh12.2.2.2.1.1 i).1) hV2o hh12.2.2.2.2.2.1
  have hWsub : ∀ i, W i ⊆ C₁.U i := fun i _ hy => (hh12.2.2.2.1.1 i).2 hy.1
  have hWnb : IsAtlasNbhd C₁.U C₁.O C₁.phi W {p | ∃ a b z, p = C₁.Q 0 a b z} := by
    refine ⟨fun i => ⟨hWo i, hWsub i⟩, ?_⟩
    rintro p ⟨a, b, z, rfl⟩
    rcases hh12.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨r1, r2, hr⟩
    rcases (hr a b z).1 with ⟨p0, hp0S, hp0V, hp0F⟩
    rw [hb12, id_eq] at hp0F
    let a1 := (r1 a z.1).1; let b1 := (r2 b z.2).1; let z1 := ((r1 a z.1).2, (r2 b z.2).2)
    rcases hh23.2.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨r1', r2', hr'⟩
    rcases (hr' a1 b1 z1).1 with ⟨q0, hq0S, hq0V, hq0F⟩
    let a2 := (r1' a1 z1.1).1; let b2 := (r2' b1 z1.2).1; let z2 := ((r1' a1 z1.1).2, (r2' b1 z1.2).2)
    have hIn3 : AtlasInChart C₃.O (C₃.Q (h23.base 0) a2 b2 z2) (C₃.Q (h23.base 0) a2 b2 z2).1 := by
      rcases hh23.2.2.2.2.2.1.2 _ ⟨a2, b2, z2, rfl⟩ with ⟨q, hqS, hqV⟩
      exact (h3b1_same_trans hA3 hqS (h3b1_same_symm hA3 hqS)).1
    have hq0Good : q0.2 ∈ V2_good q0.1 :=
      ⟨hq0V, ((C₃.Q (h23.base 0) a2 b2 z2).1, atlasCoord C₃.phi (C₃.Q (h23.base 0) a2 b2 z2) (C₃.Q (h23.base 0) a2 b2 z2).1),
        h3b1_same_trans hA3 hq0F (h3b1_in_coord hIn3), hCov34 a2 b2 z2 _ hIn3⟩
    exact ⟨p0, hp0S, hp0V, q0, h3b1_same_trans hA2 hp0F hq0S, hq0Good⟩
  have hInLR : ∀ i y, y ∈ W i →
      (∃ j, AtlasInChart C₂.O (h12.f (i, y)) j ∧ atlasCoord C₂.phi (h12.f (i, y)) j ∈ h24.Vsrc j) ∧
      (∃ j, AtlasInChart C₂.O (h12.f (i, y)) j ∧ atlasCoord C₂.phi (h12.f (i, y)) j ∈ h23.Vsrc j) ∧
      (∃ k, AtlasInChart C₃.O (h13.f (i, y)) k ∧ atlasCoord C₃.phi (h13.f (i, y)) k ∈ h34.Vsrc k) := by
    intro i y ⟨hy12, ⟨j0, w0⟩, hS2, hw23, ⟨k0, u0⟩, hS3, hu34⟩
    have hEx2 : ∃ j, AtlasInChart C₂.O (h12.f (i, y)) j ∧ atlasCoord C₂.phi (h12.f (i, y)) j ∈ h23.Vsrc j :=
      ⟨j0, hS2.1, by simpa [atlasCoord, hS2.2] using hw23⟩
    have hEx24 : ∃ j, AtlasInChart C₂.O (h12.f (i, y)) j ∧ atlasCoord C₂.phi (h12.f (i, y)) j ∈ h24.Vsrc j :=
      ⟨j0, hS2.1, ⟨by simpa [atlasCoord, hS2.2] using hw23,
        ⟨k0, by show AtlasInChart C₃.O (h23.f (j0, atlasCoord C₂.phi (h12.f (i, y)) j0)) k0; rw [show atlasCoord C₂.phi (h12.f (i, y)) j0 = w0 from hS2.2]; exact hS3.1,
          by show atlasCoord C₃.phi (h23.f (j0, atlasCoord C₂.phi (h12.f (i, y)) j0)) k0 ∈ h34.Vsrc k0; rw [show atlasCoord C₂.phi (h12.f (i, y)) j0 = w0 from hS2.2]; exact (show atlasCoord C₃.phi (h23.f (j0, w0)) k0 = u0 from hS3.2) ▸ hu34⟩⟩⟩
    have hF13 : AtlasSame C₃.O C₃.phi (h13.f (i, y)) (k0, u0) := by
      rw [h3b1_comp_f C₂ h12 h23 (i, y) hEx2]
      exact h3b1_same_trans hA3 (hh23.2.2.2.2.2.2.1.1 _ (j0, w0) hEx2.choose_spec.2 hw23
        (h3b1_same_trans hA2 (h3b1_same_symm hA2 (h3b1_in_coord hEx2.choose_spec.1)) hS2)) hS3
    exact ⟨hEx24, hEx2, ⟨k0, hF13.1, by simpa [atlasCoord, hF13.2] using hu34⟩⟩
  have hPoint : ∀ i y, y ∈ W i →
      y ∈ hL.Vsrc i ∧ y ∈ hR.Vsrc i ∧
      AtlasSame C₄.O C₄.phi (hL.f (i, y)) (hR.f (i, y)) ∧
      ∀ k, AtlasInChart C₄.O (hL.f (i, y)) k → AtlasInChart C₄.O (hR.f (i, y)) k →
        hR.unit i k y = hL.unit i k y ∧ hR.shift i k y = hL.shift i k y := by
    intro i y hyW
    have hy12 : y ∈ h12.Vsrc i := hyW.1
    rcases hInLR i y hyW with ⟨hExL, hExM, hExR⟩
    let jL := hExL.choose; let wL := atlasCoord C₂.phi (h12.f (i, y)) jL
    have hExL2 : ∃ k, AtlasInChart C₃.O (h23.f (jL, wL)) k ∧ atlasCoord C₃.phi (h23.f (jL, wL)) k ∈ h34.Vsrc k :=
      hExL.choose_spec.2.2
    let kL := hExL2.choose; let uL := atlasCoord C₃.phi (h23.f (jL, wL)) kL
    let jM := hExM.choose; let wM := atlasCoord C₂.phi (h12.f (i, y)) jM
    have hF13 : h13.f (i, y) = h23.f (jM, wM) := h3b1_comp_f C₂ h12 h23 (i, y) hExM
    let kR := hExR.choose; let uR := atlasCoord C₃.phi (h13.f (i, y)) kR
    have hS2LM : AtlasSame C₂.O C₂.phi (jL, wL) (jM, wM) :=
      h3b1_same_trans hA2 (h3b1_same_symm hA2 (h3b1_in_coord hExL.choose_spec.1)) (h3b1_in_coord hExM.choose_spec.1)
    have hS3LR : AtlasSame C₃.O C₃.phi (kL, uL) (kR, uR) :=
      h3b1_same_trans hA3 (h3b1_same_symm hA3 (h3b1_in_coord hExL2.choose_spec.1))
        (h3b1_same_trans hA3 (hh23.2.2.2.2.2.2.1.1 (jL, wL) (jM, wM) hExL.choose_spec.2.1 hExM.choose_spec.2 hS2LM)
          (by rw [← hF13]; exact h3b1_in_coord hExR.choose_spec.1))
    have hFL : hL.f (i, y) = h34.f (kL, uL) :=
      (h3b1_comp_f C₂ h12 h24 (i, y) hExL).trans (h3b1_comp_f C₃ h23 h34 (jL, wL) hExL2)
    have hFR : hR.f (i, y) = h34.f (kR, uR) := h3b1_comp_f C₃ h13 h34 (i, y) hExR
    have hSame4 : AtlasSame C₄.O C₄.phi (hL.f (i, y)) (hR.f (i, y)) := by
      rw [hFL, hFR]; exact hh34.2.2.2.2.2.1.1 (kL, uL) (kR, uR) hExL2.choose_spec.2 hExR.choose_spec.2 hS3LR
    refine ⟨⟨hy12, hExL⟩, ⟨⟨hy12, hExM⟩, hExR⟩, hSame4, fun k hInL hInR => ?_⟩
    have hC1 := hh12.2.2.2.2.2.2.2.2.2.2.2.1 i i jL jM y y hy12 hy12
      (h3b1_same_refl hA1 ((hh12.2.2.2.1.1 i).2 hy12)) hExL.choose_spec.1 hExM.choose_spec.1
    have hc1 : C₁.c i i y = 1 := hC₁.1.2.1.1.2.1 i y ((hh12.2.2.2.1.1 i).2 hy12)
    have ha1 : C₁.a i i y = 0 := hC₁.2.2.2.1.2.1 i y ((hh12.2.2.2.1.1 i).2 hy12)
    rw [hc1, mul_one, ha1, mul_zero, zero_add] at hC1
    have hC2 := hh23.2.2.2.2.2.2.2.2.2.2.2.2.1 jL jM kL kR wL wM hExL.choose_spec.2.1 hExM.choose_spec.2 hS2LM
      hExL2.choose_spec.1 (hF13 ▸ hExR.choose_spec.1)
    have hC3 := hh34.2.2.2.2.2.2.2.2.2.2.2.1 kL kR k k uL uR hExL2.choose_spec.2 hExR.choose_spec.2 hS3LR
      (hFL ▸ hInL) (hFR ▸ hInR)
    have hc4 : C₄.c k k (atlasCoord C₄.phi (h34.f (kL, uL)) k) = 1 :=
      hC₄.1.2.1.1.2.1 k _ ((hA4.2.1 k _).2 (hA4.2.2.2.2.1 _ k (hFL ▸ hInL)))
    have ha4 : C₄.a k k (atlasCoord C₄.phi (h34.f (kL, uL)) k) = 0 :=
      hC₄.2.2.2.1.2.1 k _ ((hA4.2.1 k _).2 (hA4.2.2.2.2.1 _ k (hFL ▸ hInL)))
    dsimp only at hC3; rw [hc4, one_mul, inv_one, one_mul, ha4, add_zero] at hC3
    have hUL : hL.unit i k y = (h34.unit kL k uL * h23.unit jL kL wL) * h12.unit i jL y := by
      rw [h3b1_comp_unit C₂ h12 h24 i k y hExL, h3b1_comp_unit C₃ h23 h34 jL k wL hExL2]
    have hUR : hR.unit i k y = h34.unit kR k uR * (h23.unit jM kR wM * h12.unit i jM y) := by
      rw [h3b1_comp_unit C₃ h13 h34 i k y hExR, h3b1_comp_unit C₂ h12 h23 i kR y hExM]
    have hSL : hL.shift i k y = (h34.unit kL k uL * h23.unit jL kL wL)⁻¹ * h12.shift i jL y +
        ((h34.unit kL k uL)⁻¹ * h23.shift jL kL wL + h34.shift kL k uL) := by
      rw [h3b1_comp_shift C₂ h12 h24 i k y hExL, h3b1_comp_unit C₃ h23 h34 jL k wL hExL2,
          h3b1_comp_shift C₃ h23 h34 jL k wL hExL2]
    have hSR : hR.shift i k y = (h34.unit kR k uR)⁻¹ *
        ((h23.unit jM kR wM)⁻¹ * h12.shift i jM y + h23.shift jM kR wM) + h34.shift kR k uR := by
      rw [h3b1_comp_shift C₃ h13 h34 i k y hExR, h3b1_comp_shift C₂ h12 h23 i kR y hExM]
    have hU : hR.unit i k y = hL.unit i k y := by
      rw [hUR, hUL]
      calc h34.unit kR k uR * (h23.unit jM kR wM * h12.unit i jM y)
          = h34.unit kR k uR * ((h23.unit jM kR wM * C₂.c jL jM wL) * h12.unit i jL y) := by rw [hC1.1]; ring
        _ = (h34.unit kR k uR * C₃.c kL kR uL) * (h23.unit jL kL wL * h12.unit i jL y) := by rw [hC2.1]; ring
        _ = (h34.unit kL k uL * h23.unit jL kL wL) * h12.unit i jL y := by rw [hC3.1]; ring
    have hN3L := (hh34.2.2.2.2.2.2.2.2.2.2.1 kL uL k hExL2.choose_spec.2 (hFL ▸ hInL)).1
    have hN3R := (hh34.2.2.2.2.2.2.2.2.2.2.1 kR uR k hExR.choose_spec.2 (hFR ▸ hInR)).1
    have hN2L := (hh23.2.2.2.2.2.2.2.2.2.2.2.1 jL wL kL hExL.choose_spec.2.1 hExL2.choose_spec.1).1
    have hN2R := (hh23.2.2.2.2.2.2.2.2.2.2.2.1 jM wM kR hExM.choose_spec.2 (hF13 ▸ hExR.choose_spec.1)).1
    have hP1 : (h34.unit kR k uR)⁻¹ * (h23.unit jM kR wM)⁻¹ =
        (h34.unit kL k uL)⁻¹ * (h23.unit jL kL wL)⁻¹ * C₂.c jL jM wL := by
      have hPr : (h34.unit kR k uR * h23.unit jM kR wM) * C₂.c jL jM wL = h34.unit kL k uL * h23.unit jL kL wL := by
        rw [mul_assoc, hC2.1, ← mul_assoc, hC3.1]
      field_simp [hN3L, hN3R, hN2L, hN2R]; linear_combination -hPr
    have hP2 : (h34.unit kR k uR)⁻¹ * (C₃.c kL kR uL)⁻¹ = (h34.unit kL k uL)⁻¹ := by
      rw [← mul_inv, hC3.1]
    have hc2Nz : C₂.c jL jM wL ≠ 0 := by
      intro h0; have h1 := hC₂.1.2.1.1.2.2 jL jM jL wL hS2LM.1 (hA2.2.2.2.2.1 _ _ hS2LM.1)
      have h2 : C₂.c jL jL wL = 1 := hC₂.1.2.1.1.2.1 jL wL ((hA2.2.1 _ _).2 hS2LM.1)
      rw [h0, mul_zero, h2] at h1; exact one_ne_zero h1.symm
    refine ⟨hU, ?_⟩
    rw [hSR, hSL]
    calc (h34.unit kR k uR)⁻¹ * ((h23.unit jM kR wM)⁻¹ * h12.shift i jM y + h23.shift jM kR wM) + h34.shift kR k uR
        = ((h34.unit kR k uR)⁻¹ * (h23.unit jM kR wM)⁻¹) * ((C₂.c jL jM wL)⁻¹ * h12.shift i jL y + C₂.a jL jM wL) +
          (h34.unit kR k uR)⁻¹ * h23.shift jM kR wM + h34.shift kR k uR := by rw [← hC1.2]; ring
      _ = ((h34.unit kL k uL)⁻¹ * (h23.unit jL kL wL)⁻¹ * C₂.c jL jM wL) * (C₂.c jL jM wL)⁻¹ * h12.shift i jL y +
          (h34.unit kR k uR)⁻¹ * ((h23.unit jM kR wM)⁻¹ * C₂.a jL jM wL + h23.shift jM kR wM) + h34.shift kR k uR := by
            linear_combination ((C₂.c jL jM wL)⁻¹ * h12.shift i jL y) * hP1
      _ = (h34.unit kL k uL * h23.unit jL kL wL)⁻¹ * h12.shift i jL y +
          (h34.unit kR k uR)⁻¹ * ((C₃.c kL kR uL)⁻¹ * h23.shift jL kL wL + C₃.a kL kR uL) + h34.shift kR k uR := by
            rw [hC2.2, mul_inv]; field_simp [hc2Nz, hN3L, hN2L]; ring
      _ = (h34.unit kL k uL * h23.unit jL kL wL)⁻¹ * h12.shift i jL y +
          (((h34.unit kR k uR)⁻¹ * (C₃.c kL kR uL)⁻¹) * h23.shift jL kL wL +
            ((h34.unit kR k uR)⁻¹ * C₃.a kL kR uL + h34.shift kR k uR)) := by ring
      _ = (h34.unit kL k uL * h23.unit jL kL wL)⁻¹ * h12.shift i jL y +
          ((h34.unit kL k uL)⁻¹ * h23.shift jL kL wL + h34.shift kL k uL) := by rw [hP2, hC3.2]
  -- Helper: cocycle law of hR on two equivalent points (i1, y1) ~ (i2, y2).
  have hRCoc : ∀ i1 i2 k y1 y2, y1 ∈ hR.Vsrc i1 → y2 ∈ hR.Vsrc i2 →
      AtlasSame C₁.O C₁.phi (i1, y1) (i2, y2) →
      AtlasInChart C₄.O (hR.f (i1, y1)) k → AtlasInChart C₄.O (hR.f (i2, y2)) k →
      hR.unit i2 k y2 * C₁.c i1 i2 y1 = hR.unit i1 k y1 ∧
      (hR.unit i2 k y2)⁻¹ * C₁.a i1 i2 y1 + hR.shift i2 k y2 = hR.shift i1 k y1 := by
    intro i1 i2 k y1 y2 ⟨⟨hy1, hEx1a⟩, hEx2a⟩ ⟨⟨hy2, hEx1b⟩, hEx2b⟩ hS hIna hInb
    let j1a := hEx1a.choose; let w1a := atlasCoord C₂.phi (h12.f (i1, y1)) j1a
    let j1b := hEx1b.choose; let w1b := atlasCoord C₂.phi (h12.f (i2, y2)) j1b
    let k1a := hEx2a.choose; let u1a := atlasCoord C₃.phi (h13.f (i1, y1)) k1a
    let k1b := hEx2b.choose; let u1b := atlasCoord C₃.phi (h13.f (i2, y2)) k1b
    have hF13a : h13.f (i1, y1) = h23.f (j1a, w1a) := h3b1_comp_f C₂ h12 h23 (i1, y1) hEx1a
    have hF13b : h13.f (i2, y2) = h23.f (j1b, w1b) := h3b1_comp_f C₂ h12 h23 (i2, y2) hEx1b
    have hFRa : hR.f (i1, y1) = h34.f (k1a, u1a) := h3b1_comp_f C₃ h13 h34 (i1, y1) hEx2a
    have hFRb : hR.f (i2, y2) = h34.f (k1b, u1b) := h3b1_comp_f C₃ h13 h34 (i2, y2) hEx2b
    have hC1 := hh12.2.2.2.2.2.2.2.2.2.2.2.1 i1 i2 j1a j1b y1 y2 hy1 hy2 hS hEx1a.choose_spec.1 hEx1b.choose_spec.1
    have hS2 : AtlasSame C₂.O C₂.phi (j1a, w1a) (j1b, w1b) :=
      h3b1_same_trans hA2 (h3b1_same_symm hA2 (h3b1_in_coord hEx1a.choose_spec.1))
        (h3b1_same_trans hA2 (hh12.2.2.2.2.2.1.1 (i1, y1) (i2, y2) hy1 hy2 hS) (h3b1_in_coord hEx1b.choose_spec.1))
    have hC2 := hh23.2.2.2.2.2.2.2.2.2.2.2.2.1 j1a j1b k1a k1b w1a w1b hEx1a.choose_spec.2 hEx1b.choose_spec.2 hS2
      (hF13a ▸ hEx2a.choose_spec.1) (hF13b ▸ hEx2b.choose_spec.1)
    have hS3 : AtlasSame C₃.O C₃.phi (k1a, u1a) (k1b, u1b) :=
      h3b1_same_trans hA3 (h3b1_same_symm hA3 (by rw [← hF13a]; exact h3b1_in_coord hEx2a.choose_spec.1))
        (h3b1_same_trans hA3 (hh23.2.2.2.2.2.2.1.1 (j1a, w1a) (j1b, w1b) hEx1a.choose_spec.2 hEx1b.choose_spec.2 hS2)
          (by rw [← hF13b]; exact h3b1_in_coord hEx2b.choose_spec.1))
    have hC3 := hh34.2.2.2.2.2.2.2.2.2.2.2.1 k1a k1b k k u1a u1b hEx2a.choose_spec.2 hEx2b.choose_spec.2 hS3
      (hFRa ▸ hIna) (hFRb ▸ hInb)
    have hck : C₄.c k k (atlasCoord C₄.phi (h34.f (k1a, u1a)) k) = 1 :=
      hC₄.1.2.1.1.2.1 k _ ((hA4.2.1 k _).2 (hA4.2.2.2.2.1 _ k (hFRa ▸ hIna)))
    have hak : C₄.a k k (atlasCoord C₄.phi (h34.f (k1a, u1a)) k) = 0 :=
      hC₄.2.2.2.1.2.1 k _ ((hA4.2.1 k _).2 (hA4.2.2.2.2.1 _ k (hFRa ▸ hIna)))
    have hu1aEq : atlasCoord C₃.phi (h23.f (j1a, w1a)) k1a = u1a := by simp [u1a, hF13a]
    rw [hu1aEq] at hC2; dsimp only at hC3; rw [hck, one_mul, inv_one, one_mul, hak, add_zero] at hC3
    have hRU : ∀ (u : ι₁) (v : P9Pt)
        (h1 : ∃ j, AtlasInChart C₂.O (h12.f (u, v)) j ∧ atlasCoord C₂.phi (h12.f (u, v)) j ∈ h23.Vsrc j)
        (h2 : ∃ l, AtlasInChart C₃.O (h13.f (u, v)) l ∧ atlasCoord C₃.phi (h13.f (u, v)) l ∈ h34.Vsrc l),
        hR.unit u k v = h34.unit h2.choose k (atlasCoord C₃.phi (h13.f (u, v)) h2.choose) *
          (h23.unit h1.choose h2.choose (atlasCoord C₂.phi (h12.f (u, v)) h1.choose) * h12.unit u h1.choose v) ∧
        hR.shift u k v = (h34.unit h2.choose k (atlasCoord C₃.phi (h13.f (u, v)) h2.choose))⁻¹ *
          ((h23.unit h1.choose h2.choose (atlasCoord C₂.phi (h12.f (u, v)) h1.choose))⁻¹ * h12.shift u h1.choose v +
            h23.shift h1.choose h2.choose (atlasCoord C₂.phi (h12.f (u, v)) h1.choose)) +
          h34.shift h2.choose k (atlasCoord C₃.phi (h13.f (u, v)) h2.choose) := fun u v h1 h2 => by
      refine ⟨by rw [h3b1_comp_unit C₃ h13 h34 u k v h2, h3b1_comp_unit C₂ h12 h23 u h2.choose v h1],
        by rw [h3b1_comp_shift C₃ h13 h34 u k v h2, h3b1_comp_shift C₂ h12 h23 u h2.choose v h1]⟩
    rw [(hRU i1 y1 hEx1a hEx2a).1, (hRU i2 y2 hEx1b hEx2b).1, (hRU i1 y1 hEx1a hEx2a).2, (hRU i2 y2 hEx1b hEx2b).2]
    have hU : (h34.unit k1b k u1b * (h23.unit j1b k1b w1b * h12.unit i2 j1b y2)) * C₁.c i1 i2 y1 =
        h34.unit k1a k u1a * (h23.unit j1a k1a w1a * h12.unit i1 j1a y1) := by
      calc _ = h34.unit k1b k u1b * (h23.unit j1b k1b w1b * (h12.unit i2 j1b y2 * C₁.c i1 i2 y1)) := by ring
        _ = h34.unit k1b k u1b * ((h23.unit j1b k1b w1b * C₂.c j1a j1b w1a) * h12.unit i1 j1a y1) := by rw [hC1.1]; ring
        _ = (h34.unit k1b k u1b * C₃.c k1a k1b u1a) * (h23.unit j1a k1a w1a * h12.unit i1 j1a y1) := by rw [hC2.1]; ring
        _ = _ := by rw [hC3.1]
    have hN1 := (hh34.2.2.2.2.2.2.2.2.2.2.1 k1b u1b k hEx2b.choose_spec.2 (hFRb ▸ hInb)).1
    have hN2 := (hh23.2.2.2.2.2.2.2.2.2.2.2.1 j1b w1b k1b hEx1b.choose_spec.2 (hF13b ▸ hEx2b.choose_spec.1)).1
    have hN3 := (hh34.2.2.2.2.2.2.2.2.2.2.1 k1a u1a k hEx2a.choose_spec.2 (hFRa ▸ hIna)).1
    have hN4 := (hh23.2.2.2.2.2.2.2.2.2.2.2.1 j1a w1a k1a hEx1a.choose_spec.2 (hF13a ▸ hEx2a.choose_spec.1)).1
    have hP1 : (h34.unit k1b k u1b)⁻¹ * (h23.unit j1b k1b w1b)⁻¹ =
        (h34.unit k1a k u1a)⁻¹ * (h23.unit j1a k1a w1a)⁻¹ * C₂.c j1a j1b w1a := by
      have hPr : (h34.unit k1b k u1b * h23.unit j1b k1b w1b) * C₂.c j1a j1b w1a = h34.unit k1a k u1a * h23.unit j1a k1a w1a := by
        rw [mul_assoc, hC2.1, ← mul_assoc, hC3.1]
      field_simp [hN1, hN2, hN3, hN4]; linear_combination -hPr
    have hP2 : (h34.unit k1b k u1b)⁻¹ * (C₃.c k1a k1b u1a)⁻¹ = (h34.unit k1a k u1a)⁻¹ := by
      rw [← mul_inv, hC3.1]
    have hc2Nz : C₂.c j1a j1b w1a ≠ 0 := by
      intro h0; have h1 := hC₂.1.2.1.1.2.2 j1a j1b j1a w1a hS2.1 (hA2.2.2.2.2.1 _ _ hS2.1)
      have h2 : C₂.c j1a j1a w1a = 1 := hC₂.1.2.1.1.2.1 j1a w1a ((hA2.2.1 _ _).2 hS2.1)
      rw [h0, mul_zero, h2] at h1; exact one_ne_zero h1.symm
    refine ⟨hU, ?_⟩
    calc (h34.unit k1b k u1b * (h23.unit j1b k1b w1b * h12.unit i2 j1b y2))⁻¹ * C₁.a i1 i2 y1 +
          ((h34.unit k1b k u1b)⁻¹ * ((h23.unit j1b k1b w1b)⁻¹ * h12.shift i2 j1b y2 + h23.shift j1b k1b w1b) + h34.shift k1b k u1b)
        = (h34.unit k1b k u1b)⁻¹ * (h23.unit j1b k1b w1b)⁻¹ *
            ((h12.unit i2 j1b y2)⁻¹ * C₁.a i1 i2 y1 + h12.shift i2 j1b y2) +
          (h34.unit k1b k u1b)⁻¹ * h23.shift j1b k1b w1b + h34.shift k1b k u1b := by rw [mul_inv, mul_inv]; ring
      _ = ((h34.unit k1a k u1a)⁻¹ * (h23.unit j1a k1a w1a)⁻¹ * C₂.c j1a j1b w1a) * (C₂.c j1a j1b w1a)⁻¹ * h12.shift i1 j1a y1 +
          (h34.unit k1b k u1b)⁻¹ * ((h23.unit j1b k1b w1b)⁻¹ * C₂.a j1a j1b w1a + h23.shift j1b k1b w1b) + h34.shift k1b k u1b := by
            rw [hC1.2]
            change (h34.unit k1b k u1b)⁻¹ * (h23.unit j1b k1b w1b)⁻¹ *
                ((C₂.c j1a j1b w1a)⁻¹ * h12.shift i1 j1a y1 + C₂.a j1a j1b w1a) +
              (h34.unit k1b k u1b)⁻¹ * h23.shift j1b k1b w1b + h34.shift k1b k u1b = _
            linear_combination ((C₂.c j1a j1b w1a)⁻¹ * h12.shift i1 j1a y1) * hP1
      _ = (h34.unit k1a k u1a)⁻¹ * (h23.unit j1a k1a w1a)⁻¹ * h12.shift i1 j1a y1 +
          ((h34.unit k1b k u1b)⁻¹ * (C₃.c k1a k1b u1a)⁻¹) * h23.shift j1a k1a w1a +
          ((h34.unit k1b k u1b)⁻¹ * C₃.a k1a k1b u1a + h34.shift k1b k u1b) := by
            rw [hC2.2]; field_simp [hc2Nz]; ring
      _ = _ := by rw [hP2, hC3.2]; ring
  -- Well-definedness of hL.f and hR.f across equivalent points in Vsrc
  have hLWell : ∀ p q, p.2 ∈ hL.Vsrc p.1 → q.2 ∈ hL.Vsrc q.1 →
      AtlasSame C₁.O C₁.phi p q → AtlasSame C₄.O C₄.phi (hL.f p) (hL.f q) := by
    rintro ⟨pa, py⟩ ⟨qa, qy⟩ ⟨hp1, hEx1p⟩ ⟨hq1, hEx1q⟩ hS
    have hFLp : hL.f (pa, py) = h34.f (hEx1p.choose_spec.2.2.choose,
        atlasCoord C₃.phi (h23.f (hEx1p.choose, atlasCoord C₂.phi (h12.f (pa, py)) hEx1p.choose)) hEx1p.choose_spec.2.2.choose) :=
      (h3b1_comp_f C₂ h12 h24 (pa, py) hEx1p).trans (h3b1_comp_f C₃ h23 h34 _ hEx1p.choose_spec.2.2)
    have hFLq : hL.f (qa, qy) = h34.f (hEx1q.choose_spec.2.2.choose,
        atlasCoord C₃.phi (h23.f (hEx1q.choose, atlasCoord C₂.phi (h12.f (qa, qy)) hEx1q.choose)) hEx1q.choose_spec.2.2.choose) :=
      (h3b1_comp_f C₂ h12 h24 (qa, qy) hEx1q).trans (h3b1_comp_f C₃ h23 h34 _ hEx1q.choose_spec.2.2)
    rw [hFLp, hFLq]
    have hS2 := h3b1_same_trans hA2 (h3b1_same_symm hA2 (h3b1_in_coord hEx1p.choose_spec.1))
      (h3b1_same_trans hA2 (hh12.2.2.2.2.2.1.1 (pa, py) (qa, qy) hp1 hq1 hS) (h3b1_in_coord hEx1q.choose_spec.1))
    have hS3 := h3b1_same_trans hA3 (h3b1_same_symm hA3 (h3b1_in_coord hEx1p.choose_spec.2.2.choose_spec.1))
      (h3b1_same_trans hA3 (hh23.2.2.2.2.2.2.1.1 _ _ hEx1p.choose_spec.2.1 hEx1q.choose_spec.2.1 hS2)
        (h3b1_in_coord hEx1q.choose_spec.2.2.choose_spec.1))
    exact hh34.2.2.2.2.2.1.1 _ _ hEx1p.choose_spec.2.2.choose_spec.2 hEx1q.choose_spec.2.2.choose_spec.2 hS3
  have hRWell : ∀ p q, p.2 ∈ hR.Vsrc p.1 → q.2 ∈ hR.Vsrc q.1 →
      AtlasSame C₁.O C₁.phi p q → AtlasSame C₄.O C₄.phi (hR.f p) (hR.f q) := by
    rintro ⟨pa, py⟩ ⟨qa, qy⟩ ⟨⟨hp1, hEx1p⟩, hEx2p⟩ ⟨⟨hq1, hEx1q⟩, hEx2q⟩ hS
    have hF13p := h3b1_comp_f C₂ h12 h23 (pa, py) hEx1p
    have hF13q := h3b1_comp_f C₂ h12 h23 (qa, qy) hEx1q
    have hFRp := h3b1_comp_f C₃ h13 h34 (pa, py) hEx2p
    have hFRq := h3b1_comp_f C₃ h13 h34 (qa, qy) hEx2q
    rw [hFRp, hFRq]
    have hS2 := h3b1_same_trans hA2 (h3b1_same_symm hA2 (h3b1_in_coord hEx1p.choose_spec.1))
      (h3b1_same_trans hA2 (hh12.2.2.2.2.2.1.1 (pa, py) (qa, qy) hp1 hq1 hS) (h3b1_in_coord hEx1q.choose_spec.1))
    have hS3 := h3b1_same_trans hA3 (h3b1_same_symm hA3 (h3b1_in_coord hEx2p.choose_spec.1))
      (h3b1_same_trans hA3 (by rw [hF13p, hF13q]; exact hh23.2.2.2.2.2.2.1.1 _ _ hEx1p.choose_spec.2 hEx1q.choose_spec.2 hS2)
        (h3b1_in_coord hEx2q.choose_spec.1))
    exact hh34.2.2.2.2.2.1.1 _ _ hEx2p.choose_spec.2 hEx2q.choose_spec.2 hS3
  refine ⟨hBaseEq, W, hWnb,
    fun p ⟨⟨a, y⟩, hSp, hyW⟩ => ⟨⟨(a, y), hSp, (hPoint a y hyW).1⟩, ⟨(a, y), hSp, (hPoint a y hyW).2.1⟩⟩,
    fun p q ⟨⟨a, y⟩, hSp, hyW⟩ => by
      have hP := hPoint a y hyW
      constructor
      · rintro ⟨p0, hp0S, hp0V, hp0F⟩
        exact ⟨(a, y), hSp, hP.2.1, h3b1_same_trans hA4 (h3b1_same_symm hA4 hP.2.2.1)
          (h3b1_same_trans hA4 (hLWell (a, y) p0 hP.1 hp0V (h3b1_same_trans hA1 (h3b1_same_symm hA1 hSp) hp0S)) hp0F)⟩
      · rintro ⟨p0, hp0S, hp0V, hp0F⟩
        exact ⟨(a, y), hSp, hP.1, h3b1_same_trans hA4 hP.2.2.1
          (h3b1_same_trans hA4 (hRWell (a, y) p0 hP.2.1 hp0V (h3b1_same_trans hA1 (h3b1_same_symm hA1 hSp) hp0S)) hp0F)⟩,
    fun i1 i2 j y1 y2 hy1 hy2 ⟨⟨a, y⟩, hSa, hyW⟩ hS12 hIn1 hIn2 => ?_⟩
  have hLCoc : ∀ i1 i2 k y1 y2, y1 ∈ hL.Vsrc i1 → y2 ∈ hL.Vsrc i2 →
      AtlasSame C₁.O C₁.phi (i1, y1) (i2, y2) →
      AtlasInChart C₄.O (hL.f (i1, y1)) k → AtlasInChart C₄.O (hL.f (i2, y2)) k →
      hL.unit i2 k y2 * C₁.c i1 i2 y1 = hL.unit i1 k y1 ∧
      (hL.unit i2 k y2)⁻¹ * C₁.a i1 i2 y1 + hL.shift i2 k y2 = hL.shift i1 k y1 := by
    intro i1 i2 k y1 y2 ⟨hy1, hEx1a⟩ ⟨hy2, hEx1b⟩ hS hIna hInb
    let j1a := hEx1a.choose; let w1a := atlasCoord C₂.phi (h12.f (i1, y1)) j1a
    let j1b := hEx1b.choose; let w1b := atlasCoord C₂.phi (h12.f (i2, y2)) j1b
    have hEx2a := hEx1a.choose_spec.2.2; have hEx2b := hEx1b.choose_spec.2.2
    let k1a := hEx2a.choose; let u1a := atlasCoord C₃.phi (h23.f (j1a, w1a)) k1a
    let k1b := hEx2b.choose; let u1b := atlasCoord C₃.phi (h23.f (j1b, w1b)) k1b
    have hFLa : hL.f (i1, y1) = h34.f (k1a, u1a) :=
      (h3b1_comp_f C₂ h12 h24 (i1, y1) hEx1a).trans (h3b1_comp_f C₃ h23 h34 (j1a, w1a) hEx2a)
    have hFLb : hL.f (i2, y2) = h34.f (k1b, u1b) :=
      (h3b1_comp_f C₂ h12 h24 (i2, y2) hEx1b).trans (h3b1_comp_f C₃ h23 h34 (j1b, w1b) hEx2b)
    have hC1 := hh12.2.2.2.2.2.2.2.2.2.2.2.1 i1 i2 j1a j1b y1 y2 hy1 hy2 hS hEx1a.choose_spec.1 hEx1b.choose_spec.1
    have hS2 : AtlasSame C₂.O C₂.phi (j1a, w1a) (j1b, w1b) :=
      h3b1_same_trans hA2 (h3b1_same_symm hA2 (h3b1_in_coord hEx1a.choose_spec.1))
        (h3b1_same_trans hA2 (hh12.2.2.2.2.2.1.1 (i1, y1) (i2, y2) hy1 hy2 hS) (h3b1_in_coord hEx1b.choose_spec.1))
    have hC2 := hh23.2.2.2.2.2.2.2.2.2.2.2.2.1 j1a j1b k1a k1b w1a w1b hEx1a.choose_spec.2.1 hEx1b.choose_spec.2.1 hS2
      hEx2a.choose_spec.1 hEx2b.choose_spec.1
    have hS3 : AtlasSame C₃.O C₃.phi (k1a, u1a) (k1b, u1b) :=
      h3b1_same_trans hA3 (h3b1_same_symm hA3 (h3b1_in_coord hEx2a.choose_spec.1))
        (h3b1_same_trans hA3 (hh23.2.2.2.2.2.2.1.1 (j1a, w1a) (j1b, w1b) hEx1a.choose_spec.2.1 hEx1b.choose_spec.2.1 hS2)
          (h3b1_in_coord hEx2b.choose_spec.1))
    have hC3 := hh34.2.2.2.2.2.2.2.2.2.2.2.1 k1a k1b k k u1a u1b hEx2a.choose_spec.2 hEx2b.choose_spec.2 hS3
      (hFLa ▸ hIna) (hFLb ▸ hInb)
    have hck : C₄.c k k (atlasCoord C₄.phi (h34.f (k1a, u1a)) k) = 1 :=
      hC₄.1.2.1.1.2.1 k _ ((hA4.2.1 k _).2 (hA4.2.2.2.2.1 _ k (hFLa ▸ hIna)))
    have hak : C₄.a k k (atlasCoord C₄.phi (h34.f (k1a, u1a)) k) = 0 :=
      hC₄.2.2.2.1.2.1 k _ ((hA4.2.1 k _).2 (hA4.2.2.2.2.1 _ k (hFLa ▸ hIna)))
    dsimp only at hC3; rw [hck, one_mul, inv_one, one_mul, hak, add_zero] at hC3
    have hLU : ∀ (u : ι₁) (v : P9Pt)
        (h1 : ∃ j, AtlasInChart C₂.O (h12.f (u, v)) j ∧ atlasCoord C₂.phi (h12.f (u, v)) j ∈ h24.Vsrc j),
        let j := h1.choose; let w := atlasCoord C₂.phi (h12.f (u, v)) j
        let h2 := h1.choose_spec.2.2; let l := h2.choose; let z := atlasCoord C₃.phi (h23.f (j, w)) l
        hL.unit u k v = (h34.unit l k z * h23.unit j l w) * h12.unit u j v ∧
        hL.shift u k v = (h34.unit l k z * h23.unit j l w)⁻¹ * h12.shift u j v +
          ((h34.unit l k z)⁻¹ * h23.shift j l w + h34.shift l k z) := fun u v h1 => by
      refine ⟨by rw [h3b1_comp_unit C₂ h12 h24 u k v h1, h3b1_comp_unit C₃ h23 h34 h1.choose k _ h1.choose_spec.2.2],
        by rw [h3b1_comp_shift C₂ h12 h24 u k v h1, h3b1_comp_unit C₃ h23 h34 h1.choose k _ h1.choose_spec.2.2,
          h3b1_comp_shift C₃ h23 h34 h1.choose k _ h1.choose_spec.2.2]⟩
    rw [(hLU i1 y1 hEx1a).1, (hLU i2 y2 hEx1b).1, (hLU i1 y1 hEx1a).2, (hLU i2 y2 hEx1b).2]
    have hU : ((h34.unit k1b k u1b * h23.unit j1b k1b w1b) * h12.unit i2 j1b y2) * C₁.c i1 i2 y1 =
        (h34.unit k1a k u1a * h23.unit j1a k1a w1a) * h12.unit i1 j1a y1 := by
      calc _ = h34.unit k1b k u1b * (h23.unit j1b k1b w1b * (h12.unit i2 j1b y2 * C₁.c i1 i2 y1)) := by ring
        _ = h34.unit k1b k u1b * ((h23.unit j1b k1b w1b * C₂.c j1a j1b w1a) * h12.unit i1 j1a y1) := by rw [hC1.1]; ring
        _ = (h34.unit k1b k u1b * C₃.c k1a k1b u1a) * (h23.unit j1a k1a w1a * h12.unit i1 j1a y1) := by rw [hC2.1]; ring
        _ = _ := by rw [hC3.1]; ring
    have hN1 := (hh34.2.2.2.2.2.2.2.2.2.2.1 k1b u1b k hEx2b.choose_spec.2 (hFLb ▸ hInb)).1
    have hN2 := (hh23.2.2.2.2.2.2.2.2.2.2.2.1 j1b w1b k1b hEx1b.choose_spec.2.1 hEx2b.choose_spec.1).1
    have hN3 := (hh34.2.2.2.2.2.2.2.2.2.2.1 k1a u1a k hEx2a.choose_spec.2 (hFLa ▸ hIna)).1
    have hN4 := (hh23.2.2.2.2.2.2.2.2.2.2.2.1 j1a w1a k1a hEx1a.choose_spec.2.1 hEx2a.choose_spec.1).1
    have hP1 : (h34.unit k1b k u1b)⁻¹ * (h23.unit j1b k1b w1b)⁻¹ =
        (h34.unit k1a k u1a)⁻¹ * (h23.unit j1a k1a w1a)⁻¹ * C₂.c j1a j1b w1a := by
      have hPr : (h34.unit k1b k u1b * h23.unit j1b k1b w1b) * C₂.c j1a j1b w1a = h34.unit k1a k u1a * h23.unit j1a k1a w1a := by
        rw [mul_assoc, hC2.1, ← mul_assoc, hC3.1]
      field_simp [hN1, hN2, hN3, hN4]; linear_combination -hPr
    have hP2 : (h34.unit k1b k u1b)⁻¹ * (C₃.c k1a k1b u1a)⁻¹ = (h34.unit k1a k u1a)⁻¹ := by
      rw [← mul_inv, hC3.1]
    have hc2Nz : C₂.c j1a j1b w1a ≠ 0 := by
      intro h0; have h1 := hC₂.1.2.1.1.2.2 j1a j1b j1a w1a hS2.1 (hA2.2.2.2.2.1 _ _ hS2.1)
      have h2 : C₂.c j1a j1a w1a = 1 := hC₂.1.2.1.1.2.1 j1a w1a ((hA2.2.1 _ _).2 hS2.1)
      rw [h0, mul_zero, h2] at h1; exact one_ne_zero h1.symm
    refine ⟨hU, ?_⟩
    calc ((h34.unit k1b k u1b * h23.unit j1b k1b w1b) * h12.unit i2 j1b y2)⁻¹ * C₁.a i1 i2 y1 +
          ((h34.unit k1b k u1b * h23.unit j1b k1b w1b)⁻¹ * h12.shift i2 j1b y2 +
            ((h34.unit k1b k u1b)⁻¹ * h23.shift j1b k1b w1b + h34.shift k1b k u1b))
        = (h34.unit k1b k u1b)⁻¹ * (h23.unit j1b k1b w1b)⁻¹ *
            ((h12.unit i2 j1b y2)⁻¹ * C₁.a i1 i2 y1 + h12.shift i2 j1b y2) +
          (h34.unit k1b k u1b)⁻¹ * h23.shift j1b k1b w1b + h34.shift k1b k u1b := by rw [mul_inv, mul_inv]; ring
      _ = ((h34.unit k1a k u1a)⁻¹ * (h23.unit j1a k1a w1a)⁻¹ * C₂.c j1a j1b w1a) * (C₂.c j1a j1b w1a)⁻¹ * h12.shift i1 j1a y1 +
          (h34.unit k1b k u1b)⁻¹ * ((h23.unit j1b k1b w1b)⁻¹ * C₂.a j1a j1b w1a + h23.shift j1b k1b w1b) + h34.shift k1b k u1b := by
            rw [hC1.2]
            change (h34.unit k1b k u1b)⁻¹ * (h23.unit j1b k1b w1b)⁻¹ *
                ((C₂.c j1a j1b w1a)⁻¹ * h12.shift i1 j1a y1 + C₂.a j1a j1b w1a) +
              (h34.unit k1b k u1b)⁻¹ * h23.shift j1b k1b w1b + h34.shift k1b k u1b = _
            linear_combination ((C₂.c j1a j1b w1a)⁻¹ * h12.shift i1 j1a y1) * hP1
      _ = (h34.unit k1a k u1a * h23.unit j1a k1a w1a)⁻¹ * h12.shift i1 j1a y1 +
          ((h34.unit k1b k u1b)⁻¹ * (C₃.c k1a k1b u1a)⁻¹) * h23.shift j1a k1a w1a +
          ((h34.unit k1b k u1b)⁻¹ * C₃.a k1a k1b u1a + h34.shift k1b k u1b) := by
            rw [hC2.2, mul_inv]; field_simp [hc2Nz, hN3, hN4]; ring
      _ = _ := by rw [hP2, hC3.2, add_assoc]
  have hP := hPoint a y hyW
  have hS_a1 : AtlasSame C₁.O C₁.phi (a, y) (i1, y1) := h3b1_same_symm hA1 hSa
  have hS_a2 : AtlasSame C₁.O C₁.phi (a, y) (i2, y2) := h3b1_same_trans hA1 hS_a1 hS12
  have hInRa : AtlasInChart C₄.O (hR.f (a, y)) j :=
    (h3b1_same_trans hA4 (hRWell (a, y) (i2, y2) hP.2.1 hy2 hS_a2) (h3b1_in_coord hIn2)).1
  have hInLa : AtlasInChart C₄.O (hL.f (a, y)) j :=
    (h3b1_same_trans hA4 hP.2.2.1 (h3b1_in_coord hInRa)).1
  have hEqA := hP.2.2.2 j hInLa hInRa
  have hCR2 := hRCoc a i2 j y y2 hP.2.1 hy2 hS_a2 hInRa hIn2
  have hCL1 := hLCoc a i1 j y y1 hP.1 hy1 hS_a1 hInLa hIn1
  have hC1Coc : C₁.c i1 i2 y1 * C₁.c a i1 y = C₁.c a i2 y := by
    have := hC₁.1.2.1.1.2.2 a i1 i2 y hS_a1.1 (by rw [hS_a1.2]; exact hS12.1)
    rwa [hS_a1.2] at this
  have hA1Coc : C₁.a a i2 y = C₁.a i1 i2 y1 + (C₁.c i1 i2 y1)⁻¹ * C₁.a a i1 y := by
    have := hC₁.2.2.2.1.2.2 a i1 i2 y hS_a1.1 (by rw [hS_a1.2]; exact hS12.1)
    rwa [hS_a1.2] at this
  have hca1Nz : C₁.c a i1 y ≠ 0 := by
    intro h0; have h1 := hC₁.1.2.1.1.2.2 a i1 a y hS_a1.1 (hA1.2.2.2.2.1 _ _ hS_a1.1)
    have h2 : C₁.c a a y = 1 := hC₁.1.2.1.1.2.1 a y ((hA1.2.1 _ _).2 hS_a1.1)
    rw [h0, mul_zero, h2] at h1; exact one_ne_zero h1.symm
  have hU_fin : hR.unit i2 j y2 * C₁.c i1 i2 y1 = hL.unit i1 j y1 := by
    have h1 : (hR.unit i2 j y2 * C₁.c i1 i2 y1) * C₁.c a i1 y = hL.unit i1 j y1 * C₁.c a i1 y := by
      rw [mul_assoc, hC1Coc, hCR2.1, hEqA.1, ← hCL1.1]
    exact mul_right_cancel₀ hca1Nz h1
  refine ⟨hU_fin, ?_⟩
  have hInvEq : (hR.unit i2 j y2)⁻¹ * (C₁.c i1 i2 y1)⁻¹ = (hL.unit i1 j y1)⁻¹ := by
    rw [← mul_inv, hU_fin]
  have hSh1 : (hR.unit i2 j y2)⁻¹ * C₁.a i1 i2 y1 + hR.shift i2 j y2 +
      (hL.unit i1 j y1)⁻¹ * C₁.a a i1 y = hL.shift i1 j y1 + (hL.unit i1 j y1)⁻¹ * C₁.a a i1 y := by
    calc _ = (hR.unit i2 j y2)⁻¹ * (C₁.a i1 i2 y1 + (C₁.c i1 i2 y1)⁻¹ * C₁.a a i1 y) + hR.shift i2 j y2 := by
            rw [← hInvEq]; ring
      _ = (hR.unit i2 j y2)⁻¹ * C₁.a a i2 y + hR.shift i2 j y2 := by rw [← hA1Coc]
      _ = hR.shift a j y := hCR2.2
      _ = hL.shift a j y := hEqA.2
      _ = (hL.unit i1 j y1)⁻¹ * C₁.a a i1 y + hL.shift i1 j y1 := hCL1.2.symm
      _ = _ := by ring
  linear_combination hSh1


theorem S_j_6e_h3b1a_moving_right_assoc_v1_v1 : T_j_6e_h3b1a_moving_right_assoc_v1 :=
  fun hC₁ hC₂ hC₃ hC₄ hb12 hh12 hh23 hb34 hh34 hCov34 =>
    h3b1_comp_assoc_moving_right hC₁ hC₂ hC₃ hC₄ hb12 hh12 hh23 hb34 hh34 hCov34

end ProjectiveTwistorEinsteinGerms.Cards

end
