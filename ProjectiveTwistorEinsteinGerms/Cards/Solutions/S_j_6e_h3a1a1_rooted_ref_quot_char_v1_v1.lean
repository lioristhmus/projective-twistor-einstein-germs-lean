module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_aff_germ_cancellation_and_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_refinement_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m3b_moving_germ_comp_and_transfer_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3a1a1_rooted_ref_quot_char_v1

/-!
# Solution of `T_j_6e_h3a1a1_rooted_ref_quot_char_v1`

Clause 1: from a germ equality in `J6eQCalAff` the moving germ-composition transfer (`h3m3b`) and
germ cancellation give the reference-level germ equality, and conversely refinement restriction
gives the quotient relation. Clause 2: the common-refinement data of `J6eCommonRefOpEquiv` feed
the refinement-restriction comparison. The base-arrow choice `h0` is an explicit argument.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma h3a1a1_at {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) : IsHoloAtlas 5 O.UY O.OY O.phiY :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1

private lemma h3a1a1_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h3a1a1_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨h.1, by rw [← h.2, h1.2, h2.2]⟩

private lemma h3a1a1_comp_f {ι₁ ι₂ ι₃ : Type} (C₂ : CalibratedAffineTuple ι₂)
    (h₁₂ : CalibratedAffineHom ι₁ ι₂) (h₂₃ : CalibratedAffineHom ι₂ ι₃) (p : ι₁ × P9Pt)
    (hEx : ∃ j, AtlasInChart C₂.O (h₁₂.f p) j ∧ atlasCoord C₂.phi (h₁₂.f p) j ∈ h₂₃.Vsrc j) :
    (h4CompAffHom C₂ h₁₂ h₂₃).f p = h₂₃.f (hEx.choose, atlasCoord C₂.phi (h₁₂.f p) hEx.choose) := by
  dsimp only [h4CompAffHom]; rw [dite_eq_left hEx]

private lemma h3a1a1_comp_unit {ι₁ ι₂ ι₃ : Type} (C₂ : CalibratedAffineTuple ι₂)
    (h₁₂ : CalibratedAffineHom ι₁ ι₂) (h₂₃ : CalibratedAffineHom ι₂ ι₃) (i : ι₁) (k : ι₃) (y : P9Pt)
    (hEx : ∃ j, AtlasInChart C₂.O (h₁₂.f (i, y)) j ∧ atlasCoord C₂.phi (h₁₂.f (i, y)) j ∈ h₂₃.Vsrc j) :
    (h4CompAffHom C₂ h₁₂ h₂₃).unit i k y =
      h₂₃.unit hEx.choose k (atlasCoord C₂.phi (h₁₂.f (i, y)) hEx.choose) * h₁₂.unit i hEx.choose y := by
  dsimp only [h4CompAffHom]; rw [dite_eq_left hEx]

private lemma h3a1a1_triple_well_unit {Λ : ℂ} {ι₁ ι₂ α β : Type}
    {O₁ : IndependentOperatorTuple ι₁} {O₂ : IndependentOperatorTuple ι₂}
    {O₁' : IndependentOperatorTuple α} {O₂' : IndependentOperatorTuple β}
    {h_from1 : CalibratedAffineHom α ι₁} {h_to2 : CalibratedAffineHom ι₂ β}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {h : CalibratedAffineHom ι₁ ι₂} {s : FullSpinGroup.Spin}
    (hO₁ : IsIndependentOperatorObjectV2 Λ O₁) (hO₂ : IsIndependentOperatorObjectV2 Λ O₂)
    (hFc : IsCalibratedAffineComparison (opToCalibratedAffine O₁') (opToCalibratedAffine O₁) h_from1)
    (hTc : IsCalibratedAffineComparison (opToCalibratedAffine O₂) (opToCalibratedAffine O₂') h_to2)
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine O₂) ρ E φ ψ h s) :
    let C₁ := opToCalibratedAffine O₁
    let C₂ := opToCalibratedAffine O₂
    let hTri := h4CompAffHom C₂ (h4CompAffHom C₁ h_from1 h) h_to2
    (∀ p q : α × P9Pt, p.2 ∈ hTri.Vsrc p.1 → q.2 ∈ hTri.Vsrc q.1 →
      AtlasSame O₁'.OY O₁'.phiY p q → AtlasSame O₂'.OY O₂'.phiY (hTri.f p) (hTri.f q)) ∧
    (∀ i y j, y ∈ hTri.Vsrc i → AtlasInChart O₂'.OY (hTri.f (i, y)) j → hTri.unit i j y ≠ 0) := by
  intro C₁ C₂ hTri
  have hA1 := h3a1a1_at hO₁; have hA2 := h3a1a1_at hO₂
  refine ⟨fun ⟨pa, py⟩ ⟨qa, qy⟩ ⟨⟨hp1, hEx1p⟩, hEx2p⟩ ⟨⟨hq1, hEx1q⟩, hEx2q⟩ hS => ?_,
    fun i y j ⟨⟨hy1, hEx1⟩, hEx2⟩ hj => ?_⟩
  · have hMp := h3a1a1_comp_f C₁ h_from1 h (pa, py) hEx1p
    have hMq := h3a1a1_comp_f C₁ h_from1 h (qa, qy) hEx1q
    rw [h3a1a1_comp_f C₂ _ h_to2 (pa, py) hEx2p, h3a1a1_comp_f C₂ _ h_to2 (qa, qy) hEx2q]
    have hS1 := h3a1a1_same_trans hA1
      (h3a1a1_same_symm hA1 (⟨hEx1p.choose_spec.1, rfl⟩ : AtlasSame O₁.OY O₁.phiY (h_from1.f (pa, py)) (hEx1p.choose, atlasCoord O₁.phiY (h_from1.f (pa, py)) hEx1p.choose)))
      (h3a1a1_same_trans hA1 (hFc.2.2.2.2.2.1.1 (pa, py) (qa, qy) hp1 hq1 hS)
        (⟨hEx1q.choose_spec.1, rfl⟩ : AtlasSame O₁.OY O₁.phiY (h_from1.f (qa, qy)) (hEx1q.choose, atlasCoord O₁.phiY (h_from1.f (qa, qy)) hEx1q.choose)))
    have hS2 := h3a1a1_same_trans hA2
      (h3a1a1_same_symm hA2 (⟨hEx2p.choose_spec.1, rfl⟩ : AtlasSame O₂.OY O₂.phiY ((h4CompAffHom C₁ h_from1 h).f (pa, py)) (hEx2p.choose, atlasCoord O₂.phiY ((h4CompAffHom C₁ h_from1 h).f (pa, py)) hEx2p.choose)))
      (h3a1a1_same_trans hA2 (by rw [hMp, hMq]; exact hArr.2.2.2.2.2.2.1.1 _ _ hEx1p.choose_spec.2 hEx1q.choose_spec.2 hS1)
        (⟨hEx2q.choose_spec.1, rfl⟩ : AtlasSame O₂.OY O₂.phiY ((h4CompAffHom C₁ h_from1 h).f (qa, qy)) (hEx2q.choose, atlasCoord O₂.phiY ((h4CompAffHom C₁ h_from1 h).f (qa, qy)) hEx2q.choose)))
    exact hTc.2.2.2.2.2.1.1 _ _ hEx2p.choose_spec.2 hEx2q.choose_spec.2 hS2
  · have h1 := (hFc.2.2.2.2.2.2.2.2.2.2.1 i y hEx1.choose hy1 hEx1.choose_spec.1).1
    have hM := h3a1a1_comp_f C₁ h_from1 h (i, y) hEx1
    have h2 := (hArr.2.2.2.2.2.2.2.2.2.2.2.1 hEx1.choose _ hEx2.choose hEx1.choose_spec.2 (hM ▸ hEx2.choose_spec.1)).1
    have hR := h3a1a1_comp_f C₂ _ h_to2 (i, y) hEx2
    have h3 := (hTc.2.2.2.2.2.2.2.2.2.2.1 hEx2.choose _ j hEx2.choose_spec.2 (hR ▸ hj)).1
    rw [h3a1a1_comp_unit C₂ _ h_to2 i j y hEx2, h3a1a1_comp_unit C₁ h_from1 h i hEx2.choose y hEx1]
    exact mul_ne_zero h3 (mul_ne_zero h2 h1)

private lemma h3a1a1_germ_equiv
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    {Λ : ℂ} {ι₁ ι₂ : Type}
    {O₁ : IndependentOperatorTuple ι₁} {O₂ : IndependentOperatorTuple ι₂}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    (hO₁ : IsIndependentOperatorObjectV2 Λ O₁) (hO₂ : IsIndependentOperatorObjectV2 Λ O₂) :
    Equivalence (J6eCalAffGermRel O₁ O₂ ρ E φ ψ) := by
  have hC1 := hO₁.2.2.2.2.2.2.2.2.2.2.2.2.1; have hC2 := hO₂.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨fun q => ⟨hAffGerm.2.1.1 hC1 hC2 q.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2.2.2.2.2.2.1, rfl⟩,
    fun {q1 q2} h => ⟨hAffGerm.2.1.2.1 hC1
      (fun i y j hy hIn => (q2.2.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1) h.1, h.2.symm⟩,
    fun {q1 q2 q3} h12 h23 => ⟨hAffGerm.2.1.2.2 hC1 hC2 q2.2.2.2.2.2.2.2.1.1
      (fun i y j hy hIn => (q3.2.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1) h12.1 h23.1, h12.2.trans h23.2⟩⟩

private lemma h3a1a1_quot_exact {α : Type*} {r : α → α → Prop} (hr : Equivalence r)
    {a b : α} (h : Quot.mk r a = Quot.mk r b) : r a b :=
  @Quotient.exact α ⟨r, hr⟩ a b h

private lemma h3a1a1_toCal_iff_aux
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hRefRestr : T_h_4c2c_refinement_restriction_v1)
    (hh3m3b : T_j_6e_h3m3b_moving_germ_comp_and_transfer_v1)
    {Λ : ℂ} {ι₁ α₁ ι₂ β₂ : Type} [Fintype α₁] [Fintype β₂]
    {O₁ : IndependentOperatorTuple ι₁} {O₂ : IndependentOperatorTuple ι₂}
    {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0}
    {W₂ : Set MPt} {oldT₂ : ∀ x, x ∈ W₂ → H4OriginalRootAtEndpointV1 (α := β₂) O₂ x}
    (hO₁ : IsIndependentOperatorObjectV2 Λ O₁) (hO₂ : IsIndependentOperatorObjectV2 Λ O₂)
    (hEqCal : Equivalence (J6eCalAffGermRel O₁ O₂ ρ E φ ψ))
    (d : J6eRootedOpRef Λ O₁ O₂ ρ E φ ψ root₁ W₂ oldT₂)
    (q : J6eCalAffArrow O₁ O₂ ρ E φ ψ)
    (h0 : CalibratedAffineHom ι₁ ι₂)
    (h0spec : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine O₂)
        ρ E φ ψ h0 d.1.2.2.2.2.2.2.2.2.spin ∧
      h0.base 0 = d.1.2.2.2.2.2.2.2.2.affHom.base 0 ∧
      CalibratedAffinePhysicalArrowGermEq
        (opToCalibratedAffine d.1.2.2.1) (opToCalibratedAffine d.1.2.2.2.1)
        (d.1.2.2.2.2.2.2.2.2.affHom, d.1.2.2.2.2.2.2.2.2.spin)
        (h4CompAffHom (opToCalibratedAffine O₂)
          (h4CompAffHom (opToCalibratedAffine O₁) d.1.2.2.2.2.2.2.1 h0)
          d.1.2.2.2.2.2.2.2.1, d.1.2.2.2.2.2.2.2.2.spin)) :
    (Quot.mk (J6eCalAffGermRel O₁ O₂ ρ E φ ψ) ⟨(h0, d.1.2.2.2.2.2.2.2.2.spin), h0spec.1⟩ = Quot.mk _ q) ↔
      CalibratedAffinePhysicalArrowGermEq
        (opToCalibratedAffine d.1.2.2.1) (opToCalibratedAffine d.1.2.2.2.1)
        (d.1.2.2.2.2.2.2.2.2.affHom, d.1.2.2.2.2.2.2.2.2.spin)
        (h4CompAffHom (opToCalibratedAffine O₂)
          (h4CompAffHom (opToCalibratedAffine O₁) d.1.2.2.2.2.2.2.1 q.1.1)
          d.1.2.2.2.2.2.2.2.1, q.1.2) := by
  have hdP := d.2
  rcases hdP with ⟨hO1', hO2', hr1, hr2, _, _, hfB, hfV, hfF, hfC, htB, htV, htI, htC, hCov, _, hRootEx⟩
  have hC1' := hO1'.2.2.2.2.2.2.2.2.2.2.2.2.1; have hC2' := hO2'.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTri0 := h3a1a1_triple_well_unit hO₁ hO₂ hfC htC h0spec.1
  have hTriQ := h3a1a1_triple_well_unit hO₁ hO₂ hfC htC q.2
  constructor
  · intro hEq
    have hG0 : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O₁) (opToCalibratedAffine O₂)
        (h0, d.1.2.2.2.2.2.2.2.2.spin) q.1 := h3a1a1_quot_exact hEqCal hEq
    have hStep := hh3m3b.2.1 hO₁ hO₂ hO1' hO2' hr1 hr2 hfB hfV hfF hfC htB htV htI htC
      (by rw [h0spec.2.1]; exact hCov) h0spec.1
      (by have hs : d.1.2.2.2.2.2.2.2.2.spin = q.1.2 := hG0.2; rw [hs]; exact q.2) hG0.1
    exact ⟨hAffGerm.2.1.2.2 hC1' hC2' hTri0.1 hTriQ.2 h0spec.2.2.1 hStep, h0spec.2.2.2.trans hG0.2⟩
  · intro hG
    rcases hRootEx with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hRootArr, _⟩
    have hInv := hAffGerm.2.1.2.1 hC1' hTri0.2 h0spec.2.2.1
    have hG12 := hAffGerm.2.1.2.2 hC1' hC2' hRootArr.2.2.2.2.2.2.1.1 hTriQ.2 hInv hG.1
    exact Quot.sound (hRefRestr.1.1 hO₁ hO₂ hO1' hO2' hr1 hfB hfV hfF hfC htB htV htI htC
      (by rw [h0spec.2.1]; exact hCov) h0spec.1 q.2 ⟨hG12, h0spec.2.2.2.symm.trans hG.2⟩)

theorem S_j_6e_h3a1a1_rooted_ref_quot_char_v1_v1
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hRefRestr : T_h_4c2c_refinement_restriction_v1)
    (hh3m3b : T_j_6e_h3m3b_moving_germ_comp_and_transfer_v1) :
    T_j_6e_h3a1a1_rooted_ref_quot_char_v1 := by
  intro _ _ _ _ _ _ _ _ _ ρ E φ ψ root₁ _ oldT₂ hO₁ hO₂
  have hEqCal := h3a1a1_germ_equiv (ρ := ρ) (E := E) (φ := φ) (ψ := ψ) hAffGerm hO₁ hO₂
  refine ⟨fun d q h0 h0spec =>
    h3a1a1_toCal_iff_aux (root₁ := root₁) (oldT₂ := oldT₂) hAffGerm hRefRestr hh3m3b hO₁ hO₂ hEqCal d q h0 h0spec, ?_⟩
  intro d1 d2 h1 h2 h1spec h2spec hRel
  rcases hRel with ⟨m, n, O1_C, O2_C, p1A, p2A, p1B, p2B, h_from1C, h_to2C, c1_C, c2_C,
    hO1C, hO2C, hr1C, hr2C, _, _, _, _, _, hfB, hfV, hfF, hfC, htB, htV, htI, htC, hCov,
    _, _, _, _, _, _, _, _, _, _, hG1C, hG2C, _, hEquiv⟩
  exact Quot.sound (hRefRestr.2.2.2 hO₁ hO₂ hO1C hO2C hr1C hr2C hfB hfV hfF hfC htB htV htI htC
    (by rw [h1spec.2.1]; exact hCov) h1spec.1 h2spec.1
    (hG1C _ h1spec.1 h1spec.2.2) (hG2C _ h2spec.1 h2spec.2.2) hEquiv)

end ProjectiveTwistorEinsteinGerms.Cards

end
