module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_rooted_real_structure_existence_lift_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_conj_atlas_and_flat_real_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_general_rooted_real_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_rooted_real_structure_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_canonical_affine_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat

/-! ### 1. Minimal Primitives, Accessors, Atlas & Fixed-Mark Rigidity Helpers -/

section Primitives

private abbrev h4el_57_toRay (h57 : T_5_7_calibrated_affine_equivalence_v1) := h57.1.2.1
private abbrev h4el_57_equivFix (h57 : T_5_7_calibrated_affine_equivalence_v1) := h57.1.2.2.1
private abbrev h4el_57_physArrow (h57 : T_5_7_calibrated_affine_equivalence_v1) := h57.2.1.1
private abbrev h4el_57_conjTupleInvol (h57 : T_5_7_calibrated_affine_equivalence_v1) := h57.2.2.1
private abbrev h4el_57_conjObj (h57 : T_5_7_calibrated_affine_equivalence_v1) := h57.2.2.2.2.1
private abbrev h4el_57_conjComp (h57 : T_5_7_calibrated_affine_equivalence_v1) := h57.2.2.2.2.2.2.1
private abbrev h4el_57_conjGermEq (h57 : T_5_7_calibrated_affine_equivalence_v1) := h57.2.2.2.2.2.2.2.1
private abbrev h4el_57_lorentzReal (h57 : T_5_7_calibrated_affine_equivalence_v1) := h57.2.2.2.2.2.2.2.2.2

private lemma h4el_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v := by
  funext k; exact star_star (v k)

private lemma h4el_sigma_zero : LorentzWavePair.sigma (0 : MPt) = 0 := by
  funext k; simp [LorentzWavePair.sigma]

private lemma h4el_sigma_invol (x : MPt) : LorentzWavePair.sigma (LorentzWavePair.sigma x) = x := by
  funext k; simp [LorentzWavePair.sigma]

private lemma h4el_cont_sigma : Continuous LorentzWavePair.sigma :=
  continuous_pi fun k => Complex.continuous_conj.comp (continuous_apply k.swap)

private lemma h4el_calObj {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h4el_modAt0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : OpIsLocallyStandardModuleAtV2 O 0 :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.2.2.1 0
    (mem_of_mem_nhds hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.1)

private lemma h4el_atlasSame_refl {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O phiA) {p : ι × (Fin n → ℂ)} (hp : p.2 ∈ U p.1) : AtlasSame O phiA p p :=
  ⟨(hA.2.2.1 p.1).1.symm ▸ hp, (hA.2.2.1 p.1).2 p.2 hp⟩

private lemma h4el_atlasSame_symm {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O phiA) {p q : ι × (Fin n → ℂ)} (h : AtlasSame O phiA p q) : AtlasSame O phiA q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h4el_atlasSame_trans {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O phiA) {p q r : ι × (Fin n → ℂ)} (h1 : AtlasSame O phiA p q) (h2 : AtlasSame O phiA q r) :
    AtlasSame O phiA p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (h1.2.symm ▸ h2.1)
  exact ⟨h.1, h.2.symm.trans (h1.2.symm ▸ h2.2)⟩

private lemma h4el_atlasSame_chart {ι : Type} {n : ℕ} {O : ι → ι → Set (Fin n → ℂ)}
    {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} {p : ι × (Fin n → ℂ)} {i : ι} (h : AtlasInChart O p i) :
    AtlasSame O phiA p (i, atlasCoord phiA p i) := ⟨h, rfl⟩

private lemma h4el_cY_ne_zero {Lam : ℂ} {ι : Type} {C : CalibratedAffineTuple ι}
    (hC : IsCalibratedAffineObject Lam C) {i j : ι} {y : P9Pt} (hy : y ∈ C.O i j) : C.c i j y ≠ 0 := fun h0 => by
  have h1 := hC.1.2.1.1.2.2 i j i y hy (hC.1.1.2.2.2.2.1 i j hy)
  rw [h0, mul_zero, hC.1.2.1.1.2.1 i y ((hC.1.1.2.1 i j).2 hy)] at h1; exact one_ne_zero h1.symm

private lemma h4el_atlasNbhd_inter {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {phiA : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    {S : Set (ι × (Fin n → ℂ))} {V1 V2 : ι → Set (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O phiA) (h1 : IsAtlasNbhd U O phiA V1 S) (h2 : IsAtlasNbhd U O phiA V2 S) :
    IsAtlasNbhd U O phiA (fun i => {y ∈ V1 i | AtlasIn O phiA V2 (i, y)}) S := by
  refine ⟨fun i => ⟨isOpen_iff_mem_nhds.mpr fun y ⟨hy1, ⟨⟨j, w⟩, hSame, hw2⟩⟩ => ?_, fun _ hy => (h1.1 i).2 hy.1⟩, fun p hp => ?_⟩
  · have hCont := (hA.2.2.2.1 i j y hSame.1).continuousWithinAt.continuousAt ((hA.2.1 i j).1.mem_nhds hSame.1)
    filter_upwards [(h1.1 i).1.mem_nhds hy1, (hA.2.1 i j).1.mem_nhds hSame.1,
      hCont.eventually ((h2.1 j).1.mem_nhds (hSame.2.symm ▸ hw2))] with z hz1 hzO hzw
    exact ⟨hz1, ⟨(j, phiA i j z), ⟨hzO, rfl⟩, hzw⟩⟩
  · obtain ⟨q1, hq1, hq1V⟩ := h1.2 p hp; obtain ⟨q2, hq2, hq2V⟩ := h2.2 p hp
    exact ⟨q1, hq1, hq1V, ⟨q2, h4el_atlasSame_trans hA (h4el_atlasSame_symm hA hq1) hq2, hq2V⟩⟩

private lemma h4el_locData0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : h4HasLocalSkyModuleDataV1 O 0 := by
  have hSkyInc := (h4el_calObj hO).1
  obtain ⟨W1, hW1n, hW1hol⟩ := hSkyInc.2.2.1
  obtain ⟨W1', hW1'sub, hW1'o, h0W1'⟩ := mem_nhds_iff.mp (Filter.inter_mem hW1n hSkyInc.2.2.2)
  obtain ⟨W2, hW2n, hW2o, hW2ph⟩ := hO.2.2.2.2.2.2.2.2.1
  obtain ⟨W3, hW3n, hW3o, hW3mod, _⟩ := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨W1' ∩ W2 ∩ W3, Filter.inter_mem (Filter.inter_mem (hW1'o.mem_nhds h0W1') hW2n) hW3n,
    (hW1'o.inter hW2o).inter hW3o, fun ab1 ab2 y hy => hW1hol ab1 ab2 y ⟨(hW1'sub hy.1.1.1).1, hy.2⟩,
    fun x hx => ⟨(hW1'sub hx.1.1).2, hW2ph x hx.1.2, hW3mod x hx.2⟩⟩

private lemma h4el_germEq_refl {Lam : ℂ} {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    (hC2 : IsCalibratedAffineObject Lam C2)
    {h : CalibratedAffineHom ι κ} (hh : IsCalibratedAffineComparison C1 C2 h) :
    CalibratedAffineComparisonGermEq C1 C2 h h := by
  refine ⟨Filter.EventuallyEq.rfl, h.Vsrc, hh.2.2.2.1, fun _ hp => ⟨hp, hp⟩, fun _ _ _ => Iff.rfl, fun i i2 j y y2 hy1 hy2 _ hSame hIn1 hIn2 => ?_⟩
  have hEq := hh.2.2.2.2.2.2.2.2.2.2.2.1 i i2 j j y y2 hy1 hy2 hSame hIn1 hIn2
  have hy'U : atlasCoord C2.phi (h.f (i, y)) j ∈ C2.U j := (hC2.1.1.2.1 j _).2 (hC2.1.1.2.2.2.2.1 _ j hIn1)
  dsimp only at hEq
  rw [hC2.1.2.1.1.2.1 j _ hy'U, hC2.2.2.2.1.2.1 j _ hy'U, one_mul, inv_one, one_mul, add_zero] at hEq
  exact hEq

private lemma h4el_germEq_symm {Lam : ℂ} {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    (hC1 : IsCalibratedAffineObject Lam C1) {h1 h2 : CalibratedAffineHom ι κ}
    (heq : CalibratedAffineComparisonGermEq C1 C2 h1 h2) : CalibratedAffineComparisonGermEq C1 C2 h2 h1 := by
  have hA1 := hC1.1.1; have hCon1 := hC1.1.2.1; have hTor1 := hC1.2.2.2.1
  obtain ⟨hb, W, hW, hWin, hWmap, hWus⟩ := heq
  refine ⟨hb.symm, W, hW, fun p hp => (hWin p hp).symm, fun p q hp => (hWmap p q hp).symm,
    fun i i2 j y y2 hy2 hy1 hWp hSame hIn2 hIn1 => ?_⟩
  have hSame' := h4el_atlasSame_symm hA1 hSame
  have hWp' : AtlasIn C1.O C1.phi W (i2, y2) := let ⟨q, hq, hqW⟩ := hWp; ⟨q, h4el_atlasSame_trans hA1 hSame' hq, hqW⟩
  obtain ⟨hu, hs⟩ := hWus i2 i j y2 y hy1 hy2 hWp' hSame' hIn1 hIn2
  have hc_inv : C1.c i2 i y2 * C1.c i i2 y = 1 := by
    have h1 := hCon1.1.2.2 i i2 i y hSame.1 (hSame.2.symm ▸ hSame'.1)
    rwa [hSame.2, hCon1.1.2.1 i y ((hA1.2.1 i i2).2 hSame.1)] at h1
  have ha_inv : C1.a i2 i y2 + (C1.c i2 i y2)⁻¹ * C1.a i i2 y = 0 := by
    have h1 := hTor1.2.2 i i2 i y hSame.1 (hSame.2.symm ▸ hSame'.1)
    rw [hSame.2, hTor1.2.1 i y ((hA1.2.1 i i2).2 hSame.1)] at h1; exact h1.symm
  have hc21 : C1.c i2 i y2 = (C1.c i i2 y)⁻¹ := eq_inv_of_mul_eq_one_left hc_inv
  have ha' : C1.a i2 i y2 = -(C1.c i i2 y * C1.a i i2 y) := by
    have := eq_neg_of_add_eq_zero_left ha_inv; rwa [hc21, inv_inv] at this
  refine ⟨by calc h1.unit i2 j y2 * C1.c i i2 y = h2.unit i j y * (C1.c i2 i y2 * C1.c i i2 y) := by rw [← hu]; ring
      _ = h2.unit i j y := by rw [hc_inv, mul_one], ?_⟩
  have h1' : (h1.unit i2 j y2)⁻¹ = (h2.unit i j y)⁻¹ * C1.c i i2 y := by rw [← hu, mul_inv, hc21, inv_inv]
  calc (h1.unit i2 j y2)⁻¹ * C1.a i i2 y + h1.shift i2 j y2
      = (h2.unit i j y)⁻¹ * (C1.c i i2 y * C1.a i i2 y + C1.a i2 i y2) + h2.shift i j y := by rw [h1', ← hs]; ring
    _ = h2.shift i j y := by rw [ha']; ring

private lemma h4el_germEq_trans {Lam : ℂ} {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    (hC1 : IsCalibratedAffineObject Lam C1) {h1 h2 h3 : CalibratedAffineHom ι κ}
    (heq12 : CalibratedAffineComparisonGermEq C1 C2 h1 h2) (heq23 : CalibratedAffineComparisonGermEq C1 C2 h2 h3) :
    CalibratedAffineComparisonGermEq C1 C2 h1 h3 := by
  have hA1 := hC1.1.1; have hCon1 := hC1.1.2.1; have hTor1 := hC1.2.2.2.1
  obtain ⟨hb12, W1, hW1, hW1in, hW1map, hW1us⟩ := heq12; obtain ⟨hb23, W2, hW2, hW2in, hW2map, hW2us⟩ := heq23
  let W := fun i => {y ∈ W1 i | AtlasIn C1.O C1.phi W2 (i, y)}
  have hW_to1 : ∀ p, AtlasIn C1.O C1.phi W p → AtlasIn C1.O C1.phi W1 p := fun _ ⟨q, hq, hqW⟩ => ⟨q, hq, hqW.1⟩
  have hW_to2 : ∀ p, AtlasIn C1.O C1.phi W p → AtlasIn C1.O C1.phi W2 p := fun _ ⟨q, hq, hqW⟩ =>
    let ⟨r, hr, hr2⟩ := hqW.2; ⟨r, h4el_atlasSame_trans hA1 hq hr, hr2⟩
  refine ⟨hb12.trans hb23, W, h4el_atlasNbhd_inter hA1 hW1 hW2,
    fun p hp => ⟨(hW1in p (hW_to1 p hp)).1, (hW2in p (hW_to2 p hp)).2⟩,
    fun p q hp => (hW1map p q (hW_to1 p hp)).trans (hW2map p q (hW_to2 p hp)),
    fun i i2 j y y2 hy1 hy3 hWp hSame hIn1 hIn3 => ?_⟩
  obtain ⟨⟨i1, y1⟩, hSame01, hy2, hImg⟩ := (hW1map (i, y) (j, atlasCoord C2.phi (h1.f (i, y)) j) (hW_to1 _ hWp)).mp
    ⟨(i, y), h4el_atlasSame_refl hA1 ((hA1.2.1 i i2).2 hSame.1), hy1, ⟨hIn1, rfl⟩⟩
  have hSame12 := h4el_atlasSame_trans hA1 (h4el_atlasSame_symm hA1 hSame01) hSame
  have hWp2 : AtlasIn C1.O C1.phi W2 (i1, y1) :=
    let ⟨q, hq, hqW⟩ := hW_to2 _ hWp; ⟨q, h4el_atlasSame_trans hA1 (h4el_atlasSame_symm hA1 hSame01) hq, hqW⟩
  obtain ⟨hu12, hs12⟩ := hW1us i i1 j y y1 hy1 hy2 (hW_to1 _ hWp) hSame01 hIn1 hImg.1
  obtain ⟨hu23, hs23⟩ := hW2us i1 i2 j y1 y2 hy2 hy3 hWp2 hSame12 hImg.1 hIn3
  have hc_coc : C1.c i i2 y = C1.c i1 i2 y1 * C1.c i i1 y := by
    have h := hCon1.1.2.2 i i1 i2 y hSame01.1 (hSame01.2.symm ▸ hSame12.1); rw [hSame01.2] at h; exact h.symm
  have ha_coc : C1.a i i2 y = C1.a i1 i2 y1 + (C1.c i1 i2 y1)⁻¹ * C1.a i i1 y := by
    have h := hTor1.2.2 i i1 i2 y hSame01.1 (hSame01.2.symm ▸ hSame12.1); rwa [hSame01.2] at h
  have hu2_inv : (h2.unit i1 j y1)⁻¹ = (h3.unit i2 j y2)⁻¹ * (C1.c i1 i2 y1)⁻¹ := by rw [← hu23, mul_inv, mul_comm]
  exact ⟨by calc h3.unit i2 j y2 * C1.c i i2 y = (h3.unit i2 j y2 * C1.c i1 i2 y1) * C1.c i i1 y := by rw [hc_coc]; ring
      _ = h1.unit i j y := by rw [hu23, hu12],
    by calc (h3.unit i2 j y2)⁻¹ * C1.a i i2 y + h3.shift i2 j y2
        = ((h3.unit i2 j y2)⁻¹ * (C1.c i1 i2 y1)⁻¹) * C1.a i i1 y + ((h3.unit i2 j y2)⁻¹ * C1.a i1 i2 y1 + h3.shift i2 j y2) := by rw [ha_coc]; ring
      _ = h1.shift i j y := by rw [← hu2_inv, hs23, hs12]⟩

private lemma h4el_fixed_mark_rigidity (h57 : T_5_7_calibrated_affine_equivalence_v1)
    {Lam : ℂ} {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    (hC1 : IsCalibratedAffineObject Lam C1) (hC2 : IsCalibratedAffineObject Lam C2)
    {h1 h2 : CalibratedAffineHom ι κ}
    (hh1 : IsCalibratedAffineComparison C1 C2 h1) (hh2 : IsCalibratedAffineComparison C1 C2 h2)
    (hBase : h1.base =ᶠ[𝓝 (0 : MPt)] h2.base) : CalibratedAffineComparisonGermEq C1 C2 h1 h2 := by
  obtain ⟨g1, ι', fι', S1, _, _, _, _, _, hRec1, _, _, _, hS1, hRS1, _⟩ := h4el_57_toRay h57 Lam ι C1 hC1
  obtain ⟨g2, κ', fκ', S2, _, _, _, _, _, hRec2, _, _, _, hS2, hRS2, _⟩ := h4el_57_toRay h57 Lam κ C2 hC2
  obtain ⟨_, eMetCal, _, _, heMetCal, _⟩ := (h4el_57_equivFix h57 Lam ι κ ι' κ' fι' fκ' C1 C2 S1 S2 g1 g2 hC1 hC2 hRec1 hRec2 hS1 hS2 hRS1 hRS2).2.2
  let a1 : {h : CalibratedAffineHom ι κ // IsCalibratedAffineComparison C1 C2 h} := ⟨h1, hh1⟩
  let a2 : {h : CalibratedAffineHom ι κ // IsCalibratedAffineComparison C1 C2 h} := ⟨h2, hh2⟩
  have hQeq : (Quot.mk (fun x y : {h : CalibratedAffineHom ι κ // IsCalibratedAffineComparison C1 C2 h} =>
      CalibratedAffineComparisonGermEq C1 C2 x.1 y.1) a1) = Quot.mk _ a2 :=
    Quot.inductionOn (eMetCal.symm (Quot.mk _ a1))
      (fun F hF => hF.symm.trans ((heMetCal a2 F).mpr (((heMetCal a1 F).mp hF).trans hBase)))
      (eMetCal.apply_symm_apply (Quot.mk _ a1))
  let sRel : Setoid {h : CalibratedAffineHom ι κ // IsCalibratedAffineComparison C1 C2 h} :=
    ⟨fun x y => CalibratedAffineComparisonGermEq C1 C2 x.1 y.1,
      ⟨fun x => h4el_germEq_refl hC2 x.2, fun {_ _} h => h4el_germEq_symm hC1 h, fun {_ _ _} h12 h23 => h4el_germEq_trans hC1 h12 h23⟩⟩
  exact Quotient.exact (s := sRel) hQeq

end Primitives

/-! ### 2. Block (3a) — Global Transport of `IsRootedOpRealStructureV1` with Gauge-Uniqueness -/

section GlobalTransport

private lemma h4el_block3a_transport
    (hGenLift : T_h_4c2d_general_rooted_real_lift_v1)
    (hEqv : T_h_4c2d_rooted_real_structure_equivalence_v1)
    (hAffComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (h57 : T_5_7_calibrated_affine_equivalence_v1) :
    ∀ {Λ : ℝ} {ι κ α₁ β₁ β₂ : Type} [Fintype α₁] [Fintype β₁] [Fintype β₂]
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {J_aff1 : CalibratedAffineHom ι ι} {c1 : ι → ι}
      {JOp1 : ι → F1ZSym → F1ZSym} {TOp1 : ι → ι → F1ZSym}
      {ZOp1 : ι → F1ZSym} {jMod1 : ι → OpModSec → OpModSec}
      {c12 : OpPhysicalComparison ι κ} {c21 : OpPhysicalComparison κ ι}
      {rbar1 r1 : MPt → ι → H3ModQ → Prop} {r2_0 : MPt → κ → H3ModQ → Prop}
      (Cbar1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => conjOpTuple O1) (fun _ => (0 : MPt)) rbar1)
      (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O1) (fun _ => (conjCalibratedAffineHom J_aff1).base 0) r1)
      (C2_0 : H1SlitProjectiveCalibrationAtlasV1 (α := β₂) (fun _ => O2) (fun _ => (0 : MPt)) r2_0),
      IsIndependentOperatorObjectV2 (Λ : ℂ) O1 → IsIndependentOperatorObjectV2 (Λ : ℂ) O2 →
      IsRootedOpRealStructureV1 O1 J_aff1 c1 JOp1 TOp1 ZOp1 jMod1 Cbar1 C1 →
      IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) c12.affHom →
      IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O1) c21.affHom →
      (fun x => c21.affHom.base (c12.affHom.base x)) =ᶠ[𝓝 (0 : MPt)] id →
      (fun x => c12.affHom.base (c21.affHom.base x)) =ᶠ[𝓝 (0 : MPt)] id →
      h4RootSliceStandardAtV1 C2_0 →
      (∀ (a b : Bool) (z : ℂ × ℂ), ∃ (j : κ) (q : H3ModQ),
        P1P1Same a b z (O2.modPatch j).1 (O2.modPatch j).2 (q 0, q 1) ∧ r2_0 0 j q) →
      let J_aff2 : CalibratedAffineHom κ κ :=
        h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O1))
          (h4CompAffHom (opToCalibratedAffine O1) c21.affHom J_aff1) (conjCalibratedAffineHom c12.affHom)
      IsCalibratedAffineRealityInvolution (opToCalibratedAffine O2) J_aff2 ∧
      (IsRealLorentzSpin c12.spin → IsRealCompatibleOpComparisonV1 O1 O2 J_aff1 J_aff2 c12) ∧
      (IsRealLorentzSpin c21.spin → IsRealCompatibleOpComparisonV1 O2 O1 J_aff2 J_aff1 c21) ∧
      ∃ (n : ℕ) (R2 : IndependentOperatorTuple (Fin n)) (ref2 : Fin n → κ)
        (chartSwap2 : Fin n → Fin n)
        (h_to2 : CalibratedAffineHom κ (Fin n)) (h_from2 : CalibratedAffineHom (Fin n) κ)
        (J_aff_R2 : CalibratedAffineHom (Fin n) (Fin n))
        (JOp2 : Fin n → F1ZSym → F1ZSym) (TOp2 : Fin n → Fin n → F1ZSym)
        (ZOp2 : Fin n → F1ZSym) (jMod2 : Fin n → OpModSec → OpModSec)
        (comp_R2 : OpPhysicalComparison (Fin n) (Fin n)) (γ : Type) (fγ : Fintype γ),
        letI := fγ; let R2bar := conjOpTuple R2
        let keep2 : MPt → Fin n → H3ModQ → Prop := fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R2.modDom 0 a
        let keep2Bar : MPt → Fin n → H3ModQ → Prop := fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R2bar.modDom 0 a
        ∃ (Cbar_R2 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R2bar) (fun _ => (0 : MPt)) keep2Bar)
          (C_R2 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R2) (fun _ => (conjCalibratedAffineHom J_aff_R2).base 0) keep2)
          (old2 : γ → β₂),
          (∀ a : γ, (0 : MPt) ∈ C2_0.X (old2 a)) ∧
          (conjCalibratedAffineHom J_aff_R2).base 0 = 0 ∧
          IsIndependentOperatorObjectV2 (Λ : ℂ) R2 ∧
          IsIndependentOperatorObjectV2 (Λ : ℂ) R2bar ∧
          IsOpFiniteRefinementV2 O2 R2 ref2 ∧
          (∀ i, chartSwap2 (chartSwap2 i) = i) ∧
          h_to2.base = id ∧ h_from2.base = id ∧
          IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine R2) h_to2 ∧
          IsCalibratedAffineComparison (opToCalibratedAffine R2) (opToCalibratedAffine O2) h_from2 ∧
          CalibratedAffineComparisonGermEq (opToCalibratedAffine O2) (opToCalibratedAffine O2)
            (h4CompAffHom (opToCalibratedAffine R2) h_to2 h_from2) (idCalibratedAffineHom (opToCalibratedAffine O2)) ∧
          CalibratedAffineComparisonGermEq (opToCalibratedAffine R2) (opToCalibratedAffine R2)
            (h4CompAffHom (opToCalibratedAffine O2) h_from2 h_to2) (idCalibratedAffineHom (opToCalibratedAffine R2)) ∧
          CalibratedAffineComparisonGermEq (opToCalibratedAffine R2)
            (conjCalibratedAffineTuple (opToCalibratedAffine R2)) J_aff_R2
            (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O2))
              (h4CompAffHom (opToCalibratedAffine O2) h_from2 J_aff2) (conjCalibratedAffineHom h_to2)) ∧
          h4RootSliceStandardAtV1 Cbar_R2 ∧ h4RootSliceStandardAtV1 C_R2 ∧
          (∀ a : γ, Cbar_R2.index a = C_R2.index a ∧ C2_0.index (old2 a) = ref2 (C_R2.index a) ∧
            Cbar_R2.X a = Set.univ ∧ C_R2.X a = Set.univ ∧
            Cbar_R2.V a = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ C_R2.V a}) ∧
          (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt),
            Cbar_R2.flat 0 I z = star (C_R2.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) ∧
          IsRootedOpRealStructureV1 R2 J_aff_R2 chartSwap2 JOp2 TOp2 ZOp2 jMod2 Cbar_R2 C_R2 ∧
          comp_R2.affHom = conjCalibratedAffineHom J_aff_R2 ∧ comp_R2.spin = 1 ∧
          (∀ i, comp_R2.kOp i (chartSwap2 i) = JOp2 i ∧ comp_R2.FMod i (chartSwap2 i) = jMod2 i) ∧
          (∀ i j, comp_R2.TOp i j (chartSwap2 i) (chartSwap2 j) = TOp2 i j) ∧
          (∀ h_eq : comp_R2.affHom.base 0 = (conjCalibratedAffineHom J_aff_R2).base 0,
            IsRootedOpPhysicalComparisonV1 R2bar R2 1 (fun _ => 1) id id comp_R2 Cbar_R2 (h_eq.symm ▸ C_R2)) ∧
          (∀ s : ℂ, s ≠ 1 →
            ¬ IsRootedOpRealStructureV1 R2 J_aff_R2 chartSwap2 JOp2 TOp2 ZOp2
              (fun i v => opModSmul s (jMod2 i v)) Cbar_R2 C_R2) ∧
          (∀ {J_aff_R2' : CalibratedAffineHom (Fin n) (Fin n)}
            {JOp2' : Fin n → F1ZSym → F1ZSym} {TOp2' : Fin n → Fin n → F1ZSym}
            {ZOp2' : Fin n → F1ZSym} {jMod2' : Fin n → OpModSec → OpModSec}
            {comp_R2' : OpPhysicalComparison (Fin n) (Fin n)}
            (C_R2' : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R2)
              (fun _ => (conjCalibratedAffineHom J_aff_R2').base 0) keep2),
            (∀ h0 : (conjCalibratedAffineHom J_aff_R2).base 0 = (conjCalibratedAffineHom J_aff_R2').base 0, h0 ▸ C_R2 = C_R2') →
            IsRootedOpRealStructureV1 R2 J_aff_R2' chartSwap2 JOp2' TOp2' ZOp2' jMod2' Cbar_R2 C_R2' →
            comp_R2'.affHom = conjCalibratedAffineHom J_aff_R2' → comp_R2'.spin = 1 →
            (∀ i, comp_R2'.kOp i (chartSwap2 i) = JOp2' i ∧ comp_R2'.FMod i (chartSwap2 i) = jMod2' i) →
            (∀ i j, comp_R2'.TOp i j (chartSwap2 i) (chartSwap2 j) = TOp2' i j) →
            (∀ h_eq' : comp_R2'.affHom.base 0 = (conjCalibratedAffineHom J_aff_R2').base 0,
              IsRootedOpPhysicalComparisonV1 R2bar R2 1 (fun _ => 1) id id comp_R2' Cbar_R2 (h_eq'.symm ▸ C_R2')) →
            CalibratedAffineComparisonGermEq (opToCalibratedAffine R2) (conjCalibratedAffineTuple (opToCalibratedAffine R2)) J_aff_R2 J_aff_R2' →
            ∃ P : Fin n → F1ZSym,
              RootedOpRealNormalizedIsoV1 R2 chartSwap2 J_aff_R2 J_aff_R2' JOp2 JOp2' TOp2 TOp2' ZOp2 ZOp2' jMod2 jMod2' P ∧
              ∀ P' : Fin n → F1ZSym,
                RootedOpRealNormalizedIsoV1 R2 chartSwap2 J_aff_R2 J_aff_R2' JOp2 JOp2' TOp2 TOp2' ZOp2 ZOp2' jMod2 jMod2' P' →
                let J_rev := conjCalibratedAffineHom J_aff_R2; let J_rev' := conjCalibratedAffineHom J_aff_R2'
                ∃ W_eq : Fin n → Set F1PhasePt,
                  (∀ i, IsOpen (W_eq i) ∧ f1IsConic (W_eq i) ∧
                    W_eq i ⊆ opCompDtgt R2bar R2 J_rev i (chartSwap2 i) ∩ opCompDtgt R2bar R2 J_rev' i (chartSwap2 i) ∧
                    f1ZEqOn (W_eq i) (P' i) (P i)) ∧
                  (∀ (i : Fin n) (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ), t' ≠ 0 →
                    AtlasInChart R2bar.OY (R2bar.Q 0 ab1 ab2 z) i → AtlasInChart R2.OY (R2.Q 0 ab1' ab2' z') (chartSwap2 i) →
                    atlasCoord R2bar.phiY (R2bar.Q 0 ab1 ab2 z) i ∈ J_rev.Vsrc i → atlasCoord R2bar.phiY (R2bar.Q 0 ab1 ab2 z) i ∈ J_rev'.Vsrc i →
                    atlasCoord R2.phiY (R2.Q 0 ab1' ab2' z') (chartSwap2 i) ∈ J_rev.Vtgt (chartSwap2 i) →
                    atlasCoord R2.phiY (R2.Q 0 ab1' ab2' z') (chartSwap2 i) ∈ J_rev'.Vtgt (chartSwap2 i) →
                    AtlasMapsTo R2bar.OY R2bar.phiY R2.OY R2.phiY J_rev.Vsrc J_rev.f (R2bar.Q 0 ab1 ab2 z) (R2.Q 0 ab1' ab2' z') →
                    AtlasMapsTo R2bar.OY R2bar.phiY R2.OY R2.phiY J_rev'.Vsrc J_rev'.f (R2bar.Q 0 ab1 ab2 z) (R2.Q 0 ab1' ab2' z') →
                    f1ContactToPhase (atlasCoord R2.phiY (R2.Q 0 ab1' ab2' z') (chartSwap2 i)) t' ∈ W_eq i)) := by
  intro Λ ι κ α₁ β₁ β₂ _ _ _ O1 O2 J_aff1 c1 JOp1 TOp1 ZOp1 jMod1 c12 c21 rbar1 r1 r2_0
    Cbar1 C1 C2_0 hO1 hO2 hReal1 hc12_aff hc21_aff hInv12 hInv21 hC2_std hC2_cov
  have hStarLam : star (Λ : ℂ) = (Λ : ℂ) := Complex.conj_ofReal Λ
  have hJ1 : IsCalibratedAffineRealityInvolution (opToCalibratedAffine O1) J_aff1 := hReal1.1
  have hC1b : IsCalibratedAffineObject (Λ : ℂ) (conjCalibratedAffineTuple (opToCalibratedAffine O1)) :=
    hStarLam ▸ h4el_57_conjObj h57 (Λ : ℂ) _ _ (h4el_calObj hO1)
  have hC2b : IsCalibratedAffineObject (Λ : ℂ) (conjCalibratedAffineTuple (opToCalibratedAffine O2)) :=
    hStarLam ▸ h4el_57_conjObj h57 (Λ : ℂ) _ _ (h4el_calObj hO2)
  let J_aff2 : CalibratedAffineHom κ κ :=
    h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O1))
      (h4CompAffHom (opToCalibratedAffine O1) c21.affHom J_aff1) (conjCalibratedAffineHom c12.affHom)
  have hJ2_comp : IsCalibratedAffineComparison (opToCalibratedAffine O2) (conjCalibratedAffineTuple (opToCalibratedAffine O2)) J_aff2 :=
    hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4el_calObj hO2) hC1b hC2b
      (hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4el_calObj hO2) (h4el_calObj hO1) hC1b hc21_aff hJ1.1)
      (h4el_57_conjComp h57 _ _ _ _ _ hc12_aff)
  have hJ2_rev : IsCalibratedAffineComparison (conjCalibratedAffineTuple (opToCalibratedAffine O2)) (opToCalibratedAffine O2) (conjCalibratedAffineHom J_aff2) := by
    have h := h4el_57_conjComp h57 _ _ _ _ _ hJ2_comp
    rwa [h4el_57_conjTupleInvol h57 _ (opToCalibratedAffine O2)] at h
  have ht21 : Filter.Tendsto c21.affHom.base (𝓝 0) (𝓝 0) := by
    simpa [hc21_aff.2.1] using hc21_aff.1.continuousAt.tendsto
  have htJ1 : Filter.Tendsto J_aff1.base (𝓝 0) (𝓝 0) := by
    simpa [hJ1.1.2.1] using hJ1.1.1.continuousAt.tendsto
  have htSig : Filter.Tendsto LorentzWavePair.sigma (𝓝 0) (𝓝 0) := by
    simpa [h4el_sigma_zero] using (h4el_cont_sigma.continuousAt (x := (0 : MPt))).tendsto
  have hJ2_sq1 : (fun x => (conjCalibratedAffineHom J_aff2).base (J_aff2.base x)) =ᶠ[𝓝 (0 : MPt)] id := by
    have h1 := hInv12.comp_tendsto (htSig.comp (htJ1.comp ht21))
    have h2 := hJ1.2.2.1.comp_tendsto ht21
    filter_upwards [h1, h2, hInv21] with x hx1 hx2 hx3
    dsimp only [Function.comp_apply, id_eq, J_aff2, h4CompAffHom, conjCalibratedAffineHom, conjBaseMap] at hx1 hx2 hx3 ⊢
    rw [h4el_sigma_invol, h4el_sigma_invol, hx1, hx2, hx3]
  have hJ2_sq2 : (fun x => J_aff2.base ((conjCalibratedAffineHom J_aff2).base x)) =ᶠ[𝓝 (0 : MPt)] id := by
    have h1 := hInv12.comp_tendsto (htSig.comp (htJ1.comp (ht21.comp htSig)))
    have h2 := hJ1.2.2.1.comp_tendsto (ht21.comp htSig)
    have h3 := hInv21.comp_tendsto htSig
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    dsimp only [Function.comp_apply, id_eq, J_aff2, h4CompAffHom, conjCalibratedAffineHom, conjBaseMap] at hx1 hx2 hx3 ⊢
    rw [h4el_sigma_invol, hx1, hx2, hx3, h4el_sigma_invol]
  have hJ2 : IsCalibratedAffineRealityInvolution (opToCalibratedAffine O2) J_aff2 := ⟨hJ2_comp, hJ2_rev, hJ2_sq1, hJ2_sq2⟩
  have hc12_real : IsRealLorentzSpin c12.spin → IsRealCompatibleOpComparisonV1 O1 O2 J_aff1 J_aff2 c12 := fun hSp =>
    ⟨hSp, h4el_fixed_mark_rigidity h57 (h4el_calObj hO1) hC2b
      (hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4el_calObj hO1) (h4el_calObj hO2) hC2b hc12_aff hJ2.1)
      (hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4el_calObj hO1) hC1b hC2b hJ1.1 (h4el_57_conjComp h57 _ _ _ _ _ hc12_aff))
      (by filter_upwards [hInv12] with x hx
          dsimp only [Function.comp_apply, id_eq, J_aff2, h4CompAffHom, conjCalibratedAffineHom, conjBaseMap] at hx ⊢
          rw [hx])⟩
  have hc21_real : IsRealLorentzSpin c21.spin → IsRealCompatibleOpComparisonV1 O2 O1 J_aff2 J_aff1 c21 := fun hSp =>
    ⟨hSp, h4el_fixed_mark_rigidity h57 (h4el_calObj hO2) hC1b
      (hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4el_calObj hO2) (h4el_calObj hO1) hC1b hc21_aff hJ1.1)
      (hAffComp (Λ : ℂ) _ _ _ _ _ _ _ _ (h4el_calObj hO2) hC2b hC1b hJ2.1 (h4el_57_conjComp h57 _ _ _ _ _ hc21_aff))
      (by have h1 := hInv12.comp_tendsto (htSig.comp (htJ1.comp ht21))
          filter_upwards [h1] with x hx
          dsimp only [Function.comp_apply, id_eq, J_aff2, h4CompAffHom, conjCalibratedAffineHom, conjBaseMap] at hx ⊢
          rw [h4el_sigma_invol, hx, h4el_sigma_invol])⟩
  obtain ⟨n, R2, ref2, chartSwap2, h_to2, h_from2, J_aff_R2, JOp2, TOp2, ZOp2, jMod2, comp_R2, γ, fγ, Cbar_R2, C_R2, old2,
    hOld2, hJR2_b0, hR2, hR2bar, hRef2, hSwap2, hTo2_b, hFrom2_b, hTo2, hFrom2, hTF_id, hFT_id, _, hJR2_germ,
    hCbar_std, hC_R2_std, hC_idx, _, _, hC_fl, _, _, hReal_R2, hAff_R2, hSpin_R2, hKF_R2, hT_R2, hComp_R2, hRig_R2⟩ :=
    hGenLift.1 C2_0 hO2 hJ2 hC2_std hC2_cov
  refine ⟨hJ2, hc12_real, hc21_real, n, R2, ref2, chartSwap2, h_to2, h_from2, J_aff_R2, JOp2, TOp2, ZOp2, jMod2, comp_R2, γ, fγ,
    Cbar_R2, C_R2, old2, hOld2, hJR2_b0, hR2, hR2bar, hRef2, hSwap2, hTo2_b, hFrom2_b, hTo2, hFrom2,
    hTF_id, hFT_id, hJR2_germ, hCbar_std, hC_R2_std, hC_idx, hC_fl,
    hReal_R2, hAff_R2, hSpin_R2, hKF_R2, hT_R2, hComp_R2, hRig_R2, ?_⟩
  intro J_aff_R2' JOp2' TOp2' ZOp2' jMod2' comp_R2' C_R2' hC_eq hReal_R2' hAff_R2' hSpin_R2' hKF_R2' hT_R2' hComp_R2' hGerm
  have hBaseEq1 : comp_R2.affHom.base 0 = (conjCalibratedAffineHom J_aff_R2).base 0 := by rw [hAff_R2]
  have hBaseEq2 : comp_R2'.affHom.base 0 = (conjCalibratedAffineHom J_aff_R2').base 0 := by rw [hAff_R2']
  have hEquiv : RootedOpRealEquivV1 R2 chartSwap2 J_aff_R2 J_aff_R2' JOp2 JOp2' TOp2 TOp2' ZOp2 ZOp2' jMod2 jMod2' :=
    (hEqv.2.2.1.1 Cbar_R2 (hBaseEq1.symm ▸ C_R2) (hBaseEq2.symm ▸ C_R2') hR2 hR2bar
      (by rw [hBaseEq1, hJR2_b0]; exact h4el_locData0 hR2)
      (by have : ∀ (x0 : MPt) (hx : x0 = (conjCalibratedAffineHom J_aff_R2).base 0),
              h4RootSliceStandardAtV1 (hx.symm ▸ C_R2 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R2) (fun _ => x0) _) := by
            rintro _ rfl; exact hC_R2_std
          exact this _ hBaseEq1)
      (fun h0 => by
        have : ∀ (x1 x2 : MPt) (h1 : x1 = (conjCalibratedAffineHom J_aff_R2).base 0) (h2 : x2 = (conjCalibratedAffineHom J_aff_R2').base 0)
            (h12 : x1 = x2), h12 ▸ (h1.symm ▸ C_R2 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R2) (fun _ => x1) _) =
              (h2.symm ▸ C_R2' : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R2) (fun _ => x2) _) := by
          rintro _ _ rfl rfl h12; exact hC_eq h12
        exact this _ _ hBaseEq1 hBaseEq2 h0)
      hAff_R2 hAff_R2' (hSpin_R2.trans hSpin_R2'.symm)
      (fun i => ⟨(hKF_R2 i).1, (hKF_R2' i).1, (hKF_R2 i).2, (hKF_R2' i).2⟩)
      (fun i j => ⟨hT_R2 i j, hT_R2' i j⟩)
      (hComp_R2 hBaseEq1) (hComp_R2' hBaseEq2)
      (fun h1 => by
        have : ∀ (x1 : MPt) (hx : x1 = (conjCalibratedAffineHom J_aff_R2).base 0) (hx' : x1 = (conjCalibratedAffineHom J_aff_R2).base 0),
            hx' ▸ (hx.symm ▸ C_R2 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R2) (fun _ => x1) _) = C_R2 := by
          rintro _ rfl _; rfl
        rw [this _ hBaseEq1 h1]; exact hReal_R2)
      (fun h2 => by
        have : ∀ (x2 : MPt) (hx : x2 = (conjCalibratedAffineHom J_aff_R2').base 0) (hx' : x2 = (conjCalibratedAffineHom J_aff_R2').base 0),
            hx' ▸ (hx.symm ▸ C_R2' : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R2) (fun _ => x2) _) = C_R2' := by
          rintro _ rfl _; rfl
        rw [this _ hBaseEq2 h2]; exact hReal_R2')).mpr hGerm
  obtain ⟨P, hIsoP⟩ := hEquiv
  exact ⟨P, hIsoP, fun P' hIsoP' => ((hEqv.1 Cbar_R2 hR2).2.1 C_R2 C_R2' hReal_R2 hReal_R2' hIsoP).2 hIsoP'⟩

end GlobalTransport

/-! ### 3. Block (3b) — Moving-Point Composition of `IsRealCompatibleOpComparisonV1` -/

section MovingComposition

/-- Saturated pullback of an open atlas neighborhood along a holomorphic atlas map. -/
private lemma h4el_atlasNbhd_pull {ι κ : Type} {U1 : ι → Set P9Pt} {O1 : ι → ι → Set P9Pt} {phi1 : ι → ι → P9Pt → P9Pt}
    {U2 : κ → Set P9Pt} {O2 : κ → κ → Set P9Pt} {phi2 : κ → κ → P9Pt → P9Pt}
    {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt} {W2 : κ → Set P9Pt}
    (hA1 : IsHoloAtlas 5 U1 O1 phi1) (hA2 : IsHoloAtlas 5 U2 O2 phi2)
    (hVo : ∀ i, IsOpen (V i) ∧ V i ⊆ U1 i) (hMap : IsAtlasMapOn O1 phi1 O2 phi2 V f)
    (hW2o : ∀ j, IsOpen (W2 j) ∧ W2 j ⊆ U2 j) :
    let P : ι → Set P9Pt := fun i => {y ∈ U1 i | ∃ p : ι × P9Pt, AtlasSame O1 phi1 (i, y) p ∧ p.2 ∈ V p.1 ∧ AtlasIn O2 phi2 W2 (f p)}
    (∀ i, IsOpen (P i) ∧ P i ⊆ U1 i) ∧
    (∀ p q, AtlasSame O1 phi1 p q → (p.2 ∈ P p.1 ↔ q.2 ∈ P q.1)) ∧
    (∀ p, AtlasIn O1 phi1 P p ↔ ∃ p', AtlasSame O1 phi1 p p' ∧ p'.2 ∈ V p'.1 ∧ AtlasIn O2 phi2 W2 (f p')) := by
  intro P
  have hSat : ∀ p q, AtlasSame O1 phi1 p q → (p.2 ∈ P p.1 ↔ q.2 ∈ P q.1) := fun p q hS =>
    ⟨fun ⟨_, r, hrS, hrV, hrW⟩ => ⟨hS.2 ▸ (hA1.2.1 q.1 p.1).2 (hA1.2.2.2.2.1 p.1 q.1 hS.1),
       r, h4el_atlasSame_trans hA1 (h4el_atlasSame_symm hA1 hS) hrS, hrV, hrW⟩,
     fun ⟨_, r, hrS, hrV, hrW⟩ => ⟨(hA1.2.1 p.1 q.1).2 hS.1, r, h4el_atlasSame_trans hA1 hS hrS, hrV, hrW⟩⟩
  refine ⟨fun i => ⟨isOpen_iff_mem_nhds.mpr fun y ⟨hyU, p, hSp, hpV, ⟨q, hSq, hqW⟩⟩ => by
    obtain ⟨j0, hIn_j0, hDiff_j0⟩ := hMap.2 p hpV
    have hIn0 : AtlasInChart O2 (f p) j0 := hIn_j0.self_of_nhds
    have hS01 : AtlasSame O2 phi2 (j0, atlasCoord phi2 (f p) j0) q :=
      h4el_atlasSame_trans hA2 (h4el_atlasSame_symm hA2 (h4el_atlasSame_chart (phiA := phi2) hIn0)) hSq
    have hContPhi1 : ContinuousAt (phi1 i p.1) y := (hA1.2.2.2.1 i p.1).continuousOn.continuousAt ((hA1.2.1 i p.1).1.mem_nhds hSp.1)
    have hContF : ContinuousAt (fun x => atlasCoord phi2 (f (p.1, x)) j0) (phi1 i p.1 y) := hSp.2.symm ▸ hDiff_j0.continuousAt
    have hContPhi2 : ContinuousAt (phi2 j0 q.1) (atlasCoord phi2 (f (p.1, phi1 i p.1 y)) j0) :=
      hSp.2.symm ▸ (hA2.2.2.2.1 j0 q.1).continuousOn.continuousAt ((hA2.2.1 j0 q.1).1.mem_nhds hS01.1)
    have hContG : ContinuousAt (fun z => atlasCoord phi2 (f (p.1, phi1 i p.1 z)) j0) y :=
      hContF.comp hContPhi1
    have hContPhi2G : ContinuousAt (fun z => phi2 j0 q.1 (atlasCoord phi2 (f (p.1, phi1 i p.1 z)) j0)) y :=
      ContinuousAt.comp (f := fun z => atlasCoord phi2 (f (p.1, phi1 i p.1 z)) j0) (g := phi2 j0 q.1) hContPhi2 hContG
    filter_upwards [(hA1.1 i).mem_nhds hyU, (hA1.2.1 i p.1).1.mem_nhds hSp.1,
      hContPhi1.eventually ((hVo p.1).1.mem_nhds (hSp.2.symm ▸ hpV)),
      hContPhi1.eventually (hSp.2.symm ▸ hIn_j0),
      hContG.eventually ((hA2.2.1 j0 q.1).1.mem_nhds (by simpa [hSp.2] using hS01.1)),
      hContPhi2G.eventually ((hW2o q.1).1.mem_nhds (by simpa [hSp.2, hS01.2] using hqW))] with z hzU hzO hzV hzIn hzO2 hzW2
    have hSz := h4el_atlasSame_trans hA2 (h4el_atlasSame_chart (phiA := phi2) hzIn) (h4el_atlasSame_chart (phiA := phi2) hzO2)
    exact ⟨hzU, (p.1, phi1 i p.1 z), ⟨hzO, rfl⟩, hzV, ⟨(q.1, phi2 j0 q.1 (atlasCoord phi2 (f (p.1, phi1 i p.1 z)) j0)), hSz, hzW2⟩⟩, fun _ h => h.1⟩,
    hSat, fun p => ⟨fun ⟨q, hSq, hqP⟩ => let ⟨_, r, hrS, hrV, hrW⟩ := hqP; ⟨r, h4el_atlasSame_trans hA1 hSq hrS, hrV, hrW⟩,
      fun ⟨r, hrS, hrV, hrW⟩ => ⟨r, hrS, (hVo r.1).2 hrV, r, h4el_atlasSame_refl hA1 ((hVo r.1).2 hrV), hrV, hrW⟩⟩⟩

/-- Evaluate `h4CompAffHom` `(f, unit, shift)` at any chosen intermediate chart `j` using comparison cocycle laws. -/
private lemma h4el_compAff_eval {ι₁ ι₂ ι₃ : Type} {C1 : CalibratedAffineTuple ι₁}
    {C2 : CalibratedAffineTuple ι₂} {C3 : CalibratedAffineTuple ι₃}
    {hA : CalibratedAffineHom ι₁ ι₂} {hB : CalibratedAffineHom ι₂ ι₃}
    (hA1 : IsHoloAtlas 5 C1.U C1.O C1.phi) (hA2 : IsHoloAtlas 5 C2.U C2.O C2.phi) (hA3 : IsHoloAtlas 5 C3.U C3.O C3.phi)
    (hC1_id : ∀ i y, y ∈ C1.U i → C1.c i i y = 1 ∧ C1.a i i y = 0)
    (hC3_id : ∀ k z, z ∈ C3.U k → C3.c k k z = 1 ∧ C3.a k k z = 0)
    (hAcoc : ∀ i i2 j j2 y y2, y ∈ hA.Vsrc i → y2 ∈ hA.Vsrc i2 → AtlasSame C1.O C1.phi (i, y) (i2, y2) →
      AtlasInChart C2.O (hA.f (i, y)) j → AtlasInChart C2.O (hA.f (i2, y2)) j2 →
      hA.unit i2 j2 y2 * C1.c i i2 y = C2.c j j2 (atlasCoord C2.phi (hA.f (i, y)) j) * hA.unit i j y ∧
      (hA.unit i2 j2 y2)⁻¹ * C1.a i i2 y + hA.shift i2 j2 y2 =
        (C2.c j j2 (atlasCoord C2.phi (hA.f (i, y)) j))⁻¹ * hA.shift i j y + C2.a j j2 (atlasCoord C2.phi (hA.f (i, y)) j))
    (hBmap : IsAtlasMapOn C2.O C2.phi C3.O C3.phi hB.Vsrc hB.f)
    (hBcoc : ∀ j j2 k k2 w w2, w ∈ hB.Vsrc j → w2 ∈ hB.Vsrc j2 → AtlasSame C2.O C2.phi (j, w) (j2, w2) →
      AtlasInChart C3.O (hB.f (j, w)) k → AtlasInChart C3.O (hB.f (j2, w2)) k2 →
      hB.unit j2 k2 w2 * C2.c j j2 w = C3.c k k2 (atlasCoord C3.phi (hB.f (j, w)) k) * hB.unit j k w ∧
      (hB.unit j2 k2 w2)⁻¹ * C2.a j j2 w + hB.shift j2 k2 w2 =
        (C3.c k k2 (atlasCoord C3.phi (hB.f (j, w)) k))⁻¹ * hB.shift j k w + C3.a k k2 (atlasCoord C3.phi (hB.f (j, w)) k))
    (hA_sub : ∀ i, hA.Vsrc i ⊆ C1.U i)
    {i : ι₁} {j : ι₂} {k : ι₃} {y : P9Pt} (hy : y ∈ hA.Vsrc i)
    (hIn2 : AtlasInChart C2.O (hA.f (i, y)) j)
    (hw : atlasCoord C2.phi (hA.f (i, y)) j ∈ hB.Vsrc j)
    (hIn3 : AtlasInChart C3.O (hB.f (j, atlasCoord C2.phi (hA.f (i, y)) j)) k) :
    let w := atlasCoord C2.phi (hA.f (i, y)) j
    y ∈ (h4CompAffHom C2 hA hB).Vsrc i ∧
    AtlasSame C3.O C3.phi ((h4CompAffHom C2 hA hB).f (i, y)) (hB.f (j, w)) ∧
    (h4CompAffHom C2 hA hB).unit i k y = hB.unit j k w * hA.unit i j y ∧
    (h4CompAffHom C2 hA hB).shift i k y = (hB.unit j k w)⁻¹ * hA.shift i j y + hB.shift j k w := by
  intro w
  have hEx : ∃ j', AtlasInChart C2.O (hA.f (i, y)) j' ∧ atlasCoord C2.phi (hA.f (i, y)) j' ∈ hB.Vsrc j' := ⟨j, hIn2, hw⟩
  set j' := hEx.choose; set w' := atlasCoord C2.phi (hA.f (i, y)) j'
  have hS_jj' : AtlasSame C2.O C2.phi (j, w) (j', w') := h4el_atlasSame_trans hA2 (h4el_atlasSame_symm hA2 ⟨hIn2, rfl⟩) ⟨hEx.choose_spec.1, rfl⟩
  have hS_f : AtlasSame C3.O C3.phi (hB.f (j', w')) (hB.f (j, w)) := hBmap.1 (j', w') (j, w) hEx.choose_spec.2 hw (h4el_atlasSame_symm hA2 hS_jj')
  have hIn3' : AtlasInChart C3.O (hB.f (j', w')) k := (h4el_atlasSame_trans hA3 hS_f (h4el_atlasSame_chart (phiA := C3.phi) hIn3)).1
  have hF_eq : (h4CompAffHom C2 hA hB).f (i, y) = hB.f (j', w') := by simp [h4CompAffHom, hEx, j', w']
  have hU_eq : (h4CompAffHom C2 hA hB).unit i k y = hB.unit j' k w' * hA.unit i j' y := by simp [h4CompAffHom, hEx, j', w']
  have hSh_eq : (h4CompAffHom C2 hA hB).shift i k y = (hB.unit j' k w')⁻¹ * hA.shift i j' y + hB.shift j' k w' := by simp [h4CompAffHom, hEx, j', w']
  have hA1c := hAcoc i i j j' y y hy hy (h4el_atlasSame_refl hA1 (hA_sub i hy)) hIn2 hEx.choose_spec.1
  have hB1c := hBcoc j j' k k w w' hw hEx.choose_spec.2 hS_jj' hIn3 hIn3'
  have h1id := hC1_id i y (hA_sub i hy)
  have h3id := hC3_id k (atlasCoord C3.phi (hB.f (j, w)) k) ((hA3.2.1 k (hB.f (j, w)).1).2 (hA3.2.2.2.2.1 (hB.f (j, w)).1 k hIn3))
  rw [h1id.1, h1id.2, mul_one, mul_zero, zero_add] at hA1c
  rw [h3id.1, h3id.2, one_mul, inv_one, one_mul, add_zero] at hB1c
  refine ⟨⟨hy, hEx⟩, hF_eq ▸ hS_f, ?_, ?_⟩
  · rw [hU_eq, hA1c.1]; calc hB.unit j' k w' * (C2.c j j' w * hA.unit i j y)
        = (hB.unit j' k w' * C2.c j j' w) * hA.unit i j y := by ring
      _ = hB.unit j k w * hA.unit i j y := by rw [hB1c.1]
  · rw [hSh_eq, hA1c.2]
    have hInv : (hB.unit j' k w')⁻¹ * (C2.c j j' w)⁻¹ = (hB.unit j k w)⁻¹ := by rw [← hB1c.1, mul_inv, mul_comm]
    calc (hB.unit j' k w')⁻¹ * ((C2.c j j' w)⁻¹ * hA.shift i j y + C2.a j j' w) + hB.shift j' k w'
        = ((hB.unit j' k w')⁻¹ * (C2.c j j' w)⁻¹) * hA.shift i j y + ((hB.unit j' k w')⁻¹ * C2.a j j' w + hB.shift j' k w') := by ring
      _ = (hB.unit j k w)⁻¹ * hA.shift i j y + hB.shift j k w := by rw [hInv, hB1c.2]

private lemma h4el_block3b_moving_comp
    (hEqv : T_h_4c2d_rooted_real_structure_equivalence_v1)
    (h57 : T_5_7_calibrated_affine_equivalence_v1) :
    ∀ {Lam : ℂ} {ι κ μ : Type}
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ} {O3 : IndependentOperatorTuple μ}
      {rho2 rho3 rho13 : ℝ} {E2 E3 E13 : Point → Matrix Index Index ℂ}
      {phi2 psi2 phi3 psi3 phi13 psi13 : Point → Point}
      {J1 : CalibratedAffineHom ι ι} {J2 : CalibratedAffineHom κ κ} {J3 : CalibratedAffineHom μ μ}
      {c12 : OpPhysicalComparison ι κ} {c23 : OpPhysicalComparison κ μ} {c13 : OpPhysicalComparison ι μ}
      (Ω₂ : Set MPt) (W2 : κ → Set P9Pt),
      let C1 := opToCalibratedAffine O1; let C2 := opToCalibratedAffine O2; let C3 := opToCalibratedAffine O3
      let C2b := conjCalibratedAffineTuple C2; let C3b := conjCalibratedAffineTuple C3
      let x2 : MPt := c12.affHom.base 0
      let hL23 : CalibratedAffineHom κ μ := h4CompAffHom C3 c23.affHom J3
      let hR23 : CalibratedAffineHom κ μ := h4CompAffHom C2b J2 (conjCalibratedAffineHom c23.affHom)
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 → IsIndependentOperatorObjectV2 Lam O3 →
      IsCalibratedAffineRealityInvolution C1 J1 → IsCalibratedAffineRealityInvolution C2 J2 → IsCalibratedAffineRealityInvolution C3 J3 →
      IsCalibratedAffinePhysicalArrow C1 C2 rho2 E2 phi2 psi2 c12.affHom c12.spin →
      IsCalibratedAffinePhysicalArrow C2 C3 rho3 E3 phi3 psi3 c23.affHom c23.spin →
      IsCalibratedAffinePhysicalArrow C1 C3 rho13 E13 phi13 psi13 c13.affHom c13.spin →
      IsRealCompatibleOpComparisonV1 O1 O2 J1 J2 c12 → IsRealCompatibleOpComparisonV1 O2 O3 J2 J3 c23 →
      c13.spin = c23.spin * c12.spin →
      CalibratedAffineComparisonGermEq C1 C3 c13.affHom (h4CompAffHom C2 c12.affHom c23.affHom) →
      IsOpen Ω₂ → IsPreconnected Ω₂ → (0 : MPt) ∈ Ω₂ → x2 ∈ Ω₂ →
      AnalyticOnNhd ℂ hL23.base Ω₂ → AnalyticOnNhd ℂ hR23.base Ω₂ →
      IsAtlasNbhd C2.U C2.O C2.phi W2 {p | ∃ ab1 ab2 z, p = C2.Q x2 ab1 ab2 z} →
      (∀ p : κ × P9Pt, AtlasIn C2.O C2.phi W2 p → AtlasIn C2.O C2.phi hL23.Vsrc p ∧ AtlasIn C2.O C2.phi hR23.Vsrc p) →
      (∀ (p : κ × P9Pt) (q : μ × P9Pt), AtlasIn C2.O C2.phi W2 p →
        (AtlasMapsTo C2.O C2.phi C3b.O C3b.phi hL23.Vsrc hL23.f p q ↔
          AtlasMapsTo C2.O C2.phi C3b.O C3b.phi hR23.Vsrc hR23.f p q)) →
      (∀ (i i2 : κ) (j : μ) (y y2 : P9Pt),
        y ∈ hL23.Vsrc i → y2 ∈ hR23.Vsrc i2 → AtlasIn C2.O C2.phi W2 (i, y) → AtlasSame C2.O C2.phi (i, y) (i2, y2) →
        AtlasInChart C3b.O (hL23.f (i, y)) j → AtlasInChart C3b.O (hR23.f (i2, y2)) j →
        hR23.unit i2 j y2 * C2.c i i2 y = hL23.unit i j y ∧ (hR23.unit i2 j y2)⁻¹ * C2.a i i2 y + hR23.shift i2 j y2 = hL23.shift i j y) →
      IsAtlasNbhd C3.U C3.O C3.phi J3.Vsrc {p | ∃ ab1 ab2 z, p = C3.Q (c13.affHom.base 0) ab1 ab2 z} →
      let c13_cent : OpPhysicalComparison ι μ := { c13 with spin := FullSpinGroup.central * c13.spin }
      IsRealCompatibleOpComparisonV1 O1 O3 J1 J3 c13 ∧ IsRealCompatibleOpComparisonV1 O1 O3 J1 J3 c13_cent ∧
      FullSpinGroup.central ≠ 1 ∧ ¬ OpPhysicalHomEquivV2 O1 O3 c13 c13_cent := by
  intro Lam ι κ μ O1 O2 O3 rho2 rho3 rho13 E2 E3 E13 phi2 psi2 phi3 psi3 phi13 psi13 J1 J2 J3 c12 c23 c13 Ω₂ W2
    C1 C2 C3 C2b C3b x2 hL23 hR23 hO1 hO2 hO3 hJ1 hJ2 hJ3 hc12_arr hc23_arr hc13_arr hc12_r hc23_r hSpin13 hGerm13
    hΩ₂o hΩ₂c h0Ω₂ hx2Ω₂ hL23_an hR23_an hW2_n hW2_in hW2_map hW2_us hJ3_n
  let C1b := conjCalibratedAffineTuple C1
  let hL13 : CalibratedAffineHom ι μ := h4CompAffHom C3 c13.affHom J3
  let hR13 : CalibratedAffineHom ι μ := h4CompAffHom C1b J1 (conjCalibratedAffineHom c13.affHom)
  let hL12 : CalibratedAffineHom ι κ := h4CompAffHom C2 c12.affHom J2
  let hR12 : CalibratedAffineHom ι κ := h4CompAffHom C1b J1 (conjCalibratedAffineHom c12.affHom)
  have hC1 := h4el_calObj hO1; have hC2 := h4el_calObj hO2; have hC3 := h4el_calObj hO3
  have hC1b := h4el_57_conjObj h57 Lam _ C1 hC1; have hC2b := h4el_57_conjObj h57 Lam _ C2 hC2; have hC3b := h4el_57_conjObj h57 Lam _ C3 hC3
  have hA1 := hC1.1.1; have hA2 := hC2.1.1; have hA3 := hC3.1.1
  have hA1b := hC1b.1.1; have hA2b := hC2b.1.1; have hA3b := hC3b.1.1
  have hc12_p := (h4el_57_physArrow h57 _ _ _ _ _ _ _ _ _ _).mp hc12_arr
  have hc23_p := (h4el_57_physArrow h57 _ _ _ _ _ _ _ _ _ _).mp hc23_arr
  have hc13_p := (h4el_57_physArrow h57 _ _ _ _ _ _ _ _ _ _).mp hc13_arr
  have hc12_c := hc12_p.2; have hc23_c := hc23_p.2; have hc13_c := hc13_p.2
  have hc12b_c := h4el_57_conjComp h57 _ _ _ _ _ hc12_c
  have hc23b_c := h4el_57_conjComp h57 _ _ _ _ _ hc23_c
  have hc13b_c := h4el_57_conjComp h57 _ _ _ _ _ hc13_c
  have hc12_map : IsAtlasMapOn C1.O C1.phi C2.O C2.phi c12.affHom.Vsrc c12.affHom.f := hc12_c.2.2.2.2.2.1
  have hc23_map : IsAtlasMapOn C2.O C2.phi C3.O C3.phi c23.affHom.Vsrc c23.affHom.f := hc23_c.2.2.2.2.2.1
  have hc13_map : IsAtlasMapOn C1.O C1.phi C3.O C3.phi c13.affHom.Vsrc c13.affHom.f := hc13_c.2.2.2.2.2.1
  have hc12b_map : IsAtlasMapOn C1b.O C1b.phi C2b.O C2b.phi (conjCalibratedAffineHom c12.affHom).Vsrc (conjCalibratedAffineHom c12.affHom).f := hc12b_c.2.2.2.2.2.1
  have hc23b_map : IsAtlasMapOn C2b.O C2b.phi C3b.O C3b.phi (conjCalibratedAffineHom c23.affHom).Vsrc (conjCalibratedAffineHom c23.affHom).f := hc23b_c.2.2.2.2.2.1
  have hc13b_map : IsAtlasMapOn C1b.O C1b.phi C3b.O C3b.phi (conjCalibratedAffineHom c13.affHom).Vsrc (conjCalibratedAffineHom c13.affHom).f := hc13b_c.2.2.2.2.2.1
  -- 1. Spin closure and central-spin distinction:
  have hSp13 : IsRealLorentzSpin c13.spin := hSpin13.symm ▸ hEqv.2.2.1.2.2.1.2.2.2.1 _ _ hc23_r.1 hc12_r.1
  have hCent_ne : FullSpinGroup.central ≠ 1 := hEqv.2.2.1.2.2.1.2.2.1
  have hSpCent : IsRealLorentzSpin (FullSpinGroup.central * c13.spin) := hEqv.2.2.1.2.2.1.2.2.2.1 _ _ hEqv.2.2.1.2.2.1.2.1 hSp13
  -- 2. Base equality `hL13.base =ᶠ[𝓝 0] hR13.base` by analytic continuation on `Ω₂`:
  have hEq_base : hL13.base =ᶠ[𝓝 (0 : MPt)] hR13.base := by
    have hOnΩ₂ : Set.EqOn hL23.base hR23.base Ω₂ := hL23_an.eqOn_of_preconnected_of_eventuallyEq hR23_an hΩ₂c h0Ω₂ hc23_r.2.1
    have hAt_x2 : hL23.base =ᶠ[𝓝 x2] hR23.base := Filter.eventually_of_mem (hΩ₂o.mem_nhds hx2Ω₂) hOnΩ₂
    have hAlong12 := hAt_x2.comp_tendsto (hc12_p.1.1.continuousAt : Filter.Tendsto c12.affHom.base (𝓝 0) (𝓝 x2))
    have hGerm13b := (h4el_57_conjGermEq h57 _ _ _ _ _ _ hGerm13).1
    have hAlongJ1 := hGerm13b.comp_tendsto (by simpa [hJ1.1.2.1] using hJ1.1.1.continuousAt.tendsto : Filter.Tendsto J1.base (𝓝 0) (𝓝 0))
    filter_upwards [hGerm13.1, hAlong12, hc12_r.2.1, hAlongJ1] with x hx1 hx2 hx3 hx4
    change J3.base (c13.affHom.base x) = LorentzWavePair.sigma (c13.affHom.base (LorentzWavePair.sigma (J1.base x)))
    change c13.affHom.base x = c23.affHom.base (c12.affHom.base x) at hx1
    change J3.base (c23.affHom.base (c12.affHom.base x)) = LorentzWavePair.sigma (c23.affHom.base (LorentzWavePair.sigma (J2.base (c12.affHom.base x)))) at hx2
    change J2.base (c12.affHom.base x) = LorentzWavePair.sigma (c12.affHom.base (LorentzWavePair.sigma (J1.base x))) at hx3
    change LorentzWavePair.sigma (c13.affHom.base (LorentzWavePair.sigma (J1.base x))) =
      LorentzWavePair.sigma (c23.affHom.base (c12.affHom.base (LorentzWavePair.sigma (J1.base x)))) at hx4
    rw [hx1, hx2, hx3, h4el_sigma_invol, hx4]
  -- 3. Construct saturated open atlas neighborhood `W1` of `C1.Q 0`:
  obtain ⟨_, W13b, hW13b_n, hW13b_in, hW13b_map, hW13b_us⟩ := h4el_57_conjGermEq h57 _ _ _ _ _ _ hGerm13
  obtain ⟨_, W13, hW13_n, _, hW13_map, hW13_us⟩ := hGerm13
  obtain ⟨_, W12, hW12_n, _, hW12_map, hW12_us⟩ := hc12_r.2
  have hP13 := h4el_atlasNbhd_pull hA1 hA1 (fun i => ⟨hA1.1 i, Set.Subset.rfl⟩)
    ⟨fun _ _ _ _ h => h, fun p hp => ⟨p.1, Filter.eventually_of_mem ((hA1.1 p.1).mem_nhds hp) fun y hy => by simpa [AtlasInChart, (hA1.2.2.1 p.1).1] using hy,
      (differentiableAt_id).congr_of_eventuallyEq (Filter.eventually_of_mem ((hA1.1 p.1).mem_nhds hp) fun y hy => (hA1.2.2.1 p.1).2 y hy)⟩⟩ hW13_n.1
  have hP12 := h4el_atlasNbhd_pull hA1 hA1 (fun i => ⟨hA1.1 i, Set.Subset.rfl⟩)
    ⟨fun _ _ _ _ h => h, fun p hp => ⟨p.1, Filter.eventually_of_mem ((hA1.1 p.1).mem_nhds hp) fun y hy => by simpa [AtlasInChart, (hA1.2.2.1 p.1).1] using hy,
      (differentiableAt_id).congr_of_eventuallyEq (Filter.eventually_of_mem ((hA1.1 p.1).mem_nhds hp) fun y hy => (hA1.2.2.1 p.1).2 y hy)⟩⟩ hW12_n.1
  have hPc12 := h4el_atlasNbhd_pull hA1 hA2 hc12_c.2.2.2.1.1 hc12_map hW2_n.1
  have hPJ1 := h4el_atlasNbhd_pull hA1 hA1b hJ1.1.2.2.2.1.1 hJ1.1.2.2.2.2.2.1 hW13b_n.1
  have hPc13 := h4el_atlasNbhd_pull hA1 hA3 hc13_c.2.2.2.1.1 hc13_map hJ3_n.1
  let W1 : ι → Set P9Pt := fun i =>
    {y ∈ C1.U i | (∃ p, AtlasSame C1.O C1.phi (i, y) p ∧ p.2 ∈ C1.U p.1 ∧ AtlasIn C1.O C1.phi W13 p) ∧
      (∃ p, AtlasSame C1.O C1.phi (i, y) p ∧ p.2 ∈ C1.U p.1 ∧ AtlasIn C1.O C1.phi W12 p) ∧
      (∃ p, AtlasSame C1.O C1.phi (i, y) p ∧ p.2 ∈ c12.affHom.Vsrc p.1 ∧ AtlasIn C2.O C2.phi W2 (c12.affHom.f p)) ∧
      (∃ p, AtlasSame C1.O C1.phi (i, y) p ∧ p.2 ∈ J1.Vsrc p.1 ∧ AtlasIn C1b.O C1b.phi W13b (J1.f p)) ∧
      (∃ p, AtlasSame C1.O C1.phi (i, y) p ∧ p.2 ∈ c13.affHom.Vsrc p.1 ∧ AtlasIn C3.O C3.phi J3.Vsrc (c13.affHom.f p))}
  have hW1_nbhd : IsAtlasNbhd C1.U C1.O C1.phi W1 {p | ∃ ab1 ab2 z, p = C1.Q 0 ab1 ab2 z} := by
    refine ⟨fun i => ⟨((((hP13.1 i).1.inter (hP12.1 i).1).inter (hPc12.1 i).1).inter (hPJ1.1 i).1).inter (hPc13.1 i).1 |> fun h => by
        convert h using 1; ext y; simp only [W1, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun ⟨hU, h1, h2, h3, h4, h5⟩ => ⟨⟨⟨⟨⟨hU, h1⟩, ⟨hU, h2⟩⟩, ⟨hU, h3⟩⟩, ⟨hU, h4⟩⟩, ⟨hU, h5⟩⟩,
          fun ⟨⟨⟨⟨⟨hU, h1⟩, ⟨_, h2⟩⟩, ⟨_, h3⟩⟩, ⟨_, h4⟩⟩, ⟨_, h5⟩⟩ => ⟨hU, h1, h2, h3, h4, h5⟩⟩,
      fun _ h => h.1⟩, ?_⟩
    rintro p ⟨ab1, ab2, z, rfl⟩
    obtain ⟨q13, hS13, hq13⟩ := hW13_n.2 _ ⟨ab1, ab2, z, rfl⟩
    have hpU : q13.2 ∈ C1.U q13.1 := (hW13_n.1 q13.1).2 hq13
    have hA_in : ∀ {P' : ι → Set P9Pt}, (∀ a b, AtlasSame C1.O C1.phi a b → (a.2 ∈ P' a.1 ↔ b.2 ∈ P' b.1)) →
        AtlasIn C1.O C1.phi P' (C1.Q 0 ab1 ab2 z) → q13.2 ∈ P' q13.1 := fun hSat ⟨r, hrS, hrP⟩ =>
      (hSat q13 r (h4el_atlasSame_trans hA1 (h4el_atlasSame_symm hA1 hS13) hrS)).mpr hrP
    obtain ⟨r1, r2, hSky12⟩ := mem_of_mem_nhds hc12_c.2.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨p12, hp12S, hp12V, hp12I⟩ := (hSky12 ab1 ab2 z).1
    obtain ⟨r1', r2', hSkyJ1⟩ := mem_of_mem_nhds hJ1.1.2.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨pJ1, hpJ1S, hpJ1V, hpJ1I⟩ := (hSkyJ1 ab1 ab2 z).1
    obtain ⟨r1'', r2'', hSky13⟩ := mem_of_mem_nhds hc13_c.2.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨p13, hp13S, hp13V, hp13I⟩ := (hSky13 ab1 ab2 z).1
    have hIn1 := hA_in hP13.2.1 ((hP13.2.2 _).mpr ⟨q13, hS13, hpU, ⟨q13, h4el_atlasSame_refl hA1 hpU, hq13⟩⟩)
    have hIn2 := hA_in hP12.2.1 ((hP12.2.2 _).mpr (let ⟨q12, hS12, hq12⟩ := hW12_n.2 _ ⟨ab1, ab2, z, rfl⟩
      ⟨q12, hS12, (hW12_n.1 q12.1).2 hq12, ⟨q12, h4el_atlasSame_refl hA1 ((hW12_n.1 q12.1).2 hq12), hq12⟩⟩))
    have hIn3 := hA_in hPc12.2.1 ((hPc12.2.2 _).mpr ⟨p12, hp12S, hp12V,
      let ⟨w2, hw2S, hw2⟩ := hW2_n.2 _ ⟨(r1 ab1 z.1).1, (r2 ab2 z.2).1, ((r1 ab1 z.1).2, (r2 ab2 z.2).2), rfl⟩
      ⟨w2, h4el_atlasSame_trans hA2 (by simpa [calibratedAffineBasePullback, x2] using hp12I) hw2S, hw2⟩⟩)
    have hIn4 := hA_in hPJ1.2.1 ((hPJ1.2.2 _).mpr ⟨pJ1, hpJ1S, hpJ1V,
      let ⟨w1b, hw1bS, hw1b⟩ := hW13b_n.2 _ ⟨(r1' ab1 z.1).1, (r2' ab2 z.2).1, ((r1' ab1 z.1).2, (r2' ab2 z.2).2), rfl⟩
      ⟨w1b, h4el_atlasSame_trans hA1b (by simpa [hJ1.1.2.1] using hpJ1I) hw1bS, hw1b⟩⟩)
    have hIn5 := hA_in hPc13.2.1 ((hPc13.2.2 _).mpr ⟨p13, hp13S, hp13V,
      let ⟨w3, hw3S, hw3⟩ := hJ3_n.2 _ ⟨(r1'' ab1 z.1).1, (r2'' ab2 z.2).1, ((r1'' ab1 z.1).2, (r2'' ab2 z.2).2), rfl⟩
      ⟨w3, h4el_atlasSame_trans hA3 (by simpa [calibratedAffineBasePullback] using hp13I) hw3S, hw3⟩⟩)
    exact ⟨q13, hS13, hpU, hIn1.2, hIn2.2, hIn3.2, hIn4.2, hIn5.2⟩
  -- Unpack all 5 properties from `AtlasIn C1.O C1.phi W1 p`:
  have hW1_elim : ∀ p, AtlasIn C1.O C1.phi W1 p →
      AtlasIn C1.O C1.phi W13 p ∧ AtlasIn C1.O C1.phi W12 p ∧
      (∃ p', AtlasSame C1.O C1.phi p p' ∧ p'.2 ∈ c12.affHom.Vsrc p'.1 ∧ AtlasIn C2.O C2.phi W2 (c12.affHom.f p')) ∧
      (∃ p', AtlasSame C1.O C1.phi p p' ∧ p'.2 ∈ J1.Vsrc p'.1 ∧ AtlasIn C1b.O C1b.phi W13b (J1.f p')) ∧
      (∃ p', AtlasSame C1.O C1.phi p p' ∧ p'.2 ∈ c13.affHom.Vsrc p'.1 ∧ AtlasIn C3.O C3.phi J3.Vsrc (c13.affHom.f p')) := by
    rintro p ⟨q, hSq, _, ⟨a1, ha1S, _, ⟨w1, hw1S, hw1⟩⟩, ⟨a2, ha2S, _, ⟨w2, hw2S, hw2⟩⟩, ⟨a3, ha3S, ha3V, ha3W⟩, ⟨a4, ha4S, ha4V, ha4W⟩, ⟨a5, ha5S, ha5V, ha5W⟩⟩
    exact ⟨⟨w1, h4el_atlasSame_trans hA1 hSq (h4el_atlasSame_trans hA1 ha1S hw1S), hw1⟩,
      ⟨w2, h4el_atlasSame_trans hA1 hSq (h4el_atlasSame_trans hA1 ha2S hw2S), hw2⟩,
      ⟨a3, h4el_atlasSame_trans hA1 hSq ha3S, ha3V, ha3W⟩,
      ⟨a4, h4el_atlasSame_trans hA1 hSq ha4S, ha4V, ha4W⟩,
      ⟨a5, h4el_atlasSame_trans hA1 hSq ha5S, ha5V, ha5W⟩⟩
  -- Helper for `AtlasMapsTo` of `h4CompAffHom`:
  have hComp_maps : ∀ {α₁ α₂ α₃ : Type} {T1 : CalibratedAffineTuple α₁} {T2 : CalibratedAffineTuple α₂} {T3 : CalibratedAffineTuple α₃}
      {f1 : CalibratedAffineHom α₁ α₂} {f2 : CalibratedAffineHom α₂ α₃}
      (hT1 : IsHoloAtlas 5 T1.U T1.O T1.phi) (hT2 : IsHoloAtlas 5 T2.U T2.O T2.phi) (hT3 : IsHoloAtlas 5 T3.U T3.O T3.phi)
      (hf1 : IsAtlasMapOn T1.O T1.phi T2.O T2.phi f1.Vsrc f1.f) (hf2 : IsAtlasMapOn T2.O T2.phi T3.O T3.phi f2.Vsrc f2.f)
      (p : α₁ × P9Pt) (r : α₃ × P9Pt),
      AtlasMapsTo T1.O T1.phi T3.O T3.phi (h4CompAffHom T2 f1 f2).Vsrc (h4CompAffHom T2 f1 f2).f p r ↔
        ∃ q : α₂ × P9Pt, AtlasMapsTo T1.O T1.phi T2.O T2.phi f1.Vsrc f1.f p q ∧ AtlasMapsTo T2.O T2.phi T3.O T3.phi f2.Vsrc f2.f q r := by
    intro α₁ α₂ α₃ T1 T2 T3 f1 f2 hT1 hT2 hT3 hf1 hf2 p r
    constructor
    · rintro ⟨p', hpS, ⟨hpV1, hEx⟩, hpI⟩
      set q := (hEx.choose, atlasCoord T2.phi (f1.f p') hEx.choose)
      have hF : (h4CompAffHom T2 f1 f2).f p' = f2.f q := by simp [h4CompAffHom, hEx, q]
      exact ⟨q, ⟨p', hpS, hpV1, ⟨hEx.choose_spec.1, rfl⟩⟩,
        ⟨q, h4el_atlasSame_refl hT2 ((hT2.2.1 _ _).2 (hT2.2.2.2.2.1 _ _ hEx.choose_spec.1)), hEx.choose_spec.2, hF ▸ hpI⟩⟩
    · rintro ⟨q, ⟨p', hpS, hpV1, hpI1⟩, ⟨q', hqS, hqV2, hqI2⟩⟩
      have hS := h4el_atlasSame_trans hT2 hpI1 hqS
      have hEx : ∃ j, AtlasInChart T2.O (f1.f p') j ∧ atlasCoord T2.phi (f1.f p') j ∈ f2.Vsrc j := ⟨q'.1, hS.1, by simpa [atlasCoord, hS.2] using hqV2⟩
      have hF : (h4CompAffHom T2 f1 f2).f p' = f2.f (hEx.choose, atlasCoord T2.phi (f1.f p') hEx.choose) := by simp [h4CompAffHom, hEx]
      refine ⟨p', hpS, ⟨hpV1, hEx⟩, ?_⟩; rw [hF]
      exact h4el_atlasSame_trans hT3 (hf2.1 _ q' hEx.choose_spec.2 hqV2 (h4el_atlasSame_trans hT2 (h4el_atlasSame_symm hT2 ⟨hEx.choose_spec.1, rfl⟩) hS)) hqI2
  -- `conjCalibratedAffineHom (h4CompAffHom C2 c12.affHom c23.affHom)` agrees with `h4CompAffHom C2b (conj c12.affHom) (conj c23.affHom)`:
  have hConjComp_maps : ∀ p r,
      AtlasMapsTo C1b.O C1b.phi C3b.O C3b.phi (conjCalibratedAffineHom (h4CompAffHom C2 c12.affHom c23.affHom)).Vsrc
        (conjCalibratedAffineHom (h4CompAffHom C2 c12.affHom c23.affHom)).f p r ↔
      AtlasMapsTo C1b.O C1b.phi C3b.O C3b.phi (h4CompAffHom C2b (conjCalibratedAffineHom c12.affHom) (conjCalibratedAffineHom c23.affHom)).Vsrc
        (h4CompAffHom C2b (conjCalibratedAffineHom c12.affHom) (conjCalibratedAffineHom c23.affHom)).f p r := fun p r => by
    rw [hComp_maps hA1b hA2b hA3b hc12b_map hc23b_map]
    constructor
    · rintro ⟨p', hpS, hpV, hpI⟩
      have hEx : ∃ j, AtlasInChart C2.O (c12.affHom.f (p'.1, conjVec p'.2)) j ∧ atlasCoord C2.phi (c12.affHom.f (p'.1, conjVec p'.2)) j ∈ c23.affHom.Vsrc j := hpV.2
      let q : κ × P9Pt := (hEx.choose, conjVec (atlasCoord C2.phi (c12.affHom.f (p'.1, conjVec p'.2)) hEx.choose))
      have hF : (conjCalibratedAffineHom (h4CompAffHom C2 c12.affHom c23.affHom)).f p' = (conjCalibratedAffineHom c23.affHom).f q := by
        simp [conjCalibratedAffineHom, h4CompAffHom, hEx, q, conjAtlasPt, h4el_conjVec_invol]
      refine ⟨q, ⟨p', hpS, hpV.1, ⟨by simpa [conjCalibratedAffineHom, C2b, conjCalibratedAffineTuple, AtlasInChart, conjAtlasPt, q, h4el_conjVec_invol] using hEx.choose_spec.1,
          by simp [conjCalibratedAffineHom, conjCalibratedAffineTuple, conjAtlasPt, q, atlasCoord, h4el_conjVec_invol]⟩⟩,
        ⟨q, h4el_atlasSame_refl hA2b (by simpa [C2b, conjCalibratedAffineTuple, conjAtlasSets, q, atlasCoord, h4el_conjVec_invol] using (hA2.2.1 hEx.choose _).2 (hA2.2.2.2.2.1 _ hEx.choose hEx.choose_spec.1)),
          by simpa [conjCalibratedAffineHom, conjAtlasSets, q, h4el_conjVec_invol] using hEx.choose_spec.2, hF ▸ hpI⟩⟩
    · rintro ⟨q, ⟨p', hpS, hpV1, hpI1⟩, ⟨q', hqS, hqV2, hqI2⟩⟩
      have hS := h4el_atlasSame_trans hA2b hpI1 hqS
      have hEx : ∃ j, AtlasInChart C2.O (c12.affHom.f (p'.1, conjVec p'.2)) j ∧ atlasCoord C2.phi (c12.affHom.f (p'.1, conjVec p'.2)) j ∈ c23.affHom.Vsrc j :=
        ⟨q'.1, by simpa [conjCalibratedAffineHom, C2b, conjCalibratedAffineTuple, AtlasInChart, conjAtlasPt, h4el_conjVec_invol] using hS.1,
         by have hEq : atlasCoord C2.phi (c12.affHom.f (p'.1, conjVec p'.2)) q'.1 = conjVec q'.2 := by
              simpa [conjCalibratedAffineHom, C2b, conjCalibratedAffineTuple, atlasCoord, conjAtlasPt, h4el_conjVec_invol] using congrArg conjVec hS.2
            rw [hEq]; exact hqV2⟩
      have hF : (conjCalibratedAffineHom (h4CompAffHom C2 c12.affHom c23.affHom)).f p' =
          (conjCalibratedAffineHom c23.affHom).f (hEx.choose, conjVec (atlasCoord C2.phi (c12.affHom.f (p'.1, conjVec p'.2)) hEx.choose)) := by
        simp [conjCalibratedAffineHom, h4CompAffHom, hEx, conjAtlasPt, h4el_conjVec_invol]
      refine ⟨p', hpS, ⟨hpV1, hEx⟩, ?_⟩; rw [hF]
      have hS_b : AtlasSame C2b.O C2b.phi (hEx.choose, conjVec (atlasCoord C2.phi (c12.affHom.f (p'.1, conjVec p'.2)) hEx.choose)) q' :=
        h4el_atlasSame_trans hA2b (h4el_atlasSame_symm hA2b
          ⟨by simpa [conjCalibratedAffineHom, C2b, conjCalibratedAffineTuple, AtlasInChart, conjAtlasPt, h4el_conjVec_invol] using hEx.choose_spec.1,
           by simp [conjCalibratedAffineHom, conjCalibratedAffineTuple, conjAtlasPt, atlasCoord, h4el_conjVec_invol]⟩) hS
      exact h4el_atlasSame_trans hA3b (hc23b_map.1 _ q' (by simpa [conjCalibratedAffineHom, conjAtlasSets, h4el_conjVec_invol] using hEx.choose_spec.2) hqV2 hS_b) hqI2
  -- 4. Prove `CalibratedAffineComparisonGermEq C1 C3b hL13 hR13`:
  have hGermReal : CalibratedAffineComparisonGermEq C1 C3b hL13 hR13 := by
    refine ⟨hEq_base, W1, hW1_nbhd, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨_, _, _, ⟨p4, hp4S, hp4V, hp4W⟩, ⟨p5, hp5S, hp5V, hp5W⟩⟩ := hW1_elim p hp
      obtain ⟨q3, hq3S, hq3V⟩ := hp5W
      have hL : AtlasIn C1.O C1.phi hL13.Vsrc p := ⟨p5, hp5S, hp5V, q3.1, hq3S.1, by simpa [atlasCoord, hq3S.2] using hq3V⟩
      obtain ⟨q1b, hq1bS, hq1bV⟩ := (hW13b_in _ hp4W).1
      have hR : AtlasIn C1.O C1.phi hR13.Vsrc p := ⟨p4, hp4S, hp4V, q1b.1, hq1bS.1, by change C1b.phi (J1.f p4).1 q1b.1 (J1.f p4).2 ∈ _; rw [hq1bS.2]; exact hq1bV⟩
      exact ⟨hL, hR⟩
    · intro p r hp
      obtain ⟨hpW13, hpW12, ⟨p12, hp12S, hp12V, hp12W2⟩, ⟨pJ1, hpJ1S, hpJ1V, hpJ1W13b⟩, _⟩ := hW1_elim p hp
      rw [hComp_maps hA1 hA3 hA3b hc13_map hJ3.1.2.2.2.2.2.1, hComp_maps hA1 hA1b hA3b hJ1.1.2.2.2.2.2.1 hc13b_map]
      have hStep1 : (∃ q3, AtlasMapsTo C1.O C1.phi C3.O C3.phi c13.affHom.Vsrc c13.affHom.f p q3 ∧ AtlasMapsTo C3.O C3.phi C3b.O C3b.phi J3.Vsrc J3.f q3 r) ↔
          ∃ q2, AtlasMapsTo C1.O C1.phi C2.O C2.phi c12.affHom.Vsrc c12.affHom.f p q2 ∧ AtlasMapsTo C2.O C2.phi C3b.O C3b.phi hL23.Vsrc hL23.f q2 r := by
        constructor
        · rintro ⟨q3, h13, hJ⟩
          obtain ⟨q2, h12, h23⟩ := (hComp_maps hA1 hA2 hA3 hc12_map hc23_map p q3).mp ((hW13_map p q3 hpW13).mp h13)
          exact ⟨q2, h12, (hComp_maps hA2 hA3 hA3b hc23_map hJ3.1.2.2.2.2.2.1 q2 r).mpr ⟨q3, h23, hJ⟩⟩
        · rintro ⟨q2, h12, hL⟩
          obtain ⟨q3, h23, hJ⟩ := (hComp_maps hA2 hA3 hA3b hc23_map hJ3.1.2.2.2.2.2.1 q2 r).mp hL
          exact ⟨q3, (hW13_map p q3 hpW13).mpr ((hComp_maps hA1 hA2 hA3 hc12_map hc23_map p q3).mpr ⟨q2, h12, h23⟩), hJ⟩
      have hStep2 : (∃ q2, AtlasMapsTo C1.O C1.phi C2.O C2.phi c12.affHom.Vsrc c12.affHom.f p q2 ∧ AtlasMapsTo C2.O C2.phi C3b.O C3b.phi hL23.Vsrc hL23.f q2 r) ↔
          ∃ q2, AtlasMapsTo C1.O C1.phi C2.O C2.phi c12.affHom.Vsrc c12.affHom.f p q2 ∧ AtlasMapsTo C2.O C2.phi C3b.O C3b.phi hR23.Vsrc hR23.f q2 r := by
        have hInW2 : ∀ q2, AtlasMapsTo C1.O C1.phi C2.O C2.phi c12.affHom.Vsrc c12.affHom.f p q2 → AtlasIn C2.O C2.phi W2 q2 := by
          rintro q2 ⟨a, haS, haV, haI⟩
          obtain ⟨w, hwS, hw⟩ := hp12W2
          exact ⟨w, h4el_atlasSame_trans hA2 (h4el_atlasSame_symm hA2 haI)
            (h4el_atlasSame_trans hA2 (hc12_map.1 a p12 haV hp12V (h4el_atlasSame_trans hA1 (h4el_atlasSame_symm hA1 haS) hp12S)) hwS), hw⟩
        exact ⟨fun ⟨q2, h12, hL⟩ => ⟨q2, h12, (hW2_map q2 r (hInW2 q2 h12)).mp hL⟩,
          fun ⟨q2, h12, hR⟩ => ⟨q2, h12, (hW2_map q2 r (hInW2 q2 h12)).mpr hR⟩⟩
      have hStep3 : (∃ q2, AtlasMapsTo C1.O C1.phi C2.O C2.phi c12.affHom.Vsrc c12.affHom.f p q2 ∧ AtlasMapsTo C2.O C2.phi C3b.O C3b.phi hR23.Vsrc hR23.f q2 r) ↔
          ∃ q1b, AtlasMapsTo C1.O C1.phi C1b.O C1b.phi J1.Vsrc J1.f p q1b ∧ AtlasMapsTo C1b.O C1b.phi C3b.O C3b.phi (conjCalibratedAffineHom c13.affHom).Vsrc (conjCalibratedAffineHom c13.affHom).f q1b r := by
        have hInW13b : ∀ q1b, AtlasMapsTo C1.O C1.phi C1b.O C1b.phi J1.Vsrc J1.f p q1b → AtlasIn C1b.O C1b.phi W13b q1b := by
          rintro q1b ⟨a, haS, haV, haI⟩
          obtain ⟨w, hwS, hw⟩ := hpJ1W13b
          exact ⟨w, h4el_atlasSame_trans hA1b (h4el_atlasSame_symm hA1b haI)
            (h4el_atlasSame_trans hA1b (hJ1.1.2.2.2.2.2.1.1 a pJ1 haV hpJ1V (h4el_atlasSame_trans hA1 (h4el_atlasSame_symm hA1 haS) hpJ1S)) hwS), hw⟩
        constructor
        · rintro ⟨q2, h12, hR⟩
          obtain ⟨q2b, hJ2m, h23b⟩ := (hComp_maps hA2 hA2b hA3b hJ2.1.2.2.2.2.2.1 hc23b_map q2 r).mp hR
          have hL12m := (hComp_maps hA1 hA2 hA2b hc12_map hJ2.1.2.2.2.2.2.1 p q2b).mpr ⟨q2, h12, hJ2m⟩
          obtain ⟨q1b, hJ1m, h12b⟩ := (hComp_maps hA1 hA1b hA2b hJ1.1.2.2.2.2.2.1 hc12b_map p q2b).mp ((hW12_map p q2b hpW12).mp hL12m)
          have hCC := (hConjComp_maps q1b r).mpr ((hComp_maps hA1b hA2b hA3b hc12b_map hc23b_map q1b r).mpr ⟨q2b, h12b, h23b⟩)
          exact ⟨q1b, hJ1m, (hW13b_map q1b r (hInW13b q1b hJ1m)).mpr hCC⟩
        · rintro ⟨q1b, hJ1m, h13b⟩
          obtain ⟨q2b, h12b, h23b⟩ := (hComp_maps hA1b hA2b hA3b hc12b_map hc23b_map q1b r).mp ((hConjComp_maps q1b r).mp ((hW13b_map q1b r (hInW13b q1b hJ1m)).mp h13b))
          have hR12m := (hComp_maps hA1 hA1b hA2b hJ1.1.2.2.2.2.2.1 hc12b_map p q2b).mpr ⟨q1b, hJ1m, h12b⟩
          obtain ⟨q2, h12, hJ2m⟩ := (hComp_maps hA1 hA2 hA2b hc12_map hJ2.1.2.2.2.2.2.1 p q2b).mp ((hW12_map p q2b hpW12).mpr hR12m)
          exact ⟨q2, h12, (hComp_maps hA2 hA2b hA3b hJ2.1.2.2.2.2.2.1 hc23b_map q2 r).mpr ⟨q2b, hJ2m, h23b⟩⟩
      exact hStep1.trans (hStep2.trans hStep3)
    · -- `(unit, shift)` agreement along the 4-step diagram chase using `h4el_compAff_eval`:
      intro i1 i2 k3 y1 y2 hy1 hy2 hpW1 hSame12 hInL hInR
      obtain ⟨hpW13, hpW12, ⟨⟨i_c, y_c⟩, hSc, hy_cV, ⟨q_w2, hSq_w2, hq_w2⟩⟩, ⟨⟨i_j, y_j⟩, hSj, hy_jV, hJ1_W13b⟩, _⟩ := hW1_elim (i1, y1) hpW1
      have hExL : ∃ k', AtlasInChart C3.O (c13.affHom.f (i1, y1)) k' ∧ atlasCoord C3.phi (c13.affHom.f (i1, y1)) k' ∈ J3.Vsrc k' := hy1.2
      have hExR : ∃ i', AtlasInChart C1b.O (J1.f (i2, y2)) i' ∧ atlasCoord C1b.phi (J1.f (i2, y2)) i' ∈ (conjCalibratedAffineHom c13.affHom).Vsrc i' := hy2.2
      set k1 := hExL.choose; set z1 := atlasCoord C3.phi (c13.affHom.f (i1, y1)) k1
      set i1b := hExR.choose; set w1b := atlasCoord C1b.phi (J1.f (i2, y2)) i1b
      have hFL : hL13.f (i1, y1) = J3.f (k1, z1) := by simp [hL13, h4CompAffHom, hExL, k1, z1]
      have hFR : hR13.f (i2, y2) = (conjCalibratedAffineHom c13.affHom).f (i1b, w1b) := by simp [hR13, h4CompAffHom, hExR, i1b, w1b]
      have hUL : hL13.unit i1 k3 y1 = J3.unit k1 k3 z1 * c13.affHom.unit i1 k1 y1 := by simp [hL13, h4CompAffHom, hExL, k1, z1]
      have hShL : hL13.shift i1 k3 y1 = (J3.unit k1 k3 z1)⁻¹ * c13.affHom.shift i1 k1 y1 + J3.shift k1 k3 z1 := by simp [hL13, h4CompAffHom, hExL, k1, z1]
      have hUR : hR13.unit i2 k3 y2 = (conjCalibratedAffineHom c13.affHom).unit i1b k3 w1b * J1.unit i2 i1b y2 := by simp [hR13, h4CompAffHom, hExR, i1b, w1b]
      have hShR : hR13.shift i2 k3 y2 = ((conjCalibratedAffineHom c13.affHom).unit i1b k3 w1b)⁻¹ * J1.shift i2 i1b y2 + (conjCalibratedAffineHom c13.affHom).shift i1b k3 w1b := by simp [hR13, h4CompAffHom, hExR, i1b, w1b]
      -- Pick chart `j2` for `c12.f (i_c, y_c)` landing in `W2`, then extract `j2a ∈ c23.Vsrc` and `j2b ∈ J2.Vsrc` directly via `hW2_in`:
      set j2 := q_w2.1; set u2 := q_w2.2
      have hIn_j2 : AtlasInChart C2.O (c12.affHom.f (i_c, y_c)) j2 := hSq_w2.1
      have hu2_eq : atlasCoord C2.phi (c12.affHom.f (i_c, y_c)) j2 = u2 := hSq_w2.2
      have hInW2_q : AtlasIn C2.O C2.phi W2 (j2, u2) :=
        ⟨q_w2, h4el_atlasSame_refl hA2 ((hW2_n.1 j2).2 hq_w2), hq_w2⟩
      obtain ⟨⟨j2a, u2a⟩, hS2a, hu2aV_L⟩ := (hW2_in (j2, u2) hInW2_q).1
      obtain ⟨⟨j2b, u2b⟩, hS2b, hu2bV_R⟩ := (hW2_in (j2, u2) hInW2_q).2
      have hu2aV : u2a ∈ c23.affHom.Vsrc j2a := hu2aV_L.1
      have hu2bV : u2b ∈ J2.Vsrc j2b := hu2bV_R.1
      have hIn_j2a : AtlasInChart C2.O (c12.affHom.f (i_c, y_c)) j2a := (h4el_atlasSame_trans hA2 hSq_w2 hS2a).1
      have hu2a_eq : atlasCoord C2.phi (c12.affHom.f (i_c, y_c)) j2a = u2a := (h4el_atlasSame_trans hA2 hSq_w2 hS2a).2
      have hIn_j2b : AtlasInChart C2.O (c12.affHom.f (i_c, y_c)) j2b := (h4el_atlasSame_trans hA2 hSq_w2 hS2b).1
      have hu2b_eq : atlasCoord C2.phi (c12.affHom.f (i_c, y_c)) j2b = u2b := (h4el_atlasSame_trans hA2 hSq_w2 hS2b).2
      -- Step A: Evaluate `(h4CompAffHom C2 c12 c23)` at `(i_c, y_c)` via `(j2a, u2a)` & compare with `c13` at `(i1, y1)` via `hW13_us`:
      have hMaps_13 : AtlasMapsTo C1.O C1.phi C3.O C3.phi (h4CompAffHom C2 c12.affHom c23.affHom).Vsrc (h4CompAffHom C2 c12.affHom c23.affHom).f (i1, y1) (k1, z1) :=
        (hW13_map (i1, y1) (k1, z1) hpW13).mp ⟨(i1, y1), h4el_atlasSame_refl hA1 ((hc13_c.2.2.2.1.1 i1).2 hy1.1), hy1.1, ⟨hExL.choose_spec.1, rfl⟩⟩
      obtain ⟨q2_m, h12_m, h23_m⟩ := (hComp_maps hA1 hA2 hA3 hc12_map hc23_map _ _).mp hMaps_13
      have hSame_c23 : AtlasSame C3.O C3.phi (c23.affHom.f (j2a, u2a)) (k1, z1) := by
        obtain ⟨a1, ha1S, ha1V, ha1I⟩ := h12_m; obtain ⟨a2, ha2S, ha2V, ha2I⟩ := h23_m
        have hS_a := h4el_atlasSame_trans hA2 (h4el_atlasSame_symm hA2 (h4el_atlasSame_trans hA2 hSq_w2 hS2a))
          (h4el_atlasSame_trans hA2 (hc12_map.1 (i_c, y_c) a1 hy_cV ha1V (h4el_atlasSame_trans hA1 (h4el_atlasSame_symm hA1 hSc) ha1S)) (h4el_atlasSame_trans hA2 ha1I ha2S))
        exact h4el_atlasSame_trans hA3 (hc23_map.1 (j2a, u2a) a2 hu2aV ha2V hS_a) ha2I
      have hId1 := fun a x hx => And.intro (hC1.1.2.1.1.2.1 a x hx) (hC1.2.2.2.1.2.1 a x hx)
      have hId2 := fun a x hx => And.intro (hC2.1.2.1.1.2.1 a x hx) (hC2.2.2.2.1.2.1 a x hx)
      have hId3 := fun a x hx => And.intro (hC3.1.2.1.1.2.1 a x hx) (hC3.2.2.2.1.2.1 a x hx)
      have hId2b := fun a x hx => And.intro (hC2b.1.2.1.1.2.1 a x hx) (hC2b.2.2.2.1.2.1 a x hx)
      have hId3b := fun a x hx => And.intro (hC3b.1.2.1.1.2.1 a x hx) (hC3b.2.2.2.1.2.1 a x hx)
      have hc12_coc : ∀ i i2 j j2 y y2, y ∈ c12.affHom.Vsrc i → y2 ∈ c12.affHom.Vsrc i2 → AtlasSame C1.O C1.phi (i, y) (i2, y2) →
          AtlasInChart C2.O (c12.affHom.f (i, y)) j → AtlasInChart C2.O (c12.affHom.f (i2, y2)) j2 →
          c12.affHom.unit i2 j2 y2 * C1.c i i2 y = C2.c j j2 (atlasCoord C2.phi (c12.affHom.f (i, y)) j) * c12.affHom.unit i j y ∧
          (c12.affHom.unit i2 j2 y2)⁻¹ * C1.a i i2 y + c12.affHom.shift i2 j2 y2 =
            (C2.c j j2 (atlasCoord C2.phi (c12.affHom.f (i, y)) j))⁻¹ * c12.affHom.shift i j y + C2.a j j2 (atlasCoord C2.phi (c12.affHom.f (i, y)) j) :=
        hc12_c.2.2.2.2.2.2.2.2.2.2.2.1
      have hc23_coc : ∀ i i2 j j2 y y2, y ∈ c23.affHom.Vsrc i → y2 ∈ c23.affHom.Vsrc i2 → AtlasSame C2.O C2.phi (i, y) (i2, y2) →
          AtlasInChart C3.O (c23.affHom.f (i, y)) j → AtlasInChart C3.O (c23.affHom.f (i2, y2)) j2 →
          c23.affHom.unit i2 j2 y2 * C2.c i i2 y = C3.c j j2 (atlasCoord C3.phi (c23.affHom.f (i, y)) j) * c23.affHom.unit i j y ∧
          (c23.affHom.unit i2 j2 y2)⁻¹ * C2.a i i2 y + c23.affHom.shift i2 j2 y2 =
            (C3.c j j2 (atlasCoord C3.phi (c23.affHom.f (i, y)) j))⁻¹ * c23.affHom.shift i j y + C3.a j j2 (atlasCoord C3.phi (c23.affHom.f (i, y)) j) :=
        hc23_c.2.2.2.2.2.2.2.2.2.2.2.1
      have hc12b_coc : ∀ i i2 j j2 y y2, y ∈ (conjCalibratedAffineHom c12.affHom).Vsrc i → y2 ∈ (conjCalibratedAffineHom c12.affHom).Vsrc i2 →
          AtlasSame C1b.O C1b.phi (i, y) (i2, y2) → AtlasInChart C2b.O ((conjCalibratedAffineHom c12.affHom).f (i, y)) j →
          AtlasInChart C2b.O ((conjCalibratedAffineHom c12.affHom).f (i2, y2)) j2 →
          (conjCalibratedAffineHom c12.affHom).unit i2 j2 y2 * C1b.c i i2 y =
            C2b.c j j2 (atlasCoord C2b.phi ((conjCalibratedAffineHom c12.affHom).f (i, y)) j) * (conjCalibratedAffineHom c12.affHom).unit i j y ∧
          ((conjCalibratedAffineHom c12.affHom).unit i2 j2 y2)⁻¹ * C1b.a i i2 y + (conjCalibratedAffineHom c12.affHom).shift i2 j2 y2 =
            (C2b.c j j2 (atlasCoord C2b.phi ((conjCalibratedAffineHom c12.affHom).f (i, y)) j))⁻¹ * (conjCalibratedAffineHom c12.affHom).shift i j y +
              C2b.a j j2 (atlasCoord C2b.phi ((conjCalibratedAffineHom c12.affHom).f (i, y)) j) :=
        hc12b_c.2.2.2.2.2.2.2.2.2.2.2.1
      have hc23b_coc : ∀ i i2 j j2 y y2, y ∈ (conjCalibratedAffineHom c23.affHom).Vsrc i → y2 ∈ (conjCalibratedAffineHom c23.affHom).Vsrc i2 →
          AtlasSame C2b.O C2b.phi (i, y) (i2, y2) → AtlasInChart C3b.O ((conjCalibratedAffineHom c23.affHom).f (i, y)) j →
          AtlasInChart C3b.O ((conjCalibratedAffineHom c23.affHom).f (i2, y2)) j2 →
          (conjCalibratedAffineHom c23.affHom).unit i2 j2 y2 * C2b.c i i2 y =
            C3b.c j j2 (atlasCoord C3b.phi ((conjCalibratedAffineHom c23.affHom).f (i, y)) j) * (conjCalibratedAffineHom c23.affHom).unit i j y ∧
          ((conjCalibratedAffineHom c23.affHom).unit i2 j2 y2)⁻¹ * C2b.a i i2 y + (conjCalibratedAffineHom c23.affHom).shift i2 j2 y2 =
            (C3b.c j j2 (atlasCoord C3b.phi ((conjCalibratedAffineHom c23.affHom).f (i, y)) j))⁻¹ * (conjCalibratedAffineHom c23.affHom).shift i j y +
              C3b.a j j2 (atlasCoord C3b.phi ((conjCalibratedAffineHom c23.affHom).f (i, y)) j) :=
        hc23b_c.2.2.2.2.2.2.2.2.2.2.2.1
      have hEv13 := h4el_compAff_eval hA1 hA2 hA3 hId1 hId3 hc12_coc hc23_map hc23_coc
        (fun a => (hc12_c.2.2.2.1.1 a).2) hy_cV hIn_j2a (hu2a_eq.symm ▸ hu2aV) (hu2a_eq.symm ▸ hSame_c23.1)
      rw [hu2a_eq] at hEv13
      have hUS_A := hW13_us i1 i_c k1 y1 y_c hy1.1 hEv13.1 hpW13 hSc hExL.choose_spec.1 (h4el_atlasSame_trans hA3 hEv13.2.1 hSame_c23).1
      -- Step B: Evaluate `hL23` at `(j2a, u2a)` via `(k1, z1)`, pick chart `j2b'` for `J2.f (j2b, u2b)`, evaluate `hR23` at `(j2b, u2b)` via `j2b'`, compare via `hW2_us`:
      have hz1_eq : atlasCoord C3.phi (c23.affHom.f (j2a, u2a)) k1 = z1 := hSame_c23.2
      have hEvL23 := h4el_compAff_eval (hA := c23.affHom) (hB := J3) hA2 hA3 hA3b hId2 hId3b hc23_coc hJ3.1.2.2.2.2.2.1 hJ3.1.2.2.2.2.2.2.2.2.2.2.2.1
        (fun a => (hc23_c.2.2.2.1.1 a).2) (k := k3) hu2aV hSame_c23.1 (hz1_eq.symm ▸ hExL.choose_spec.2) (hz1_eq.symm ▸ hFL ▸ hInL)
      rw [hz1_eq] at hEvL23
      have hEvL23_c : hL23.unit j2a k3 u2a = J3.unit k1 k3 z1 * c23.affHom.unit j2a k1 u2a ∧
          hL23.shift j2a k3 u2a = (J3.unit k1 k3 z1)⁻¹ * c23.affHom.shift j2a k1 u2a + J3.shift k1 k3 z1 :=
        ⟨hEvL23.2.2.1, hEvL23.2.2.2⟩
      have hW2_a : AtlasIn C2.O C2.phi W2 (j2a, u2a) := ⟨q_w2, h4el_atlasSame_symm hA2 hS2a, hq_w2⟩
      have hJ2_in_23b : AtlasIn C2b.O C2b.phi (conjCalibratedAffineHom c23.affHom).Vsrc (J2.f (j2b, u2b)) := by
        obtain ⟨j1', hIn1', hu1'⟩ := hu2bV_R.2
        exact ⟨(j1', atlasCoord C2b.phi (J2.f (j2b, u2b)) j1'), ⟨hIn1', rfl⟩, hu1'⟩
      obtain ⟨⟨j2b', u2b'⟩, hSJ2b, hu2b'V⟩ := hJ2_in_23b
      have hSame_L13 : AtlasSame C3b.O C3b.phi (J3.f (k1, z1)) (k3, atlasCoord C3b.phi (hL13.f (i1, y1)) k3) :=
        hFL ▸ h4el_atlasSame_chart (phiA := C3b.phi) hInL
      have hMaps_23b : AtlasMapsTo C2.O C2.phi C3b.O C3b.phi hR23.Vsrc hR23.f (j2a, u2a) (k3, atlasCoord C3b.phi (hL13.f (i1, y1)) k3) :=
        (hW2_map _ _ hW2_a).mp ⟨(j2a, u2a), h4el_atlasSame_refl hA2 ((hc23_c.2.2.2.1.1 j2a).2 hu2aV), hEvL23.1,
          h4el_atlasSame_trans hA3b hEvL23.2.1 hSame_L13⟩
      have hSame_23b : AtlasSame C3b.O C3b.phi ((conjCalibratedAffineHom c23.affHom).f (j2b', u2b')) (k3, atlasCoord C3b.phi (hL13.f (i1, y1)) k3) := by
        obtain ⟨q_b, hJ2m, h23bm⟩ := (hComp_maps hA2 hA2b hA3b hJ2.1.2.2.2.2.2.1 hc23b_map _ _).mp hMaps_23b
        obtain ⟨a1, ha1S, ha1V, ha1I⟩ := hJ2m; obtain ⟨a2, ha2S, ha2V, ha2I⟩ := h23bm
        have hSa := h4el_atlasSame_trans hA2b (h4el_atlasSame_symm hA2b hSJ2b)
          (h4el_atlasSame_trans hA2b (hJ2.1.2.2.2.2.2.1.1 (j2b, u2b) a1 hu2bV ha1V (h4el_atlasSame_trans hA2 (h4el_atlasSame_symm hA2 hS2b) (h4el_atlasSame_trans hA2 hS2a ha1S))) (h4el_atlasSame_trans hA2b ha1I ha2S))
        exact h4el_atlasSame_trans hA3b (hc23b_map.1 (j2b', u2b') a2 hu2b'V ha2V hSa) ha2I
      have hu2b'_eq : atlasCoord C2b.phi (J2.f (j2b, u2b)) j2b' = u2b' := hSJ2b.2
      have hEvR23 := h4el_compAff_eval (hA := J2) (hB := conjCalibratedAffineHom c23.affHom) hA2 hA2b hA3b hId2 hId3b
        hJ2.1.2.2.2.2.2.2.2.2.2.2.2.1 hc23b_map hc23b_coc
        (fun a => (hJ2.1.2.2.2.1.1 a).2) (k := k3) hu2bV hSJ2b.1 (hu2b'_eq.symm ▸ hu2b'V) (hu2b'_eq.symm ▸ hSame_23b.1)
      rw [hu2b'_eq] at hEvR23
      have hEvR23_c : hR23.unit j2b k3 u2b = (conjCalibratedAffineHom c23.affHom).unit j2b' k3 u2b' * J2.unit j2b j2b' u2b ∧
          hR23.shift j2b k3 u2b = ((conjCalibratedAffineHom c23.affHom).unit j2b' k3 u2b')⁻¹ * J2.shift j2b j2b' u2b + (conjCalibratedAffineHom c23.affHom).shift j2b' k3 u2b' :=
        ⟨hEvR23.2.2.1, hEvR23.2.2.2⟩
      have hS_ab : AtlasSame C2.O C2.phi (j2a, u2a) (j2b, u2b) := h4el_atlasSame_trans hA2 (h4el_atlasSame_symm hA2 hS2a) hS2b
      have hUS_B := hW2_us j2a j2b k3 u2a u2b hEvL23.1 hEvR23.1 hW2_a hS_ab
        (h4el_atlasSame_trans hA3b hEvL23.2.1 hSame_L13).1
        (h4el_atlasSame_trans hA3b hEvR23.2.1 hSame_23b).1
      -- Step C: Evaluate `hL12` at `(i_c, y_c)` via `(j2b, u2b)` and `hR12` at `(i2, y2)` via `(i1b', w1b')`, compare via `hW12_us`:
      have hEvL12 := h4el_compAff_eval (hA := c12.affHom) (hB := J2) hA1 hA2 hA2b hId1 hId2b hc12_coc hJ2.1.2.2.2.2.2.1 hJ2.1.2.2.2.2.2.2.2.2.2.2.2.1
        (fun a => (hc12_c.2.2.2.1.1 a).2) (k := j2b') hy_cV hIn_j2b (hu2b_eq.symm ▸ hu2bV) (hu2b_eq.symm ▸ hSJ2b.1)
      rw [hu2b_eq] at hEvL12
      have hW13b_1b : AtlasIn C1b.O C1b.phi W13b (i1b, w1b) := by
        obtain ⟨q, hSq, hq⟩ := hJ1_W13b
        exact ⟨q, h4el_atlasSame_trans hA1b (h4el_atlasSame_symm hA1b ⟨hExR.choose_spec.1, rfl⟩)
          (h4el_atlasSame_trans hA1b (hJ1.1.2.2.2.2.2.1.1 (i2, y2) (i_j, y_j) hy2.1 hy_jV (h4el_atlasSame_trans hA1 (h4el_atlasSame_symm hA1 hSame12) hSj)) hSq), hq⟩
      have hMaps_R12 : AtlasMapsTo C1.O C1.phi C2b.O C2b.phi hR12.Vsrc hR12.f (i1, y1) (j2b', u2b') :=
        (hW12_map (i1, y1) (j2b', u2b') hpW12).mp ⟨(i_c, y_c), hSc, hEvL12.1, h4el_atlasSame_trans hA2b hEvL12.2.1 hSJ2b⟩
      obtain ⟨q1b_m, hJ1_m, h12b_m⟩ := (hComp_maps hA1 hA1b hA2b hJ1.1.2.2.2.2.2.1 hc12b_map _ _).mp hMaps_R12
      obtain ⟨⟨i1b', w1b'⟩, hS1b', hw1b'V, hSame_12b⟩ := h12b_m
      have hS_1b_eq : AtlasSame C1b.O C1b.phi (J1.f (i2, y2)) (i1b', w1b') := by
        obtain ⟨a1, ha1S, ha1V, ha1I⟩ := hJ1_m
        exact h4el_atlasSame_trans hA1b (hJ1.1.2.2.2.2.2.1.1 (i2, y2) a1 hy2.1 ha1V (h4el_atlasSame_trans hA1 (h4el_atlasSame_symm hA1 hSame12) ha1S)) (h4el_atlasSame_trans hA1b ha1I hS1b')
      have hw1b'_eq : atlasCoord C1b.phi (J1.f (i2, y2)) i1b' = w1b' := hS_1b_eq.2
      have hEvR12 := h4el_compAff_eval (hA := J1) (hB := conjCalibratedAffineHom c12.affHom) hA1 hA1b hA2b hId1 hId2b
        hJ1.1.2.2.2.2.2.2.2.2.2.2.2.1 hc12b_map hc12b_coc
        (fun a => (hJ1.1.2.2.2.1.1 a).2) (k := j2b') hy2.1 hS_1b_eq.1 (hw1b'_eq.symm ▸ hw1b'V) (hw1b'_eq.symm ▸ hSame_12b.1)
      rw [hw1b'_eq] at hEvR12
      have hEvR12_c : hR12.unit i2 j2b' y2 = (conjCalibratedAffineHom c12.affHom).unit i1b' j2b' w1b' * J1.unit i2 i1b' y2 ∧
          hR12.shift i2 j2b' y2 = ((conjCalibratedAffineHom c12.affHom).unit i1b' j2b' w1b')⁻¹ * J1.shift i2 i1b' y2 + (conjCalibratedAffineHom c12.affHom).shift i1b' j2b' w1b' :=
        ⟨hEvR12.2.2.1, hEvR12.2.2.2⟩
      have hUS_C := hW12_us i_c i2 j2b' y_c y2 hEvL12.1 hEvR12.1
        (let ⟨q, hSq, hq⟩ := hpW12; ⟨q, h4el_atlasSame_trans hA1 (h4el_atlasSame_symm hA1 hSc) hSq, hq⟩)
        (h4el_atlasSame_trans hA1 (h4el_atlasSame_symm hA1 hSc) hSame12)
        (h4el_atlasSame_trans hA2b hEvL12.2.1 hSJ2b).1
        (h4el_atlasSame_trans hA2b hEvR12.2.1 hSame_12b).1
      -- Step D: Compare `(conj c13)` at `(i1b, w1b)` with `conj(c23 ∘ c12)` at `(i1b', w1b')` via `hW13b_us`:
      have hS_1b : AtlasSame C1b.O C1b.phi (i1b, w1b) (i1b', w1b') := h4el_atlasSame_trans hA1b (h4el_atlasSame_symm hA1b ⟨hExR.choose_spec.1, rfl⟩) hS_1b_eq
      have hEv13b_c : w1b' ∈ (conjCalibratedAffineHom (h4CompAffHom C2 c12.affHom c23.affHom)).Vsrc i1b' ∧
          AtlasInChart C3b.O ((conjCalibratedAffineHom (h4CompAffHom C2 c12.affHom c23.affHom)).f (i1b', w1b')) k3 ∧
          (conjCalibratedAffineHom (h4CompAffHom C2 c12.affHom c23.affHom)).unit i1b' k3 w1b' =
            (conjCalibratedAffineHom c23.affHom).unit j2b' k3 u2b' * (conjCalibratedAffineHom c12.affHom).unit i1b' j2b' w1b' ∧
          (conjCalibratedAffineHom (h4CompAffHom C2 c12.affHom c23.affHom)).shift i1b' k3 w1b' =
            ((conjCalibratedAffineHom c23.affHom).unit j2b' k3 u2b')⁻¹ * (conjCalibratedAffineHom c12.affHom).shift i1b' j2b' w1b' +
            (conjCalibratedAffineHom c23.affHom).shift j2b' k3 u2b' := by
        have hEq2 : atlasCoord C2.phi (c12.affHom.f (i1b', conjVec w1b')) j2b' = conjVec u2b' := by
          simpa [conjCalibratedAffineHom, C2b, conjCalibratedAffineTuple, atlasCoord, conjAtlasPt, h4el_conjVec_invol] using congrArg conjVec hSame_12b.2
        have hEv := h4el_compAff_eval (hA := c12.affHom) (hB := c23.affHom) hA1 hA2 hA3 hId1 hId3 hc12_coc hc23_map hc23_coc
          (fun a => (hc12_c.2.2.2.1.1 a).2) (i := i1b') (j := j2b') (k := k3) (y := conjVec w1b')
          hw1b'V (by simpa [conjCalibratedAffineHom, C2b, conjCalibratedAffineTuple, AtlasInChart, conjAtlasPt, h4el_conjVec_invol] using hSame_12b.1)
          (by rw [hEq2]; exact hu2b'V)
          (by rw [hEq2]; simpa [conjCalibratedAffineHom, C3b, conjCalibratedAffineTuple, AtlasInChart, conjAtlasPt, h4el_conjVec_invol] using hSame_23b.1)
        rw [hEq2] at hEv
        refine ⟨hEv.1, by
            have hS3 : AtlasSame C3b.O C3b.phi ((conjCalibratedAffineHom (h4CompAffHom C2 c12.affHom c23.affHom)).f (i1b', w1b'))
                ((conjCalibratedAffineHom c23.affHom).f (j2b', u2b')) :=
              ⟨by simpa [conjCalibratedAffineHom, C3b, conjCalibratedAffineTuple, AtlasInChart, conjAtlasPt, h4el_conjVec_invol] using hEv.2.1.1,
               by simpa [conjCalibratedAffineHom, C3b, conjCalibratedAffineTuple, conjAtlasPt, h4el_conjVec_invol] using congrArg conjVec hEv.2.1.2⟩
            exact (h4el_atlasSame_trans hA3b hS3 hSame_23b).1,
          by simpa [conjCalibratedAffineHom, h4el_conjVec_invol, star_mul'] using congrArg star hEv.2.2.1,
          by simpa [conjCalibratedAffineHom, h4el_conjVec_invol, star_add, star_mul', star_inv₀] using congrArg star hEv.2.2.2⟩
      have hUS_D := hW13b_us i1b i1b' k3 w1b w1b' hExR.choose_spec.2 hEv13b_c.1 hW13b_1b hS_1b (by simpa [← hFR] using hInR) hEv13b_c.2.1
      -- Combine Steps A, B, C, D + cocycle laws of `c12` (between `j2a, j2b`) and `J1` (between `i1b, i1b'`):
      have hCoc_c12 := hc12_coc i_c i_c j2a j2b y_c y_c hy_cV hy_cV (h4el_atlasSame_refl hA1 ((hc12_c.2.2.2.1.1 i_c).2 hy_cV)) hIn_j2a hIn_j2b
      have hId_c := hId1 i_c y_c ((hc12_c.2.2.2.1.1 i_c).2 hy_cV)
      rw [hId_c.1, hId_c.2, mul_one, mul_zero, zero_add, hu2a_eq] at hCoc_c12
      have hCoc_J1 := hJ1.1.2.2.2.2.2.2.2.2.2.2.2.1 i2 i2 i1b i1b' y2 y2 hy2.1 hy2.1 (h4el_atlasSame_refl hA1 ((hJ1.1.2.2.2.1.1 i2).2 hy2.1)) hExR.choose_spec.1 hS_1b_eq.1
      have hId_2 := hId1 i2 y2 ((hJ1.1.2.2.2.1.1 i2).2 hy2.1)
      rw [hId_2.1, hId_2.2, mul_one, mul_zero, zero_add] at hCoc_J1
      have hCoc_C1 := hC1.1.2.1.1.2.2 i1 i_c i2 y1 hSc.1 (hSc.2.symm ▸ (h4el_atlasSame_trans hA1 (h4el_atlasSame_symm hA1 hSc) hSame12).1)
      have hCoc_A1 := hC1.2.2.2.1.2.2 i1 i_c i2 y1 hSc.1 (hSc.2.symm ▸ (h4el_atlasSame_trans hA1 (h4el_atlasSame_symm hA1 hSc) hSame12).1)
      rw [hSc.2] at hCoc_C1 hCoc_A1
      -- Unit identity:
      have hUnit_final : hR13.unit i2 k3 y2 * C1.c i1 i2 y1 = hL13.unit i1 k3 y1 := by
        rw [hUR, hUL, ← hUS_A.1, hEv13.2.2.1]
        have hD1 : (conjCalibratedAffineHom c13.affHom).unit i1b k3 w1b =
            (conjCalibratedAffineHom c23.affHom).unit j2b' k3 u2b' * (conjCalibratedAffineHom c12.affHom).unit i1b' j2b' w1b' * C1b.c i1b i1b' w1b := by
          rw [← hUS_D.1, hEv13b_c.2.2.1]
        rw [hD1]
        have hC1_eq : C1b.c i1b i1b' w1b * J1.unit i2 i1b y2 = J1.unit i2 i1b' y2 := hCoc_J1.1.symm
        have hC2_eq : (conjCalibratedAffineHom c12.affHom).unit i1b' j2b' w1b' * J1.unit i2 i1b' y2 * C1.c i_c i2 y_c = J2.unit j2b j2b' u2b * c12.affHom.unit i_c j2b y_c := by
          rw [← hEvR12_c.1, hUS_C.1, hEvL12.2.2.1]
        have hB_eq : (conjCalibratedAffineHom c23.affHom).unit j2b' k3 u2b' * J2.unit j2b j2b' u2b * C2.c j2a j2b u2a = J3.unit k1 k3 z1 * c23.affHom.unit j2a k1 u2a := by
          rw [← hEvR23_c.1, hUS_B.1, hEvL23_c.1]
        calc (conjCalibratedAffineHom c23.affHom).unit j2b' k3 u2b' * (conjCalibratedAffineHom c12.affHom).unit i1b' j2b' w1b' * C1b.c i1b i1b' w1b * J1.unit i2 i1b y2 * C1.c i1 i2 y1
            = (conjCalibratedAffineHom c23.affHom).unit j2b' k3 u2b' * ((conjCalibratedAffineHom c12.affHom).unit i1b' j2b' w1b' * (C1b.c i1b i1b' w1b * J1.unit i2 i1b y2) * C1.c i_c i2 y_c) * C1.c i1 i_c y1 := by rw [← hCoc_C1]; ring
          _ = ((conjCalibratedAffineHom c23.affHom).unit j2b' k3 u2b' * J2.unit j2b j2b' u2b) * c12.affHom.unit i_c j2b y_c * C1.c i1 i_c y1 := by rw [hC1_eq, hC2_eq]; ring
          _ = ((conjCalibratedAffineHom c23.affHom).unit j2b' k3 u2b' * J2.unit j2b j2b' u2b * C2.c j2a j2b u2a) * c12.affHom.unit i_c j2a y_c * C1.c i1 i_c y1 := by rw [hCoc_c12.1]; ring
          _ = J3.unit k1 k3 z1 * (c23.affHom.unit j2a k1 u2a * c12.affHom.unit i_c j2a y_c * C1.c i1 i_c y1) := by rw [hB_eq]; ring
      -- Shift identity:
      have hShift_final : (hR13.unit i2 k3 y2)⁻¹ * C1.a i1 i2 y1 + hR13.shift i2 k3 y2 = hL13.shift i1 k3 y1 := by
        rw [hShL, ← hUS_A.2, hEv13.2.2.1, hEv13.2.2.2, hShR]
        have hCne1 : C1.c i1 i_c y1 ≠ 0 := h4el_cY_ne_zero hC1 hSc.1
        have hUR_eq1 : hR13.unit i2 k3 y2 * C1.c i_c i2 y_c = J3.unit k1 k3 z1 * c23.affHom.unit j2a k1 u2a * c12.affHom.unit i_c j2a y_c :=
          mul_right_cancel₀ hCne1 (by
            calc hR13.unit i2 k3 y2 * C1.c i_c i2 y_c * C1.c i1 i_c y1 = hR13.unit i2 k3 y2 * C1.c i1 i2 y1 := by rw [← hCoc_C1]; ring
              _ = hL13.unit i1 k3 y1 := hUnit_final
              _ = J3.unit k1 k3 z1 * c23.affHom.unit j2a k1 u2a * c12.affHom.unit i_c j2a y_c * C1.c i1 i_c y1 := by rw [hUL, ← hUS_A.1, hEv13.2.2.1]; ring)
        have hUR_eq2 : hR13.unit i2 k3 y2 = (conjCalibratedAffineHom c23.affHom).unit j2b' k3 u2b' * ((conjCalibratedAffineHom c12.affHom).unit i1b' j2b' w1b' * J1.unit i2 i1b' y2) := by
          have hC1_eq : C1b.c i1b i1b' w1b * J1.unit i2 i1b y2 = J1.unit i2 i1b' y2 := hCoc_J1.1.symm
          rw [hUR, ← hUS_D.1, hEv13b_c.2.2.1]
          calc (conjCalibratedAffineHom c23.affHom).unit j2b' k3 u2b' * (conjCalibratedAffineHom c12.affHom).unit i1b' j2b' w1b' * C1b.c i1b i1b' w1b * J1.unit i2 i1b y2
              = (conjCalibratedAffineHom c23.affHom).unit j2b' k3 u2b' * ((conjCalibratedAffineHom c12.affHom).unit i1b' j2b' w1b' * (C1b.c i1b i1b' w1b * J1.unit i2 i1b y2)) := by ring
            _ = (conjCalibratedAffineHom c23.affHom).unit j2b' k3 u2b' * ((conjCalibratedAffineHom c12.affHom).unit i1b' j2b' w1b' * J1.unit i2 i1b' y2) := by rw [hC1_eq]
        have hD_u : (conjCalibratedAffineHom c13.affHom).unit i1b k3 w1b =
            (conjCalibratedAffineHom c23.affHom).unit j2b' k3 u2b' * (conjCalibratedAffineHom c12.affHom).unit i1b' j2b' w1b' * C1b.c i1b i1b' w1b := by
          rw [← hUS_D.1, hEv13b_c.2.2.1]
        have hD_s : (conjCalibratedAffineHom c13.affHom).shift i1b k3 w1b =
            ((conjCalibratedAffineHom c23.affHom).unit j2b' k3 u2b' * (conjCalibratedAffineHom c12.affHom).unit i1b' j2b' w1b')⁻¹ * C1b.a i1b i1b' w1b +
            (((conjCalibratedAffineHom c23.affHom).unit j2b' k3 u2b')⁻¹ * (conjCalibratedAffineHom c12.affHom).shift i1b' j2b' w1b' +
              (conjCalibratedAffineHom c23.affHom).shift j2b' k3 u2b') := by
          rw [← hUS_D.2, hEv13b_c.2.2.1, hEv13b_c.2.2.2]
        have hC_s : ((conjCalibratedAffineHom c12.affHom).unit i1b' j2b' w1b' * J1.unit i2 i1b' y2)⁻¹ * C1.a i_c i2 y_c +
            (((conjCalibratedAffineHom c12.affHom).unit i1b' j2b' w1b')⁻¹ * J1.shift i2 i1b' y2 + (conjCalibratedAffineHom c12.affHom).shift i1b' j2b' w1b') =
            (J2.unit j2b j2b' u2b)⁻¹ * c12.affHom.shift i_c j2b y_c + J2.shift j2b j2b' u2b := by
          rw [← hEvR12_c.1, ← hEvR12_c.2, hUS_C.2, hEvL12.2.2.2]
        have hB_u : (conjCalibratedAffineHom c23.affHom).unit j2b' k3 u2b' * J2.unit j2b j2b' u2b * C2.c j2a j2b u2a = J3.unit k1 k3 z1 * c23.affHom.unit j2a k1 u2a := by
          rw [← hEvR23_c.1, hUS_B.1, hEvL23_c.1]
        have hB_s : ((conjCalibratedAffineHom c23.affHom).unit j2b' k3 u2b' * J2.unit j2b j2b' u2b)⁻¹ * C2.a j2a j2b u2a +
            (((conjCalibratedAffineHom c23.affHom).unit j2b' k3 u2b')⁻¹ * J2.shift j2b j2b' u2b + (conjCalibratedAffineHom c23.affHom).shift j2b' k3 u2b') =
            (J3.unit k1 k3 z1)⁻¹ * c23.affHom.shift j2a k1 u2a + J3.shift k1 k3 z1 := by
          rw [← hEvR23_c.1, ← hEvR23_c.2, hUS_B.2, hEvL23_c.2]
        calc (hR13.unit i2 k3 y2)⁻¹ * C1.a i1 i2 y1 + (((conjCalibratedAffineHom c13.affHom).unit i1b k3 w1b)⁻¹ * J1.shift i2 i1b y2 + (conjCalibratedAffineHom c13.affHom).shift i1b k3 w1b)
            = (hR13.unit i2 k3 y2 * C1.c i_c i2 y_c)⁻¹ * C1.a i1 i_c y1 + (hR13.unit i2 k3 y2)⁻¹ * C1.a i_c i2 y_c +
              (((conjCalibratedAffineHom c13.affHom).unit i1b k3 w1b)⁻¹ * J1.shift i2 i1b y2 + (conjCalibratedAffineHom c13.affHom).shift i1b k3 w1b) := by
                rw [hCoc_A1]; simp only [mul_inv]; ring
          _ = (J3.unit k1 k3 z1 * c23.affHom.unit j2a k1 u2a * c12.affHom.unit i_c j2a y_c)⁻¹ * C1.a i1 i_c y1 +
              ((conjCalibratedAffineHom c23.affHom).unit j2b' k3 u2b')⁻¹ *
                (((conjCalibratedAffineHom c12.affHom).unit i1b' j2b' w1b' * J1.unit i2 i1b' y2)⁻¹ * C1.a i_c i2 y_c +
                  (((conjCalibratedAffineHom c12.affHom).unit i1b' j2b' w1b')⁻¹ * ((C1b.c i1b i1b' w1b)⁻¹ * J1.shift i2 i1b y2 + C1b.a i1b i1b' w1b) +
                    (conjCalibratedAffineHom c12.affHom).shift i1b' j2b' w1b')) +
              (conjCalibratedAffineHom c23.affHom).shift j2b' k3 u2b' := by
                rw [hUR_eq1, hUR_eq2, hD_u, hD_s]; simp only [mul_inv]; ring
          _ = (J3.unit k1 k3 z1 * c23.affHom.unit j2a k1 u2a * c12.affHom.unit i_c j2a y_c)⁻¹ * C1.a i1 i_c y1 +
              ((conjCalibratedAffineHom c23.affHom).unit j2b' k3 u2b')⁻¹ * ((J2.unit j2b j2b' u2b)⁻¹ * c12.affHom.shift i_c j2b y_c + J2.shift j2b j2b' u2b) +
              (conjCalibratedAffineHom c23.affHom).shift j2b' k3 u2b' := by
                rw [← hCoc_J1.2, hC_s]
          _ = (J3.unit k1 k3 z1 * c23.affHom.unit j2a k1 u2a * c12.affHom.unit i_c j2a y_c)⁻¹ * C1.a i1 i_c y1 +
              ((conjCalibratedAffineHom c23.affHom).unit j2b' k3 u2b' * J2.unit j2b j2b' u2b * C2.c j2a j2b u2a)⁻¹ * c12.affHom.shift i_c j2a y_c +
              (((conjCalibratedAffineHom c23.affHom).unit j2b' k3 u2b' * J2.unit j2b j2b' u2b)⁻¹ * C2.a j2a j2b u2a +
                (((conjCalibratedAffineHom c23.affHom).unit j2b' k3 u2b')⁻¹ * J2.shift j2b j2b' u2b + (conjCalibratedAffineHom c23.affHom).shift j2b' k3 u2b')) := by
                rw [hCoc_c12.2]; simp only [mul_inv]; ring
          _ = (J3.unit k1 k3 z1)⁻¹ * ((c23.affHom.unit j2a k1 u2a * c12.affHom.unit i_c j2a y_c)⁻¹ * C1.a i1 i_c y1 +
                ((c23.affHom.unit j2a k1 u2a)⁻¹ * c12.affHom.shift i_c j2a y_c + c23.affHom.shift j2a k1 u2a)) + J3.shift k1 k3 z1 := by
                rw [hB_u, hB_s]; simp only [mul_inv]; ring
      exact ⟨hUnit_final, hShift_final⟩
  let c13_cent : OpPhysicalComparison ι μ := { c13 with spin := FullSpinGroup.central * c13.spin }
  refine ⟨⟨hSp13, hGermReal⟩, ⟨hSpCent, hGermReal⟩, hCent_ne, fun ⟨_, hIso⟩ => ?_⟩
  have hEqSp : c13.spin = FullSpinGroup.central * c13.spin := hIso.1.2
  have h1 : (1 : FullSpinGroup.Spin) = FullSpinGroup.central := by
    have := congrArg (· * c13.spin⁻¹) hEqSp; simpa [mul_assoc] using this
  exact hCent_ne h1.symm

end MovingComposition

/-! ### 4. Block (3c) — Passive-Parameter and `H1BoundedIndependentFamilyRelativeV2` Compatibility -/

section PassiveFamilies

/-- Slice any `H1SlitProjectiveCalibrationAtlasV1 O x keep` at a parameter point `s0 : B`
into a constant `MPt`-indexed root atlas over `{a : α // s0 ∈ C.X a}` at basepoint `x s0`. -/
private abbrev h4el_slice_root_atlas {B ι α : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [Fintype α]
    {O : B → IndependentOperatorTuple ι} {x : B → MPt} {keep : B → ι → H3ModQ → Prop}
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) O x keep) (s0 : B) :
    H1SlitProjectiveCalibrationAtlasV1 (α := {a : α // s0 ∈ C.X a}) (fun _ : MPt => O s0) (fun _ => x s0)
      (fun _ i q => keep s0 i q) :=
  { index := fun a => C.index a.1
    X := fun _ => Set.univ
    V := fun a => C.V a.1
    open_base := fun _ => isOpen_univ
    open_angle := fun a => C.open_angle a.1
    standard := fun a _ => C.standard a.1 s0
    line := fun a =>
      { frame :=
          { line := fun p => (C.line a.1).frame.line (s0, p.2)
            line_analytic := fun p hp =>
              AnalyticAt.comp (g := fun pt : B × H3ModQ => (C.line a.1).frame.line pt 1)
                (f := fun q : MPt × H3ModQ => (s0, q.2))
                ((C.line a.1).frame.line_analytic (s0, p.2) ⟨a.2, hp.2⟩)
                (analyticAt_const.prod analyticAt_snd)
            relativeSquare := fun p => (C.line a.1).frame.relativeSquare (s0, p.2)
            relativeSquare_analytic := fun p hp =>
              AnalyticAt.comp (g := fun pt : B × H3ModQ => (C.line a.1).frame.relativeSquare pt)
                (f := fun q : MPt × H3ModQ => (s0, q.2))
                ((C.line a.1).frame.relativeSquare_analytic (s0, p.2) ⟨a.2, hp.2⟩)
                (analyticAt_const.prod analyticAt_snd)
            relativeSquare_ne := fun p hp => (C.line a.1).frame.relativeSquare_ne (s0, p.2) ⟨a.2, hp.2⟩
            baseFrame := fun _ => (C.line a.1).frame.baseFrame s0
            baseFrame_analytic := fun _ _ => analyticAt_const
            baseFrame_ne := fun _ _ => (C.line a.1).frame.baseFrame_ne s0 a.2 }
        model := fun _ _ p hp => (C.line a.1).model s0 a.2 p hp
        model_reads := fun _ _ p hp v hW => (C.line a.1).model_reads s0 a.2 p hp v hW }
    lift := fun a _ _ => C.lift a.1 s0 a.2
    cover := fun _ i q hq => let ⟨a, hi, hX, hV⟩ := C.cover s0 i q hq; ⟨⟨a, hX⟩, hi, Set.mem_univ _, hV⟩
    flat := fun _ => C.flat s0
    flat_iso := fun _ ⟨a, _⟩ => C.flat_iso s0 ⟨a.1, a.2⟩
    square := fun a b _ _ p hp h1 h2 => C.square a.1 b.1 s0 ⟨a.2, b.2⟩ p hp h1 h2
    angular := fun a b _ _ _ Ua Ub Wa Wb hOv La Lb hWa hWb pa pb hCoord ha hb ra rb v hv =>
      C.angular a.1 b.1 s0 a.2 b.2 Ua Ub Wa Wb hOv La Lb hWa hWb pa pb hCoord ha hb ra rb v hv }

private lemma h4el_block3c_families
    (hGenLift : T_h_4c2d_general_rooted_real_lift_v1)
    (hEqv : T_h_4c2d_rooted_real_structure_equivalence_v1)
    (h57 : T_5_7_calibrated_affine_equivalence_v1) :
    ((∀ {B ι α : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [Fintype α]
      (S : Set B) (Λ : B → ℝ) (O : B → IndependentOperatorTuple ι) {keep : B → ι → H3ModQ → Prop}
      (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) O (fun _ => (0 : MPt)) keep) (J_aff : B → CalibratedAffineHom ι ι),
      (∀ b ∈ S, IsIndependentOperatorObjectV2 (Λ b : ℂ) (O b)) →
      (∀ b ∈ S, IsCalibratedAffineRealityInvolution (opToCalibratedAffine (O b)) (J_aff b)) →
      (∀ b ∈ S, ∀ a : α, b ∈ C.X a → ∀ W : Set H3ModQ, IsOpen W → W ⊆ C.V a →
        (∀ v, opModIsAnalytic 0 (h1SymbolCone W) v → opModIsAnalytic 0 (h1SymbolCone W) (C.standard a b v)) ∧
        (∀ c v, opModIsAnalytic 0 (h1SymbolCone W) v → opModEqOn (h1SymbolCone W) (C.standard a b (opModSmul c v)) (opModSmul c (C.standard a b v)))) →
      (∀ b ∈ S, ∀ (a' b' : Bool) (z : ℂ × ℂ), ∃ (i : ι) (q : H3ModQ),
        P1P1Same a' b' z ((O b).modPatch i).1 ((O b).modPatch i).2 (q 0, q 1) ∧ keep b i q) →
      (∀ b ∈ S,
        ∃ (n : ℕ) (R : IndependentOperatorTuple (Fin n)) (ref : Fin n → ι) (chartSwap : Fin n → Fin n)
          (h_to : CalibratedAffineHom ι (Fin n)) (h_from : CalibratedAffineHom (Fin n) ι)
          (J_aff_R : CalibratedAffineHom (Fin n) (Fin n)) (JOp : Fin n → F1ZSym → F1ZSym)
          (TOp : Fin n → Fin n → F1ZSym) (ZOp : Fin n → F1ZSym) (jMod : Fin n → OpModSec → OpModSec)
          (comp_R : OpPhysicalComparison (Fin n) (Fin n)) (γ : Type) (fγ : Fintype γ),
          letI := fγ; let Rbar := conjOpTuple R
          let keepR : MPt → Fin n → H3ModQ → Prop := fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a
          let keepRBar : MPt → Fin n → H3ModQ → Prop := fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ Rbar.modDom 0 a
          ∃ (Cbar_R : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => Rbar) (fun _ => (0 : MPt)) keepRBar)
            (C_R : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => (conjCalibratedAffineHom J_aff_R).base 0) keepR)
            (old : γ → α),
            IsIndependentOperatorObjectV2 (Λ b : ℂ) R ∧ IsOpFiniteRefinementV2 (O b) R ref ∧ (∀ i, chartSwap (chartSwap i) = i) ∧
            h_to.base = id ∧ h_from.base = id ∧
            IsCalibratedAffineComparison (opToCalibratedAffine (O b)) (opToCalibratedAffine R) h_to ∧
            IsCalibratedAffineComparison (opToCalibratedAffine R) (opToCalibratedAffine (O b)) h_from ∧
            CalibratedAffineComparisonGermEq (opToCalibratedAffine R) (conjCalibratedAffineTuple (opToCalibratedAffine R)) J_aff_R
              (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine (O b)))
                (h4CompAffHom (opToCalibratedAffine (O b)) h_from (J_aff b)) (conjCalibratedAffineHom h_to)) ∧
            (∀ c : γ, C.index (old c) = ref (C_R.index c) ∧ b ∈ C.X (old c)) ∧
            h4RootSliceStandardAtV1 Cbar_R ∧ h4RootSliceStandardAtV1 C_R ∧
            (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt), Cbar_R.flat 0 I z = star (C_R.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) ∧
            IsRootedOpRealStructureV1 R J_aff_R chartSwap JOp TOp ZOp jMod Cbar_R C_R ∧
            comp_R.affHom = conjCalibratedAffineHom J_aff_R ∧ comp_R.spin = 1 ∧
            (∀ i, comp_R.kOp i (chartSwap i) = JOp i ∧ comp_R.FMod i (chartSwap i) = jMod i) ∧
            (∀ i j, comp_R.TOp i j (chartSwap i) (chartSwap j) = TOp i j) ∧
            (∀ h_eq : comp_R.affHom.base 0 = (conjCalibratedAffineHom J_aff_R).base 0,
              IsRootedOpPhysicalComparisonV1 Rbar R 1 (fun _ => 1) id id comp_R Cbar_R (h_eq.symm ▸ C_R)) ∧
            (∀ s : ℂ, s ≠ 1 → ¬ IsRootedOpRealStructureV1 R J_aff_R chartSwap JOp TOp ZOp (fun i v => opModSmul s (jMod i v)) Cbar_R C_R) ∧
            (∀ {J_aff_R' : CalibratedAffineHom (Fin n) (Fin n)} {JOp' : Fin n → F1ZSym → F1ZSym}
              {TOp' : Fin n → Fin n → F1ZSym} {ZOp' : Fin n → F1ZSym} {jMod' : Fin n → OpModSec → OpModSec}
              {comp_R' : OpPhysicalComparison (Fin n) (Fin n)}
              (C_R' : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => (conjCalibratedAffineHom J_aff_R').base 0) keepR),
              (∀ h0 : (conjCalibratedAffineHom J_aff_R).base 0 = (conjCalibratedAffineHom J_aff_R').base 0, h0 ▸ C_R = C_R') →
              IsRootedOpRealStructureV1 R J_aff_R' chartSwap JOp' TOp' ZOp' jMod' Cbar_R C_R' →
              comp_R'.affHom = conjCalibratedAffineHom J_aff_R' → comp_R'.spin = 1 →
              (∀ i, comp_R'.kOp i (chartSwap i) = JOp' i ∧ comp_R'.FMod i (chartSwap i) = jMod' i) →
              (∀ i j, comp_R'.TOp i j (chartSwap i) (chartSwap j) = TOp' i j) →
              (∀ h_eq' : comp_R'.affHom.base 0 = (conjCalibratedAffineHom J_aff_R').base 0,
                IsRootedOpPhysicalComparisonV1 Rbar R 1 (fun _ => 1) id id comp_R' Cbar_R (h_eq'.symm ▸ C_R')) →
              (RootedOpRealEquivV1 R chartSwap J_aff_R J_aff_R' JOp JOp' TOp TOp' ZOp ZOp' jMod jMod' ↔
                CalibratedAffineComparisonGermEq (opToCalibratedAffine R) (conjCalibratedAffineTuple (opToCalibratedAffine R)) J_aff_R J_aff_R'))) ∧
      (∀ b₁ ∈ S, ∀ b₂ ∈ S, Λ b₁ = Λ b₂ →
        ∀ {α₁ β₁ : Type} [Fintype α₁] [Fintype β₁]
          {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
          {c1 c2 : OpPhysicalComparison ι ι} {rs rt : MPt → ι → H3ModQ → Prop}
          (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O b₁) (fun _ => (0 : MPt)) rs)
          (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O b₂) (fun _ => c1.affHom.base 0) rt)
          (Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O b₂) (fun _ => c2.affHom.base 0) rt),
          h4HasLocalSkyModuleDataV1 (O b₂) (c1.affHom.base 0) → h4RootSliceStandardAtV1 Ct1 →
          (∀ h0 : c1.affHom.base 0 = c2.affHom.base 0, h0 ▸ Ct1 = Ct2) →
          IsRootedOpPhysicalComparisonV1 (O b₁) (O b₂) rho E phi psi c1 Cs Ct1 →
          IsRootedOpPhysicalComparisonV1 (O b₁) (O b₂) rho E phi psi c2 Cs Ct2 →
          IsRealCompatibleOpComparisonV1 (O b₁) (O b₂) (J_aff b₁) (J_aff b₂) c1 →
          IsRealCompatibleOpComparisonV1 (O b₁) (O b₂) (J_aff b₁) (J_aff b₂) c2 →
          (OpPhysicalHomEquivV2 (O b₁) (O b₂) c1 c2 ↔
            CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine (O b₁)) (opToCalibratedAffine (O b₂)) (c1.affHom, c1.spin) (c2.affHom, c2.spin)))) ∧
    (∀ {k : ℕ} {ι V E U C α β : Type} [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
      {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites)
      (p : H1PassiveParameterV1 k) (Λ_r : ℝ),
      p ∈ a.retained ×ˢ Metric.closedBall (0 : ℂ) R → L p.1 p.2 = (Λ_r : ℂ) →
      (∀ J_p : CalibratedAffineHom ι ι,
        IsCalibratedAffineRealityInvolution (opToCalibratedAffine (O p.1 p.2)) J_p →
        ∃ (n : ℕ) (R_p : IndependentOperatorTuple (Fin n)) (ref_p : Fin n → ι)
          (chartSwap_p : Fin n → Fin n)
          (h_to_p : CalibratedAffineHom ι (Fin n)) (h_from_p : CalibratedAffineHom (Fin n) ι)
          (J_aff_p : CalibratedAffineHom (Fin n) (Fin n))
          (JOp_p : Fin n → F1ZSym → F1ZSym) (TOp_p : Fin n → Fin n → F1ZSym)
          (ZOp_p : Fin n → F1ZSym) (jMod_p : Fin n → OpModSec → OpModSec)
          (comp_p : OpPhysicalComparison (Fin n) (Fin n)) (γ : Type) (fγ : Fintype γ),
          letI := fγ; let RpBar := conjOpTuple R_p
          let keepP : MPt → Fin n → H3ModQ → Prop := fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R_p.modDom 0 c
          let keepPBar : MPt → Fin n → H3ModQ → Prop := fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ RpBar.modDom 0 c
          ∃ (Cbar_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => RpBar) (fun _ => (0 : MPt)) keepPBar)
            (C_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R_p) (fun _ => (conjCalibratedAffineHom J_aff_p).base 0) keepP)
            (old_p : γ → α),
            IsIndependentOperatorObjectV2 (Λ_r : ℂ) R_p ∧ IsOpFiniteRefinementV2 (O p.1 p.2) R_p ref_p ∧
            (∀ i, chartSwap_p (chartSwap_p i) = i) ∧
            h_to_p.base = id ∧ h_from_p.base = id ∧
            IsCalibratedAffineComparison (opToCalibratedAffine (O p.1 p.2)) (opToCalibratedAffine R_p) h_to_p ∧
            IsCalibratedAffineComparison (opToCalibratedAffine R_p) (opToCalibratedAffine (O p.1 p.2)) h_from_p ∧
            CalibratedAffineComparisonGermEq (opToCalibratedAffine R_p) (conjCalibratedAffineTuple (opToCalibratedAffine R_p)) J_aff_p
              (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine (O p.1 p.2)))
                (h4CompAffHom (opToCalibratedAffine (O p.1 p.2)) h_from_p J_p) (conjCalibratedAffineHom h_to_p)) ∧
            (∀ c : γ, F.base.rootAtlas.index (old_p c) = ref_p (C_p.index c) ∧ (p, (0 : MPt)) ∈ F.base.rootAtlas.X (old_p c)) ∧
            h4RootSliceStandardAtV1 Cbar_p ∧ h4RootSliceStandardAtV1 C_p ∧
            (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt), Cbar_p.flat 0 I z = star (C_p.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) ∧
            IsRootedOpRealStructureV1 R_p J_aff_p chartSwap_p JOp_p TOp_p ZOp_p jMod_p Cbar_p C_p ∧
            comp_p.affHom = conjCalibratedAffineHom J_aff_p ∧ comp_p.spin = 1 ∧
            (∀ i, comp_p.kOp i (chartSwap_p i) = JOp_p i ∧ comp_p.FMod i (chartSwap_p i) = jMod_p i) ∧
            (∀ i j, comp_p.TOp i j (chartSwap_p i) (chartSwap_p j) = TOp_p i j) ∧
            (∀ h_eq : comp_p.affHom.base 0 = (conjCalibratedAffineHom J_aff_p).base 0,
              IsRootedOpPhysicalComparisonV1 RpBar R_p 1 (fun _ => 1) id id comp_p Cbar_p (h_eq.symm ▸ C_p)) ∧
            (∀ s : ℂ, s ≠ 1 → ¬ IsRootedOpRealStructureV1 R_p J_aff_p chartSwap_p JOp_p TOp_p ZOp_p (fun i v => opModSmul s (jMod_p i v)) Cbar_p C_p)) ∧
      (∀ g : MetricField,
        CalibratedAffineRecovers (opToCalibratedAffine (O p.1 p.2)) g →
        IsLorentzRealRecordPair (Λ_r : ℂ) (germPlusRecord (Λ_r : ℂ) g) (germMinusRecord (Λ_r : ℂ) g) →
        ∃ J_p : CalibratedAffineHom ι ι, IsCalibratedAffineRealityInvolution (opToCalibratedAffine (O p.1 p.2)) J_p))) := by
  constructor
  · intro B ι α _ _ _ S Λ O keep C J_aff hOb hJb hStd hCovB
    refine ⟨fun b hb => ?_, fun b₁ hb₁ b₂ hb₂ hLam α₁ β₁ _ _ rho E phi psi c1 c2 rs rt Cs Ct1 Ct2 hLoc2 hStd1 hCtEq hc1 hc2 hr1 hr2 => ?_⟩
    · let Cb := h4el_slice_root_atlas C b
      have hCb_std : h4RootSliceStandardAtV1 Cb := fun a _ W hWo hWsub => hStd b hb a.1 a.2 W hWo hWsub
      obtain ⟨n, R, ref, chartSwap, h_to, h_from, J_aff_R, JOp, TOp, ZOp, jMod, comp_R, γ, fγ, Cbar_R, C_R, old_b,
        _, hJR_b0, hR, hRbar, hRef, hSwap, hTo_b, hFrom_b, hTo, hFrom, _, _, _, hJR_germ,
        hCbar_std, hC_std, hC_idx, _, _, hC_fl, _, _, hReal, hAff, hSpin, hKF, hT, hComp, hRig⟩ :=
        hGenLift.1 Cb (hOb b hb) (hJb b hb) hCb_std (hCovB b hb)
      refine ⟨n, R, ref, chartSwap, h_to, h_from, J_aff_R, JOp, TOp, ZOp, jMod, comp_R, γ, fγ, Cbar_R, C_R, fun c => (old_b c).1,
        hR, hRef, hSwap, hTo_b, hFrom_b, hTo, hFrom, hJR_germ,
        fun c => ⟨(hC_idx c).2.1, (old_b c).2⟩, hCbar_std, hC_std, hC_fl, hReal, hAff, hSpin, hKF, hT, hComp, hRig, ?_⟩
      intro J_aff_R' JOp' TOp' ZOp' jMod' comp_R' C_R' hC_eq hReal' hAff' hSpin' hKF' hT' hComp'
      have hBase1 : comp_R.affHom.base 0 = (conjCalibratedAffineHom J_aff_R).base 0 := by rw [hAff]
      have hBase2 : comp_R'.affHom.base 0 = (conjCalibratedAffineHom J_aff_R').base 0 := by rw [hAff']
      exact hEqv.2.2.1.1 Cbar_R (hBase1.symm ▸ C_R) (hBase2.symm ▸ C_R') hR hRbar
        (by rw [hBase1, hJR_b0]; exact h4el_locData0 hR)
        (by have : ∀ (x0 : MPt) (hx : x0 = (conjCalibratedAffineHom J_aff_R).base 0),
                h4RootSliceStandardAtV1 (hx.symm ▸ C_R : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => x0) _) := by
              rintro _ rfl; exact hC_std
            exact this _ hBase1)
        (fun h0 => by
          have : ∀ (x1 x2 : MPt) (h1 : x1 = (conjCalibratedAffineHom J_aff_R).base 0) (h2 : x2 = (conjCalibratedAffineHom J_aff_R').base 0)
              (h12 : x1 = x2), h12 ▸ (h1.symm ▸ C_R : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => x1) _) =
                (h2.symm ▸ C_R' : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => x2) _) := by
            rintro _ _ rfl rfl h12; exact hC_eq h12
          exact this _ _ hBase1 hBase2 h0)
        hAff hAff' (hSpin.trans hSpin'.symm)
        (fun i => ⟨(hKF i).1, (hKF' i).1, (hKF i).2, (hKF' i).2⟩) (fun i j => ⟨hT i j, hT' i j⟩)
        (hComp hBase1) (hComp' hBase2)
        (fun h1 => by
          have : ∀ (x1 : MPt) (hx : x1 = (conjCalibratedAffineHom J_aff_R).base 0) (hx' : x1 = (conjCalibratedAffineHom J_aff_R).base 0),
              hx' ▸ (hx.symm ▸ C_R : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => x1) _) = C_R := by
            rintro _ rfl _; rfl
          rw [this _ hBase1 h1]; exact hReal)
        (fun h2 => by
          have : ∀ (x2 : MPt) (hx : x2 = (conjCalibratedAffineHom J_aff_R').base 0) (hx' : x2 = (conjCalibratedAffineHom J_aff_R').base 0),
              hx' ▸ (hx.symm ▸ C_R' : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => x2) _) = C_R' := by
            rintro _ rfl _; rfl
          rw [this _ hBase2 h2]; exact hReal')
    · exact ((hEqv.2.2.1.2.1 (hOb b₁ hb₁) (hLam ▸ hOb b₂ hb₂) (hJb b₁ hb₁) (hJb b₂ hb₂)).1
        Cs Ct1 Ct2 hLoc2 hStd1 hCtEq hc1 hc2).2 hr1 hr2
  · intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites F p Λ_r hp hL
    have hOp : IsIndependentOperatorObjectV2 (Λ_r : ℂ) (O p.1 p.2) :=
      hL ▸ F.base.fibre p ⟨F.base.parameter_retained hp.1, Metric.closedBall_subset_ball F.base.amplitude_upper hp.2⟩
    refine ⟨fun J_p hJp => ?_, fun g hRec hLor => ?_⟩
    · let Cp := h4el_slice_root_atlas F.base.rootAtlas (p, (0 : MPt))
      have hCp_std : h4RootSliceStandardAtV1 Cp := fun c _ W hWo hWsub => by
        obtain ⟨q, rZ, rTh, ph, st, inv, hCh⟩ := F.base.atlas_standard c.1 (p, (0 : MPt)) c.2
        have hW_eq : {pt ∈ (O p.1 p.2).modDom 0 (F.base.rootAtlas.index c.1) | (![pt.1.1, pt.1.2] : H3ModQ) ∈ W} = h1SymbolCone W := by
          ext ⟨q', t⟩; exact ⟨fun h => ⟨h.2, ((h4el_modAt0 hOp).1 _).2 _ h.1 |>.1⟩,
            fun ⟨hqW, ht⟩ => ⟨hCh.2.2.2.2.2.1 ![q'.1, q'.2] (hWsub hqW) t ht, hqW⟩⟩
        have hI := hCh.2.2.2.2.2.2.2.2.2.2.2.2 W hWo hWsub; rw [hW_eq] at hI
        exact ⟨fun v hv => (hI.2.2.2.1 0 v hv).1, fun sc v hv => (hI.2.2.1 0 sc v hv).1⟩
      obtain ⟨n, R_p, ref_p, chartSwap_p, h_to_p, h_from_p, J_aff_p, JOp_p, TOp_p, ZOp_p, jMod_p, comp_p, γ, fγ,
        Cbar_p, C_p, old_p, _, _, hRp, _, hRef_p, hSwap_p, hTo_b, hFrom_b, hTo_p, hFrom_p, _, _, _, hJp_germ,
        hCbar_std, hC_std, hC_idx, _, _, hC_fl, _, _, hReal_p, hAff_p, hSpin_p, hKF_p, hT_p, hComp_p, hRig_p⟩ :=
        hGenLift.1 Cp hOp hJp hCp_std (F.base.whole_sky (p, (0 : MPt)) (F.base.pointCore_center p hp))
      exact ⟨n, R_p, ref_p, chartSwap_p, h_to_p, h_from_p, J_aff_p, JOp_p, TOp_p, ZOp_p, jMod_p, comp_p, γ, fγ,
        Cbar_p, C_p, fun c => (old_p c).1, hRp, hRef_p, hSwap_p, hTo_b, hFrom_b, hTo_p, hFrom_p, hJp_germ,
        fun c => ⟨(hC_idx c).2.1, (old_p c).2⟩, hCbar_std, hC_std, hC_fl, hReal_p, hAff_p, hSpin_p, hKF_p, hT_p, hComp_p, hRig_p⟩
    · have h57R := h4el_57_lorentzReal h57 Λ_r ι (opToCalibratedAffine (O p.1 p.2)) (h4el_calObj hOp) g hRec
      exact h57R.2.2.2.1.mp (h57R.2.2.1.mp hLor)

end PassiveFamilies

/-! ### 5. Main Public Theorem (`S_h_4c2d_rooted_real_structure_existence_lift_v1_projective_v1_v1`) -/

theorem S_h_4c2d_rooted_real_structure_existence_lift_v1_projective_v1_v1
    (hFlatConj : T_h_4c2d_conj_atlas_and_flat_real_v1)
    (hGenLift : T_h_4c2d_general_rooted_real_lift_v1)
    (hEqv : T_h_4c2d_rooted_real_structure_equivalence_v1)
    (hAffComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (h57 : T_5_7_calibrated_affine_equivalence_v1) :
    T_h_4c2d_rooted_real_structure_existence_lift_v1_projective_v1 :=
  ⟨hFlatConj.2.2.2,
    ⟨hFlatConj.1, hFlatConj.2.1, hGenLift.1, hGenLift.2⟩,
    ⟨h4el_block3a_transport hGenLift hEqv hAffComp h57,
      h4el_block3b_moving_comp hEqv h57,
      h4el_block3c_families hGenLift hEqv h57⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
