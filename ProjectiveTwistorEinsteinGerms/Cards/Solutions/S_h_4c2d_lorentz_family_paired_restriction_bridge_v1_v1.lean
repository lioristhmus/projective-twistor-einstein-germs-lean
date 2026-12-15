module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_paired_restriction_bridge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_exact_chosen_operator_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_canonical_affine_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_conj_op_and_root_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Proof of S3 Helper S3.2b2 (`S_h_4c2d_lorentz_family_paired_restriction_bridge_v1_v1`)
Proves `T_h_4c2d_lorentz_family_paired_restriction_bridge_v1` from `T_h_4c2c_exact_chosen_operator_restriction_v1`,
`T_h_4c2c_fixed_mark_canonical_affine_composition_v1`, `T_h_4c2d_conj_op_and_root_atlas_v1`, and
`T_5_7_calibrated_affine_equivalence_v1`. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Section 1: Conjugation, Atlas, and Fixed-Mark Rigidity Helpers -/

private abbrev s32b2_57_toRay (h57 : T_5_7_calibrated_affine_equivalence_v1) := h57.1.2.1
private abbrev s32b2_57_equivFix (h57 : T_5_7_calibrated_affine_equivalence_v1) := h57.1.2.2.1
private abbrev s32b2_57_conjTupleInvol (h57 : T_5_7_calibrated_affine_equivalence_v1) := h57.2.2.1
private abbrev s32b2_57_conjComp (h57 : T_5_7_calibrated_affine_equivalence_v1) := h57.2.2.2.2.2.2.1

private lemma s32b2_conjVec_invol {m : ℕ} (v : Fin m → ℂ) : conjVec (conjVec v) = v := by
  funext l; exact star_star (v l)

private lemma s32b2_conjAtlasPt_invol {ι : Type} (p : ι × P9Pt) : conjAtlasPt (conjAtlasPt p) = p :=
  Prod.ext rfl (s32b2_conjVec_invol p.2)

private lemma s32b2_conjVec_cont : Continuous (conjVec (N := 5)) :=
  continuous_pi fun l => Complex.continuous_conj.comp (continuous_apply l)

private lemma s32b2_conjVec_norm (v : P9Pt) : ‖conjVec v‖ = ‖v‖ := by
  simp only [Pi.norm_def, conjVec, nnnorm_star]

private lemma s32b2_sigma_invol (x : MPt) : LorentzWavePair.sigma (LorentzWavePair.sigma x) = x := by
  funext l; simp [LorentzWavePair.sigma]

private lemma s32b2_calObj {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma s32b2_atlasSame_refl {ι : Type} {m : ℕ} {U : ι → Set (Fin m → ℂ)}
    {O : ι → ι → Set (Fin m → ℂ)} {φ : ι → ι → (Fin m → ℂ) → (Fin m → ℂ)}
    (hA : IsHoloAtlas m U O φ) {p : ι × (Fin m → ℂ)} (hp : p.2 ∈ U p.1) : AtlasSame O φ p p :=
  ⟨(hA.2.2.1 p.1).1.symm ▸ hp, (hA.2.2.1 p.1).2 p.2 hp⟩

private lemma s32b2_atlasSame_symm {ι : Type} {m : ℕ} {U : ι → Set (Fin m → ℂ)}
    {O : ι → ι → Set (Fin m → ℂ)} {φ : ι → ι → (Fin m → ℂ) → (Fin m → ℂ)}
    (hA : IsHoloAtlas m U O φ) {p q : ι × (Fin m → ℂ)} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma s32b2_atlasSame_trans {ι : Type} {m : ℕ} {U : ι → Set (Fin m → ℂ)}
    {O : ι → ι → Set (Fin m → ℂ)} {φ : ι → ι → (Fin m → ℂ) → (Fin m → ℂ)}
    (hA : IsHoloAtlas m U O φ) {p q r : ι × (Fin m → ℂ)}
    (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (h1.2.symm ▸ h2.1)
  exact ⟨h.1, h.2.symm.trans (h1.2.symm ▸ h2.2)⟩

private lemma s32b2_atlasSame_chart {ι : Type} {m : ℕ} {O : ι → ι → Set (Fin m → ℂ)}
    {φ : ι → ι → (Fin m → ℂ) → (Fin m → ℂ)} {p : ι × (Fin m → ℂ)} {i : ι} (h : AtlasInChart O p i) :
    AtlasSame O φ p (i, atlasCoord φ p i) := ⟨h, rfl⟩

private lemma s32b2_atlasSame_conj_iff {ι : Type} (C : CalibratedAffineTuple ι) (p q : ι × P9Pt) :
    AtlasSame (conjCalibratedAffineTuple C).O (conjCalibratedAffineTuple C).phi p q ↔
      AtlasSame C.O C.phi (conjAtlasPt p) (conjAtlasPt q) := by
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;>
    simpa [conjCalibratedAffineTuple, conjAtlasPt, s32b2_conjVec_invol] using congrArg conjVec h2

private lemma s32b2_atlasNbhd_inter {ι : Type} {m : ℕ} {U : ι → Set (Fin m → ℂ)}
    {O : ι → ι → Set (Fin m → ℂ)} {φ : ι → ι → (Fin m → ℂ) → (Fin m → ℂ)}
    {S : Set (ι × (Fin m → ℂ))} {V1 V2 : ι → Set (Fin m → ℂ)}
    (hA : IsHoloAtlas m U O φ) (h1 : IsAtlasNbhd U O φ V1 S) (h2 : IsAtlasNbhd U O φ V2 S) :
    IsAtlasNbhd U O φ (fun i => {y ∈ V1 i | AtlasIn O φ V2 (i, y)}) S := by
  refine ⟨fun i => ⟨isOpen_iff_mem_nhds.mpr fun y ⟨hy1, ⟨⟨j, w⟩, hSame, hw2⟩⟩ => ?_, fun _ hy => (h1.1 i).2 hy.1⟩, fun p hp => ?_⟩
  · have hCont := (hA.2.2.2.1 i j y hSame.1).continuousWithinAt.continuousAt ((hA.2.1 i j).1.mem_nhds hSame.1)
    filter_upwards [(h1.1 i).1.mem_nhds hy1, (hA.2.1 i j).1.mem_nhds hSame.1,
      hCont.eventually ((h2.1 j).1.mem_nhds (hSame.2.symm ▸ hw2))] with z hz1 hzO hzw
    exact ⟨hz1, ⟨(j, φ i j z), ⟨hzO, rfl⟩, hzw⟩⟩
  · obtain ⟨q1, hq1, hq1V⟩ := h1.2 p hp; obtain ⟨q2, hq2, hq2V⟩ := h2.2 p hp
    exact ⟨q1, hq1, hq1V, ⟨q2, s32b2_atlasSame_trans hA (s32b2_atlasSame_symm hA hq1) hq2, hq2V⟩⟩

private lemma s32b2_id_comp {Lam : ℂ} {ι : Type} {C : CalibratedAffineTuple ι}
    (hC : IsCalibratedAffineObject Lam C) : IsCalibratedAffineComparison C C (idCalibratedAffineHom C) := by
  have hA := hC.1.1; have hCon := hC.1.2.1; have hTor := hC.2.2.2.1; have hLift := hC.2.2.2.2.1
  obtain ⟨W1, hW1n, hW1hol⟩ := hC.1.2.2.1
  have hNbhd : IsAtlasNbhd C.U C.O C.phi C.U {p | ∃ ab1 ab2 z, p = C.Q 0 ab1 ab2 z} :=
    ⟨fun i => ⟨hA.1 i, Set.Subset.rfl⟩, fun p ⟨ab1, ab2, z, hp⟩ => by
      subst hp
      obtain ⟨j, hj⟩ := hW1hol ab1 ab2 (0, z) ⟨mem_of_mem_nhds hW1n, trivial⟩
      exact ⟨(j, atlasCoord C.phi (C.Q 0 ab1 ab2 z) j), ⟨hj.1.self_of_nhds, rfl⟩,
        (hA.2.1 j _).2 (hA.2.2.2.2.1 _ j hj.1.self_of_nhds)⟩⟩
  have hMap : IsAtlasMapOn C.O C.phi C.O C.phi C.U id :=
    ⟨fun _ _ _ _ h => h, fun p hp => ⟨p.1, Filter.eventually_of_mem ((hA.1 p.1).mem_nhds hp) fun y hy =>
        by simpa [AtlasInChart, (hA.2.2.1 p.1).1] using hy,
      differentiableAt_id.congr_of_eventuallyEq (Filter.eventually_of_mem ((hA.1 p.1).mem_nhds hp) fun y hy =>
        (hA.2.2.1 p.1).2 y hy)⟩⟩
  have hMapsIff : ∀ p q, AtlasMapsTo C.O C.phi C.O C.phi C.U id p q → AtlasMapsTo C.O C.phi C.O C.phi C.U id q p :=
    fun _ _ ⟨p0, h1, h2, h3⟩ => ⟨p0, s32b2_atlasSame_symm hA h3, h2, s32b2_atlasSame_symm hA h1⟩
  have hDomEq : ∀ i j, {y | y ∈ C.U i ∧ AtlasInChart C.O (i, y) j} = C.O i j := fun i j => by
    ext y; exact ⟨fun h => h.2, fun h => ⟨(hA.2.1 i j).2 h, h⟩⟩
  refine ⟨analyticAt_id, rfl, hasFDerivAt_id 0, hNbhd, hNbhd, hMap, hMap, hMapsIff, fun p q => hMapsIff q p,
    fun i j => by dsimp only [idCalibratedAffineHom, id_eq]; rw [hDomEq]; exact ⟨hCon.1.1 i j, hTor.1 i j⟩,
    fun i y j hyU hyO => by
      dsimp only [idCalibratedAffineHom, id_eq]
      exact ⟨fun h0 => by
          have h1 := hCon.1.2.2 i j i y hyO (hA.2.2.2.2.1 i j hyO)
          rw [h0, mul_zero, hCon.1.2.1 i y hyU] at h1; exact one_ne_zero h1.symm,
        fun w => hCon.2.2.2.2 i j y hyO w⟩,
    fun i i2 j j2 y y2 _ _ hSame hj hj2 => by
      dsimp only [idCalibratedAffineHom, id_eq, atlasCoord]
      have hy2eq : y2 = C.phi i i2 y := hSame.2.symm
      have hO1 : y ∈ C.O i j2 := (hA.2.2.2.2.2.2.1 i i2 j2 y hSame.1 (hy2eq ▸ hj2)).1
      have hO2 : C.phi i j y ∈ C.O j j2 := (hA.2.2.2.2.2.2.1 j i j2 (C.phi i j y) (hA.2.2.2.2.1 i j hj)
        (by rw [hA.2.2.2.2.2.1 i j y hj]; exact hO1)).1
      have hc1 := hCon.1.2.2 i i2 j2 y hSame.1 (hy2eq ▸ hj2)
      have hc2 := hCon.1.2.2 i j j2 y hj hO2
      have ha1 := hTor.2.2 i i2 j2 y hSame.1 (hy2eq ▸ hj2)
      have ha2 := hTor.2.2 i j j2 y hj hO2
      rw [← hy2eq] at hc1 ha1
      exact ⟨hc1.trans hc2.symm, by rw [add_comm, ← ha1, ha2, add_comm]⟩,
    by filter_upwards [hW1n, hLift] with x hxW hxL
       refine ⟨fun a z => (a, z), fun b z => (b, z), fun ab1 ab2 z => ⟨?_, fun i j hi _ hj _ => ?_⟩⟩
       · obtain ⟨k, hk⟩ := hW1hol ab1 ab2 (x, z) ⟨hxW, trivial⟩
         exact ⟨(k, atlasCoord C.phi (C.Q x ab1 ab2 z) k), ⟨hk.1.self_of_nhds, rfl⟩,
           (hA.2.1 k _).2 (hA.2.2.2.2.1 _ k hk.1.self_of_nhds), s32b2_atlasSame_symm hA ⟨hk.1.self_of_nhds, rfl⟩⟩
       · have hj' : AtlasInChart C.O (C.Q x ab1 ab2 z) j :=
           (s32b2_atlasSame_trans hA (s32b2_atlasSame_chart hi) (s32b2_atlasSame_chart hj)).1
         exact hxL.2.2.2.1 ab1 ab2 z i j hi hj'⟩

private lemma s32b2_germEq_refl {Lam : ℂ} {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    (hC2 : IsCalibratedAffineObject Lam C2) {h : CalibratedAffineHom ι κ} (hh : IsCalibratedAffineComparison C1 C2 h) :
    CalibratedAffineComparisonGermEq C1 C2 h h := by
  refine ⟨Filter.EventuallyEq.rfl, h.Vsrc, hh.2.2.2.1, fun _ hp => ⟨hp, hp⟩, fun _ _ _ => Iff.rfl,
    fun i i2 j y y2 hy1 hy2 _ hSame hIn1 hIn2 => ?_⟩
  have hEq := hh.2.2.2.2.2.2.2.2.2.2.2.1 i i2 j j y y2 hy1 hy2 hSame hIn1 hIn2
  have hy'U : atlasCoord C2.phi (h.f (i, y)) j ∈ C2.U j := (hC2.1.1.2.1 j _).2 (hC2.1.1.2.2.2.2.1 _ j hIn1)
  dsimp only at hEq
  rw [hC2.1.2.1.1.2.1 j _ hy'U, hC2.2.2.2.1.2.1 j _ hy'U, one_mul, inv_one, one_mul, add_zero] at hEq; exact hEq

private lemma s32b2_germEq_symm {Lam : ℂ} {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    (hC1 : IsCalibratedAffineObject Lam C1) {h1 h2 : CalibratedAffineHom ι κ}
    (heq : CalibratedAffineComparisonGermEq C1 C2 h1 h2) : CalibratedAffineComparisonGermEq C1 C2 h2 h1 := by
  have hA1 := hC1.1.1; have hCon1 := hC1.1.2.1; have hTor1 := hC1.2.2.2.1
  obtain ⟨hb, W, hW, hWin, hWmap, hWus⟩ := heq
  refine ⟨hb.symm, W, hW, fun p hp => (hWin p hp).symm, fun p q hp => (hWmap p q hp).symm,
    fun i i2 j y y2 hy2 hy1 hWp hSame hIn2 hIn1 => ?_⟩
  have hSame' := s32b2_atlasSame_symm hA1 hSame
  have hWp' : AtlasIn C1.O C1.phi W (i2, y2) := let ⟨q, hq, hqW⟩ := hWp; ⟨q, s32b2_atlasSame_trans hA1 hSame' hq, hqW⟩
  obtain ⟨hu, hs⟩ := hWus i2 i j y2 y hy1 hy2 hWp' hSame' hIn1 hIn2
  have hc_inv : C1.c i2 i y2 * C1.c i i2 y = 1 := by
    have h1 := hCon1.1.2.2 i i2 i y hSame.1 (hSame.2.symm ▸ hSame'.1)
    rwa [hSame.2, hCon1.1.2.1 i y ((hA1.2.1 i i2).2 hSame.1)] at h1
  have ha_inv : C1.a i2 i y2 + (C1.c i2 i y2)⁻¹ * C1.a i i2 y = 0 := by
    have h1 := hTor1.2.2 i i2 i y hSame.1 (hSame.2.symm ▸ hSame'.1)
    rw [hSame.2, hTor1.2.1 i y ((hA1.2.1 i i2).2 hSame.1)] at h1; exact h1.symm
  have hc21 : C1.c i2 i y2 = (C1.c i i2 y)⁻¹ := eq_inv_of_mul_eq_one_left hc_inv
  have ha' : C1.a i2 i y2 = -(C1.c i i2 y * C1.a i i2 y) := by have := eq_neg_of_add_eq_zero_left ha_inv; rwa [hc21, inv_inv] at this
  refine ⟨by calc h1.unit i2 j y2 * C1.c i i2 y = h2.unit i j y * (C1.c i2 i y2 * C1.c i i2 y) := by rw [← hu]; ring
      _ = h2.unit i j y := by rw [hc_inv, mul_one], ?_⟩
  have h1' : (h1.unit i2 j y2)⁻¹ = (h2.unit i j y)⁻¹ * C1.c i i2 y := by rw [← hu, mul_inv, hc21, inv_inv]
  calc (h1.unit i2 j y2)⁻¹ * C1.a i i2 y + h1.shift i2 j y2
      = (h2.unit i j y)⁻¹ * (C1.c i i2 y * C1.a i i2 y + C1.a i2 i y2) + h2.shift i j y := by rw [h1', ← hs]; ring
    _ = h2.shift i j y := by rw [ha']; ring

private lemma s32b2_germEq_trans {Lam : ℂ} {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    (hC1 : IsCalibratedAffineObject Lam C1) {h1 h2 h3 : CalibratedAffineHom ι κ}
    (heq12 : CalibratedAffineComparisonGermEq C1 C2 h1 h2) (heq23 : CalibratedAffineComparisonGermEq C1 C2 h2 h3) :
    CalibratedAffineComparisonGermEq C1 C2 h1 h3 := by
  have hA1 := hC1.1.1; have hCon1 := hC1.1.2.1; have hTor1 := hC1.2.2.2.1
  obtain ⟨hb12, W1, hW1, hW1in, hW1map, hW1us⟩ := heq12; obtain ⟨hb23, W2, hW2, hW2in, hW2map, hW2us⟩ := heq23
  let W := fun i => {y ∈ W1 i | AtlasIn C1.O C1.phi W2 (i, y)}
  have hW_to1 : ∀ p, AtlasIn C1.O C1.phi W p → AtlasIn C1.O C1.phi W1 p := fun _ ⟨q, hq, hqW⟩ => ⟨q, hq, hqW.1⟩
  have hW_to2 : ∀ p, AtlasIn C1.O C1.phi W p → AtlasIn C1.O C1.phi W2 p := fun _ ⟨q, hq, hqW⟩ =>
    let ⟨r, hr, hr2⟩ := hqW.2; ⟨r, s32b2_atlasSame_trans hA1 hq hr, hr2⟩
  refine ⟨hb12.trans hb23, W, s32b2_atlasNbhd_inter hA1 hW1 hW2,
    fun p hp => ⟨(hW1in p (hW_to1 p hp)).1, (hW2in p (hW_to2 p hp)).2⟩,
    fun p q hp => (hW1map p q (hW_to1 p hp)).trans (hW2map p q (hW_to2 p hp)),
    fun i i2 j y y2 hy1 hy3 hWp hSame hIn1 hIn3 => ?_⟩
  obtain ⟨⟨i1, y1⟩, hSame01, hy2, hImg⟩ := (hW1map (i, y) (j, atlasCoord C2.phi (h1.f (i, y)) j) (hW_to1 _ hWp)).mp
    ⟨(i, y), s32b2_atlasSame_refl hA1 ((hA1.2.1 i i2).2 hSame.1), hy1, ⟨hIn1, rfl⟩⟩
  have hSame12 := s32b2_atlasSame_trans hA1 (s32b2_atlasSame_symm hA1 hSame01) hSame
  have hWp2 : AtlasIn C1.O C1.phi W2 (i1, y1) :=
    let ⟨q, hq, hqW⟩ := hW_to2 _ hWp; ⟨q, s32b2_atlasSame_trans hA1 (s32b2_atlasSame_symm hA1 hSame01) hq, hqW⟩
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

private lemma s32b2_fixed_mark_rigidity (h57 : T_5_7_calibrated_affine_equivalence_v1)
    {Lam : ℂ} {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    (hC1 : IsCalibratedAffineObject Lam C1) (hC2 : IsCalibratedAffineObject Lam C2)
    {h1 h2 : CalibratedAffineHom ι κ}
    (hh1 : IsCalibratedAffineComparison C1 C2 h1) (hh2 : IsCalibratedAffineComparison C1 C2 h2)
    (hBase : h1.base =ᶠ[𝓝 (0 : MPt)] h2.base) : CalibratedAffineComparisonGermEq C1 C2 h1 h2 := by
  obtain ⟨g1, ι', fι', S1, _, _, _, _, _, hRec1, _, _, _, hS1, hRS1, _⟩ := s32b2_57_toRay h57 Lam ι C1 hC1
  obtain ⟨g2, κ', fκ', S2, _, _, _, _, _, hRec2, _, _, _, hS2, hRS2, _⟩ := s32b2_57_toRay h57 Lam κ C2 hC2
  obtain ⟨_, eMetCal, _, _, heMetCal, _⟩ :=
    (s32b2_57_equivFix h57 Lam ι κ ι' κ' fι' fκ' C1 C2 S1 S2 g1 g2 hC1 hC2 hRec1 hRec2 hS1 hS2 hRS1 hRS2).2.2
  let a1 : {h : CalibratedAffineHom ι κ // IsCalibratedAffineComparison C1 C2 h} := ⟨h1, hh1⟩
  let a2 : {h : CalibratedAffineHom ι κ // IsCalibratedAffineComparison C1 C2 h} := ⟨h2, hh2⟩
  have hQeq : (Quot.mk (fun x y : {h : CalibratedAffineHom ι κ // IsCalibratedAffineComparison C1 C2 h} =>
      CalibratedAffineComparisonGermEq C1 C2 x.1 y.1) a1) = Quot.mk _ a2 :=
    Quot.inductionOn (eMetCal.symm (Quot.mk _ a1))
      (fun F hF => hF.symm.trans ((heMetCal a2 F).mpr (((heMetCal a1 F).mp hF).trans hBase)))
      (eMetCal.apply_symm_apply (Quot.mk _ a1))
  let sRel : Setoid {h : CalibratedAffineHom ι κ // IsCalibratedAffineComparison C1 C2 h} :=
    ⟨fun x y => CalibratedAffineComparisonGermEq C1 C2 x.1 y.1,
      ⟨fun x => s32b2_germEq_refl hC2 x.2, fun {_ _} h => s32b2_germEq_symm hC1 h,
       fun {_ _ _} h12 h23 => s32b2_germEq_trans hC1 h12 h23⟩⟩
  exact Quotient.exact (s := sRel) hQeq

private lemma s32b2_conj_hasFDerivAt {f : P9Pt → P9Pt} {z : P9Pt} (hf : DifferentiableAt ℂ f (conjVec z)) :
    HasFDerivAt (fun x => conjVec (f (conjVec x)))
      (ContinuousLinearMap.mk
        { toFun := fun u => conjVec (fderiv ℂ f (conjVec z) (conjVec u)),
          map_add' := fun a b => by
            have hadd : conjVec (a + b) = conjVec a + conjVec b := by funext l; simp [conjVec]
            rw [hadd, map_add]; funext l; simp [conjVec],
          map_smul' := fun (r : ℂ) a => by
            have hsm : conjVec (r • a) = star r • conjVec a := by funext l; simp [conjVec]
            rw [hsm, map_smul]; funext l; simp [conjVec] }
        (s32b2_conjVec_cont.comp ((fderiv ℂ f (conjVec z)).continuous.comp s32b2_conjVec_cont))) z := by
  have hLim := hasFDerivAt_iff_isLittleO_nhds_zero.mp hf.hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hadd : ∀ a b : P9Pt, conjVec (a + b) = conjVec a + conjVec b := fun a b => by funext l; simp [conjVec]
  have hSub : ∀ h : P9Pt, conjVec (f (conjVec (z + h))) - conjVec (f (conjVec z)) -
      conjVec (fderiv ℂ f (conjVec z) (conjVec h)) =
      conjVec (f (conjVec z + conjVec h) - f (conjVec z) - fderiv ℂ f (conjVec z) (conjVec h)) :=
    fun h => by rw [hadd]; funext l; simp [conjVec]
  rw [Asymptotics.isLittleO_iff] at hLim ⊢
  intro ε hε
  have h0 : conjVec (0 : P9Pt) = 0 := by funext l; simp [conjVec]
  filter_upwards [(s32b2_conjVec_cont.continuousAt (x := (0 : P9Pt))).eventually
    (by simpa [h0] using hLim hε)] with h hh
  change ‖conjVec (f (conjVec (z + h))) - conjVec (f (conjVec z)) -
    conjVec (fderiv ℂ f (conjVec z) (conjVec h))‖ ≤ ε * ‖h‖
  rw [hSub h, s32b2_conjVec_norm, ← s32b2_conjVec_norm h]; exact hh

private lemma s32b2_phaseToContact_conj (q : F1PhasePt) :
    f1PhaseToContact (conjVec q.1, conjVec q.2) = conjVec (f1PhaseToContact q) := by
  funext a; fin_cases a <;> simp [f1PhaseToContact, conjVec, star_div₀]

private lemma s32b2_contactToPhase_conj (y : P9Pt) (t : ℂ) :
    let q := f1ContactToPhase y t
    (conjVec q.1, conjVec q.2) = f1ContactToPhase (conjVec y) (star t) :=
  Prod.ext (funext fun a => by fin_cases a <;> simp [f1ContactToPhase, conjVec])
    (funext fun a => by fin_cases a <;> simp [f1ContactToPhase, conjVec])

private lemma s32b2_contactToPhase_phaseToContact {q : F1PhasePt} (hq : q.2 0 ≠ 0) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q :=
  Prod.ext (funext fun a => by fin_cases a <;> rfl)
    (funext fun a => by fin_cases a <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private lemma s32b2_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext a; fin_cases a <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma s32b2_compAff_f {ι₁ ι₂ ι₃ : Type} {C2 : CalibratedAffineTuple ι₂}
    {h12 : CalibratedAffineHom ι₁ ι₂} {h23 : CalibratedAffineHom ι₂ ι₃} {p : ι₁ × P9Pt}
    (hEx : ∃ j : ι₂, AtlasInChart C2.O (h12.f p) j ∧ atlasCoord C2.phi (h12.f p) j ∈ h23.Vsrc j) :
    (h4CompAffHom C2 h12 h23).f p = h23.f (hEx.choose, atlasCoord C2.phi (h12.f p) hEx.choose) := by
  dsimp only [h4CompAffHom]; split_ifs; rfl

/-! ### Section 2: One-Sided Paired Restricted Hom Properties -/

/-- One-sided fiberwise properties of `J_aff` on `U` and `J_rev.Vtgt` on `U`, used symmetrically
on both `(O, Obar_src)` and `(Obar_src, O)` in Part (B). -/
private lemma s32b2_one_side_Vsrc_f
    (hAffComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hConjOp : T_h_4c2d_conj_op_and_root_atlas_v1)
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    {Lam Lam_bar : ℂ} (hLam : star Lam_bar = Lam) {ι : Type} {n : ℕ}
    {O Obar_src : IndependentOperatorTuple ι}
    {ref refBar : Fin n → ι} {chartSwapBar : Fin n → Fin n}
    {U U_bar : Fin n → Set P9Pt}
    (Q : H4C2cChosenRefinement Lam O ref U)
    (Q_bar : H4C2cChosenRefinement Lam_bar Obar_src refBar U_bar)
    {J_orig J_orig_bar : CalibratedAffineHom ι ι}
    {Φ : Fin n → P9Pt → P9Pt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hObar_src : IsIndependentOperatorObjectV2 Lam_bar Obar_src)
    (_hU : ∀ a, U a ⊆ O.UY (ref a)) (hUbar : ∀ b, U_bar b ⊆ Obar_src.UY (refBar b))
    (hJ_orig : IsCalibratedAffineComparison (opToCalibratedAffine O)
      (conjCalibratedAffineTuple (opToCalibratedAffine Obar_src)) J_orig)
    (hJ_orig_bar : IsCalibratedAffineComparison (opToCalibratedAffine Obar_src)
      (conjCalibratedAffineTuple (opToCalibratedAffine O)) J_orig_bar)
    (hPhi : ∀ j : Fin n, ∀ y ∈ U j,
      conjVec (Φ j y) ∈ U_bar (chartSwapBar j) ∧
      AtlasMapsTo O.OY O.phiY (conjOpTuple Obar_src).OY (conjOpTuple Obar_src).phiY
        J_orig.Vsrc J_orig.f (ref j, y) (refBar (chartSwapBar j), Φ j y) ∧
      AtlasMapsTo O.OY O.phiY (conjOpTuple Obar_src).OY (conjOpTuple Obar_src).phiY
        (conjCalibratedAffineHom J_orig_bar).Vtgt (conjCalibratedAffineHom J_orig_bar).fInv
        (ref j, y) (refBar (chartSwapBar j), Φ j y)) :
    let R := Q.object; let R_bar := Q_bar.object; let Rbar := conjOpTuple R_bar
    let J_aff : CalibratedAffineHom (Fin n) (Fin n) :=
      h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine Obar_src))
        (h4CompAffHom (opToCalibratedAffine O) Q.fromHom J_orig)
        (conjCalibratedAffineHom Q_bar.toHom)
    let J_aff_bar : CalibratedAffineHom (Fin n) (Fin n) :=
      h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O))
        (h4CompAffHom (opToCalibratedAffine Obar_src) Q_bar.fromHom J_orig_bar)
        (conjCalibratedAffineHom Q.toHom)
    let J_rev : CalibratedAffineHom (Fin n) (Fin n) := conjCalibratedAffineHom J_aff_bar
    IsIndependentOperatorObjectV2 Lam Rbar ∧
    IsCalibratedAffineComparison (opToCalibratedAffine R) (opToCalibratedAffine Rbar) J_aff ∧
    IsCalibratedAffineComparison (opToCalibratedAffine Rbar) (opToCalibratedAffine R) J_rev ∧
    J_aff.base = J_orig.base ∧
    (∀ j : Fin n, ∀ y ∈ U j,
      y ∈ J_aff.Vsrc j ∧ y ∈ J_rev.Vtgt j ∧
      AtlasSame Rbar.OY Rbar.phiY (J_aff.f (j, y)) (chartSwapBar j, Φ j y)) := by
  intro R R_bar Rbar J_aff J_aff_bar J_rev
  have hLam' : star Lam = Lam_bar := by rw [← hLam, star_star]
  have hObar_conj : IsIndependentOperatorObjectV2 Lam (conjOpTuple Obar_src) := by
    have h := hConjOp.1 hObar_src; rwa [hLam] at h
  have hO_conj : IsIndependentOperatorObjectV2 Lam_bar (conjOpTuple O) := by
    have h := hConjOp.1 hO; rwa [hLam'] at h
  have hR : IsIndependentOperatorObjectV2 Lam R := Q.independent
  have hR_bar : IsIndependentOperatorObjectV2 Lam_bar R_bar := Q_bar.independent
  have hRbar : IsIndependentOperatorObjectV2 Lam Rbar := by
    have h := hConjOp.1 hR_bar; rwa [hLam] at h
  have hR_conj : IsIndependentOperatorObjectV2 Lam_bar (conjOpTuple R) := by
    have h := hConjOp.1 hR; rwa [hLam'] at h
  have hA0 := (s32b2_calObj hO).1.1; have hA0bar := (s32b2_calObj hObar_src).1.1
  have hA0bar_c := (s32b2_calObj hObar_conj).1.1
  have hARbar := (s32b2_calObj hRbar).1.1
  have hToB : IsCalibratedAffineComparison (opToCalibratedAffine (conjOpTuple Obar_src))
      (opToCalibratedAffine Rbar) (conjCalibratedAffineHom Q_bar.toHom) :=
    s32b2_57_conjComp h57 _ _ _ _ _ Q_bar.forward
  have hJ_aff_comp : IsCalibratedAffineComparison (opToCalibratedAffine R) (opToCalibratedAffine Rbar) J_aff :=
    hAffComp Lam _ _ _ _ _ _ _ _ (s32b2_calObj hR) (s32b2_calObj hObar_conj) (s32b2_calObj hRbar)
      (hAffComp Lam _ _ _ _ _ _ _ _ (s32b2_calObj hR) (s32b2_calObj hO) (s32b2_calObj hObar_conj) Q.backward hJ_orig) hToB
  have hJ_aff_bar_comp : IsCalibratedAffineComparison (opToCalibratedAffine R_bar)
      (opToCalibratedAffine (conjOpTuple R)) J_aff_bar :=
    hAffComp Lam_bar _ _ _ _ _ _ _ _ (s32b2_calObj hR_bar) (s32b2_calObj hO_conj) (s32b2_calObj hR_conj)
      (hAffComp Lam_bar _ _ _ _ _ _ _ _ (s32b2_calObj hR_bar) (s32b2_calObj hObar_src) (s32b2_calObj hO_conj)
        Q_bar.backward hJ_orig_bar)
      (s32b2_57_conjComp h57 _ _ _ _ _ Q.forward)
  have hJ_rev_comp : IsCalibratedAffineComparison (opToCalibratedAffine Rbar) (opToCalibratedAffine R) J_rev :=
    s32b2_57_conjTupleInvol h57 _ (opToCalibratedAffine R) ▸ s32b2_57_conjComp h57 _ _ _ _ _ hJ_aff_bar_comp
  have hBase_conjId : ∀ {α₁ α₂ : Type} (h : CalibratedAffineHom α₁ α₂), h.base = id → (conjCalibratedAffineHom h).base = id :=
    fun h hb => by funext x; simp [conjCalibratedAffineHom, conjBaseMap, hb, s32b2_sigma_invol]
  have hJ_aff_base : J_aff.base = J_orig.base := by
    funext x; simp [J_aff, h4CompAffHom, Q.fromBase, hBase_conjId Q_bar.toHom Q_bar.toBase]
  have hSelfBar : ∀ b w, w ∈ Obar_src.UY b → w ∈ Obar_src.OY b b ∧ Obar_src.phiY b b w = w := fun b w hw =>
    ⟨by change w ∈ (opToCalibratedAffine Obar_src).O b b; rwa [(hA0bar.2.2.1 b).1], (hA0bar.2.2.1 b).2 w hw⟩
  refine ⟨hRbar, hJ_aff_comp, hJ_rev_comp, hJ_aff_base, fun j y hy => ?_⟩
  obtain ⟨hΦ_in, ⟨p1, hSp1, hVp1, hTp1⟩, ⟨q1, hSq1, hVq1, hTq1⟩⟩ := hPhi j y hy
  -- 1. `y ∈ J_aff.Vsrc j` and `AtlasSame Rbar.OY Rbar.phiY (J_aff.f (j, y)) (chartSwapBar j, Φ j y)`
  have hMem1 : y ∈ (h4CompAffHom (opToCalibratedAffine O) Q.fromHom J_orig).Vsrc j :=
    ⟨by rwa [Q.fromSrc], p1.1, by simpa [AtlasInChart, Q.fromMap, opToCalibratedAffine] using hSp1.1,
     by simpa [atlasCoord, Q.fromMap, opToCalibratedAffine, hSp1.2] using hVp1⟩
  have hEx1 : ∃ k, AtlasInChart (opToCalibratedAffine O).O (Q.fromHom.f (j, y)) k ∧
      atlasCoord (opToCalibratedAffine O).phi (Q.fromHom.f (j, y)) k ∈ J_orig.Vsrc k := hMem1.2
  have hF1_same : AtlasSame (conjOpTuple Obar_src).OY (conjOpTuple Obar_src).phiY
      ((h4CompAffHom (opToCalibratedAffine O) Q.fromHom J_orig).f (j, y)) (refBar (chartSwapBar j), Φ j y) := by
    have hF1 : (h4CompAffHom (opToCalibratedAffine O) Q.fromHom J_orig).f (j, y) =
        J_orig.f (hEx1.choose, atlasCoord O.phiY (ref j, y) hEx1.choose) := by
      rw [s32b2_compAff_f hEx1]; simp only [Q.fromMap]; rfl
    rw [hF1]
    have hS1 : AtlasSame O.OY O.phiY (hEx1.choose, atlasCoord O.phiY (ref j, y) hEx1.choose) p1 :=
      s32b2_atlasSame_trans hA0 (s32b2_atlasSame_symm hA0 (s32b2_atlasSame_chart
        (by simpa [AtlasInChart, Q.fromMap] using hEx1.choose_spec.1))) hSp1
    exact s32b2_atlasSame_trans hA0bar_c (hJ_orig.2.2.2.2.2.1.1 _ p1
      (by simpa [Q.fromMap, opToCalibratedAffine] using hEx1.choose_spec.2) hVp1 hS1) hTp1
  have hToSrc_Φ : Φ j y ∈ (conjCalibratedAffineHom Q_bar.toHom).Vsrc (refBar (chartSwapBar j)) := by
    change conjVec (Φ j y) ∈ Q_bar.toHom.Vsrc (refBar (chartSwapBar j))
    rw [Q_bar.toSrc]
    exact ⟨hUbar _ hΦ_in, chartSwapBar j, (hSelfBar _ _ (hUbar _ hΦ_in)).1,
      by rwa [(hSelfBar _ _ (hUbar _ hΦ_in)).2]⟩
  have hMem2 : y ∈ J_aff.Vsrc j :=
    ⟨hMem1, refBar (chartSwapBar j), hF1_same.1, by
      change (conjOpTuple Obar_src).phiY _ (refBar (chartSwapBar j)) _ ∈ _
      rw [hF1_same.2]; exact hToSrc_Φ⟩
  have hEx2 : ∃ k, AtlasInChart (conjCalibratedAffineTuple (opToCalibratedAffine Obar_src)).O
        ((h4CompAffHom (opToCalibratedAffine O) Q.fromHom J_orig).f (j, y)) k ∧
      atlasCoord (conjCalibratedAffineTuple (opToCalibratedAffine Obar_src)).phi
        ((h4CompAffHom (opToCalibratedAffine O) Q.fromHom J_orig).f (j, y)) k ∈
        (conjCalibratedAffineHom Q_bar.toHom).Vsrc k := hMem2.2
  have hF2_same : AtlasSame Rbar.OY Rbar.phiY (J_aff.f (j, y)) (chartSwapBar j, Φ j y) := by
    have hF2 : J_aff.f (j, y) = (conjCalibratedAffineHom Q_bar.toHom).f
        (hEx2.choose, atlasCoord (conjOpTuple Obar_src).phiY
          ((h4CompAffHom (opToCalibratedAffine O) Q.fromHom J_orig).f (j, y)) hEx2.choose) :=
      s32b2_compAff_f hEx2
    rw [hF2]
    have hΦ_U : Φ j y ∈ Rbar.UY (chartSwapBar j) := by
      show conjVec (Φ j y) ∈ R_bar.UY (chartSwapBar j); rw [Q_bar.chart]; exact hΦ_in
    obtain ⟨r2, hr2S, hr2V, hr2I⟩ := hToB.2.2.2.2.2.2.2.2.1 (refBar (chartSwapBar j), Φ j y) (chartSwapBar j, Φ j y)
      ⟨(chartSwapBar j, Φ j y), s32b2_atlasSame_refl hARbar hΦ_U,
       by simpa [conjCalibratedAffineHom, conjAtlasSets, Q_bar.toTgt] using hΦ_in,
       by simpa [conjCalibratedAffineHom, Q_bar.toInv, conjAtlasPt, s32b2_conjVec_invol] using
         s32b2_atlasSame_refl hA0bar_c (p := (refBar (chartSwapBar j), Φ j y))
           (show Φ j y ∈ (opToCalibratedAffine (conjOpTuple Obar_src)).U (refBar (chartSwapBar j)) from hUbar _ hΦ_in)⟩
    have hS2 := s32b2_atlasSame_trans hA0bar_c (s32b2_atlasSame_symm hA0bar_c (s32b2_atlasSame_chart hEx2.choose_spec.1))
      (s32b2_atlasSame_trans hA0bar_c hF1_same hr2S)
    exact s32b2_atlasSame_trans hARbar (hToB.2.2.2.2.2.1.1 _ r2 hEx2.choose_spec.2 hr2V hS2) hr2I
  -- 2. `y ∈ J_rev.Vtgt j` (equivalently `conjVec y ∈ J_aff_bar.Vtgt j`)
  have hTgt : y ∈ J_rev.Vtgt j := by
    change conjVec y ∈ J_aff_bar.Vtgt j
    have h1 : conjVec y ∈ (conjCalibratedAffineHom Q.toHom).Vtgt j := by
      simpa [conjCalibratedAffineHom, conjAtlasSets, Q.toTgt, s32b2_conjVec_invol] using hy
    have hSq1' : AtlasSame (opToCalibratedAffine O).O (opToCalibratedAffine O).phi (ref j, y) q1 := hSq1
    have hSq1_c : AtlasSame (conjOpTuple O).OY (conjOpTuple O).phiY (ref j, conjVec y) (conjAtlasPt q1) :=
      (s32b2_atlasSame_conj_iff (opToCalibratedAffine O) _ _).mpr (by simpa [conjAtlasPt, s32b2_conjVec_invol] using hSq1')
    have hTq1_c : AtlasSame Obar_src.OY Obar_src.phiY (J_orig_bar.fInv (conjAtlasPt q1)) (refBar (chartSwapBar j), conjVec (Φ j y)) := by
      have h := (s32b2_atlasSame_conj_iff (opToCalibratedAffine Obar_src) _ _).mp hTq1
      rw [show conjAtlasPt ((conjCalibratedAffineHom J_orig_bar).fInv q1) = J_orig_bar.fInv (conjAtlasPt q1) from
        s32b2_conjAtlasPt_invol _] at h
      exact h
    have hVq1_c : conjVec q1.2 ∈ J_orig_bar.Vtgt q1.1 := by
      simpa [conjCalibratedAffineHom, conjAtlasSets, s32b2_conjVec_invol] using hVq1
    have hInner : conjVec q1.2 ∈ (h4CompAffHom (opToCalibratedAffine Obar_src) Q_bar.fromHom J_orig_bar).Vtgt q1.1 :=
      ⟨hVq1_c, refBar (chartSwapBar j), hTq1_c.1, by
        rw [Q_bar.fromTgt, Q_bar.toSrc]
        change Obar_src.phiY (J_orig_bar.fInv (conjAtlasPt q1)).1 (refBar (chartSwapBar j))
          (J_orig_bar.fInv (conjAtlasPt q1)).2 ∈ _
        rw [hTq1_c.2]
        exact ⟨hUbar _ hΦ_in, chartSwapBar j, (hSelfBar _ _ (hUbar _ hΦ_in)).1,
          by rwa [(hSelfBar _ _ (hUbar _ hΦ_in)).2]⟩⟩
    refine ⟨h1, q1.1, ?_, ?_⟩
    · change AtlasInChart (conjOpTuple O).OY ((conjCalibratedAffineHom Q.toHom).fInv (j, conjVec y)) q1.1
      simpa [AtlasInChart, conjCalibratedAffineHom, Q.toInv, conjAtlasPt, s32b2_conjVec_invol] using hSq1_c.1
    · have hEq : atlasCoord (conjCalibratedAffineTuple (opToCalibratedAffine O)).phi
          ((conjCalibratedAffineHom Q.toHom).fInv (j, conjVec y)) q1.1 = conjVec q1.2 := by
        have hInv : (conjCalibratedAffineHom Q.toHom).fInv (j, conjVec y) = (ref j, conjVec y) := by
          dsimp only [conjCalibratedAffineHom, conjAtlasPt]; rw [s32b2_conjVec_invol, Q.toInv]
        rw [hInv]; exact hSq1_c.2
      rwa [hEq]
  exact ⟨hMem2, hTgt, hF2_same⟩

/-! ### Section 3: Main Solution Theorem for S3 Helper S3.2b2 -/

/-- Final solution theorem for S3 Helper S3.2b2. -/
theorem S_h_4c2d_lorentz_family_paired_restriction_bridge_v1_v1
    (hExact : T_h_4c2c_exact_chosen_operator_restriction_v1)
    (hAffComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hConjOp : T_h_4c2d_conj_op_and_root_atlas_v1)
    (h57 : T_5_7_calibrated_affine_equivalence_v1) :
    T_h_4c2d_lorentz_family_paired_restriction_bridge_v1 := by
  refine ⟨?_, ?_⟩
  -- Part (A): Single-fiber exact operator restriction + round-trip germ rigidity
  · intro Lam ι n O ref U hO hUo hUsub hCov
    obtain ⟨Q, hOY, hOOp, _, _, hcY, hphiOp, hCOp, _, _⟩ := hExact Lam ι n O ref U hO hUo hUsub hCov
    have hCO := s32b2_calObj hO; have hCR := s32b2_calObj Q.independent
    have hBase1 : (h4CompAffHom (opToCalibratedAffine Q.object) Q.toHom Q.fromHom).base =ᶠ[𝓝 (0 : MPt)]
        (idCalibratedAffineHom (opToCalibratedAffine O)).base := by
      have hEq : (h4CompAffHom (opToCalibratedAffine Q.object) Q.toHom Q.fromHom).base = id := by
        funext x; simp [h4CompAffHom, Q.toBase, Q.fromBase]
      rw [hEq]; rfl
    have hBase2 : (h4CompAffHom (opToCalibratedAffine O) Q.fromHom Q.toHom).base =ᶠ[𝓝 (0 : MPt)]
        (idCalibratedAffineHom (opToCalibratedAffine Q.object)).base := by
      have hEq : (h4CompAffHom (opToCalibratedAffine O) Q.fromHom Q.toHom).base = id := by
        funext x; simp [h4CompAffHom, Q.toBase, Q.fromBase]
      rw [hEq]; rfl
    exact ⟨Q, hOY, hOOp, hcY, hphiOp, hCOp,
      s32b2_fixed_mark_rigidity h57 hCO hCO
        (hAffComp Lam _ _ _ _ _ _ _ _ hCO hCR hCO Q.forward Q.backward) (s32b2_id_comp hCO) hBase1,
      s32b2_fixed_mark_rigidity h57 hCR hCR
        (hAffComp Lam _ _ _ _ _ _ _ _ hCR hCO hCR Q.backward Q.forward) (s32b2_id_comp hCR) hBase2⟩
  -- Part (B): Paired fiberwise `J_aff / J_rev / opCompDtgt / opCompPhaseMap / opPairedRealDsqV1 / opCompDov`
  · intro Lam ι n O Obar_src ref refBar chartSwap chartSwapBar U U_bar Q Q_bar J_orig J_orig_bar Φ Φ_bar c c_bar
    dsimp only
    intro hO hObar_src hU hUbar hROY hROOp hRbarOY hRbarOOp hSwap hJ_orig hJ_orig_bar hBase1 hBase2 hPhi hPhiBar
    let R := Q.object; let R_bar := Q_bar.object; let Rbar := conjOpTuple R_bar; let Rbar_bar := conjOpTuple R
    let J_aff : CalibratedAffineHom (Fin n) (Fin n) :=
      h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine Obar_src))
        (h4CompAffHom (opToCalibratedAffine O) Q.fromHom J_orig) (conjCalibratedAffineHom Q_bar.toHom)
    let J_aff_bar : CalibratedAffineHom (Fin n) (Fin n) :=
      h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine O))
        (h4CompAffHom (opToCalibratedAffine Obar_src) Q_bar.fromHom J_orig_bar) (conjCalibratedAffineHom Q.toHom)
    let J_rev : CalibratedAffineHom (Fin n) (Fin n) := conjCalibratedAffineHom J_aff_bar
    let J_rev_bar : CalibratedAffineHom (Fin n) (Fin n) := conjCalibratedAffineHom J_aff
    have hR : IsIndependentOperatorObjectV2 Lam R := Q.independent
    have hR_bar : IsIndependentOperatorObjectV2 (star Lam) R_bar := Q_bar.independent
    obtain ⟨hRbar, hJ_aff_comp, hJ_rev_comp, hJ_aff_base, hFwd⟩ :=
      s32b2_one_side_Vsrc_f hAffComp hConjOp h57 (star_star Lam) Q Q_bar hO hObar_src
        (fun a => (hU a).2.1) (fun b => (hUbar b).2.1) hJ_orig hJ_orig_bar
        (fun j y hy => ⟨((hPhi j).2 y hy).1, ((hPhi j).2 y hy).2.1, ((hPhi j).2 y hy).2.2.1⟩)
    obtain ⟨hRbar_bar, _, hJ_rev_bar_comp, hJ_aff_bar_base, hBar⟩ :=
      s32b2_one_side_Vsrc_f hAffComp hConjOp h57 rfl Q_bar Q hObar_src hO
        (fun b => (hUbar b).2.1) (fun a => (hU a).2.1) hJ_orig_bar hJ_orig
        (fun i u hu => ⟨((hPhiBar i).2 u hu).1, ((hPhiBar i).2 u hu).2.1, ((hPhiBar i).2 u hu).2.2.1⟩)
    have hAR := (s32b2_calObj hR).1.1; have hARbar := (s32b2_calObj hRbar).1.1
    have hARbar_bar := (s32b2_calObj hRbar_bar).1.1
    have hA0 := (s32b2_calObj hO).1.1
    have hJ_rev_base : J_rev.base = (conjCalibratedAffineHom J_orig_bar).base := by
      funext x; dsimp only [J_rev, conjCalibratedAffineHom, conjBaseMap]
      rw [show J_aff_bar.base = J_orig_bar.base from hJ_aff_bar_base]
    -- One-sided exact `J_rev.fInv`, `J_rev.unit = (c j y)⁻¹`, `opCompPhaseMap`, `opCompDtgt`
    have hRev_f : ∀ i : Fin n, ∀ w : P9Pt, conjVec w ∈ U_bar i →
        w ∈ J_rev.Vsrc i ∧ AtlasSame R.OY R.phiY (J_rev.f (i, w)) (chartSwap i, conjVec (Φ_bar i (conjVec w))) := fun i w hw => by
      obtain ⟨hV, _, hS⟩ := hBar i (conjVec w) hw
      exact ⟨hV, (s32b2_atlasSame_conj_iff (opToCalibratedAffine R) _ _).mp hS⟩
    have hRev_fInv_unit : ∀ i : Fin n, ∀ y ∈ U (chartSwap i),
        let j := chartSwap i
        y ∈ J_rev.Vtgt j ∧ AtlasSame Rbar.OY Rbar.phiY (J_rev.fInv (j, y)) (i, Φ j y) ∧
        J_rev.unit i j (Φ j y) = (c j y)⁻¹ := fun i y hy => by
      let j := chartSwap i
      have hSwap_j : chartSwapBar j = i := (hSwap i).2
      have hΦ_Ubar : conjVec (Φ j y) ∈ U_bar i := hSwap_j ▸ ((hPhi j).2 y hy).1
      have hInv_y : conjVec (Φ_bar i (conjVec (Φ j y))) = y := by
        simpa [hSwap_j] using ((hPhi j).2 y hy).2.2.2.2.2.1
      have hy_Tgt : y ∈ J_rev.Vtgt j := (hFwd j y hy).2.1
      have hW_src : Φ j y ∈ J_rev.Vsrc i := (hRev_f i (Φ j y) hΦ_Ubar).1
      have hW_f : AtlasSame R.OY R.phiY (J_rev.f (i, Φ j y)) (j, y) := by
        simpa [hInv_y] using (hRev_f i (Φ j y) hΦ_Ubar).2
      have hW_U : Φ j y ∈ Rbar.UY i := by
        show conjVec (Φ j y) ∈ R_bar.UY i; rw [Q_bar.chart]; exact hΦ_Ubar
      obtain ⟨r0, hr0S, hr0V, hr0I⟩ := hJ_rev_comp.2.2.2.2.2.2.2.1 (i, Φ j y) (j, y)
        ⟨(i, Φ j y), s32b2_atlasSame_refl hARbar hW_U, hW_src, hW_f⟩
      have hFInv : AtlasSame Rbar.OY Rbar.phiY (J_rev.fInv (j, y)) (i, Φ j y) :=
        s32b2_atlasSame_trans hARbar (hJ_rev_comp.2.2.2.2.2.2.1.1 (j, y) r0 hy_Tgt hr0V hr0S) hr0I
      -- Compute `J_rev.unit i j (Φ j y) = (c j y)⁻¹` by differentiating `g ∘ Φ j = id` at `e0`
      let g : P9Pt → P9Pt := fun w => atlasCoord R.phiY (J_rev.f (i, w)) j
      let g_inv : P9Pt → P9Pt := fun w => conjVec (Φ_bar i (conjVec w))
      have hOpenW : IsOpen (conjVec ⁻¹' U_bar i) := (hUbar i).1.preimage s32b2_conjVec_cont
      have hg_ev : g =ᶠ[𝓝 (Φ j y)] g_inv :=
        Filter.eventually_of_mem (hOpenW.mem_nhds hΦ_Ubar) fun w hw => (hRev_f i w hw).2.2
      have hD_bar : DifferentiableAt ℂ (Φ_bar i) (conjVec (Φ j y)) :=
        ((hPhiBar i).1 (conjVec (Φ j y)) hΦ_Ubar).differentiableAt ((hUbar i).1.mem_nhds hΦ_Ubar)
      have hD_ginv : DifferentiableAt ℂ g_inv (Φ j y) := (s32b2_conj_hasFDerivAt hD_bar).differentiableAt
      have hD_Phi : DifferentiableAt ℂ (Φ j) y := ((hPhi j).1 y hy).differentiableAt ((hU j).1.mem_nhds hy)
      have hComp_ev : (g_inv ∘ Φ j) =ᶠ[𝓝 y] id :=
        Filter.eventually_of_mem ((hU j).1.mem_nhds hy) fun y' hy' => by
          simpa [Function.comp_apply, g_inv, hSwap_j] using ((hPhi j).2 y' hy').2.2.2.2.2.1
      let e0 : P9Pt := ![1, 0, 0, 0, 0]
      have hfd_comp := congrArg (fun L => L e0) ((hComp_ev.fderiv_eq.trans fderiv_id).symm.trans (fderiv_comp y hD_ginv hD_Phi))
      simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at hfd_comp
      have hForm := (hJ_rev_comp.2.2.2.2.2.2.2.2.2.2.1 i (Φ j y) j hW_src hW_f.1).2 (fderiv ℂ (Φ j) y e0)
      change (R.alphaY j (g (Φ j y))) (fderiv ℂ g (Φ j y) (fderiv ℂ (Φ j) y e0)) =
        J_rev.unit i j (Φ j y) * (Rbar.alphaY i (Φ j y)) (fderiv ℂ (Φ j) y e0) at hForm
      have hgw : g (Φ j y) = y := hW_f.2
      rw [hg_ev.fderiv_eq, ← hfd_comp, hgw, hR.2.2.2.1 j y (Q.chart.symm ▸ hy), hRbar.2.2.2.1 i (Φ j y) hW_U,
        ((hPhi j).2 y hy).2.2.2.2.1 e0] at hForm
      have he0 : p81ContactForm y e0 = 1 := by simp [p81ContactForm, e0]
      rw [he0, mul_one] at hForm
      exact ⟨hy_Tgt, hFInv, eq_inv_of_mul_eq_one_left hForm.symm⟩
    have hPhase_eq : ∀ i : Fin n, ∀ q ∈ R.UOp (chartSwap i),
        opCompPhaseMap Rbar J_rev i (chartSwap i) q = f1ContactSymplect (Φ (chartSwap i)) (c (chartSwap i)) q := by
      intro i q hq
      have hy : f1PhaseToContact q ∈ U (chartSwap i) := (Q.phase (chartSwap i) ▸ hq).2
      obtain ⟨_, hFInv, hUnit⟩ := hRev_fInv_unit i (f1PhaseToContact q) hy
      have hCoord : atlasCoord Rbar.phiY (J_rev.fInv (chartSwap i, f1PhaseToContact q)) i = Φ (chartSwap i) (f1PhaseToContact q) :=
        hFInv.2
      dsimp only [opCompPhaseMap, f1ContactSymplect]
      rw [hCoord, hUnit]
    have hDtgt_eq : ∀ i : Fin n, opCompDtgt Rbar R J_rev i (chartSwap i) = R.UOp (chartSwap i) := fun i => by
      refine Set.Subset.antisymm (fun _ h => h.1) (fun q hq => ?_)
      have hy : f1PhaseToContact q ∈ U (chartSwap i) := (Q.phase (chartSwap i) ▸ hq).2
      obtain ⟨hy_Tgt, hFInv, _⟩ := hRev_fInv_unit i (f1PhaseToContact q) hy
      refine ⟨hq, hy_Tgt, hFInv.1, ?_⟩
      rw [hPhase_eq i q hq]
      show (conjVec (f1ContactSymplect (Φ (chartSwap i)) (c (chartSwap i)) q).1,
            conjVec (f1ContactSymplect (Φ (chartSwap i)) (c (chartSwap i)) q).2) ∈ R_bar.UOp i
      rw [Q_bar.phase i]
      have hq0 : q.2 0 ≠ 0 := (hR.2.2.2.2.1 (chartSwap i)).1 hq
      have hc0 : c (chartSwap i) (f1PhaseToContact q) ≠ 0 := ((hPhi (chartSwap i)).2 _ hy).2.2.2.1
      have ht0 : star ((c (chartSwap i) (f1PhaseToContact q))⁻¹ * q.2 0) ≠ 0 :=
        star_ne_zero.mpr (mul_ne_zero (inv_ne_zero hc0) hq0)
      have hConj_pt : (conjVec (f1ContactSymplect (Φ (chartSwap i)) (c (chartSwap i)) q).1,
          conjVec (f1ContactSymplect (Φ (chartSwap i)) (c (chartSwap i)) q).2) =
          f1ContactToPhase (conjVec (Φ (chartSwap i) (f1PhaseToContact q)))
            (star ((c (chartSwap i) (f1PhaseToContact q))⁻¹ * q.2 0)) :=
        s32b2_contactToPhase_conj _ _
      have hΦ_Ubar : conjVec (Φ (chartSwap i) (f1PhaseToContact q)) ∈ U_bar i := by
        simpa [(hSwap i).2] using ((hPhi (chartSwap i)).2 _ hy).1
      rw [hConj_pt]
      exact ⟨(hUbar i).2.2 _ ht0 (by rwa [s32b2_phaseToContact_contactToPhase _ ht0]),
        by rwa [s32b2_phaseToContact_contactToPhase _ ht0]⟩
    -- Symmetric `J_rev_bar` formula on `R_bar.UOp (chartSwapBar j)`
    have hRevBar_f : ∀ j : Fin n, ∀ w : P9Pt, conjVec w ∈ U j →
        w ∈ J_rev_bar.Vsrc j ∧ AtlasSame R_bar.OY R_bar.phiY (J_rev_bar.f (j, w)) (chartSwapBar j, conjVec (Φ j (conjVec w))) := fun j w hw => by
      obtain ⟨hV, _, hS⟩ := hFwd j (conjVec w) hw
      exact ⟨hV, (s32b2_atlasSame_conj_iff (opToCalibratedAffine R_bar) _ _).mp hS⟩
    have hRevBar_fInv_unit : ∀ j : Fin n, ∀ u ∈ U_bar (chartSwapBar j),
        let i := chartSwapBar j
        u ∈ J_rev_bar.Vtgt i ∧ AtlasSame Rbar_bar.OY Rbar_bar.phiY (J_rev_bar.fInv (i, u)) (j, Φ_bar i u) ∧
        J_rev_bar.unit j i (Φ_bar i u) = (c_bar i u)⁻¹ := fun j u hu => by
      let i := chartSwapBar j
      have hSwap_i : chartSwap i = j := (hSwap j).1
      have hΦ_U : conjVec (Φ_bar i u) ∈ U j := hSwap_i ▸ ((hPhiBar i).2 u hu).1
      have hInv_u : conjVec (Φ j (conjVec (Φ_bar i u))) = u := by
        simpa [hSwap_i] using ((hPhiBar i).2 u hu).2.2.2.2.2.1
      have hu_Tgt : u ∈ J_rev_bar.Vtgt i := (hBar i u hu).2.1
      have hW_src : Φ_bar i u ∈ J_rev_bar.Vsrc j := (hRevBar_f j (Φ_bar i u) hΦ_U).1
      have hW_f : AtlasSame R_bar.OY R_bar.phiY (J_rev_bar.f (j, Φ_bar i u)) (i, u) := by
        simpa [hInv_u] using (hRevBar_f j (Φ_bar i u) hΦ_U).2
      have hW_U : Φ_bar i u ∈ Rbar_bar.UY j := by
        show conjVec (Φ_bar i u) ∈ R.UY j; rw [Q.chart]; exact hΦ_U
      obtain ⟨r0, hr0S, hr0V, hr0I⟩ := hJ_rev_bar_comp.2.2.2.2.2.2.2.1 (j, Φ_bar i u) (i, u)
        ⟨(j, Φ_bar i u), s32b2_atlasSame_refl hARbar_bar hW_U, hW_src, hW_f⟩
      have hFInv : AtlasSame Rbar_bar.OY Rbar_bar.phiY (J_rev_bar.fInv (i, u)) (j, Φ_bar i u) :=
        s32b2_atlasSame_trans hARbar_bar (hJ_rev_bar_comp.2.2.2.2.2.2.1.1 (i, u) r0 hu_Tgt hr0V hr0S) hr0I
      let g : P9Pt → P9Pt := fun w => atlasCoord R_bar.phiY (J_rev_bar.f (j, w)) i
      let g_inv : P9Pt → P9Pt := fun w => conjVec (Φ j (conjVec w))
      have hg_ev : g =ᶠ[𝓝 (Φ_bar i u)] g_inv :=
        Filter.eventually_of_mem (((hU j).1.preimage s32b2_conjVec_cont).mem_nhds hΦ_U) fun w hw => (hRevBar_f j w hw).2.2
      have hD_fwd : DifferentiableAt ℂ (Φ j) (conjVec (Φ_bar i u)) :=
        ((hPhi j).1 (conjVec (Φ_bar i u)) hΦ_U).differentiableAt ((hU j).1.mem_nhds hΦ_U)
      have hD_ginv : DifferentiableAt ℂ g_inv (Φ_bar i u) := (s32b2_conj_hasFDerivAt hD_fwd).differentiableAt
      have hD_PhiB : DifferentiableAt ℂ (Φ_bar i) u := ((hPhiBar i).1 u hu).differentiableAt ((hUbar i).1.mem_nhds hu)
      have hComp_ev : (g_inv ∘ Φ_bar i) =ᶠ[𝓝 u] id :=
        Filter.eventually_of_mem ((hUbar i).1.mem_nhds hu) fun u' hu' => by
          simpa [Function.comp_apply, g_inv, hSwap_i] using ((hPhiBar i).2 u' hu').2.2.2.2.2.1
      let e0 : P9Pt := ![1, 0, 0, 0, 0]
      have hfd_comp := congrArg (fun L => L e0) ((hComp_ev.fderiv_eq.trans fderiv_id).symm.trans (fderiv_comp u hD_ginv hD_PhiB))
      simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at hfd_comp
      have hForm := (hJ_rev_bar_comp.2.2.2.2.2.2.2.2.2.2.1 j (Φ_bar i u) i hW_src hW_f.1).2 (fderiv ℂ (Φ_bar i) u e0)
      change (R_bar.alphaY i (g (Φ_bar i u))) (fderiv ℂ g (Φ_bar i u) (fderiv ℂ (Φ_bar i) u e0)) =
        J_rev_bar.unit j i (Φ_bar i u) * (Rbar_bar.alphaY j (Φ_bar i u)) (fderiv ℂ (Φ_bar i) u e0) at hForm
      have hgw : g (Φ_bar i u) = u := hW_f.2
      rw [hg_ev.fderiv_eq, ← hfd_comp, hgw, hR_bar.2.2.2.1 i u (Q_bar.chart.symm ▸ hu),
        hRbar_bar.2.2.2.1 j (Φ_bar i u) hW_U, ((hPhiBar i).2 u hu).2.2.2.2.1 e0] at hForm
      have he0 : p81ContactForm u e0 = 1 := by simp [p81ContactForm, e0]
      rw [he0, mul_one] at hForm
      exact ⟨hu_Tgt, hFInv, eq_inv_of_mul_eq_one_left hForm.symm⟩
    have hPhaseBar_eq : ∀ j : Fin n, ∀ q ∈ R_bar.UOp (chartSwapBar j),
        opCompPhaseMap Rbar_bar J_rev_bar j (chartSwapBar j) q =
          f1ContactSymplect (Φ_bar (chartSwapBar j)) (c_bar (chartSwapBar j)) q := by
      intro j q hq
      have hu : f1PhaseToContact q ∈ U_bar (chartSwapBar j) := (Q_bar.phase (chartSwapBar j) ▸ hq).2
      obtain ⟨_, hFInv, hUnit⟩ := hRevBar_fInv_unit j (f1PhaseToContact q) hu
      have hCoord : atlasCoord Rbar_bar.phiY (J_rev_bar.fInv (chartSwapBar j, f1PhaseToContact q)) j =
          Φ_bar (chartSwapBar j) (f1PhaseToContact q) := hFInv.2
      dsimp only [opCompPhaseMap, f1ContactSymplect]
      rw [hCoord, hUnit]
    have hDtgtBar_eq : ∀ j : Fin n, opCompDtgt Rbar_bar R_bar J_rev_bar j (chartSwapBar j) = R_bar.UOp (chartSwapBar j) := fun j => by
      refine Set.Subset.antisymm (fun _ h => h.1) (fun q hq => ?_)
      have hu : f1PhaseToContact q ∈ U_bar (chartSwapBar j) := (Q_bar.phase (chartSwapBar j) ▸ hq).2
      obtain ⟨hu_Tgt, hFInv, _⟩ := hRevBar_fInv_unit j (f1PhaseToContact q) hu
      refine ⟨hq, hu_Tgt, hFInv.1, ?_⟩
      rw [hPhaseBar_eq j q hq]
      show (conjVec (f1ContactSymplect (Φ_bar (chartSwapBar j)) (c_bar (chartSwapBar j)) q).1,
            conjVec (f1ContactSymplect (Φ_bar (chartSwapBar j)) (c_bar (chartSwapBar j)) q).2) ∈ R.UOp j
      rw [Q.phase j]
      have hq0 : q.2 0 ≠ 0 := (hR_bar.2.2.2.2.1 (chartSwapBar j)).1 hq
      have hc0 : c_bar (chartSwapBar j) (f1PhaseToContact q) ≠ 0 := ((hPhiBar (chartSwapBar j)).2 _ hu).2.2.2.1
      have ht0 : star ((c_bar (chartSwapBar j) (f1PhaseToContact q))⁻¹ * q.2 0) ≠ 0 :=
        star_ne_zero.mpr (mul_ne_zero (inv_ne_zero hc0) hq0)
      have hConj_pt : (conjVec (f1ContactSymplect (Φ_bar (chartSwapBar j)) (c_bar (chartSwapBar j)) q).1,
          conjVec (f1ContactSymplect (Φ_bar (chartSwapBar j)) (c_bar (chartSwapBar j)) q).2) =
          f1ContactToPhase (conjVec (Φ_bar (chartSwapBar j) (f1PhaseToContact q)))
            (star ((c_bar (chartSwapBar j) (f1PhaseToContact q))⁻¹ * q.2 0)) := s32b2_contactToPhase_conj _ _
      have hΦ_U : conjVec (Φ_bar (chartSwapBar j) (f1PhaseToContact q)) ∈ U j := by
        simpa [(hSwap j).1] using ((hPhiBar (chartSwapBar j)).2 _ hu).1
      rw [hConj_pt]
      exact ⟨(hU j).2.2 _ ht0 (by rwa [s32b2_phaseToContact_contactToPhase _ ht0]),
        by rwa [s32b2_phaseToContact_contactToPhase _ ht0]⟩
    -- Assemble all 12 conclusions of Part (B)
    refine ⟨hRbar, hJ_aff_comp, hJ_rev_comp, hJ_rev_comp.2.1,
      by filter_upwards [hBase1] with x hx
         change J_rev.base (J_aff.base x) = x
         rw [hJ_rev_base, show J_aff.base = J_orig.base from hJ_aff_base]; exact hx,
      by filter_upwards [hBase2] with x hx
         change J_aff.base (J_rev.base x) = x
         rw [hJ_rev_base, show J_aff.base = J_orig.base from hJ_aff_base]; exact hx,
      s32b2_germEq_refl (s32b2_calObj hRbar) hJ_aff_comp, hDtgt_eq, hPhase_eq, ?_, ?_, ?_⟩
    -- (10) Inverse phase-map formula on `Rbar.UOp i`
    · intro i w hw
      have hw_bar : (conjVec w.1, conjVec w.2) ∈ R_bar.UOp i := hw
      have hEq1 : opCompPhaseMap Rbar_bar J_rev_bar (chartSwap i) i (conjVec w.1, conjVec w.2) =
          f1ContactSymplect (Φ_bar i) (c_bar i) (conjVec w.1, conjVec w.2) := by
        simpa [(hSwap i).2] using hPhaseBar_eq (chartSwap i) (conjVec w.1, conjVec w.2) (by simpa [(hSwap i).2] using hw_bar)
      rw [hEq1]
      have hu : conjVec (f1PhaseToContact w) ∈ U_bar i := by
        rw [← s32b2_phaseToContact_conj]; exact (Q_bar.phase i ▸ hw_bar).2
      have hProd : star (c (chartSwap i) (conjVec (Φ_bar i (conjVec (f1PhaseToContact w))))) *
          c_bar i (conjVec (f1PhaseToContact w)) = 1 := ((hPhiBar i).2 _ hu).2.2.2.2.2.2
      have hInvC : (star (c_bar i (conjVec (f1PhaseToContact w))))⁻¹ =
          c (chartSwap i) (conjVec (Φ_bar i (conjVec (f1PhaseToContact w)))) := by
        have hSt := congrArg star hProd
        rw [star_mul', star_star, star_one, mul_comm] at hSt
        exact (eq_inv_of_mul_eq_one_right hSt).symm
      dsimp only [f1ContactSymplect]
      rw [s32b2_phaseToContact_conj, s32b2_contactToPhase_conj]
      simp only [conjVec, star_mul', star_inv₀, star_star, inv_inv, hInvC]
    -- (11) `opPairedRealDsqV1 R R_bar J_aff J_aff_bar chartSwapBar j = R.UOp j`
    · intro j
      refine Set.Subset.antisymm (fun q hq => (interior_subset hq).1.1) ?_
      rw [opPairedRealDsqV1]
      refine interior_maximal (fun q hq => ?_) (hR.1.1 j).1
      have hSwap_j : chartSwap (chartSwapBar j) = j := (hSwap j).1
      have hq_dtgt : q ∈ opCompDtgt Rbar R J_rev (chartSwapBar j) j := by
        have hEq := hDtgt_eq (chartSwapBar j); rw [hSwap_j] at hEq; exact hEq.symm ▸ hq
      have hq1_U : opCompPhaseMap Rbar J_rev (chartSwapBar j) j q ∈ Rbar.UOp (chartSwapBar j) := hq_dtgt.2.2.2
      have hq1_in : opCompPhaseMap Rbar J_rev (chartSwapBar j) j q ∈
          f1ConjPhaseSet (opCompDtgt Rbar_bar R_bar J_rev_bar j (chartSwapBar j)) := by
        rw [hDtgtBar_eq j]; exact hq1_U
      refine ⟨hq_dtgt, hq1_in, ?_⟩
      have hq1_eq : opCompPhaseMap Rbar J_rev (chartSwapBar j) j q = f1ContactSymplect (Φ j) (c j) q := by
        simpa [hSwap_j] using hPhase_eq (chartSwapBar j) q (hSwap_j.symm ▸ hq)
      have hq1_bar_in : (conjVec (opCompPhaseMap Rbar J_rev (chartSwapBar j) j q).1,
          conjVec (opCompPhaseMap Rbar J_rev (chartSwapBar j) j q).2) ∈ R_bar.UOp (chartSwapBar j) := hq1_U
      rw [hPhaseBar_eq j _ hq1_bar_in, hq1_eq]
      have hy : f1PhaseToContact q ∈ U j := (Q.phase j ▸ hq).2
      have hq0 : q.2 0 ≠ 0 := (hR.2.2.2.2.1 j).1 hq
      have hc0 : c j (f1PhaseToContact q) ≠ 0 := ((hPhi j).2 _ hy).2.2.2.1
      have ht0 : star ((c j (f1PhaseToContact q))⁻¹ * q.2 0) ≠ 0 := star_ne_zero.mpr (mul_ne_zero (inv_ne_zero hc0) hq0)
      have hInv_y : Φ_bar (chartSwapBar j) (conjVec (Φ j (f1PhaseToContact q))) = conjVec (f1PhaseToContact q) := by
        simpa [s32b2_conjVec_invol] using congrArg conjVec ((hPhi j).2 _ hy).2.2.2.2.2.1
      have hC_inv : (c_bar (chartSwapBar j) (conjVec (Φ j (f1PhaseToContact q))))⁻¹ = star (c j (f1PhaseToContact q)) := by
        have hSt := congrArg star ((hPhi j).2 _ hy).2.2.2.2.2.2
        rw [star_mul', star_star, star_one] at hSt
        exact (eq_inv_of_mul_eq_one_right hSt).symm
      dsimp only [f1ContactSymplect]
      rw [s32b2_contactToPhase_conj, s32b2_phaseToContact_contactToPhase _ ht0, hInv_y, hC_inv]
      have hFib : star (c j (f1PhaseToContact q)) *
          conjVec (f1ContactToPhase (Φ j (f1PhaseToContact q)) ((c j (f1PhaseToContact q))⁻¹ * q.2 0)).2 0 =
          star (q.2 0) := by
        change star (c j (f1PhaseToContact q)) * star ((c j (f1PhaseToContact q))⁻¹ * q.2 0) = star (q.2 0)
        rw [star_mul', star_inv₀, ← mul_assoc, mul_inv_cancel₀ (star_ne_zero.mpr hc0), one_mul]
      rw [hFib, ← s32b2_contactToPhase_conj, s32b2_contactToPhase_phaseToContact hq0]
    -- (12) `opCompDov` inclusion from parent overlap membership
    · intro i₁ i₂ q hq hqOOp hy1OY hy2U hq1OOp
      let j₁ := chartSwap i₁; let j₂ := chartSwap i₂
      have hSw1 : chartSwapBar j₁ = i₁ := (hSwap i₁).2
      have hSw2 : chartSwapBar j₂ = i₂ := (hSwap i₂).2
      have hy1U : f1PhaseToContact q ∈ U j₁ := (Q.phase j₁ ▸ hq).2
      have hqROOp : q ∈ R.OOp j₁ j₂ := by
        rw [hROOp, hROY]; exact ⟨hqOOp, hy1OY, hy1U, hy2U⟩
      have hq2_in : f1ContactSymplect (R.phiY j₁ j₂) (R.cY j₁ j₂) q ∈ R.UOp j₂ :=
        (hR.1.2.1 j₂ j₁).2.2 ((hR.2.2.2.2.2.1 j₁ j₂).2 hqROOp)
      have hq1_dtgt : q ∈ opCompDtgt Rbar R J_rev i₁ j₁ := (hDtgt_eq i₁).symm ▸ hq
      have hq2_dtgt : f1ContactSymplect (R.phiY j₁ j₂) (R.cY j₁ j₂) q ∈ opCompDtgt Rbar R J_rev i₂ j₂ :=
        (hDtgt_eq i₂).symm ▸ hq2_in
      have hy2_eq : f1PhaseToContact (f1ContactSymplect (R.phiY j₁ j₂) (R.cY j₁ j₂) q) = R.phiY j₁ j₂ (f1PhaseToContact q) := by
        have hq0 : q.2 0 ≠ 0 := (hR.2.2.2.2.1 j₁).1 hq
        have hc0 : R.cY j₁ j₂ (f1PhaseToContact q) ≠ 0 := fun h0 => by
          have hy1_ROY : f1PhaseToContact q ∈ R.OY j₁ j₂ := by rw [hROY]; exact ⟨hy1OY, hy1U, hy2U⟩
          have hC := (s32b2_calObj hR).1.2.1.1
          have h1 := hC.2.2 j₁ j₂ j₁ _ hy1_ROY (hAR.2.2.2.2.1 j₁ j₂ hy1_ROY)
          have hc11 : R.cY j₁ j₁ (f1PhaseToContact q) = 1 :=
            hC.2.1 j₁ _ (by change f1PhaseToContact q ∈ R.UY j₁; rw [Q.chart]; exact hy1U)
          dsimp only [opToCalibratedAffine] at h1
          rw [h0, mul_zero, hc11] at h1; exact one_ne_zero h1.symm
        exact s32b2_phaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hc0) hq0)
      have hy2_Tgt : R.phiY j₁ j₂ (f1PhaseToContact q) ∈ J_rev.Vtgt j₂ := hy2_eq ▸ hq2_dtgt.2.1
      have hy2_In : AtlasInChart Rbar.OY (J_rev.fInv (j₂, R.phiY j₁ j₂ (f1PhaseToContact q))) i₂ := hy2_eq ▸ hq2_dtgt.2.2.1
      -- Show `opCompPhaseMap Rbar J_rev i₁ j₁ q ∈ Rbar.OOp i₁ i₂`
      have hq1_ROOp : opCompPhaseMap Rbar J_rev i₁ j₁ q ∈ Rbar.OOp i₁ i₂ := by
        show (conjVec (opCompPhaseMap Rbar J_rev i₁ j₁ q).1, conjVec (opCompPhaseMap Rbar J_rev i₁ j₁ q).2) ∈ R_bar.OOp i₁ i₂
        rw [hRbarOOp, hRbarOY]
        have hq1_pc : f1PhaseToContact (conjVec (opCompPhaseMap Rbar J_rev i₁ j₁ q).1,
            conjVec (opCompPhaseMap Rbar J_rev i₁ j₁ q).2) = conjVec (Φ j₁ (f1PhaseToContact q)) := by
          rw [s32b2_phaseToContact_conj, hPhase_eq i₁ q hq]
          have hq0 : q.2 0 ≠ 0 := (hR.2.2.2.2.1 j₁).1 hq
          have hc0 : c j₁ (f1PhaseToContact q) ≠ 0 := ((hPhi j₁).2 _ hy1U).2.2.2.1
          rw [f1ContactSymplect, s32b2_phaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hc0) hq0)]
        -- `AtlasSame` in `Obar_src` between `(refBar i₁, conjVec (Φ j₁ y1))` and `(refBar i₂, conjVec (Φ j₂ y2))`
        obtain ⟨p1, hSp1, hVp1, hTp1⟩ := ((hPhi j₁).2 _ hy1U).2.1
        obtain ⟨p2, hSp2, hVp2, hTp2⟩ := ((hPhi j₂).2 _ hy2U).2.1
        have hS12 : AtlasSame O.OY O.phiY p1 p2 :=
          s32b2_atlasSame_trans hA0 (s32b2_atlasSame_symm hA0 hSp1)
            (s32b2_atlasSame_trans hA0
              (show AtlasSame O.OY O.phiY (ref j₁, f1PhaseToContact q)
                (ref j₂, O.phiY (ref j₁) (ref j₂) (f1PhaseToContact q)) from ⟨hy1OY, rfl⟩)
              hSp2)
        have hObar_c := (s32b2_calObj (by have h := hConjOp.1 hObar_src; rwa [star_star] at h :
          IsIndependentOperatorObjectV2 Lam (conjOpTuple Obar_src))).1.1
        have hT12_c : AtlasSame (conjOpTuple Obar_src).OY (conjOpTuple Obar_src).phiY
            (refBar i₁, Φ j₁ (f1PhaseToContact q)) (refBar i₂, Φ j₂ (O.phiY (ref j₁) (ref j₂) (f1PhaseToContact q))) := by
          have h1 := hJ_orig.2.2.2.2.2.1.1 p1 p2 hVp1 hVp2 hS12
          have hTp1' : AtlasSame (conjOpTuple Obar_src).OY (conjOpTuple Obar_src).phiY
              (J_orig.f p1) (refBar i₁, Φ j₁ (f1PhaseToContact q)) := by
            simpa [hSw1] using hTp1
          have hTp2' : AtlasSame (conjOpTuple Obar_src).OY (conjOpTuple Obar_src).phiY
              (J_orig.f p2) (refBar i₂, Φ j₂ (O.phiY (ref j₁) (ref j₂) (f1PhaseToContact q))) := by
            simpa [hSw2] using hTp2
          exact s32b2_atlasSame_trans hObar_c (s32b2_atlasSame_symm hObar_c hTp1')
            (s32b2_atlasSame_trans hObar_c h1 hTp2')
        have hT12 := (s32b2_atlasSame_conj_iff (opToCalibratedAffine Obar_src) _ _).mp hT12_c
        refine ⟨hq1OOp, ?_⟩
        rw [hq1_pc]
        have hT12_2 : Obar_src.phiY (refBar i₁) (refBar i₂) (conjVec (Φ j₁ (f1PhaseToContact q))) =
            conjVec (Φ j₂ (O.phiY (ref j₁) (ref j₂) (f1PhaseToContact q))) := hT12.2
        exact ⟨hT12.1, by simpa [hSw1] using ((hPhi j₁).2 _ hy1U).1,
          by rw [hT12_2]; simpa [hSw2] using ((hPhi j₂).2 _ hy2U).1⟩
      exact ⟨hqROOp, hq1_dtgt.2.1, hy2_Tgt, hq1_dtgt.2.2.1, hy2_In, hq1_ROOp, hq2_dtgt.2.2.2⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
