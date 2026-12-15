module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_mod_conjugation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_cover_and_anchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix Classical

/-! ### 1. Verified Atlas, Sky, Phase, `p1p1Coord`, and Module Helpers -/

private lemma h4hb_uop {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i : ι) :
    O.UOp i ⊆ f1ConicSector ∧ Set.MapsTo f1PhaseToContact (O.UOp i) (O.UY i) := hO.2.2.2.2.1 i

private lemma h4hb_oop {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) :
    Set.MapsTo f1PhaseToContact (O.OOp i j) (O.OY i j) ∧
    Set.MapsTo (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.OOp i j) (O.OOp j i) :=
  hO.2.2.2.2.2.1 i j

private lemma h4hb_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h4hb_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloAtlas 5 O.UY O.OY O.phiY := (h4hb_cal hO).1.1

private lemma h4hb_lb {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloLineBundle O.UY O.OY O.phiY O.cY := (h4hb_cal hO).1.2.1.1

private lemma h4hb_skyAt {ι : Type} {O : IndependentOperatorTuple ι} {x0 : MPt}
    (hSky : h4HasLocalSkyModuleDataV1 O x0) :
    IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x0 :=
  (hSky.choose_spec.2.2.2 x0 (mem_of_mem_nhds hSky.choose_spec.1)).1

private lemma h4hb_modAt {ι : Type} {O : IndependentOperatorTuple ι} {x0 : MPt}
    (hSky : h4HasLocalSkyModuleDataV1 O x0) :
    OpIsLocallyStandardModuleAtV2 O x0 :=
  (hSky.choose_spec.2.2.2 x0 (mem_of_mem_nhds hSky.choose_spec.1)).2.2

private lemma h4hb_in_same_coord {ι : Type} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    {p : ι × P9Pt} {j : ι} (h : AtlasInChart O p j) : AtlasSame O phi p (j, atlasCoord phi p j) :=
  ⟨h, rfl⟩

private lemma h4hb_in_mem {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} {j : ι} (h : AtlasInChart O p j) : p.2 ∈ U p.1 ∧ atlasCoord phi p j ∈ U j :=
  ⟨(hAt.2.1 p.1 j).2 h, (hAt.2.1 j p.1).2 (hAt.2.2.2.2.1 p.1 j h)⟩

private lemma h4hb_same_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} (hp : p.2 ∈ U p.1) : AtlasSame O phi p p :=
  ⟨by rw [(hAt.2.2.1 p.1).1]; exact hp, (hAt.2.2.1 p.1).2 p.2 hp⟩

private lemma h4hb_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
   by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h4hb_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) : AtlasSame O phi p r :=
  let h3 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩

private lemma h4hb_mapsTo_congr {ι κ : Type}
    {U1 : ι → Set P9Pt} {O1 : ι → ι → Set P9Pt} {phi1 : ι → ι → P9Pt → P9Pt}
    {U2 : κ → Set P9Pt} {O2 : κ → κ → Set P9Pt} {phi2 : κ → κ → P9Pt → P9Pt}
    (hAt1 : IsHoloAtlas 5 U1 O1 phi1) (hAt2 : IsHoloAtlas 5 U2 O2 phi2)
    {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt} {p p' : ι × P9Pt} {q q' : κ × P9Pt}
    (hp : AtlasSame O1 phi1 p p') (hq : AtlasSame O2 phi2 q q')
    (h : AtlasMapsTo O1 phi1 O2 phi2 V f p q) : AtlasMapsTo O1 phi1 O2 phi2 V f p' q' :=
  let ⟨p0, hpp0, hp0V, hfp0q⟩ := h
  ⟨p0, h4hb_same_trans hAt1 (h4hb_same_symm hAt1 hp) hpp0, hp0V, h4hb_same_trans hAt2 hfp0q hq⟩

private lemma h4hb_mapsTo_eval {ι κ : Type}
    {O1 : ι → ι → Set P9Pt} {phi1 : ι → ι → P9Pt → P9Pt}
    {U2 : κ → Set P9Pt} {O2 : κ → κ → Set P9Pt} {phi2 : κ → κ → P9Pt → P9Pt}
    (hAt2 : IsHoloAtlas 5 U2 O2 phi2) {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hResp : ∀ p q : ι × P9Pt, p.2 ∈ V p.1 → q.2 ∈ V q.1 →
      AtlasSame O1 phi1 p q → AtlasSame O2 phi2 (f p) (f q))
    {p : ι × P9Pt} {q : κ × P9Pt} (hpV : p.2 ∈ V p.1)
    (h : AtlasMapsTo O1 phi1 O2 phi2 V f p q) : AtlasSame O2 phi2 (f p) q :=
  let ⟨p0, hpp0, hp0V, hfp0q⟩ := h; h4hb_same_trans hAt2 (hResp p p0 hpV hp0V hpp0) hfp0q

private lemma h4hb_c_ne {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {c : ι → ι → P9Pt → ℂ}
    (hAt : IsHoloAtlas 5 U O phi) (hLB : IsHoloLineBundle U O phi c)
    {i j : ι} {y : P9Pt} (hy : y ∈ O i j) : c i j y ≠ 0 := by
  have h1 := hLB.2.2 i j i y hy (hAt.2.2.2.2.1 i j hy)
  rw [hLB.2.1 i y ((hAt.2.1 i j).2 hy)] at h1; exact right_ne_zero_of_mul_eq_one h1

private lemma h4hb_open_atlasIn {ι κ : Type}
    {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    {U' : κ → Set P9Pt} {O' : κ → κ → Set P9Pt} {phi' : κ → κ → P9Pt → P9Pt}
    {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hAt' : IsHoloAtlas 5 U' O' phi') (hVo : ∀ i, IsOpen (V i))
    (hMap : IsAtlasMapOn O phi O' phi' V f) (i : ι) (j : κ) :
    IsOpen {y ∈ V i | AtlasInChart O' (f (i, y)) j} := by
  refine isOpen_iff_mem_nhds.mpr fun y ⟨hyV, hyJ⟩ => ?_
  rcases hMap.2 (i, y) hyV with ⟨k, hEvIn, hDiff⟩
  have hjk : atlasCoord phi' (f (i, y)) k ∈ O' k j :=
    (h4hb_same_trans hAt' (h4hb_same_symm hAt' (h4hb_in_same_coord hEvIn.self_of_nhds))
      (h4hb_in_same_coord hyJ)).1
  filter_upwards [(hVo i).mem_nhds hyV, hEvIn,
    hDiff.continuousAt.preimage_mem_nhds ((hAt'.2.1 k j).1.mem_nhds hjk)] with z hzV hzK hzKJ
  exact ⟨hzV, (h4hb_same_trans hAt' (h4hb_in_same_coord hzK) (h4hb_in_same_coord hzKJ)).1⟩

private lemma h4hb_diff_atlasCoord {ι κ : Type}
    {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    {U' : κ → Set P9Pt} {O' : κ → κ → Set P9Pt} {phi' : κ → κ → P9Pt → P9Pt}
    {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hAt' : IsHoloAtlas 5 U' O' phi') (hMap : IsAtlasMapOn O phi O' phi' V f)
    {i : ι} {j : κ} {y : P9Pt} (hyV : y ∈ V i) (hyJ : AtlasInChart O' (f (i, y)) j) :
    DifferentiableAt ℂ (fun y' => atlasCoord phi' (f (i, y')) j) y := by
  rcases hMap.2 (i, y) hyV with ⟨k, hEvIn, hDiff⟩
  have hjk : atlasCoord phi' (f (i, y)) k ∈ O' k j :=
    (h4hb_same_trans hAt' (h4hb_same_symm hAt' (h4hb_in_same_coord hEvIn.self_of_nhds))
      (h4hb_in_same_coord hyJ)).1
  have hDphi : DifferentiableAt ℂ (phi' k j) (atlasCoord phi' (f (i, y)) k) :=
    (hAt'.2.2.2.1 k j _ hjk).differentiableAt ((hAt'.2.1 k j).1.mem_nhds hjk)
  refine (hDphi.comp y hDiff).congr_of_eventuallyEq ?_
  filter_upwards [hEvIn, hDiff.continuousAt.preimage_mem_nhds ((hAt'.2.1 k j).1.mem_nhds hjk)] with z hzK hzKJ
  exact (h4hb_same_trans hAt' (h4hb_in_same_coord hzK) (h4hb_in_same_coord hzKJ)).2

private lemma h4hb_recovers (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4hb_opCompPhaseMap_p2c {ι κ : Type} {Oa : IndependentOperatorTuple ι}
    {ha : CalibratedAffineHom ι κ} {i : ι} {j : κ} {q : F1PhasePt}
    (hq0 : (opCompPhaseMap Oa ha i j q).2 0 ≠ 0) :
    f1PhaseToContact (opCompPhaseMap Oa ha i j q) =
      atlasCoord Oa.phiY (ha.fInv (j, f1PhaseToContact q)) i :=
  h4hb_recovers (atlasCoord Oa.phiY (ha.fInv (j, f1PhaseToContact q)) i) hq0

private lemma h4hb_uop_c2p {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) {i : ι} {y : P9Pt} {t : ℂ} (ht : t ≠ 0)
    (h : f1ContactToPhase y t ∈ O.UOp i) : y ∈ O.UY i := by
  have := (h4hb_uop hO i).2 h; rwa [h4hb_recovers y ht] at this

private lemma h4hb_oop_c2p {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) {i j : ι} {y : P9Pt} {t : ℂ} (ht : t ≠ 0)
    (h : f1ContactToPhase y t ∈ O.OOp i j) : y ∈ O.OY i j := by
  have := (h4hb_oop hO i j).1 h; rwa [h4hb_recovers y ht] at this

private lemma h4hb_c2p_smul (y : P9Pt) (t c : ℂ) :
    f1ContactToPhase y (c * t) = ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) := by
  refine Prod.ext rfl (funext fun i => ?_); fin_cases i <;> simp [f1ContactToPhase, mul_assoc]

private lemma h4hb_p2c_smul {q : F1PhasePt} {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  ext i; fin_cases i <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]

private lemma h4hb_p2c_contOn : ContinuousOn f1PhaseToContact f1ConicSector := by
  refine continuousOn_pi.mpr fun i => ?_
  fin_cases i
  · exact ((continuous_apply 0).comp continuous_fst).continuousOn
  · exact ((continuous_apply 1).comp continuous_fst).continuousOn
  · exact ((continuous_apply 1).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn (fun _ h => h)
  · exact ((continuous_apply 2).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn (fun _ h => h)
  · exact ((continuous_apply 2).comp continuous_fst).continuousOn

private lemma h4hb_c2p_cont : Continuous (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2) := by
  refine (continuous_pi fun i => ?_).prodMk (continuous_pi fun i => ?_)
  · fin_cases i
    · change Continuous (fun p : P9Pt × ℂ => p.1 0); exact (continuous_apply 0).comp continuous_fst
    · change Continuous (fun p : P9Pt × ℂ => p.1 1); exact (continuous_apply 1).comp continuous_fst
    · change Continuous (fun p : P9Pt × ℂ => p.1 4); exact (continuous_apply 4).comp continuous_fst
  · fin_cases i
    · change Continuous (fun p : P9Pt × ℂ => p.2); exact continuous_snd
    · change Continuous (fun p : P9Pt × ℂ => p.2 * p.1 2); exact continuous_snd.mul ((continuous_apply 2).comp continuous_fst)
    · change Continuous (fun p : P9Pt × ℂ => p.2 * p.1 3); exact continuous_snd.mul ((continuous_apply 3).comp continuous_fst)

private lemma h4hb_symp_p2c {Φ : P9Pt → P9Pt} {c : P9Pt → ℂ} {q : F1PhasePt}
    (hc : c (f1PhaseToContact q) ≠ 0) (hq : q.2 0 ≠ 0) :
    f1PhaseToContact (f1ContactSymplect Φ c q) = Φ (f1PhaseToContact q) := by
  simpa [f1ContactSymplect] using h4hb_recovers (Φ (f1PhaseToContact q)) (mul_ne_zero (inv_ne_zero hc) hq)

private lemma h4hb_symp_smul (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ) {q : F1PhasePt} {c0 : ℂ} (hc0 : c0 ≠ 0) :
    f1ContactSymplect Φ c (q.1, c0 • q.2) =
      ((f1ContactSymplect Φ c q).1, c0 • (f1ContactSymplect Φ c q).2) := by
  simp only [f1ContactSymplect, h4hb_p2c_smul hc0, Pi.smul_apply, smul_eq_mul]
  rw [← h4hb_c2p_smul]; congr 1; ring

private lemma h4hb_symp_contOn {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) :
    ContinuousOn (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.OOp i j) := by
  have hAt := h4hb_at hO; have hLb := h4hb_lb hO
  have hP2C : ContinuousOn f1PhaseToContact (O.OOp i j) :=
    h4hb_p2c_contOn.mono fun q hq => (h4hb_uop hO i).1 ((hO.1.2.1 i j).2.2 hq)
  have hPhi : ContinuousOn (fun q => O.phiY i j (f1PhaseToContact q)) (O.OOp i j) :=
    (hAt.2.2.2.1 i j).continuousOn.comp hP2C (h4hb_oop hO i j).1
  have hc : ContinuousOn (fun q => (O.cY i j (f1PhaseToContact q))⁻¹) (O.OOp i j) :=
    ((hLb.1 i j).continuousOn.comp hP2C (h4hb_oop hO i j).1).inv₀
      fun q hq => h4hb_c_ne hAt hLb ((h4hb_oop hO i j).1 hq)
  exact h4hb_c2p_cont.comp_continuousOn (hPhi.prodMk (hc.mul ((continuous_apply 0).comp continuous_snd).continuousOn))

private lemma h4hb_c2p_symp_mem {U : Set F1PhasePt} (hUc : f1IsConic U)
    {Φ : P9Pt → P9Pt} {c : P9Pt → ℂ} {y : P9Pt} {t : ℂ} (hc : c y ≠ 0) (ht : t ≠ 0)
    (h : f1ContactSymplect Φ c (f1ContactToPhase y t) ∈ U) :
    f1ContactToPhase (Φ y) t ∈ U := by
  have hEq : f1ContactSymplect Φ c (f1ContactToPhase y t) = f1ContactToPhase (Φ y) ((c y)⁻¹ * t) := by
    simp only [f1ContactSymplect, h4hb_recovers y ht]; rfl
  rw [hEq] at h
  have hSc := hUc _ h (c y) hc
  rw [← h4hb_c2p_smul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul] at hSc
  exact hSc

private lemma h4hb_conic_c2p_scale {U : Set F1PhasePt} (hUc : f1IsConic U)
    {y : P9Pt} {t1 t2 : ℂ} (ht1 : t1 ≠ 0) (ht2 : t2 ≠ 0)
    (h : f1ContactToPhase y t1 ∈ U) : f1ContactToPhase y t2 ∈ U := by
  have hSc := hUc _ h (t2 * t1⁻¹) (mul_ne_zero ht2 (inv_ne_zero ht1))
  rw [← h4hb_c2p_smul, mul_assoc, inv_mul_cancel₀ ht1, mul_one] at hSc
  exact hSc

private lemma h4hb_zAn_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hSub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hSub hq), hVo, hVc,
   fun r => ⟨(hP.2.2.2.1 r).1.mono hSub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hSub hq) c hc⟩,
   fun K hK hKV => hP.2.2.2.2 K hK (hKV.trans hSub)⟩

private lemma h4hb_zToDrop_ofDrop (m : ℤ) (D : F1DropSym) :
    f1ToDrop m (f1OfDrop m D) = D := by
  funext r y p; simp [f1ToDrop, f1OfDrop]

private lemma h4hb_zInFilt_ofDrop (m : ℤ) (U : Set F1PhasePt) (D : F1DropSym) :
    f1InFiltration m U (f1OfDrop m D) :=
  fun d hd q _ => by simp [f1OfDrop, not_le.mpr hd]

private lemma h4hb_zOne_an {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U) :
    f1ZIsAnalytic 0 U f1ZOne := by
  refine ⟨h4hb_zInFilt_ofDrop 0 U f1DropOne, hUo, hUc, fun r => ?_,
    fun K _ _ => ⟨1, 1, zero_le_one, zero_lt_one, fun r q _ => ?_⟩⟩
  · by_cases hr : r = 0
    · subst hr
      have hEq : f1Piece (f1ToDrop 0 f1ZOne) 0 = fun _ => (1 : ℂ) := by
        funext q; simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
      refine ⟨by rw [hEq]; exact analyticOnNhd_const,
        fun q _ c _ => by simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]⟩
    · have hEq : f1Piece (f1ToDrop 0 f1ZOne) r = fun _ => (0 : ℂ) := by
        funext q; simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hr]
      refine ⟨by rw [hEq]; exact analyticOnNhd_const,
        fun q _ c _ => by simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hr]⟩
  · by_cases hr : r = 0
    · subst hr; simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
    · have h0 : f1ToDrop 0 f1ZOne r q.1 q.2 = 0 := by simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hr]
      rw [h0, norm_zero]; positivity

private lemma h4hb_zProd_an (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZIsAnalytic (m + n) U (f1ZProd m n P Q) := by
  have hD := (hF1.1 U m n 0 (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop 0 f1ZOne) hP.2 hQ.2
    (h4hb_zOne_an hP.2.1 hP.2.2.1).2).2.2.2
  dsimp only [f1ZIsAnalytic, f1ZProd]
  exact ⟨h4hb_zInFilt_ofDrop (m + n) U _, by rwa [h4hb_zToDrop_ofDrop]⟩

private lemma h4hb_dtgt_conic {Lam : ℂ} {ι κ : Type}
    {Oa : IndependentOperatorTuple ι} {Ob : IndependentOperatorTuple κ}
    {ha : CalibratedAffineHom ι κ}
    (hOa : IsIndependentOperatorObjectV2 Lam Oa) (hOb : IsIndependentOperatorObjectV2 Lam Ob)
    (i : ι) (j : κ) :
    f1IsConic (opCompDtgt Oa Ob ha i j) ∧
    (∀ q ∈ opCompDtgt Oa Ob ha i j, ∀ c : ℂ, c ≠ 0 →
      opCompPhaseMap Oa ha i j (q.1, c • q.2) =
        ((opCompPhaseMap Oa ha i j q).1, c • (opCompPhaseMap Oa ha i j q).2)) := by
  have hSmul : ∀ q ∈ opCompDtgt Oa Ob ha i j, ∀ c : ℂ, c ≠ 0 →
      opCompPhaseMap Oa ha i j (q.1, c • q.2) =
        ((opCompPhaseMap Oa ha i j q).1, c • (opCompPhaseMap Oa ha i j q).2) := by
    intro q _ c hc
    simp only [opCompPhaseMap, h4hb_p2c_smul hc, Pi.smul_apply, smul_eq_mul]
    rw [show ha.unit i j _ * (c * q.2 0) = c * (ha.unit i j _ * q.2 0) by ring, h4hb_c2p_smul]
  refine ⟨fun q hq c hc => ⟨(hOb.1.1 j).2 q hq.1 c hc,
    by rw [h4hb_p2c_smul hc]; exact hq.2.1,
    by rw [h4hb_p2c_smul hc]; exact hq.2.2.1,
    by rw [hSmul q hq c hc]; exact (hOa.1.1 i).2 _ hq.2.2.2 c hc⟩, hSmul⟩

private lemma h4hb_dtgtV_oc {Lam : ℂ} {ι κ : Type}
    {Oa : IndependentOperatorTuple ι} {Ob : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {ha : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin}
    (hOa : IsIndependentOperatorObjectV2 Lam Oa) (hOb : IsIndependentOperatorObjectV2 Lam Ob)
    (hAa : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine Oa) (opToCalibratedAffine Ob) rho E phi psi ha A)
    (i : ι) (j : κ) :
    let D := {q ∈ opCompDtgt Oa Ob ha i j | atlasCoord Oa.phiY (ha.fInv (j, f1PhaseToContact q)) i ∈ ha.Vsrc i}
    IsOpen D ∧ f1IsConic D ∧ ContinuousOn (opCompPhaseMap Oa ha i j) D ∧
    (∀ q ∈ D, ∀ c : ℂ, c ≠ 0 →
      opCompPhaseMap Oa ha i j (q.1, c • q.2) = ((opCompPhaseMap Oa ha i j q).1, c • (opCompPhaseMap Oa ha i j q).2)) := by
  intro D
  have hAta := h4hb_at hOa; have hAtb := h4hb_at hOb
  have hCph : ∀ q ∈ D, ContinuousAt (opCompPhaseMap Oa ha i j) q := fun q hq => by
    have hq0 : q.2 0 ≠ 0 := (h4hb_uop hOb j).1 hq.1.1
    have hP2c : ContinuousAt f1PhaseToContact q :=
      (h4hb_p2c_contOn q hq0).continuousAt (isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd) |>.mem_nhds hq0)
    have hDinv := (h4hb_diff_atlasCoord hAta hAa.2.2.2.2.2.2.2.1 hq.1.2.1 hq.1.2.2.1).continuousAt.comp hP2c
    set y1 := atlasCoord Oa.phiY (ha.fInv (j, f1PhaseToContact q)) i
    have hMpI : AtlasMapsTo Ob.OY Ob.phiY Oa.OY Oa.phiY ha.Vtgt ha.fInv (j, f1PhaseToContact q) (i, y1) :=
      ⟨_, h4hb_same_refl hAtb ((hAa.2.2.2.2.2.1.1 j).2 hq.1.2.1), hq.1.2.1, h4hb_in_same_coord hq.1.2.2.1⟩
    have hSf := h4hb_mapsTo_eval hAtb hAa.2.2.2.2.2.2.1.1 hq.2 (hAa.2.2.2.2.2.2.2.2.2.1 _ _ hMpI)
    have hOpU := h4hb_open_atlasIn hAtb (fun k => (hAa.2.2.2.2.1.1 k).1) hAa.2.2.2.2.2.2.1 i j
    have hDu : ContinuousAt (ha.unit i j) y1 :=
      ((hAa.2.2.2.2.2.2.2.2.2.2.1 i j).1 y1 ⟨hq.2, hSf.1⟩).differentiableAt (hOpU.mem_nhds ⟨hq.2, hSf.1⟩) |>.continuousAt
    have hDuC : ContinuousAt (fun r => ha.unit i j (atlasCoord Oa.phiY (ha.fInv (j, f1PhaseToContact r)) i)) q :=
      ContinuousAt.comp (g := ha.unit i j) (f := fun r => atlasCoord Oa.phiY (ha.fInv (j, f1PhaseToContact r)) i) hDu hDinv
    exact h4hb_c2p_cont.continuousAt.comp (hDinv.prodMk (hDuC.mul ((continuous_apply 0).comp continuous_snd).continuousAt))
  have hOp : IsOpen D := isOpen_iff_mem_nhds.mpr fun q hq => by
    have hq0 : q.2 0 ≠ 0 := (h4hb_uop hOb j).1 hq.1.1
    have hP2c : ContinuousAt f1PhaseToContact q :=
      (h4hb_p2c_contOn q hq0).continuousAt (isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd) |>.mem_nhds hq0)
    have hOpI := h4hb_open_atlasIn hAta (fun k => (hAa.2.2.2.2.2.1.1 k).1) hAa.2.2.2.2.2.2.2.1 j i
    have hDinv := (h4hb_diff_atlasCoord hAta hAa.2.2.2.2.2.2.2.1 hq.1.2.1 hq.1.2.2.1).continuousAt.comp hP2c
    filter_upwards [(hOb.1.1 j).1.mem_nhds hq.1.1,
      hP2c.preimage_mem_nhds (hOpI.mem_nhds ⟨hq.1.2.1, hq.1.2.2.1⟩),
      hDinv.preimage_mem_nhds ((hAa.2.2.2.2.1.1 i).1.mem_nhds hq.2),
      (hCph q hq).preimage_mem_nhds ((hOa.1.1 i).1.mem_nhds hq.1.2.2.2)] with r hr1 hr2 hr3 hr4
    exact ⟨⟨hr1, hr2.1, hr2.2, hr4⟩, hr3⟩
  refine ⟨hOp, fun q hq c hc => ⟨(h4hb_dtgt_conic hOa hOb i j).1 q hq.1 c hc,
      by show atlasCoord Oa.phiY (ha.fInv (j, f1PhaseToContact (q.1, c • q.2))) i ∈ ha.Vsrc i
         rw [h4hb_p2c_smul hc]; exact hq.2⟩,
    fun q hq => (hCph q hq).continuousWithinAt,
    fun q hq c hc => (h4hb_dtgt_conic hOa hOb i j).2 q hq.1 c hc⟩

private lemma h4hb_p1p1_invol (σ τ : Bool × Bool) (q : ℂ × ℂ) :
    p1p1Coord τ σ (p1p1Coord σ τ q) = q := by
  rcases σ with ⟨s1, s2⟩; rcases τ with ⟨t1, t2⟩; rcases q with ⟨z1, z2⟩
  cases s1 <;> cases t1 <;> cases s2 <;> cases t2 <;> simp [p1p1Coord, p1FactorCoord]

private lemma h4hb_p1p1_comp (σ τ υ : Bool × Bool) (q : ℂ × ℂ) :
    p1p1Coord τ υ (p1p1Coord σ τ q) = p1p1Coord σ υ q := by
  rcases σ with ⟨s1, s2⟩; rcases τ with ⟨t1, t2⟩; rcases υ with ⟨u1, u2⟩; rcases q with ⟨z1, z2⟩
  cases s1 <;> cases t1 <;> cases u1 <;> cases s2 <;> cases t2 <;> cases u2 <;> simp [p1p1Coord, p1FactorCoord]

private lemma h4hb_p1p1_same {σ τ : Bool × Bool} {q : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := by
  constructor
  · by_cases h : σ.1 = τ.1
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩
  · by_cases h : σ.2 = τ.2
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h2 h, by simp [p1p1Coord, p1FactorCoord, h]⟩

private lemma h4hb_p1p1_of_same {σ τ : Bool × Bool} {q1 q2 : ℂ × ℂ}
    (h : P1P1Same σ.1 σ.2 q1 τ.1 τ.2 q2) :
    (σ.1 ≠ τ.1 → q1.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → q1.2 ≠ 0) ∧ q2 = p1p1Coord σ τ q1 := by
  have h1 : (σ.1 ≠ τ.1 → q1.1 ≠ 0) ∧ q2.1 = (p1p1Coord σ τ q1).1 := by
    rcases h.1 with ⟨heq, hq⟩ | ⟨hne, hnz, hq⟩
    · exact ⟨fun hne => (hne heq).elim, by simp [p1p1Coord, p1FactorCoord, heq, hq]⟩
    · exact ⟨fun _ => hnz, by simp [p1p1Coord, p1FactorCoord, hne, hq]⟩
  have h2 : (σ.2 ≠ τ.2 → q1.2 ≠ 0) ∧ q2.2 = (p1p1Coord σ τ q1).2 := by
    rcases h.2 with ⟨heq, hq⟩ | ⟨hne, hnz, hq⟩
    · exact ⟨fun hne => (hne heq).elim, by simp [p1p1Coord, p1FactorCoord, heq, hq]⟩
    · exact ⟨fun _ => hnz, by simp [p1p1Coord, p1FactorCoord, hne, hq]⟩
  exact ⟨h1.1, h2.1, Prod.ext h1.2 h2.2⟩

private lemma h4hb_p1p1_contOn (σ τ : Bool × Bool) :
    ContinuousOn (p1p1Coord σ τ) {q : ℂ × ℂ | (σ.1 ≠ τ.1 → q.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → q.2 ≠ 0)} := by
  refine ContinuousOn.prodMk ?_ ?_
  · by_cases h : σ.1 = τ.1
    · exact continuous_fst.continuousOn.congr fun q _ => by simp [p1FactorCoord, h]
    · exact (continuous_fst.continuousOn.inv₀ fun q hq => hq.1 h).congr fun q _ => by simp [p1FactorCoord, h]
  · by_cases h : σ.2 = τ.2
    · exact continuous_snd.continuousOn.congr fun q _ => by simp [p1FactorCoord, h]
    · exact (continuous_snd.continuousOn.inv₀ fun q hq => hq.2 h).congr fun q _ => by simp [p1FactorCoord, h]

private lemma h4hb_p1p1_open (σ τ : Bool × Bool) :
    IsOpen {q : ℂ × ℂ | (σ.1 ≠ τ.1 → q.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → q.2 ≠ 0)} := by
  have hEq : {q : ℂ × ℂ | (σ.1 ≠ τ.1 → q.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → q.2 ≠ 0)} =
      (if σ.1 = τ.1 then Set.univ else (Prod.fst : ℂ × ℂ → ℂ) ⁻¹' ({(0 : ℂ)}ᶜ)) ∩
      (if σ.2 = τ.2 then Set.univ else (Prod.snd : ℂ × ℂ → ℂ) ⁻¹' ({(0 : ℂ)}ᶜ)) :=
    Set.ext fun q => by by_cases h1 : σ.1 = τ.1 <;> by_cases h2 : σ.2 = τ.2 <;> simp [h1, h2]
  rw [hEq]
  refine IsOpen.inter ?_ ?_
  · split_ifs
    · exact isOpen_univ
    · exact (isClosed_singleton (x := (0 : ℂ))).isOpen_compl.preimage continuous_fst
  · split_ifs
    · exact isOpen_univ
    · exact (isClosed_singleton (x := (0 : ℂ))).isOpen_compl.preimage continuous_snd

private lemma h4hb_bool_quad_nv {s1 t1 s2 t2 : Bool} {z : ℂ}
    (h1 : s1 ≠ t1 → z ≠ 0) (h2 : s1 ≠ s2 → z ≠ 0) (h3 : s2 ≠ t2 → (if s1 = s2 then z else z⁻¹) ≠ 0) :
    let z' := if s1 = t1 then z else z⁻¹
    (t1 ≠ s2 → z' ≠ 0) ∧ (t1 ≠ t2 → z' ≠ 0) ∧ (t2 ≠ s2 → (if t1 = t2 then z' else z'⁻¹) ≠ 0) := by
  cases s1 <;> cases t1 <;> cases s2 <;> cases t2 <;> simp_all

private lemma h4hb_modEq_symm {W : Set ((ℂ × ℂ) × ℂ)} {m1 m2 : OpModSec}
    (h : opModEqOn W m1 m2) : opModEqOn W m2 m1 := fun d x hx => (h d x hx).symm

private lemma h4hb_modEq_trans {W : Set ((ℂ × ℂ) × ℂ)} {m1 m2 m3 : OpModSec}
    (h1 : opModEqOn W m1 m2) (h2 : opModEqOn W m2 m3) : opModEqOn W m1 m3 :=
  fun d x hx => (h1 d x hx).trans (h2 d x hx)

private lemma h4hb_opModAdd_an {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {m1 m2 : OpModSec}
    (h1 : opModIsAnalytic d W m1) (h2 : opModIsAnalytic d W m2) :
    opModIsAnalytic d W (opModAdd m1 m2) := by
  refine ⟨fun k hk x hx => by simp [opModAdd, h1.1 k hk x hx, h2.1 k hk x hx],
    h1.2.1, h1.2.2.1, h1.2.2.2.1, fun r => ?_, fun K hK hKW => ?_⟩
  · refine ⟨?_, fun qt hqt c hc => ?_⟩
    · change AnalyticOnNhd ℂ (fun qt => h3ModPiece (opModToH3Form d m1) r qt + h3ModPiece (opModToH3Form d m2) r qt) (opModToH3Set W)
      exact (h1.2.2.2.2.1 r).1.add (h2.2.2.2.2.1 r).1
    · have e1 := (h1.2.2.2.2.1 r).2 qt hqt c hc
      have e2 := (h2.2.2.2.2.1 r).2 qt hqt c hc
      dsimp only [h3ModPiece, opModToH3Form] at e1 e2 ⊢
      change m1 (d - r) (qt.1 0, qt.1 1) (c * qt.2) + m2 (d - r) (qt.1 0, qt.1 1) (c * qt.2) =
          c ^ (d - (r : ℤ)) * (m1 (d - r) (qt.1 0, qt.1 1) qt.2 + m2 (d - r) (qt.1 0, qt.1 1) qt.2)
      rw [e1, e2, mul_add]
  · rcases h1.2.2.2.2.2 K hK hKW with ⟨M1, A1, hM1, hA1, hB1⟩
    rcases h2.2.2.2.2.2 K hK hKW with ⟨M2, A2, hM2, hA2, hB2⟩
    refine ⟨M1 + M2, max A1 A2, add_nonneg hM1 hM2, lt_max_of_lt_left hA1, fun r qt hqt => ?_⟩
    have hPow1 : A1 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ (le_of_lt hA1) (le_max_left _ _) r
    have hPow2 : A2 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ (le_of_lt hA2) (le_max_right _ _) r
    have hFac : (0 : ℝ) ≤ (r.factorial : ℝ) := Nat.cast_nonneg _
    calc ‖opModToH3Form d (opModAdd m1 m2) r qt.1 qt.2‖
        = ‖opModToH3Form d m1 r qt.1 qt.2 + opModToH3Form d m2 r qt.1 qt.2‖ := rfl
      _ ≤ ‖opModToH3Form d m1 r qt.1 qt.2‖ + ‖opModToH3Form d m2 r qt.1 qt.2‖ := norm_add_le _ _
      _ ≤ M1 * A1 ^ r * (r.factorial : ℝ) + M2 * A2 ^ r * (r.factorial : ℝ) := add_le_add (hB1 r qt hqt) (hB2 r qt hqt)
      _ ≤ M1 * (max A1 A2) ^ r * (r.factorial : ℝ) + M2 * (max A1 A2) ^ r * (r.factorial : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow1 hM1) hFac)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow2 hM2) hFac)
      _ = (M1 + M2) * (max A1 A2) ^ r * (r.factorial : ℝ) := by ring

private lemma h4hb_opModSmul_an {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {c : ℂ} {m : OpModSec}
    (h : opModIsAnalytic d W m) :
    opModIsAnalytic d W (opModSmul c m) := by
  refine ⟨fun k hk x hx => by simp [opModSmul, h.1 k hk x hx],
    h.2.1, h.2.2.1, h.2.2.2.1, fun r => ?_, fun K hK hKW => ?_⟩
  · refine ⟨?_, fun qt hqt c0 hc0 => ?_⟩
    · change AnalyticOnNhd ℂ (fun qt => c * h3ModPiece (opModToH3Form d m) r qt) (opModToH3Set W)
      exact (analyticOnNhd_const (v := c)).mul (h.2.2.2.2.1 r).1
    · have e1 := (h.2.2.2.2.1 r).2 qt hqt c0 hc0
      dsimp only [h3ModPiece, opModToH3Form] at e1 ⊢
      change c * m (d - r) (qt.1 0, qt.1 1) (c0 * qt.2) = c0 ^ (d - (r : ℤ)) * (c * m (d - r) (qt.1 0, qt.1 1) qt.2)
      rw [e1]; ring
  · rcases h.2.2.2.2.2 K hK hKW with ⟨M, A, hM, hA, hB⟩
    refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg _) hM, hA, fun r qt hqt => ?_⟩
    calc ‖opModToH3Form d (opModSmul c m) r qt.1 qt.2‖
        = ‖c * opModToH3Form d m r qt.1 qt.2‖ := rfl
      _ = ‖c‖ * ‖opModToH3Form d m r qt.1 qt.2‖ := norm_mul _ _
      _ ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) := mul_le_mul_of_nonneg_left (hB r qt hqt) (norm_nonneg _)
      _ = (‖c‖ * M) * A ^ r * (r.factorial : ℝ) := by ring

private lemma h4hb_symp_invol {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) {i j : ι} {q : F1PhasePt} (hq : q ∈ O.OOp i j) :
    f1ContactSymplect (O.phiY j i) (O.cY j i) (f1ContactSymplect (O.phiY i j) (O.cY i j) q) = q := by
  have hAt := h4hb_at hO; have hLb := h4hb_lb hO
  have hq0 : q.2 0 ≠ 0 := (h4hb_uop hO i).1 ((hO.1.2.1 i j).2.2 hq)
  have hy : f1PhaseToContact q ∈ O.OY i j := (h4hb_oop hO i j).1 hq
  have hc1 : O.cY i j (f1PhaseToContact q) ≠ 0 := h4hb_c_ne hAt hLb hy
  have hP := h4hb_symp_p2c (Φ := O.phiY i j) hc1 hq0
  have hCoc := hLb.2.2 i j i (f1PhaseToContact q) hy (hAt.2.2.2.2.1 i j hy)
  rw [hLb.2.1 i _ ((hAt.2.1 i j).2 hy)] at hCoc
  have hScale : (O.cY j i (O.phiY i j (f1PhaseToContact q)))⁻¹ * ((O.cY i j (f1PhaseToContact q))⁻¹ * q.2 0) = q.2 0 := by
    rw [← mul_assoc, ← mul_inv, hCoc, inv_one, one_mul]
  have hPhi : O.phiY j i (O.phiY i j (f1PhaseToContact q)) = f1PhaseToContact q := hAt.2.2.2.2.2.1 i j _ hy
  have hL0 : (f1ContactSymplect (O.phiY i j) (O.cY i j) q).2 0 = (O.cY i j (f1PhaseToContact q))⁻¹ * q.2 0 := rfl
  change f1ContactToPhase (O.phiY j i (f1PhaseToContact (f1ContactSymplect (O.phiY i j) (O.cY i j) q)))
      ((O.cY j i (f1PhaseToContact (f1ContactSymplect (O.phiY i j) (O.cY i j) q)))⁻¹ *
        (f1ContactSymplect (O.phiY i j) (O.cY i j) q).2 0) = q
  rw [hP, hL0, hPhi, hScale]
  refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
  · fin_cases a <;> simp [f1ContactToPhase, f1PhaseToContact]
  · fin_cases a <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq0]

private lemma h4hb_pullback_open_conic (σ τ : Bool × Bool) {W : Set ((ℂ × ℂ) × ℂ)}
    (hWo : IsOpen W) (hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) :
    let W' : Set ((ℂ × ℂ) × ℂ) :=
      {pt | (σ.1 ≠ τ.1 → pt.1.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → pt.1.2 ≠ 0) ∧ (p1p1Coord σ τ pt.1, pt.2) ∈ W}
    IsOpen W' ∧ (∀ pt ∈ W', pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W') := by
  intro W'
  have hD : IsOpen {pt : (ℂ × ℂ) × ℂ | (σ.1 ≠ τ.1 → pt.1.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → pt.1.2 ≠ 0)} :=
    (h4hb_p1p1_open σ τ).preimage continuous_fst
  have hC : ContinuousOn (fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord σ τ pt.1, pt.2))
      {pt | (σ.1 ≠ τ.1 → pt.1.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → pt.1.2 ≠ 0)} :=
    ((h4hb_p1p1_contOn σ τ).comp continuous_fst.continuousOn fun _ h => h).prodMk continuous_snd.continuousOn
  refine ⟨by
      convert hC.isOpen_inter_preimage hD hWo using 1
      ext pt; dsimp only [W']; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]; tauto,
    fun pt hpt => ⟨(hWc _ hpt.2.2).1, fun c hc => ⟨hpt.1, hpt.2.1, (hWc _ hpt.2.2).2 c hc⟩⟩⟩

private lemma h4hb_ref_coord_eq {Lam : ℂ} {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple α} {ref : α → ι} {x0 : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hNear : h4IsOpRefinementNear O O' ref x0)
    {a b : Bool} {z : ℂ × ℂ} {u : α} (hu : AtlasInChart O'.OY (O'.Q x0 a b z) u) :
    AtlasInChart O.OY (O.Q x0 a b z) (ref u) ∧
    atlasCoord O.phiY (O.Q x0 a b z) (ref u) = atlasCoord O'.phiY (O'.Q x0 a b z) u := by
  have hS := h4hb_same_symm (h4hb_at hO) ((hNear.self_of_nhds.1 a b z).2 u hu).1
  exact ⟨hS.1, hS.2⟩

private lemma h4hb_ref_transition_coord {Lam : ℂ} {ι α γ : Type} [Fintype α] [Fintype γ]
    {O : IndependentOperatorTuple ι} {O_B : IndependentOperatorTuple γ} {O_C : IndependentOperatorTuple α}
    {rB : γ → ι} {rC : α → ι} {pB : α → γ} {x0 : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O)
    (hNearB : h4IsOpRefinementNear O O_B rB x0) (hNearC : h4IsOpRefinementNear O O_C rC x0)
    {a b : Bool} {z : ℂ × ℂ} {u : α}
    (huC : AtlasInChart O_C.OY (O_C.Q x0 a b z) u) (huB : AtlasInChart O_B.OY (O_B.Q x0 a b z) (pB u)) :
    atlasCoord O_B.phiY (O_B.Q x0 a b z) (pB u) =
      O.phiY (rC u) (rB (pB u)) (atlasCoord O_C.phiY (O_C.Q x0 a b z) u) := by
  have hS1 := ((hNearC.self_of_nhds.1 a b z).2 u huC).1
  have hS2 := ((hNearB.self_of_nhds.1 a b z).2 (pB u) huB).1
  exact (h4hb_same_trans (h4hb_at hO) hS1 (h4hb_same_symm (h4hb_at hO) hS2)).2.symm

private lemma h4hb_y2B_same {Lam : ℂ} {ι κ γ δ : Type} {m n : ℕ}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1_B : IndependentOperatorTuple γ} {O2_B : IndependentOperatorTuple δ}
    {O1_C : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {r1B : γ → ι} {r2B : δ → κ} {r1C : Fin m → ι} {r2C : Fin n → κ}
    {p1B : Fin m → γ} {p2B : Fin n → δ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {hB : CalibratedAffineHom γ δ} {h2C : CalibratedAffineHom (Fin m) (Fin n)} {A : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1B : IsIndependentOperatorObjectV2 Lam O1_B) (hO2B : IsIndependentOperatorObjectV2 Lam O2_B)
    (hO1C : IsIndependentOperatorObjectV2 Lam O1_C) (hO2C : IsIndependentOperatorObjectV2 Lam O2_C)
    (hArrB : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_B) (opToCalibratedAffine O2_B) rho E phi psi hB A)
    (hArr2C : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C) rho E phi psi h2C A)
    (hO1C_sub : ∀ a, O1_C.UY a ⊆ O1.OY (r1C a) (r1B (p1B a)) ∧
      Set.MapsTo (O1.phiY (r1C a) (r1B (p1B a))) (O1_C.UY a) (O1_B.UY (p1B a) ∩ hB.Vsrc (p1B a)))
    (hO2C_sub : ∀ b, O2_C.UY b ⊆ O2.OY (r2C b) (r2B (p2B b)) ∧
      Set.MapsTo (O2.phiY (r2C b) (r2B (p2B b))) (O2_C.UY b) (O2_B.UY (p2B b)))
    (hPhase3 : ∀ u v, Set.MapsTo (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))))
        (opCompDtgt O1_C O2_C h2C u v) (opCompDtgt O1_B O2_B hB (p1B u) (p2B v)) ∧
      ∀ q ∈ opCompDtgt O1_C O2_C h2C u v,
        opCompPhaseMap O1_B hB (p1B u) (p2B v)
          (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))) q) =
          f1ContactSymplect (O1.phiY (r1C u) (r1B (p1B u))) (O1.cY (r1C u) (r1B (p1B u)))
            (opCompPhaseMap O1_C h2C u v q) ∧
        opCompPhaseMap O1_C h2C u v q =
          f1ContactSymplect (O1.phiY (r1B (p1B u)) (r1C u)) (O1.cY (r1B (p1B u)) (r1C u))
            (opCompPhaseMap O1_B hB (p1B u) (p2B v)
              (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))) q)))
    {i : Fin m} {j : Fin n} {y1 : P9Pt} {t0 : ℂ}
    (hy1U : y1 ∈ O1_C.UY i) (hy1V : y1 ∈ h2C.Vsrc i)
    (hfIn : AtlasInChart O2_C.OY (h2C.f (i, y1)) j) (ht0 : t0 ≠ 0)
    (hDtgtC : f1ContactToPhase (atlasCoord O2_C.phiY (h2C.f (i, y1)) j) t0 ∈ opCompDtgt O1_C O2_C h2C i j) :
    AtlasSame O2_B.OY O2_B.phiY
      (hB.f (p1B i, O1.phiY (r1C i) (r1B (p1B i)) y1))
      (p2B j, O2.phiY (r2C j) (r2B (p2B j)) (atlasCoord O2_C.phiY (h2C.f (i, y1)) j)) := by
  have hAt1 := h4hb_at hO1; have hLb1 := h4hb_lb hO1
  have hAt2 := h4hb_at hO2; have hLb2 := h4hb_lb hO2
  have hAt2B := h4hb_at hO2B
  set y2 := atlasCoord O2_C.phiY (h2C.f (i, y1)) j
  have hU2C : y2 ∈ O2_C.UY j := (h4hb_in_mem (h4hb_at hO2C) hfIn).2
  have hqB := (hPhase3 i j).1 hDtgtC
  have hPh := (hPhase3 i j).2 _ hDtgtC
  have hc_uv := h4hb_c_ne hAt2 hLb2 ((hO2C_sub j).1 hU2C)
  have hP2cB : f1PhaseToContact (f1ContactSymplect (O2.phiY (r2C j) (r2B (p2B j))) (O2.cY (r2C j) (r2B (p2B j)))
      (f1ContactToPhase y2 t0)) = O2.phiY (r2C j) (r2B (p2B j)) y2 := by
    rw [h4hb_symp_p2c (Φ := O2.phiY (r2C j) (r2B (p2B j))) (by rw [h4hb_recovers _ ht0]; exact hc_uv) ht0,
      h4hb_recovers _ ht0]
  have hPhC_p2c : f1PhaseToContact (opCompPhaseMap O1_C h2C i j (f1ContactToPhase y2 t0)) = y1 := by
    have hMpF : AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY h2C.Vsrc h2C.f (i, y1) (j, y2) :=
      ⟨_, h4hb_same_refl (h4hb_at hO1C) hy1U, hy1V, h4hb_in_same_coord hfIn⟩
    have hInv := h4hb_mapsTo_eval (h4hb_at hO1C) hArr2C.2.2.2.2.2.2.2.1.1
      (by have := hDtgtC.2.1; rwa [h4hb_recovers y2 ht0] at this) (hArr2C.2.2.2.2.2.2.2.2.1 _ _ hMpF)
    rw [h4hb_opCompPhaseMap_p2c ((h4hb_uop hO1C i).1 hDtgtC.2.2.2), h4hb_recovers y2 ht0]
    exact hInv.2
  have hY1_rec : atlasCoord O1_B.phiY (hB.fInv (p2B j, O2.phiY (r2C j) (r2B (p2B j)) y2)) (p1B i) =
      O1.phiY (r1C i) (r1B (p1B i)) y1 := by
    have h1 := h4hb_opCompPhaseMap_p2c ((h4hb_uop hO1B (p1B i)).1 hqB.2.2.2)
    have h2 : f1PhaseToContact (opCompPhaseMap O1_B hB (p1B i) (p2B j)
        (f1ContactSymplect (O2.phiY (r2C j) (r2B (p2B j))) (O2.cY (r2C j) (r2B (p2B j))) (f1ContactToPhase y2 t0))) =
        O1.phiY (r1C i) (r1B (p1B i)) y1 := by
      rw [hPh.1, h4hb_symp_p2c (Φ := O1.phiY (r1C i) (r1B (p1B i)))
        (by rw [hPhC_p2c]; exact h4hb_c_ne hAt1 hLb1 ((hO1C_sub i).1 hy1U))
        ((h4hb_uop hO1C i).1 hDtgtC.2.2.2), hPhC_p2c]
    rw [h2, hP2cB] at h1; exact h1.symm
  have hMpB_inv : AtlasMapsTo O2_B.OY O2_B.phiY O1_B.OY O1_B.phiY hB.Vtgt hB.fInv
      (p2B j, O2.phiY (r2C j) (r2B (p2B j)) y2) (p1B i, O1.phiY (r1C i) (r1B (p1B i)) y1) :=
    ⟨_, h4hb_same_refl hAt2B ((hO2C_sub j).2 hU2C), by rw [← hP2cB]; exact hqB.2.1,
     ⟨by rw [← hP2cB]; exact hqB.2.2.1, hY1_rec⟩⟩
  exact h4hb_mapsTo_eval hAt2B hArrB.2.2.2.2.2.2.1.1 ((hO1C_sub i).2 hy1U).2
    (hArrB.2.2.2.2.2.2.2.2.2.1 _ _ hMpB_inv)

private lemma h4hb_map_CtoB {Lam : ℂ} {ι κ γ δ : Type} {m n : ℕ} [Fintype γ] [Fintype δ]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1_B : IndependentOperatorTuple γ} {O2_B : IndependentOperatorTuple δ}
    {O1_C : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {r1B : γ → ι} {r2B : δ → κ} {r1C : Fin m → ι} {r2C : Fin n → κ}
    {p1B : Fin m → γ} {p2B : Fin n → δ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {hB : CalibratedAffineHom γ δ} {h2C : CalibratedAffineHom (Fin m) (Fin n)} {A : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1B : IsIndependentOperatorObjectV2 Lam O1_B) (hO2B : IsIndependentOperatorObjectV2 Lam O2_B)
    (hO1C : IsIndependentOperatorObjectV2 Lam O1_C) (hO2C : IsIndependentOperatorObjectV2 Lam O2_C)
    (hNear1B : h4IsOpRefinementNear O1 O1_B r1B 0) (hNear2B : h4IsOpRefinementNear O2 O2_B r2B (hB.base 0))
    (hNear1C : h4IsOpRefinementNear O1 O1_C r1C 0) (hNear2C : h4IsOpRefinementNear O2 O2_C r2C (hB.base 0))
    (hArrB : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_B) (opToCalibratedAffine O2_B) rho E phi psi hB A)
    (hArr2C : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C) rho E phi psi h2C A)
    (hO1C_sub : ∀ a, O1_C.UY a ⊆ O1.OY (r1C a) (r1B (p1B a)) ∧
      Set.MapsTo (O1.phiY (r1C a) (r1B (p1B a))) (O1_C.UY a) (O1_B.UY (p1B a) ∩ hB.Vsrc (p1B a)))
    (hO2C_sub : ∀ b, O2_C.UY b ⊆ O2.OY (r2C b) (r2B (p2B b)) ∧
      Set.MapsTo (O2.phiY (r2C b) (r2B (p2B b))) (O2_C.UY b) (O2_B.UY (p2B b)))
    (hPhase3 : ∀ u v, Set.MapsTo (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))))
        (opCompDtgt O1_C O2_C h2C u v) (opCompDtgt O1_B O2_B hB (p1B u) (p2B v)) ∧
      ∀ q ∈ opCompDtgt O1_C O2_C h2C u v,
        opCompPhaseMap O1_B hB (p1B u) (p2B v)
          (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))) q) =
          f1ContactSymplect (O1.phiY (r1C u) (r1B (p1B u))) (O1.cY (r1C u) (r1B (p1B u)))
            (opCompPhaseMap O1_C h2C u v q) ∧
        opCompPhaseMap O1_C h2C u v q =
          f1ContactSymplect (O1.phiY (r1B (p1B u)) (r1C u)) (O1.cY (r1B (p1B u)) (r1C u))
            (opCompPhaseMap O1_B hB (p1B u) (p2B v)
              (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))) q)))
    (hO1C_toB : ∀ a b z u, AtlasInChart O1_C.OY (O1_C.Q 0 a b z) u → AtlasInChart O1_B.OY (O1_B.Q 0 a b z) (p1B u))
    (hO2C_toB : ∀ a b z v, AtlasInChart O2_C.OY (O2_C.Q (hB.base 0) a b z) v →
      AtlasInChart O2_B.OY (O2_B.Q (hB.base 0) a b z) (p2B v))
    (i : Fin m) (j : Fin n) (a1 b1 a2 b2 : Bool) (q1 q2 : ℂ × ℂ) (t0 : ℂ) (ht0 : t0 ≠ 0)
    (hiC : AtlasInChart O1_C.OY (O1_C.Q 0 a1 b1 q1) i)
    (hyV : atlasCoord O1_C.phiY (O1_C.Q 0 a1 b1 q1) i ∈ h2C.Vsrc i)
    (hjC : AtlasInChart O2_C.OY (O2_C.Q (hB.base 0) a2 b2 q2) j)
    (hDtgt : f1ContactToPhase (atlasCoord O2_C.phiY (O2_C.Q (hB.base 0) a2 b2 q2) j) t0 ∈ opCompDtgt O1_C O2_C h2C i j)
    (hMp : AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY h2C.Vsrc h2C.f
      (O1_C.Q 0 a1 b1 q1) (O2_C.Q (hB.base 0) a2 b2 q2)) :
    AtlasMapsTo O1_B.OY O1_B.phiY O2_B.OY O2_B.phiY hB.Vsrc hB.f
      (O1_B.Q 0 a1 b1 q1) (O2_B.Q (hB.base 0) a2 b2 q2) := by
  have hAt2B := h4hb_at hO2B
  have hiB := hO1C_toB a1 b1 q1 i hiC
  have hjB := hO2C_toB a2 b2 q2 j hjC
  have hSf := h4hb_mapsTo_eval (h4hb_at hO2C) hArr2C.2.2.2.2.2.2.1.1 hyV
    (h4hb_mapsTo_congr (h4hb_at hO1C) (h4hb_at hO2C) (h4hb_in_same_coord hiC)
      (h4hb_in_same_coord hjC) hMp)
  have hSf2 : atlasCoord O2_C.phiY (h2C.f (i, atlasCoord O1_C.phiY (O1_C.Q 0 a1 b1 q1) i)) j =
      atlasCoord O2_C.phiY (O2_C.Q (hB.base 0) a2 b2 q2) j := hSf.2
  have hSameB := h4hb_y2B_same hO1 hO2 hO1B hO2B hO1C hO2C hArrB hArr2C hO1C_sub hO2C_sub hPhase3
    (h4hb_in_mem (h4hb_at hO1C) hiC).2 hyV hSf.1 ht0 (by rw [hSf2]; exact hDtgt)
  have hEq1 := h4hb_ref_transition_coord hO1 hNear1B hNear1C hiC hiB
  have hEq2 := h4hb_ref_transition_coord hO2 hNear2B hNear2C hjC hjB
  refine ⟨(p1B i, atlasCoord O1_B.phiY (O1_B.Q 0 a1 b1 q1) (p1B i)),
    h4hb_in_same_coord hiB, by rw [hEq1]; exact ((hO1C_sub i).2 (h4hb_in_mem (h4hb_at hO1C) hiC).2).2,
    h4hb_same_trans hAt2B (by rw [hEq1, hEq2, ← hSf2]; exact hSameB)
      (h4hb_same_symm hAt2B (h4hb_in_same_coord hjB))⟩

private lemma h4hb_dsrc_B {Lam : ℂ} {ι κ γ δ : Type} {m n : ℕ} [Fintype γ] [Fintype δ]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1_B : IndependentOperatorTuple γ} {O2_B : IndependentOperatorTuple δ}
    {O1_C : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {r1B : γ → ι} {r2B : δ → κ} {r1C : Fin m → ι} {r2C : Fin n → κ}
    {p1B : Fin m → γ} {p2B : Fin n → δ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {hB : CalibratedAffineHom γ δ} {h2C : CalibratedAffineHom (Fin m) (Fin n)} {A : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1B : IsIndependentOperatorObjectV2 Lam O1_B) (hO2B : IsIndependentOperatorObjectV2 Lam O2_B)
    (hO1C : IsIndependentOperatorObjectV2 Lam O1_C) (hO2C : IsIndependentOperatorObjectV2 Lam O2_C)
    (hRef1B : IsOpFiniteRefinementV2 O1 O1_B r1B) (hRef1C : IsOpFiniteRefinementV2 O1 O1_C r1C)
    (hSky1B : h4HasLocalSkyModuleDataV1 O1_B 0) (hSky1C : h4HasLocalSkyModuleDataV1 O1_C 0)
    (hNear1B : h4IsOpRefinementNear O1 O1_B r1B 0) (hNear1C : h4IsOpRefinementNear O1 O1_C r1C 0)
    (hArrB : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_B) (opToCalibratedAffine O2_B) rho E phi psi hB A)
    (hArr2C : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C) rho E phi psi h2C A)
    (hO1C_sub : ∀ a, O1_C.UY a ⊆ O1.OY (r1C a) (r1B (p1B a)) ∧
      Set.MapsTo (O1.phiY (r1C a) (r1B (p1B a))) (O1_C.UY a) (O1_B.UY (p1B a) ∩ hB.Vsrc (p1B a)))
    (hO2C_sub : ∀ b, O2_C.UY b ⊆ O2.OY (r2C b) (r2B (p2B b)) ∧
      Set.MapsTo (O2.phiY (r2C b) (r2B (p2B b))) (O2_C.UY b) (O2_B.UY (p2B b)))
    (hPhase3 : ∀ u v, Set.MapsTo (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))))
        (opCompDtgt O1_C O2_C h2C u v) (opCompDtgt O1_B O2_B hB (p1B u) (p2B v)) ∧
      ∀ q ∈ opCompDtgt O1_C O2_C h2C u v,
        opCompPhaseMap O1_B hB (p1B u) (p2B v)
          (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))) q) =
          f1ContactSymplect (O1.phiY (r1C u) (r1B (p1B u))) (O1.cY (r1C u) (r1B (p1B u)))
            (opCompPhaseMap O1_C h2C u v q) ∧
        opCompPhaseMap O1_C h2C u v q =
          f1ContactSymplect (O1.phiY (r1B (p1B u)) (r1C u)) (O1.cY (r1B (p1B u)) (r1C u))
            (opCompPhaseMap O1_B hB (p1B u) (p2B v)
              (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))) q)))
    (hO1C_toB : ∀ a b z u, AtlasInChart O1_C.OY (O1_C.Q 0 a b z) u → AtlasInChart O1_B.OY (O1_B.Q 0 a b z) (p1B u))
    (hMod1NV : ∀ u, ∀ pt ∈ O1_C.modDom 0 u,
      ((O1_C.modPatch u).1 ≠ (O1_B.modPatch (p1B u)).1 → pt.1.1 ≠ 0) ∧
      ((O1_C.modPatch u).2 ≠ (O1_B.modPatch (p1B u)).2 → pt.1.2 ≠ 0))
    (i : Fin m) (j : Fin n) {pt : (ℂ × ℂ) × ℂ} (hD : pt ∈ opCompModDsrc O1_C O2_C h2C i j) :
    (p1p1Coord (O1.modPatch (r1C i)) (O1.modPatch (r1B (p1B i))) pt.1, pt.2) ∈
      opCompModDsrc O1_B O2_B hB (p1B i) (p2B j) := by
  have hAt1B := h4hb_at hO1B; have hAt2 := h4hb_at hO2; have hLb2 := h4hb_lb hO2
  have hMod1B := h4hb_modAt hSky1B; have hMod1C := h4hb_modAt hSky1C
  have hPs := (hRef1C.1 i).1; have hPt := (hRef1B.1 (p1B i)).1
  have hNV := hMod1NV i pt hD.1; rw [hPs, hPt] at hNV
  have hiC : AtlasInChart O1_C.OY (O1_C.Q 0 (O1.modPatch (r1C i)).1 (O1.modPatch (r1C i)).2 pt.1) i := by
    rw [← hPs]; exact hD.2.1
  have hiB0 := hO1C_toB _ _ _ i hiC
  have hSame1B := (h4hb_skyAt hSky1B).1 _ _ _ _ _ _ (h4hb_p1p1_same hNV.1 hNV.2)
  have hiB := (h4hb_same_trans hAt1B (h4hb_same_symm hAt1B hSame1B) (h4hb_in_same_coord hiB0)).1
  have hCoord1B : atlasCoord O1_B.phiY (O1_B.Q 0 (O1.modPatch (r1B (p1B i))).1 (O1.modPatch (r1B (p1B i))).2
      (p1p1Coord (O1.modPatch (r1C i)) (O1.modPatch (r1B (p1B i))) pt.1)) (p1B i) =
      O1.phiY (r1C i) (r1B (p1B i)) (atlasCoord O1_C.phiY (O1_C.Q 0 (O1.modPatch (r1C i)).1 (O1.modPatch (r1C i)).2 pt.1) i) := by
    rw [← h4hb_ref_transition_coord hO1 hNear1B hNear1C hiC hiB0]
    exact (h4hb_same_trans hAt1B (h4hb_same_symm hAt1B hSame1B) (h4hb_in_same_coord hiB0)).2
  have hy1V : atlasCoord O1_C.phiY (O1_C.Q 0 (O1.modPatch (r1C i)).1 (O1.modPatch (r1C i)).2 pt.1) i ∈ h2C.Vsrc i := by
    simpa [hPs] using hD.2.2.1
  have hfIn : AtlasInChart O2_C.OY (h2C.f (i, atlasCoord O1_C.phiY (O1_C.Q 0 (O1.modPatch (r1C i)).1 (O1.modPatch (r1C i)).2 pt.1) i)) j := by
    simpa [hPs] using hD.2.2.2.1
  have ht0 : pt.2 ≠ 0 := ((hMod1C.1 i).2 pt hD.1).1
  have huC : h2C.unit i j (atlasCoord O1_C.phiY (O1_C.Q 0 (O1.modPatch (r1C i)).1 (O1.modPatch (r1C i)).2 pt.1) i) ≠ 0 :=
    (hArr2C.2.2.2.2.2.2.2.2.2.2.2.1 i _ j hy1V hfIn).1
  have hDtgtC_sc : f1ContactToPhase (atlasCoord O2_C.phiY (h2C.f (i, atlasCoord O1_C.phiY (O1_C.Q 0 (O1.modPatch (r1C i)).1 (O1.modPatch (r1C i)).2 pt.1) i)) j)
      ((h2C.unit i j (atlasCoord O1_C.phiY (O1_C.Q 0 (O1.modPatch (r1C i)).1 (O1.modPatch (r1C i)).2 pt.1) i))⁻¹ * pt.2) ∈
      opCompDtgt O1_C O2_C h2C i j := by simpa [hPs] using hD.2.2.2.2
  have hDtgtC : f1ContactToPhase (atlasCoord O2_C.phiY (h2C.f (i, atlasCoord O1_C.phiY (O1_C.Q 0 (O1.modPatch (r1C i)).1 (O1.modPatch (r1C i)).2 pt.1) i)) j) pt.2 ∈
      opCompDtgt O1_C O2_C h2C i j :=
    h4hb_conic_c2p_scale (h4hb_dtgt_conic hO1C hO2C i j).1 (mul_ne_zero (inv_ne_zero huC) ht0) ht0 hDtgtC_sc
  have hSameB := h4hb_y2B_same hO1 hO2 hO1B hO2B hO1C hO2C hArrB hArr2C hO1C_sub hO2C_sub hPhase3
    (h4hb_in_mem (h4hb_at hO1C) hiC).2 hy1V hfIn ht0 hDtgtC
  have hSameB2 : atlasCoord O2_B.phiY (hB.f (p1B i, O1.phiY (r1C i) (r1B (p1B i))
      (atlasCoord O1_C.phiY (O1_C.Q 0 (O1.modPatch (r1C i)).1 (O1.modPatch (r1C i)).2 pt.1) i))) (p2B j) =
      O2.phiY (r2C j) (r2B (p2B j)) (atlasCoord O2_C.phiY (h2C.f (i, atlasCoord O1_C.phiY (O1_C.Q 0 (O1.modPatch (r1C i)).1 (O1.modPatch (r1C i)).2 pt.1) i)) j) :=
    hSameB.2
  have huB : hB.unit (p1B i) (p2B j) (O1.phiY (r1C i) (r1B (p1B i))
      (atlasCoord O1_C.phiY (O1_C.Q 0 (O1.modPatch (r1C i)).1 (O1.modPatch (r1C i)).2 pt.1) i)) ≠ 0 :=
    (hArrB.2.2.2.2.2.2.2.2.2.2.2.1 (p1B i) _ (p2B j) ((hO1C_sub i).2 (h4hb_in_mem (h4hb_at hO1C) hiC).2).2 hSameB.1).1
  refine ⟨(hMod1B.2.1 (p1B i) _ _).mpr ⟨ht0, by rw [hPt]; exact hiB⟩, by rw [hPt]; exact hiB,
    by rw [hPt, hCoord1B]; exact ((hO1C_sub i).2 (h4hb_in_mem (h4hb_at hO1C) hiC).2).2,
    by rw [hPt, hCoord1B]; exact hSameB.1, ?_⟩
  rw [hPt, hCoord1B, hSameB2]
  exact h4hb_conic_c2p_scale (h4hb_dtgt_conic hO1B hO2B (p1B i) (p2B j)).1 ht0
    (mul_ne_zero (inv_ne_zero huB) ht0)
    (h4hb_c2p_symp_mem (h4hb_dtgt_conic hO1B hO2B (p1B i) (p2B j)).1
      (h4hb_c_ne hAt2 hLb2 ((hO2C_sub j).1 (h4hb_in_mem (h4hb_at hO2C) hfIn).2)) ht0 ((hPhase3 i j).1 hDtgtC))

private lemma h4hb_dtgt_B {Lam : ℂ} {ι κ γ δ : Type} {m n : ℕ} [Fintype γ] [Fintype δ]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1_B : IndependentOperatorTuple γ} {O2_B : IndependentOperatorTuple δ}
    {O1_C : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {r1B : γ → ι} {r2B : δ → κ} {r1C : Fin m → ι} {r2C : Fin n → κ}
    {p1B : Fin m → γ} {p2B : Fin n → δ}
    {hB : CalibratedAffineHom γ δ} {h2C : CalibratedAffineHom (Fin m) (Fin n)}
    (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1B : IsIndependentOperatorObjectV2 Lam O1_B) (hO2B : IsIndependentOperatorObjectV2 Lam O2_B)
    (hO2C : IsIndependentOperatorObjectV2 Lam O2_C)
    (hRef2B : IsOpFiniteRefinementV2 O2 O2_B r2B) (hRef2C : IsOpFiniteRefinementV2 O2 O2_C r2C)
    (hSky2B : h4HasLocalSkyModuleDataV1 O2_B (hB.base 0)) (hSky2C : h4HasLocalSkyModuleDataV1 O2_C (hB.base 0))
    (hNear2B : h4IsOpRefinementNear O2 O2_B r2B (hB.base 0)) (hNear2C : h4IsOpRefinementNear O2 O2_C r2C (hB.base 0))
    (hB2C : h2C.base = hB.base)
    (hO2C_sub : ∀ b, O2_C.UY b ⊆ O2.OY (r2C b) (r2B (p2B b)) ∧
      Set.MapsTo (O2.phiY (r2C b) (r2B (p2B b))) (O2_C.UY b) (O2_B.UY (p2B b)))
    (hPhase3 : ∀ u v, Set.MapsTo (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))))
        (opCompDtgt O1_C O2_C h2C u v) (opCompDtgt O1_B O2_B hB (p1B u) (p2B v)) ∧
      ∀ q ∈ opCompDtgt O1_C O2_C h2C u v,
        opCompPhaseMap O1_B hB (p1B u) (p2B v)
          (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))) q) =
          f1ContactSymplect (O1.phiY (r1C u) (r1B (p1B u))) (O1.cY (r1C u) (r1B (p1B u)))
            (opCompPhaseMap O1_C h2C u v q) ∧
        opCompPhaseMap O1_C h2C u v q =
          f1ContactSymplect (O1.phiY (r1B (p1B u)) (r1C u)) (O1.cY (r1B (p1B u)) (r1C u))
            (opCompPhaseMap O1_B hB (p1B u) (p2B v)
              (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))) q)))
    (hO2C_toB : ∀ a b z v, AtlasInChart O2_C.OY (O2_C.Q (hB.base 0) a b z) v →
      AtlasInChart O2_B.OY (O2_B.Q (hB.base 0) a b z) (p2B v))
    (hMod2NV : ∀ v, ∀ pt ∈ O2_C.modDom (hB.base 0) v,
      ((O2_C.modPatch v).1 ≠ (O2_B.modPatch (p2B v)).1 → pt.1.1 ≠ 0) ∧
      ((O2_C.modPatch v).2 ≠ (O2_B.modPatch (p2B v)).2 → pt.1.2 ≠ 0))
    (i : Fin m) (j : Fin n) {pt' : (ℂ × ℂ) × ℂ} (hD : pt' ∈ opCompModDtgt O1_C O2_C h2C i j) :
    (p1p1Coord (O2.modPatch (r2C j)) (O2.modPatch (r2B (p2B j))) pt'.1, pt'.2) ∈
      opCompModDtgt O1_B O2_B hB (p1B i) (p2B j) := by
  have hAt2 := h4hb_at hO2; have hLb2 := h4hb_lb hO2; have hAt2B := h4hb_at hO2B
  have hMod2B := h4hb_modAt hSky2B; have hMod2C := h4hb_modAt hSky2C
  dsimp only [opCompModDtgt] at hD; rw [hB2C] at hD
  have hPu := (hRef2C.1 j).1; have hPv := (hRef2B.1 (p2B j)).1
  have hNV := hMod2NV j pt' hD.1; rw [hPu, hPv] at hNV
  have hjC : AtlasInChart O2_C.OY (O2_C.Q (hB.base 0) (O2.modPatch (r2C j)).1 (O2.modPatch (r2C j)).2 pt'.1) j := by
    rw [← hPu]; exact hD.2.1
  have hjB0 := hO2C_toB _ _ _ j hjC
  have hSame2B := (h4hb_skyAt hSky2B).1 _ _ _ _ _ _ (h4hb_p1p1_same hNV.1 hNV.2)
  have hjB := (h4hb_same_trans hAt2B (h4hb_same_symm hAt2B hSame2B) (h4hb_in_same_coord hjB0)).1
  have hCoord2B : atlasCoord O2_B.phiY (O2_B.Q (hB.base 0) (O2.modPatch (r2B (p2B j))).1 (O2.modPatch (r2B (p2B j))).2
      (p1p1Coord (O2.modPatch (r2C j)) (O2.modPatch (r2B (p2B j))) pt'.1)) (p2B j) =
      O2.phiY (r2C j) (r2B (p2B j)) (atlasCoord O2_C.phiY (O2_C.Q (hB.base 0) (O2.modPatch (r2C j)).1 (O2.modPatch (r2C j)).2 pt'.1) j) := by
    rw [← h4hb_ref_transition_coord hO2 hNear2B hNear2C hjC hjB0]
    exact (h4hb_same_trans hAt2B (h4hb_same_symm hAt2B hSame2B) (h4hb_in_same_coord hjB0)).2
  have ht0 : pt'.2 ≠ 0 := ((hMod2C.1 j).2 pt' hD.1).1
  refine ⟨(hMod2B.2.1 (p2B j) _ _).mpr ⟨ht0, by rw [hPv]; exact hjB⟩, by rw [hPv]; exact hjB, ?_⟩
  rw [hPv, hCoord2B]
  exact h4hb_c2p_symp_mem (h4hb_dtgt_conic hO1B hO2B (p1B i) (p2B j)).1
    (h4hb_c_ne hAt2 hLb2 ((hO2C_sub j).1 (h4hb_in_mem (h4hb_at hO2C) hjC).2)) ht0
    ((hPhase3 i j).1 (by simpa [hPu] using hD.2.2))

/-! ### 2. Clause (4): Sheaf-Local Invertible Analytic `kOp2`-Semilinear `FMod2` -/

private lemma h4hb_c2C_mod4 {Lam : ℂ} {ι κ γ δ : Type} {m n : ℕ} [Fintype γ] [Fintype δ]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1_B : IndependentOperatorTuple γ} {O2_B : IndependentOperatorTuple δ}
    {O1_C : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {r1B : γ → ι} {r2B : δ → κ} {r1C : Fin m → ι} {r2C : Fin n → κ}
    {p1B : Fin m → γ} {p2B : Fin n → δ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {c2 : OpPhysicalComparison γ δ} {h2C : CalibratedAffineHom (Fin m) (Fin n)}
    {bsrc : MPt → γ → H3ModQ → Prop} {btgt : MPt → δ → H3ModQ → Prop}
    {α₂ β₂ : Type} [Fintype α₂] [Fintype β₂]
    {B1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O1_B) (fun _ => (0 : MPt)) bsrc}
    {B2 : H1SlitProjectiveCalibrationAtlasV1 (α := β₂) (fun _ => O2_B) (fun _ => c2.affHom.base 0) btgt}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1B : IsIndependentOperatorObjectV2 Lam O1_B) (hO2B : IsIndependentOperatorObjectV2 Lam O2_B)
    (hO1C : IsIndependentOperatorObjectV2 Lam O1_C) (hO2C : IsIndependentOperatorObjectV2 Lam O2_C)
    (hRef1B : IsOpFiniteRefinementV2 O1 O1_B r1B) (hRef2B : IsOpFiniteRefinementV2 O2 O2_B r2B)
    (hRef1C : IsOpFiniteRefinementV2 O1 O1_C r1C) (hRef2C : IsOpFiniteRefinementV2 O2 O2_C r2C)
    (hSky1 : h4HasLocalSkyModuleDataV1 O1 0) (hSky2 : h4HasLocalSkyModuleDataV1 O2 (c2.affHom.base 0))
    (hSky1B : h4HasLocalSkyModuleDataV1 O1_B 0) (hSky2B : h4HasLocalSkyModuleDataV1 O2_B (c2.affHom.base 0))
    (hSky1C : h4HasLocalSkyModuleDataV1 O1_C 0) (hSky2C : h4HasLocalSkyModuleDataV1 O2_C (c2.affHom.base 0))
    (hNear1B : h4IsOpRefinementNear O1 O1_B r1B 0) (hNear2B : h4IsOpRefinementNear O2 O2_B r2B (c2.affHom.base 0))
    (hNear1C : h4IsOpRefinementNear O1 O1_C r1C 0) (hNear2C : h4IsOpRefinementNear O2 O2_C r2C (c2.affHom.base 0))
    (hc2 : IsRootedOpPhysicalComparisonV1 O1_B O2_B rho E phi psi c2 B1 B2)
    (hB2C : h2C.base = c2.affHom.base)
    (hArr2C : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C) rho E phi psi h2C c2.spin)
    (hO1C_sub : ∀ a, O1_C.UY a ⊆ O1.OY (r1C a) (r1B (p1B a)) ∧
      Set.MapsTo (O1.phiY (r1C a) (r1B (p1B a))) (O1_C.UY a) (O1_B.UY (p1B a) ∩ c2.affHom.Vsrc (p1B a)))
    (hO2C_sub : ∀ b, O2_C.UY b ⊆ O2.OY (r2C b) (r2B (p2B b)) ∧
      Set.MapsTo (O2.phiY (r2C b) (r2B (p2B b))) (O2_C.UY b) (O2_B.UY (p2B b)))
    (hO1C_ph : ∀ a, O1_C.UOp a ⊆ O1.OOp (r1C a) (r1B (p1B a)) ∧
      Set.MapsTo (f1ContactSymplect (O1.phiY (r1C a) (r1B (p1B a))) (O1.cY (r1C a) (r1B (p1B a))))
        (O1_C.UOp a) (O1_B.UOp (p1B a)))
    (hO2C_ph : ∀ b, O2_C.UOp b ⊆ O2.OOp (r2C b) (r2B (p2B b)) ∧
      Set.MapsTo (f1ContactSymplect (O2.phiY (r2C b) (r2B (p2B b))) (O2.cY (r2C b) (r2B (p2B b))))
        (O2_C.UOp b) (O2_B.UOp (p2B b)))
    (hPhase3 : ∀ u v, Set.MapsTo (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))))
        (opCompDtgt O1_C O2_C h2C u v) (opCompDtgt O1_B O2_B c2.affHom (p1B u) (p2B v)) ∧
      ∀ q ∈ opCompDtgt O1_C O2_C h2C u v,
        opCompPhaseMap O1_B c2.affHom (p1B u) (p2B v)
          (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))) q) =
          f1ContactSymplect (O1.phiY (r1C u) (r1B (p1B u))) (O1.cY (r1C u) (r1B (p1B u)))
            (opCompPhaseMap O1_C h2C u v q) ∧
        opCompPhaseMap O1_C h2C u v q =
          f1ContactSymplect (O1.phiY (r1B (p1B u)) (r1C u)) (O1.cY (r1B (p1B u)) (r1C u))
            (opCompPhaseMap O1_B c2.affHom (p1B u) (p2B v)
              (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))) q)))
    (hO1C_toB : ∀ a b z u, AtlasInChart O1_C.OY (O1_C.Q 0 a b z) u → AtlasInChart O1_B.OY (O1_B.Q 0 a b z) (p1B u))
    (hO2C_toB : ∀ a b z v, AtlasInChart O2_C.OY (O2_C.Q (c2.affHom.base 0) a b z) v →
      AtlasInChart O2_B.OY (O2_B.Q (c2.affHom.base 0) a b z) (p2B v))
    (hMod1NV : ∀ u, ∀ pt ∈ O1_C.modDom 0 u,
      ((O1_C.modPatch u).1 ≠ (O1_B.modPatch (p1B u)).1 → pt.1.1 ≠ 0) ∧
      ((O1_C.modPatch u).2 ≠ (O1_B.modPatch (p1B u)).2 → pt.1.2 ≠ 0))
    (hMod2NV : ∀ v, ∀ pt ∈ O2_C.modDom (c2.affHom.base 0) v,
      ((O2_C.modPatch v).1 ≠ (O2_B.modPatch (p2B v)).1 → pt.1.1 ≠ 0) ∧
      ((O2_C.modPatch v).2 ≠ (O2_B.modPatch (p2B v)).2 → pt.1.2 ≠ 0))
    (i : Fin m) (j : Fin n) :
    let x2 := c2.affHom.base 0
    let kOp2 : F1ZSym → F1ZSym :=
      O2.phiOp (r2C j) (r2B (p2B j)) ∘ c2.kOp (p1B i) (p2B j) ∘ O1.phiOp (r1B (p1B i)) (r1C i)
    let FMod2 : OpModSec → OpModSec :=
      O2.tauMod x2 (r2C j) (r2B (p2B j)) ∘ c2.FMod (p1B i) (p2B j) ∘ O1.tauMod 0 (r1B (p1B i)) (r1C i)
    (∀ W_src W_tgt, OpCompModPair O1_C O2_C h2C i j W_src W_tgt →
      (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
        opModEqOn W_src m1 m2 → opModEqOn W_tgt (FMod2 m1) (FMod2 m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
        opModEqOn W_tgt (FMod2 (opModAdd m1 m2)) (opModAdd (FMod2 m1) (FMod2 m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W_src v →
        opModEqOn W_tgt (FMod2 (opModSmul c v)) (opModSmul c (FMod2 v))) ∧
      (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (FMod2 v))) ∧
    (∃ inv : OpModSec → OpModSec,
      ∀ W_src W_tgt, OpCompModBiPair O1_C O2_C h2C i j W_src W_tgt →
        (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
          opModEqOn W_tgt m1 m2 → opModEqOn W_src (inv m1) (inv m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
          opModEqOn W_src (inv (opModAdd m1 m2)) (opModAdd (inv m1) (inv m2))) ∧
        (∀ d (c : ℂ) v, opModIsAnalytic d W_tgt v →
          opModEqOn W_src (inv (opModSmul c v)) (opModSmul c (inv v))) ∧
        (∀ d v, opModIsAnalytic d W_tgt v → opModIsAnalytic d W_src (inv v)) ∧
        (∀ d v, opModIsAnalytic d W_src v → opModEqOn W_src (inv (FMod2 v)) v) ∧
        (∀ d v, opModIsAnalytic d W_tgt v → opModEqOn W_tgt (FMod2 (inv v)) v)) ∧
    (∀ U_src U_tgt W_src W_tgt,
      OpCompModPair O1_C O2_C h2C i j W_src W_tgt →
      OpModDomLiftsInto O1_C 0 i U_src W_src → OpModDomLiftsInto O2_C (h2C.base 0) j U_tgt W_tgt →
      U_tgt ⊆ opCompDtgt O1_C O2_C h2C i j →
      Set.MapsTo (opCompPhaseMap O1_C h2C i j) U_tgt U_src →
      ∀ m d P v, f1ZIsAnalytic m U_src P → opModIsAnalytic d W_src v →
        opModEqOn W_tgt (FMod2 (O1_C.modAct 0 i P v))
          (O2_C.modAct (h2C.base 0) j (kOp2 P) (FMod2 v))) := by
  intro x2 kOp2 FMod2
  have hAt1 := h4hb_at hO1; have hLb1 := h4hb_lb hO1
  have hAt2 := h4hb_at hO2; have hLb2 := h4hb_lb hO2
  have hAt1B := h4hb_at hO1B; have hAt2B := h4hb_at hO2B
  have hMod1 := h4hb_modAt hSky1; have hMod2 := h4hb_modAt hSky2
  have hMod1B := h4hb_modAt hSky1B; have hMod2B := h4hb_modAt hSky2B
  have hMod1C := h4hb_modAt hSky1C; have hMod2C := h4hb_modAt hSky2C
  set s := r1C i; set t := r1B (p1B i); set u := r2C j; set v := r2B (p2B j)
  have hPs : O1_C.modPatch i = O1.modPatch s := (hRef1C.1 i).1
  have hPt : O1_B.modPatch (p1B i) = O1.modPatch t := (hRef1B.1 (p1B i)).1
  have hPu : O2_C.modPatch j = O2.modPatch u := (hRef2C.1 j).1
  have hPv : O2_B.modPatch (p2B j) = O2.modPatch v := (hRef2B.1 (p2B j)).1
  -- Helper: build intermediate conic open domains (W_m1, W_m2) for any OpCompModPair
  have hMidPair : ∀ W_src W_tgt, OpCompModPair O1_C O2_C h2C i j W_src W_tgt →
      let W_m1 : Set ((ℂ × ℂ) × ℂ) :=
        {pt | ((O1.modPatch t).1 ≠ (O1.modPatch s).1 → pt.1.1 ≠ 0) ∧
              ((O1.modPatch t).2 ≠ (O1.modPatch s).2 → pt.1.2 ≠ 0) ∧
              (p1p1Coord (O1.modPatch t) (O1.modPatch s) pt.1, pt.2) ∈ W_src}
      let W_m2 : Set ((ℂ × ℂ) × ℂ) :=
        {pt | ((O2.modPatch v).1 ≠ (O2.modPatch u).1 → pt.1.1 ≠ 0) ∧
              ((O2.modPatch v).2 ≠ (O2.modPatch u).2 → pt.1.2 ≠ 0) ∧
              (p1p1Coord (O2.modPatch v) (O2.modPatch u) pt.1, pt.2) ∈ W_tgt}
      OpModOvPair O1 0 t s W_src W_m1 ∧ OpModOvPair O1 0 s t W_m1 W_src ∧
      OpModOvPair O2 x2 u v W_m2 W_tgt ∧ OpModOvPair O2 x2 v u W_tgt W_m2 ∧
      OpCompModPair O1_B O2_B c2.affHom (p1B i) (p2B j) W_m1 W_m2 := by
    intro W_src W_tgt hPr W_m1 W_m2
    have hM1oc := h4hb_pullback_open_conic (O1.modPatch t) (O1.modPatch s) hPr.1 hPr.2.1
    have hM2oc := h4hb_pullback_open_conic (O2.modPatch v) (O2.modPatch u) hPr.2.2.2.1 hPr.2.2.2.2.1
    -- W_src ⊆ opModDomOv O1 0 s t and W_m1 ⊆ opModDomOv O1 0 t s
    have hSrc_ov : W_src ⊆ opModDomOv O1 0 s t := fun pt hpt => by
      have hD := (hPr.2.2.1 hpt).1
      have hNV := hMod1NV i pt hD.1; rw [hPs, hPt] at hNV
      have hiC : AtlasInChart O1_C.OY (O1_C.Q 0 (O1.modPatch s).1 (O1.modPatch s).2 pt.1) i := by rw [← hPs]; exact hD.2.1
      have hiB := hO1C_toB _ _ _ i hiC
      have hiO := h4hb_ref_coord_eq hO1 hNear1C hiC
      have htO := h4hb_ref_coord_eq hO1 hNear1B hiB
      have hSame1 := (h4hb_skyAt hSky1).1 _ _ _ _ _ _ (h4hb_p1p1_same hNV.1 hNV.2)
      have hIn_t : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch t).1 (O1.modPatch t).2 (p1p1Coord (O1.modPatch s) (O1.modPatch t) pt.1)) t :=
        (h4hb_same_trans hAt1 (h4hb_same_symm hAt1 hSame1) (h4hb_in_same_coord htO.1)).1
      refine ⟨hNear1C.self_of_nhds.2.2.1 i hD.1, hNV.1, hNV.2, hiO.1, htO.1, ?_,
        (hMod1.2.1 t _ _).mpr ⟨(hPr.2.1 pt hpt).1, hIn_t⟩⟩
      rw [hiO.2]
      exact (hO1C_ph i).1 (by have h := hMod1C.2.2.1 i pt hD.1; simpa [hPs] using h)
    have hM1_ov : W_m1 ⊆ opModDomOv O1 0 t s := fun pt hpt => by
      have hS := hSrc_ov hpt.2.2
      have hSame := (h4hb_skyAt hSky1).1 _ _ _ _ _ _ (h4hb_p1p1_same hpt.1 hpt.2.1)
      have htO : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch t).1 (O1.modPatch t).2 pt.1) t :=
        (h4hb_same_trans hAt1 hSame (h4hb_in_same_coord hS.2.2.2.2.1)).1
      have hsO : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch t).1 (O1.modPatch t).2 pt.1) s :=
        (h4hb_same_trans hAt1 hSame (h4hb_in_same_coord hS.2.2.2.1)).1
      have hEqY : atlasCoord O1.phiY (O1.Q 0 (O1.modPatch t).1 (O1.modPatch t).2 pt.1) t =
          O1.phiY s t (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch s).1 (O1.modPatch s).2 (p1p1Coord (O1.modPatch t) (O1.modPatch s) pt.1)) s) :=
        (h4hb_same_trans hAt1 (h4hb_same_symm hAt1 (h4hb_in_same_coord hS.2.2.2.1))
          (h4hb_same_trans hAt1 (h4hb_same_symm hAt1 hSame) (h4hb_in_same_coord htO))).2.symm
      refine ⟨(hMod1.2.1 t _ _).mpr ⟨(hM1oc.2 pt hpt).1, htO⟩, hpt.1, hpt.2.1, htO, hsO, ?_, hS.1⟩
      rw [hEqY]
      exact h4hb_c2p_symp_mem (hO1.1.2.1 t s).2.1
        (h4hb_c_ne hAt1 hLb1 (h4hb_oop_c2p hO1 (hM1oc.2 pt hpt).1 hS.2.2.2.2.2.1)) (hM1oc.2 pt hpt).1
        ((h4hb_oop hO1 s t).2 hS.2.2.2.2.2.1)
    -- W_tgt ⊆ opModDomOv O2 x2 u v and W_m2 ⊆ opModDomOv O2 x2 v u
    have hTgt_ov : W_tgt ⊆ opModDomOv O2 x2 u v := fun pt hpt => by
      have hD := (hPr.2.2.2.2.2.1 hpt).1
      dsimp only [opCompModDtgt] at hD; rw [hB2C] at hD
      have hNV := hMod2NV j pt hD.1; rw [hPu, hPv] at hNV
      have hjC : AtlasInChart O2_C.OY (O2_C.Q x2 (O2.modPatch u).1 (O2.modPatch u).2 pt.1) j := by rw [← hPu]; exact hD.2.1
      have hjB := hO2C_toB _ _ _ j hjC
      have hjO := h4hb_ref_coord_eq hO2 hNear2C hjC
      have hvO := h4hb_ref_coord_eq hO2 hNear2B hjB
      have hSame2 := (h4hb_skyAt hSky2).1 _ _ _ _ _ _ (h4hb_p1p1_same hNV.1 hNV.2)
      have hIn_v : AtlasInChart O2.OY (O2.Q x2 (O2.modPatch v).1 (O2.modPatch v).2 (p1p1Coord (O2.modPatch u) (O2.modPatch v) pt.1)) v :=
        (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 hSame2) (h4hb_in_same_coord hvO.1)).1
      refine ⟨hNear2C.self_of_nhds.2.2.1 j hD.1, hNV.1, hNV.2, hjO.1, hvO.1, ?_,
        (hMod2.2.1 v _ _).mpr ⟨(hPr.2.2.2.2.1 pt hpt).1, hIn_v⟩⟩
      rw [hjO.2]
      exact (hO2C_ph j).1 (by have h := hMod2C.2.2.1 j pt hD.1; simpa [hPu] using h)
    have hM2_ov : W_m2 ⊆ opModDomOv O2 x2 v u := fun pt hpt => by
      have hT := hTgt_ov hpt.2.2
      have hSame := (h4hb_skyAt hSky2).1 _ _ _ _ _ _ (h4hb_p1p1_same hpt.1 hpt.2.1)
      have hvO : AtlasInChart O2.OY (O2.Q x2 (O2.modPatch v).1 (O2.modPatch v).2 pt.1) v :=
        (h4hb_same_trans hAt2 hSame (h4hb_in_same_coord hT.2.2.2.2.1)).1
      have huO : AtlasInChart O2.OY (O2.Q x2 (O2.modPatch v).1 (O2.modPatch v).2 pt.1) u :=
        (h4hb_same_trans hAt2 hSame (h4hb_in_same_coord hT.2.2.2.1)).1
      have hEqY : atlasCoord O2.phiY (O2.Q x2 (O2.modPatch v).1 (O2.modPatch v).2 pt.1) v =
          O2.phiY u v (atlasCoord O2.phiY (O2.Q x2 (O2.modPatch u).1 (O2.modPatch u).2 (p1p1Coord (O2.modPatch v) (O2.modPatch u) pt.1)) u) :=
        (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 (h4hb_in_same_coord hT.2.2.2.1))
          (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 hSame) (h4hb_in_same_coord hvO))).2.symm
      refine ⟨(hMod2.2.1 v _ _).mpr ⟨(hM2oc.2 pt hpt).1, hvO⟩, hpt.1, hpt.2.1, hvO, huO, ?_, hT.1⟩
      rw [hEqY]
      exact h4hb_c2p_symp_mem (hO2.1.2.1 v u).2.1
        (h4hb_c_ne hAt2 hLb2 (h4hb_oop_c2p hO2 (hM2oc.2 pt hpt).1 hT.2.2.2.2.2.1)) (hM2oc.2 pt hpt).1
        ((h4hb_oop hO2 u v).2 hT.2.2.2.2.2.1)
    have hDsrc_B := fun pt hD => h4hb_dsrc_B hO1 hO2 hO1B hO2B hO1C hO2C hRef1B hRef1C hSky1B hSky1C
      hNear1B hNear1C hc2.1 hArr2C hO1C_sub hO2C_sub hPhase3 hO1C_toB hMod1NV i j (pt := pt) hD
    have hDtgt_B := fun pt' hD => h4hb_dtgt_B hO2 hO1B hO2B hO2C hRef2B hRef2C hSky2B hSky2C
      hNear2B hNear2C hB2C hO2C_sub hPhase3 hO2C_toB hMod2NV i j (pt' := pt') hD
    -- Now assemble all 5 OpModOvPair / OpCompModPair conclusions!
    refine ⟨⟨hPr.1, hPr.2.1, hSrc_ov, hM1oc.1, hM1oc.2, hM1_ov, fun pt hpt => hpt.2.2⟩,
      ⟨hM1oc.1, hM1oc.2, hM1_ov, hPr.1, hPr.2.1, hSrc_ov, fun pt hpt => by
        have hNV := hMod1NV i pt (hPr.2.2.1 hpt).1.1; rw [hPs, hPt] at hNV
        exact ⟨fun hne => by
            have hnz := hNV.1 hne.symm; simp [p1p1Coord, p1FactorCoord, hne.symm, hnz],
          fun hne => by
            have hnz := hNV.2 hne.symm; simp [p1p1Coord, p1FactorCoord, hne.symm, hnz],
          by rw [h4hb_p1p1_invol]; exact hpt⟩⟩,
      ⟨hM2oc.1, hM2oc.2, hM2_ov, hPr.2.2.2.1, hPr.2.2.2.2.1, hTgt_ov, fun pt hpt => by
        have hNV := hMod2NV j pt (by rw [← hB2C]; exact (hPr.2.2.2.2.2.1 hpt).1.1); rw [hPu, hPv] at hNV
        exact ⟨fun hne => by
            have hnz := hNV.1 hne.symm; simp [p1p1Coord, p1FactorCoord, hne.symm, hnz],
          fun hne => by
            have hnz := hNV.2 hne.symm; simp [p1p1Coord, p1FactorCoord, hne.symm, hnz],
          by rw [h4hb_p1p1_invol]; exact hpt⟩⟩,
      ⟨hPr.2.2.2.1, hPr.2.2.2.2.1, hTgt_ov, hM2oc.1, hM2oc.2, hM2_ov, fun pt hpt => hpt.2.2⟩,
      ⟨hM1oc.1, hM1oc.2, fun pt hpt => by
        have hS := hPr.2.2.1 hpt.2.2
        have h1 : pt ∈ opCompModDsrc O1_B O2_B c2.affHom (p1B i) (p2B j) := by
          have := hDsrc_B _ hS.1; rwa [h4hb_p1p1_invol] at this
        rcases hS.2 with ⟨q', hq'T, hMp⟩
        have hNV1 := hMod1NV i _ hS.1.1; rw [hPs, hPt] at hNV1
        have hNV2 := hMod2NV j _ (by rw [← hB2C]; exact hq'T.1); rw [hPu, hPv] at hNV2
        have hMpB0 := h4hb_map_CtoB hO1 hO2 hO1B hO2B hO1C hO2C hNear1B hNear2B hNear1C hNear2C hc2.1 hArr2C
          hO1C_sub hO2C_sub hPhase3 hO1C_toB hO2C_toB i j
          (O1.modPatch s).1 (O1.modPatch s).2 (O2.modPatch u).1 (O2.modPatch u).2
          (p1p1Coord (O1.modPatch t) (O1.modPatch s) pt.1) q' pt.2 (hM1oc.2 pt hpt).1
          (by simpa [hPs] using hS.1.2.1) (by simpa [hPs] using hS.1.2.2.1)
          (by simpa [hPu, hB2C] using hq'T.2.1) (by simpa [hPu, hB2C] using hq'T.2.2)
          (by simpa [hPs, hPu, hB2C] using hMp)
        refine ⟨h1, p1p1Coord (O2.modPatch u) (O2.modPatch v) q', hDtgt_B _ hq'T, ?_⟩
        rw [hPt, hPv]
        exact h4hb_mapsTo_congr hAt1B hAt2B
          ((h4hb_skyAt hSky1B).1 _ _ _ _ _ _ (by simpa only [h4hb_p1p1_invol] using h4hb_p1p1_same hNV1.1 hNV1.2))
          ((h4hb_skyAt hSky2B).1 _ _ _ _ _ _ (h4hb_p1p1_same hNV2.1 hNV2.2)) hMpB0,
       hM2oc.1, hM2oc.2, fun pt' hpt' => by
        have hT := hPr.2.2.2.2.2.1 hpt'.2.2
        have h1 : pt' ∈ opCompModDtgt O1_B O2_B c2.affHom (p1B i) (p2B j) := by
          have := hDtgt_B _ hT.1; rwa [h4hb_p1p1_invol] at this
        rcases hT.2 with ⟨q, hqS, hMp⟩
        have hNV1 := hMod1NV i _ hqS.1; rw [hPs, hPt] at hNV1
        have hNV2 := hMod2NV j _ (by rw [← hB2C]; exact hT.1.1); rw [hPu, hPv] at hNV2
        have hMpB0 := h4hb_map_CtoB hO1 hO2 hO1B hO2B hO1C hO2C hNear1B hNear2B hNear1C hNear2C hc2.1 hArr2C
          hO1C_sub hO2C_sub hPhase3 hO1C_toB hO2C_toB i j
          (O1.modPatch s).1 (O1.modPatch s).2 (O2.modPatch u).1 (O2.modPatch u).2
          q (p1p1Coord (O2.modPatch v) (O2.modPatch u) pt'.1) pt'.2 (hM2oc.2 pt' hpt').1
          (by simpa [hPs] using hqS.2.1) (by simpa [hPs] using hqS.2.2.1)
          (by simpa [hPu, hB2C] using hT.1.2.1) (by simpa [hPu, hB2C] using hT.1.2.2)
          (by simpa [hPs, hPu, hB2C] using hMp)
        refine ⟨h1, p1p1Coord (O1.modPatch s) (O1.modPatch t) q, hDsrc_B _ hqS, ?_⟩
        rw [hPt, hPv]
        exact h4hb_mapsTo_congr hAt1B hAt2B
          ((h4hb_skyAt hSky1B).1 _ _ _ _ _ _ (h4hb_p1p1_same hNV1.1 hNV1.2))
          ((h4hb_skyAt hSky2B).1 _ _ _ _ _ _ (by simpa only [h4hb_p1p1_invol] using h4hb_p1p1_same hNV2.1 hNV2.2)) hMpB0,
       fun pt' hpt' => by
        rcases hPr.2.2.2.2.2.2 _ hpt'.2.2 with ⟨q, hqW, hMp⟩
        have hS := (hPr.2.2.1 hqW).1; have hT := (hPr.2.2.2.2.2.1 hpt'.2.2).1
        have hNV1 := hMod1NV i _ hS.1; rw [hPs, hPt] at hNV1
        have hNV2 := hMod2NV j _ (by rw [← hB2C]; exact hT.1); rw [hPu, hPv] at hNV2
        have hMpB0 := h4hb_map_CtoB hO1 hO2 hO1B hO2B hO1C hO2C hNear1B hNear2B hNear1C hNear2C hc2.1 hArr2C
          hO1C_sub hO2C_sub hPhase3 hO1C_toB hO2C_toB i j
          (O1.modPatch s).1 (O1.modPatch s).2 (O2.modPatch u).1 (O2.modPatch u).2
          q (p1p1Coord (O2.modPatch v) (O2.modPatch u) pt'.1) pt'.2 (hM2oc.2 pt' hpt').1
          (by simpa [hPs] using hS.2.1) (by simpa [hPs] using hS.2.2.1)
          (by simpa [hPu, hB2C] using hT.2.1) (by simpa [hPu, hB2C] using hT.2.2)
          (by simpa [hPs, hPu, hB2C] using hMp)
        refine ⟨p1p1Coord (O1.modPatch s) (O1.modPatch t) q,
          ⟨fun hne => by have hnz := hNV1.1 hne.symm; simp [p1p1Coord, p1FactorCoord, hne.symm, hnz],
           fun hne => by have hnz := hNV1.2 hne.symm; simp [p1p1Coord, p1FactorCoord, hne.symm, hnz],
           by rw [h4hb_p1p1_invol]; exact hqW⟩, ?_⟩
        rw [hPt, hPv]
        exact h4hb_mapsTo_congr hAt1B hAt2B
          ((h4hb_skyAt hSky1B).1 _ _ _ _ _ _ (h4hb_p1p1_same hNV1.1 hNV1.2))
          ((h4hb_skyAt hSky2B).1 _ _ _ _ _ _ (by simpa only [h4hb_p1p1_invol] using h4hb_p1p1_same hNV2.1 hNV2.2)) hMpB0⟩⟩
  -- Clause (4a), (4b), (4c)
  refine ⟨fun W_src W_tgt hPr => ?_, ?_, fun U_src U_tgt W_src W_tgt hPr hL1 hL2 hUtS hMapU m' d P v' hP hv' => ?_⟩
  · have hM := hMidPair W_src W_tgt hPr
    have h1 := hMod1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t s W_src _ hM.1
    have hB := (hc2.2.2.2.2.2.2.2.1 (p1B i) (p2B j)).1 _ _ hM.2.2.2.2
    have h2 := hMod2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u v _ W_tgt hM.2.2.1
    refine ⟨fun d m1 m2 hm1 hm2 heq => h2.1 d _ _ (hB.2.2.2 d _ (h1.2.2.2 d m1 hm1)) (hB.2.2.2 d _ (h1.2.2.2 d m2 hm2))
        (hB.1 d _ _ (h1.2.2.2 d m1 hm1) (h1.2.2.2 d m2 hm2) (h1.1 d m1 m2 hm1 hm2 heq)),
      fun d m1 m2 hm1 hm2 => ?_,
      fun d c v' hv' => ?_,
      fun d v' hv' => h2.2.2.2 d _ (hB.2.2.2 d _ (h1.2.2.2 d v' hv'))⟩
    · have h1a := h1.2.2.2 d m1 hm1; have h1b := h1.2.2.2 d m2 hm2
      have h1add := h1.2.1 d m1 m2 hm1 hm2
      have h1sum := h1.2.2.2 d _ (h4hb_opModAdd_an hm1 hm2)
      have hBa := hB.2.2.2 d _ h1a; have hBb := hB.2.2.2 d _ h1b
      have hBsum := hB.2.2.2 d _ h1sum
      have hBadd := h4hb_modEq_trans (hB.1 d _ _ h1sum (h4hb_opModAdd_an h1a h1b) h1add) (hB.2.1 d _ _ h1a h1b)
      exact h4hb_modEq_trans (h2.1 d _ _ hBsum (h4hb_opModAdd_an hBa hBb) hBadd) (h2.2.1 d _ _ hBa hBb)
    · have h1v := h1.2.2.2 d v' hv'
      have h1sm := h1.2.2.1 d c v' hv'
      have h1sv := h1.2.2.2 d _ (h4hb_opModSmul_an (c := c) hv')
      have hBv := hB.2.2.2 d _ h1v
      have hBsv := hB.2.2.2 d _ h1sv
      have hBsm := h4hb_modEq_trans (hB.1 d _ _ h1sv (h4hb_opModSmul_an (c := c) h1v) h1sm) (hB.2.2.1 d c _ h1v)
      exact h4hb_modEq_trans (h2.1 d _ _ hBsv (h4hb_opModSmul_an (c := c) hBv) hBsm) (h2.2.2.1 d c _ hBv)
  · rcases hMod1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t s with ⟨inv1, hInv1⟩
    rcases (hc2.2.2.2.2.2.2.2.1 (p1B i) (p2B j)).2.1 with ⟨invB, hInvB⟩
    rcases hMod2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u v with ⟨inv2, hInv2⟩
    refine ⟨inv1 ∘ invB ∘ inv2, fun W_src W_tgt hBi => ?_⟩
    have hM := hMidPair W_src W_tgt hBi.1
    have h1 := hMod1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t s W_src _ hM.1
    have hB := (hc2.2.2.2.2.2.2.2.1 (p1B i) (p2B j)).1 _ _ hM.2.2.2.2
    have h2 := hMod2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u v _ W_tgt hM.2.2.1
    have hBiB : OpCompModBiPair O1_B O2_B c2.affHom (p1B i) (p2B j) _ _ :=
      ⟨hM.2.2.2.2, fun pt hpt => by
        rcases hBi.2 _ hpt.2.2 with ⟨q', hq'W, hMp⟩
        have hS := (hBi.1.2.2.1 hpt.2.2).1; have hT := (hBi.1.2.2.2.2.2.1 hq'W).1
        have hNV1 := hMod1NV i _ hS.1; rw [hPs, hPt] at hNV1
        have hNV2 := hMod2NV j _ (by rw [← hB2C]; exact hT.1); rw [hPu, hPv] at hNV2
        have hMpB0 := h4hb_map_CtoB hO1 hO2 hO1B hO2B hO1C hO2C hNear1B hNear2B hNear1C hNear2C hc2.1 hArr2C
          hO1C_sub hO2C_sub hPhase3 hO1C_toB hO2C_toB i j
          (O1.modPatch s).1 (O1.modPatch s).2 (O2.modPatch u).1 (O2.modPatch u).2
          (p1p1Coord (O1.modPatch t) (O1.modPatch s) pt.1) q' pt.2 (hM.2.2.2.2.2.1 pt hpt).1
          (by simpa [hPs] using hS.2.1) (by simpa [hPs] using hS.2.2.1)
          (by simpa [hPu, hB2C] using hT.2.1) (by simpa [hPu, hB2C] using hT.2.2)
          (by simpa [hPs, hPu, hB2C] using hMp)
        refine ⟨p1p1Coord (O2.modPatch u) (O2.modPatch v) q',
          ⟨fun hne => by have hnz := hNV2.1 hne.symm; simp [p1p1Coord, p1FactorCoord, hne.symm, hnz],
           fun hne => by have hnz := hNV2.2 hne.symm; simp [p1p1Coord, p1FactorCoord, hne.symm, hnz],
           by rw [h4hb_p1p1_invol]; exact hq'W⟩, ?_⟩
        rw [hPt, hPv]
        exact h4hb_mapsTo_congr hAt1B hAt2B
          ((h4hb_skyAt hSky1B).1 _ _ _ _ _ _ (by simpa only [h4hb_p1p1_invol] using h4hb_p1p1_same hNV1.1 hNV1.2))
          ((h4hb_skyAt hSky2B).1 _ _ _ _ _ _ (h4hb_p1p1_same hNV2.1 hNV2.2)) hMpB0⟩
    have hi1 := hInv1 W_src _ hM.1 hM.2.1
    have hiB := hInvB _ _ hBiB
    have hi2 := hInv2 _ W_tgt hM.2.2.1 hM.2.2.2.1
    refine ⟨fun d m1 m2 hm1 hm2 heq => hi1.1 d _ _ (hiB.2.2.2.1 d _ (hi2.2.2.2.1 d m1 hm1)) (hiB.2.2.2.1 d _ (hi2.2.2.2.1 d m2 hm2))
        (hiB.1 d _ _ (hi2.2.2.2.1 d m1 hm1) (hi2.2.2.2.1 d m2 hm2) (hi2.1 d m1 m2 hm1 hm2 heq)),
      fun d m1 m2 hm1 hm2 => ?_,
      fun d c v' hv' => ?_,
      fun d v' hv' => hi1.2.2.2.1 d _ (hiB.2.2.2.1 d _ (hi2.2.2.2.1 d v' hv')),
      fun d v' hv' => ?_,
      fun d v' hv' => ?_⟩
    · have h2a := hi2.2.2.2.1 d m1 hm1; have h2b := hi2.2.2.2.1 d m2 hm2
      have h2sum := hi2.2.2.2.1 d _ (h4hb_opModAdd_an hm1 hm2)
      have hBa := hiB.2.2.2.1 d _ h2a; have hBb := hiB.2.2.2.1 d _ h2b
      have hBsum := hiB.2.2.2.1 d _ h2sum
      have hBadd := h4hb_modEq_trans (hiB.1 d _ _ h2sum (h4hb_opModAdd_an h2a h2b) (hi2.2.1 d m1 m2 hm1 hm2))
        (hiB.2.1 d _ _ h2a h2b)
      exact h4hb_modEq_trans (hi1.1 d _ _ hBsum (h4hb_opModAdd_an hBa hBb) hBadd) (hi1.2.1 d _ _ hBa hBb)
    · have h2v := hi2.2.2.2.1 d v' hv'
      have h2sv := hi2.2.2.2.1 d _ (h4hb_opModSmul_an (c := c) hv')
      have hBv := hiB.2.2.2.1 d _ h2v
      have hBsv := hiB.2.2.2.1 d _ h2sv
      have hBsm := h4hb_modEq_trans (hiB.1 d _ _ h2sv (h4hb_opModSmul_an (c := c) h2v) (hi2.2.2.1 d c v' hv'))
        (hiB.2.2.1 d c _ h2v)
      exact h4hb_modEq_trans (hi1.1 d _ _ hBsv (h4hb_opModSmul_an (c := c) hBv) hBsm) (hi1.2.2.1 d c _ hBv)
    · have h1v := h1.2.2.2 d v' hv'; have hBv := hB.2.2.2 d _ h1v; have h2v := h2.2.2.2 d _ hBv
      exact h4hb_modEq_trans
        (hi1.1 d _ _ (hiB.2.2.2.1 d _ (hi2.2.2.2.1 d _ h2v)) h1v
          (h4hb_modEq_trans (hiB.1 d _ _ (hi2.2.2.2.1 d _ h2v) hBv (hi2.2.2.2.2.1 d _ hBv)) (hiB.2.2.2.2.1 d _ h1v)))
        (hi1.2.2.2.2.1 d v' hv')
    · have h2v := hi2.2.2.2.1 d v' hv'; have hBv := hiB.2.2.2.1 d _ h2v; have h1v := hi1.2.2.2.1 d _ hBv
      exact h4hb_modEq_trans
        (h2.1 d _ _ (hB.2.2.2 d _ (h1.2.2.2 d _ h1v)) h2v
          (h4hb_modEq_trans (hB.1 d _ _ (h1.2.2.2 d _ h1v) hBv (hi1.2.2.2.2.2 d _ hBv)) (hiB.2.2.2.2.2 d _ h2v)))
        (hi2.2.2.2.2.2 d v' hv')
  · -- Clause (4c): kOp2-semilinearity
    have hM := hMidPair W_src W_tgt hPr
    have h1 := hMod1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t s W_src _ hM.1
    have hB := (hc2.2.2.2.2.2.2.2.1 (p1B i) (p2B j)).1 _ _ hM.2.2.2.2
    have h2 := hMod2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u v _ W_tgt hM.2.2.1
    let Dtgt1B := {q ∈ opCompDtgt O1_B O2_B c2.affHom (p1B i) (p2B j) |
      atlasCoord O1_B.phiY (c2.affHom.fInv (p2B j, f1PhaseToContact q)) (p1B i) ∈ c2.affHom.Vsrc (p1B i)}
    have hDt1B := h4hb_dtgtV_oc hO1B hO2B hc2.1 (p1B i) (p2B j)
    let U_m1 := {q ∈ O1_B.UOp (p1B i) ∩ O1.OOp t s | f1ContactSymplect (O1.phiY t s) (O1.cY t s) q ∈ U_src}
    let U_m2 := {q ∈ Dtgt1B ∩ O2.OOp v u |
      opCompPhaseMap O1_B c2.affHom (p1B i) (p2B j) q ∈ U_m1 ∧
      f1ContactSymplect (O2.phiY v u) (O2.cY v u) q ∈ U_tgt}
    have hUm1o : IsOpen U_m1 :=
      ((h4hb_symp_contOn hO1 t s).mono Set.inter_subset_right).isOpen_inter_preimage
        ((hO1B.1.1 _).1.inter (hO1.1.2.1 t s).1) hL1.1
    have hUm1c : f1IsConic U_m1 := fun q hq c hc =>
      ⟨⟨(hO1B.1.1 _).2 q hq.1.1 c hc, (hO1.1.2.1 t s).2.1 q hq.1.2 c hc⟩,
       by show f1ContactSymplect _ _ (q.1, c • q.2) ∈ U_src; rw [h4hb_symp_smul _ _ hc]; exact hL1.2.1 _ hq.2 c hc⟩
    have hUm2o : IsOpen U_m2 := by
      have hA := (hDt1B.2.2.1.mono Set.inter_subset_left).isOpen_inter_preimage (hDt1B.1.inter (hO2.1.2.1 v u).1) hUm1o
      have hC := ((h4hb_symp_contOn hO2 v u).mono fun _ h => h.1.2).isOpen_inter_preimage hA hL2.1
      have hEq : U_m2 = ((Dtgt1B ∩ O2.OOp v u) ∩ opCompPhaseMap O1_B c2.affHom (p1B i) (p2B j) ⁻¹' U_m1) ∩
          f1ContactSymplect (O2.phiY v u) (O2.cY v u) ⁻¹' U_tgt :=
        Set.ext fun _ => ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
      rw [hEq]; exact hC
    have hUm2c : f1IsConic U_m2 := fun q hq c hc =>
      ⟨⟨hDt1B.2.1 q hq.1.1 c hc, (hO2.1.2.1 v u).2.1 q hq.1.2 c hc⟩,
       ⟨by show opCompPhaseMap _ _ _ _ (q.1, c • q.2) ∈ U_m1; rw [hDt1B.2.2.2 q hq.1.1 c hc]; exact hUm1c _ hq.2.1 c hc,
        by show f1ContactSymplect _ _ (q.1, c • q.2) ∈ U_tgt; rw [h4hb_symp_smul _ _ hc]; exact hL2.2.1 _ hq.2.2 c hc⟩⟩
    have hMap_u_Um2 : Set.MapsTo (f1ContactSymplect (O2.phiY u v) (O2.cY u v)) U_tgt U_m2 := fun q hq => by
      have hqD := hUtS hq
      have hqB := (hPhase3 i j).1 hqD
      have hPh := (hPhase3 i j).2 q hqD
      have hPh1C := hqD.2.2.2
      have hY1B_V : atlasCoord O1_B.phiY (c2.affHom.fInv (p2B j, f1PhaseToContact (f1ContactSymplect (O2.phiY u v) (O2.cY u v) q))) (p1B i) ∈
          c2.affHom.Vsrc (p1B i) := by
        have h1 := h4hb_opCompPhaseMap_p2c ((h4hb_uop hO1B (p1B i)).1 hqB.2.2.2)
        have h2 : f1PhaseToContact (opCompPhaseMap O1_B c2.affHom (p1B i) (p2B j) (f1ContactSymplect (O2.phiY u v) (O2.cY u v) q)) =
            O1.phiY s t (f1PhaseToContact (opCompPhaseMap O1_C h2C i j q)) := by
          rw [hPh.1]
          exact h4hb_symp_p2c (Φ := O1.phiY s t) (h4hb_c_ne hAt1 hLb1 ((hO1C_sub i).1 ((h4hb_uop hO1C i).2 hPh1C)))
            ((h4hb_uop hO1C i).1 hPh1C)
        rw [h1] at h2; rw [h2]; exact ((hO1C_sub i).2 ((h4hb_uop hO1C i).2 hPh1C)).2
      exact ⟨⟨⟨hqB, hY1B_V⟩, (h4hb_oop hO2 u v).2 ((hO2C_ph j).1 (hL2.2.2.1 hq))⟩,
        ⟨⟨hqB.2.2.2, by rw [hPh.1]; exact (h4hb_oop hO1 s t).2 ((hO1C_ph i).1 hPh1C)⟩,
         by rw [← hPh.2]; exact hMapU hq⟩,
        by rw [h4hb_symp_invol hO2 ((hO2C_ph j).1 (hL2.2.2.1 hq))]; exact hq⟩
    have hL_O1s : OpModDomLiftsInto O1 0 s U_src W_src := by
      refine ⟨hL1.1, hL1.2.1, hL1.2.2.1.trans (hRef1C.1 i).2.2, hL1.2.2.2.1, hL1.2.2.2.2.1,
        hL1.2.2.2.2.2.1.trans (hNear1C.self_of_nhds.2.2.1 i), fun pt hpt => ?_⟩
      have h := hL1.2.2.2.2.2.2 pt hpt; rw [hPs] at h
      have hE := h4hb_ref_coord_eq hO1 hNear1C h.1
      exact ⟨hE.1, by rw [hE.2]; exact h.2⟩
    have hL_O1t : OpModDomLiftsInto O1 0 t U_m1 _ :=
      ⟨hUm1o, hUm1c, fun _ h => (hRef1B.1 (p1B i)).2.2 h.1.1, hM.1.2.2.2.1, hM.1.2.2.2.2.1,
        fun _ h => (hM.1.2.2.2.2.2.1 h).1, fun pt hpt => by
          have hOv := hM.1.2.2.2.2.2.1 hpt
          have hS := hL1.2.2.2.2.2.2 _ (hM.1.2.2.2.2.2.2 pt hpt); rw [hPs] at hS
          have hE := h4hb_ref_coord_eq hO1 hNear1C hS.1
          have hSame := (h4hb_skyAt hSky1).1 _ _ _ _ _ _ (h4hb_p1p1_same hOv.2.1 hOv.2.2.1)
          have hEqY : atlasCoord O1.phiY (O1.Q 0 (O1.modPatch t).1 (O1.modPatch t).2 pt.1) t =
              O1.phiY s t (atlasCoord O1_C.phiY (O1_C.Q 0 (O1.modPatch s).1 (O1.modPatch s).2 (p1p1Coord (O1.modPatch t) (O1.modPatch s) pt.1)) i) := by
            rw [← hE.2]
            exact (h4hb_same_trans hAt1 (h4hb_same_symm hAt1 (h4hb_in_same_coord hE.1))
              (h4hb_same_trans hAt1 (h4hb_same_symm hAt1 hSame) (h4hb_in_same_coord hOv.2.2.2.1))).2.symm
          refine ⟨hOv.2.2.2.1, ?_⟩
          rw [hEqY]
          exact h4hb_c2p_symp_mem hUm1c (h4hb_c_ne hAt1 hLb1 ((hO1C_sub i).1 (h4hb_uop_c2p hO1C (hM.1.2.2.2.2.1 pt hpt).1 (hL1.2.2.1 hS.2))))
            (hM.1.2.2.2.2.1 pt hpt).1
            ⟨⟨(hO1C_ph i).2 (hL1.2.2.1 hS.2), (h4hb_oop hO1 s t).2 ((hO1C_ph i).1 (hL1.2.2.1 hS.2))⟩,
             by rw [h4hb_symp_invol hO1 ((hO1C_ph i).1 (hL1.2.2.1 hS.2))]; exact hS.2⟩⟩
    have hL_O1B : OpModDomLiftsInto O1_B 0 (p1B i) U_m1 _ :=
      ⟨hUm1o, hUm1c, fun _ h => h.1.1, hM.1.2.2.2.1, hM.1.2.2.2.2.1,
        fun _ h => (hM.2.2.2.2.2.2.1 h).1.1, fun pt hpt => by
          have hB1 := (hM.2.2.2.2.2.2.1 hpt).1.2.1; rw [hPt] at hB1
          have hE := h4hb_ref_coord_eq hO1 hNear1B hB1
          exact ⟨by rw [hPt]; exact hB1, by rw [hPt, ← hE.2]; exact (hL_O1t.2.2.2.2.2.2 pt hpt).2⟩⟩
    have hL_O2u : OpModDomLiftsInto O2 x2 u U_tgt W_tgt := by
      refine ⟨hL2.1, hL2.2.1, hL2.2.2.1.trans (hRef2C.1 j).2.2, hL2.2.2.2.1, hL2.2.2.2.2.1,
        Subset.trans (by rw [← hB2C]; exact hL2.2.2.2.2.2.1) (hNear2C.self_of_nhds.2.2.1 j), fun pt hpt => ?_⟩
      have h := hL2.2.2.2.2.2.2 pt hpt; rw [hPu, hB2C] at h
      have hE := h4hb_ref_coord_eq hO2 hNear2C h.1
      exact ⟨hE.1, by rw [hE.2]; exact h.2⟩
    have hL_O2v : OpModDomLiftsInto O2 x2 v U_m2 _ :=
      ⟨hUm2o, hUm2c, fun _ h => (hRef2B.1 (p2B j)).2.2 h.1.1.1.1, hM.2.2.1.1, hM.2.2.1.2.1,
        fun _ h => (hM.2.2.1.2.2.1 h).1, fun pt hpt => by
          have hOv := hM.2.2.1.2.2.1 hpt
          have hT := hL2.2.2.2.2.2.2 _ hpt.2.2; rw [hPu, hB2C] at hT
          have hE := h4hb_ref_coord_eq hO2 hNear2C hT.1
          have hSame := (h4hb_skyAt hSky2).1 _ _ _ _ _ _ (h4hb_p1p1_same hOv.2.1 hOv.2.2.1)
          have hEqY : atlasCoord O2.phiY (O2.Q x2 (O2.modPatch v).1 (O2.modPatch v).2 pt.1) v =
              O2.phiY u v (atlasCoord O2_C.phiY (O2_C.Q x2 (O2.modPatch u).1 (O2.modPatch u).2 (p1p1Coord (O2.modPatch v) (O2.modPatch u) pt.1)) j) := by
            rw [← hE.2]
            exact (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 (h4hb_in_same_coord hE.1))
              (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 hSame) (h4hb_in_same_coord hOv.2.2.2.1))).2.symm
          refine ⟨hOv.2.2.2.1, ?_⟩
          rw [hEqY]
          exact h4hb_c2p_symp_mem hUm2c (h4hb_c_ne hAt2 hLb2 ((hO2C_sub j).1 (h4hb_uop_c2p hO2C (hM.2.2.1.2.1 pt hpt).1 (hL2.2.2.1 hT.2))))
            (hM.2.2.1.2.1 pt hpt).1 (hMap_u_Um2 hT.2)⟩
    have hL_O2B : OpModDomLiftsInto O2_B x2 (p2B j) U_m2 _ :=
      ⟨hUm2o, hUm2c, fun _ h => h.1.1.1.1, hM.2.2.1.1, hM.2.2.1.2.1,
        fun _ h => (hM.2.2.2.2.2.2.2.2.2.1 h).1.1, fun pt hpt => by
          have hB2 := (hM.2.2.2.2.2.2.2.2.2.1 hpt).1.2.1; rw [hPv] at hB2
          have hE := h4hb_ref_coord_eq hO2 hNear2B hB2
          exact ⟨by rw [hPv]; exact hB2, by rw [hPv, ← hE.2]; exact (hL_O2v.2.2.2.2.2.2 pt hpt).2⟩⟩
    have hP_m1 : f1ZIsAnalytic m' U_m1 (O1.phiOp t s P) :=
      ((hO1.2.1 t s U_src U_m1 hL1.1 hL1.2.1 (hL1.2.2.1.trans (hRef1C.1 i).2.2)
        hUm1o hUm1c (fun _ h => h.1.2) (fun _ h => h.2)).2.2.2.2.1 m' P hP).1
    have hP_m2 : f1ZIsAnalytic m' U_m2 (c2.kOp (p1B i) (p2B j) (O1.phiOp t s P)) :=
      ((hc2.2.2.2.2.1 (p1B i) (p2B j) U_m1 U_m2 hUm1o hUm1c (fun _ h => h.1.1)
        hUm2o hUm2c (fun _ h => h.1.1.1) (fun _ h => h.2.1)).2.2.2.2.1 m' _ hP_m1).1
    have hP_t : f1ZIsAnalytic m' U_tgt (kOp2 P) :=
      ((hO2.2.1 u v U_m2 U_tgt hUm2o hUm2c (fun _ h => (hRef2B.1 (p2B j)).2.2 h.1.1.1.1)
        hL2.1 hL2.2.1 (hL2.2.2.1.trans (hO2C_ph j).1) hMap_u_Um2).2.2.2.2.1 m' _ hP_m2).1
    have hAct1C_an := hMod1C.2.2.2.2.2.1 i U_src W_src m' d P v' hL1 hP hv'
    have hAct1_an := hMod1.2.2.2.2.2.1 s U_src W_src m' d P v' hL_O1s hP hv'
    have h1v := h1.2.2.2 d v' hv'
    have hAct1B_an := hMod1B.2.2.2.2.2.1 (p1B i) U_m1 _ m' d (O1.phiOp t s P) _ hL_O1B hP_m1 h1v
    have hBv := hB.2.2.2 d _ h1v
    have hAct2v_an := hMod2.2.2.2.2.2.1 v U_m2 _ m' d _ _ hL_O2v hP_m2 hBv
    have h2v := h2.2.2.2 d _ hBv
    -- Chain the 7 exact module equalities
    have hS1 : opModEqOn W_src (O1_C.modAct 0 i P v') (O1.modAct 0 s P v') :=
      hNear1C.self_of_nhds.2.2.2.1 i U_src W_src m' d P v' hL1 hP hv'
    have hS2 : opModEqOn _ (O1.tauMod 0 t s (O1_C.modAct 0 i P v')) (O1_B.modAct 0 (p1B i) (O1.phiOp t s P) (O1.tauMod 0 t s v')) :=
      h4hb_modEq_trans
        (h1.1 (m' + d) _ _ hAct1C_an hAct1_an hS1)
        (h4hb_modEq_trans
          (hMod1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t s U_src U_m1 W_src _ hM.1 hL_O1s hL_O1t (fun _ h => h.1.2) (fun _ h => h.2) m' d P v' hP hv')
          (h4hb_modEq_symm (hNear1B.self_of_nhds.2.2.2.1 (p1B i) U_m1 _ m' d (O1.phiOp t s P) _ hL_O1B hP_m1 h1v)))
    have hS3 : opModEqOn _ (c2.FMod (p1B i) (p2B j) (O1.tauMod 0 t s (O1_C.modAct 0 i P v')))
        (O2.modAct x2 v (c2.kOp (p1B i) (p2B j) (O1.phiOp t s P)) (c2.FMod (p1B i) (p2B j) (O1.tauMod 0 t s v'))) :=
      h4hb_modEq_trans
        (hB.1 (m' + d) _ _ (h1.2.2.2 _ _ hAct1C_an) hAct1B_an hS2)
        (h4hb_modEq_trans
          ((hc2.2.2.2.2.2.2.2.1 (p1B i) (p2B j)).2.2 U_m1 U_m2 _ _ hM.2.2.2.2 hL_O1B hL_O2B (fun _ h => h.1.1.1) (fun _ h => h.2.1) m' d _ _ hP_m1 h1v)
          (hNear2B.self_of_nhds.2.2.2.1 (p2B j) U_m2 _ m' d _ _ hL_O2B hP_m2 hBv))
    have hS4 : opModEqOn W_tgt (FMod2 (O1_C.modAct 0 i P v')) (O2.modAct x2 u (kOp2 P) (FMod2 v')) :=
      h4hb_modEq_trans
        (h2.1 (m' + d) _ _ (hB.2.2.2 _ _ (h1.2.2.2 _ _ hAct1C_an)) hAct2v_an hS3)
        (hMod2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u v U_m2 U_tgt _ W_tgt hM.2.2.1 hL_O2v hL_O2u
          (hL2.2.2.1.trans (hO2C_ph j).1) hMap_u_Um2 m' d _ _ hP_m2 hBv)
    exact h4hb_modEq_trans hS4
      (h4hb_modEq_symm (by simpa [hB2C] using hNear2C.self_of_nhds.2.2.2.1 j U_tgt W_tgt m' d (kOp2 P) (FMod2 v') (by simpa [hB2C] using hL2) hP_t h2v))

/-! ### 3. Clause (5): `TOp2`-Intertwining Module Overlap Descent -/

private lemma h4hb_c2C_mod5 {Lam : ℂ} {ι κ γ δ : Type} {m n : ℕ} [Fintype γ] [Fintype δ]
    (hB1 : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1_B : IndependentOperatorTuple γ} {O2_B : IndependentOperatorTuple δ}
    {O1_C : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {r1B : γ → ι} {r2B : δ → κ} {r1C : Fin m → ι} {r2C : Fin n → κ}
    {p1B : Fin m → γ} {p2B : Fin n → δ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {c2 : OpPhysicalComparison γ δ} {h2C : CalibratedAffineHom (Fin m) (Fin n)}
    {bsrc : MPt → γ → H3ModQ → Prop} {btgt : MPt → δ → H3ModQ → Prop}
    {α₂ β₂ : Type} [Fintype α₂] [Fintype β₂]
    {B1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O1_B) (fun _ => (0 : MPt)) bsrc}
    {B2 : H1SlitProjectiveCalibrationAtlasV1 (α := β₂) (fun _ => O2_B) (fun _ => c2.affHom.base 0) btgt}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1B : IsIndependentOperatorObjectV2 Lam O1_B) (hO2B : IsIndependentOperatorObjectV2 Lam O2_B)
    (hO1C : IsIndependentOperatorObjectV2 Lam O1_C) (hO2C : IsIndependentOperatorObjectV2 Lam O2_C)
    (hRef1B : IsOpFiniteRefinementV2 O1 O1_B r1B) (hRef2B : IsOpFiniteRefinementV2 O2 O2_B r2B)
    (hRef1C : IsOpFiniteRefinementV2 O1 O1_C r1C) (hRef2C : IsOpFiniteRefinementV2 O2 O2_C r2C)
    (hSky1 : h4HasLocalSkyModuleDataV1 O1 0) (hSky2 : h4HasLocalSkyModuleDataV1 O2 (c2.affHom.base 0))
    (hSky1B : h4HasLocalSkyModuleDataV1 O1_B 0) (hSky2B : h4HasLocalSkyModuleDataV1 O2_B (c2.affHom.base 0))
    (hSky1C : h4HasLocalSkyModuleDataV1 O1_C 0) (hSky2C : h4HasLocalSkyModuleDataV1 O2_C (c2.affHom.base 0))
    (hNear1B : h4IsOpRefinementNear O1 O1_B r1B 0) (hNear2B : h4IsOpRefinementNear O2 O2_B r2B (c2.affHom.base 0))
    (hNear1C : h4IsOpRefinementNear O1 O1_C r1C 0) (hNear2C : h4IsOpRefinementNear O2 O2_C r2C (c2.affHom.base 0))
    (hc2 : IsRootedOpPhysicalComparisonV1 O1_B O2_B rho E phi psi c2 B1 B2)
    (hB2C : h2C.base = c2.affHom.base)
    (hArr2C : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C) rho E phi psi h2C c2.spin)
    (hO1C_sub : ∀ a, O1_C.UY a ⊆ O1.OY (r1C a) (r1B (p1B a)) ∧
      Set.MapsTo (O1.phiY (r1C a) (r1B (p1B a))) (O1_C.UY a) (O1_B.UY (p1B a) ∩ c2.affHom.Vsrc (p1B a)))
    (hO2C_sub : ∀ b, O2_C.UY b ⊆ O2.OY (r2C b) (r2B (p2B b)) ∧
      Set.MapsTo (O2.phiY (r2C b) (r2B (p2B b))) (O2_C.UY b) (O2_B.UY (p2B b)))
    (hO1C_ph : ∀ a, O1_C.UOp a ⊆ O1.OOp (r1C a) (r1B (p1B a)) ∧
      Set.MapsTo (f1ContactSymplect (O1.phiY (r1C a) (r1B (p1B a))) (O1.cY (r1C a) (r1B (p1B a))))
        (O1_C.UOp a) (O1_B.UOp (p1B a)))
    (hO2C_ph : ∀ b, O2_C.UOp b ⊆ O2.OOp (r2C b) (r2B (p2B b)) ∧
      Set.MapsTo (f1ContactSymplect (O2.phiY (r2C b) (r2B (p2B b))) (O2.cY (r2C b) (r2B (p2B b))))
        (O2_C.UOp b) (O2_B.UOp (p2B b)))
    (hO1C_o2 : ∀ a1 a2, Set.MapsTo (f1ContactSymplect (O1.phiY (r1C a1) (r1B (p1B a1))) (O1.cY (r1C a1) (r1B (p1B a1))))
      (O1_C.OOp a1 a2) (O1_B.OOp (p1B a1) (p1B a2) ∩
        O1.O3Op (r1B (p1B a1)) (r1C a1) (r1C a2) ∩ O1.O3Op (r1B (p1B a1)) (r1B (p1B a2)) (r1C a2)))
    (hO2C_o2 : ∀ b1 b2, Set.MapsTo (f1ContactSymplect (O2.phiY (r2C b1) (r2B (p2B b1))) (O2.cY (r2C b1) (r2B (p2B b1))))
        (O2_C.OOp b1 b2) (O2_B.OOp (p2B b1) (p2B b2)) ∧
      O2_C.OOp b1 b2 ⊆ O2.O3Op (r2C b1) (r2B (p2B b1)) (r2B (p2B b2)) ∩ O2.O3Op (r2C b1) (r2C b2) (r2B (p2B b2)))
    (hPhase3 : ∀ u v, Set.MapsTo (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))))
        (opCompDtgt O1_C O2_C h2C u v) (opCompDtgt O1_B O2_B c2.affHom (p1B u) (p2B v)) ∧
      ∀ q ∈ opCompDtgt O1_C O2_C h2C u v,
        opCompPhaseMap O1_B c2.affHom (p1B u) (p2B v)
          (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))) q) =
          f1ContactSymplect (O1.phiY (r1C u) (r1B (p1B u))) (O1.cY (r1C u) (r1B (p1B u)))
            (opCompPhaseMap O1_C h2C u v q) ∧
        opCompPhaseMap O1_C h2C u v q =
          f1ContactSymplect (O1.phiY (r1B (p1B u)) (r1C u)) (O1.cY (r1B (p1B u)) (r1C u))
            (opCompPhaseMap O1_B c2.affHom (p1B u) (p2B v)
              (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))) q)))
    (hO1C_toB : ∀ a b z u, AtlasInChart O1_C.OY (O1_C.Q 0 a b z) u → AtlasInChart O1_B.OY (O1_B.Q 0 a b z) (p1B u))
    (hO2C_toB : ∀ a b z v, AtlasInChart O2_C.OY (O2_C.Q (c2.affHom.base 0) a b z) v →
      AtlasInChart O2_B.OY (O2_B.Q (c2.affHom.base 0) a b z) (p2B v))
    (hMod1NV : ∀ u, ∀ pt ∈ O1_C.modDom 0 u,
      ((O1_C.modPatch u).1 ≠ (O1_B.modPatch (p1B u)).1 → pt.1.1 ≠ 0) ∧
      ((O1_C.modPatch u).2 ≠ (O1_B.modPatch (p1B u)).2 → pt.1.2 ≠ 0))
    (hMod2NV : ∀ v, ∀ pt ∈ O2_C.modDom (c2.affHom.base 0) v,
      ((O2_C.modPatch v).1 ≠ (O2_B.modPatch (p2B v)).1 → pt.1.1 ≠ 0) ∧
      ((O2_C.modPatch v).2 ≠ (O2_B.modPatch (p2B v)).2 → pt.1.2 ≠ 0))
    (i1 i2 : Fin m) (j1 j2 : Fin n) (W_src W_ov : Set ((ℂ × ℂ) × ℂ))
    (hWso : IsOpen W_src ∧ (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src))
    (hWsS : W_src ⊆ opCompModDsrcV2 O1_C O2_C h2C i2 j2 ∩ opModDomOv O1_C 0 i2 i1)
    (hWovo : IsOpen W_ov ∧ (∀ pt ∈ W_ov, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_ov))
    (hWovS : W_ov ⊆ opCompModDovV2 O1_C O2_C h2C i1 i2 j1 j2)
    (hMapW : ∀ pt' ∈ W_ov, ∀ q1 : ℂ × ℂ,
      AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY h2C.Vsrc h2C.f
        (O1_C.Q 0 (O1_C.modPatch i1).1 (O1_C.modPatch i1).2 q1)
        (O2_C.Q (h2C.base 0) (O2_C.modPatch j1).1 (O2_C.modPatch j1).2 pt'.1) →
      (p1p1Coord (O1_C.modPatch i1) (O1_C.modPatch i2) q1, pt'.2) ∈ W_src)
    (d : ℤ) (v : OpModSec) (hv : opModIsAnalytic d W_src v) :
    let x2 := c2.affHom.base 0
    let dS := f1ZProd 0 0 (O1.COp (r1B (p1B i1)) (r1C i1) (r1C i2))
      (f1ZAdjoint 0 (O1.COp (r1B (p1B i1)) (r1B (p1B i2)) (r1C i2)))
    let dT := f1ZProd 0 0 (O2.COp (r2C j1) (r2B (p2B j1)) (r2B (p2B j2)))
      (f1ZAdjoint 0 (O2.COp (r2C j1) (r2C j2) (r2B (p2B j2))))
    let TOp2 := f1ZProd 0 0 (O2.phiOp (r2C j1) (r2B (p2B j1))
      (f1ZProd 0 0 (c2.kOp (p1B i1) (p2B j1) dS) (c2.TOp (p1B i1) (p1B i2) (p2B j1) (p2B j2)))) dT
    let FMod2 : Fin m → Fin n → OpModSec → OpModSec := fun a b =>
      O2.tauMod x2 (r2C b) (r2B (p2B b)) ∘ c2.FMod (p1B a) (p2B b) ∘ O1.tauMod 0 (r1B (p1B a)) (r1C a)
    opModEqOn W_ov (FMod2 i1 j1 (O1_C.tauMod 0 i1 i2 v))
      (O2_C.modAct (h2C.base 0) j1 TOp2 (O2_C.tauMod (h2C.base 0) j1 j2 (FMod2 i2 j2 v))) := by
  intro x2 dS dT TOp2 FMod2 d' pt0' hpt0'
  have hAt1 := h4hb_at hO1; have hLb1 := h4hb_lb hO1
  have hAt2 := h4hb_at hO2; have hLb2 := h4hb_lb hO2
  have hAt1B := h4hb_at hO1B; have hAt2B := h4hb_at hO2B
  have hMod1 := h4hb_modAt hSky1; have hMod2 := h4hb_modAt hSky2
  have hMod1B := h4hb_modAt hSky1B; have hMod2B := h4hb_modAt hSky2B
  have hMod1C := h4hb_modAt hSky1C; have hMod2C := h4hb_modAt hSky2C
  set s1 := r1C i1; set s2 := r1C i2; set t1 := r1B (p1B i1); set t2 := r1B (p1B i2)
  set u1 := r2C j1; set u2 := r2C j2; set v1 := r2B (p2B j1); set v2 := r2B (p2B j2)
  have hPs1 : O1_C.modPatch i1 = O1.modPatch s1 := (hRef1C.1 i1).1
  have hPs2 : O1_C.modPatch i2 = O1.modPatch s2 := (hRef1C.1 i2).1
  have hPt1 : O1_B.modPatch (p1B i1) = O1.modPatch t1 := (hRef1B.1 (p1B i1)).1
  have hPt2 : O1_B.modPatch (p1B i2) = O1.modPatch t2 := (hRef1B.1 (p1B i2)).1
  have hPu1 : O2_C.modPatch j1 = O2.modPatch u1 := (hRef2C.1 j1).1
  have hPu2 : O2_C.modPatch j2 = O2.modPatch u2 := (hRef2C.1 j2).1
  have hPv1 : O2_B.modPatch (p2B j1) = O2.modPatch v1 := (hRef2B.1 (p2B j1)).1
  have hPv2 : O2_B.modPatch (p2B j2) = O2.modPatch v2 := (hRef2B.1 (p2B j2)).1
  -- Local sky homeomorphism ψ / ψInv around pt0'.1 from hc2's rooted cover
  rcases hc2.2.2.2.2.2.2.2.2.2.2 with ⟨cover, hCov, _⟩
  rcases hCov (O2.modPatch u1).1 (O2.modPatch u1).2 pt0'.1 with ⟨R, _, w0, hP1_0, hw0_win⟩
  set σ1 := O1.modPatch s1; set σ2 := O1.modPatch s2; set τ1 := O2.modPatch u1; set τ2 := O2.modPatch u2
  set σR := O1_B.modPatch R.P.i; set τR := O2_B.modPatch R.P.j
  let toQ : ℂ × ℂ → H3ModQ := fun z => ![z.1, z.2]
  let ofQ : H3ModQ → ℂ × ℂ := fun z => (z 0, z 1)
  have hToQ_cont : Continuous toQ := by
    refine continuous_pi fun a => ?_; fin_cases a
    · exact continuous_fst
    · exact continuous_snd
  have hOfQ_cont : Continuous ofQ := ((continuous_apply 0).prodMk (continuous_apply 1))
  have hToOf : ∀ z : H3ModQ, toQ (ofQ z) = z := fun z => by ext a; fin_cases a <;> rfl
  let ψ : ℂ × ℂ → ℂ × ℂ := fun q' => p1p1Coord σR σ1 (ofQ (R.P.angle (toQ (p1p1Coord τ1 τR q'))))
  let ψInv : ℂ × ℂ → ℂ × ℂ := fun q => p1p1Coord τR τ1 (ofQ (R.P.angleInv (toQ (p1p1Coord σ1 σR q))))
  -- Extract q0_C matching pt0'
  rcases (hWovS hpt0').2.1.2 with ⟨q0_C, hq0_S, hq0_Mp⟩
  have hpt0'_T : pt0' ∈ opCompModDtgt O1_C O2_C h2C i1 j1 := (hWovS hpt0').2.1.1
  have hMp0_B : AtlasMapsTo O1_B.OY O1_B.phiY O2_B.OY O2_B.phiY c2.affHom.Vsrc c2.affHom.f
      (O1_B.Q 0 σ1.1 σ1.2 q0_C) (O2_B.Q x2 τ1.1 τ1.2 pt0'.1) :=
    h4hb_map_CtoB hO1 hO2 hO1B hO2B hO1C hO2C hNear1B hNear2B hNear1C hNear2C hc2.1 hArr2C
      hO1C_sub hO2C_sub hPhase3 hO1C_toB hO2C_toB i1 j1 σ1.1 σ1.2 τ1.1 τ1.2 q0_C pt0'.1 pt0'.2 (hWovo.2 pt0' hpt0').1
      (by simpa [hPs1] using hq0_S.2.1) (by simpa [hPs1] using hq0_S.2.2.1)
      (by simpa [hPu1, hB2C] using hpt0'_T.2.1) (by simpa [hPu1, hB2C] using hpt0'_T.2.2)
      (by simpa [hPs1, hPu1, hB2C] using hq0_Mp)
  have hw0_Vt : toQ w0 ∈ R.P.target := R.in_parent hw0_win
  have hR0 := R.P.spec.2.2.2.2.2.2.2.1 (toQ w0) hw0_Vt
  have hSame1B_0 : AtlasSame O1_B.OY O1_B.phiY (O1_B.Q 0 σR.1 σR.2 (ofQ (R.P.angle (toQ w0)))) (O1_B.Q 0 σ1.1 σ1.2 q0_C) := by
    have hInvR := hc2.1.2.2.2.2.2.2.2.2.1 _ _ hR0.2.2
    have hInv0 := hc2.1.2.2.2.2.2.2.2.2.1 _ _ hMp0_B
    have hSameT := (h4hb_skyAt hSky2B).1 _ _ _ _ _ _ hP1_0
    rcases hInvR with ⟨pR, hPR, hPRv, hfPR⟩
    rcases hInv0 with ⟨p0, hP0, hP0v, hfP0⟩
    have hSameP := h4hb_same_trans hAt2B (h4hb_same_symm hAt2B hPR)
      (h4hb_same_trans hAt2B (h4hb_same_symm hAt2B hSameT) hP0)
    exact h4hb_same_trans hAt1B (h4hb_same_symm hAt1B hfPR)
      (h4hb_same_trans hAt1B (hc2.1.2.2.2.2.2.2.2.1.1 pR p0 hPRv hP0v hSameP) hfP0)
  have hP1_src0 := (h4hb_skyAt hSky1B).2.1.1 _ _ _ _ _ _ hSame1B_0
  have hP1_0' := h4hb_p1p1_of_same hP1_0
  have hP1_src0' := h4hb_p1p1_of_same hP1_src0
  -- Open domains N_tgt, N_src where ψ and ψInv are continuous mutual inverses
  let N_tgt0 : Set (ℂ × ℂ) :=
    {q' | ((τ1.1 ≠ τR.1 → q'.1 ≠ 0) ∧ (τ1.2 ≠ τR.2 → q'.2 ≠ 0)) ∧
      toQ (p1p1Coord τ1 τR q') ∈ R.P.target ∧
      ((σR.1 ≠ σ1.1 → (ofQ (R.P.angle (toQ (p1p1Coord τ1 τR q')))).1 ≠ 0) ∧
       (σR.2 ≠ σ1.2 → (ofQ (R.P.angle (toQ (p1p1Coord τ1 τR q')))).2 ≠ 0))}
  let N_src0 : Set (ℂ × ℂ) :=
    {q | ((σ1.1 ≠ σR.1 → q.1 ≠ 0) ∧ (σ1.2 ≠ σR.2 → q.2 ≠ 0)) ∧
      toQ (p1p1Coord σ1 σR q) ∈ R.P.source ∧
      ((τR.1 ≠ τ1.1 → (ofQ (R.P.angleInv (toQ (p1p1Coord σ1 σR q)))).1 ≠ 0) ∧
       (τR.2 ≠ τ1.2 → (ofQ (R.P.angleInv (toQ (p1p1Coord σ1 σR q)))).2 ≠ 0))}
  have hC_tR : ContinuousOn (fun q' => toQ (p1p1Coord τ1 τR q'))
      {q' | (τ1.1 ≠ τR.1 → q'.1 ≠ 0) ∧ (τ1.2 ≠ τR.2 → q'.2 ≠ 0)} :=
    hToQ_cont.comp_continuousOn (h4hb_p1p1_contOn τ1 τR)
  have hC_sR : ContinuousOn (fun q => toQ (p1p1Coord σ1 σR q))
      {q | (σ1.1 ≠ σR.1 → q.1 ≠ 0) ∧ (σ1.2 ≠ σR.2 → q.2 ≠ 0)} :=
    hToQ_cont.comp_continuousOn (h4hb_p1p1_contOn σ1 σR)
  have hNt0_open : IsOpen N_tgt0 := by
    have hTgtOp : IsOpen R.P.target := Metric.isOpen_ball (x := ![R.P.center.1, R.P.center.2]) (ε := R.P.radius)
    have hA := hC_tR.isOpen_inter_preimage (h4hb_p1p1_open τ1 τR) hTgtOp
    have hC_ang : ContinuousOn (fun q' => ofQ (R.P.angle (toQ (p1p1Coord τ1 τR q'))))
        ({q' | (τ1.1 ≠ τR.1 → q'.1 ≠ 0) ∧ (τ1.2 ≠ τR.2 → q'.2 ≠ 0)} ∩ (fun q' => toQ (p1p1Coord τ1 τR q')) ⁻¹' R.P.target) :=
      hOfQ_cont.comp_continuousOn (R.P.spec.2.2.2.2.2.1.continuousOn.comp (hC_tR.mono Set.inter_subset_left) Set.inter_subset_right)
    have hB := hC_ang.isOpen_inter_preimage hA (h4hb_p1p1_open σR σ1)
    have hEq : N_tgt0 =
        ({q' | (τ1.1 ≠ τR.1 → q'.1 ≠ 0) ∧ (τ1.2 ≠ τR.2 → q'.2 ≠ 0)} ∩ (fun q' => toQ (p1p1Coord τ1 τR q')) ⁻¹' R.P.target) ∩
        (fun q' => ofQ (R.P.angle (toQ (p1p1Coord τ1 τR q')))) ⁻¹' {q | (σR.1 ≠ σ1.1 → q.1 ≠ 0) ∧ (σR.2 ≠ σ1.2 → q.2 ≠ 0)} :=
      Set.ext fun _ => ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
    rw [hEq]; exact hB
  have hNs0_open : IsOpen N_src0 := by
    have hA := hC_sR.isOpen_inter_preimage (h4hb_p1p1_open σ1 σR) R.P.spec.2.1
    have hC_inv : ContinuousOn (fun q => ofQ (R.P.angleInv (toQ (p1p1Coord σ1 σR q))))
        ({q | (σ1.1 ≠ σR.1 → q.1 ≠ 0) ∧ (σ1.2 ≠ σR.2 → q.2 ≠ 0)} ∩ (fun q => toQ (p1p1Coord σ1 σR q)) ⁻¹' R.P.source) :=
      hOfQ_cont.comp_continuousOn (R.P.spec.2.2.2.2.2.2.1.continuousOn.comp (hC_sR.mono Set.inter_subset_left) Set.inter_subset_right)
    have hB := hC_inv.isOpen_inter_preimage hA (h4hb_p1p1_open τR τ1)
    have hEq : N_src0 =
        ({q | (σ1.1 ≠ σR.1 → q.1 ≠ 0) ∧ (σ1.2 ≠ σR.2 → q.2 ≠ 0)} ∩ (fun q => toQ (p1p1Coord σ1 σR q)) ⁻¹' R.P.source) ∩
        (fun q => ofQ (R.P.angleInv (toQ (p1p1Coord σ1 σR q)))) ⁻¹' {q' | (τR.1 ≠ τ1.1 → q'.1 ≠ 0) ∧ (τR.2 ≠ τ1.2 → q'.2 ≠ 0)} :=
      Set.ext fun _ => ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
    rw [hEq]; exact hB
  have hPsi_cont : ContinuousOn ψ N_tgt0 :=
    (h4hb_p1p1_contOn σR σ1).comp
      (hOfQ_cont.comp_continuousOn (R.P.spec.2.2.2.2.2.1.continuousOn.comp (hC_tR.mono fun _ h => h.1) (fun _ h => h.2.1)))
      (fun _ h => h.2.2)
  have hPsiInv_cont : ContinuousOn ψInv N_src0 :=
    (h4hb_p1p1_contOn τR τ1).comp
      (hOfQ_cont.comp_continuousOn (R.P.spec.2.2.2.2.2.2.1.continuousOn.comp (hC_sR.mono fun _ h => h.1) (fun _ h => h.2.1)))
      (fun _ h => h.2.2)
  let N_tgt : Set (ℂ × ℂ) := {q' ∈ N_tgt0 | ψ q' ∈ N_src0}
  let N_src : Set (ℂ × ℂ) := {q ∈ N_src0 | ψInv q ∈ N_tgt}
  have hNt_open : IsOpen N_tgt := hPsi_cont.isOpen_inter_preimage hNt0_open hNs0_open
  have hNs_open : IsOpen N_src := hPsiInv_cont.isOpen_inter_preimage hNs0_open hNt_open
  have hPsi_left : ∀ q' ∈ N_tgt0, ψInv (ψ q') = q' := fun q' hq' => by
    dsimp only [ψ, ψInv]
    rw [h4hb_p1p1_invol, hToOf, (R.P.spec.2.2.2.2.2.2.2.1 _ hq'.2.1).2.1]
    change p1p1Coord τR τ1 (p1p1Coord τ1 τR q') = q'; exact h4hb_p1p1_invol τ1 τR q'
  have hPsi_right : ∀ q ∈ N_src0, ψ (ψInv q) = q := fun q hq => by
    dsimp only [ψ, ψInv]
    rw [h4hb_p1p1_invol, hToOf, (R.P.spec.2.2.2.2.2.2.2.2.1 _ hq.2.1).2]
    change p1p1Coord σR σ1 (p1p1Coord σ1 σR q) = q; exact h4hb_p1p1_invol σ1 σR q
  have hPsi_mapsB : ∀ q' ∈ N_tgt0,
      AtlasMapsTo O1_B.OY O1_B.phiY O2_B.OY O2_B.phiY c2.affHom.Vsrc c2.affHom.f
        (O1_B.Q 0 σ1.1 σ1.2 (ψ q')) (O2_B.Q x2 τ1.1 τ1.2 q') := fun q' hq' => by
    have hR := (R.P.spec.2.2.2.2.2.2.2.1 _ hq'.2.1).2.2
    have hS1 := (h4hb_skyAt hSky1B).1 _ _ _ _ _ _ (h4hb_p1p1_same hq'.2.2.1 hq'.2.2.2)
    have hS2 := (h4hb_skyAt hSky2B).1 _ _ _ _ _ _ (h4hb_p1p1_same hq'.1.1 hq'.1.2)
    exact h4hb_mapsTo_congr hAt1B hAt2B hS1 (h4hb_same_symm hAt2B hS2) hR
  have hpt0'_Nt0 : pt0'.1 ∈ N_tgt0 :=
    ⟨⟨hP1_0'.1, hP1_0'.2.1⟩, by rw [← hP1_0'.2.2]; exact hw0_Vt,
     by rw [← hP1_0'.2.2]; exact ⟨hP1_src0'.1, hP1_src0'.2.1⟩⟩
  have hpt0'_Nt : pt0'.1 ∈ N_tgt := by
    refine ⟨hpt0'_Nt0, ?_⟩
    have hS1 : (σ1.1 ≠ σR.1 → (ψ pt0'.1).1 ≠ 0) ∧ (σ1.2 ≠ σR.2 → (ψ pt0'.1).2 ≠ 0) :=
      ⟨fun hne => by
         have hnz : R.P.angle (toQ (p1p1Coord τ1 τR pt0'.1)) 0 ≠ 0 := hpt0'_Nt0.2.2.1 hne.symm
         dsimp only [ψ, ofQ, p1p1Coord, p1FactorCoord]; simp only [hne.symm, ↓reduceIte]; exact inv_ne_zero hnz,
       fun hne => by
         have hnz : R.P.angle (toQ (p1p1Coord τ1 τR pt0'.1)) 1 ≠ 0 := hpt0'_Nt0.2.2.2 hne.symm
         dsimp only [ψ, ofQ, p1p1Coord, p1FactorCoord]; simp only [hne.symm, ↓reduceIte]; exact inv_ne_zero hnz⟩
    have hInS : toQ (p1p1Coord σ1 σR (ψ pt0'.1)) ∈ R.P.source := by
      dsimp only [ψ]; rw [h4hb_p1p1_invol, hToOf]; exact (R.P.spec.2.2.2.2.2.2.2.1 _ hpt0'_Nt0.2.1).1
    have hInv0 : ofQ (R.P.angleInv (toQ (p1p1Coord σ1 σR (ψ pt0'.1)))) = p1p1Coord τ1 τR pt0'.1 := by
      dsimp only [ψ]; rw [h4hb_p1p1_invol, hToOf, (R.P.spec.2.2.2.2.2.2.2.1 _ hpt0'_Nt0.2.1).2.1]; rfl
    refine ⟨hS1, hInS, ?_⟩
    rw [hInv0]
    exact ⟨fun hne => by have hnz := hpt0'_Nt0.1.1 hne.symm; simp [p1p1Coord, p1FactorCoord, hne.symm, hnz],
      fun hne => by have hnz := hpt0'_Nt0.1.2 hne.symm; simp [p1p1Coord, p1FactorCoord, hne.symm, hnz]⟩
  -- Build local conic open domains W_ov0, W_s1, W_t2, W_t1, W_u2, W_v2, W_v1
  let W_ov0 : Set ((ℂ × ℂ) × ℂ) := {pt' ∈ W_ov | pt'.1 ∈ N_tgt}
  let W_s1 : Set ((ℂ × ℂ) × ℂ) := {pt | pt.1 ∈ N_src ∧ (ψInv pt.1, pt.2) ∈ W_ov0}
  have hWov0_oc : IsOpen W_ov0 ∧ (∀ pt ∈ W_ov0, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_ov0) :=
    ⟨hWovo.1.inter (hNt_open.preimage continuous_fst),
     fun pt hpt => ⟨(hWovo.2 pt hpt.1).1, fun c hc => ⟨(hWovo.2 pt hpt.1).2 c hc, hpt.2⟩⟩⟩
  have hWs1_oc : IsOpen W_s1 ∧ (∀ pt ∈ W_s1, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_s1) := by
    have hC : ContinuousOn (fun pt : (ℂ × ℂ) × ℂ => (ψInv pt.1, pt.2)) {pt | pt.1 ∈ N_src} :=
      ((hPsiInv_cont.mono fun _ h => h.1).comp continuous_fst.continuousOn fun _ h => h).prodMk continuous_snd.continuousOn
    refine ⟨by
        have hEq : W_s1 = (Prod.fst ⁻¹' N_src) ∩ (fun pt : (ℂ × ℂ) × ℂ => (ψInv pt.1, pt.2)) ⁻¹' W_ov0 :=
          Set.ext fun _ => Iff.rfl
        rw [hEq]; exact hC.isOpen_inter_preimage (hNs_open.preimage continuous_fst) hWov0_oc.1,
      fun pt hpt => ⟨(hWov0_oc.2 _ hpt.2).1, fun c hc => ⟨hpt.1, (hWov0_oc.2 _ hpt.2).2 c hc⟩⟩⟩
  -- Uniqueness: on W_ov0, ψ pt'.1 is the unique q1 matching pt' under h2C.f
  have hPsi_uniq : ∀ pt' ∈ W_ov0, ∀ q1 : ℂ × ℂ,
      AtlasMapsTo O1_B.OY O1_B.phiY O2_B.OY O2_B.phiY c2.affHom.Vsrc c2.affHom.f
        (O1_B.Q 0 σ1.1 σ1.2 q1) (O2_B.Q x2 τ1.1 τ1.2 pt'.1) → q1 = ψ pt'.1 := fun pt' hpt' q1 hMpB => by
    have hInv1 := hc2.1.2.2.2.2.2.2.2.2.1 _ _ hMpB
    have hInv2 := hc2.1.2.2.2.2.2.2.2.2.1 _ _ (hPsi_mapsB pt'.1 hpt'.2.1)
    rcases hInv1 with ⟨p1, hP1, hP1v, hfP1⟩; rcases hInv2 with ⟨p2, hP2, hP2v, hfP2⟩
    have hSameQ := h4hb_same_trans hAt1B (h4hb_same_symm hAt1B hfP1)
      (h4hb_same_trans hAt1B (hc2.1.2.2.2.2.2.2.2.1.1 p1 p2 hP1v hP2v
        (h4hb_same_trans hAt2B (h4hb_same_symm hAt2B hP1) hP2)) hfP2)
    have hEq := (h4hb_p1p1_of_same ((h4hb_skyAt hSky1B).2.1.1 _ _ _ _ _ _ hSameQ)).2.2
    simpa [p1p1Coord, p1FactorCoord] using hEq.symm
  have hWov0_match : ∀ pt' ∈ W_ov0,
      (ψ pt'.1, pt'.2) ∈ opCompModDsrc O1_C O2_C h2C i1 j1 ∧
      AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY h2C.Vsrc h2C.f
        (O1_C.Q 0 σ1.1 σ1.2 (ψ pt'.1)) (O2_C.Q x2 τ1.1 τ1.2 pt'.1) := fun pt' hpt' => by
    rcases (hWovS hpt'.1).2.1.2 with ⟨q1, hq1S, hq1Mp⟩
    have hT := (hWovS hpt'.1).2.1.1
    have hMpB := h4hb_map_CtoB hO1 hO2 hO1B hO2B hO1C hO2C hNear1B hNear2B hNear1C hNear2C hc2.1 hArr2C
      hO1C_sub hO2C_sub hPhase3 hO1C_toB hO2C_toB i1 j1 σ1.1 σ1.2 τ1.1 τ1.2 q1 pt'.1 pt'.2 (hWov0_oc.2 pt' hpt').1
      (by simpa [hPs1] using hq1S.2.1) (by simpa [hPs1] using hq1S.2.2.1)
      (by simpa [hPu1, hB2C] using hT.2.1) (by simpa [hPu1, hB2C] using hT.2.2)
      (by simpa [hPs1, hPu1, hB2C] using hq1Mp)
    have hEq := hPsi_uniq pt' hpt' q1 hMpB
    rw [← hEq]; exact ⟨hq1S, by simpa [hPs1, hPu1, hB2C] using hq1Mp⟩
  have hPr_C1 : OpCompModPair O1_C O2_C h2C i1 j1 W_s1 W_ov0 := by
    refine ⟨hWs1_oc.1, hWs1_oc.2, fun pt hpt => ?_, hWov0_oc.1, hWov0_oc.2, fun pt' hpt' => (hWovS hpt'.1).2.1,
      fun pt' hpt' => ?_⟩
    · have hM := hWov0_match _ hpt.2
      rw [hPsi_right pt.1 hpt.1.1] at hM
      exact ⟨hM.1, ψInv pt.1, (hWovS hpt.2.1).2.1.1, by simpa [hPs1, hPu1, hB2C] using hM.2⟩
    · have hM := hWov0_match pt' hpt'
      exact ⟨ψ pt'.1, ⟨⟨hpt'.2.2, by rw [hPsi_left pt'.1 hpt'.2.1]; exact hpt'.2⟩,
        by rw [hPsi_left pt'.1 hpt'.2.1]; exact hpt'⟩, by simpa [hPs1, hPu1, hB2C] using hM.2⟩
  have hOv_C12 : OpModOvPair O1_C 0 i1 i2 W_src W_s1 := by
    refine ⟨hWso.1, hWso.2, fun _ h => (hWsS h).2, hWs1_oc.1, hWs1_oc.2, fun pt hpt => ?_, fun pt hpt => ?_⟩
    · have hM := hWov0_match _ hpt.2; rw [hPsi_right pt.1 hpt.1.1] at hM
      have hS2 : (p1p1Coord σ1 σ2 pt.1, pt.2) ∈ W_src := by
        simpa [hPs1, hPs2] using hMapW _ hpt.2.1 pt.1 (by simpa [hPs1, hPu1, hB2C] using hM.2)
      have hOv21 := (hWsS hS2).2; dsimp only [opModDomOv] at hOv21; rw [hPs1, hPs2] at hOv21
      have hNV12_1 : σ1.1 ≠ σ2.1 → pt.1.1 ≠ 0 := fun hne => by
        have hnz := hOv21.2.1 hne.symm; dsimp only [p1p1Coord, p1FactorCoord] at hnz; simp only [hne, ↓reduceIte] at hnz
        exact fun h0 => hnz (by rw [h0, inv_zero])
      have hNV12_2 : σ1.2 ≠ σ2.2 → pt.1.2 ≠ 0 := fun hne => by
        have hnz := hOv21.2.2.1 hne.symm; dsimp only [p1p1Coord, p1FactorCoord] at hnz; simp only [hne, ↓reduceIte] at hnz
        exact fun h0 => hnz (by rw [h0, inv_zero])
      have hSame := (h4hb_skyAt hSky1C).1 _ _ _ _ _ _ (h4hb_p1p1_same hNV12_1 hNV12_2)
      have hEqY : atlasCoord O1_C.phiY (O1_C.Q 0 σ1.1 σ1.2 pt.1) i1 =
          O1_C.phiY i2 i1 (atlasCoord O1_C.phiY (O1_C.Q 0 σ2.1 σ2.2 (p1p1Coord σ1 σ2 pt.1)) i2) :=
        (h4hb_same_trans (h4hb_at hO1C) (h4hb_same_symm (h4hb_at hO1C) (h4hb_in_same_coord hOv21.2.2.2.1))
          (h4hb_same_trans (h4hb_at hO1C) (h4hb_same_symm (h4hb_at hO1C) hSame)
            (h4hb_in_same_coord (by simpa [hPs1] using hM.1.2.1)))).2.symm
      refine ⟨hM.1.1, by rw [hPs1, hPs2]; exact hNV12_1,
        by rw [hPs1, hPs2]; exact hNV12_2,
        hM.1.2.1, by rw [hPs1]; exact (h4hb_same_trans (h4hb_at hO1C) hSame (h4hb_in_same_coord hOv21.2.2.2.1)).1,
        ?_, by rw [hPs1, hPs2]; exact hOv21.1⟩
      rw [hPs1, hEqY]
      exact h4hb_c2p_symp_mem (hO1C.1.2.1 i1 i2).2.1
        (h4hb_c_ne (h4hb_at hO1C) (h4hb_lb hO1C) (h4hb_oop_c2p hO1C (hWs1_oc.2 pt hpt).1 hOv21.2.2.2.2.2.1))
        (hWs1_oc.2 pt hpt).1 ((h4hb_oop hO1C i2 i1).2 hOv21.2.2.2.2.2.1)
    · have hM := hWov0_match _ hpt.2; rw [hPsi_right pt.1 hpt.1.1] at hM
      exact hMapW _ hpt.2.1 pt.1 (by simpa [hPs1, hPu1, hB2C] using hM.2)
  -- Pullback domains W_t2, W_t1, W_u2, W_v2, W_v1
  let W_t2 : Set ((ℂ × ℂ) × ℂ) :=
    {pt | ((O1.modPatch t2).1 ≠ σ2.1 → pt.1.1 ≠ 0) ∧ ((O1.modPatch t2).2 ≠ σ2.2 → pt.1.2 ≠ 0) ∧
      (p1p1Coord (O1.modPatch t2) σ2 pt.1, pt.2) ∈ W_src}
  let W_t1 : Set ((ℂ × ℂ) × ℂ) :=
    {pt | ((O1.modPatch t1).1 ≠ σ1.1 → pt.1.1 ≠ 0) ∧ ((O1.modPatch t1).2 ≠ σ1.2 → pt.1.2 ≠ 0) ∧
      (p1p1Coord (O1.modPatch t1) σ1 pt.1, pt.2) ∈ W_s1}
  let W_u2 : Set ((ℂ × ℂ) × ℂ) :=
    {pt | (τ2.1 ≠ τ1.1 → pt.1.1 ≠ 0) ∧ (τ2.2 ≠ τ1.2 → pt.1.2 ≠ 0) ∧ (p1p1Coord τ2 τ1 pt.1, pt.2) ∈ W_ov0}
  let W_v2 : Set ((ℂ × ℂ) × ℂ) :=
    {pt | ((O2.modPatch v2).1 ≠ τ2.1 → pt.1.1 ≠ 0) ∧ ((O2.modPatch v2).2 ≠ τ2.2 → pt.1.2 ≠ 0) ∧
      (p1p1Coord (O2.modPatch v2) τ2 pt.1, pt.2) ∈ W_u2}
  let W_v1 : Set ((ℂ × ℂ) × ℂ) :=
    {pt | ((O2.modPatch v1).1 ≠ τ1.1 → pt.1.1 ≠ 0) ∧ ((O2.modPatch v1).2 ≠ τ1.2 → pt.1.2 ≠ 0) ∧
      (p1p1Coord (O2.modPatch v1) τ1 pt.1, pt.2) ∈ W_ov0}
  have hWt2_oc := h4hb_pullback_open_conic (O1.modPatch t2) σ2 hWso.1 hWso.2
  have hWt1_oc := h4hb_pullback_open_conic (O1.modPatch t1) σ1 hWs1_oc.1 hWs1_oc.2
  have hWu2_oc := h4hb_pullback_open_conic τ2 τ1 hWov0_oc.1 hWov0_oc.2
  have hWv2_oc := h4hb_pullback_open_conic (O2.modPatch v2) τ2 hWu2_oc.1 hWu2_oc.2
  have hWv1_oc := h4hb_pullback_open_conic (O2.modPatch v1) τ1 hWov0_oc.1 hWov0_oc.2
  -- Phase domains U_t1, U_v1, U_ov0
  let Dtgt1B := {q ∈ opCompDtgt O1_B O2_B c2.affHom (p1B i1) (p2B j1) |
    atlasCoord O1_B.phiY (c2.affHom.fInv (p2B j1, f1PhaseToContact q)) (p1B i1) ∈ c2.affHom.Vsrc (p1B i1)}
  let Dtgt2B := {q ∈ opCompDtgt O1_B O2_B c2.affHom (p1B i2) (p2B j2) |
    atlasCoord O1_B.phiY (c2.affHom.fInv (p2B j2, f1PhaseToContact q)) (p1B i2) ∈ c2.affHom.Vsrc (p1B i2)}
  have hDt1B := h4hb_dtgtV_oc hO1B hO2B hc2.1 (p1B i1) (p2B j1)
  have hDt2B := h4hb_dtgtV_oc hO1B hO2B hc2.1 (p1B i2) (p2B j2)
  let U_t1 : Set F1PhasePt := O1_B.OOp (p1B i1) (p1B i2) ∩ O1.O3Op t1 s1 s2 ∩ O1.O3Op t1 t2 s2
  let U_v1 : Set F1PhasePt := {q ∈ O2_B.OOp (p2B j1) (p2B j2) ∩ Dtgt1B ∩ O2.OOp v1 u1 |
    opCompPhaseMap O1_B c2.affHom (p1B i1) (p2B j1) q ∈ U_t1 ∧
    f1ContactSymplect (O2_B.phiY (p2B j1) (p2B j2)) (O2_B.cY (p2B j1) (p2B j2)) q ∈ Dtgt2B}
  let U_ov0 : Set F1PhasePt := {q ∈ O2_C.OOp j1 j2 ∩ O2.OOp u1 v1 |
    f1ContactSymplect (O2.phiY u1 v1) (O2.cY u1 v1) q ∈ U_v1}
  have hUt1_oc : IsOpen U_t1 ∧ f1IsConic U_t1 :=
    ⟨((hO1B.1.2.1 _ _).1.inter (hO1.1.2.2.1 t1 s1 s2).1).inter (hO1.1.2.2.1 t1 t2 s2).1,
     fun q hq c hc => ⟨⟨(hO1B.1.2.1 _ _).2.1 q hq.1.1 c hc, (hO1.1.2.2.1 t1 s1 s2).2.1 q hq.1.2 c hc⟩,
       (hO1.1.2.2.1 t1 t2 s2).2.1 q hq.2 c hc⟩⟩
  have hUv1_oc : IsOpen U_v1 ∧ f1IsConic U_v1 := by
    have hB : IsOpen (O2_B.OOp (p2B j1) (p2B j2) ∩ Dtgt1B ∩ O2.OOp v1 u1) :=
      ((hO2B.1.2.1 _ _).1.inter hDt1B.1).inter (hO2.1.2.1 v1 u1).1
    have hA := (hDt1B.2.2.1.mono fun _ h => h.1.2).isOpen_inter_preimage hB hUt1_oc.1
    have hC := ((h4hb_symp_contOn hO2B (p2B j1) (p2B j2)).mono fun _ h => h.1.1.1).isOpen_inter_preimage hA hDt2B.1
    have hEq : U_v1 = ((O2_B.OOp (p2B j1) (p2B j2) ∩ Dtgt1B ∩ O2.OOp v1 u1) ∩
        opCompPhaseMap O1_B c2.affHom (p1B i1) (p2B j1) ⁻¹' U_t1) ∩
        f1ContactSymplect (O2_B.phiY (p2B j1) (p2B j2)) (O2_B.cY (p2B j1) (p2B j2)) ⁻¹' Dtgt2B :=
      Set.ext fun _ => ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
    refine ⟨by rw [hEq]; exact hC,
      fun q hq c hc => ⟨⟨⟨(hO2B.1.2.1 _ _).2.1 q hq.1.1.1 c hc, hDt1B.2.1 q hq.1.1.2 c hc⟩, (hO2.1.2.1 v1 u1).2.1 q hq.1.2 c hc⟩,
        ⟨by show opCompPhaseMap _ _ _ _ (q.1, c • q.2) ∈ U_t1; rw [hDt1B.2.2.2 q hq.1.1.2 c hc]; exact hUt1_oc.2 _ hq.2.1 c hc,
         by show f1ContactSymplect _ _ (q.1, c • q.2) ∈ Dtgt2B; rw [h4hb_symp_smul _ _ hc]; exact hDt2B.2.1 _ hq.2.2 c hc⟩⟩⟩
  have hUov0_oc : IsOpen U_ov0 ∧ f1IsConic U_ov0 :=
    ⟨((h4hb_symp_contOn hO2 u1 v1).mono Set.inter_subset_right).isOpen_inter_preimage
      ((hO2C.1.2.1 j1 j2).1.inter (hO2.1.2.1 u1 v1).1) hUv1_oc.1,
     fun q hq c hc => ⟨⟨(hO2C.1.2.1 j1 j2).2.1 q hq.1.1 c hc, (hO2.1.2.1 u1 v1).2.1 q hq.1.2 c hc⟩,
       by show f1ContactSymplect _ _ (q.1, c • q.2) ∈ U_v1; rw [h4hb_symp_smul _ _ hc]; exact hUv1_oc.2 _ hq.2 c hc⟩⟩
  have hUv1_dov : U_v1 ⊆ opCompDov O1_B O2_B c2.affHom (p1B i1) (p1B i2) (p2B j1) (p2B j2) := fun q hq => by
    have hP := h4hb_symp_p2c (Φ := O2_B.phiY (p2B j1) (p2B j2))
      (h4hb_c_ne hAt2B (h4hb_lb hO2B) ((h4hb_oop hO2B _ _).1 hq.1.1.1)) ((h4hb_uop hO2B (p2B j1)).1 hq.1.1.2.1.1)
    exact ⟨hq.1.1.1, hq.1.1.2.1.2.1, by rw [← hP]; exact hq.2.2.1.2.1, hq.1.1.2.1.2.2.1,
      by rw [← hP]; exact hq.2.2.1.2.2.1, hq.2.1.1.1, hq.2.2.1.2.2.2⟩
  -- Symplectization commutation on O2_C.OOp j1 j2
  have hSymp2_comm : ∀ q ∈ O2_C.OOp j1 j2,
      f1ContactSymplect (O2.phiY u2 v2) (O2.cY u2 v2) (f1ContactSymplect (O2_C.phiY j1 j2) (O2_C.cY j1 j2) q) =
      f1ContactSymplect (O2_B.phiY (p2B j1) (p2B j2)) (O2_B.cY (p2B j1) (p2B j2))
        (f1ContactSymplect (O2.phiY u1 v1) (O2.cY u1 v1) q) := fun q hq => by
    have hq0 : q.2 0 ≠ 0 := (h4hb_uop hO2C j1).1 ((hO2C.1.2.1 j1 j2).2.2 hq)
    have hq2C := (h4hb_oop hO2C j1 j2).1 hq
    have hR2C := hRef2C.2.2.2.2.2.2.1 j1 j2 (f1PhaseToContact q) hq2C
    have hq2B := (h4hb_oop hO2B _ _).1 ((hO2C_o2 j1 j2).1 hq)
    have hR2B := hRef2B.2.2.2.2.2.2.1 (p2B j1) (p2B j2) (f1PhaseToContact (f1ContactSymplect (O2.phiY u1 v1) (O2.cY u1 v1) q)) hq2B
    have hc_u1v1 := h4hb_c_ne hAt2 hLb2 ((h4hb_oop hO2 u1 v1).1 ((hO2C_ph j1).1 ((hO2C.1.2.1 j1 j2).2.2 hq)))
    have hc_u1u2 := h4hb_c_ne hAt2 hLb2 ((hRef2C.2.1 j1 j2).1 hq2C)
    have hP2 := h4hb_symp_p2c (Φ := O2.phiY u1 v1) hc_u1v1 hq0
    have hP1 : f1PhaseToContact (f1ContactSymplect (O2_C.phiY j1 j2) (O2_C.cY j1 j2) q) = O2.phiY u1 u2 (f1PhaseToContact q) := by
      have h := h4hb_symp_p2c (Φ := O2_C.phiY j1 j2) (c := O2_C.cY j1 j2) (by rw [hR2C.2.1]; exact hc_u1u2) hq0
      rwa [hR2C.1] at h
    have hAt2_a := hAt2.2.2.2.2.2.2.1 u1 v1 v2 (f1PhaseToContact q)
      ((h4hb_oop hO2 u1 v1).1 ((hO2C_ph j1).1 ((hO2C.1.2.1 j1 j2).2.2 hq))) (by rw [← hP2]; exact (hRef2B.2.1 _ _).1 hq2B)
    have hIn_u2v2 : O2.phiY u1 u2 (f1PhaseToContact q) ∈ O2.OY u2 v2 := by
      have h := (h4hb_oop hO2 u2 v2).1 (hO2.2.2.2.2.2.2.1 u1 u2 v2 ((hO2C_o2 j1 j2).2 hq).2)
      rwa [h4hb_symp_p2c (Φ := O2.phiY u1 u2) hc_u1u2 hq0] at h
    have hAt2_b := hAt2.2.2.2.2.2.2.1 u1 u2 v2 (f1PhaseToContact q) ((hRef2C.2.1 j1 j2).1 hq2C) hIn_u2v2
    have hLb2_a := hLb2.2.2 u1 v1 v2 (f1PhaseToContact q)
      ((h4hb_oop hO2 u1 v1).1 ((hO2C_ph j1).1 ((hO2C.1.2.1 j1 j2).2.2 hq))) (by rw [← hP2]; exact (hRef2B.2.1 _ _).1 hq2B)
    have hLb2_b := hLb2.2.2 u1 u2 v2 (f1PhaseToContact q) ((hRef2C.2.1 j1 j2).1 hq2C) hIn_u2v2
    have hScale : (O2.cY u2 v2 (O2.phiY u1 u2 (f1PhaseToContact q)))⁻¹ * ((O2.cY u1 u2 (f1PhaseToContact q))⁻¹ * q.2 0) =
        (O2.cY v1 v2 (O2.phiY u1 v1 (f1PhaseToContact q)))⁻¹ * ((O2.cY u1 v1 (f1PhaseToContact q))⁻¹ * q.2 0) := by
      rw [← mul_assoc, ← mul_assoc, ← mul_inv, ← mul_inv, hLb2_b, hLb2_a]
    have hL0 : (f1ContactSymplect (O2_C.phiY j1 j2) (O2_C.cY j1 j2) q).2 0 = (O2.cY u1 u2 (f1PhaseToContact q))⁻¹ * q.2 0 := by
      simp [f1ContactSymplect, f1ContactToPhase, u1, u2, hR2C.2.1]
    have hR0 : (f1ContactSymplect (O2.phiY u1 v1) (O2.cY u1 v1) q).2 0 = (O2.cY u1 v1 (f1PhaseToContact q))⁻¹ * q.2 0 := rfl
    change f1ContactToPhase (O2.phiY u2 v2 (f1PhaseToContact (f1ContactSymplect (O2_C.phiY j1 j2) (O2_C.cY j1 j2) q)))
        ((O2.cY u2 v2 (f1PhaseToContact (f1ContactSymplect (O2_C.phiY j1 j2) (O2_C.cY j1 j2) q)))⁻¹ *
          (f1ContactSymplect (O2_C.phiY j1 j2) (O2_C.cY j1 j2) q).2 0) =
      f1ContactToPhase (O2_B.phiY (p2B j1) (p2B j2) (f1PhaseToContact (f1ContactSymplect (O2.phiY u1 v1) (O2.cY u1 v1) q)))
        ((O2_B.cY (p2B j1) (p2B j2) (f1PhaseToContact (f1ContactSymplect (O2.phiY u1 v1) (O2.cY u1 v1) q)))⁻¹ *
          (f1ContactSymplect (O2.phiY u1 v1) (O2.cY u1 v1) q).2 0)
    rw [hR2B.1, hR2B.2.1, hP1, hP2, hL0, hR0, hAt2_a.2, hAt2_b.2, hScale]
  -- Helper: Dtgt1C → Dtgt1B and Dtgt2C → Dtgt2B via hPhase3 + hO1C_sub
  have hMap_dtgt_B : ∀ (i : Fin m) (j : Fin n) (q : F1PhasePt), q ∈ opCompDtgt O1_C O2_C h2C i j →
      f1ContactSymplect (O2.phiY (r2C j) (r2B (p2B j))) (O2.cY (r2C j) (r2B (p2B j))) q ∈
        {r ∈ opCompDtgt O1_B O2_B c2.affHom (p1B i) (p2B j) |
          atlasCoord O1_B.phiY (c2.affHom.fInv (p2B j, f1PhaseToContact r)) (p1B i) ∈ c2.affHom.Vsrc (p1B i)} := by
    intro i j q hq
    have hqB := (hPhase3 i j).1 hq
    have hPh := (hPhase3 i j).2 q hq
    have hPhC := hq.2.2.2
    refine ⟨hqB, ?_⟩
    have h1 := h4hb_opCompPhaseMap_p2c ((h4hb_uop hO1B (p1B i)).1 hqB.2.2.2)
    have h2 : f1PhaseToContact (opCompPhaseMap O1_B c2.affHom (p1B i) (p2B j)
        (f1ContactSymplect (O2.phiY (r2C j) (r2B (p2B j))) (O2.cY (r2C j) (r2B (p2B j))) q)) =
        O1.phiY (r1C i) (r1B (p1B i)) (f1PhaseToContact (opCompPhaseMap O1_C h2C i j q)) := by
      rw [hPh.1]
      exact h4hb_symp_p2c (Φ := O1.phiY (r1C i) (r1B (p1B i)))
        (h4hb_c_ne hAt1 hLb1 ((hO1C_sub i).1 ((h4hb_uop hO1C i).2 hPhC))) ((h4hb_uop hO1C i).1 hPhC)
    rw [h1] at h2; rw [h2]; exact ((hO1C_sub i).2 ((h4hb_uop hO1C i).2 hPhC)).2
  -- Generic module overlap helper on O1 / O2
  have hO1_ov_of : ∀ (a b : ι) (pt : (ℂ × ℂ) × ℂ), pt ∈ O1.modDom 0 a →
      ((O1.modPatch a).1 ≠ (O1.modPatch b).1 → pt.1.1 ≠ 0) →
      ((O1.modPatch a).2 ≠ (O1.modPatch b).2 → pt.1.2 ≠ 0) →
      AtlasInChart O1.OY (O1.Q 0 (O1.modPatch a).1 (O1.modPatch a).2 pt.1) b →
      f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch a).1 (O1.modPatch a).2 pt.1) a) pt.2 ∈ O1.OOp a b →
      pt ∈ opModDomOv O1 0 a b := fun a b pt hDa h1 h2 hb hPh => by
    have ha := (hMod1.2.1 a pt.1 pt.2).mp hDa
    have hSame := (h4hb_skyAt hSky1).1 _ _ _ _ _ _ (h4hb_p1p1_same h1 h2)
    exact ⟨hDa, h1, h2, ha.2, hb, hPh,
      (hMod1.2.1 b _ _).mpr ⟨ha.1, (h4hb_same_trans hAt1 (h4hb_same_symm hAt1 hSame) (h4hb_in_same_coord hb)).1⟩⟩
  have hO2_ov_of : ∀ (a b : κ) (pt : (ℂ × ℂ) × ℂ), pt ∈ O2.modDom x2 a →
      ((O2.modPatch a).1 ≠ (O2.modPatch b).1 → pt.1.1 ≠ 0) →
      ((O2.modPatch a).2 ≠ (O2.modPatch b).2 → pt.1.2 ≠ 0) →
      AtlasInChart O2.OY (O2.Q x2 (O2.modPatch a).1 (O2.modPatch a).2 pt.1) b →
      f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 (O2.modPatch a).1 (O2.modPatch a).2 pt.1) a) pt.2 ∈ O2.OOp a b →
      pt ∈ opModDomOv O2 x2 a b := fun a b pt hDa h1 h2 hb hPh => by
    have ha := (hMod2.2.1 a pt.1 pt.2).mp hDa
    have hSame := (h4hb_skyAt hSky2).1 _ _ _ _ _ _ (h4hb_p1p1_same h1 h2)
    exact ⟨hDa, h1, h2, ha.2, hb, hPh,
      (hMod2.2.1 b _ _).mpr ⟨ha.1, (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 hSame) (h4hb_in_same_coord hb)).1⟩⟩
  -- 1) O1-side inclusions & OpModDomLiftsInto for hB1.2.1 hO1 hSky1 t1 t2 s1 s2
  have hWs1_t1 : ∀ pt ∈ W_s1, pt ∈ opModDomOv O1 0 s1 s2 ∧ pt ∈ opModDomOv O1 0 s1 t1 := fun pt hpt => by
    have hOv := hOv_C12.2.2.2.2.2.1 hpt; dsimp only [opModDomOv] at hOv; rw [hPs1, hPs2] at hOv
    have hNV1 := hMod1NV i1 pt hOv.1; rw [hPs1, hPt1] at hNV1
    have hE1 := h4hb_ref_coord_eq hO1 hNear1C hOv.2.2.2.1
    have hE2 := h4hb_ref_coord_eq hO1 hNear1C hOv.2.2.2.2.1
    have hEB1 := h4hb_ref_coord_eq hO1 hNear1B (hO1C_toB _ _ _ i1 hOv.2.2.2.1)
    exact ⟨hO1_ov_of s1 s2 pt (hNear1C.self_of_nhds.2.2.1 i1 hOv.1) hOv.2.1 hOv.2.2.1 hE2.1
        (by rw [hE1.2]; exact (hRef1C.2.1 i1 i2).2 hOv.2.2.2.2.2.1),
      hO1_ov_of s1 t1 pt (hNear1C.self_of_nhds.2.2.1 i1 hOv.1) hNV1.1 hNV1.2 hEB1.1
        (by rw [hE1.2]; exact (hO1C_ph i1).1 ((hO1C.1.2.1 i1 i2).2.2 hOv.2.2.2.2.2.1))⟩
  have hWt1_3 : W_t1 ⊆ opModDom3 O1 0 t1 s1 s2 ∧ W_t1 ⊆ opModDom3 O1 0 t1 t2 s2 ∧
      OpModDomLiftsInto O1 0 t1 U_t1 W_t1 ∧ OpModDomLiftsInto O1_B 0 (p1B i1) U_t1 W_t1 ∧
      W_t1 ⊆ opModDomOv O1_B 0 (p1B i1) (p1B i2) := by
    have hPt : ∀ pt ∈ W_t1,
        pt ∈ opModDom3 O1 0 t1 s1 s2 ∧ pt ∈ opModDom3 O1 0 t1 t2 s2 ∧
        AtlasInChart O1.OY (O1.Q 0 (O1.modPatch t1).1 (O1.modPatch t1).2 pt.1) t1 ∧
        f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch t1).1 (O1.modPatch t1).2 pt.1) t1) pt.2 ∈ U_t1 ∧
        pt ∈ opModDomOv O1_B 0 (p1B i1) (p1B i2) := fun pt hpt => by
      have hS1 := hWs1_t1 _ hpt.2.2
      have hOvC := hOv_C12.2.2.2.2.2.1 hpt.2.2; dsimp only [opModDomOv] at hOvC; rw [hPs1, hPs2] at hOvC
      have hS2_mem : (p1p1Coord σ1 σ2 (p1p1Coord (O1.modPatch t1) σ1 pt.1), pt.2) ∈ W_src := by
        simpa [hPs1, hPs2] using hOv_C12.2.2.2.2.2.2 _ hpt.2.2
      have hNV2 := hMod1NV i2 _ (hWsS hS2_mem).1.1.1; rw [hPs2, hPt2] at hNV2
      have hQ1 := h4hb_bool_quad_nv (s1 := σ1.1) (t1 := (O1.modPatch t1).1) (s2 := σ2.1) (t2 := (O1.modPatch t2).1)
        (z := (p1p1Coord (O1.modPatch t1) σ1 pt.1).1)
        (fun hne => by have hnz := hpt.1 hne.symm; simp [p1p1Coord, p1FactorCoord, hne.symm, hnz])
        hS1.1.2.1 (by simpa [p1p1Coord, p1FactorCoord] using hNV2.1)
      have hQ2 := h4hb_bool_quad_nv (s1 := σ1.2) (t1 := (O1.modPatch t1).2) (s2 := σ2.2) (t2 := (O1.modPatch t2).2)
        (z := (p1p1Coord (O1.modPatch t1) σ1 pt.1).2)
        (fun hne => by have hnz := hpt.2.1 hne.symm; simp [p1p1Coord, p1FactorCoord, hne.symm, hnz])
        hS1.1.2.2.1 (by simpa [p1p1Coord, p1FactorCoord] using hNV2.2)
      have hQ1_eq : (if σ1.1 = (O1.modPatch t1).1 then (p1p1Coord (O1.modPatch t1) σ1 pt.1).1 else (p1p1Coord (O1.modPatch t1) σ1 pt.1).1⁻¹) = pt.1.1 := by
        have := congrArg Prod.fst (h4hb_p1p1_invol (O1.modPatch t1) σ1 pt.1); simpa [p1p1Coord, p1FactorCoord] using this
      have hQ2_eq : (if σ1.2 = (O1.modPatch t1).2 then (p1p1Coord (O1.modPatch t1) σ1 pt.1).2 else (p1p1Coord (O1.modPatch t1) σ1 pt.1).2⁻¹) = pt.1.2 := by
        have := congrArg Prod.snd (h4hb_p1p1_invol (O1.modPatch t1) σ1 pt.1); simpa [p1p1Coord, p1FactorCoord] using this
      rw [hQ1_eq] at hQ1; rw [hQ2_eq] at hQ2
      have hSame_t1s1 := (h4hb_skyAt hSky1).1 _ _ _ _ _ _ (h4hb_p1p1_same hpt.1 hpt.2.1)
      have ht1O : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch t1).1 (O1.modPatch t1).2 pt.1) t1 :=
        (h4hb_same_trans hAt1 hSame_t1s1 (h4hb_in_same_coord hS1.2.2.2.2.2.1)).1
      have hs1O : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch t1).1 (O1.modPatch t1).2 pt.1) s1 :=
        (h4hb_same_trans hAt1 hSame_t1s1 (h4hb_in_same_coord hS1.1.2.2.2.1)).1
      have hs2O : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch t1).1 (O1.modPatch t1).2 pt.1) s2 :=
        (h4hb_same_trans hAt1 hSame_t1s1 (h4hb_in_same_coord hS1.1.2.2.2.2.1)).1
      have ht2B0 := hO1C_toB _ _ _ i2 hOvC.2.2.2.2.1
      have ht2O : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch t1).1 (O1.modPatch t1).2 pt.1) t2 :=
        (h4hb_same_trans hAt1 hSame_t1s1 (h4hb_in_same_coord (h4hb_ref_coord_eq hO1 hNear1B ht2B0).1)).1
      have hEqY : atlasCoord O1.phiY (O1.Q 0 (O1.modPatch t1).1 (O1.modPatch t1).2 pt.1) t1 =
          O1.phiY s1 t1 (atlasCoord O1_C.phiY (O1_C.Q 0 σ1.1 σ1.2 (p1p1Coord (O1.modPatch t1) σ1 pt.1)) i1) := by
        have hE := h4hb_ref_coord_eq hO1 hNear1C hOvC.2.2.2.1
        rw [← hE.2]
        exact (h4hb_same_trans hAt1 (h4hb_same_symm hAt1 (h4hb_in_same_coord hE.1))
          (h4hb_same_trans hAt1 (h4hb_same_symm hAt1 hSame_t1s1) (h4hb_in_same_coord ht1O))).2.symm
      have hInUt1 : f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch t1).1 (O1.modPatch t1).2 pt.1) t1) pt.2 ∈ U_t1 := by
        rw [hEqY]
        exact h4hb_c2p_symp_mem hUt1_oc.2
          (h4hb_c_ne hAt1 hLb1 ((hO1C_sub i1).1 (h4hb_uop_c2p hO1C (hWt1_oc.2 pt hpt).1 ((hO1C.1.2.1 i1 i2).2.2 hOvC.2.2.2.2.2.1))))
          (hWt1_oc.2 pt hpt).1 (hO1C_o2 i1 i2 hOvC.2.2.2.2.2.1)
      have hDa : pt ∈ O1.modDom 0 t1 := (hMod1.2.1 t1 pt.1 pt.2).mpr ⟨(hWt1_oc.2 pt hpt).1, ht1O⟩
      have hOv_t1s1 := hO1_ov_of t1 s1 pt hDa hpt.1 hpt.2.1 hs1O ((hO1.1.2.2.1 t1 s1 s2).2.2.1 hInUt1.1.2)
      have hOv_t1s2 := hO1_ov_of t1 s2 pt hDa hQ1.1 hQ2.1 hs2O ((hO1.1.2.2.1 t1 s1 s2).2.2.2 hInUt1.1.2)
      have hOv_t1t2 := hO1_ov_of t1 t2 pt hDa hQ1.2.1 hQ2.2.1 ht2O ((hRef1B.2.1 _ _).2 hInUt1.1.1)
      have hOv_t2s2 : (p1p1Coord (O1.modPatch t1) (O1.modPatch t2) pt.1, pt.2) ∈ opModDomOv O1 0 t2 s2 := by
        have hSame_12 := (h4hb_skyAt hSky1).1 _ _ _ _ _ _ (h4hb_p1p1_same hQ1.2.1 hQ2.2.1)
        have ht2_in := (h4hb_same_trans hAt1 (h4hb_same_symm hAt1 hSame_12) (h4hb_in_same_coord ht2O)).1
        have hs2_in := (h4hb_same_trans hAt1 (h4hb_same_symm hAt1 hSame_12) (h4hb_in_same_coord hs2O)).1
        have hEq2 : atlasCoord O1.phiY (O1.Q 0 (O1.modPatch t2).1 (O1.modPatch t2).2 (p1p1Coord (O1.modPatch t1) (O1.modPatch t2) pt.1)) t2 =
            O1.phiY t1 t2 (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch t1).1 (O1.modPatch t1).2 pt.1) t1) :=
          (h4hb_same_trans hAt1 (h4hb_same_symm hAt1 (h4hb_in_same_coord ht1O))
            (h4hb_same_trans hAt1 hSame_12 (h4hb_in_same_coord ht2_in))).2.symm
        refine hO1_ov_of t2 s2 _ ((hMod1.2.1 t2 _ _).mpr ⟨(hWt1_oc.2 pt hpt).1, ht2_in⟩)
          (by simpa [p1p1Coord, p1FactorCoord] using hQ1.2.2) (by simpa [p1p1Coord, p1FactorCoord] using hQ2.2.2) hs2_in ?_
        rw [hEq2]
        exact h4hb_c2p_symp_mem (hO1.1.2.1 t2 s2).2.1
          (h4hb_c_ne hAt1 hLb1 (h4hb_oop_c2p hO1 (hWt1_oc.2 pt hpt).1 ((hRef1B.2.1 _ _).2 hInUt1.1.1)))
          (hWt1_oc.2 pt hpt).1 (hO1.2.2.2.2.2.2.1 t1 t2 s2 hInUt1.2)
      -- Also opModDomOv O1_B 0 (p1B i1) (p1B i2)
      have hSame_t1s1_B := (h4hb_skyAt hSky1B).1 _ _ _ _ _ _ (h4hb_p1p1_same hpt.1 hpt.2.1)
      have ht1B : AtlasInChart O1_B.OY (O1_B.Q 0 (O1.modPatch t1).1 (O1.modPatch t1).2 pt.1) (p1B i1) :=
        (h4hb_same_trans hAt1B hSame_t1s1_B (h4hb_in_same_coord (hO1C_toB _ _ _ i1 hOvC.2.2.2.1))).1
      have ht2B : AtlasInChart O1_B.OY (O1_B.Q 0 (O1.modPatch t1).1 (O1.modPatch t1).2 pt.1) (p1B i2) :=
        (h4hb_same_trans hAt1B hSame_t1s1_B (h4hb_in_same_coord ht2B0)).1
      have hSame_12_B := (h4hb_skyAt hSky1B).1 _ _ _ _ _ _ (h4hb_p1p1_same hQ1.2.1 hQ2.2.1)
      have hCoordB : atlasCoord O1_B.phiY (O1_B.Q 0 (O1.modPatch t1).1 (O1.modPatch t1).2 pt.1) (p1B i1) =
          atlasCoord O1.phiY (O1.Q 0 (O1.modPatch t1).1 (O1.modPatch t1).2 pt.1) t1 :=
        (h4hb_ref_coord_eq hO1 hNear1B ht1B).2.symm
      have hOvB : pt ∈ opModDomOv O1_B 0 (p1B i1) (p1B i2) :=
        ⟨(hMod1B.2.1 (p1B i1) _ _).mpr ⟨(hWt1_oc.2 pt hpt).1, by rw [hPt1]; exact ht1B⟩,
         by rw [hPt1, hPt2]; exact hQ1.2.1, by rw [hPt1, hPt2]; exact hQ2.2.1,
         by rw [hPt1]; exact ht1B, by rw [hPt1]; exact ht2B,
         by rw [hPt1, hCoordB]; exact hInUt1.1.1,
         (hMod1B.2.1 (p1B i2) _ _).mpr ⟨(hWt1_oc.2 pt hpt).1, by rw [hPt1, hPt2]; exact (h4hb_same_trans hAt1B (h4hb_same_symm hAt1B hSame_12_B) (h4hb_in_same_coord ht2B)).1⟩⟩
      exact ⟨⟨⟨hOv_t1s1, hOv_t1s2⟩, hQ1.1, hQ2.1, hS1.1.2.1, hS1.1.2.2.1, hs2O, hInUt1.1.2, hS1.1⟩,
        ⟨⟨hOv_t1t2, hOv_t1s2⟩, hQ1.1, hQ2.1, by simpa [p1p1Coord, p1FactorCoord] using hQ1.2.2, by simpa [p1p1Coord, p1FactorCoord] using hQ2.2.2, hs2O, hInUt1.2, hOv_t2s2⟩,
        ht1O, hInUt1, hOvB⟩
    refine ⟨fun pt hpt => (hPt pt hpt).1, fun pt hpt => (hPt pt hpt).2.1,
      ⟨hUt1_oc.1, hUt1_oc.2, fun _ h => (hRef1B.1 (p1B i1)).2.2 ((hO1B.1.2.1 _ _).2.2 h.1.1),
       hWt1_oc.1, hWt1_oc.2, fun pt hpt => (hPt pt hpt).1.1.1.1,
       fun pt hpt => ⟨(hPt pt hpt).2.2.1, (hPt pt hpt).2.2.2.1⟩⟩,
      ⟨hUt1_oc.1, hUt1_oc.2, fun _ h => (hO1B.1.2.1 _ _).2.2 h.1.1,
       hWt1_oc.1, hWt1_oc.2, fun pt hpt => (hPt pt hpt).2.2.2.2.1,
       fun pt hpt => ⟨(hPt pt hpt).2.2.2.2.2.2.2.1, by
         have hB := (hPt pt hpt).2.2.2.2.2.2.2.1; rw [hPt1] at hB
         rw [hPt1, ← (h4hb_ref_coord_eq hO1 hNear1B hB).2]; exact (hPt pt hpt).2.2.2.1⟩⟩,
      fun pt hpt => (hPt pt hpt).2.2.2.2⟩
  rcases hWt1_3 with ⟨hWt1_3a, hWt1_3b, hL_O1t1, hL_O1B_i1, hWt1_ovB⟩
  -- W_src ⊆ opModDomOv O1 0 s2 s1 ∩ opModDomOv O1 0 s2 t2 ∩ opModDomOv O1 0 s2 t1
  have hWsrc_ov3 : W_src ⊆ opModDomOv O1 0 s2 s1 ∩ opModDomOv O1 0 s2 t2 ∩ opModDomOv O1 0 s2 t1 := fun pt hpt => by
    have hOv := (hWsS hpt).2; dsimp only [opModDomOv] at hOv; rw [hPs1, hPs2] at hOv
    have hNV2 := hMod1NV i2 pt hOv.1; rw [hPs2, hPt2] at hNV2
    have hNV1 := hMod1NV i1 _ hOv.2.2.2.2.2.2; rw [hPs1, hPt1] at hNV1
    have hQ1 := h4hb_bool_quad_nv (s1 := σ2.1) (t1 := (O1.modPatch t2).1) (s2 := σ1.1) (t2 := (O1.modPatch t1).1)
      (z := pt.1.1) hNV2.1 hOv.2.1 (by simpa [p1p1Coord, p1FactorCoord] using hNV1.1)
    have hQ2 := h4hb_bool_quad_nv (s1 := σ2.2) (t1 := (O1.modPatch t2).2) (s2 := σ1.2) (t2 := (O1.modPatch t1).2)
      (z := pt.1.2) hNV2.2 hOv.2.2.1 (by simpa [p1p1Coord, p1FactorCoord] using hNV1.2)
    have hD2 := hNear1C.self_of_nhds.2.2.1 i2 hOv.1
    have hEs2 := h4hb_ref_coord_eq hO1 hNear1C hOv.2.2.2.1
    have hEs1 := h4hb_ref_coord_eq hO1 hNear1C hOv.2.2.2.2.1
    have hEt2 := h4hb_ref_coord_eq hO1 hNear1B (hO1C_toB _ _ _ i2 hOv.2.2.2.1)
    have hEt1 := h4hb_ref_coord_eq hO1 hNear1B (hO1C_toB _ _ _ i1 hOv.2.2.2.2.1)
    have hPh_s2s1 : f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 σ2.1 σ2.2 pt.1) s2) pt.2 ∈ O1.OOp s2 s1 := by
      rw [hEs2.2]; exact (hRef1C.2.1 i2 i1).2 hOv.2.2.2.2.2.1
    have hPh_s2t2 : f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 σ2.1 σ2.2 pt.1) s2) pt.2 ∈ O1.OOp s2 t2 := by
      rw [hEs2.2]; exact (hO1C_ph i2).1 ((hO1C.1.2.1 i2 i1).2.2 hOv.2.2.2.2.2.1)
    have hPh_s2t1 : f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 σ2.1 σ2.2 pt.1) s2) pt.2 ∈ O1.OOp s2 t1 := by
      have hPh_s1s2 : f1ContactSymplect (O1_C.phiY i2 i1) (O1_C.cY i2 i1)
          (f1ContactToPhase (atlasCoord O1_C.phiY (O1_C.Q 0 σ2.1 σ2.2 pt.1) i2) pt.2) ∈ O1_C.OOp i1 i2 :=
        (h4hb_oop hO1C i2 i1).2 hOv.2.2.2.2.2.1
      have h3 := (hO1C_o2 i1 i2 hPh_s1s2).1.2
      have h_t1s2 := (hO1.1.2.2.1 t1 s1 s2).2.2.2 h3
      have h_s2t1 := (h4hb_oop hO1 t1 s2).2 h_t1s2
      -- Contact point of h_s2t1 is atlasCoord O1.phiY (O1.Q 0 σ2 pt.1) s2!
      have ht0 := (hWso.2 pt hpt).1
      have hP_a := h4hb_symp_p2c (Φ := O1_C.phiY i2 i1) (c := O1_C.cY i2 i1)
        (h4hb_c_ne (h4hb_at hO1C) (h4hb_lb hO1C) ((h4hb_oop hO1C i2 i1).1 hOv.2.2.2.2.2.1)) ht0
      rw [h4hb_recovers _ ht0] at hP_a
      have hP_b := h4hb_symp_p2c (Φ := O1.phiY s1 t1)
        (h4hb_c_ne hAt1 hLb1 ((hO1C_sub i1).1 ((h4hb_uop hO1C i1).2 ((hO1C.1.2.1 i1 i2).2.2 hPh_s1s2))))
        ((h4hb_uop hO1C i1).1 ((hO1C.1.2.1 i1 i2).2.2 hPh_s1s2))
      rw [hP_a] at hP_b
      have hP_c := h4hb_symp_p2c (Φ := O1.phiY t1 s2)
        (h4hb_c_ne hAt1 hLb1 ((h4hb_oop hO1 t1 s2).1 h_t1s2))
        ((h4hb_uop hO1 t1).1 ((hO1.1.2.1 t1 s2).2.2 h_t1s2))
      rw [hP_b] at hP_c
      have hBack : O1.phiY t1 s2 (O1.phiY s1 t1 (O1_C.phiY i2 i1 (atlasCoord O1_C.phiY (O1_C.Q 0 σ2.1 σ2.2 pt.1) i2))) =
          atlasCoord O1.phiY (O1.Q 0 σ2.1 σ2.2 pt.1) s2 := by
        have hEq1 : O1_C.phiY i2 i1 (atlasCoord O1_C.phiY (O1_C.Q 0 σ2.1 σ2.2 pt.1) i2) =
            atlasCoord O1.phiY (O1.Q 0 σ2.1 σ2.2 pt.1) s1 := by
          rw [hEs1.2]; exact (h4hb_same_trans (h4hb_at hO1C) (h4hb_same_symm (h4hb_at hO1C) (h4hb_in_same_coord hOv.2.2.2.1))
            (h4hb_in_same_coord hOv.2.2.2.2.1)).2
        have hEq2 : O1.phiY s1 t1 (atlasCoord O1.phiY (O1.Q 0 σ2.1 σ2.2 pt.1) s1) =
            atlasCoord O1.phiY (O1.Q 0 σ2.1 σ2.2 pt.1) t1 :=
          (h4hb_same_trans hAt1 (h4hb_same_symm hAt1 (h4hb_in_same_coord hEs1.1)) (h4hb_in_same_coord hEt1.1)).2
        rw [hEq1, hEq2]
        exact (h4hb_same_trans hAt1 (h4hb_same_symm hAt1 (h4hb_in_same_coord hEt1.1)) (h4hb_in_same_coord hEs2.1)).2
      rw [hBack] at hP_c
      set q_c := f1ContactSymplect (O1.phiY t1 s2) (O1.cY t1 s2) (f1ContactSymplect (O1.phiY s1 t1) (O1.cY s1 t1)
        (f1ContactSymplect (O1_C.phiY i2 i1) (O1_C.cY i2 i1)
          (f1ContactToPhase (atlasCoord O1_C.phiY (O1_C.Q 0 σ2.1 σ2.2 pt.1) i2) pt.2)))
      have hq0_c : q_c.2 0 ≠ 0 :=
        (h4hb_uop hO1 s2).1 ((hO1.1.2.1 s2 t1).2.2 h_s2t1)
      have hSc := (hO1.1.2.1 s2 t1).2.1 q_c h_s2t1 (pt.2 / q_c.2 0) (div_ne_zero ht0 hq0_c)
      have hEqP : f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 σ2.1 σ2.2 pt.1) s2) pt.2 =
          (q_c.1, (pt.2 / q_c.2 0) • q_c.2) := by
        rw [← hP_c]
        refine Prod.ext (funext fun a => by fin_cases a <;> rfl) (funext fun a => ?_)
        fin_cases a
        · change pt.2 = (pt.2 / q_c.2 0) * q_c.2 0; exact (div_mul_cancel₀ pt.2 hq0_c).symm
        · change pt.2 * (q_c.2 1 / q_c.2 0) = (pt.2 / q_c.2 0) * q_c.2 1; ring
        · change pt.2 * (q_c.2 2 / q_c.2 0) = (pt.2 / q_c.2 0) * q_c.2 2; ring
      rw [hEqP]; exact hSc
    have hNV_s2t1 : (σ2.1 ≠ (O1.modPatch t1).1 → pt.1.1 ≠ 0) ∧ (σ2.2 ≠ (O1.modPatch t1).2 → pt.1.2 ≠ 0) :=
      ⟨fun hne => by
        by_cases h1 : σ2.1 = (O1.modPatch t2).1
        · simpa [h1] using hQ1.2.1 (h1 ▸ hne)
        · exact hNV2.1 h1,
       fun hne => by
        by_cases h1 : σ2.2 = (O1.modPatch t2).2
        · simpa [h1] using hQ2.2.1 (h1 ▸ hne)
        · exact hNV2.2 h1⟩
    exact ⟨⟨hO1_ov_of s2 s1 pt hD2 hOv.2.1 hOv.2.2.1 hEs1.1 hPh_s2s1,
      hO1_ov_of s2 t2 pt hD2 hNV2.1 hNV2.2 hEt2.1 hPh_s2t2⟩,
      hO1_ov_of s2 t1 pt hD2 hNV_s2t1.1 hNV_s2t1.2 hEt1.1 hPh_s2t1⟩
  -- 2) O2-side inclusions & OpModDomLiftsInto for hB1.2.1 hO2 hSky2 u1 u2 v1 v2
  have hWov0_3 : W_ov0 ⊆ opModDom3 O2 x2 u1 v1 v2 ∧ W_ov0 ⊆ opModDom3 O2 x2 u1 u2 v2 ∧
      OpModDomLiftsInto O2 x2 u1 U_ov0 W_ov0 ∧ OpModDomLiftsInto O2_C x2 j1 U_ov0 W_ov0 ∧
      OpModDomLiftsInto O2 x2 v1 U_v1 W_v1 ∧ OpModDomLiftsInto O2_B x2 (p2B j1) U_v1 W_v1 ∧
      W_ov0 ⊆ opModDomOv O2_C x2 j1 j2 ∧ W_u2 ⊆ opModDomOv O2_C x2 j2 j1 ∧
      W_v2 ⊆ opModDomOv O2 x2 v2 v1 ∩ opModDomOv O2 x2 v2 u2 ∩ opModDomOv O2 x2 v2 u1 := by
    have hPt : ∀ pt' ∈ W_ov0,
        pt' ∈ opModDom3 O2 x2 u1 v1 v2 ∧ pt' ∈ opModDom3 O2 x2 u1 u2 v2 ∧
        AtlasInChart O2_C.OY (O2_C.Q x2 τ1.1 τ1.2 pt'.1) j1 ∧
        f1ContactToPhase (atlasCoord O2_C.phiY (O2_C.Q x2 τ1.1 τ1.2 pt'.1) j1) pt'.2 ∈ U_ov0 ∧
        pt' ∈ opModDomOv O2_C x2 j1 j2 := fun pt' hpt' => by
      have hDov := (hWovS hpt'.1).1
      dsimp only [opCompModDov] at hDov; rw [hB2C] at hDov
      have hT1 := hDov.1; have hT2 := hDov.2.2.2.2.1
      dsimp only [opCompModDtgt] at hT1 hT2; rw [hB2C] at hT1 hT2
      rw [hPu1, hPu2] at hDov hT2; rw [hPu1] at hT1
      have hNV1 := hMod2NV j1 pt' hT1.1; rw [hPu1, hPv1] at hNV1
      have hNV2 := hMod2NV j2 _ hT2.1; rw [hPu2, hPv2] at hNV2
      have hQ1 := h4hb_bool_quad_nv (s1 := τ1.1) (t1 := (O2.modPatch v1).1) (s2 := τ2.1) (t2 := (O2.modPatch v2).1)
        (z := pt'.1.1) hNV1.1 hDov.2.1 (by simpa [p1p1Coord, p1FactorCoord] using hNV2.1)
      have hQ2 := h4hb_bool_quad_nv (s1 := τ1.2) (t1 := (O2.modPatch v1).2) (s2 := τ2.2) (t2 := (O2.modPatch v2).2)
        (z := pt'.1.2) hNV1.2 hDov.2.2.1 (by simpa [p1p1Coord, p1FactorCoord] using hNV2.2)
      have hD1 := hNear2C.self_of_nhds.2.2.1 j1 hT1.1
      have hEu1 := h4hb_ref_coord_eq hO2 hNear2C hT1.2.1
      have hEu2 := h4hb_ref_coord_eq hO2 hNear2C hDov.2.2.2.1
      have hEv1 := h4hb_ref_coord_eq hO2 hNear2B (hO2C_toB _ _ _ j1 hT1.2.1)
      have hEv2 := h4hb_ref_coord_eq hO2 hNear2B (hO2C_toB _ _ _ j2 hDov.2.2.2.1)
      have hPhC : f1ContactToPhase (atlasCoord O2_C.phiY (O2_C.Q x2 τ1.1 τ1.2 pt'.1) j1) pt'.2 ∈
          opCompDov O1_C O2_C h2C i1 i2 j1 j2 := hDov.2.2.2.2.2
      have hInUov0 : f1ContactToPhase (atlasCoord O2_C.phiY (O2_C.Q x2 τ1.1 τ1.2 pt'.1) j1) pt'.2 ∈ U_ov0 := by
        refine ⟨⟨hPhC.1, (hO2C_ph j1).1 ((hO2C.1.2.1 j1 j2).2.2 hPhC.1)⟩,
          ⟨⟨(hO2C_o2 j1 j2).1 hPhC.1, hMap_dtgt_B i1 j1 _ hT1.2.2⟩,
           (h4hb_oop hO2 u1 v1).2 ((hO2C_ph j1).1 ((hO2C.1.2.1 j1 j2).2.2 hPhC.1))⟩,
          ⟨by rw [((hPhase3 i1 j1).2 _ hT1.2.2).1]; exact hO1C_o2 i1 i2 hPhC.2.2.2.2.2.1,
           by rw [← hSymp2_comm _ hPhC.1]
              have hP := h4hb_symp_p2c (Φ := O2_C.phiY j1 j2) (c := O2_C.cY j1 j2)
                (h4hb_c_ne (h4hb_at hO2C) (h4hb_lb hO2C) ((h4hb_oop hO2C j1 j2).1 hPhC.1)) (hWov0_oc.2 pt' hpt').1
              rw [h4hb_recovers _ (hWov0_oc.2 pt' hpt').1] at hP
              exact hMap_dtgt_B i2 j2 _ ⟨(hO2C.1.2.1 j2 j1).2.2 ((h4hb_oop hO2C j1 j2).2 hPhC.1),
                by rw [hP]; simpa [h4hb_recovers _ (hWov0_oc.2 pt' hpt').1] using hPhC.2.2.1,
                by rw [hP]; simpa [h4hb_recovers _ (hWov0_oc.2 pt' hpt').1] using hPhC.2.2.2.2.1, hPhC.2.2.2.2.2.2⟩⟩⟩
      have hO3 := (hO2C_o2 j1 j2).2 hPhC.1
      have hOv_u1v1 := hO2_ov_of u1 v1 pt' hD1 hNV1.1 hNV1.2 hEv1.1 (by rw [hEu1.2]; exact hInUov0.1.2)
      have hOv_u1u2 := hO2_ov_of u1 u2 pt' hD1 hDov.2.1 hDov.2.2.1 hEu2.1 (by rw [hEu1.2]; exact (hRef2C.2.1 j1 j2).2 hPhC.1)
      have hNV_u1v2 : (τ1.1 ≠ (O2.modPatch v2).1 → pt'.1.1 ≠ 0) ∧ (τ1.2 ≠ (O2.modPatch v2).2 → pt'.1.2 ≠ 0) :=
        ⟨fun hne => by
           by_cases h1 : τ1.1 = (O2.modPatch v1).1
           · simpa [h1] using hQ1.2.1 (h1 ▸ hne)
           · exact hNV1.1 h1,
         fun hne => by
           by_cases h1 : τ1.2 = (O2.modPatch v1).2
           · simpa [h1] using hQ2.2.1 (h1 ▸ hne)
           · exact hNV1.2 h1⟩
      have hOv_u1v2 := hO2_ov_of u1 v2 pt' hD1 hNV_u1v2.1 hNV_u1v2.2 hEv2.1 (by rw [hEu1.2]; exact (hO2.1.2.2.1 u1 v1 v2).2.2.2 hO3.1)
      have hOv_v1v2 : (p1p1Coord τ1 (O2.modPatch v1) pt'.1, pt'.2) ∈ opModDomOv O2 x2 v1 v2 := by
        have hSame := (h4hb_skyAt hSky2).1 _ _ _ _ _ _ (h4hb_p1p1_same hNV1.1 hNV1.2)
        have hv1_in := (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 hSame) (h4hb_in_same_coord hEv1.1)).1
        have hv2_in := (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 hSame) (h4hb_in_same_coord hEv2.1)).1
        have hEqY : atlasCoord O2.phiY (O2.Q x2 (O2.modPatch v1).1 (O2.modPatch v1).2 (p1p1Coord τ1 (O2.modPatch v1) pt'.1)) v1 =
            O2.phiY u1 v1 (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 pt'.1) u1) :=
          (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 (h4hb_in_same_coord hEu1.1))
            (h4hb_same_trans hAt2 hSame (h4hb_in_same_coord hv1_in))).2.symm
        refine hO2_ov_of v1 v2 _ ((hMod2.2.1 v1 _ _).mpr ⟨(hWov0_oc.2 pt' hpt').1, hv1_in⟩)
          (by simpa [p1p1Coord, p1FactorCoord] using hQ1.2.1) (by simpa [p1p1Coord, p1FactorCoord] using hQ2.2.1) hv2_in ?_
        rw [hEqY, hEu1.2]
        exact h4hb_c2p_symp_mem (hO2.1.2.1 v1 v2).2.1
          (h4hb_c_ne hAt2 hLb2 ((hO2C_sub j1).1 (h4hb_uop_c2p hO2C (hWov0_oc.2 pt' hpt').1 ((hO2C.1.2.1 j1 j2).2.2 hPhC.1))))
          (hWov0_oc.2 pt' hpt').1 ((hRef2B.2.1 _ _).2 ((hO2C_o2 j1 j2).1 hPhC.1))
      have hOv_u2v2 : (p1p1Coord τ1 τ2 pt'.1, pt'.2) ∈ opModDomOv O2 x2 u2 v2 := by
        have hSame := (h4hb_skyAt hSky2).1 _ _ _ _ _ _ (h4hb_p1p1_same hDov.2.1 hDov.2.2.1)
        have hu2_in := (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 hSame) (h4hb_in_same_coord hEu2.1)).1
        have hv2_in := (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 hSame) (h4hb_in_same_coord hEv2.1)).1
        have hEqY : atlasCoord O2.phiY (O2.Q x2 τ2.1 τ2.2 (p1p1Coord τ1 τ2 pt'.1)) u2 =
            O2.phiY u1 u2 (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 pt'.1) u1) :=
          (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 (h4hb_in_same_coord hEu1.1))
            (h4hb_same_trans hAt2 hSame (h4hb_in_same_coord hu2_in))).2.symm
        refine hO2_ov_of u2 v2 _ ((hMod2.2.1 u2 _ _).mpr ⟨(hWov0_oc.2 pt' hpt').1, hu2_in⟩) hNV2.1 hNV2.2 hv2_in ?_
        rw [hEqY, hEu1.2]
        exact h4hb_c2p_symp_mem (hO2.1.2.1 u2 v2).2.1
          (h4hb_c_ne hAt2 hLb2 (h4hb_oop_c2p hO2 (hWov0_oc.2 pt' hpt').1 ((hRef2C.2.1 j1 j2).2 hPhC.1)))
          (hWov0_oc.2 pt' hpt').1 (hO2.2.2.2.2.2.2.1 u1 u2 v2 hO3.2)
      exact ⟨⟨⟨hOv_u1v1, hOv_u1v2⟩, hNV_u1v2.1, hNV_u1v2.2, by simpa [p1p1Coord, p1FactorCoord] using hQ1.2.1, by simpa [p1p1Coord, p1FactorCoord] using hQ2.2.1,
          hEv2.1, by rw [hEu1.2]; exact hO3.1, hOv_v1v2⟩,
        ⟨⟨hOv_u1u2, hOv_u1v2⟩, hNV_u1v2.1, hNV_u1v2.2, hNV2.1, hNV2.2, hEv2.1, by rw [hEu1.2]; exact hO3.2, hOv_u2v2⟩,
        hT1.2.1, hInUov0,
        ⟨hT1.1, by rw [hPu1, hPu2]; exact hDov.2.1, by rw [hPu1, hPu2]; exact hDov.2.2.1,
         by rw [hPu1]; exact hT1.2.1, by rw [hPu1]; exact hDov.2.2.2.1, by rw [hPu1]; exact hPhC.1,
         by rw [hPu1, hPu2]; exact hT2.1⟩⟩
    refine ⟨fun pt' hpt' => (hPt pt' hpt').1, fun pt' hpt' => (hPt pt' hpt').2.1,
      ⟨hUov0_oc.1, hUov0_oc.2, fun _ h => (hRef2C.1 j1).2.2 ((hO2C.1.2.1 j1 j2).2.2 h.1.1),
       hWov0_oc.1, hWov0_oc.2, fun pt' hpt' => (hPt pt' hpt').1.1.1.1,
       fun pt' hpt' => by
         have hE := h4hb_ref_coord_eq hO2 hNear2C (hPt pt' hpt').2.2.1
         exact ⟨hE.1, by rw [hE.2]; exact (hPt pt' hpt').2.2.2.1⟩⟩,
      ⟨hUov0_oc.1, hUov0_oc.2, fun _ h => (hO2C.1.2.1 j1 j2).2.2 h.1.1,
       hWov0_oc.1, hWov0_oc.2, fun pt' hpt' => (hPt pt' hpt').2.2.2.2.1,
       fun pt' hpt' => ⟨by rw [hPu1]; exact (hPt pt' hpt').2.2.1, by rw [hPu1]; exact (hPt pt' hpt').2.2.2.1⟩⟩,
      ⟨hUv1_oc.1, hUv1_oc.2, fun _ h => (hRef2B.1 (p2B j1)).2.2 ((hO2B.1.2.1 _ _).2.2 h.1.1.1),
       hWv1_oc.1, hWv1_oc.2, fun pt' hpt' => by
         have h := (hPt _ hpt'.2.2).1.1.1; have hSame := (h4hb_skyAt hSky2).1 _ _ _ _ _ _ (h4hb_p1p1_same hpt'.1 hpt'.2.1)
         exact (hMod2.2.1 v1 _ _).mpr ⟨(hWv1_oc.2 pt' hpt').1, (h4hb_same_trans hAt2 hSame (h4hb_in_same_coord h.2.2.2.2.1)).1⟩,
       fun pt' hpt' => by
         have h := (hPt _ hpt'.2.2).1.1.1; have hSame := (h4hb_skyAt hSky2).1 _ _ _ _ _ _ (h4hb_p1p1_same hpt'.1 hpt'.2.1)
         have hv1_in := (h4hb_same_trans hAt2 hSame (h4hb_in_same_coord h.2.2.2.2.1)).1
         have hE := h4hb_ref_coord_eq hO2 hNear2C (hPt _ hpt'.2.2).2.2.1
         have hEqY : atlasCoord O2.phiY (O2.Q x2 (O2.modPatch v1).1 (O2.modPatch v1).2 pt'.1) v1 =
             O2.phiY u1 v1 (atlasCoord O2_C.phiY (O2_C.Q x2 τ1.1 τ1.2 (p1p1Coord (O2.modPatch v1) τ1 pt'.1)) j1) := by
           rw [← hE.2]
           exact (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 (h4hb_in_same_coord hE.1))
             (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 hSame) (h4hb_in_same_coord hv1_in))).2.symm
         refine ⟨hv1_in, ?_⟩
         rw [hEqY]
         exact h4hb_c2p_symp_mem hUv1_oc.2
           (h4hb_c_ne hAt2 hLb2 ((hO2C_sub j1).1 (h4hb_uop_c2p hO2C (hWv1_oc.2 pt' hpt').1 ((hO2C.1.2.1 j1 j2).2.2 (hPt _ hpt'.2.2).2.2.2.1.1.1))))
           (hWv1_oc.2 pt' hpt').1 (hPt _ hpt'.2.2).2.2.2.1.2⟩,
      ⟨hUv1_oc.1, hUv1_oc.2, fun _ h => (hO2B.1.2.1 _ _).2.2 h.1.1.1,
       hWv1_oc.1, hWv1_oc.2, fun pt' hpt' => by
         have hSame := (h4hb_skyAt hSky2B).1 _ _ _ _ _ _ (h4hb_p1p1_same hpt'.1 hpt'.2.1)
         exact (hMod2B.2.1 (p2B j1) _ _).mpr ⟨(hWv1_oc.2 pt' hpt').1, by
           rw [hPv1]; exact (h4hb_same_trans hAt2B hSame (h4hb_in_same_coord (hO2C_toB _ _ _ j1 (hPt _ hpt'.2.2).2.2.1))).1⟩,
       fun pt' hpt' => by
         have hSame := (h4hb_skyAt hSky2B).1 _ _ _ _ _ _ (h4hb_p1p1_same hpt'.1 hpt'.2.1)
         have hv1B := (h4hb_same_trans hAt2B hSame (h4hb_in_same_coord (hO2C_toB _ _ _ j1 (hPt _ hpt'.2.2).2.2.1))).1
         have hE := h4hb_ref_coord_eq hO2 hNear2B hv1B
         have hSame2 := (h4hb_skyAt hSky2).1 _ _ _ _ _ _ (h4hb_p1p1_same hpt'.1 hpt'.2.1)
         have hE1 := h4hb_ref_coord_eq hO2 hNear2C (hPt _ hpt'.2.2).2.2.1
         have hEqY : atlasCoord O2_B.phiY (O2_B.Q x2 (O2.modPatch v1).1 (O2.modPatch v1).2 pt'.1) (p2B j1) =
             O2.phiY u1 v1 (atlasCoord O2_C.phiY (O2_C.Q x2 τ1.1 τ1.2 (p1p1Coord (O2.modPatch v1) τ1 pt'.1)) j1) := by
           rw [← hE.2, ← hE1.2]
           exact (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 (h4hb_in_same_coord hE1.1))
             (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 hSame2) (h4hb_in_same_coord hE.1))).2.symm
         refine ⟨by rw [hPv1]; exact hv1B, ?_⟩
         rw [hPv1, hEqY]
         exact h4hb_c2p_symp_mem hUv1_oc.2
           (h4hb_c_ne hAt2 hLb2 ((hO2C_sub j1).1 (h4hb_uop_c2p hO2C (hWv1_oc.2 pt' hpt').1 ((hO2C.1.2.1 j1 j2).2.2 (hPt _ hpt'.2.2).2.2.2.1.1.1))))
           (hWv1_oc.2 pt' hpt').1 (hPt _ hpt'.2.2).2.2.2.1.2⟩,
      fun pt' hpt' => (hPt pt' hpt').2.2.2.2,
      fun pt' hpt' => by
        have hOv := (hPt _ hpt'.2.2).2.2.2.2; dsimp only [opModDomOv] at hOv; rw [hPu1, hPu2] at hOv
        have hSame := (h4hb_skyAt hSky2C).1 _ _ _ _ _ _ (h4hb_p1p1_same hpt'.1 hpt'.2.1)
        have hj2 := (h4hb_same_trans (h4hb_at hO2C) hSame (h4hb_in_same_coord hOv.2.2.2.2.1)).1
        have hj1 := (h4hb_same_trans (h4hb_at hO2C) hSame (h4hb_in_same_coord hOv.2.2.2.1)).1
        have hEqY : atlasCoord O2_C.phiY (O2_C.Q x2 τ2.1 τ2.2 pt'.1) j2 =
            O2_C.phiY j1 j2 (atlasCoord O2_C.phiY (O2_C.Q x2 τ1.1 τ1.2 (p1p1Coord τ2 τ1 pt'.1)) j1) :=
          (h4hb_same_trans (h4hb_at hO2C) (h4hb_same_symm (h4hb_at hO2C) (h4hb_in_same_coord hOv.2.2.2.1))
            (h4hb_same_trans (h4hb_at hO2C) (h4hb_same_symm (h4hb_at hO2C) hSame) (h4hb_in_same_coord hj2))).2.symm
        refine ⟨(hMod2C.2.1 j2 _ _).mpr ⟨(hWu2_oc.2 pt' hpt').1, by rw [hPu2]; exact hj2⟩,
          by rw [hPu1, hPu2]; exact hpt'.1, by rw [hPu1, hPu2]; exact hpt'.2.1,
          by rw [hPu2]; exact hj2, by rw [hPu2]; exact hj1, ?_, by rw [hPu1, hPu2]; exact hOv.1⟩
        rw [hPu2, hEqY]
        exact h4hb_c2p_symp_mem (hO2C.1.2.1 j2 j1).2.1
          (h4hb_c_ne (h4hb_at hO2C) (h4hb_lb hO2C) (h4hb_oop_c2p hO2C (hWu2_oc.2 pt' hpt').1 hOv.2.2.2.2.2.1))
          (hWu2_oc.2 pt' hpt').1 ((h4hb_oop hO2C j1 j2).2 hOv.2.2.2.2.2.1),
      fun pt' hpt' => by
        have h3a := (hPt _ hpt'.2.2.2.2).1; have h3b := (hPt _ hpt'.2.2.2.2).2.1
        have hOv_u1v2 := h3a.1.2; have hOv_v1v2 := h3a.2.2.2.2.2.2.2; have hOv_u2v2 := h3b.2.2.2.2.2.2.2
        have hSame_v2u2 := (h4hb_skyAt hSky2).1 _ _ _ _ _ _ (h4hb_p1p1_same hpt'.1 hpt'.2.1)
        have hSame_u2u1 := (h4hb_skyAt hSky2).1 _ _ _ _ _ _ (h4hb_p1p1_same hpt'.2.2.1 hpt'.2.2.2.1)
        have hSame_v2u1 := h4hb_same_trans hAt2 hSame_v2u2 hSame_u2u1
        have hv2_in := (h4hb_same_trans hAt2 hSame_v2u1 (h4hb_in_same_coord hOv_u1v2.2.2.2.2.1)).1
        have hv1_in := (h4hb_same_trans hAt2 hSame_v2u1 (h4hb_in_same_coord h3a.1.1.2.2.2.2.1)).1
        have hu2_in := (h4hb_same_trans hAt2 hSame_v2u1 (h4hb_in_same_coord h3b.1.1.2.2.2.2.1)).1
        have hu1_in := (h4hb_same_trans hAt2 hSame_v2u1 (h4hb_in_same_coord hOv_u1v2.2.2.2.1)).1
        have hDv2 : pt' ∈ O2.modDom x2 v2 := (hMod2.2.1 v2 _ _).mpr ⟨(hWv2_oc.2 pt' hpt').1, hv2_in⟩
        have hPh_v2v1 : f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 (O2.modPatch v2).1 (O2.modPatch v2).2 pt'.1) v2) pt'.2 ∈ O2.OOp v2 v1 := by
          have hSame_u1v1 := (h4hb_skyAt hSky2).1 _ _ _ _ _ _ (h4hb_p1p1_same h3a.1.1.2.1 h3a.1.1.2.2.1)
          have hEqY : atlasCoord O2.phiY (O2.Q x2 (O2.modPatch v2).1 (O2.modPatch v2).2 pt'.1) v2 =
              O2.phiY v1 v2 (atlasCoord O2.phiY (O2.Q x2 (O2.modPatch v1).1 (O2.modPatch v1).2
                (p1p1Coord τ1 (O2.modPatch v1) (p1p1Coord τ2 τ1 (p1p1Coord (O2.modPatch v2) τ2 pt'.1)))) v1) :=
            (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 (h4hb_in_same_coord hOv_v1v2.2.2.2.1))
              (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 hSame_u1v1)
                (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 hSame_v2u1) (h4hb_in_same_coord hv2_in)))).2.symm
          rw [hEqY]
          exact h4hb_c2p_symp_mem (hO2.1.2.1 v2 v1).2.1
            (h4hb_c_ne hAt2 hLb2 (h4hb_oop_c2p hO2 (hWv2_oc.2 pt' hpt').1 hOv_v1v2.2.2.2.2.2.1)) (hWv2_oc.2 pt' hpt').1
            ((h4hb_oop hO2 v1 v2).2 hOv_v1v2.2.2.2.2.2.1)
        have hPh_v2u2 : f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 (O2.modPatch v2).1 (O2.modPatch v2).2 pt'.1) v2) pt'.2 ∈ O2.OOp v2 u2 := by
          have hEqY : atlasCoord O2.phiY (O2.Q x2 (O2.modPatch v2).1 (O2.modPatch v2).2 pt'.1) v2 =
              O2.phiY u2 v2 (atlasCoord O2.phiY (O2.Q x2 τ2.1 τ2.2 (p1p1Coord (O2.modPatch v2) τ2 pt'.1)) u2) := by
            have h := h4hb_same_trans hAt2 (h4hb_same_symm hAt2 (h4hb_in_same_coord (by rw [h4hb_p1p1_invol] at hOv_u2v2; exact hOv_u2v2.2.2.2.1)))
              (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 hSame_v2u2) (h4hb_in_same_coord hv2_in))
            exact h.2.symm
          rw [hEqY]
          have hP2 := hOv_u2v2.2.2.2.2.2.1; rw [h4hb_p1p1_invol] at hP2
          exact h4hb_c2p_symp_mem (hO2.1.2.1 v2 u2).2.1
            (h4hb_c_ne hAt2 hLb2 (h4hb_oop_c2p hO2 (hWv2_oc.2 pt' hpt').1 hP2)) (hWv2_oc.2 pt' hpt').1 ((h4hb_oop hO2 u2 v2).2 hP2)
        have hPh_v2u1 : f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 (O2.modPatch v2).1 (O2.modPatch v2).2 pt'.1) v2) pt'.2 ∈ O2.OOp v2 u1 := by
          have hEqY : atlasCoord O2.phiY (O2.Q x2 (O2.modPatch v2).1 (O2.modPatch v2).2 pt'.1) v2 =
              O2.phiY u1 v2 (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 (p1p1Coord τ2 τ1 (p1p1Coord (O2.modPatch v2) τ2 pt'.1))) u1) :=
            (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 (h4hb_in_same_coord hOv_u1v2.2.2.2.1))
              (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 hSame_v2u1) (h4hb_in_same_coord hv2_in))).2.symm
          rw [hEqY]
          exact h4hb_c2p_symp_mem (hO2.1.2.1 v2 u1).2.1
            (h4hb_c_ne hAt2 hLb2 (h4hb_oop_c2p hO2 (hWv2_oc.2 pt' hpt').1 hOv_u1v2.2.2.2.2.2.1)) (hWv2_oc.2 pt' hpt').1
            ((h4hb_oop hO2 u1 v2).2 hOv_u1v2.2.2.2.2.2.1)
        have hNV_v2v1 : ((O2.modPatch v2).1 ≠ (O2.modPatch v1).1 → pt'.1.1 ≠ 0) ∧
            ((O2.modPatch v2).2 ≠ (O2.modPatch v1).2 → pt'.1.2 ≠ 0) :=
          ⟨fun hne => by
            have hnz := hOv_v1v2.2.1 hne.symm
            have hEq : (p1p1Coord (O2.modPatch v1) (O2.modPatch v2) (p1p1Coord τ1 (O2.modPatch v1) (p1p1Coord τ2 τ1 (p1p1Coord (O2.modPatch v2) τ2 pt'.1)))).1 = pt'.1.1 := by
              rw [h4hb_p1p1_comp, h4hb_p1p1_comp, h4hb_p1p1_invol]
            rw [← hEq]; dsimp only [p1p1Coord, p1FactorCoord]; simp only [hne.symm, ↓reduceIte]; exact inv_ne_zero hnz,
           fun hne => by
            have hnz := hOv_v1v2.2.2.1 hne.symm
            have hEq : (p1p1Coord (O2.modPatch v1) (O2.modPatch v2) (p1p1Coord τ1 (O2.modPatch v1) (p1p1Coord τ2 τ1 (p1p1Coord (O2.modPatch v2) τ2 pt'.1)))).2 = pt'.1.2 := by
              rw [h4hb_p1p1_comp, h4hb_p1p1_comp, h4hb_p1p1_invol]
            rw [← hEq]; dsimp only [p1p1Coord, p1FactorCoord]; simp only [hne.symm, ↓reduceIte]; exact inv_ne_zero hnz⟩
        have hNV_v2u1 : ((O2.modPatch v2).1 ≠ τ1.1 → pt'.1.1 ≠ 0) ∧ ((O2.modPatch v2).2 ≠ τ1.2 → pt'.1.2 ≠ 0) :=
          ⟨fun hne => by
            have hnz := hOv_u1v2.2.1 hne.symm
            have hEq : (p1p1Coord τ1 (O2.modPatch v2) (p1p1Coord τ2 τ1 (p1p1Coord (O2.modPatch v2) τ2 pt'.1))).1 = pt'.1.1 := by
              rw [h4hb_p1p1_comp, h4hb_p1p1_invol]
            rw [← hEq]; dsimp only [p1p1Coord, p1FactorCoord]; simp only [hne.symm, ↓reduceIte]; exact inv_ne_zero hnz,
           fun hne => by
            have hnz := hOv_u1v2.2.2.1 hne.symm
            have hEq : (p1p1Coord τ1 (O2.modPatch v2) (p1p1Coord τ2 τ1 (p1p1Coord (O2.modPatch v2) τ2 pt'.1))).2 = pt'.1.2 := by
              rw [h4hb_p1p1_comp, h4hb_p1p1_invol]
            rw [← hEq]; dsimp only [p1p1Coord, p1FactorCoord]; simp only [hne.symm, ↓reduceIte]; exact inv_ne_zero hnz⟩
        exact ⟨⟨hO2_ov_of v2 v1 pt' hDv2 hNV_v2v1.1 hNV_v2v1.2 hv1_in hPh_v2v1,
          hO2_ov_of v2 u2 pt' hDv2 hpt'.1 hpt'.2.1 hu2_in hPh_v2u2⟩,
          hO2_ov_of v2 u1 pt' hDv2 hNV_v2u1.1 hNV_v2u1.2 hu1_in hPh_v2u1⟩⟩
  rcases hWov0_3 with ⟨hWov0_3a, hWov0_3b, hL_O2u1, hL_O2C_j1, hL_O2v1, hL_O2B_j1, hWov0_ovC, hWu2_ovC, hWv2_ov3⟩
  -- 3) Compatibility pairs for hc2 Clause (4c) & Clause (5) on (W_t1, W_v1) and (W_t2, W_v1)
  have hDsrc_B := fun i j pt hD => h4hb_dsrc_B hO1 hO2 hO1B hO2B hO1C hO2C hRef1B hRef1C hSky1B hSky1C
    hNear1B hNear1C hc2.1 hArr2C hO1C_sub hO2C_sub hPhase3 hO1C_toB hMod1NV i j (pt := pt) hD
  have hDtgt_B := fun i j pt' hD => h4hb_dtgt_B hO2 hO1B hO2B hO2C hRef2B hRef2C hSky2B hSky2C
    hNear2B hNear2C hB2C hO2C_sub hPhase3 hO2C_toB hMod2NV i j (pt' := pt') hD
  have hPairB1 : OpCompModPair O1_B O2_B c2.affHom (p1B i1) (p2B j1) W_t1 W_v1 := by
    refine ⟨hWt1_oc.1, hWt1_oc.2, fun pt hpt => ?_, hWv1_oc.1, hWv1_oc.2, fun pt' hpt' => ?_, fun pt' hpt' => ?_⟩
    · have hS := hPr_C1.2.2.1 hpt.2.2; rcases hS.2 with ⟨q', hq'T, hMp⟩
      have hNV1 := hMod1NV i1 _ hS.1.1; rw [hPs1, hPt1] at hNV1
      have hNV2 := hMod2NV j1 _ (by rw [← hB2C]; exact hq'T.1); rw [hPu1, hPv1] at hNV2
      have hMpB0 := h4hb_map_CtoB hO1 hO2 hO1B hO2B hO1C hO2C hNear1B hNear2B hNear1C hNear2C hc2.1 hArr2C
        hO1C_sub hO2C_sub hPhase3 hO1C_toB hO2C_toB i1 j1 σ1.1 σ1.2 τ1.1 τ1.2
        (p1p1Coord (O1.modPatch t1) σ1 pt.1) q' pt.2 (hWt1_oc.2 pt hpt).1
        (by simpa [hPs1] using hS.1.2.1) (by simpa [hPs1] using hS.1.2.2.1)
        (by simpa [hPu1, hB2C] using hq'T.2.1) (by simpa [hPu1, hB2C] using hq'T.2.2)
        (by simpa [hPs1, hPu1, hB2C] using hMp)
      refine ⟨by have := hDsrc_B i1 j1 _ hS.1; rwa [h4hb_p1p1_invol] at this,
        p1p1Coord τ1 (O2.modPatch v1) q', hDtgt_B i1 j1 _ hq'T, ?_⟩
      rw [hPt1, hPv1]
      exact h4hb_mapsTo_congr hAt1B hAt2B
        ((h4hb_skyAt hSky1B).1 _ _ _ _ _ _ (by simpa only [h4hb_p1p1_invol] using h4hb_p1p1_same hNV1.1 hNV1.2))
        ((h4hb_skyAt hSky2B).1 _ _ _ _ _ _ (h4hb_p1p1_same hNV2.1 hNV2.2)) hMpB0
    · have hT := hPr_C1.2.2.2.2.2.1 hpt'.2.2; rcases hT.2 with ⟨q, hqS, hMp⟩
      have hNV1 := hMod1NV i1 _ hqS.1; rw [hPs1, hPt1] at hNV1
      have hNV2 := hMod2NV j1 _ (by rw [← hB2C]; exact hT.1.1); rw [hPu1, hPv1] at hNV2
      have hMpB0 := h4hb_map_CtoB hO1 hO2 hO1B hO2B hO1C hO2C hNear1B hNear2B hNear1C hNear2C hc2.1 hArr2C
        hO1C_sub hO2C_sub hPhase3 hO1C_toB hO2C_toB i1 j1 σ1.1 σ1.2 τ1.1 τ1.2
        q (p1p1Coord (O2.modPatch v1) τ1 pt'.1) pt'.2 (hWv1_oc.2 pt' hpt').1
        (by simpa [hPs1] using hqS.2.1) (by simpa [hPs1] using hqS.2.2.1)
        (by simpa [hPu1, hB2C] using hT.1.2.1) (by simpa [hPu1, hB2C] using hT.1.2.2)
        (by simpa [hPs1, hPu1, hB2C] using hMp)
      refine ⟨by have := hDtgt_B i1 j1 _ hT.1; rwa [h4hb_p1p1_invol] at this,
        p1p1Coord σ1 (O1.modPatch t1) q, hDsrc_B i1 j1 _ hqS, ?_⟩
      rw [hPt1, hPv1]
      exact h4hb_mapsTo_congr hAt1B hAt2B
        ((h4hb_skyAt hSky1B).1 _ _ _ _ _ _ (h4hb_p1p1_same hNV1.1 hNV1.2))
        ((h4hb_skyAt hSky2B).1 _ _ _ _ _ _ (by simpa only [h4hb_p1p1_invol] using h4hb_p1p1_same hNV2.1 hNV2.2)) hMpB0
    · rcases hPr_C1.2.2.2.2.2.2 _ hpt'.2.2 with ⟨q, hqW, hMp⟩
      have hS := (hPr_C1.2.2.1 hqW).1; have hT := (hPr_C1.2.2.2.2.2.1 hpt'.2.2).1
      have hNV1 := hMod1NV i1 _ hS.1; rw [hPs1, hPt1] at hNV1
      have hNV2 := hMod2NV j1 _ (by rw [← hB2C]; exact hT.1); rw [hPu1, hPv1] at hNV2
      have hMpB0 := h4hb_map_CtoB hO1 hO2 hO1B hO2B hO1C hO2C hNear1B hNear2B hNear1C hNear2C hc2.1 hArr2C
        hO1C_sub hO2C_sub hPhase3 hO1C_toB hO2C_toB i1 j1 σ1.1 σ1.2 τ1.1 τ1.2
        q (p1p1Coord (O2.modPatch v1) τ1 pt'.1) pt'.2 (hWv1_oc.2 pt' hpt').1
        (by simpa [hPs1] using hS.2.1) (by simpa [hPs1] using hS.2.2.1)
        (by simpa [hPu1, hB2C] using hT.2.1) (by simpa [hPu1, hB2C] using hT.2.2)
        (by simpa [hPs1, hPu1, hB2C] using hMp)
      refine ⟨p1p1Coord σ1 (O1.modPatch t1) q,
        ⟨fun hne => by have hnz := hNV1.1 hne.symm; simp [p1p1Coord, p1FactorCoord, hne.symm, hnz],
         fun hne => by have hnz := hNV1.2 hne.symm; simp [p1p1Coord, p1FactorCoord, hne.symm, hnz],
         by rw [h4hb_p1p1_invol]; exact hqW⟩, ?_⟩
      rw [hPt1, hPv1]
      exact h4hb_mapsTo_congr hAt1B hAt2B
        ((h4hb_skyAt hSky1B).1 _ _ _ _ _ _ (h4hb_p1p1_same hNV1.1 hNV1.2))
        ((h4hb_skyAt hSky2B).1 _ _ _ _ _ _ (by simpa only [h4hb_p1p1_invol] using h4hb_p1p1_same hNV2.1 hNV2.2)) hMpB0
  have hPairB2_src : W_t2 ⊆ opCompModDsrcV2 O1_B O2_B c2.affHom (p1B i2) (p2B j2) ∩ opModDomOv O1_B 0 (p1B i2) (p1B i1) := fun pt hpt => by
    have hS := (hWsS hpt.2.2).1; rcases hS.2 with ⟨q', hq'T, hMp⟩
    have hNV1 := hMod1NV i2 _ hS.1.1; rw [hPs2, hPt2] at hNV1
    have hNV2 := hMod2NV j2 _ (by rw [← hB2C]; exact hq'T.1); rw [hPu2, hPv2] at hNV2
    have hMpB0 := h4hb_map_CtoB hO1 hO2 hO1B hO2B hO1C hO2C hNear1B hNear2B hNear1C hNear2C hc2.1 hArr2C
      hO1C_sub hO2C_sub hPhase3 hO1C_toB hO2C_toB i2 j2 σ2.1 σ2.2 τ2.1 τ2.2
      (p1p1Coord (O1.modPatch t2) σ2 pt.1) q' pt.2 (hWt2_oc.2 pt hpt).1
      (by simpa [hPs2] using hS.1.2.1) (by simpa [hPs2] using hS.1.2.2.1)
      (by simpa [hPu2, hB2C] using hq'T.2.1) (by simpa [hPu2, hB2C] using hq'T.2.2)
      (by simpa [hPs2, hPu2, hB2C] using hMp)
    have hD2B : pt ∈ opCompModDsrcV2 O1_B O2_B c2.affHom (p1B i2) (p2B j2) :=
      ⟨by have := hDsrc_B i2 j2 _ hS.1; rwa [h4hb_p1p1_invol] at this,
       p1p1Coord τ2 (O2.modPatch v2) q', hDtgt_B i2 j2 _ hq'T, by
         rw [hPt2, hPv2]
         exact h4hb_mapsTo_congr hAt1B hAt2B
           ((h4hb_skyAt hSky1B).1 _ _ _ _ _ _ (by simpa only [h4hb_p1p1_invol] using h4hb_p1p1_same hNV1.1 hNV1.2))
           ((h4hb_skyAt hSky2B).1 _ _ _ _ _ _ (h4hb_p1p1_same hNV2.1 hNV2.2)) hMpB0⟩
    have hOvC := (hWsS hpt.2.2).2; dsimp only [opModDomOv] at hOvC; rw [hPs1, hPs2] at hOvC
    have hNV_1 := hMod1NV i1 _ hOvC.2.2.2.2.2.2; rw [hPs1, hPt1] at hNV_1
    have hQ1 := h4hb_bool_quad_nv (s1 := σ2.1) (t1 := (O1.modPatch t2).1) (s2 := σ1.1) (t2 := (O1.modPatch t1).1)
      (z := (p1p1Coord (O1.modPatch t2) σ2 pt.1).1)
      (fun hne => by have hnz := hpt.1 hne.symm; simp [p1p1Coord, p1FactorCoord, hne.symm, hnz])
      hOvC.2.1 (by simpa [p1p1Coord, p1FactorCoord] using hNV_1.1)
    have hQ2 := h4hb_bool_quad_nv (s1 := σ2.2) (t1 := (O1.modPatch t2).2) (s2 := σ1.2) (t2 := (O1.modPatch t1).2)
      (z := (p1p1Coord (O1.modPatch t2) σ2 pt.1).2)
      (fun hne => by have hnz := hpt.2.1 hne.symm; simp [p1p1Coord, p1FactorCoord, hne.symm, hnz])
      hOvC.2.2.1 (by simpa [p1p1Coord, p1FactorCoord] using hNV_1.2)
    have hQ1_eq : (if σ2.1 = (O1.modPatch t2).1 then (p1p1Coord (O1.modPatch t2) σ2 pt.1).1 else (p1p1Coord (O1.modPatch t2) σ2 pt.1).1⁻¹) = pt.1.1 := by
      have := congrArg Prod.fst (h4hb_p1p1_invol (O1.modPatch t2) σ2 pt.1); simpa [p1p1Coord, p1FactorCoord] using this
    have hQ2_eq : (if σ2.2 = (O1.modPatch t2).2 then (p1p1Coord (O1.modPatch t2) σ2 pt.1).2 else (p1p1Coord (O1.modPatch t2) σ2 pt.1).2⁻¹) = pt.1.2 := by
      have := congrArg Prod.snd (h4hb_p1p1_invol (O1.modPatch t2) σ2 pt.1); simpa [p1p1Coord, p1FactorCoord] using this
    rw [hQ1_eq] at hQ1; rw [hQ2_eq] at hQ2
    have hSameB := (h4hb_skyAt hSky1B).1 _ _ _ _ _ _ (h4hb_p1p1_same hpt.1 hpt.2.1)
    have ht2B := (h4hb_same_trans hAt1B hSameB (h4hb_in_same_coord (hO1C_toB _ _ _ i2 hOvC.2.2.2.1))).1
    have ht1B := (h4hb_same_trans hAt1B hSameB (h4hb_in_same_coord (hO1C_toB _ _ _ i1 hOvC.2.2.2.2.1))).1
    have hSame21_B := (h4hb_skyAt hSky1B).1 _ _ _ _ _ _ (h4hb_p1p1_same hQ1.2.1 hQ2.2.1)
    refine ⟨hD2B, (hMod1B.2.1 (p1B i2) _ _).mpr ⟨(hWt2_oc.2 pt hpt).1, by rw [hPt2]; exact ht2B⟩,
      by rw [hPt1, hPt2]; exact hQ1.2.1, by rw [hPt1, hPt2]; exact hQ2.2.1,
      by rw [hPt2]; exact ht2B, by rw [hPt2]; exact ht1B,
      by rw [hPt2]; exact (hNear1B.self_of_nhds.2.1 _ _ _ pt.2 (hWt2_oc.2 pt hpt).1).2 (p1B i2) (p1B i1) ht2B ht1B,
      (hMod1B.2.1 (p1B i1) _ _).mpr ⟨(hWt2_oc.2 pt hpt).1, by
        rw [hPt1, hPt2]; exact (h4hb_same_trans hAt1B (h4hb_same_symm hAt1B hSame21_B) (h4hb_in_same_coord ht1B)).1⟩⟩
  have hWv1_dovB : W_v1 ⊆ opCompModDovV2 O1_B O2_B c2.affHom (p1B i1) (p1B i2) (p2B j1) (p2B j2) := fun pt' hpt' => by
    have hT1 := hPairB1.2.2.2.2.2.1 hpt'
    have hDovC := (hWovS hpt'.2.2.1).1
    dsimp only [opCompModDov] at hDovC; rw [hB2C] at hDovC
    have hNV2 := hMod2NV j2 _ (by rw [← hB2C]; exact hDovC.2.2.2.2.1.1); rw [hPu2, hPv2] at hNV2
    have hQ1 := h4hb_bool_quad_nv (s1 := τ1.1) (t1 := (O2.modPatch v1).1) (s2 := τ2.1) (t2 := (O2.modPatch v2).1)
      (z := (p1p1Coord (O2.modPatch v1) τ1 pt'.1).1)
      (fun hne => by have hnz := hpt'.1 hne.symm; simp [p1p1Coord, p1FactorCoord, hne.symm, hnz])
      (by simpa [hPu1, hPu2] using hDovC.2.1) (by simpa [hPu1, hPu2, p1p1Coord, p1FactorCoord] using hNV2.1)
    have hQ2 := h4hb_bool_quad_nv (s1 := τ1.2) (t1 := (O2.modPatch v1).2) (s2 := τ2.2) (t2 := (O2.modPatch v2).2)
      (z := (p1p1Coord (O2.modPatch v1) τ1 pt'.1).2)
      (fun hne => by have hnz := hpt'.2.1 hne.symm; simp [p1p1Coord, p1FactorCoord, hne.symm, hnz])
      (by simpa [hPu1, hPu2] using hDovC.2.2.1) (by simpa [hPu1, hPu2, p1p1Coord, p1FactorCoord] using hNV2.2)
    have hQ1_eq : (if τ1.1 = (O2.modPatch v1).1 then (p1p1Coord (O2.modPatch v1) τ1 pt'.1).1 else (p1p1Coord (O2.modPatch v1) τ1 pt'.1).1⁻¹) = pt'.1.1 := by
      have := congrArg Prod.fst (h4hb_p1p1_invol (O2.modPatch v1) τ1 pt'.1); simpa [p1p1Coord, p1FactorCoord] using this
    have hQ2_eq : (if τ1.2 = (O2.modPatch v1).2 then (p1p1Coord (O2.modPatch v1) τ1 pt'.1).2 else (p1p1Coord (O2.modPatch v1) τ1 pt'.1).2⁻¹) = pt'.1.2 := by
      have := congrArg Prod.snd (h4hb_p1p1_invol (O2.modPatch v1) τ1 pt'.1); simpa [p1p1Coord, p1FactorCoord] using this
    rw [hQ1_eq] at hQ1; rw [hQ2_eq] at hQ2
    have hSameB := (h4hb_skyAt hSky2B).1 _ _ _ _ _ _ (h4hb_p1p1_same hpt'.1 hpt'.2.1)
    have hv2B : AtlasInChart O2_B.OY (O2_B.Q x2 (O2.modPatch v1).1 (O2.modPatch v1).2 pt'.1) (p2B j2) :=
      (h4hb_same_trans hAt2B hSameB (h4hb_in_same_coord (hO2C_toB _ _ _ j2 (by simpa [hPu1] using hDovC.2.2.2.1)))).1
    have hT2C := (hWovS hpt'.2.2.1).2.2; rcases hT2C.2 with ⟨q2C, hq2S, hq2Mp⟩
    have hT2B_pt : (p1p1Coord (O2.modPatch v1) (O2.modPatch v2) pt'.1, pt'.2) ∈ opCompModDtgtV2 O1_B O2_B c2.affHom (p1B i2) (p2B j2) := by
      have hEqP : p1p1Coord (O2.modPatch v1) (O2.modPatch v2) pt'.1 =
          p1p1Coord τ2 (O2.modPatch v2) (p1p1Coord τ1 τ2 (p1p1Coord (O2.modPatch v1) τ1 pt'.1)) := by
        rw [h4hb_p1p1_comp, h4hb_p1p1_comp]
      rw [hEqP]
      have hNV1_2 := hMod1NV i2 _ hq2S.1; rw [hPs2, hPt2] at hNV1_2
      have hMpB2 := h4hb_map_CtoB hO1 hO2 hO1B hO2B hO1C hO2C hNear1B hNear2B hNear1C hNear2C hc2.1 hArr2C
        hO1C_sub hO2C_sub hPhase3 hO1C_toB hO2C_toB i2 j2 σ2.1 σ2.2 τ2.1 τ2.2
        q2C (p1p1Coord τ1 τ2 (p1p1Coord (O2.modPatch v1) τ1 pt'.1)) pt'.2 (hWv1_oc.2 pt' hpt').1
        (by simpa [hPs2] using hq2S.2.1) (by simpa [hPs2] using hq2S.2.2.1)
        (by simpa [hPu1, hPu2, hB2C] using hT2C.1.2.1) (by simpa [hPu1, hPu2, hB2C] using hT2C.1.2.2)
        (by simpa [hPs2, hPu1, hPu2, hB2C] using hq2Mp)
      refine ⟨by simpa [hPu1, hPu2] using hDtgt_B i2 j2 _ hT2C.1,
        p1p1Coord σ2 (O1.modPatch t2) q2C, hDsrc_B i2 j2 _ hq2S, ?_⟩
      rw [hPt2, hPv2]
      exact h4hb_mapsTo_congr hAt1B hAt2B
        ((h4hb_skyAt hSky1B).1 _ _ _ _ _ _ (h4hb_p1p1_same hNV1_2.1 hNV1_2.2))
        ((h4hb_skyAt hSky2B).1 _ _ _ _ _ _ (by simpa [hPu1, hPu2] using h4hb_p1p1_same hNV2.1 hNV2.2)) hMpB2
    refine ⟨⟨hT1.1, by rw [hPv1, hPv2]; exact hQ1.2.1, by rw [hPv1, hPv2]; exact hQ2.2.1,
      by rw [hPv1]; exact hv2B, by rw [hPv1, hPv2]; exact hT2B_pt.1,
      hUv1_dov (hL_O2B_j1.2.2.2.2.2.2 pt' hpt').2⟩, hT1, by rw [hPv1, hPv2]; exact hT2B_pt⟩
  have hMap_hc2_5 : ∀ pt' ∈ W_v1, ∀ q1B : ℂ × ℂ,
      AtlasMapsTo O1_B.OY O1_B.phiY O2_B.OY O2_B.phiY c2.affHom.Vsrc c2.affHom.f
        (O1_B.Q 0 (O1_B.modPatch (p1B i1)).1 (O1_B.modPatch (p1B i1)).2 q1B)
        (O2_B.Q x2 (O2_B.modPatch (p2B j1)).1 (O2_B.modPatch (p2B j1)).2 pt'.1) →
      (p1p1Coord (O1_B.modPatch (p1B i1)) (O1_B.modPatch (p1B i2)) q1B, pt'.2) ∈ W_t2 := fun pt' hpt' q1B hMpB => by
    rw [hPt1, hPv1] at hMpB; rw [hPt1, hPt2]
    have hSameT := (h4hb_skyAt hSky2B).1 _ _ _ _ _ _ (h4hb_p1p1_same hpt'.1 hpt'.2.1)
    have hM := hWov0_match _ hpt'.2.2
    have hMpC1 := h4hb_map_CtoB hO1 hO2 hO1B hO2B hO1C hO2C hNear1B hNear2B hNear1C hNear2C hc2.1 hArr2C
      hO1C_sub hO2C_sub hPhase3 hO1C_toB hO2C_toB i1 j1 σ1.1 σ1.2 τ1.1 τ1.2
      (ψ (p1p1Coord (O2.modPatch v1) τ1 pt'.1)) (p1p1Coord (O2.modPatch v1) τ1 pt'.1) pt'.2 (hWv1_oc.2 pt' hpt').1
      (by simpa [hPs1] using hM.1.2.1) (by simpa [hPs1] using hM.1.2.2.1)
      (by simpa [hPu1, hB2C] using (hWovS hpt'.2.2.1).2.1.1.2.1)
      (by simpa [hPu1, hB2C] using (hWovS hpt'.2.2.1).2.1.1.2.2) hM.2
    have hInv1 := hc2.1.2.2.2.2.2.2.2.2.1 _ _ hMpC1
    have hMpB_t : AtlasMapsTo O1_B.OY O1_B.phiY O2_B.OY O2_B.phiY c2.affHom.Vsrc c2.affHom.f
        (O1_B.Q 0 (O1.modPatch t1).1 (O1.modPatch t1).2 q1B)
        (O2_B.Q x2 τ1.1 τ1.2 (p1p1Coord (O2.modPatch v1) τ1 pt'.1)) := by
      rcases hMpB with ⟨p0, hp0, hp0V, hfp0⟩
      exact ⟨p0, hp0, hp0V, h4hb_same_trans hAt2B hfp0 hSameT⟩
    have hInv2 := hc2.1.2.2.2.2.2.2.2.2.1 _ _ hMpB_t
    rcases hInv1 with ⟨p1, hP1, hP1v, hfP1⟩; rcases hInv2 with ⟨p2, hP2, hP2v, hfP2⟩
    have hSameQ := h4hb_same_trans hAt1B (h4hb_same_symm hAt1B hfP1)
      (h4hb_same_trans hAt1B (hc2.1.2.2.2.2.2.2.2.1.1 p1 p2 hP1v hP2v
        (h4hb_same_trans hAt2B (h4hb_same_symm hAt2B hP1) hP2)) hfP2)
    have hP1 := h4hb_p1p1_of_same ((h4hb_skyAt hSky1B).2.1.1 _ _ _ _ _ _ hSameQ)
    have hS2 : (p1p1Coord σ1 σ2 (ψ (p1p1Coord (O2.modPatch v1) τ1 pt'.1)), pt'.2) ∈ W_src := by
      simpa [hPs1, hPs2] using hMapW _ hpt'.2.2.1 _ (by simpa [hPs1, hPu1, hB2C] using hM.2)
    have hNV2 := hMod1NV i2 _ (hWsS hS2).1.1.1; rw [hPs2, hPt2] at hNV2
    have hEq2 : p1p1Coord (O1.modPatch t1) (O1.modPatch t2) q1B =
        p1p1Coord σ2 (O1.modPatch t2) (p1p1Coord σ1 σ2 (ψ (p1p1Coord (O2.modPatch v1) τ1 pt'.1))) := by
      simp only [hP1.2.2, h4hb_p1p1_comp]
    rw [hEq2]
    exact ⟨fun hne => by
        have hnz := hNV2.1 hne.symm
        dsimp only [p1p1Coord, p1FactorCoord]; simp only [hne.symm, ↓reduceIte]; exact inv_ne_zero hnz,
      fun hne => by
        have hnz := hNV2.2 hne.symm
        dsimp only [p1p1Coord, p1FactorCoord]; simp only [hne.symm, ↓reduceIte]; exact inv_ne_zero hnz,
      by rw [h4hb_p1p1_invol]; exact hS2⟩
  -- 4) OpModOvPair helpers for O1, O1_B, O2, O2_B, O2_C
  have hOv_O1_s1s2 : OpModOvPair O1 0 s1 s2 W_src W_s1 :=
    ⟨hWso.1, hWso.2, fun _ h => (hWsrc_ov3 h).1.1, hWs1_oc.1, hWs1_oc.2, fun _ h => (hWs1_t1 _ h).1,
     fun pt hpt => by simpa [hPs1, hPs2] using hOv_C12.2.2.2.2.2.2 pt hpt⟩
  have hOv_O1_t1s1 : OpModOvPair O1 0 t1 s1 W_s1 W_t1 :=
    ⟨hWs1_oc.1, hWs1_oc.2, fun _ h => (hWs1_t1 _ h).2, hWt1_oc.1, hWt1_oc.2,
     fun _ h => (hWt1_3a h).1.1, fun _ h => h.2.2⟩
  have hOv_O1_t2s2 : OpModOvPair O1 0 t2 s2 W_src W_t2 :=
    ⟨hWso.1, hWso.2, fun _ h => (hWsrc_ov3 h).1.2, hWt2_oc.1, hWt2_oc.2, fun pt hpt => by
       have hS := (hWsrc_ov3 hpt.2.2).1.2
       have hSame := (h4hb_skyAt hSky1).1 _ _ _ _ _ _ (h4hb_p1p1_same hpt.1 hpt.2.1)
       have ht2 := (h4hb_same_trans hAt1 hSame (h4hb_in_same_coord hS.2.2.2.2.1)).1
       have hs2 := (h4hb_same_trans hAt1 hSame (h4hb_in_same_coord hS.2.2.2.1)).1
       have hEqY : atlasCoord O1.phiY (O1.Q 0 (O1.modPatch t2).1 (O1.modPatch t2).2 pt.1) t2 =
           O1.phiY s2 t2 (atlasCoord O1.phiY (O1.Q 0 σ2.1 σ2.2 (p1p1Coord (O1.modPatch t2) σ2 pt.1)) s2) :=
         (h4hb_same_trans hAt1 (h4hb_same_symm hAt1 (h4hb_in_same_coord hS.2.2.2.1))
           (h4hb_same_trans hAt1 (h4hb_same_symm hAt1 hSame) (h4hb_in_same_coord ht2))).2.symm
       refine hO1_ov_of t2 s2 pt ((hMod1.2.1 t2 _ _).mpr ⟨(hWt2_oc.2 pt hpt).1, ht2⟩) hpt.1 hpt.2.1 hs2 ?_
       rw [hEqY]
       exact h4hb_c2p_symp_mem (hO1.1.2.1 t2 s2).2.1 (h4hb_c_ne hAt1 hLb1 (h4hb_oop_c2p hO1 (hWt2_oc.2 pt hpt).1 hS.2.2.2.2.2.1))
         (hWt2_oc.2 pt hpt).1 ((h4hb_oop hO1 s2 t2).2 hS.2.2.2.2.2.1),
     fun _ h => h.2.2⟩
  have hOv_O1B_12 : OpModOvPair O1_B 0 (p1B i1) (p1B i2) W_t2 W_t1 :=
    ⟨hWt2_oc.1, hWt2_oc.2, fun _ h => (hPairB2_src h).2, hWt1_oc.1, hWt1_oc.2, hWt1_ovB,
     fun pt hpt => by
       have hS2 : (p1p1Coord σ1 σ2 (p1p1Coord (O1.modPatch t1) σ1 pt.1), pt.2) ∈ W_src := by
         simpa [hPs1, hPs2] using hOv_C12.2.2.2.2.2.2 _ hpt.2.2
       have hNV2 := hMod1NV i2 _ (hWsS hS2).1.1.1; rw [hPs2, hPt2] at hNV2
       rw [hPt1, hPt2]
       have hEq : p1p1Coord (O1.modPatch t1) (O1.modPatch t2) pt.1 =
           p1p1Coord σ2 (O1.modPatch t2) (p1p1Coord σ1 σ2 (p1p1Coord (O1.modPatch t1) σ1 pt.1)) := by
         rw [h4hb_p1p1_comp, h4hb_p1p1_comp]
       rw [hEq]
       exact ⟨fun hne => by
           have hnz := hNV2.1 hne.symm
           dsimp only [p1p1Coord, p1FactorCoord]; simp only [hne.symm, ↓reduceIte]; exact inv_ne_zero hnz,
         fun hne => by
           have hnz := hNV2.2 hne.symm
           dsimp only [p1p1Coord, p1FactorCoord]; simp only [hne.symm, ↓reduceIte]; exact inv_ne_zero hnz,
         by rw [h4hb_p1p1_invol]; exact hS2⟩⟩
  have hOv_O1_t1t2 : OpModOvPair O1 0 t1 t2 W_t2 W_t1 :=
    ⟨hWt2_oc.1, hWt2_oc.2, fun pt hpt => by
       have hB := (hPairB2_src hpt).2; dsimp only [opModDomOv] at hB; rw [hPt1, hPt2] at hB
       have hE2 := h4hb_ref_coord_eq hO1 hNear1B hB.2.2.2.1; have hE1 := h4hb_ref_coord_eq hO1 hNear1B hB.2.2.2.2.1
       exact hO1_ov_of t2 t1 pt (hNear1B.self_of_nhds.2.2.1 _ hB.1) hB.2.1 hB.2.2.1 hE1.1 (by rw [hE2.2]; exact (hRef1B.2.1 _ _).2 hB.2.2.2.2.2.1),
     hWt1_oc.1, hWt1_oc.2, fun _ h => (hWt1_3b h).1.1,
     fun pt hpt => by simpa [hPt1, hPt2] using hOv_O1B_12.2.2.2.2.2.2 pt hpt⟩
  have hOv_O2_u1v1 : OpModOvPair O2 x2 u1 v1 W_v1 W_ov0 :=
    ⟨hWv1_oc.1, hWv1_oc.2, fun pt' hpt' => by
       have hT := (hWov0_3a hpt'.2.2).1.1
       have hSame := (h4hb_skyAt hSky2).1 _ _ _ _ _ _ (h4hb_p1p1_same hpt'.1 hpt'.2.1)
       have hv1 := (h4hb_same_trans hAt2 hSame (h4hb_in_same_coord hT.2.2.2.2.1)).1
       have hu1 := (h4hb_same_trans hAt2 hSame (h4hb_in_same_coord hT.2.2.2.1)).1
       have hEqY : atlasCoord O2.phiY (O2.Q x2 (O2.modPatch v1).1 (O2.modPatch v1).2 pt'.1) v1 =
           O2.phiY u1 v1 (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 (p1p1Coord (O2.modPatch v1) τ1 pt'.1)) u1) :=
         (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 (h4hb_in_same_coord hT.2.2.2.1))
           (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 hSame) (h4hb_in_same_coord hv1))).2.symm
       refine hO2_ov_of v1 u1 pt' ((hMod2.2.1 v1 _ _).mpr ⟨(hWv1_oc.2 pt' hpt').1, hv1⟩) hpt'.1 hpt'.2.1 hu1 ?_
       rw [hEqY]
       exact h4hb_c2p_symp_mem (hO2.1.2.1 v1 u1).2.1 (h4hb_c_ne hAt2 hLb2 (h4hb_oop_c2p hO2 (hWv1_oc.2 pt' hpt').1 hT.2.2.2.2.2.1))
         (hWv1_oc.2 pt' hpt').1 ((h4hb_oop hO2 u1 v1).2 hT.2.2.2.2.2.1),
     hWov0_oc.1, hWov0_oc.2, fun _ h => (hWov0_3a h).1.1,
     fun pt' hpt' => by
       have hNV := hMod2NV j1 pt' (hWov0_ovC hpt').1; rw [hPu1, hPv1] at hNV
       exact ⟨fun hne => by
           have hnz := hNV.1 hne.symm
           dsimp only [p1p1Coord, p1FactorCoord]; simp only [show (O2.modPatch u1).1 ≠ (O2.modPatch v1).1 from hne.symm, ↓reduceIte]; exact inv_ne_zero hnz,
         fun hne => by
           have hnz := hNV.2 hne.symm
           dsimp only [p1p1Coord, p1FactorCoord]; simp only [show (O2.modPatch u1).2 ≠ (O2.modPatch v1).2 from hne.symm, ↓reduceIte]; exact inv_ne_zero hnz,
         by rw [h4hb_p1p1_invol]; exact hpt'⟩⟩
  have hOv_O2B_12 : OpModOvPair O2_B x2 (p2B j1) (p2B j2) W_v2 W_v1 :=
    ⟨hWv2_oc.1, hWv2_oc.2, fun pt' hpt' => by
       have hO := (hWv2_ov3 hpt').1.1
       have hSame2 := (h4hb_skyAt hSky2B).1 _ _ _ _ _ _ (h4hb_p1p1_same hpt'.1 hpt'.2.1)
       have hSame1 := (h4hb_skyAt hSky2B).1 _ _ _ _ _ _ (h4hb_p1p1_same hpt'.2.2.1 hpt'.2.2.2.1)
       have hv2B := (h4hb_same_trans hAt2B (h4hb_same_trans hAt2B hSame2 hSame1)
         (h4hb_in_same_coord (hO2C_toB _ _ _ j2 (by simpa [hPu1] using (hWov0_ovC hpt'.2.2.2.2).2.2.2.2.1)))).1
       have hv1B := (h4hb_same_trans hAt2B (h4hb_same_trans hAt2B hSame2 hSame1)
         (h4hb_in_same_coord (hO2C_toB _ _ _ j1 (by simpa [hPu1] using (hWov0_ovC hpt'.2.2.2.2).2.2.2.1)))).1
       have hSameB := (h4hb_skyAt hSky2B).1 _ _ _ _ _ _ (h4hb_p1p1_same hO.2.1 hO.2.2.1)
       exact ⟨(hMod2B.2.1 (p2B j2) _ _).mpr ⟨(hWv2_oc.2 pt' hpt').1, by rw [hPv2]; exact hv2B⟩,
         by rw [hPv1, hPv2]; exact hO.2.1, by rw [hPv1, hPv2]; exact hO.2.2.1,
         by rw [hPv2]; exact hv2B, by rw [hPv2]; exact hv1B,
         by rw [hPv2]; exact (hNear2B.self_of_nhds.2.1 _ _ _ pt'.2 (hWv2_oc.2 pt' hpt').1).2 (p2B j2) (p2B j1) hv2B hv1B,
         (hMod2B.2.1 (p2B j1) _ _).mpr ⟨(hWv2_oc.2 pt' hpt').1, by
           rw [hPv1, hPv2]; exact (h4hb_same_trans hAt2B (h4hb_same_symm hAt2B hSameB) (h4hb_in_same_coord hv1B)).1⟩⟩,
     hWv1_oc.1, hWv1_oc.2, fun pt' hpt' => by
       have hD := (hWv1_dovB hpt').1; have hT2 := (hWv1_dovB hpt').2.2
       exact ⟨hD.1.1, hD.2.1, hD.2.2.1, hD.1.2.1, hD.2.2.2.1, hD.2.2.2.2.2.1, hT2.1.1⟩,
     fun pt' hpt' => by
       have hOvC := hWov0_ovC hpt'.2.2; dsimp only [opModDomOv] at hOvC; rw [hPu1, hPu2] at hOvC
       have hNV2 := hMod2NV j2 _ hOvC.2.2.2.2.2.2; rw [hPu2, hPv2] at hNV2
       rw [hPv1, hPv2]
       have hEq : p1p1Coord (O2.modPatch v1) (O2.modPatch v2) pt'.1 =
           p1p1Coord τ2 (O2.modPatch v2) (p1p1Coord τ1 τ2 (p1p1Coord (O2.modPatch v1) τ1 pt'.1)) := by
         rw [h4hb_p1p1_comp, h4hb_p1p1_comp]
       rw [hEq]
       refine ⟨fun hne => by
           have hnz := hNV2.1 hne.symm
           dsimp only [p1p1Coord, p1FactorCoord]; simp only [hne.symm, ↓reduceIte]; exact inv_ne_zero hnz,
         fun hne => by
           have hnz := hNV2.2 hne.symm
           dsimp only [p1p1Coord, p1FactorCoord]; simp only [hne.symm, ↓reduceIte]; exact inv_ne_zero hnz, ?_⟩
       rw [h4hb_p1p1_invol]
       exact ⟨fun hne => by
           have hnz := hOvC.2.1 hne.symm
           dsimp only [p1p1Coord, p1FactorCoord]; simp only [hne.symm, ↓reduceIte]; exact inv_ne_zero hnz,
         fun hne => by
           have hnz := hOvC.2.2.1 hne.symm
           dsimp only [p1p1Coord, p1FactorCoord]; simp only [hne.symm, ↓reduceIte]; exact inv_ne_zero hnz,
         by rw [h4hb_p1p1_invol]; exact hpt'.2.2⟩⟩
  have hOv_O2_v1v2 : OpModOvPair O2 x2 v1 v2 W_v2 W_v1 :=
    ⟨hWv2_oc.1, hWv2_oc.2, fun _ h => (hWv2_ov3 h).1.1, hWv1_oc.1, hWv1_oc.2, fun pt' hpt' => by
       have hB := hOv_O2B_12.2.2.2.2.2.1 hpt'; dsimp only [opModDomOv] at hB; rw [hPv1, hPv2] at hB
       have hE1 := h4hb_ref_coord_eq hO2 hNear2B hB.2.2.2.1; have hE2 := h4hb_ref_coord_eq hO2 hNear2B hB.2.2.2.2.1
       exact hO2_ov_of v1 v2 pt' (hNear2B.self_of_nhds.2.2.1 _ hB.1) hB.2.1 hB.2.2.1 hE2.1 (by rw [hE1.2]; exact (hRef2B.2.1 _ _).2 hB.2.2.2.2.2.1),
     fun pt' hpt' => by simpa [hPv1, hPv2] using hOv_O2B_12.2.2.2.2.2.2 pt' hpt'⟩
  have hOv_O2C_12 : OpModOvPair O2_C x2 j1 j2 W_u2 W_ov0 :=
    ⟨hWu2_oc.1, hWu2_oc.2, hWu2_ovC, hWov0_oc.1, hWov0_oc.2, hWov0_ovC,
     fun pt' hpt' => by
       have hOv := hWov0_ovC hpt'; dsimp only [opModDomOv] at hOv; rw [hPu1, hPu2] at hOv ⊢
       exact ⟨fun hne => by have hnz := hOv.2.1 hne.symm; simp [p1p1Coord, p1FactorCoord, hne.symm, hnz],
         fun hne => by have hnz := hOv.2.2.1 hne.symm; simp [p1p1Coord, p1FactorCoord, hne.symm, hnz],
         by rw [h4hb_p1p1_invol]; exact hpt'⟩⟩
  have hOv_O2_u2v2 : OpModOvPair O2 x2 u2 v2 W_v2 W_u2 :=
    ⟨hWv2_oc.1, hWv2_oc.2, fun _ h => (hWv2_ov3 h).1.2, hWu2_oc.1, hWu2_oc.2, fun pt' hpt' => by
       have h := (hWov0_3b hpt'.2.2).2.2.2.2.2.2.2; rwa [h4hb_p1p1_invol] at h,
     fun pt' hpt' => by
       have hNV := hMod2NV j2 pt' (hWu2_ovC hpt').1; rw [hPu2, hPv2] at hNV
       exact ⟨fun hne => by
           have hnz := hNV.1 hne.symm
           change (O2.modPatch v2).1 ≠ (O2.modPatch u2).1 at hne
           dsimp only [p1p1Coord, p1FactorCoord]; simp only [hne.symm, ↓reduceIte]; exact inv_ne_zero hnz,
         fun hne => by
           have hnz := hNV.2 hne.symm
           change (O2.modPatch v2).2 ≠ (O2.modPatch u2).2 at hne
           dsimp only [p1p1Coord, p1FactorCoord]; simp only [hne.symm, ↓reduceIte]; exact inv_ne_zero hnz,
         by rw [h4hb_p1p1_invol]; exact hpt'⟩⟩
  have hPairB2 : OpCompModPair O1_B O2_B c2.affHom (p1B i2) (p2B j2) W_t2 W_v2 := by
    refine ⟨hWt2_oc.1, hWt2_oc.2, fun _ h => (hPairB2_src h).1, hWv2_oc.1, hWv2_oc.2, fun pt' hpt' => by
       have hT2C := (hWovS hpt'.2.2.2.2.1).2.2; rcases hT2C.2 with ⟨q2C, hq2S, hq2Mp⟩
       have hNV1 := hMod1NV i2 _ hq2S.1; rw [hPs2, hPt2] at hNV1
       have hNV2 := hMod2NV j2 _ (by rw [← hB2C]; exact hT2C.1.1); rw [hPu2, hPv2] at hNV2
       have hEqU2 : p1p1Coord (O2.modPatch v2) τ2 pt'.1 =
           p1p1Coord τ1 τ2 (p1p1Coord τ2 τ1 (p1p1Coord (O2.modPatch v2) τ2 pt'.1)) :=
         (h4hb_p1p1_invol τ2 τ1 _).symm
       have hMpB2 := h4hb_map_CtoB hO1 hO2 hO1B hO2B hO1C hO2C hNear1B hNear2B hNear1C hNear2C hc2.1 hArr2C
         hO1C_sub hO2C_sub hPhase3 hO1C_toB hO2C_toB i2 j2 σ2.1 σ2.2 τ2.1 τ2.2
         q2C (p1p1Coord τ1 τ2 (p1p1Coord τ2 τ1 (p1p1Coord (O2.modPatch v2) τ2 pt'.1))) pt'.2 (hWv2_oc.2 pt' hpt').1
         (by simpa [hPs2] using hq2S.2.1) (by simpa [hPs2] using hq2S.2.2.1)
         (by simpa [hPu1, hPu2, hB2C] using hT2C.1.2.1) (by simpa [hPu1, hPu2, hB2C] using hT2C.1.2.2)
         (by simpa [hPs2, hPu1, hPu2, hB2C] using hq2Mp)
       refine ⟨by have := hDtgt_B i2 j2 _ hT2C.1; dsimp only at this; rw [hPu1, hPu2, ← hEqU2, h4hb_p1p1_invol] at this; exact this,
         p1p1Coord σ2 (O1.modPatch t2) q2C, hDsrc_B i2 j2 _ hq2S, ?_⟩
       rw [hPt2, hPv2]
       exact h4hb_mapsTo_congr hAt1B hAt2B
         ((h4hb_skyAt hSky1B).1 _ _ _ _ _ _ (h4hb_p1p1_same hNV1.1 hNV1.2))
         ((h4hb_skyAt hSky2B).1 _ _ _ _ _ _ (by
           rw [hPu1] at hNV2
           simpa only [← hEqU2, h4hb_p1p1_invol] using h4hb_p1p1_same hNV2.1 hNV2.2)) hMpB2,
     fun pt' hpt' => by
       have hM := hWov0_match _ hpt'.2.2.2.2
       set q0 := ψ (p1p1Coord τ2 τ1 (p1p1Coord (O2.modPatch v2) τ2 pt'.1))
       have hS2 : (p1p1Coord σ1 σ2 q0, pt'.2) ∈ W_src := by
         simpa [hPs1, hPs2, q0] using hMapW _ hpt'.2.2.2.2.1 _ (by simpa [hPs1, hPu1, hB2C] using hM.2)
       have hNV2 := hMod1NV i2 _ (hWsS hS2).1.1.1; rw [hPs2, hPt2] at hNV2
       have hSame_12_B : AtlasSame O1_B.OY O1_B.phiY (O1_B.Q 0 σ1.1 σ1.2 q0)
           (O1_B.Q 0 σ2.1 σ2.2 (p1p1Coord σ1 σ2 q0)) := by
         have hOv21 := (hWsS hS2).2; dsimp only [opModDomOv] at hOv21; rw [hPs1, hPs2] at hOv21
         exact (h4hb_skyAt hSky1B).1 _ _ _ _ _ _ (h4hb_p1p1_same
           (fun hne => by
             have hnz := hOv21.2.1 hne.symm; dsimp only [p1p1Coord, p1FactorCoord] at hnz; simp only [hne, ↓reduceIte] at hnz
             exact fun h0 => hnz (by rw [h0, inv_zero]))
           (fun hne => by
             have hnz := hOv21.2.2.1 hne.symm; dsimp only [p1p1Coord, p1FactorCoord] at hnz; simp only [hne, ↓reduceIte] at hnz
             exact fun h0 => hnz (by rw [h0, inv_zero])))
       have hSame_s2t2_B := (h4hb_skyAt hSky1B).1 _ _ _ _ _ _ (h4hb_p1p1_same hNV2.1 hNV2.2)
       have hSame_t := h4hb_same_trans hAt2B (h4hb_same_symm hAt2B ((h4hb_skyAt hSky2B).1 _ _ _ _ _ _ (h4hb_p1p1_same hpt'.2.2.1 hpt'.2.2.2.1)))
         (h4hb_same_symm hAt2B ((h4hb_skyAt hSky2B).1 _ _ _ _ _ _ (h4hb_p1p1_same hpt'.1 hpt'.2.1)))
       refine ⟨p1p1Coord σ2 (O1.modPatch t2) (p1p1Coord σ1 σ2 q0),
         ⟨fun hne => by
            have hnz := hNV2.1 hne.symm
            dsimp only [p1p1Coord, p1FactorCoord]; simp only [hne.symm, ↓reduceIte]; exact inv_ne_zero hnz,
          fun hne => by
            have hnz := hNV2.2 hne.symm
            dsimp only [p1p1Coord, p1FactorCoord]; simp only [hne.symm, ↓reduceIte]; exact inv_ne_zero hnz,
          by rw [h4hb_p1p1_invol]; exact hS2⟩, ?_⟩
       rw [hPt2, hPv2]
       exact h4hb_mapsTo_congr hAt1B hAt2B (h4hb_same_trans hAt1B hSame_12_B hSame_s2t2_B) hSame_t
         (hPsi_mapsB _ hpt'.2.2.2.2.2.1)⟩
  -- 5) Assemble the 5-step operator-module descent chain on W_ov0!
  have hdS_an : f1ZIsAnalytic 0 U_t1 dS :=
    h4hb_zAn_mono (U := O1.O3Op t1 s1 s2 ∩ O1.O3Op t1 t2 s2) hUt1_oc.1 hUt1_oc.2 (fun _ h => ⟨h.1.2, h.2⟩) (hB1.1 hO1 t1 t2 t1 s1 s2 s1).1.1
  have hdT_an : f1ZIsAnalytic 0 U_ov0 dT :=
    h4hb_zAn_mono hUov0_oc.1 hUov0_oc.2 (fun _ h => (hO2C_o2 j1 j2).2 h.1.1) (hB1.1 hO2 u1 u2 u1 v1 v2 v1).1.1
  have hkdS_an : f1ZIsAnalytic 0 U_v1 (c2.kOp (p1B i1) (p2B j1) dS) :=
    ((hc2.2.2.2.2.1 (p1B i1) (p2B j1) U_t1 U_v1 hUt1_oc.1 hUt1_oc.2 (fun _ h => (hO1B.1.2.1 _ _).2.2 h.1.1)
      hUv1_oc.1 hUv1_oc.2 (fun _ h => h.1.1.2.1) (fun _ h => h.2.1)).2.2.2.2.1 0 dS hdS_an).1
  have hTOpB_an : f1ZIsAnalytic 0 U_v1 (c2.TOp (p1B i1) (p1B i2) (p2B j1) (p2B j2)) :=
    h4hb_zAn_mono hUv1_oc.1 hUv1_oc.2 hUv1_dov (hc2.2.2.2.2.2.1 (p1B i1) (p1B i2) (p2B j1) (p2B j2)).1
  have hMid_sym_an : f1ZIsAnalytic 0 U_v1 (f1ZProd 0 0 (c2.kOp (p1B i1) (p2B j1) dS) (c2.TOp (p1B i1) (p1B i2) (p2B j1) (p2B j2))) :=
    h4hb_zProd_an hF1 hkdS_an hTOpB_an
  have hPhiMid_an : f1ZIsAnalytic 0 U_ov0 (O2.phiOp u1 v1 (f1ZProd 0 0 (c2.kOp (p1B i1) (p2B j1) dS) (c2.TOp (p1B i1) (p1B i2) (p2B j1) (p2B j2)))) :=
    ((hO2.2.1 u1 v1 U_v1 U_ov0 hUv1_oc.1 hUv1_oc.2 (fun _ h => (hRef2B.1 (p2B j1)).2.2 ((hO2B.1.2.1 _ _).2.2 h.1.1.1))
      hUov0_oc.1 hUov0_oc.2 (fun _ h => h.1.2) (fun _ h => h.2)).2.2.2.2.1 0 _ hMid_sym_an).1
  have hTOp2_an : f1ZIsAnalytic 0 U_ov0 TOp2 := h4hb_zProd_an hF1 hPhiMid_an hdT_an
  -- Analyticity of intermediate module sections
  have hTau1C_an := (hMod1C.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i1 i2 W_src W_s1 hOv_C12).2.2.2 d v hv
  have hTau1O_an := (hMod1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s1 s2 W_src W_s1 hOv_O1_s1s2).2.2.2 d v hv
  have hv_t2 := (hMod1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t2 s2 W_src W_t2 hOv_O1_t2s2).2.2.2 d v hv
  have hv_t1B := (hMod1B.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (p1B i1) (p1B i2) W_t2 W_t1 hOv_O1B_12).2.2.2 d _ hv_t2
  have hv_t1O := (hMod1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t1 t2 W_t2 W_t1 hOv_O1_t1t2).2.2.2 d _ hv_t2
  have hv_t1L := (hMod1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t1 s1 W_s1 W_t1 hOv_O1_t1s1).2.2.2 d _ hTau1C_an
  have hv_v2 := ((hc2.2.2.2.2.2.2.2.1 (p1B i2) (p2B j2)).1 W_t2 W_v2 hPairB2).2.2.2 d _ hv_t2
  have hv_v1_tauB := (hMod2B.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (p2B j1) (p2B j2) W_v2 W_v1 hOv_O2B_12).2.2.2 d _ hv_v2
  have hv_v1_tauO := (hMod2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v1 v2 W_v2 W_v1 hOv_O2_v1v2).2.2.2 d _ hv_v2
  have hv_v1_F := ((hc2.2.2.2.2.2.2.2.1 (p1B i1) (p2B j1)).1 W_t1 W_v1 hPairB1).2.2.2 d _ hv_t1B
  have hv_v1_T := hMod2B.2.2.2.2.2.1 (p2B j1) U_v1 W_v1 0 d _ _ hL_O2B_j1 hTOpB_an hv_v1_tauB
  have hv_v1_midO := hMod2.2.2.2.2.2.1 v1 U_v1 W_v1 0 d _ _ hL_O2v1 hMid_sym_an hv_v1_tauO
  have hv_u2 := (hMod2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u2 v2 W_v2 W_u2 hOv_O2_u2v2).2.2.2 d _ hv_v2
  have hv_ov_tauC := (hMod2C.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j1 j2 W_u2 W_ov0 hOv_O2C_12).2.2.2 d _ hv_u2
  have hv_ov_tauO := (hMod2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u1 u2 W_u2 W_ov0
    ⟨hWu2_oc.1, hWu2_oc.2, fun pt' hpt' => by
       have hC := hWu2_ovC hpt'; dsimp only [opModDomOv] at hC; rw [hPu1, hPu2] at hC
       have hE2 := h4hb_ref_coord_eq hO2 hNear2C hC.2.2.2.1; have hE1 := h4hb_ref_coord_eq hO2 hNear2C hC.2.2.2.2.1
       exact hO2_ov_of u2 u1 pt' (hNear2C.self_of_nhds.2.2.1 _ hC.1) hC.2.1 hC.2.2.1 hE1.1 (by rw [hE2.2]; exact (hRef2C.2.1 j2 j1).2 hC.2.2.2.2.2.1),
     hWov0_oc.1, hWov0_oc.2, fun _ h => (hWov0_3b h).1.1,
     fun pt' hpt' => by simpa [hPu1, hPu2] using hOv_O2C_12.2.2.2.2.2.2 pt' hpt'⟩).2.2.2 d _ hv_u2
  -- Step 1: on W_t1, O1.tauMod 0 t1 s1 (O1_C.tauMod 0 i1 i2 v) = O1_B.modAct 0 (p1B i1) dS (O1_B.tauMod 0 (p1B i1) (p1B i2) (O1.tauMod 0 t2 s2 v))
  have hStep1 : opModEqOn W_t1 (O1.tauMod 0 t1 s1 (O1_C.tauMod 0 i1 i2 v))
      (O1_B.modAct 0 (p1B i1) dS (O1_B.tauMod 0 (p1B i1) (p1B i2) (O1.tauMod 0 t2 s2 v))) := by
    have hA := (hMod1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t1 s1 W_s1 W_t1 hOv_O1_t1s1).1 d _ _ hTau1C_an hTau1O_an
      (hNear1C.self_of_nhds.2.2.2.2.1 i1 i2 W_src W_s1 d v hOv_C12 hv)
    have hB := hB1.2.1 hO1 hSky1 t1 t2 s1 s2 hWso.1 hWso.2 hWt1_oc.1 hWt1_oc.2 hL_O1t1
      (fun _ h => ⟨h.1.2, h.2⟩) hWt1_3a hWt1_3b hWsrc_ov3
      (fun pt hpt => by
        rw [← h4hb_p1p1_comp (O1.modPatch t1) σ1 σ2 pt.1]
        simpa [hPs1, hPs2] using hOv_C12.2.2.2.2.2.2 _ hpt.2.2) hv
    have hC := hMod1.2.2.2.2.1 t1 U_t1 W_t1 0 d dS dS _ _ hL_O1t1 hdS_an hdS_an hv_t1O hv_t1B
      (fun _ _ _ => rfl) (h4hb_modEq_symm (hNear1B.self_of_nhds.2.2.2.2.1 (p1B i1) (p1B i2) W_t2 W_t1 d _ hOv_O1B_12 hv_t2))
    have hD := h4hb_modEq_symm (hNear1B.self_of_nhds.2.2.2.1 (p1B i1) U_t1 W_t1 0 d dS _ hL_O1B_i1 hdS_an hv_t1B)
    exact h4hb_modEq_trans hA (h4hb_modEq_trans hB (h4hb_modEq_trans hC hD))
  -- Step 2: on W_v1, c2.FMod (O1.tauMod 0 t1 s1 (O1_C.tauMod 0 i1 i2 v)) = O2.modAct x2 v1 (kOp dS * TOpB) (O2.tauMod x2 v1 v2 (c2.FMod (O1.tauMod 0 t2 s2 v)))
  have hStep2 : opModEqOn W_v1 (c2.FMod (p1B i1) (p2B j1) (O1.tauMod 0 t1 s1 (O1_C.tauMod 0 i1 i2 v)))
      (O2.modAct x2 v1 (f1ZProd 0 0 (c2.kOp (p1B i1) (p2B j1) dS) (c2.TOp (p1B i1) (p1B i2) (p2B j1) (p2B j2)))
        (O2.tauMod x2 v1 v2 (c2.FMod (p1B i2) (p2B j2) (O1.tauMod 0 t2 s2 v)))) := by
    have hActB_an := hMod1B.2.2.2.2.2.1 (p1B i1) U_t1 W_t1 0 d dS _ hL_O1B_i1 hdS_an hv_t1B
    have hA := ((hc2.2.2.2.2.2.2.2.1 (p1B i1) (p2B j1)).1 W_t1 W_v1 hPairB1).1 d _ _ hv_t1L
      (by simpa using hActB_an) hStep1
    have hB := (hc2.2.2.2.2.2.2.2.1 (p1B i1) (p2B j1)).2.2 U_t1 U_v1 W_t1 W_v1 hPairB1
      hL_O1B_i1 hL_O2B_j1 (fun _ h => h.1.1.2.1) (fun _ h => h.2.1) 0 d dS _ hdS_an hv_t1B
    have hC := hMod2B.2.2.2.2.1 (p2B j1) U_v1 W_v1 0 d _ _ _ _ hL_O2B_j1 hkdS_an hkdS_an hv_v1_F
      (by simpa using hv_v1_T) (fun _ _ _ => rfl)
      (hc2.2.2.2.2.2.2.2.2.1 (p1B i1) (p1B i2) (p2B j1) (p2B j2) W_t2 W_v1 hWt2_oc hPairB2_src hWv1_oc hWv1_dovB hMap_hc2_5 d _ hv_t2)
    have hD := h4hb_modEq_symm (hMod2B.2.2.2.2.2.2.2.1 (p2B j1) U_v1 W_v1 0 0 d _ _ _ hL_O2B_j1 hkdS_an hTOpB_an hv_v1_tauB)
    have hE := hMod2B.2.2.2.2.1 (p2B j1) U_v1 W_v1 0 d _ _ _ _ hL_O2B_j1 hMid_sym_an hMid_sym_an hv_v1_tauB hv_v1_tauO
      (fun _ _ _ => rfl) (hNear2B.self_of_nhds.2.2.2.2.1 (p2B j1) (p2B j2) W_v2 W_v1 d _ hOv_O2B_12 hv_v2)
    have hF := hNear2B.self_of_nhds.2.2.2.1 (p2B j1) U_v1 W_v1 0 d _ _ hL_O2B_j1 hMid_sym_an hv_v1_tauO
    exact h4hb_modEq_trans hA (h4hb_modEq_trans hB (h4hb_modEq_trans hC (h4hb_modEq_trans hD (h4hb_modEq_trans hE hF))))
  -- Step 3: on W_ov0, apply O2.tauMod x2 u1 v1, hB1.2.1 hO2 hSky2 u1 u2 v1 v2, f1ZProd, and hNear2C!
  have hStep3 : opModEqOn W_ov0 (FMod2 i1 j1 (O1_C.tauMod 0 i1 i2 v))
      (O2_C.modAct x2 j1 TOp2 (O2_C.tauMod x2 j1 j2 (FMod2 i2 j2 v))) := by
    have hA := (hMod2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u1 v1 W_v1 W_ov0 hOv_O2_u1v1).1 d _ _
      (((hc2.2.2.2.2.2.2.2.1 (p1B i1) (p2B j1)).1 W_t1 W_v1 hPairB1).2.2.2 d _ hv_t1L)
      (by simpa using hv_v1_midO) hStep2
    have hB := hMod2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u1 v1 U_v1 U_ov0 W_v1 W_ov0 hOv_O2_u1v1
      hL_O2v1 hL_O2u1 (fun _ h => h.1.2) (fun _ h => h.2) 0 d _ _ hMid_sym_an hv_v1_tauO
    have hB2 := hB1.2.1 hO2 hSky2 u1 u2 v1 v2 hWv2_oc.1 hWv2_oc.2 hWov0_oc.1 hWov0_oc.2 hL_O2u1
      (fun _ h => (hO2C_o2 j1 j2).2 h.1.1) hWov0_3a hWov0_3b hWv2_ov3
      (fun pt' hpt' => by
        rw [← h4hb_p1p1_comp τ1 τ2 (O2.modPatch v2) pt'.1]
        exact hOv_O2_u2v2.2.2.2.2.2.2 _ (by simpa [hPu1, hPu2] using hOv_O2C_12.2.2.2.2.2.2 pt' hpt')) hv_v2
    have hC := hMod2.2.2.2.2.1 u1 U_ov0 W_ov0 0 d _ _ _ _ hL_O2u1 hPhiMid_an hPhiMid_an
      ((hMod2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u1 v1 W_v1 W_ov0 hOv_O2_u1v1).2.2.2 d _ hv_v1_tauO)
      (by simpa using hMod2.2.2.2.2.2.1 u1 U_ov0 W_ov0 0 d dT _ hL_O2u1 hdT_an hv_ov_tauO)
      (fun _ _ _ => rfl) hB2
    have hD := h4hb_modEq_symm (hMod2.2.2.2.2.2.2.2.1 u1 U_ov0 W_ov0 0 0 d _ dT _ hL_O2u1 hPhiMid_an hdT_an hv_ov_tauO)
    have hE := hMod2.2.2.2.2.1 u1 U_ov0 W_ov0 0 d TOp2 TOp2 _ _ hL_O2u1 hTOp2_an hTOp2_an hv_ov_tauO hv_ov_tauC
      (fun _ _ _ => rfl) (h4hb_modEq_symm (hNear2C.self_of_nhds.2.2.2.2.1 j1 j2 W_u2 W_ov0 d _ hOv_O2C_12 hv_u2))
    have hF := h4hb_modEq_symm (hNear2C.self_of_nhds.2.2.2.1 j1 U_ov0 W_ov0 0 d TOp2 _ hL_O2C_j1 hTOp2_an hv_ov_tauC)
    exact h4hb_modEq_trans hA (h4hb_modEq_trans hB (h4hb_modEq_trans hC (h4hb_modEq_trans hD (h4hb_modEq_trans hE hF))))
  simpa [hB2C] using hStep3 d' pt0' ⟨hpt0', hpt0'_Nt⟩

/-! ### 4. Main Exported Theorem (`S_h_4c2c_common_refinement_mod_conjugation_v1_v1`) -/

theorem S_h_4c2c_common_refinement_mod_conjugation_v1_v1
    (hB1 : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1) :
    T_h_4c2c_common_refinement_mod_conjugation_v1 := by
  intro Lam ι κ γ δ m n _ _ O1 O2 O1_B O2_B O1_C O2_C r1B r2B r1C r2C p1B p2B rho E phi psi c2 h2C
    bsrc btgt α₂ β₂ _ _ B1 B2 hO1 hO2 hO1B hO2B hO1C hO2C hRef1B hRef2B hRef1C hRef2C
    hSky1 hSky2 hSky1B hSky2B hSky1C hSky2C hNear1B hNear2B hNear1C hNear2C hc2 hB2C hArr2C
    hO1C_sub hO2C_sub hO1C_ph hO2C_ph hO1C_o2 hO2C_o2 hPhase3 hO1C_toB hO2C_toB hMod1NV hMod2NV _ _
  exact ⟨fun i j => h4hb_c2C_mod4 hO1 hO2 hO1B hO2B hO1C hO2C hRef1B hRef2B hRef1C hRef2C
      hSky1 hSky2 hSky1B hSky2B hSky1C hSky2C hNear1B hNear2B hNear1C hNear2C hc2 hB2C hArr2C
      hO1C_sub hO2C_sub hO1C_ph hO2C_ph hPhase3 hO1C_toB hO2C_toB hMod1NV hMod2NV i j,
    fun i1 i2 j1 j2 W_src W_ov hWso hWsS hWovo hWovS hMapW d v hv =>
      h4hb_c2C_mod5 hB1 hF1 hO1 hO2 hO1B hO2B hO1C hO2C hRef1B hRef2B hRef1C hRef2C
        hSky1 hSky2 hSky1B hSky2B hSky1C hSky2C hNear1B hNear2B hNear1C hNear2C hc2 hB2C hArr2C
        hO1C_sub hO2C_sub hO1C_ph hO2C_ph hO1C_o2 hO2C_o2 hPhase3 hO1C_toB hO2C_toB hMod1NV hMod2NV
        i1 i2 j1 j2 W_src W_ov hWso hWsS hWovo hWovS hMapW d v hv⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
