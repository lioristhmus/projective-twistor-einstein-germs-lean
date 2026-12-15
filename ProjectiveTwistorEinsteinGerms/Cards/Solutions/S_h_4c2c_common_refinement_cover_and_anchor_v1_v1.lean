module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_cover_and_anchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_aff_germ_cancellation_and_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_retained_incidence_root_atlas_v1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix Classical

/-! ### 1. Projection, Atlas, Phase-Space, Conic, and Rooted-Germ Helpers -/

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

private lemma h4hb_mod {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleV2 O := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h4hb_localSky0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases (h4hb_cal hO).1.2.2.1 with ⟨W1, hW1n, hQhol⟩
  rcases mem_nhds_iff.mp hW1n with ⟨W1o, hW1osub, hW1open, h0W1o⟩
  rcases mem_nhds_iff.mp (h4hb_cal hO).1.2.2.2 with ⟨W1s, hW1ssub, hW1sopen, h0W1s⟩
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W2, hW2n, hW2o, hPh⟩
  rcases h4hb_mod hO with ⟨W3, hW3n, hW3o, hMod, _⟩
  exact ⟨((W1o ∩ W1s) ∩ W2) ∩ W3,
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (hW1open.mem_nhds h0W1o)
      (hW1sopen.mem_nhds h0W1s)) hW2n) hW3n,
    ((hW1open.inter hW1sopen).inter hW2o).inter hW3o,
    fun a b y hy => hQhol a b y ⟨hW1osub hy.1.1.1.1, hy.2⟩,
    fun x hx => ⟨hW1ssub hx.1.1.2, hPh x hx.1.2, hMod x hx.2⟩⟩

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
    IsOpen {y ∈ V i | AtlasInChart O' (f (i, y)) j} ∧
    ContinuousOn (fun y => atlasCoord phi' (f (i, y)) j) {y ∈ V i | AtlasInChart O' (f (i, y)) j} := by
  have hAux : ∀ y ∈ {y ∈ V i | AtlasInChart O' (f (i, y)) j}, ∃ W, IsOpen W ∧ y ∈ W ∧
      W ⊆ {y ∈ V i | AtlasInChart O' (f (i, y)) j} ∧
      ContinuousOn (fun z => atlasCoord phi' (f (i, z)) j) W := fun y ⟨hyV, hyJ⟩ => by
    rcases hMap.2 (i, y) hyV with ⟨k, hEvIn, hDiff⟩
    have hjk : atlasCoord phi' (f (i, y)) k ∈ O' k j :=
      (h4hb_same_trans hAt' (h4hb_same_symm hAt' (h4hb_in_same_coord hEvIn.self_of_nhds))
        (h4hb_in_same_coord hyJ)).1
    rcases mem_nhds_iff.mp hEvIn with ⟨W0, hW0sub, hW0o, hyW0⟩
    rcases mem_nhds_iff.mp (Filter.inter_mem ((hW0o.inter (hVo i)).mem_nhds ⟨hyW0, hyV⟩)
        (hDiff.continuousAt.preimage_mem_nhds ((hAt'.2.1 k j).1.mem_nhds hjk))) with
        ⟨W, hWsub, hWo, hyW⟩
    refine ⟨W, hWo, hyW, fun z hz => ⟨(hWsub hz).1.2,
      (h4hb_same_trans hAt' (h4hb_in_same_coord (hW0sub (hWsub hz).1.1))
        (h4hb_in_same_coord (hWsub hz).2)).1⟩, ?_⟩
    have hContK : ContinuousOn (fun z => atlasCoord phi' (f (i, z)) k) W := fun z hz => by
      rcases hMap.2 (i, z) (hWsub hz).1.2 with ⟨k', hEv', hDiff'⟩
      have hkk : atlasCoord phi' (f (i, z)) k' ∈ O' k' k :=
        (h4hb_same_trans hAt' (h4hb_same_symm hAt' (h4hb_in_same_coord hEv'.self_of_nhds))
          (h4hb_in_same_coord (hW0sub (hWsub hz).1.1))).1
      have hC1 : ContinuousAt (phi' k' k) (atlasCoord phi' (f (i, z)) k') :=
        (hAt'.2.2.2.1 k' k).continuousOn.continuousAt ((hAt'.2.1 k' k).1.mem_nhds hkk)
      have hC2 : ContinuousAt (fun y' => phi' k' k (atlasCoord phi' (f (i, y')) k')) z :=
        ContinuousAt.comp (f := fun y' => atlasCoord phi' (f (i, y')) k') (g := phi' k' k)
          hC1 hDiff'.continuousAt
      refine (hC2.congr ?_).continuousWithinAt
      filter_upwards [hEv', hDiff'.continuousAt.preimage_mem_nhds ((hAt'.2.1 k' k).1.mem_nhds hkk)]
        with w hw' hwO
      exact (h4hb_same_trans hAt' (h4hb_in_same_coord hw') (h4hb_in_same_coord hwO)).2.symm
    exact ((hAt'.2.2.2.1 k j).continuousOn.comp hContK fun z hz => (hWsub hz).2).congr fun z hz =>
      (h4hb_same_trans hAt' (h4hb_in_same_coord (hW0sub (hWsub hz).1.1))
        (h4hb_in_same_coord (hWsub hz).2)).2
  exact ⟨isOpen_iff_mem_nhds.mpr fun y hy =>
      let ⟨W, hWo, hyW, hS, _⟩ := hAux y hy; Filter.mem_of_superset (hWo.mem_nhds hyW) hS,
    fun y hy => let ⟨W, hWo, hyW, _, hC⟩ := hAux y hy
      (hC.continuousAt (hWo.mem_nhds hyW)).continuousWithinAt⟩

private lemma h4hb_recovers (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4hb_c2p_smul (y : P9Pt) (t c : ℂ) :
    f1ContactToPhase y (c * t) = ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) := by
  refine Prod.ext rfl (funext fun i => ?_); fin_cases i <;> simp [f1ContactToPhase, mul_assoc]

private lemma h4hb_p2c_smul {q : F1PhasePt} {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  ext i; fin_cases i <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]

private lemma h4hb_c2p_p2c {q : F1PhasePt} (hq0 : q.2 0 ≠ 0) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  rcases q with ⟨y, p⟩
  ext i <;> fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq0]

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
  have hp0 : ContinuousOn (fun q : F1PhasePt => q.2 0) (O.OOp i j) :=
    ((continuous_apply 0).comp continuous_snd).continuousOn
  exact h4hb_c2p_cont.comp_continuousOn (hPhi.prodMk (hc.mul hp0))

private lemma h4hb_symp_inv {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) {i j : ι} {q : F1PhasePt} (hq : q ∈ O.OOp i j) :
    f1ContactSymplect (O.phiY j i) (O.cY j i) (f1ContactSymplect (O.phiY i j) (O.cY i j) q) = q := by
  have hAt := h4hb_at hO; have hLb := h4hb_lb hO
  have hyO : f1PhaseToContact q ∈ O.OY i j := (h4hb_oop hO i j).1 hq
  have hq0 : q.2 0 ≠ 0 := (h4hb_uop hO i).1 ((hO.1.2.1 i j).2.2 hq)
  have hc1 : O.cY i j (f1PhaseToContact q) ≠ 0 := h4hb_c_ne hAt hLb hyO
  have hp2c : f1PhaseToContact (f1ContactSymplect (O.phiY i j) (O.cY i j) q) = O.phiY i j (f1PhaseToContact q) :=
    h4hb_symp_p2c hc1 hq0
  have hCyc := hLb.2.2 i j i (f1PhaseToContact q) hyO (hAt.2.2.2.2.1 i j hyO)
  rw [hLb.2.1 i _ ((hAt.2.1 i j).2 hyO)] at hCyc
  have hInv : (O.cY j i (O.phiY i j (f1PhaseToContact q)))⁻¹ * ((O.cY i j (f1PhaseToContact q))⁻¹ * q.2 0) = q.2 0 := by
    rw [← mul_assoc, ← mul_inv, hCyc, inv_one, one_mul]
  have hp0 : (f1ContactSymplect (O.phiY i j) (O.cY i j) q).2 0 = (O.cY i j (f1PhaseToContact q))⁻¹ * q.2 0 := rfl
  show f1ContactToPhase (O.phiY j i (f1PhaseToContact (f1ContactSymplect (O.phiY i j) (O.cY i j) q)))
      ((O.cY j i (f1PhaseToContact (f1ContactSymplect (O.phiY i j) (O.cY i j) q)))⁻¹ *
        (f1ContactSymplect (O.phiY i j) (O.cY i j) q).2 0) = q
  rw [hp2c, hp0, hAt.2.2.2.2.2.1 i j _ hyO, hInv]
  exact h4hb_c2p_p2c hq0

private lemma h4hb_utube_sub {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U)
    {y0 : P9Pt} (hy0 : f1ContactToPhase y0 1 ∈ U) :
    ∃ Vy : Set P9Pt, IsOpen Vy ∧ y0 ∈ Vy ∧
      IsOpen {z ∈ f1ConicSector | f1PhaseToContact z ∈ Vy} ∧
      f1IsConic {z ∈ f1ConicSector | f1PhaseToContact z ∈ Vy} ∧
      {z ∈ f1ConicSector | f1PhaseToContact z ∈ Vy} ⊆ U := by
  let Vy : Set P9Pt := {y : P9Pt | f1ContactToPhase y 1 ∈ U}
  have hVyo : IsOpen Vy := hUo.preimage (h4hb_c2p_cont.comp (continuous_id.prodMk continuous_const))
  have hTuo : IsOpen {z ∈ f1ConicSector | f1PhaseToContact z ∈ Vy} :=
    h4hb_p2c_contOn.isOpen_inter_preimage (isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)) hVyo
  have hTuc : f1IsConic {z ∈ f1ConicSector | f1PhaseToContact z ∈ Vy} := fun z ⟨hz0, hzV⟩ c hc =>
    ⟨by simpa [f1ConicSector] using mul_ne_zero hc hz0, by simpa [h4hb_p2c_smul hc] using hzV⟩
  refine ⟨Vy, hVyo, hy0, hTuo, hTuc, fun z ⟨hz0, hzV⟩ => ?_⟩
  have hEq : z = ((f1ContactToPhase (f1PhaseToContact z) 1).1, z.2 0 • (f1ContactToPhase (f1PhaseToContact z) 1).2) := by
    rw [← h4hb_c2p_smul, mul_one]; exact (h4hb_c2p_p2c hz0).symm
  rw [hEq]; exact hUc _ hzV (z.2 0) hz0

private lemma h4hb_pairC : Continuous (fun p : (ℂ × ℂ) × ℂ => (![p.1.1, p.1.2] : H3ModQ)) :=
  continuous_pi fun | 0 => continuous_fst.comp continuous_fst | 1 => continuous_snd.comp continuous_fst

private lemma h4hb_cone_open {V : Set H3ModQ} (hVo : IsOpen V) : IsOpen (h1SymbolCone V) :=
  (hVo.preimage h4hb_pairC).inter (isOpen_ne.preimage continuous_snd)

private lemma h4hb_zAn_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hSub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hSub hq), hVo, hVc,
   fun r => ⟨(hP.2.2.2.1 r).1.mono hSub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hSub hq) c hc⟩,
   fun K hK hKV => hP.2.2.2.2 K hK (hKV.trans hSub)⟩

private lemma h4hb_sheaf_mono {A A' B B' : Set F1PhasePt}
    {φ : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    (hA : A' ⊆ A) (hB : B' ⊆ B) (h : f1IsSheafLocalOpMap A B φ Φ) :
    f1IsSheafLocalOpMap A' B' φ Φ :=
  fun V1 V2 h1 h2 h3 h4 h5 h6 h7 => h V1 V2 h1 h2 (h3.trans hA) h4 h5 (h6.trans hB) h7

private lemma h4hb_iter_congr {V : Set F1PhasePt} (D : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
    (hD : ∀ {f g : F1PhasePt → ℂ}, Set.EqOn f g V → Set.EqOn (D f) (D g) V)
    (n : ℕ) {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g V) :
    Set.EqOn (D^[n] f) (D^[n] g) V := by
  induction n generalizing f g with
  | zero => exact hfg
  | succ n ih =>
    intro q hq; simp only [Function.iterate_succ_apply]
    exact ih (hD hfg) hq

private lemma h4hb_zProd_congr {V : Set F1PhasePt} (hVo : IsOpen V) (m n : ℤ)
    {P1 P2 Q1 Q2 : F1ZSym} (hP : f1ZEqOn V P1 P2) (hQ : f1ZEqOn V Q1 Q2) :
    f1ZEqOn V (f1ZProd m n P1 Q1) (f1ZProd m n P2 Q2) := by
  have hDP : ∀ (i : Fin 3) {f g : F1PhasePt → ℂ}, Set.EqOn f g V → Set.EqOn (f1DP i f) (f1DP i g) V :=
    fun i _ _ hfg q hq => congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (0, Pi.single i 1))
      (Filter.EventuallyEq.fderiv_eq (Filter.mem_of_superset (hVo.mem_nhds hq) hfg))
  have hDY : ∀ (i : Fin 3) {f g : F1PhasePt → ℂ}, Set.EqOn f g V → Set.EqOn (f1DY i f) (f1DY i g) V :=
    fun i _ _ hfg q hq => congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (Pi.single i 1, 0))
      (Filter.EventuallyEq.fderiv_eq (Filter.mem_of_superset (hVo.mem_nhds hq) hfg))
  intro d q hq; simp only [f1ZProd, f1OfDrop]; split_ifs with hd
  · simp only [f1DropProd]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    simp only [f1MultiSum]
    refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    have hP' : Set.EqOn (f1Piece (f1ToDrop m P1) r) (f1Piece (f1ToDrop m P2) r) V := fun z hz => hP (m - r) z hz
    have hQ' : Set.EqOn (f1Piece (f1ToDrop n Q1) s) (f1Piece (f1ToDrop n Q2) s) V := fun z hz => hQ (n - s) z hz
    simp only [f1IterP, f1IterY]
    rw [h4hb_iter_congr (f1DP 2) (hDP 2) _ (h4hb_iter_congr (f1DP 1) (hDP 1) _ (h4hb_iter_congr (f1DP 0) (hDP 0) _ hP')) hq,
        h4hb_iter_congr (f1DY 2) (hDY 2) _ (h4hb_iter_congr (f1DY 1) (hDY 1) _ (h4hb_iter_congr (f1DY 0) (hDY 0) _ hQ')) hq]
  · rfl

private lemma h4hb_zProd_principal (m n : ℤ) (P Q : F1ZSym) (q : F1PhasePt) :
    f1Principal (m + n) (f1ZProd m n P Q) q = f1Principal m P q * f1Principal n Q q := by
  simp [f1Principal, f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop]

private lemma h4hb_zAdj0_principal (P : F1ZSym) (q : F1PhasePt) :
    f1Principal 0 (f1ZAdjoint 0 P) q = P 0 q.1 (-q.2) := by
  simp [f1Principal, f1ZAdjoint, f1OfDrop, f1DropAdjoint, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1NegMom, f1Piece, f1ToDrop]

private lemma h4hb_opModZero_analytic {W : Set ((ℂ × ℂ) × ℂ)}
    (hWo : IsOpen W) (hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) :
    opModIsAnalytic 0 W (fun _ _ _ => (0 : ℂ)) := by
  have hCont : Continuous (fun qt : H3ModPt => ((qt.1 0, qt.1 1), qt.2)) :=
    ((continuous_apply 0).comp continuous_fst |>.prodMk ((continuous_apply 1).comp continuous_fst)).prodMk continuous_snd
  refine ⟨fun _ _ _ _ => rfl, hWo.preimage hCont,
    fun qt hqt c hc => (hWc _ hqt).2 c hc, fun qt hqt => (hWc _ hqt).1,
    fun r => ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp [h3ModPiece, opModToH3Form]⟩,
    fun K _ _ => ⟨1, 1, by norm_num, by norm_num, fun _ _ _ => by simp [opModToH3Form]⟩⟩

private lemma h4hb_germ_modAct_firstUnit {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)} {p : (ℂ × ℂ) × ℂ}
    (hM : OpIsLocallyStandardModuleAtV2 O x) (hL : OpModDomLiftsInto O x i U W) (hp : p ∈ W)
    {P : F1ZSym} (hP : f1ZIsAnalytic 0 U P) (hU1 : f1FirstUnitClass U P) (v : H1SymbolSection W) :
    have hv' : opModIsAnalytic 0 W (O.modAct x i P v.val) := by
      simpa using hM.2.2.2.2.2.1 i U W 0 0 P v.val hL hP v.property
    (Quot.mk (H1RootGermRelV1 (O := O) (x := x) (i := i) (p := p))
      ⟨U, W, hL, hp, ⟨O.modAct x i P v.val, hv'⟩⟩ : H1RootGermV1 O x i p) =
    Quot.mk _ ⟨U, W, hL, hp, v⟩ := by
  intro hv'
  refine Quot.sound ⟨U, W, hL, hp, Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl,
    ⟨O.modAct x i P v.val, hv'⟩, v, fun _ _ _ => rfl, fun _ _ _ => rfl, Quot.sound ?_⟩
  have hpr : f1Principal 0 P (h1SymbolSkyLift O x i p) = 1 := hU1.2 _ (hL.2.2.2.2.2.2 p hp).2
  exact H1SymbolFiberRel.balance P hP v
    ⟨fun _ _ _ => 0, h4hb_opModZero_analytic hL.2.2.2.1 hL.2.2.2.2.1⟩
    (fun d q hq => by simp [opModAdd])
    (fun d q hq => by simp [opModAdd, opModSmul, hpr])

private lemma h4hb_germ_restrict {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {U U' : Set F1PhasePt} {W W' : Set ((ℂ × ℂ) × ℂ)} {p : (ℂ × ℂ) × ℂ}
    (hL : OpModDomLiftsInto O x i U W) (hL' : OpModDomLiftsInto O x i U' W')
    (hU : U' ⊆ U) (hW : W' ⊆ W) (hp : p ∈ W) (hp' : p ∈ W')
    (v : H1SymbolSection W) (w : H1SymbolSection W') (hEq : opModEqOn W' v.val w.val) :
    (Quot.mk (H1RootGermRelV1 (O := O) (x := x) (i := i) (p := p)) ⟨U, W, hL, hp, v⟩ :
      H1RootGermV1 O x i p) =
    Quot.mk _ ⟨U', W', hL', hp', w⟩ :=
  Quot.sound ⟨U', W', hL', hp', hU, Subset.rfl, hW, Subset.rfl, w, w, hEq, fun _ _ _ => rfl, rfl⟩

private lemma p1p1Same_symm {a b c d : Bool} {z w : ℂ × ℂ} (h : P1P1Same a b z c d w) :
    P1P1Same c d w a b z :=
  ⟨h.1.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h1.symm, h2.symm⟩)
     (fun ⟨h1, h2, h3⟩ => Or.inr ⟨h1.symm, h3 ▸ inv_ne_zero h2, by rw [h3, inv_inv]⟩),
   h.2.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h1.symm, h2.symm⟩)
     (fun ⟨h1, h2, h3⟩ => Or.inr ⟨h1.symm, h3 ▸ inv_ne_zero h2, by rw [h3, inv_inv]⟩)⟩

private lemma p1p1Same_trans {a b c d e f : Bool} {z w u : ℂ × ℂ}
    (h1 : P1P1Same a b z c d w) (h2 : P1P1Same c d w e f u) : P1P1Same a b z e f u := by
  refine ⟨?_, ?_⟩
  · rcases h1.1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b, h1c⟩ <;> rcases h2.1 with ⟨h2a, h2b⟩ | ⟨h2a, h2b, h2c⟩
    · exact Or.inl ⟨h1a.trans h2a, h1b.trans h2b⟩
    · exact Or.inr ⟨h1a ▸ h2a, h1b ▸ h2b, h1b ▸ h2c⟩
    · exact Or.inr ⟨h2a ▸ h1a, h1b, h2b ▸ h1c⟩
    · exact Or.inl ⟨by cases a <;> cases c <;> cases e <;> simp_all, by rw [h2c, h1c, inv_inv]⟩
  · rcases h1.2 with ⟨h1a, h1b⟩ | ⟨h1a, h1b, h1c⟩ <;> rcases h2.2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b, h2c⟩
    · exact Or.inl ⟨h1a.trans h2a, h1b.trans h2b⟩
    · exact Or.inr ⟨h1a ▸ h2a, h1b ▸ h2b, h1b ▸ h2c⟩
    · exact Or.inr ⟨h2a ▸ h1a, h1b, h2b ▸ h1c⟩
    · exact Or.inl ⟨by cases b <;> cases d <;> cases f <;> simp_all, by rw [h2c, h1c, inv_inv]⟩

private lemma h4hb_p1p1Same_eq_coord {a b s t : Bool} {z w : ℂ × ℂ} (h : P1P1Same a b z s t w) :
    (a ≠ s → z.1 ≠ 0) ∧ (b ≠ t → z.2 ≠ 0) ∧ w = p1p1Coord (a, b) (s, t) z :=
  ⟨fun hne => h.1.elim (fun h1 => (hne h1.1).elim) fun h1 => h1.2.1,
   fun hne => h.2.elim (fun h2 => (hne h2.1).elim) fun h2 => h2.2.1,
   Prod.ext (h.1.elim (fun ⟨he, hw⟩ => by simp [p1p1Coord, p1FactorCoord, he, hw])
       fun ⟨hn, _, hw⟩ => by simp [p1p1Coord, p1FactorCoord, hn, hw])
     (h.2.elim (fun ⟨he, hw⟩ => by simp [p1p1Coord, p1FactorCoord, he, hw])
       fun ⟨hn, _, hw⟩ => by simp [p1p1Coord, p1FactorCoord, hn, hw])⟩

private lemma h4hb_p1p1Same_coord {σ τ : P1P1Chart} {q : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) :=
  ⟨if he : σ.1 = τ.1 then Or.inl ⟨he, by simp [p1p1Coord, p1FactorCoord, he]⟩
    else Or.inr ⟨he, h1 he, by simp [p1p1Coord, p1FactorCoord, he]⟩,
   if he : σ.2 = τ.2 then Or.inl ⟨he, by simp [p1p1Coord, p1FactorCoord, he]⟩
    else Or.inr ⟨he, h2 he, by simp [p1p1Coord, p1FactorCoord, he]⟩⟩

private lemma h4hb_p1p1Coord_inv {σ τ : P1P1Chart} {q : ℂ × ℂ}
    (_h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (_h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    p1p1Coord τ σ (p1p1Coord σ τ q) = q := by
  ext <;> simp only [p1p1Coord, p1FactorCoord]
  · by_cases h : σ.1 = τ.1
    · simp [h]
    · simp [h, Ne.symm h]
  · by_cases h : σ.2 = τ.2
    · simp [h]
    · simp [h, Ne.symm h]

private lemma h4hb_p1p1Coord_contAt {σ τ : P1P1Chart} {q : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    ContinuousAt (p1p1Coord σ τ) q := by
  refine ContinuousAt.prodMk ?_ ?_
  · simp only [p1FactorCoord]
    by_cases h : σ.1 = τ.1
    · simp only [h, ite_true]; exact continuous_fst.continuousAt
    · simp only [h, ite_false]; exact continuous_fst.continuousAt.inv₀ (h1 h)
  · simp only [p1FactorCoord]
    by_cases h : σ.2 = τ.2
    · simp only [h, ite_true]; exact continuous_snd.continuousAt
    · simp only [h, ite_false]; exact continuous_snd.continuousAt.inv₀ (h2 h)

private lemma h4hb_opModOv_shrink {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hSky : h4HasLocalSkyModuleDataV1 O x)
    {i j : ι} {q : ℂ × ℂ}
    (hi : AtlasInChart O.OY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q) i)
    (hj : AtlasInChart O.OY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q) j)
    (h1 : (O.modPatch i).1 ≠ (O.modPatch j).1 → q.1 ≠ 0)
    (h2 : (O.modPatch i).2 ≠ (O.modPatch j).2 → q.2 ≠ 0) :
    ∀ᶠ w in 𝓝 q, (w, (1 : ℂ)) ∈ opModDomOv O x i j := by
  rcases hSky with ⟨W, hWn, _, hQhol, hQat⟩
  have hxW : x ∈ W := mem_of_mem_nhds hWn
  have hAt := h4hb_at hO
  have hMod : OpIsLocallyStandardModuleAtV2 O x := (hQat x hxW).2.2
  have hPh := (hQat x hxW).2.1
  have hSkyX := (hQat x hxW).1
  set σ := O.modPatch i; set τ := O.modPatch j
  have hQsame := hSkyX.1 σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) (h4hb_p1p1Same_coord h1 h2)
  have hjτ : AtlasInChart O.OY (O.Q x τ.1 τ.2 (p1p1Coord σ τ q)) j :=
    (h4hb_same_trans hAt (h4hb_same_symm hAt hQsame) (h4hb_in_same_coord hj)).1
  have hqi : (q, (1 : ℂ)) ∈ O.modDom x i := (hMod.2.1 i q 1).mpr ⟨one_ne_zero, hi⟩
  have hqj : (p1p1Coord σ τ q, (1 : ℂ)) ∈ O.modDom x j := (hMod.2.1 j _ 1).mpr ⟨one_ne_zero, hjτ⟩
  have hOij : f1ContactToPhase (atlasCoord O.phiY (O.Q x σ.1 σ.2 q) i) 1 ∈ O.OOp i j :=
    (hPh σ.1 σ.2 q 1 one_ne_zero).2.1 i j hi hj
  rcases hQhol σ.1 σ.2 (x, q) ⟨hxW, Set.mem_univ _⟩ with ⟨k, hkEv, hkD⟩
  have hki := (h4hb_same_trans hAt (h4hb_same_symm hAt (h4hb_in_same_coord hkEv.self_of_nhds)) (h4hb_in_same_coord hi)).1
  have hContQ : ContinuousAt (fun w => atlasCoord O.phiY (O.Q x σ.1 σ.2 w) i) q := by
    have hD1 : ContinuousAt (fun w => atlasCoord O.phiY (O.Q x σ.1 σ.2 w) k) q :=
      hkD.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    have hCphi : ContinuousAt (O.phiY k i) (atlasCoord O.phiY (O.Q x σ.1 σ.2 q) k) :=
      (hAt.2.2.2.1 k i).continuousOn.continuousAt ((hAt.2.1 k i).1.mem_nhds hki)
    have hComp : ContinuousAt (fun w => O.phiY k i (atlasCoord O.phiY (O.Q x σ.1 σ.2 w) k)) q :=
      ContinuousAt.comp (g := O.phiY k i) (f := fun w => atlasCoord O.phiY (O.Q x σ.1 σ.2 w) k) hCphi hD1
    refine hComp.congr ?_
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hkEv,
      hD1.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki)] with w hw1 hw2
    have hS : AtlasSame O.OY O.phiY (O.Q x σ.1 σ.2 w) (i, O.phiY k i (atlasCoord O.phiY (O.Q x σ.1 σ.2 w) k)) :=
      h4hb_same_trans hAt (h4hb_in_same_coord hw1) ⟨(hw2 : atlasCoord O.phiY (O.Q x σ.1 σ.2 w) k ∈ O.OY k i), rfl⟩
    exact hS.2.symm
  have hContC2P : Continuous (fun y : P9Pt => f1ContactToPhase y (1 : ℂ)) :=
    h4hb_c2p_cont.comp (continuous_id.prodMk continuous_const)
  have hEv1 : ∀ᶠ w in 𝓝 q, (w, (1 : ℂ)) ∈ O.modDom x i :=
    (continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds ((hMod.1 i).1.mem_nhds hqi)
  have hEv2a : ∀ᶠ w in 𝓝 q, σ.1 ≠ τ.1 → w.1 ≠ 0 := by
    by_cases h : σ.1 = τ.1
    · exact Eventually.of_forall fun _ hc => (hc h).elim
    · exact Filter.Eventually.mono (continuous_fst.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (h1 h))) fun _ hw _ => hw
  have hEv2b : ∀ᶠ w in 𝓝 q, σ.2 ≠ τ.2 → w.2 ≠ 0 := by
    by_cases h : σ.2 = τ.2
    · exact Eventually.of_forall fun _ hc => (hc h).elim
    · exact Filter.Eventually.mono (continuous_snd.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (h2 h))) fun _ hw _ => hw
  have hEv2 : ∀ᶠ w in 𝓝 q, (σ.1 ≠ τ.1 → w.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → w.2 ≠ 0) := hEv2a.and hEv2b
  have hEv3 : ∀ᶠ w in 𝓝 q, (p1p1Coord σ τ w, (1 : ℂ)) ∈ O.modDom x j :=
    ((h4hb_p1p1Coord_contAt h1 h2).prodMk continuousAt_const).preimage_mem_nhds ((hMod.1 j).1.mem_nhds hqj)
  have hEv4 : ∀ᶠ w in 𝓝 q, f1ContactToPhase (atlasCoord O.phiY (O.Q x σ.1 σ.2 w) i) 1 ∈ O.OOp i j :=
    (hContC2P.continuousAt.comp hContQ).preimage_mem_nhds ((hO.1.2.1 i j).1.mem_nhds hOij)
  filter_upwards [hEv1, hEv2, hEv3, hEv4] with w hwi ⟨hw1, hw2⟩ hwj hwO
  have hIn_i := ((hMod.2.1 i w 1).mp hwi).2
  have hIn_jτ := ((hMod.2.1 j _ 1).mp hwj).2
  have hIn_j : AtlasInChart O.OY (O.Q x σ.1 σ.2 w) j :=
    (h4hb_same_trans hAt (hSkyX.1 σ.1 σ.2 w τ.1 τ.2 (p1p1Coord σ τ w) (h4hb_p1p1Same_coord hw1 hw2))
      (h4hb_in_same_coord hIn_jτ)).1
  exact ⟨hwi, hw1, hw2, hIn_i, hIn_j, hwO, hwj⟩

private lemma h4hb_skyFrame_rootTrans {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hM : OpIsLocallyStandardModuleAtV2 O x)
    {i j : ι} {pt : (ℂ × ℂ) × ℂ} (hpt : pt ∈ opModDomOv O x i j) :
    let σ := O.modPatch i; let τ := O.modPatch j
    O.rootTrans i j x σ.1 σ.2 pt.1 =
      O.cY i j (atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i) * O.skyFrame x i pt.1 /
        O.skyFrame x j (p1p1Coord σ τ pt.1) ∧
    O.rootTrans i j x σ.1 σ.2 pt.1 ≠ 0 := by
  intro σ τ
  have hEq := hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i j pt hpt
  have hsf1 := (hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i pt hpt.1).2
  have hsf2 := (hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j _ hpt.2.2.2.2.2.2).2
  have hpt2 : pt.2 ≠ 0 := ((hM.1 i).2 pt hpt.1).1
  have hp2c : f1PhaseToContact (f1ContactToPhase (atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i) pt.2) =
      atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i := h4hb_recovers _ hpt2
  have hcne : O.cY i j (atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i) ≠ 0 := by
    rw [← hp2c]; exact h4hb_c_ne (h4hb_at hO) (h4hb_lb hO) ((h4hb_oop hO i j).1 hpt.2.2.2.2.2.1)
  have hF : O.rootTrans i j x σ.1 σ.2 pt.1 =
      O.cY i j (atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i) * O.skyFrame x i pt.1 /
        O.skyFrame x j (p1p1Coord σ τ pt.1) :=
    eq_div_of_mul_eq hsf2 hEq.symm
  exact ⟨hF, by rw [hF]; exact div_ne_zero (mul_ne_zero hcne hsf1) hsf2⟩

private lemma h4hb_rootTrans_cocycle_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hSky : h4HasLocalSkyModuleDataV1 O x)
    {i j k : ι} {pt : (ℂ × ℂ) × ℂ}
    (h12 : pt ∈ opModDomOv O x i j) (h13 : pt ∈ opModDomOv O x i k)
    (h23 : (p1p1Coord (O.modPatch i) (O.modPatch j) pt.1, pt.2) ∈ opModDomOv O x j k) :
    O.rootTrans i j x (O.modPatch i).1 (O.modPatch i).2 pt.1 *
      O.rootTrans j k x (O.modPatch j).1 (O.modPatch j).2 (p1p1Coord (O.modPatch i) (O.modPatch j) pt.1) =
    O.rootTrans i k x (O.modPatch i).1 (O.modPatch i).2 pt.1 := by
  have hData := hSky.choose_spec.2.2.2 x (mem_of_mem_nhds hSky.choose_spec.1)
  have hAt := h4hb_at hO; have hLb := h4hb_lb hO; have hSkyX := hData.1; have hM := hData.2.2
  have hR12 := (h4hb_skyFrame_rootTrans hO hM h12).1
  have hR13 := (h4hb_skyFrame_rootTrans hO hM h13).1
  have hR23 := (h4hb_skyFrame_rootTrans hO hM h23).1
  have hP12 := h4hb_p1p1Same_coord h12.2.1 h12.2.2.1
  have hP23 := h4hb_p1p1Same_coord h23.2.1 h23.2.2.1
  have hCoord : p1p1Coord (O.modPatch j) (O.modPatch k) (p1p1Coord (O.modPatch i) (O.modPatch j) pt.1) =
      p1p1Coord (O.modPatch i) (O.modPatch k) pt.1 :=
    (h4hb_p1p1Same_eq_coord (p1p1Same_trans hP12 hP23)).2.2
  have hS12 : AtlasSame O.OY O.phiY (i, atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 pt.1) i)
      (j, atlasCoord O.phiY (O.Q x (O.modPatch j).1 (O.modPatch j).2 (p1p1Coord (O.modPatch i) (O.modPatch j) pt.1)) j) :=
    h4hb_same_trans hAt (h4hb_same_symm hAt (h4hb_in_same_coord h12.2.2.2.1))
      (h4hb_same_trans hAt (hSkyX.1 _ _ pt.1 _ _ _ hP12) (h4hb_in_same_coord h23.2.2.2.1))
  have hS23 : AtlasSame O.OY O.phiY
      (j, atlasCoord O.phiY (O.Q x (O.modPatch j).1 (O.modPatch j).2 (p1p1Coord (O.modPatch i) (O.modPatch j) pt.1)) j)
      (k, atlasCoord O.phiY (O.Q x (O.modPatch k).1 (O.modPatch k).2 (p1p1Coord (O.modPatch i) (O.modPatch k) pt.1)) k) :=
    h4hb_same_trans hAt (h4hb_same_symm hAt (h4hb_in_same_coord h23.2.2.2.1))
      (h4hb_same_trans hAt (hSkyX.1 _ _ _ _ _ _ (hCoord ▸ hP23))
        (h4hb_in_same_coord ((hM.2.1 k _ pt.2).mp h13.2.2.2.2.2.2).2))
  have hCyc := hLb.2.2 i j k _ hS12.1 (by rw [hS12.2]; exact hS23.1)
  rw [hS12.2] at hCyc
  have hsf2 := (hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j _ h12.2.2.2.2.2.2).2
  have hsf3 := (hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k _ h13.2.2.2.2.2.2).2
  rw [hR12, hR23, hR13, hCoord]
  field_simp [hsf2, hsf3]
  linear_combination O.skyFrame x i pt.1 * hCyc

/-! ### 2. Mixed-Transition Unitary, Phase Shrinkage, Common Sky Cover, and Anchored Ratio -/

private lemma h4hb_zToDrop_ofDrop (m : ℤ) (D : F1DropSym) :
    f1ToDrop m (f1OfDrop m D) = D := by
  funext r y p; simp [f1ToDrop, f1OfDrop]

private lemma h4hb_zInFilt_ofDrop (m : ℤ) (U : Set F1PhasePt) (D : F1DropSym) :
    f1InFiltration m U (f1OfDrop m D) :=
  fun d hd q _ => by simp [f1OfDrop, not_le.mpr hd]

private lemma h4hb_zEq_ofDrop {m : ℤ} {U : Set F1PhasePt} {D1 D2 : F1DropSym}
    (h : ∀ k, ∀ q ∈ U, D1 k q.1 q.2 = D2 k q.1 q.2) :
    f1ZEqOn U (f1OfDrop m D1) (f1OfDrop m D2) := by
  intro d q hq; simp only [f1OfDrop]; split_ifs
  · exact h _ q hq
  · rfl

private lemma h4hb_zEq_ofDrop_sym {m : ℤ} {U : Set F1PhasePt} {D : F1DropSym} {P : F1ZSym}
    (hF : f1InFiltration m U P) (h : ∀ k, ∀ q ∈ U, D k q.1 q.2 = f1ToDrop m P k q.1 q.2) :
    f1ZEqOn U (f1OfDrop m D) P := by
  intro d q hq; simp only [f1OfDrop]; split_ifs with hd
  · rw [h (m - d).toNat q hq]; simp [f1ToDrop, Int.toNat_of_nonneg (sub_nonneg.mpr hd)]
  · exact (hF d (not_le.mp hd) q hq).symm

private lemma h4hb_zOne_an {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U) :
    f1ZIsAnalytic 0 U f1ZOne := by
  refine ⟨h4hb_zInFilt_ofDrop 0 U f1DropOne, hUo, hUc, fun r => ?_, fun K _ _ => ⟨1, 1, zero_le_one, zero_lt_one, fun r q _ => ?_⟩⟩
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
    f1ZIsAnalytic (m + n) U (f1ZProd m n P Q) :=
  ⟨h4hb_zInFilt_ofDrop (m + n) U _, by
    rw [f1ZProd, h4hb_zToDrop_ofDrop]
    exact (hF1.1 U m n 0 (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop 0 f1ZOne)
      hP.2 hQ.2 (h4hb_zOne_an hP.2.1 hP.2.2.1).2).2.2.2⟩

private lemma h4hb_zAdj_an (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m U (f1ZAdjoint m P) :=
  ⟨h4hb_zInFilt_ofDrop m U _, by
    rw [f1ZAdjoint, h4hb_zToDrop_ofDrop]
    exact (hF1.2.2.1 U m 0 (f1ToDrop m P) (f1ToDrop 0 f1ZOne) hP.2 (h4hb_zOne_an hP.2.1 hP.2.2.1).2).1⟩

private lemma h4hb_zProd_one_l (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZProd 0 m f1ZOne P) P := by
  have h1D : f1DropIsAnalytic 0 U f1DropOne := by
    have h1 := (h4hb_zOne_an hP.2.1 hP.2.2.1).2
    rwa [f1ZOne, h4hb_zToDrop_ofDrop] at h1
  have h := (hF1.1 U m 0 0 (f1ToDrop m P) f1DropOne f1DropOne hP.2 h1D h1D).1
  intro d q hq
  simp only [f1ZProd, f1ZOne, h4hb_zToDrop_ofDrop, f1OfDrop, zero_add]
  split_ifs with hd
  · rw [h (m - d).toNat q hq]; simp [f1ToDrop, Int.toNat_of_nonneg (sub_nonneg.mpr hd)]
  · exact (hP.1 d (not_le.mp hd) q hq).symm

private lemma h4hb_zProd_one_r (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZProd m 0 P f1ZOne) P := by
  have h1D : f1DropIsAnalytic 0 U f1DropOne := by
    have h1 := (h4hb_zOne_an hP.2.1 hP.2.2.1).2
    rwa [f1ZOne, h4hb_zToDrop_ofDrop] at h1
  have h := (hF1.1 U m 0 0 (f1ToDrop m P) f1DropOne f1DropOne hP.2 h1D h1D).2.1
  intro d q hq
  simp only [f1ZProd, f1ZOne, h4hb_zToDrop_ofDrop, f1OfDrop, add_zero]
  split_ifs with hd
  · rw [h (m - d).toNat q hq]; simp [f1ToDrop, Int.toNat_of_nonneg (sub_nonneg.mpr hd)]
  · exact (hP.1 d (not_le.mp hd) q hq).symm

private lemma h4hb_zProd_assoc (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n l : ℤ} {P Q R : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) (hR : f1ZIsAnalytic l U R) :
    f1ZEqOn U (f1ZProd (m + n) l (f1ZProd m n P Q) R)
      (f1ZProd m (n + l) P (f1ZProd n l Q R)) := by
  have h := (hF1.1 U m n l (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop l R) hP.2 hQ.2 hR.2).2.2.1
  intro d q hq
  simp only [f1ZProd, h4hb_zToDrop_ofDrop, f1OfDrop, add_assoc]
  split_ifs; exact h _ q hq; rfl

private lemma h4hb_zAdj_invol (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZAdjoint m (f1ZAdjoint m P)) P := by
  have h := (hF1.2.2.1 U m 0 (f1ToDrop m P) (f1ToDrop 0 f1ZOne) hP.2 (h4hb_zOne_an hP.2.1 hP.2.2.1).2).2.2.1
  exact h4hb_zEq_ofDrop_sym hP.1 (fun k q hq => by simpa [f1ZAdjoint, h4hb_zToDrop_ofDrop] using h k q hq)

private lemma h4hb_zAdj_prod (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZEqOn U (f1ZAdjoint (m + n) (f1ZProd m n P Q))
      (f1ZProd n m (f1ZAdjoint n Q) (f1ZAdjoint m P)) := by
  have h := (hF1.2.2.1 U m n (f1ToDrop m P) (f1ToDrop n Q) hP.2 hQ.2).2.2.2.1
  intro d q hq
  simp only [f1ZAdjoint, f1ZProd, h4hb_zToDrop_ofDrop, f1OfDrop, add_comm]
  split_ifs; exact h _ q hq; rfl

private lemma h4hb_zEq_symm {U : Set F1PhasePt} {P Q : F1ZSym} (h : f1ZEqOn U P Q) : f1ZEqOn U Q P :=
  fun d q hq => (h d q hq).symm

private lemma h4hb_zEq_trans {U : Set F1PhasePt} {P Q R : F1ZSym}
    (h1 : f1ZEqOn U P Q) (h2 : f1ZEqOn U Q R) : f1ZEqOn U P R :=
  fun d q hq => (h1 d q hq).trans (h2 d q hq)

private lemma h4hb_zEq_mono {U V : Set F1PhasePt} {P Q : F1ZSym}
    (hSub : V ⊆ U) (h : f1ZEqOn U P Q) : f1ZEqOn V P Q :=
  fun d q hq => h d q (hSub hq)

private lemma h4hb_g5One_unitary {U : Set F1PhasePt} (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hUo : IsOpen U) (hUc : f1IsConic U) : g5IsNormalizedUnitary U f1ZOne := by
  have h1 := h4hb_zOne_an hUo hUc
  have h1D : f1DropIsAnalytic 0 U f1DropOne := by
    have h := h1.2; rwa [f1ZOne, h4hb_zToDrop_ofDrop] at h
  have hAdj1 : f1ZEqOn U (f1ZAdjoint 0 f1ZOne) f1ZOne :=
    h4hb_zEq_ofDrop (fun k q hq => by
      simpa [f1ZOne, h4hb_zToDrop_ofDrop] using
        (hF1.2.2.1 U 0 0 f1DropOne f1DropOne h1D h1D).2.1 k q hq)
  refine ⟨h1, ⟨h1.1, fun q _ => by simp [f1ZOne, f1OfDrop, f1DropOne]⟩,
    h4hb_zEq_trans (h4hb_zProd_congr hUo 0 0 hAdj1 (fun _ _ _ => rfl)) (h4hb_zProd_one_l hF1 h1),
    h4hb_zEq_trans (h4hb_zProd_congr hUo 0 0 (fun _ _ _ => rfl) hAdj1) (h4hb_zProd_one_l hF1 h1)⟩

private lemma h4hb_d_unit_and_overlap {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hO : IsIndependentOperatorObjectV2 Lam O) (t1 t2 t3 s1 s2 s3 : ι) :
    let d12 := f1ZProd 0 0 (O.COp t1 s1 s2) (f1ZAdjoint 0 (O.COp t1 t2 s2))
    let d23 := f1ZProd 0 0 (O.COp t2 s2 s3) (f1ZAdjoint 0 (O.COp t2 t3 s3))
    let d13 := f1ZProd 0 0 (O.COp t1 s1 s3) (f1ZAdjoint 0 (O.COp t1 t3 s3))
    let W12 := O.O3Op t1 s1 s2 ∩ O.O3Op t1 t2 s2
    let W123 := O.O4Op t1 s1 s2 s3 ∩ O.O4Op t1 t2 s2 s3 ∩ O.O4Op t1 t2 t3 s3
    g5IsNormalizedUnitary W12 d12 ∧
    (∀ V_s V_m, IsOpen V_s → f1IsConic V_s → V_s ⊆ O.UOp s2 →
      IsOpen V_m → f1IsConic V_m → V_m ⊆ W12 →
      Set.MapsTo (fun q => f1ContactSymplect (O.phiY t2 s2) (O.cY t2 s2)
        (f1ContactSymplect (O.phiY t1 t2) (O.cY t1 t2) q)) V_m V_s →
      ∀ m P, f1ZIsAnalytic m V_s P →
        f1ZEqOn V_m (O.phiOp t1 s1 (O.phiOp s1 s2 P))
          (g5Ad d12 m (O.phiOp t1 t2 (O.phiOp t2 s2 P)))) ∧
    g5SatisfiesBothAssocDescent W123 (O.phiOp t1 s1) (O.phiOp t1 t2) d12 d23 d13
      (O.COp t1 t2 t3) (O.COp s1 s2 s3) := by
  intro d12 d23 d13 W12 W123
  have hSQ := hO.1
  have hW12o : IsOpen W12 := (hSQ.2.2.1 t1 s1 s2).1.inter (hSQ.2.2.1 t1 t2 s2).1
  have hW12c : f1IsConic W12 := fun q hq c hc =>
    ⟨(hSQ.2.2.1 t1 s1 s2).2.1 q hq.1 c hc, (hSQ.2.2.1 t1 t2 s2).2.1 q hq.2 c hc⟩
  have hA := h4hb_zAn_mono hW12o hW12c Set.inter_subset_left (hSQ.2.2.2.2.2.2.2.1 t1 s1 s2).1
  have hB := h4hb_zAn_mono hW12o hW12c Set.inter_subset_right (hSQ.2.2.2.2.2.2.2.1 t1 t2 s2).1
  have hAs := h4hb_zAdj_an hF1 hA; have hBs := h4hb_zAdj_an hF1 hB
  have hAA : f1ZEqOn W12 (f1ZProd 0 0 (f1ZAdjoint 0 (O.COp t1 s1 s2)) (O.COp t1 s1 s2)) f1ZOne :=
    h4hb_zEq_mono Set.inter_subset_left (hSQ.2.2.2.2.2.2.2.1 t1 s1 s2).2.2.1
  have hAA' : f1ZEqOn W12 (f1ZProd 0 0 (O.COp t1 s1 s2) (f1ZAdjoint 0 (O.COp t1 s1 s2))) f1ZOne :=
    h4hb_zEq_mono Set.inter_subset_left (hSQ.2.2.2.2.2.2.2.1 t1 s1 s2).2.2.2
  have hBB : f1ZEqOn W12 (f1ZProd 0 0 (f1ZAdjoint 0 (O.COp t1 t2 s2)) (O.COp t1 t2 s2)) f1ZOne :=
    h4hb_zEq_mono Set.inter_subset_right (hSQ.2.2.2.2.2.2.2.1 t1 t2 s2).2.2.1
  have hBB' : f1ZEqOn W12 (f1ZProd 0 0 (O.COp t1 t2 s2) (f1ZAdjoint 0 (O.COp t1 t2 s2))) f1ZOne :=
    h4hb_zEq_mono Set.inter_subset_right (hSQ.2.2.2.2.2.2.2.1 t1 t2 s2).2.2.2
  have hdAdj : f1ZEqOn W12 (f1ZAdjoint 0 d12) (f1ZProd 0 0 (O.COp t1 t2 s2) (f1ZAdjoint 0 (O.COp t1 s1 s2))) :=
    h4hb_zEq_trans (h4hb_zAdj_prod hF1 hA hBs)
      (h4hb_zProd_congr hW12o 0 0 (h4hb_zAdj_invol hF1 hB) (fun _ _ _ => rfl))
  have hdUnit : g5IsNormalizedUnitary W12 d12 := by
    refine ⟨h4hb_zProd_an hF1 hA hBs,
      ⟨(h4hb_zProd_an hF1 hA hBs).1, fun q hq => by
        have h1 : f1Principal 0 d12 q = f1Principal 0 (O.COp t1 s1 s2) q * f1Principal 0 (f1ZAdjoint 0 (O.COp t1 t2 s2)) q :=
          h4hb_zProd_principal 0 0 (O.COp t1 s1 s2) (f1ZAdjoint 0 (O.COp t1 t2 s2)) q
        change f1Principal 0 d12 q = 1
        rw [h1, h4hb_zAdj0_principal]
        have hp1 : f1Principal 0 (O.COp t1 s1 s2) q = 1 := (hSQ.2.2.2.2.2.2.2.1 t1 s1 s2).2.1.2 q hq.1
        have hp2 : O.COp t1 t2 s2 0 q.1 (-q.2) = 1 := by
          simpa [neg_smul, one_smul] using
            (hSQ.2.2.2.2.2.2.2.1 t1 t2 s2).2.1.2 (q.1, (-1 : ℂ) • q.2) ((hSQ.2.2.1 t1 t2 s2).2.1 q hq.2 (-1) (by norm_num))
        rw [hp1, hp2, mul_one]⟩,
      ?_, ?_⟩
    · exact h4hb_zEq_trans (h4hb_zProd_congr hW12o 0 0 hdAdj (fun _ _ _ => rfl))
        (h4hb_zEq_trans (h4hb_zProd_assoc hF1 hB hAs (h4hb_zProd_an hF1 hA hBs))
          (h4hb_zEq_trans (h4hb_zProd_congr hW12o 0 0 (fun _ _ _ => rfl)
            (h4hb_zEq_trans (h4hb_zEq_symm (h4hb_zProd_assoc hF1 hAs hA hBs))
              (h4hb_zEq_trans (h4hb_zProd_congr hW12o 0 0 hAA (fun _ _ _ => rfl))
                (h4hb_zProd_one_l hF1 hBs)))) hBB'))
    · refine h4hb_zEq_trans (h4hb_zProd_congr hW12o 0 0 (fun _ _ _ => rfl) hdAdj)
        (h4hb_zEq_trans (h4hb_zProd_assoc hF1 hA hBs (h4hb_zProd_an hF1 hB hAs))
          (h4hb_zEq_trans (h4hb_zProd_congr hW12o 0 0 (fun _ _ _ => rfl)
            (h4hb_zEq_trans (h4hb_zEq_symm (h4hb_zProd_assoc hF1 hBs hB hAs))
              (h4hb_zEq_trans (h4hb_zProd_congr hW12o 0 0 hBB (fun _ _ _ => rfl))
                (h4hb_zProd_one_l hF1 hAs)))) hAA'))
  refine ⟨hdUnit, ?_, ?_⟩
  · intro V_s V_m hVso hVsc hVsU hVmo hVmc hVmW hMap m P hP
    have hSympEq : ∀ q ∈ V_m,
        f1ContactSymplect (O.phiY t2 s2) (O.cY t2 s2) (f1ContactSymplect (O.phiY t1 t2) (O.cY t1 t2) q) =
        f1ContactSymplect (O.phiY t1 s2) (O.cY t1 s2) q := by
      intro q hq
      have hqO3 : q ∈ O.O3Op t1 t2 s2 := (hVmW hq).2
      have hq12 := (h4hb_oop hO t1 t2).1 ((hSQ.2.2.1 t1 t2 s2).2.2.1 hqO3)
      have hq23 := (h4hb_oop hO t2 s2).1 (hO.2.2.2.2.2.2.1 t1 t2 s2 hqO3)
      have hq0 : q.2 0 ≠ 0 := (h4hb_uop hO t1).1 ((hSQ.2.1 t1 t2).2.2 ((hSQ.2.2.1 t1 t2 s2).2.2.1 hqO3))
      have hC12 : O.cY t1 t2 (f1PhaseToContact q) ≠ 0 := h4hb_c_ne (h4hb_at hO) (h4hb_lb hO) hq12
      have hP2c := h4hb_symp_p2c (Φ := O.phiY t1 t2) hC12 hq0
      rw [hP2c] at hq23
      have hAt := h4hb_at hO
      have hTr := hAt.2.2.2.2.2.2.1 t1 t2 s2 (f1PhaseToContact q) hq12 hq23
      have hCTr := (h4hb_lb hO).2.2 t1 t2 s2 (f1PhaseToContact q) hq12 hq23
      rw [f1ContactSymplect, f1ContactSymplect, f1ContactSymplect]
      have hq1_c : (f1ContactSymplect (O.phiY t1 t2) (O.cY t1 t2) q).2 0 =
          (O.cY t1 t2 (f1PhaseToContact q))⁻¹ * q.2 0 := by simp [f1ContactSymplect, f1ContactToPhase]
      change f1ContactToPhase (O.phiY t2 s2 (f1PhaseToContact (f1ContactSymplect (O.phiY t1 t2) (O.cY t1 t2) q)))
          ((O.cY t2 s2 (f1PhaseToContact (f1ContactSymplect (O.phiY t1 t2) (O.cY t1 t2) q)))⁻¹ *
            (f1ContactSymplect (O.phiY t1 t2) (O.cY t1 t2) q).2 0) = _
      rw [hP2c, hq1_c, ← hTr.2, ← mul_assoc, ← mul_inv, hCTr]
    have hMap13 : Set.MapsTo (f1ContactSymplect (O.phiY t1 s2) (O.cY t1 s2)) V_m V_s :=
      fun q hq => hSympEq q hq ▸ hMap hq
    have hT1 := hO.2.2.1 t1 s1 s2 V_s V_m hVso hVsc hVsU hVmo hVmc (hVmW.trans Set.inter_subset_left) hMap13 m P hP
    have hT2 := hO.2.2.1 t1 t2 s2 V_s V_m hVso hVsc hVsU hVmo hVmc (hVmW.trans Set.inter_subset_right) hMap13 m P hP
    have hX : f1ZIsAnalytic m V_m (O.phiOp t1 s2 P) :=
      ((hO.2.1 t1 s2 V_s V_m hVso hVsc hVsU hVmo hVmc (hVmW.trans (Set.inter_subset_left.trans (hSQ.2.2.1 t1 s1 s2).2.2.2)) hMap13).2.2.2.2.1 m P hP).1
    have hVm_t2 : Set.MapsTo (f1ContactSymplect (O.phiY t1 t2) (O.cY t1 t2)) V_m
        (O.OOp t2 s2 ∩ f1ContactSymplect (O.phiY t2 s2) (O.cY t2 s2) ⁻¹' V_s) :=
      fun q hq => ⟨hO.2.2.2.2.2.2.1 t1 t2 s2 (hVmW hq).2, hMap hq⟩
    have hU2_o : IsOpen (O.OOp t2 s2 ∩ f1ContactSymplect (O.phiY t2 s2) (O.cY t2 s2) ⁻¹' V_s) :=
      (h4hb_symp_contOn hO t2 s2).isOpen_inter_preimage (hSQ.2.1 t2 s2).1 hVso
    have hU2_c : f1IsConic (O.OOp t2 s2 ∩ f1ContactSymplect (O.phiY t2 s2) (O.cY t2 s2) ⁻¹' V_s) :=
      fun q hq c hc => ⟨(hSQ.2.1 t2 s2).2.1 q hq.1 c hc,
        by show f1ContactSymplect _ _ (q.1, c • q.2) ∈ V_s; rw [h4hb_symp_smul _ _ hc]; exact hVsc _ hq.2 c hc⟩
    have hY2 : f1ZIsAnalytic m (O.OOp t2 s2 ∩ f1ContactSymplect (O.phiY t2 s2) (O.cY t2 s2) ⁻¹' V_s) (O.phiOp t2 s2 P) :=
      ((hO.2.1 t2 s2 V_s _ hVso hVsc hVsU hU2_o hU2_c Set.inter_subset_left (fun _ hq => hq.2)).2.2.2.2.1 m P hP).1
    have hY : f1ZIsAnalytic m V_m (O.phiOp t1 t2 (O.phiOp t2 s2 P)) :=
      ((hO.2.1 t1 t2 _ V_m hU2_o hU2_c (Set.inter_subset_left.trans (hSQ.2.1 t2 s2).2.2)
        hVmo hVmc (hVmW.trans (Set.inter_subset_right.trans (hSQ.2.2.1 t1 t2 s2).2.2.1)) hVm_t2).2.2.2.2.1 m _ hY2).1
    have hAm := h4hb_zAn_mono hVmo hVmc hVmW hA
    have hBm := h4hb_zAn_mono hVmo hVmc hVmW hB
    have hAsm := h4hb_zAn_mono hVmo hVmc hVmW hAs
    have hBsm := h4hb_zAn_mono hVmo hVmc hVmW hBs
    have hMid : f1ZEqOn V_m (f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (O.COp t1 t2 s2)) (O.phiOp t1 t2 (O.phiOp t2 s2 P)))
        (O.COp t1 t2 s2)) (O.phiOp t1 s2 P) := by
      have hBX : f1ZIsAnalytic m V_m (f1ZProd 0 m (O.COp t1 t2 s2) (O.phiOp t1 s2 P)) := by
        simpa only [zero_add] using h4hb_zProd_an hF1 hBm hX
      have hBsBX : f1ZIsAnalytic m V_m (f1ZProd 0 m (f1ZAdjoint 0 (O.COp t1 t2 s2)) (f1ZProd 0 m (O.COp t1 t2 s2) (O.phiOp t1 s2 P))) := by
        simpa only [zero_add] using h4hb_zProd_an hF1 hBsm hBX
      have h1 := h4hb_zProd_congr hVmo m 0
        (h4hb_zProd_congr hVmo 0 m (P1 := f1ZAdjoint 0 (O.COp t1 t2 s2)) (fun _ _ _ => rfl) hT2)
        (Q1 := O.COp t1 t2 s2) (fun _ _ _ => rfl)
      have h2 := h4hb_zProd_congr hVmo m 0 (by simpa only [zero_add, add_zero] using h4hb_zEq_symm (h4hb_zProd_assoc hF1 hBsm hBX hBsm)) (Q1 := O.COp t1 t2 s2) (fun _ _ _ => rfl)
      have h3 : f1ZEqOn V_m (f1ZProd m 0 (f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (O.COp t1 t2 s2)) (f1ZProd 0 m (O.COp t1 t2 s2) (O.phiOp t1 s2 P))) (f1ZAdjoint 0 (O.COp t1 t2 s2))) (O.COp t1 t2 s2))
          (f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (O.COp t1 t2 s2)) (f1ZProd 0 m (O.COp t1 t2 s2) (O.phiOp t1 s2 P))) (f1ZProd 0 0 (f1ZAdjoint 0 (O.COp t1 t2 s2)) (O.COp t1 t2 s2))) := by
        simpa only [zero_add, add_zero] using h4hb_zProd_assoc hF1 hBsBX hBsm hBm
      have h4 := h4hb_zProd_congr hVmo m 0 (h4hb_zEq_trans (by simpa only [zero_add] using h4hb_zEq_symm (h4hb_zProd_assoc hF1 hBsm hBm hX))
        (h4hb_zEq_trans (h4hb_zProd_congr hVmo 0 m (h4hb_zEq_mono hVmW hBB) (Q1 := O.phiOp t1 s2 P) (fun _ _ _ => rfl))
          (h4hb_zProd_one_l hF1 hX))) (h4hb_zEq_mono hVmW hBB)
      exact h4hb_zEq_trans h1 (h4hb_zEq_trans h2 (h4hb_zEq_trans h3 (h4hb_zEq_trans h4 (h4hb_zProd_one_r hF1 hX))))
    have hStep := h4hb_zEq_trans hT1
      (h4hb_zProd_congr hVmo m 0 (h4hb_zProd_congr hVmo 0 m (P1 := O.COp t1 s1 s2) (fun _ _ _ => rfl) (h4hb_zEq_symm hMid)) (Q1 := f1ZAdjoint 0 (O.COp t1 s1 s2)) (fun _ _ _ => rfl))
    have hBsY : f1ZIsAnalytic m V_m (f1ZProd 0 m (f1ZAdjoint 0 (O.COp t1 t2 s2)) (O.phiOp t1 t2 (O.phiOp t2 s2 P))) := by
      simpa only [zero_add] using h4hb_zProd_an hF1 hBsm hY
    have hd12Y : f1ZIsAnalytic m V_m (f1ZProd 0 m d12 (O.phiOp t1 t2 (O.phiOp t2 s2 P))) := by
      simpa only [zero_add] using h4hb_zProd_an hF1 (h4hb_zProd_an hF1 hAm hBsm) hY
    have hL : f1ZEqOn V_m (f1ZProd 0 m (O.COp t1 s1 s2)
        (f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (O.COp t1 t2 s2)) (O.phiOp t1 t2 (O.phiOp t2 s2 P))) (O.COp t1 t2 s2)))
        (f1ZProd m 0 (f1ZProd 0 m d12 (O.phiOp t1 t2 (O.phiOp t2 s2 P))) (O.COp t1 t2 s2)) :=
      h4hb_zEq_trans (by simpa only [zero_add, add_zero] using h4hb_zEq_symm (h4hb_zProd_assoc hF1 hAm hBsY hBm))
        (h4hb_zProd_congr hVmo m 0 (by simpa only [zero_add] using h4hb_zEq_symm (h4hb_zProd_assoc hF1 hAm hBsm hY)) (Q1 := O.COp t1 t2 s2) (fun _ _ _ => rfl))
    refine h4hb_zEq_trans hStep (h4hb_zEq_trans (h4hb_zProd_congr hVmo m 0 hL (Q1 := f1ZAdjoint 0 (O.COp t1 s1 s2)) (fun _ _ _ => rfl)) ?_)
    have hR : f1ZEqOn V_m (f1ZProd m 0 (f1ZProd m 0 (f1ZProd 0 m d12 (O.phiOp t1 t2 (O.phiOp t2 s2 P))) (O.COp t1 t2 s2)) (f1ZAdjoint 0 (O.COp t1 s1 s2)))
        (f1ZProd m 0 (f1ZProd 0 m d12 (O.phiOp t1 t2 (O.phiOp t2 s2 P))) (f1ZProd 0 0 (O.COp t1 t2 s2) (f1ZAdjoint 0 (O.COp t1 s1 s2)))) := by
      simpa only [add_zero] using h4hb_zProd_assoc hF1 hd12Y hBm hAsm
    exact h4hb_zEq_trans hR (h4hb_zProd_congr hVmo m 0 (fun _ _ _ => rfl) (h4hb_zEq_symm (h4hb_zEq_mono hVmW hdAdj)))
  · -- Triple associator descent on W123 from Q1, Q2, Q3
    have hW123o : IsOpen W123 := ((hSQ.2.2.2.1 t1 s1 s2 s3).1.inter (hSQ.2.2.2.1 t1 t2 s2 s3).1).inter (hSQ.2.2.2.1 t1 t2 t3 s3).1
    have hW123c : f1IsConic W123 := fun q hq c hc =>
      ⟨⟨(hSQ.2.2.2.1 t1 s1 s2 s3).2.1 q hq.1.1 c hc, (hSQ.2.2.2.1 t1 t2 s2 s3).2.1 q hq.1.2 c hc⟩,
       (hSQ.2.2.2.1 t1 t2 t3 s3).2.1 q hq.2 c hc⟩
    have hSub1 : W123 ⊆ O.O4Op t1 s1 s2 s3 := Set.inter_subset_left.trans Set.inter_subset_left
    have hSub2 : W123 ⊆ O.O4Op t1 t2 s2 s3 := Set.inter_subset_left.trans Set.inter_subset_right
    have hSub3 : W123 ⊆ O.O4Op t1 t2 t3 s3 := Set.inter_subset_right
    have hQ1 := h4hb_zEq_mono hSub1 (hSQ.2.2.2.2.2.2.2.2.2 t1 s1 s2 s3)
    have hQ2 := h4hb_zEq_mono hSub2 (hSQ.2.2.2.2.2.2.2.2.2 t1 t2 s2 s3)
    have hQ3 := h4hb_zEq_mono hSub3 (hSQ.2.2.2.2.2.2.2.2.2 t1 t2 t3 s3)
    have hV2o : IsOpen (O.O3Op t2 s2 s3 ∩ O.O3Op t2 t3 s3) :=
      (hSQ.2.2.1 t2 s2 s3).1.inter (hSQ.2.2.1 t2 t3 s3).1
    have hV2c : f1IsConic (O.O3Op t2 s2 s3 ∩ O.O3Op t2 t3 s3) := fun q hq c hc =>
      ⟨(hSQ.2.2.1 t2 s2 s3).2.1 q hq.1 c hc, (hSQ.2.2.1 t2 t3 s3).2.1 q hq.2 c hc⟩
    have hMap12 : Set.MapsTo (f1ContactSymplect (O.phiY t1 t2) (O.cY t1 t2)) W123 (O.O3Op t2 s2 s3 ∩ O.O3Op t2 t3 s3) :=
      fun q hq => ⟨hO.2.2.2.2.2.2.2.1 t1 t2 s2 s3 (hSub2 hq), hO.2.2.2.2.2.2.2.1 t1 t2 t3 s3 (hSub3 hq)⟩
    have hPhi12 := hO.2.1 t1 t2 (O.O3Op t2 s2 s3 ∩ O.O3Op t2 t3 s3) W123 hV2o hV2c
      (Set.inter_subset_left.trans ((hSQ.2.2.1 t2 s2 s3).2.2.1.trans (hSQ.2.1 t2 s2).2.2))
      hW123o hW123c (hSub2.trans ((hSQ.2.2.2.1 t1 t2 s2 s3).2.2.1.trans (hSQ.2.2.1 t1 t2 s2).2.2.1)) hMap12
    have hPhi1s := hO.2.1 t1 s1 (O.O3Op s1 s2 s3) W123 (hSQ.2.2.1 s1 s2 s3).1 (hSQ.2.2.1 s1 s2 s3).2.1
      ((hSQ.2.2.1 s1 s2 s3).2.2.1.trans (hSQ.2.1 s1 s2).2.2)
      hW123o hW123c (hSub1.trans ((hSQ.2.2.2.1 t1 s1 s2 s3).2.2.1.trans (hSQ.2.2.1 t1 s1 s2).2.2.1))
      (fun q hq => hO.2.2.2.2.2.2.2.1 t1 s1 s2 s3 (hSub1 hq))
    have hC112 := h4hb_zAn_mono hW123o hW123c (hSub1.trans (hSQ.2.2.2.1 t1 s1 s2 s3).2.2.1) (hSQ.2.2.2.2.2.2.2.1 t1 s1 s2).1
    have hC123s := h4hb_zAn_mono hW123o hW123c (hSub1.trans (hSQ.2.2.2.1 t1 s1 s2 s3).2.2.2.1) (hSQ.2.2.2.2.2.2.2.1 t1 s2 s3).1
    have hC113 := h4hb_zAn_mono hW123o hW123c (hSub1.trans (hSQ.2.2.2.1 t1 s1 s2 s3).2.2.2.2) (hSQ.2.2.2.2.2.2.2.1 t1 s1 s3).1
    have hC1t2 := h4hb_zAn_mono hW123o hW123c (hSub2.trans (hSQ.2.2.2.1 t1 t2 s2 s3).2.2.1) (hSQ.2.2.2.2.2.2.2.1 t1 t2 s2).1
    have hC1t2s := h4hb_zAdj_an hF1 hC1t2
    have hC1t3 := h4hb_zAn_mono hW123o hW123c (hSub2.trans (hSQ.2.2.2.1 t1 t2 s2 s3).2.2.2.2) (hSQ.2.2.2.2.2.2.2.1 t1 t2 s3).1
    have hCttt := h4hb_zAn_mono hW123o hW123c (hSub3.trans (hSQ.2.2.2.1 t1 t2 t3 s3).2.2.1) (hSQ.2.2.2.2.2.2.2.1 t1 t2 t3).1
    have hC133 := h4hb_zAn_mono hW123o hW123c (hSub3.trans (hSQ.2.2.2.1 t1 t2 t3 s3).2.2.2.1) (hSQ.2.2.2.2.2.2.2.1 t1 t3 s3).1
    have hC133s := h4hb_zAdj_an hF1 hC133
    have hP223 := h4hb_zAn_mono hV2o hV2c Set.inter_subset_left (hSQ.2.2.2.2.2.2.2.1 t2 s2 s3).1
    have hP233 := h4hb_zAn_mono hV2o hV2c Set.inter_subset_right (hSQ.2.2.2.2.2.2.2.1 t2 t3 s3).1
    have hP233s := h4hb_zAdj_an hF1 hP233
    have hF223 := (hPhi12.2.2.2.2.1 0 _ hP223).1
    have hF233 := (hPhi12.2.2.2.2.1 0 _ hP233).1
    have hF233s := (hPhi12.2.2.2.2.1 0 _ hP233s).1
    have hFsss := (hPhi1s.2.2.2.2.1 0 _ (hSQ.2.2.2.2.2.2.2.1 s1 s2 s3).1).1
    have hFd23 : f1ZEqOn W123 (O.phiOp t1 t2 d23) (f1ZProd 0 0 (O.phiOp t1 t2 (O.COp t2 s2 s3)) (O.phiOp t1 t2 (f1ZAdjoint 0 (O.COp t2 t3 s3)))) :=
      hPhi12.2.2.2.2.2.1 0 0 _ _ hP223 hP233s
    have hF233_u : f1ZEqOn W123 (f1ZProd 0 0 (O.phiOp t1 t2 (f1ZAdjoint 0 (O.COp t2 t3 s3))) (O.phiOp t1 t2 (O.COp t2 t3 s3))) f1ZOne := by
      have hU233 : f1ZEqOn (O.O3Op t2 s2 s3 ∩ O.O3Op t2 t3 s3)
          (f1ZProd 0 0 (f1ZAdjoint 0 (O.COp t2 t3 s3)) (O.COp t2 t3 s3)) f1ZOne :=
        h4hb_zEq_mono Set.inter_subset_right (hSQ.2.2.2.2.2.2.2.1 t2 t3 s3).2.2.1
      exact h4hb_zEq_trans (h4hb_zEq_symm (hPhi12.2.2.2.2.2.1 0 0 _ _ hP233s hP233))
        (h4hb_zEq_trans (hPhi12.1 _ _ hU233)
          hPhi12.2.1)
    have hS2 : f1ZEqOn W123 (O.COp t1 s2 s3)
        (f1ZProd 0 0 (f1ZAdjoint 0 (O.COp t1 t2 s2)) (f1ZProd 0 0 (O.phiOp t1 t2 (O.COp t2 s2 s3)) (O.COp t1 t2 s3))) := by
      have hU := h4hb_zEq_mono (hSub2.trans (hSQ.2.2.2.1 t1 t2 s2 s3).2.2.1) (hSQ.2.2.2.2.2.2.2.1 t1 t2 s2).2.2.1
      exact h4hb_zEq_trans (h4hb_zEq_symm (h4hb_zProd_one_l hF1 hC123s))
        (h4hb_zEq_trans (h4hb_zProd_congr hW123o 0 0 (h4hb_zEq_symm hU) (fun _ _ _ => rfl))
          (h4hb_zEq_trans (h4hb_zProd_assoc hF1 hC1t2s hC1t2 hC123s)
            (h4hb_zProd_congr hW123o 0 0 (fun _ _ _ => rfl) hQ2)))
    have hS3 : f1ZEqOn W123 (O.COp t1 t2 s3)
        (f1ZProd 0 0 (O.phiOp t1 t2 (f1ZAdjoint 0 (O.COp t2 t3 s3))) (f1ZProd 0 0 (O.COp t1 t2 t3) (O.COp t1 t3 s3))) :=
      h4hb_zEq_trans (h4hb_zEq_symm (h4hb_zProd_one_l hF1 hC1t3))
        (h4hb_zEq_trans (h4hb_zProd_congr hW123o 0 0 (h4hb_zEq_symm hF233_u) (fun _ _ _ => rfl))
          (h4hb_zEq_trans (h4hb_zProd_assoc hF1 hF233s hF233 hC1t3)
            (h4hb_zProd_congr hW123o 0 0 (fun _ _ _ => rfl) (h4hb_zEq_symm hQ3))))
    have hU133 : f1ZEqOn W123 (f1ZProd 0 0 (O.COp t1 t3 s3) (f1ZAdjoint 0 (O.COp t1 t3 s3))) f1ZOne :=
      h4hb_zEq_mono (hSub3.trans (hSQ.2.2.2.1 t1 t2 t3 s3).2.2.2.1) (hSQ.2.2.2.2.2.2.2.1 t1 t3 s3).2.2.2
    -- Prove RHS = LHS on W123 by clean associativity chain
    refine h4hb_zEq_symm ?_
    have hE1 : f1ZEqOn W123 (f1ZProd 0 0 (O.phiOp t1 s1 (O.COp s1 s2 s3)) d13)
        (f1ZProd 0 0 (f1ZProd 0 0 (O.COp t1 s1 s2) (O.COp t1 s2 s3)) (f1ZAdjoint 0 (O.COp t1 t3 s3))) :=
      h4hb_zEq_trans (h4hb_zEq_symm (h4hb_zProd_assoc hF1 hFsss hC113 hC133s))
        (h4hb_zProd_congr hW123o 0 0 (h4hb_zEq_symm hQ1) (fun _ _ _ => rfl))
    have hE2 : f1ZEqOn W123 (f1ZProd 0 0 (O.COp t1 s1 s2) (O.COp t1 s2 s3))
        (f1ZProd 0 0 (f1ZProd 0 0 d12 (O.phiOp t1 t2 (O.COp t2 s2 s3))) (O.COp t1 t2 s3)) :=
      h4hb_zEq_trans (h4hb_zProd_congr hW123o 0 0 (fun _ _ _ => rfl) hS2)
        (h4hb_zEq_trans (h4hb_zEq_symm (h4hb_zProd_assoc hF1 hC112 hC1t2s (h4hb_zProd_an hF1 hF223 hC1t3)))
          (h4hb_zEq_symm (h4hb_zProd_assoc hF1 (h4hb_zProd_an hF1 hC112 hC1t2s) hF223 hC1t3)))
    have hE3 : f1ZEqOn W123 (f1ZProd 0 0 (O.COp t1 t2 s3) (f1ZAdjoint 0 (O.COp t1 t3 s3)))
        (f1ZProd 0 0 (O.phiOp t1 t2 (f1ZAdjoint 0 (O.COp t2 t3 s3))) (O.COp t1 t2 t3)) :=
      h4hb_zEq_trans (h4hb_zProd_congr hW123o 0 0 hS3 (fun _ _ _ => rfl))
        (h4hb_zEq_trans (h4hb_zProd_assoc hF1 hF233s (h4hb_zProd_an hF1 hCttt hC133) hC133s)
          (h4hb_zProd_congr hW123o 0 0 (fun _ _ _ => rfl)
            (h4hb_zEq_trans (h4hb_zProd_assoc hF1 hCttt hC133 hC133s)
              (h4hb_zEq_trans (h4hb_zProd_congr hW123o 0 0 (fun _ _ _ => rfl) hU133)
                (h4hb_zProd_one_r hF1 hCttt)))))
    have hd12a := h4hb_zProd_an hF1 hC112 hC1t2s
    refine h4hb_zEq_trans hE1 (h4hb_zEq_trans (h4hb_zProd_congr hW123o 0 0 hE2 (fun _ _ _ => rfl)) ?_)
    refine h4hb_zEq_trans (h4hb_zProd_assoc hF1 (h4hb_zProd_an hF1 hd12a hF223) hC1t3 hC133s) ?_
    refine h4hb_zEq_trans (h4hb_zProd_congr hW123o 0 0 (fun _ _ _ => rfl) hE3) ?_
    refine h4hb_zEq_trans (h4hb_zEq_symm (h4hb_zProd_assoc hF1 (h4hb_zProd_an hF1 hd12a hF223) hF233s hCttt)) ?_
    refine h4hb_zProd_congr hW123o 0 0 ?_ (fun _ _ _ => rfl)
    exact h4hb_zEq_trans (h4hb_zProd_assoc hF1 hd12a hF223 hF233s)
      (h4hb_zProd_congr hW123o 0 0 (fun _ _ _ => rfl) (h4hb_zEq_symm hFd23))

private lemma h4hb_opModOv_scale {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hM : OpIsLocallyStandardModuleAtV2 O x)
    {i j : ι} {pt : (ℂ × ℂ) × ℂ} (hp : pt ∈ opModDomOv O x i j) {c : ℂ} (hc : c ≠ 0) :
    (pt.1, c * pt.2) ∈ opModDomOv O x i j :=
  ⟨((hM.1 i).2 pt hp.1).2 c hc, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
   by have h1 := (hO.1.2.1 i j).2.1 _ hp.2.2.2.2.2.1 c hc; rw [← h4hb_c2p_smul] at h1; exact h1,
   ((hM.1 j).2 _ hp.2.2.2.2.2.2).2 c hc⟩

private lemma h4hb_opModOv_symm {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hSky : h4HasLocalSkyModuleDataV1 O x)
    {i j : ι} {pt : (ℂ × ℂ) × ℂ} (hp : pt ∈ opModDomOv O x i j) :
    (p1p1Coord (O.modPatch i) (O.modPatch j) pt.1, pt.2) ∈ opModDomOv O x j i := by
  have hData := hSky.choose_spec.2.2.2 x (mem_of_mem_nhds hSky.choose_spec.1)
  have hMod := hData.2.2; have hPh := hData.2.1; have hSkyAt := hData.1; have hAt := h4hb_at hO
  have hInv := h4hb_p1p1Coord_inv hp.2.1 hp.2.2.1
  have hSame := h4hb_p1p1Same_coord hp.2.1 hp.2.2.1
  have hQsame := hSkyAt.1 _ _ pt.1 _ _ _ hSame
  have hIn_j : AtlasInChart O.OY (O.Q x (O.modPatch j).1 (O.modPatch j).2 (p1p1Coord (O.modPatch i) (O.modPatch j) pt.1)) j :=
    ((hMod.2.1 j _ pt.2).mp hp.2.2.2.2.2.2).2
  have hIn_i : AtlasInChart O.OY (O.Q x (O.modPatch j).1 (O.modPatch j).2 (p1p1Coord (O.modPatch i) (O.modPatch j) pt.1)) i :=
    (h4hb_same_trans hAt (h4hb_same_symm hAt hQsame) (h4hb_in_same_coord hp.2.2.2.1)).1
  have ht0 : pt.2 ≠ 0 := ((hMod.1 i).2 pt hp.1).1
  refine ⟨hp.2.2.2.2.2.2, ?_, ?_, hIn_j, hIn_i,
    (hPh _ _ _ pt.2 ht0).2.1 j i hIn_j hIn_i, by simpa [hInv] using hp.1⟩
  · intro hne; have h := hp.2.1 hne.symm; simp [p1p1Coord, p1FactorCoord, hne.symm, h]
  · intro hne; have h := hp.2.2.1 hne.symm; simp [p1p1Coord, p1FactorCoord, hne.symm, h]

private lemma h4hb_opModOv_refl {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hSky : h4HasLocalSkyModuleDataV1 O x) {i : ι} {pt : (ℂ × ℂ) × ℂ} (hp : pt ∈ O.modDom x i) :
    pt ∈ opModDomOv O x i i := by
  have hData := hSky.choose_spec.2.2.2 x (mem_of_mem_nhds hSky.choose_spec.1)
  have hMod := hData.2.2; have hPh := hData.2.1
  have hIn := ((hMod.2.1 i pt.1 pt.2).mp hp).2
  have ht0 := ((hMod.2.1 i pt.1 pt.2).mp hp).1
  exact ⟨hp, fun h => (h rfl).elim, fun h => (h rfl).elim, hIn, hIn,
    (hPh _ _ pt.1 pt.2 ht0).2.1 i i hIn hIn, by simpa [p1p1Coord, p1FactorCoord] using hp⟩

private lemma h4hb_opModOv_of_same {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hSky : h4HasLocalSkyModuleDataV1 O x)
    {i j : ι} {p1 p2 : (ℂ × ℂ) × ℂ}
    (h1 : p1 ∈ O.modDom x i) (h2 : p2 ∈ O.modDom x j)
    (hSame : P1P1Same (O.modPatch i).1 (O.modPatch i).2 p1.1 (O.modPatch j).1 (O.modPatch j).2 p2.1)
    (ht : p1.2 = p2.2) : p1 ∈ opModDomOv O x i j := by
  have hData := hSky.choose_spec.2.2.2 x (mem_of_mem_nhds hSky.choose_spec.1)
  have hMod := hData.2.2; have hPh := hData.2.1; have hSkyAt := hData.1; have hAt := h4hb_at hO
  have hEq := h4hb_p1p1Same_eq_coord hSame
  have hIn_i := ((hMod.2.1 i p1.1 p1.2).mp h1).2
  have ht0 := ((hMod.2.1 i p1.1 p1.2).mp h1).1
  have hIn_j2 := ((hMod.2.1 j p2.1 p2.2).mp h2).2
  have hIn_j : AtlasInChart O.OY (O.Q x (O.modPatch i).1 (O.modPatch i).2 p1.1) j :=
    (h4hb_same_trans hAt (hSkyAt.1 _ _ p1.1 _ _ p2.1 hSame) (h4hb_in_same_coord hIn_j2)).1
  exact ⟨h1, hEq.1, hEq.2.1, hIn_i, hIn_j, (hPh _ _ p1.1 p1.2 ht0).2.1 i j hIn_i hIn_j,
    by rw [← hEq.2.2, ht]; exact h2⟩

private lemma h4hb_opMod3_mk {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hSky : h4HasLocalSkyModuleDataV1 O x) {i j k : ι} {pt : (ℂ × ℂ) × ℂ}
    (h12 : pt ∈ opModDomOv O x i j) (h13 : pt ∈ opModDomOv O x i k)
    (h23 : (p1p1Coord (O.modPatch i) (O.modPatch j) pt.1, pt.2) ∈ opModDomOv O x j k) :
    pt ∈ opModDom3 O x i j k := by
  have hData := hSky.choose_spec.2.2.2 x (mem_of_mem_nhds hSky.choose_spec.1)
  have hMod := hData.2.2; have hPh := hData.2.1
  have ht0 := ((hMod.1 i).2 pt h12.1).1
  exact ⟨⟨h12, h13⟩, h13.2.1, h13.2.2.1, h23.2.1, h23.2.2.1, h13.2.2.2.2.1,
    (hPh _ _ pt.1 pt.2 ht0).2.2.1 i j k h12.2.2.2.1 h12.2.2.2.2.1 h13.2.2.2.2.1, h23⟩

private lemma h4hb_opModOv_isOpen {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hSky : h4HasLocalSkyModuleDataV1 O x) (i j : ι) :
    IsOpen (opModDomOv O x i j) := by
  have hData := hSky.choose_spec.2.2.2 x (mem_of_mem_nhds hSky.choose_spec.1)
  have hMod := hData.2.2
  refine isOpen_iff_mem_nhds.mpr fun pt hpt => ?_
  have hEv := h4hb_opModOv_shrink hO hSky hpt.2.2.2.1 hpt.2.2.2.2.1 hpt.2.1 hpt.2.2.1
  have ht0 : pt.2 ≠ 0 := ((hMod.2.1 i pt.1 pt.2).mp hpt.1).1
  filter_upwards [(continuous_fst.continuousAt.eventually hEv),
    (isOpen_ne.preimage continuous_snd).mem_nhds ht0] with p hp ht
  simpa [mul_one] using h4hb_opModOv_scale hO hMod hp ht

private lemma h4hb_tauMod_d_descent {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hO : IsIndependentOperatorObjectV2 Lam O) (hSky : h4HasLocalSkyModuleDataV1 O x)
    (t1 t2 s1 s2 : ι) {W_s2 W_t1 : Set ((ℂ × ℂ) × ℂ)} {U_t1 : Set F1PhasePt}
    (hWs2o : IsOpen W_s2) (hWs2c : ∀ pt ∈ W_s2, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_s2)
    (hWt1o : IsOpen W_t1) (hWt1c : ∀ pt ∈ W_t1, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_t1)
    (hL : OpModDomLiftsInto O x t1 U_t1 W_t1)
    (hUsub : U_t1 ⊆ O.O3Op t1 s1 s2 ∩ O.O3Op t1 t2 s2)
    (hWsub3a : W_t1 ⊆ opModDom3 O x t1 s1 s2) (hWsub3b : W_t1 ⊆ opModDom3 O x t1 t2 s2)
    (hWs2Sub : W_s2 ⊆ opModDomOv O x s2 s1 ∩ opModDomOv O x s2 t2 ∩ opModDomOv O x s2 t1)
    (hMap : ∀ pt ∈ W_t1, (p1p1Coord (O.modPatch t1) (O.modPatch s2) pt.1, pt.2) ∈ W_s2)
    {d : ℤ} {v : OpModSec} (hv : opModIsAnalytic d W_s2 v) :
    let d12 := f1ZProd 0 0 (O.COp t1 s1 s2) (f1ZAdjoint 0 (O.COp t1 t2 s2))
    opModEqOn W_t1 (O.tauMod x t1 s1 (O.tauMod x s1 s2 v))
      (O.modAct x t1 d12 (O.tauMod x t1 t2 (O.tauMod x t2 s2 v))) := by
  intro d12
  have hMod : OpIsLocallyStandardModuleAtV2 O x := (hSky.choose_spec.2.2.2 x (mem_of_mem_nhds hSky.choose_spec.1)).2.2
  have h1 := hMod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t1 s1 s2 W_s2 W_t1 ⟨hWs2o, hWs2c⟩
    (fun pt h => ⟨(hWs2Sub h).1.1, (hWs2Sub h).2⟩) ⟨hWt1o, hWt1c⟩ hWsub3a hMap d v hv
  have h2 := hMod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t1 t2 s2 W_s2 W_t1 ⟨hWs2o, hWs2c⟩
    (fun pt h => ⟨(hWs2Sub h).1.2, (hWs2Sub h).2⟩) ⟨hWt1o, hWt1c⟩ hWsub3b hMap d v hv
  have hSQ := hO.1
  have hA := h4hb_zAn_mono hL.1 hL.2.1 (hUsub.trans Set.inter_subset_left) (hSQ.2.2.2.2.2.2.2.1 t1 s1 s2).1
  have hB := h4hb_zAn_mono hL.1 hL.2.1 (hUsub.trans Set.inter_subset_right) (hSQ.2.2.2.2.2.2.2.1 t1 t2 s2).1
  have hBs := h4hb_zAdj_an hF1 hB
  have hTau1s_an : opModIsAnalytic d W_t1 (O.tauMod x t1 s2 v) :=
    (hMod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t1 s2 W_s2 W_t1
      ⟨hWs2o, hWs2c, hWs2Sub.trans Set.inter_subset_right, hWt1o, hWt1c,
       fun pt h => (hWsub3a h).1.2, hMap⟩).2.2.2 d v hv
  have hOv_t2s2 : OpModOvPair O x t2 s2 W_s2
      ((fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch t2) (O.modPatch t1) pt.1, pt.2)) ⁻¹' W_t1 ∩
        opModDomOv O x t2 s2 ∩ opModDomOv O x t2 t1) := by
    have hCon : ContinuousOn (fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch t2) (O.modPatch t1) pt.1, pt.2))
        (opModDomOv O x t2 t1) :=
      ContinuousOn.prodMk (fun pt hpt => ((h4hb_p1p1Coord_contAt hpt.2.1 hpt.2.2.1).comp continuousAt_fst).continuousWithinAt)
        continuous_snd.continuousOn
    have hOp1 : IsOpen (opModDomOv O x t2 t1) := h4hb_opModOv_isOpen hO hSky t2 t1
    have hOp2 : IsOpen (opModDomOv O x t2 s2) := h4hb_opModOv_isOpen hO hSky t2 s2
    have hOset : IsOpen ((fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch t2) (O.modPatch t1) pt.1, pt.2)) ⁻¹' W_t1 ∩
        opModDomOv O x t2 s2 ∩ opModDomOv O x t2 t1) := by
      have hEqS : ((fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch t2) (O.modPatch t1) pt.1, pt.2)) ⁻¹' W_t1 ∩
          opModDomOv O x t2 s2 ∩ opModDomOv O x t2 t1) =
          (opModDomOv O x t2 t1 ∩ ((fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch t2) (O.modPatch t1) pt.1, pt.2)) ⁻¹' W_t1)) ∩
          opModDomOv O x t2 s2 := by
        ext p; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h3, h1⟩, h2⟩, fun ⟨⟨h3, h1⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      rw [hEqS]; exact (hCon.isOpen_inter_preimage hOp1 hWt1o).inter hOp2
    refine ⟨hWs2o, hWs2c, hWs2Sub.trans (Set.inter_subset_left.trans Set.inter_subset_right), hOset,
      fun pt hpt => ⟨((hMod.1 t2).2 pt hpt.1.2.1).1, fun c hc =>
        ⟨⟨(hWt1c _ hpt.1.1).2 c hc, h4hb_opModOv_scale hO hMod hpt.1.2 hc⟩,
          h4hb_opModOv_scale hO hMod hpt.2 hc⟩⟩,
      fun pt hpt => hpt.1.2, fun pt hpt => ?_⟩
    have h12 := hMap (p1p1Coord (O.modPatch t2) (O.modPatch t1) pt.1, pt.2) hpt.1.1
    have hEq : p1p1Coord (O.modPatch t1) (O.modPatch s2) (p1p1Coord (O.modPatch t2) (O.modPatch t1) pt.1) =
        p1p1Coord (O.modPatch t2) (O.modPatch s2) pt.1 := by
      have hS1 := h4hb_p1p1Same_coord hpt.2.2.1 hpt.2.2.2.1
      have hS2 := h4hb_p1p1Same_coord (hWsub3b hpt.1.1).1.2.2.1 (hWsub3b hpt.1.1).1.2.2.2.1
      have hS3 := h4hb_p1p1Same_coord hpt.1.2.2.1 hpt.1.2.2.2.1
      have hS := p1p1Same_trans (p1p1Same_symm hS3) (p1p1Same_trans hS1 hS2)
      have hP := (h4hb_p1p1Same_eq_coord hS).2.2
      simpa [p1p1Coord, p1FactorCoord] using hP
    simpa [hEq] using h12
  have hTau2_an : opModIsAnalytic d W_t1 (O.tauMod x t1 t2 (O.tauMod x t2 s2 v)) := by
    have hMid := (hMod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t2 s2 _ _ hOv_t2s2).2.2.2 d v hv
    refine (hMod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t1 t2 _ W_t1
      ⟨hOv_t2s2.2.2.2.1, hOv_t2s2.2.2.2.2.1, fun pt hpt => hpt.2,
       hWt1o, hWt1c, fun pt hpt => (hWsub3b hpt).1.1, fun pt hpt => ?_⟩).2.2.2 d _ hMid
    have hInv := h4hb_p1p1Coord_inv (hWsub3b hpt).1.1.2.1 (hWsub3b hpt).1.1.2.2.1
    exact ⟨⟨by simpa [hInv] using hpt, (hWsub3b hpt).2.2.2.2.2.2.2⟩,
      h4hb_opModOv_symm hO hSky (hWsub3b hpt).1.1⟩
  have hBact : opModIsAnalytic d W_t1 (O.modAct x t1 (O.COp t1 t2 s2) (O.tauMod x t1 s2 v)) := by
    simpa only [zero_add] using hMod.2.2.2.2.2.1 t1 U_t1 W_t1 0 d _ _ hL hB hTau1s_an
  have hStep1 : opModEqOn W_t1 (O.modAct x t1 (f1ZAdjoint 0 (O.COp t1 t2 s2)) (O.tauMod x t1 t2 (O.tauMod x t2 s2 v)))
      (O.tauMod x t1 s2 v) := by
    have hC1 := hMod.2.2.2.2.1 t1 U_t1 W_t1 0 d _ _ _ _ hL hBs hBs hTau2_an hBact (fun _ _ _ => rfl) h2
    have hC2 := hMod.2.2.2.2.2.2.2.1 t1 U_t1 W_t1 0 0 d _ _ _ hL hBs hB hTau1s_an
    have hU := h4hb_zEq_mono (hUsub.trans Set.inter_subset_right) (hSQ.2.2.2.2.2.2.2.1 t1 t2 s2).2.2.1
    have hC3 := hMod.2.2.2.2.1 t1 U_t1 W_t1 0 d _ _ _ _ hL (h4hb_zProd_an hF1 hBs hB) (h4hb_zOne_an hL.1 hL.2.1)
      hTau1s_an hTau1s_an hU (fun _ _ _ => rfl)
    have hC4 := hMod.2.2.2.2.2.2.1 t1 U_t1 W_t1 d _ hL hTau1s_an
    intro k pt hpt
    rw [hC1 k pt hpt, ← hC2 k pt hpt, hC3 k pt hpt, hC4 k pt hpt]
  have hActBs : opModIsAnalytic d W_t1 (O.modAct x t1 (f1ZAdjoint 0 (O.COp t1 t2 s2)) (O.tauMod x t1 t2 (O.tauMod x t2 s2 v))) := by
    simpa only [zero_add] using hMod.2.2.2.2.2.1 t1 U_t1 W_t1 0 d _ _ hL hBs hTau2_an
  have hC5 := hMod.2.2.2.2.1 t1 U_t1 W_t1 0 d _ _ _ _ hL hA hA hTau1s_an hActBs (fun _ _ _ => rfl)
    (fun k pt hpt => (hStep1 k pt hpt).symm)
  have hC6 := hMod.2.2.2.2.2.2.2.1 t1 U_t1 W_t1 0 0 d _ _ _ hL hA hBs hTau2_an
  intro k pt hpt
  rw [h1 k pt hpt, hC5 k pt hpt, ← hC6 k pt hpt]

private lemma h4hb_shrink_phase {Lam : ℂ} {α : Type} [Fintype α]
    {O : IndependentOperatorTuple α} (hO : IsIndependentOperatorObjectV2 Lam O)
    (P2 : α → α → Set F1PhasePt) (P3 : α → α → α → Set F1PhasePt)
    (hP2 : ∀ a b, IsOpen (P2 a b) ∧ f1IsConic (P2 a b) ∧ P2 a b ⊆ O.OOp a b)
    (hP3 : ∀ a b c, IsOpen (P3 a b c) ∧ f1IsConic (P3 a b c) ∧ P3 a b c ⊆ O.O3Op a b c)
    (hSky0 : ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
      (∀ a b, AtlasInChart O.OY (O.Q x ab1 ab2 z) a → AtlasInChart O.OY (O.Q x ab1 ab2 z) b →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) a) t ∈ P2 a b) ∧
      (∀ a b c, AtlasInChart O.OY (O.Q x ab1 ab2 z) a → AtlasInChart O.OY (O.Q x ab1 ab2 z) b →
        AtlasInChart O.OY (O.Q x ab1 ab2 z) c →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) a) t ∈ P3 a b c)) :
    let OOp' : α → α → Set F1PhasePt := fun a b =>
      P2 a b ∩ (f1ContactSymplect (O.phiY a b) (O.cY a b) ⁻¹' P2 b a)
    let O3Op' : α → α → α → Set F1PhasePt := fun a b c =>
      P3 a b c ∩ OOp' a b ∩ OOp' a c ∩ (f1ContactSymplect (O.phiY a b) (O.cY a b) ⁻¹' OOp' b c)
    let O4Op' : α → α → α → α → Set F1PhasePt := fun a b c d =>
      O.O4Op a b c d ∩ O3Op' a b c ∩ O3Op' a c d ∩ O3Op' a b d ∩
        (f1ContactSymplect (O.phiY a b) (O.cY a b) ⁻¹' O3Op' b c d)
    let O' : IndependentOperatorTuple α := { O with OOp := OOp', O3Op := O3Op', O4Op := O4Op' }
    opToCalibratedAffine O' = opToCalibratedAffine O ∧
    IsIndependentOperatorObjectV2 Lam O' ∧
    (∀ a b, O'.OOp a b ⊆ P2 a b) ∧
    (∀ a b c, O'.O3Op a b c ⊆ P3 a b c) ∧
    (∀ {ι : Type} {O0 : IndependentOperatorTuple ι} {ref : α → ι},
      IsOpFiniteRefinementV2 O0 O ref → IsOpFiniteRefinementV2 O0 O' ref) ∧
    (∀ {x0 : MPt},
      (∀ᶠ x in 𝓝 x0, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
        (∀ a b, AtlasInChart O.OY (O.Q x ab1 ab2 z) a → AtlasInChart O.OY (O.Q x ab1 ab2 z) b →
          f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) a) t ∈ P2 a b) ∧
        (∀ a b c, AtlasInChart O.OY (O.Q x ab1 ab2 z) a → AtlasInChart O.OY (O.Q x ab1 ab2 z) b →
          AtlasInChart O.OY (O.Q x ab1 ab2 z) c →
          f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) a) t ∈ P3 a b c)) →
      (h4HasLocalSkyModuleDataV1 O x0 → h4HasLocalSkyModuleDataV1 O' x0) ∧
      (∀ {ι : Type} {O0 : IndependentOperatorTuple ι} {ref : α → ι},
        h4IsOpRefinementNear O0 O ref x0 → h4IsOpRefinementNear O0 O' ref x0)) := by
  intro OOp' O3Op' O4Op' O'
  have hSQ := hO.1
  have hO2_sub : ∀ a b, OOp' a b ⊆ O.OOp a b := fun a b => Set.inter_subset_left.trans (hP2 a b).2.2
  have hO3_sub : ∀ a b c, O3Op' a b c ⊆ O.O3Op a b c :=
    fun a b c => Set.inter_subset_left.trans (Set.inter_subset_left.trans (Set.inter_subset_left.trans (hP3 a b c).2.2))
  have hO4_sub : ∀ a b c d, O4Op' a b c d ⊆ O.O4Op a b c d :=
    fun a b c d => Set.inter_subset_left.trans (Set.inter_subset_left.trans (Set.inter_subset_left.trans Set.inter_subset_left))
  have hO2_o : ∀ a b, IsOpen (OOp' a b) := fun a b =>
    ((h4hb_symp_contOn hO a b).mono (hP2 a b).2.2).isOpen_inter_preimage (hP2 a b).1 (hP2 b a).1
  have hO2_c : ∀ a b, f1IsConic (OOp' a b) := fun a b q hq c hc =>
    ⟨(hP2 a b).2.1 q hq.1 c hc, by
      show f1ContactSymplect _ _ (q.1, c • q.2) ∈ P2 b a
      rw [h4hb_symp_smul _ _ hc]; exact (hP2 b a).2.1 _ hq.2 c hc⟩
  have hO2_sym : ∀ a b, Set.MapsTo (f1ContactSymplect (O.phiY a b) (O.cY a b)) (OOp' a b) (OOp' b a) :=
    fun a b q hq => ⟨hq.2, by
      show f1ContactSymplect _ _ (f1ContactSymplect _ _ q) ∈ P2 a b
      rw [h4hb_symp_inv hO (hO2_sub a b hq)]; exact hq.1⟩
  have hO3_o : ∀ a b c, IsOpen (O3Op' a b c) := fun a b c => by
    have hOp1 : IsOpen (P3 a b c ∩ OOp' a b ∩ OOp' a c) :=
      ((hP3 a b c).1.inter (hO2_o a b)).inter (hO2_o a c)
    have hSub : P3 a b c ∩ OOp' a b ∩ OOp' a c ⊆ O.OOp a b :=
      Set.inter_subset_left.trans (Set.inter_subset_right.trans (hO2_sub a b))
    exact ((h4hb_symp_contOn hO a b).mono hSub).isOpen_inter_preimage hOp1 (hO2_o b c)
  have hO3_c : ∀ a b c, f1IsConic (O3Op' a b c) := fun a b c q hq d hd =>
    ⟨⟨⟨(hP3 a b c).2.1 q hq.1.1.1 d hd, hO2_c a b q hq.1.1.2 d hd⟩, hO2_c a c q hq.1.2 d hd⟩,
     by show f1ContactSymplect _ _ (q.1, d • q.2) ∈ OOp' b c
        rw [h4hb_symp_smul _ _ hd]; exact hO2_c b c _ hq.2 d hd⟩
  have hO4_o : ∀ a b c d, IsOpen (O4Op' a b c d) := fun a b c d => by
    have hOp1 : IsOpen (O.O4Op a b c d ∩ O3Op' a b c ∩ O3Op' a c d ∩ O3Op' a b d) :=
      (((hSQ.2.2.2.1 a b c d).1.inter (hO3_o a b c)).inter (hO3_o a c d)).inter (hO3_o a b d)
    have hSub : O.O4Op a b c d ∩ O3Op' a b c ∩ O3Op' a c d ∩ O3Op' a b d ⊆ O.OOp a b :=
      Set.inter_subset_left.trans (Set.inter_subset_left.trans (Set.inter_subset_right.trans
        (Set.inter_subset_left.trans (Set.inter_subset_left.trans (Set.inter_subset_right.trans (hO2_sub a b))))))
    exact ((h4hb_symp_contOn hO a b).mono hSub).isOpen_inter_preimage hOp1 (hO3_o b c d)
  have hO4_c : ∀ a b c d, f1IsConic (O4Op' a b c d) := fun a b c d q hq e he =>
    ⟨⟨⟨⟨(hSQ.2.2.2.1 a b c d).2.1 q hq.1.1.1.1 e he, hO3_c a b c q hq.1.1.1.2 e he⟩,
       hO3_c a c d q hq.1.1.2 e he⟩, hO3_c a b d q hq.1.2 e he⟩,
     by show f1ContactSymplect _ _ (q.1, e • q.2) ∈ O3Op' b c d
        rw [h4hb_symp_smul _ _ he]; exact hO3_c b c d _ hq.2 e he⟩
  have hSkyLift : ∀ x (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
      (∀ a b, AtlasInChart O.OY (O.Q x ab1 ab2 z) a → AtlasInChart O.OY (O.Q x ab1 ab2 z) b →
        ∀ s : ℂ, s ≠ 0 → f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) a) s ∈ P2 a b) →
      (∀ a b c, AtlasInChart O.OY (O.Q x ab1 ab2 z) a → AtlasInChart O.OY (O.Q x ab1 ab2 z) b →
        AtlasInChart O.OY (O.Q x ab1 ab2 z) c →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) a) t ∈ P3 a b c) →
      (∀ a b c d, AtlasInChart O.OY (O.Q x ab1 ab2 z) a → AtlasInChart O.OY (O.Q x ab1 ab2 z) b →
        AtlasInChart O.OY (O.Q x ab1 ab2 z) c → AtlasInChart O.OY (O.Q x ab1 ab2 z) d →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) a) t ∈ O.O4Op a b c d) →
      (∀ a b, AtlasInChart O.OY (O.Q x ab1 ab2 z) a → AtlasInChart O.OY (O.Q x ab1 ab2 z) b →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) a) t ∈ OOp' a b) ∧
      (∀ a b c, AtlasInChart O.OY (O.Q x ab1 ab2 z) a → AtlasInChart O.OY (O.Q x ab1 ab2 z) b →
        AtlasInChart O.OY (O.Q x ab1 ab2 z) c →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) a) t ∈ O3Op' a b c) ∧
      (∀ a b c d, AtlasInChart O.OY (O.Q x ab1 ab2 z) a → AtlasInChart O.OY (O.Q x ab1 ab2 z) b →
        AtlasInChart O.OY (O.Q x ab1 ab2 z) c → AtlasInChart O.OY (O.Q x ab1 ab2 z) d →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) a) t ∈ O4Op' a b c d) := by
    intro x ab1 ab2 z t ht h2 h3 h4
    have hSympQ : ∀ a b (s : ℂ), s ≠ 0 → AtlasInChart O.OY (O.Q x ab1 ab2 z) a →
        AtlasInChart O.OY (O.Q x ab1 ab2 z) b →
        ∃ s' : ℂ, s' ≠ 0 ∧
          f1ContactSymplect (O.phiY a b) (O.cY a b)
            (f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) a) s) =
          f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) b) s' := by
      intro a b s hs ha hb
      have hSab := h4hb_same_trans (h4hb_at hO) (h4hb_same_symm (h4hb_at hO) (h4hb_in_same_coord ha)) (h4hb_in_same_coord hb)
      refine ⟨(O.cY a b (atlasCoord O.phiY (O.Q x ab1 ab2 z) a))⁻¹ * s,
        mul_ne_zero (inv_ne_zero (h4hb_c_ne (h4hb_at hO) (h4hb_lb hO) hSab.1)) hs, ?_⟩
      rw [f1ContactSymplect, h4hb_recovers _ hs, hSab.2]; rfl
    have hO2L : ∀ a b (s : ℂ), s ≠ 0 → AtlasInChart O.OY (O.Q x ab1 ab2 z) a →
        AtlasInChart O.OY (O.Q x ab1 ab2 z) b →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) a) s ∈ OOp' a b := by
      intro a b s hs ha hb
      rcases hSympQ a b s hs ha hb with ⟨s', hs', hEq⟩
      exact ⟨h2 a b ha hb s hs, by show f1ContactSymplect _ _ _ ∈ P2 b a; rw [hEq]; exact h2 b a hb ha s' hs'⟩
    have hO3L : ∀ a b c (s : ℂ), s ≠ 0 → AtlasInChart O.OY (O.Q x ab1 ab2 z) a →
        AtlasInChart O.OY (O.Q x ab1 ab2 z) b → AtlasInChart O.OY (O.Q x ab1 ab2 z) c →
        (s = t ∨ True) → f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) a) s ∈ P3 a b c →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) a) s ∈ O3Op' a b c := by
      intro a b c s hs ha hb hc _ hp3
      rcases hSympQ a b s hs ha hb with ⟨s', hs', hEq⟩
      exact ⟨⟨⟨hp3, hO2L a b s hs ha hb⟩, hO2L a c s hs ha hc⟩,
        by show f1ContactSymplect _ _ _ ∈ OOp' b c; rw [hEq]; exact hO2L b c s' hs' hb hc⟩
    refine ⟨fun a b ha hb => hO2L a b t ht ha hb,
      fun a b c ha hb hc => hO3L a b c t ht ha hb hc (Or.inl rfl) (h3 a b c ha hb hc),
      fun a b c d ha hb hc hd => ?_⟩
    rcases hSympQ a b t ht ha hb with ⟨t', ht', hEq⟩
    have hp3_bcd : f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) b) t' ∈ P3 b c d := by
      have h0 := h3 b c d hb hc hd
      have h1 := (hP3 b c d).2.1 _ h0 (t' / t) (div_ne_zero ht' ht)
      rw [← h4hb_c2p_smul, div_mul_cancel₀ _ ht] at h1; exact h1
    exact ⟨⟨⟨⟨h4 a b c d ha hb hc hd,
      hO3L a b c t ht ha hb hc (Or.inl rfl) (h3 a b c ha hb hc)⟩,
      hO3L a c d t ht ha hc hd (Or.inl rfl) (h3 a c d ha hc hd)⟩,
      hO3L a b d t ht ha hb hd (Or.inl rfl) (h3 a b d ha hb hd)⟩,
      by show f1ContactSymplect _ _ _ ∈ O3Op' b c d; rw [hEq]
         exact hO3L b c d t' ht' hb hc hd (Or.inr trivial) hp3_bcd⟩
  have hOvSub : ∀ {x : MPt} {i j : α} {pt : (ℂ × ℂ) × ℂ},
      pt ∈ opModDomOv O' x i j → pt ∈ opModDomOv O x i j := fun hp =>
    ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hO2_sub _ _ hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩
  have hOvPairSub : ∀ {x : MPt} {i j : α} {Ws Wt : Set ((ℂ × ℂ) × ℂ)},
      OpModOvPair O' x i j Ws Wt → OpModOvPair O x i j Ws Wt := fun h =>
    ⟨h.1, h.2.1, fun _ hp => hOvSub (h.2.2.1 hp),
     h.2.2.2.1, h.2.2.2.2.1, fun _ hp => hOvSub (h.2.2.2.2.2.1 hp), h.2.2.2.2.2.2⟩
  have hDom3Sub : ∀ {x : MPt} {i j k : α} {pt : (ℂ × ℂ) × ℂ},
      pt ∈ opModDom3 O' x i j k → pt ∈ opModDom3 O x i j k := fun hp =>
    ⟨⟨hOvSub hp.1.1, hOvSub hp.1.2⟩, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
     hO3_sub _ _ _ hp.2.2.2.2.2.2.1, hOvSub hp.2.2.2.2.2.2.2⟩
  have hModAt : ∀ x, OpIsLocallyStandardModuleAtV2 O x → OpIsLocallyStandardModuleAtV2 O' x := by
    intro x hM
    refine ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1,
      hM.2.2.2.2.1, hM.2.2.2.2.2.1, hM.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.1,
      hM.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.2.1,
      hM.2.2.2.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hM.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fun i j Ws Wt hOv => hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j Ws Wt (hOvPairSub hOv),
      fun i j => let ⟨inv, hInv⟩ := hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j
        ⟨inv, fun Ws Wt h1 h2 => hInv Ws Wt (hOvPairSub h1) (hOvPairSub h2)⟩,
      fun i j Us Ut Ws Wt hOv hLs hLt hUt hMp =>
        hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j Us Ut Ws Wt (hOvPairSub hOv) hLs hLt (hUt.trans (hO2_sub i j)) hMp,
      fun i W d v hOv hv => hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i W d v (hOvPairSub hOv) hv,
      fun i j k Wk W3 hWkO hWkS hW3O hW3S hMp =>
        hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j k Wk W3 hWkO
          (fun _ hp => ⟨hOvSub (hWkS hp).1, hOvSub (hWkS hp).2⟩) hW3O (fun _ hp => hDom3Sub (hW3S hp)) hMp,
      fun i j q t h => hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j q t (hOvSub h),
      hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fun i j pt h => hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i j pt (hOvSub h)⟩
  refine ⟨rfl, ?_, fun a b => Set.inter_subset_left,
    fun a b c => Set.inter_subset_left.trans (Set.inter_subset_left.trans Set.inter_subset_left), ?_, ?_⟩
  · -- IsIndependentOperatorObjectV2 Lam O'
    refine ⟨⟨hSQ.1, fun a b => ⟨hO2_o a b, hO2_c a b, (hO2_sub a b).trans (hSQ.2.1 a b).2.2⟩,
        fun a b c => ⟨hO3_o a b c, hO3_c a b c,
          Set.inter_subset_left.trans (Set.inter_subset_left.trans Set.inter_subset_right),
          Set.inter_subset_left.trans Set.inter_subset_right⟩,
        fun a b c d => ⟨hO4_o a b c d, hO4_c a b c d,
          Set.inter_subset_left.trans (Set.inter_subset_left.trans (Set.inter_subset_left.trans Set.inter_subset_right)),
          Set.inter_subset_left.trans (Set.inter_subset_left.trans Set.inter_subset_right),
          Set.inter_subset_left.trans Set.inter_subset_right⟩,
        fun a b => hO.2.1 a b (O.UOp b) (OOp' a b) (hSQ.1 b).1 (hSQ.1 b).2 Subset.rfl
          (hO2_o a b) (hO2_c a b) (hO2_sub a b) (fun q hq => (hSQ.2.1 b a).2.2 ((h4hb_oop hO a b).2 (hO2_sub a b hq))),
        fun a b c => hO.2.1 a b (OOp' b c) (O3Op' a b c) (hO2_o b c) (hO2_c b c) ((hO2_sub b c).trans (hSQ.2.1 b c).2.2)
          (hO3_o a b c) (hO3_c a b c) ((hO3_sub a b c).trans (hSQ.2.2.1 a b c).2.2.1) (fun _ hq => hq.2),
        fun a b c d => hO.2.1 a b (O3Op' b c d) (O4Op' a b c d) (hO3_o b c d) (hO3_c b c d)
          ((hO3_sub b c d).trans ((hSQ.2.2.1 b c d).2.2.1.trans (hSQ.2.1 b c).2.2))
          (hO4_o a b c d) (hO4_c a b c d) ((hO4_sub a b c d).trans ((hSQ.2.2.2.1 a b c d).2.2.1.trans (hSQ.2.2.1 a b c).2.2.1))
          (fun _ hq => hq.2),
        fun a b c => let hC := hSQ.2.2.2.2.2.2.2.1 a b c
          ⟨h4hb_zAn_mono (hO3_o a b c) (hO3_c a b c) (hO3_sub a b c) hC.1,
           ⟨fun d hd q hq => hC.2.1.1 d hd q (hO3_sub a b c hq), fun q hq => hC.2.1.2 q (hO3_sub a b c hq)⟩,
           h4hb_zEq_mono (hO3_sub a b c) hC.2.2.1, h4hb_zEq_mono (hO3_sub a b c) hC.2.2.2⟩,
        fun a b c m P hP => h4hb_zEq_mono (hO3_sub a b c) (hSQ.2.2.2.2.2.2.2.2.1 a b c m P hP),
        fun a b c d => h4hb_zEq_mono (hO4_sub a b c d) (hSQ.2.2.2.2.2.2.2.2.2 a b c d)⟩,
      fun a b => h4hb_sheaf_mono Subset.rfl (hO2_sub a b) (hO.2.1 a b),
      fun a b c Vk Vi h1 h2 h3 h4 h5 h6 => hO.2.2.1 a b c Vk Vi h1 h2 h3 h4 h5 (h6.trans (hO3_sub a b c)),
      hO.2.2.2.1, hO.2.2.2.2.1,
      fun a b => ⟨(hO2_sub a b).trans (h4hb_oop hO a b).1, hO2_sym a b⟩,
      fun a b c _ hq => hq.2,
      fun a b c d _ hq => hq.2,
      ?_, ?_, ?_, ?_, (h4hb_cal hO : IsCalibratedAffineObject Lam (opToCalibratedAffine O)), ?_, ?_⟩
    · rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W, hWn, hWo, hPh⟩
      rcases mem_nhds_iff.mp (Filter.inter_mem hWn hSky0) with ⟨W', hW'sub, hW'o, h0W'⟩
      refine ⟨W', hW'o.mem_nhds h0W', hW'o, fun x hx ab1 ab2 z t ht => ?_⟩
      have hxO := hPh x (hW'sub hx).1 ab1 ab2 z t ht
      have hL := hSkyLift x ab1 ab2 z t ht
        (fun a b ha hb s hs => ((hW'sub hx).2 ab1 ab2 z s hs).1 a b ha hb)
        ((hW'sub hx).2 ab1 ab2 z t ht).2 hxO.2.2.2
      exact ⟨hxO.1, hL.1, hL.2.1, hL.2.2⟩
    · intro a b; have hU := hO.2.2.2.2.2.2.2.2.2.1 a b
      exact ⟨h4hb_zAn_mono (hO2_o a b) (hO2_c a b) (hO2_sub a b) hU.1,
        ⟨fun d hd q hq => hU.2.1.1 d hd q (hO2_sub a b hq), fun q hq => hU.2.1.2 q (hO2_sub a b hq)⟩, fun q hq => hU.2.2 q (hO2_sub a b hq)⟩
    · intro a; have hE := hO.2.2.2.2.2.2.2.2.2.2.1 a
      exact ⟨fun q hq => hE.1 q (hO2_sub a a hq), fun q hq => hE.2 q (hO2_sub a a hq)⟩
    · intro a b c; have hE := hO.2.2.2.2.2.2.2.2.2.2.2.1 a b c
      exact ⟨fun q hq => hE.1 q (hO3_sub a b c hq), fun q hq => hE.2 q (hO3_sub a b c hq)⟩
    · rcases h4hb_mod hO with ⟨W, hWn, hWo, hM, hRest⟩
      exact ⟨W, hWn, hWo, fun x hx => hModAt x (hM x hx), hRest⟩
    · exact ⟨fun a b K hK hKsub => hO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a b K hK (hKsub.trans (hO2_sub a b)),
        hO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · intro ι O0 ref hRef
    refine ⟨hRef.1, fun a b => ⟨(hRef.2.1 a b).1, (hO2_sub a b).trans (hRef.2.1 a b).2⟩,
      fun a b c => (hO3_sub a b c).trans (hRef.2.2.1 a b c),
      fun a b c d => (hO4_sub a b c d).trans (hRef.2.2.2.1 a b c d),
      hRef.2.2.2.2.1, ?_, hRef.2.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.1,
      fun a b => h4hb_zEq_mono (hO2_sub a b) (hRef.2.2.2.2.2.2.2.2.1 a b),
      fun a b Vs Vt m P h1 h2 h3 h4 h5 h6 =>
        hRef.2.2.2.2.2.2.2.2.2.1 a b Vs Vt m P h1 h2 h3 h4 h5 (h6.trans (hO2_sub a b)),
      fun a b c => h4hb_zEq_mono (hO3_sub a b c) (hRef.2.2.2.2.2.2.2.2.2.2.1 a b c),
      hRef.2.2.2.2.2.2.2.2.2.2.2.1.mono fun x hX =>
        ⟨hX.1, hX.2.1, fun a b Ws Wt d v hOv hv => hX.2.2.1 a b Ws Wt d v (hOvPairSub hOv) hv, hX.2.2.2⟩,
      hRef.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    filter_upwards [hRef.2.2.2.2.2.1, hSky0, hO.2.2.2.2.2.2.2.2.1.choose_spec.1] with x h1 h2 h3 ab1 ab2 z t ht
    have hO3x := hO.2.2.2.2.2.2.2.2.1.choose_spec.2.2 x h3 ab1 ab2 z t ht
    have hL := hSkyLift x ab1 ab2 z t ht (fun a b ha hb s hs => (h2 ab1 ab2 z s hs).1 a b ha hb)
      (h2 ab1 ab2 z t ht).2 hO3x.2.2.2
    exact ⟨(h1 ab1 ab2 z t ht).1, hL.1⟩
  · intro x0 hSkyX
    constructor
    · rintro ⟨W, hWn, hWo, hQhol, hWdata⟩
      rcases mem_nhds_iff.mp (Filter.inter_mem hWn hSkyX) with ⟨W', hW'sub, hW'o, hxW'⟩
      refine ⟨W', hW'o.mem_nhds hxW', hW'o,
        fun a b y hy => hQhol a b y ⟨(hW'sub hy.1).1, hy.2⟩, fun x hx => ?_⟩
      have hd := hWdata x (hW'sub hx).1
      refine ⟨hd.1, fun ab1 ab2 z t ht => ?_, hModAt x hd.2.2⟩
      have hL := hSkyLift x ab1 ab2 z t ht
        (fun a b ha hb s hs => ((hW'sub hx).2 ab1 ab2 z s hs).1 a b ha hb)
        ((hW'sub hx).2 ab1 ab2 z t ht).2 (hd.2.1 ab1 ab2 z t ht).2.2.2
      exact ⟨(hd.2.1 ab1 ab2 z t ht).1, hL.1, hL.2.1, hL.2.2⟩
    · intro ι O0 ref hNear
      filter_upwards [hNear, hSkyX] with x hN hS
      refine ⟨hN.1, fun ab1 ab2 z t ht => ⟨(hN.2.1 ab1 ab2 z t ht).1, fun a b ha hb => ?_⟩,
        hN.2.2.1, hN.2.2.2.1, fun a b Ws Wt d v hOv hv => hN.2.2.2.2.1 a b Ws Wt d v (hOvPairSub hOv) hv, hN.2.2.2.2.2⟩
      have hSab := h4hb_same_trans (h4hb_at hO) (h4hb_same_symm (h4hb_at hO) (h4hb_in_same_coord ha)) (h4hb_in_same_coord hb)
      refine ⟨(hS ab1 ab2 z t ht).1 a b ha hb, ?_⟩
      show f1ContactSymplect _ _ _ ∈ P2 b a
      have hEq : f1ContactSymplect (O.phiY a b) (O.cY a b)
          (f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) a) t) =
          f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) b)
            ((O.cY a b (atlasCoord O.phiY (O.Q x ab1 ab2 z) a))⁻¹ * t) := by
        rw [f1ContactSymplect, h4hb_recovers _ ht, hSab.2]; rfl
      rw [hEq]
      exact (hS ab1 ab2 z ((O.cY a b (atlasCoord O.phiY (O.Q x ab1 ab2 z) a))⁻¹ * t)
        (mul_ne_zero (inv_ne_zero (h4hb_c_ne (h4hb_at hO) (h4hb_lb hO) hSab.1)) ht)).1 b a hb ha

private lemma h4hb_common_sky_cover {Lam : ℂ} {ι α γ : Type} [Fintype α] [Fintype γ]
    {O : IndependentOperatorTuple ι} {O_A : IndependentOperatorTuple α}
    {O_B : IndependentOperatorTuple γ} {rA : α → ι} {rB : γ → ι} {x0 : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hOA : IsIndependentOperatorObjectV2 Lam O_A)
    (hOB : IsIndependentOperatorObjectV2 Lam O_B)
    (_hRefA : IsOpFiniteRefinementV2 O O_A rA) (_hRefB : IsOpFiniteRefinementV2 O O_B rB)
    (hSkyO : h4HasLocalSkyModuleDataV1 O x0) (hSkyA : h4HasLocalSkyModuleDataV1 O_A x0)
    (hSkyB : h4HasLocalSkyModuleDataV1 O_B x0)
    (hNearA : h4IsOpRefinementNear O O_A rA x0) (hNearB : h4IsOpRefinementNear O O_B rB x0)
    {VB : ι → Set P9Pt} {gB : ι × P9Pt → γ × P9Pt}
    (hVBo : ∀ i, IsOpen (VB i) ∧ VB i ⊆ O.UY i)
    (hgB : IsAtlasMapOn O.OY O.phiY O_B.OY O_B.phiY VB gB)
    (hB_equiv : ∀ p q, AtlasMapsTo O.OY O.phiY O_B.OY O_B.phiY VB gB p q ↔
      AtlasMapsTo O_B.OY O_B.phiY O.OY O.phiY O_B.UY (fun u => (rB u.1, u.2)) q p)
    (hBCov : ∀ a b z, AtlasIn O.OY O.phiY VB (O.Q x0 a b z))
    (EA : α → Set P9Pt) (EB : γ → Set P9Pt)
    (hEAo : ∀ a, IsOpen (EA a)) (hEBo : ∀ b, IsOpen (EB b))
    (hEAc : ∀ a b z i, AtlasInChart O_A.OY (O_A.Q x0 a b z) i → atlasCoord O_A.phiY (O_A.Q x0 a b z) i ∈ EA i)
    (hEBc : ∀ a b z j, AtlasInChart O_B.OY (O_B.Q x0 a b z) j → atlasCoord O_B.phiY (O_B.Q x0 a b z) j ∈ EB j) :
    ∃ (n : ℕ) (pA : Fin n → α) (pB : Fin n → γ) (kB : Fin n → ι) (U : Fin n → Set P9Pt),
      h4c2c_chartsCoverSky O_A x0 pA U ∧
      (∀ u, IsOpen (U u) ∧ U u ⊆ O_A.UY (pA u) ∧ U u ⊆ EA (pA u) ∧
        U u ⊆ O.OY (rA (pA u)) (rB (pB u)) ∧
        Set.MapsTo (O.phiY (rA (pA u)) (rB (pB u))) (U u) (O_B.UY (pB u) ∩ EB (pB u)) ∧
        U u ⊆ O.OY (rA (pA u)) (kB u) ∧
        (∀ y ∈ U u, O.phiY (rA (pA u)) (kB u) y ∈ VB (kB u) ∧
          AtlasInChart O_B.OY (gB (kB u, O.phiY (rA (pA u)) (kB u) y)) (pB u)) ∧
        {q ∈ f1ConicSector | f1PhaseToContact q ∈ U u} ⊆ O.OOp (rA (pA u)) (rB (pB u)) ∧
        Set.MapsTo (f1ContactSymplect (O.phiY (rA (pA u)) (rB (pB u))) (O.cY (rA (pA u)) (rB (pB u))))
          {q ∈ f1ConicSector | f1PhaseToContact q ∈ U u} (O_B.UOp (pB u))) := by
  have hAt := h4hb_at hO; have hAtA := h4hb_at hOA; have hAtB := h4hb_at hOB
  have hDataO := hSkyO.choose_spec.2.2.2 x0 (mem_of_mem_nhds hSkyO.choose_spec.1)
  have hDataA := hSkyA.choose_spec.2.2.2 x0 (mem_of_mem_nhds hSkyA.choose_spec.1)
  have hDataB := hSkyB.choose_spec.2.2.2 x0 (mem_of_mem_nhds hSkyB.choose_spec.1)
  have hQholA := hSkyA.choose_spec.2.2.1
  let K : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  have hPt : ∀ (ab : Bool × Bool) (z0 : ℂ × ℂ),
      ∃ (a : α) (b : γ) (k : ι) (U0 : Set P9Pt) (Wz : Set (ℂ × ℂ)),
        IsOpen Wz ∧ z0 ∈ Wz ∧
        (∀ z ∈ Wz, let τ := O_A.modPatch a
          (ab.1 ≠ τ.1 → z.1 ≠ 0) ∧ (ab.2 ≠ τ.2 → z.2 ≠ 0) ∧
          AtlasInChart O_A.OY (O_A.Q x0 τ.1 τ.2 (p1p1Coord ab τ z)) a ∧
          atlasCoord O_A.phiY (O_A.Q x0 τ.1 τ.2 (p1p1Coord ab τ z)) a ∈ U0) ∧
        IsOpen U0 ∧ U0 ⊆ O_A.UY a ∧ U0 ⊆ EA a ∧
        U0 ⊆ O.OY (rA a) (rB b) ∧
        Set.MapsTo (O.phiY (rA a) (rB b)) U0 (O_B.UY b ∩ EB b) ∧
        U0 ⊆ O.OY (rA a) k ∧
        (∀ y ∈ U0, O.phiY (rA a) k y ∈ VB k ∧ AtlasInChart O_B.OY (gB (k, O.phiY (rA a) k y)) b) ∧
        {q ∈ f1ConicSector | f1PhaseToContact q ∈ U0} ⊆ O.OOp (rA a) (rB b) ∧
        Set.MapsTo (f1ContactSymplect (O.phiY (rA a) (rB b)) (O.cY (rA a) (rB b)))
          {q ∈ f1ConicSector | f1PhaseToContact q ∈ U0} (O_B.UOp b) := by
    intro ab z0
    rcases hDataA.2.2.2.2.2.1 ab.1 ab.2 z0 with ⟨a, hne1, hne2, haIn⟩
    set τ := O_A.modPatch a; set w0 := p1p1Coord ab τ z0
    set y0 := atlasCoord O_A.phiY (O_A.Q x0 τ.1 τ.2 w0) a
    have hSA := (hNearA.self_of_nhds.1 τ.1 τ.2 w0).2 a haIn
    rcases (hNearB.self_of_nhds.1 τ.1 τ.2 w0).1 with ⟨b, hbIn, hSB⟩
    rcases hBCov τ.1 τ.2 w0 with ⟨⟨k, yk⟩, hkS, hykV⟩
    have hS_ab : AtlasSame O.OY O.phiY (rA a, y0) (rB b, atlasCoord O_B.phiY (O_B.Q x0 τ.1 τ.2 w0) b) :=
      h4hb_same_trans hAt hSA.1 (h4hb_same_symm hAt hSB)
    have hS_ak : AtlasSame O.OY O.phiY (rA a, y0) (k, yk) :=
      h4hb_same_trans hAt hSA.1 hkS
    have hgB_in : AtlasInChart O_B.OY (gB (k, yk)) b := by
      have hMpB : AtlasMapsTo O.OY O.phiY O_B.OY O_B.phiY VB gB (O.Q x0 τ.1 τ.2 w0) (O_B.Q x0 τ.1 τ.2 w0) :=
        (hB_equiv _ _).mpr ⟨(b, atlasCoord O_B.phiY (O_B.Q x0 τ.1 τ.2 w0) b), h4hb_in_same_coord hbIn,
          (h4hb_in_mem hAtB hbIn).2, hSB⟩
      have hEv := h4hb_mapsTo_eval hAtB hgB.1 hykV (h4hb_mapsTo_congr hAt hAtB hkS (h4hb_same_refl hAtB (h4hb_in_mem hAtB hbIn).1) hMpB)
      exact (h4hb_same_trans hAtB hEv (h4hb_in_same_coord hbIn)).1
    have hy0_A : y0 ∈ O_A.UY a := (h4hb_in_mem hAtA haIn).2
    have hy0_EA : y0 ∈ EA a := hEAc τ.1 τ.2 w0 a haIn
    have hy0_B : O.phiY (rA a) (rB b) y0 ∈ O_B.UY b ∩ EB b :=
      ⟨by rw [hS_ab.2]; exact (h4hb_in_mem hAtB hbIn).2, by rw [hS_ab.2]; exact hEBc τ.1 τ.2 w0 b hbIn⟩
    have hO_y0 : AtlasInChart O.OY (O.Q x0 τ.1 τ.2 w0) (rA a) ∧ atlasCoord O.phiY (O.Q x0 τ.1 τ.2 w0) (rA a) = y0 :=
      ⟨(h4hb_same_symm hAt hSA.1).1, (h4hb_same_symm hAt hSA.1).2⟩
    have hO_yb : AtlasInChart O.OY (O.Q x0 τ.1 τ.2 w0) (rB b) := (h4hb_same_symm hAt hSB).1
    have hPh1 : f1ContactToPhase y0 1 ∈ O.OOp (rA a) (rB b) := by
      rw [← hO_y0.2]; exact (hDataO.2.1 τ.1 τ.2 w0 1 one_ne_zero).2.1 (rA a) (rB b) hO_y0.1 hO_yb
    have hPh2 : f1ContactToPhase y0 1 ∈ O.OOp (rA a) (rB b) ∩
        f1ContactSymplect (O.phiY (rA a) (rB b)) (O.cY (rA a) (rB b)) ⁻¹' O_B.UOp b := by
      refine ⟨hPh1, ?_⟩
      show f1ContactSymplect _ _ _ ∈ O_B.UOp b
      have hEq : f1ContactSymplect (O.phiY (rA a) (rB b)) (O.cY (rA a) (rB b)) (f1ContactToPhase y0 1) =
          f1ContactToPhase (atlasCoord O_B.phiY (O_B.Q x0 τ.1 τ.2 w0) b) ((O.cY (rA a) (rB b) y0)⁻¹ * 1) := by
        rw [f1ContactSymplect, h4hb_recovers y0 one_ne_zero, hS_ab.2]; rfl
      rw [hEq]
      exact (hDataB.2.1 τ.1 τ.2 w0 _ (mul_ne_zero (inv_ne_zero (h4hb_c_ne hAt (h4hb_lb hO) hS_ab.1)) one_ne_zero)).1 b hbIn
    have hUop2_o : IsOpen (O.OOp (rA a) (rB b) ∩
        f1ContactSymplect (O.phiY (rA a) (rB b)) (O.cY (rA a) (rB b)) ⁻¹' O_B.UOp b) :=
      (h4hb_symp_contOn hO (rA a) (rB b)).isOpen_inter_preimage (hO.1.2.1 (rA a) (rB b)).1 (hOB.1.1 b).1
    have hUop2_c : f1IsConic (O.OOp (rA a) (rB b) ∩
        f1ContactSymplect (O.phiY (rA a) (rB b)) (O.cY (rA a) (rB b)) ⁻¹' O_B.UOp b) :=
      fun q hq c hc => ⟨(hO.1.2.1 (rA a) (rB b)).2.1 q hq.1 c hc,
        by show f1ContactSymplect _ _ (q.1, c • q.2) ∈ O_B.UOp b
           rw [h4hb_symp_smul _ _ hc]; exact (hOB.1.1 b).2 _ hq.2 c hc⟩
    rcases h4hb_utube_sub hUop2_o hUop2_c hPh2 with ⟨Vy, hVyo, hy0Vy, _, _, hVySub⟩
    have hOpGB := (h4hb_open_atlasIn hAtB (fun i => (hVBo i).1) hgB k b).1
    have hS1_o : IsOpen (O.OY (rA a) (rB b) ∩ O.phiY (rA a) (rB b) ⁻¹' (O_B.UY b ∩ EB b)) :=
      (hAt.2.2.2.1 (rA a) (rB b)).continuousOn.isOpen_inter_preimage (hAt.2.1 (rA a) (rB b)).1 ((hAtB.1 b).inter (hEBo b))
    have hS2_o : IsOpen (O.OY (rA a) k ∩ O.phiY (rA a) k ⁻¹' {u | u ∈ VB k ∧ AtlasInChart O_B.OY (gB (k, u)) b}) :=
      (hAt.2.2.2.1 (rA a) k).continuousOn.isOpen_inter_preimage (hAt.2.1 (rA a) k).1 hOpGB
    let U0 : Set P9Pt :=
      O_A.UY a ∩ EA a ∩ (O.OY (rA a) (rB b) ∩ O.phiY (rA a) (rB b) ⁻¹' (O_B.UY b ∩ EB b)) ∩
      (O.OY (rA a) k ∩ O.phiY (rA a) k ⁻¹' {u | u ∈ VB k ∧ AtlasInChart O_B.OY (gB (k, u)) b}) ∩ Vy
    have hU0o : IsOpen U0 := ((((hAtA.1 a).inter (hEAo a)).inter hS1_o).inter hS2_o).inter hVyo
    have hy0U0 : y0 ∈ U0 :=
      ⟨⟨⟨⟨hy0_A, hy0_EA⟩, hS_ab.1, hy0_B⟩, hS_ak.1,
        by change O.phiY (rA a) k y0 ∈ VB k ∧ AtlasInChart O_B.OY (gB (k, O.phiY (rA a) k y0)) b
           rw [hS_ak.2]; exact ⟨hykV, hgB_in⟩⟩, hy0Vy⟩
    -- Open nbhd Wz of z0 mapping into U0 via O_A.Q x0 τ.1 τ.2 ∘ p1p1Coord ab τ
    rcases hQholA τ.1 τ.2 (x0, w0) ⟨mem_of_mem_nhds hSkyA.choose_spec.1, Set.mem_univ _⟩ with ⟨cA, hcAEv, hcAD⟩
    have hcA_a : AtlasSame O_A.OY O_A.phiY (cA, atlasCoord O_A.phiY (O_A.Q x0 τ.1 τ.2 w0) cA) (a, y0) :=
      h4hb_same_trans hAtA (h4hb_same_symm hAtA (h4hb_in_same_coord hcAEv.self_of_nhds)) (h4hb_in_same_coord haIn)
    have hContW : ContinuousAt (fun z : ℂ × ℂ => atlasCoord O_A.phiY (O_A.Q x0 τ.1 τ.2 (p1p1Coord ab τ z)) cA) z0 :=
      ContinuousAt.comp
        (g := fun p : MPt × (ℂ × ℂ) => atlasCoord O_A.phiY (O_A.Q p.1 τ.1 τ.2 p.2) cA)
        (f := fun z : ℂ × ℂ => (x0, p1p1Coord ab τ z))
        hcAD.continuousAt (continuousAt_const.prodMk (h4hb_p1p1Coord_contAt hne1 hne2))
    have hEvZ : ∀ᶠ z in 𝓝 z0, (ab.1 ≠ τ.1 → z.1 ≠ 0) ∧ (ab.2 ≠ τ.2 → z.2 ≠ 0) ∧
        AtlasInChart O_A.OY (O_A.Q x0 τ.1 τ.2 (p1p1Coord ab τ z)) a ∧
        atlasCoord O_A.phiY (O_A.Q x0 τ.1 τ.2 (p1p1Coord ab τ z)) a ∈ U0 := by
      have hN1 : ∀ᶠ z in 𝓝 z0, ab.1 ≠ τ.1 → z.1 ≠ 0 := by
        by_cases h1 : ab.1 ≠ τ.1
        · filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds (hne1 h1)] with z hz _; exact hz
        · exact Filter.Eventually.of_forall fun _ h => (h1 h).elim
      have hN2 : ∀ᶠ z in 𝓝 z0, ab.2 ≠ τ.2 → z.2 ≠ 0 := by
        by_cases h2 : ab.2 ≠ τ.2
        · filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds (hne2 h2)] with z hz _; exact hz
        · exact Filter.Eventually.of_forall fun _ h => (h2 h).elim
      have hCev : ∀ᶠ z in 𝓝 z0, AtlasInChart O_A.OY (O_A.Q x0 τ.1 τ.2 (p1p1Coord ab τ z)) cA :=
        ((continuousAt_const.prodMk (h4hb_p1p1Coord_contAt hne1 hne2)) : ContinuousAt (fun z => (x0, p1p1Coord ab τ z)) z0).eventually hcAEv
      have hP1 : ∀ᶠ z in 𝓝 z0, atlasCoord O_A.phiY (O_A.Q x0 τ.1 τ.2 (p1p1Coord ab τ z)) cA ∈ O_A.OY cA a :=
        hContW.preimage_mem_nhds ((hAtA.2.1 cA a).1.mem_nhds hcA_a.1)
      have hP2 : ∀ᶠ z in 𝓝 z0, O_A.phiY cA a (atlasCoord O_A.phiY (O_A.Q x0 τ.1 τ.2 (p1p1Coord ab τ z)) cA) ∈ U0 := by
        have hCp : ContinuousAt (O_A.phiY cA a) (atlasCoord O_A.phiY (O_A.Q x0 τ.1 τ.2 w0) cA) :=
          (hAtA.2.2.2.1 cA a).continuousOn.continuousAt ((hAtA.2.1 cA a).1.mem_nhds hcA_a.1)
        have hComp : ContinuousAt (fun z : ℂ × ℂ => O_A.phiY cA a (atlasCoord O_A.phiY (O_A.Q x0 τ.1 τ.2 (p1p1Coord ab τ z)) cA)) z0 :=
          ContinuousAt.comp (g := O_A.phiY cA a) (f := fun z : ℂ × ℂ => atlasCoord O_A.phiY (O_A.Q x0 τ.1 τ.2 (p1p1Coord ab τ z)) cA) hCp hContW
        exact hComp.preimage_mem_nhds (by rw [hcA_a.2]; exact hU0o.mem_nhds hy0U0)
      filter_upwards [hN1, hN2, hCev, hP1, hP2] with z hn1 hn2 hca hp1 hp2
      have hS : AtlasSame O_A.OY O_A.phiY (O_A.Q x0 τ.1 τ.2 (p1p1Coord ab τ z))
          (a, O_A.phiY cA a (atlasCoord O_A.phiY (O_A.Q x0 τ.1 τ.2 (p1p1Coord ab τ z)) cA)) :=
        h4hb_same_trans hAtA (h4hb_in_same_coord hca) ⟨hp1, rfl⟩
      exact ⟨hn1, hn2, hS.1, show O_A.phiY _ a _ ∈ U0 by rw [hS.2]; exact hp2⟩
    rcases mem_nhds_iff.mp hEvZ with ⟨Wz, hWzSub, hWzo, hz0W⟩
    exact ⟨a, b, k, U0, Wz, hWzo, hz0W, hWzSub, hU0o,
      fun y hy => hy.1.1.1.1, fun y hy => hy.1.1.1.2,
      fun y hy => hy.1.1.2.1, fun y hy => hy.1.1.2.2,
      fun y hy => hy.1.2.1, fun y hy => hy.1.2.2,
      fun q hq => (hVySub ⟨hq.1, hq.2.2⟩).1,
      fun q hq => (hVySub ⟨hq.1, hq.2.2⟩).2⟩
  -- Finite subcover over all 4 (Bool × Bool) × K
  have hFin : ∀ ab : Bool × Bool, ∃ s : Finset (ℂ × ℂ), K ⊆ ⋃ z0 ∈ s, (hPt ab z0).choose_spec.choose_spec.choose_spec.choose_spec.choose :=
    fun ab => hK.elim_finite_subcover
      (fun z0 => (hPt ab z0).choose_spec.choose_spec.choose_spec.choose_spec.choose)
      (fun z0 => (hPt ab z0).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1)
      (fun z0 _ => Set.mem_iUnion.mpr ⟨z0, (hPt ab z0).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1⟩)
  let allPts : Finset ((Bool × Bool) × (ℂ × ℂ)) :=
    Finset.biUnion Finset.univ fun ab => (hFin ab).choose.image fun z0 => (ab, z0)
  let e : Fin allPts.card ≃ allPts := (Fintype.equivFinOfCardEq (Fintype.card_coe allPts)).symm
  refine ⟨allPts.card,
    fun u => (hPt (e u).1.1 (e u).1.2).choose,
    fun u => (hPt (e u).1.1 (e u).1.2).choose_spec.choose,
    fun u => (hPt (e u).1.1 (e u).1.2).choose_spec.choose_spec.choose,
    fun u => (hPt (e u).1.1 (e u).1.2).choose_spec.choose_spec.choose_spec.choose,
    ?_, fun u => (hPt (e u).1.1 (e u).1.2).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2⟩
  -- Verify h4c2c_chartsCoverSky O_A x0 pA U
  intro a1 b1 z
  have hDisk : ∀ (c : Bool) (u : ℂ), ∃ c' w, P1Same c u c' w ∧ w ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro c u; by_cases hu : ‖u‖ ≤ 1
    · exact ⟨c, u, Or.inl ⟨rfl, rfl⟩, by simpa [Metric.mem_closedBall] using hu⟩
    · push Not at hu; have hnz : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; linarith
      exact ⟨!c, u⁻¹, Or.inr ⟨by cases c <;> decide, hnz, rfl⟩,
        by rw [Metric.mem_closedBall, dist_zero_right, norm_inv]; exact inv_le_one_of_one_le₀ hu.le⟩
  rcases hDisk a1 z.1 with ⟨a2, w1, hp1, hw1⟩
  rcases hDisk b1 z.2 with ⟨b2, w2, hp2, hw2⟩
  rcases Set.mem_iUnion₂.mp ((hFin (a2, b2)).choose_spec (show (w1, w2) ∈ K from ⟨hw1, hw2⟩)) with ⟨z0, hz0s, hwWz⟩
  have hMem : ((a2, b2), z0) ∈ allPts :=
    Finset.mem_biUnion.mpr ⟨(a2, b2), Finset.mem_univ _, Finset.mem_image.mpr ⟨z0, hz0s, rfl⟩⟩
  let u : Fin allPts.card := e.symm ⟨((a2, b2), z0), hMem⟩
  refine ⟨u, ?_⟩
  have hP := (hPt (a2, b2) z0).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1 (w1, w2) hwWz
  have heu : (e u).1 = ((a2, b2), z0) := by simp [u]
  dsimp only; rw [heu]
  set τ := O_A.modPatch (hPt (a2, b2) z0).choose
  have hS12 : P1P1Same a1 b1 z τ.1 τ.2 (p1p1Coord (a2, b2) τ (w1, w2)) :=
    p1p1Same_trans ⟨hp1, hp2⟩ (h4hb_p1p1Same_coord hP.1 hP.2.1)
  have hne1' : a1 ≠ τ.1 → z.1 ≠ 0 := fun hne => by
    rcases hS12.1 with ⟨h, _⟩ | ⟨_, hnz, _⟩; · exact (hne h).elim
    · exact hnz
  have hne2' : b1 ≠ τ.2 → z.2 ≠ 0 := fun hne => by
    rcases hS12.2 with ⟨h, _⟩ | ⟨_, hnz, _⟩; · exact (hne h).elim
    · exact hnz
  have hEqCoord : p1p1Coord (a1, b1) τ z = p1p1Coord (a2, b2) τ (w1, w2) :=
    (h4hb_p1p1Same_eq_coord hS12).2.2.symm
  rw [hEqCoord]; exact ⟨hne1', hne2', hP.2.2.1, hP.2.2.2⟩

private lemma h4hb_calComp_transfer_src {Lam : ℂ} {ι κ : Type}
    {O1 O1' : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO1' : IsIndependentOperatorObjectV2 Lam O1')
    (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hU : O1'.UY = O1.UY) (hOY : O1'.OY = O1.OY)
    (hPhi : ∀ a b, ∀ y ∈ O1.OY a b, O1'.phiY a b y = O1.phiY a b y)
    (hCY : ∀ a b, ∀ y ∈ O1.OY a b, O1'.cY a b y = O1.cY a b y)
    (hSh : ∀ a b, ∀ y ∈ O1.OY a b, O1'.u1Shift a b y = O1.u1Shift a b y)
    (hAl : ∀ a, ∀ y ∈ O1.UY a, O1'.alphaY a y = O1.alphaY a y)
    (hQ : ∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z,
      AtlasSame O1.OY O1.phiY (O1'.Q x ab1 ab2 z) (O1.Q x ab1 ab2 z) ∧
      ∀ a, AtlasInChart O1.OY (O1.Q x ab1 ab2 z) a → O1'.tau x ab1 ab2 z a = O1.tau x ab1 ab2 z a)
    (hComp : IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h) :
    IsCalibratedAffineComparison (opToCalibratedAffine O1') (opToCalibratedAffine O2) h := by
  have hAt1 := h4hb_at hO1; have hAt1' := h4hb_at hO1'
  have hSameIff : ∀ p q, AtlasSame O1'.OY O1'.phiY p q ↔ AtlasSame O1.OY O1.phiY p q := fun p q => by
    constructor <;> rintro ⟨h1, h2⟩
    · rw [hOY] at h1; exact ⟨h1, by rw [← hPhi p.1 q.1 p.2 h1]; exact h2⟩
    · exact ⟨by rwa [hOY], by rw [hPhi p.1 q.1 p.2 h1]; exact h2⟩
  have hMpF : ∀ p q, AtlasMapsTo O1'.OY O1'.phiY O2.OY O2.phiY h.Vsrc h.f p q ↔
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p q := fun p q =>
    ⟨fun ⟨r, h1, h2, h3⟩ => ⟨r, (hSameIff _ _).mp h1, h2, h3⟩,
     fun ⟨r, h1, h2, h3⟩ => ⟨r, (hSameIff _ _).mpr h1, h2, h3⟩⟩
  have hMpI : ∀ p q, AtlasMapsTo O2.OY O2.phiY O1'.OY O1'.phiY h.Vtgt h.fInv p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv p q := fun p q =>
    ⟨fun ⟨r, h1, h2, h3⟩ => ⟨r, h1, h2, (hSameIff _ _).mp h3⟩,
     fun ⟨r, h1, h2, h3⟩ => ⟨r, h1, h2, (hSameIff _ _).mpr h3⟩⟩
  refine ⟨hComp.1, hComp.2.1, hComp.2.2.1,
    ⟨fun i => by change IsOpen (h.Vsrc i) ∧ h.Vsrc i ⊆ O1'.UY i; rw [hU]; exact hComp.2.2.2.1.1 i,
      fun p ⟨a, b, z, hp⟩ => by
        subst hp; rcases hComp.2.2.2.1.2 (O1.Q 0 a b z) ⟨a, b, z, rfl⟩ with ⟨r, hSr, hrV⟩
        exact ⟨r, (hSameIff _ _).mpr (h4hb_same_trans hAt1 (hQ.self_of_nhds a b z).1 hSr), hrV⟩⟩,
    hComp.2.2.2.2.1,
    ⟨fun p q hp hq hS => hComp.2.2.2.2.2.1.1 p q hp hq ((hSameIff _ _).mp hS), hComp.2.2.2.2.2.1.2⟩,
    ⟨fun p q hp hq hS => (hSameIff _ _).mpr (hComp.2.2.2.2.2.2.1.1 p q hp hq hS), fun p hp => by
      rcases hComp.2.2.2.2.2.2.1.2 p hp with ⟨j, hEv, hDiff⟩
      refine ⟨j, by simpa only [AtlasInChart, opToCalibratedAffine, hOY] using hEv, hDiff.congr_of_eventuallyEq ?_⟩
      filter_upwards [hEv] with w hw
      exact hPhi _ j _ hw⟩,
    fun p q h1 => (hMpI _ _).mpr (hComp.2.2.2.2.2.2.2.1 p q ((hMpF _ _).mp h1)),
    fun p q h1 => (hMpF _ _).mpr (hComp.2.2.2.2.2.2.2.2.1 p q ((hMpI _ _).mp h1)),
    hComp.2.2.2.2.2.2.2.2.2.1,
    fun i y j hy hj => ⟨(hComp.2.2.2.2.2.2.2.2.2.2.1 i y j hy hj).1, fun w => by
      change O2.alphaY j _ _ = h.unit i j y * O1'.alphaY i y w
      rw [hAl i y ((hComp.2.2.2.1.1 i).2 hy)]
      exact (hComp.2.2.2.2.2.2.2.2.2.2.1 i y j hy hj).2 w⟩,
    fun i1 i2 j1 j2 y1 y2 hy1 hy2 hS hj1 hj2 => by
      have hS1 := (hSameIff _ _).mp hS
      have hC := hComp.2.2.2.2.2.2.2.2.2.2.2.1 i1 i2 j1 j2 y1 y2 hy1 hy2 hS1 hj1 hj2
      change (h.unit i2 j2 y2 * O1'.cY i1 i2 y1 = O2.cY j1 j2 (atlasCoord O2.phiY (h.f (i1, y1)) j1) * h.unit i1 j1 y1) ∧
        ((h.unit i2 j2 y2)⁻¹ * O1'.u1Shift i1 i2 y1 + h.shift i2 j2 y2 =
          (O2.cY j1 j2 (atlasCoord O2.phiY (h.f (i1, y1)) j1))⁻¹ * h.shift i1 j1 y1 +
            O2.u1Shift j1 j2 (atlasCoord O2.phiY (h.f (i1, y1)) j1))
      rw [hCY i1 i2 y1 hS1.1, hSh i1 i2 y1 hS1.1]; exact hC,
    ?_⟩
  filter_upwards [hComp.2.2.2.2.2.2.2.2.2.2.2.2, hQ] with x ⟨r1, r2, hSky⟩ hQx
  refine ⟨r1, r2, fun a b z => ?_⟩
  have h1 := hSky a b z
  refine ⟨(hMpF _ _).mpr (h4hb_mapsTo_congr hAt1 (h4hb_at hO2) (h4hb_same_symm hAt1 (hQx a b z).1)
      (h4hb_same_refl (h4hb_at hO2) ((h4hb_at hO2).2.1 _ _ |>.2 (h4hb_same_symm (h4hb_at hO2) h1.1.choose_spec.2.2).1)) h1.1),
    fun i j hi hy hf hj => ?_⟩
  have hi1 : AtlasInChart O1.OY (O1.Q x a b z) i :=
    (h4hb_same_trans hAt1 (h4hb_same_symm hAt1 (hQx a b z).1) ((hSameIff _ _).mp (h4hb_in_same_coord hi))).1
  have hCoord : atlasCoord O1'.phiY (O1'.Q x a b z) i = atlasCoord O1.phiY (O1.Q x a b z) i := by
    have hEq := (h4hb_same_trans hAt1 (h4hb_same_symm hAt1 (hQx a b z).1) ((hSameIff _ _).mp (h4hb_in_same_coord hi))).2
    exact hEq.symm
  dsimp only [opToCalibratedAffine] at hy hf ⊢
  rw [hCoord] at hy hf ⊢
  rw [(hQx a b z).2 i hi1]
  exact h1.2 i j hi1 hy hf hj

private lemma h4hb_calComp_transfer_tgt {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 O2' : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO2' : IsIndependentOperatorObjectV2 Lam O2')
    (hU : O2'.UY = O2.UY) (hOY : O2'.OY = O2.OY)
    (hPhi : ∀ a b, ∀ y ∈ O2.OY a b, O2'.phiY a b y = O2.phiY a b y)
    (hCY : ∀ a b, ∀ y ∈ O2.OY a b, O2'.cY a b y = O2.cY a b y)
    (hSh : ∀ a b, ∀ y ∈ O2.OY a b, O2'.u1Shift a b y = O2.u1Shift a b y)
    (hAl : ∀ a, ∀ y ∈ O2.UY a, O2'.alphaY a y = O2.alphaY a y)
    (hQ : ∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z,
      AtlasSame O2.OY O2.phiY (O2'.Q x ab1 ab2 z) (O2.Q x ab1 ab2 z) ∧
      ∀ b, AtlasInChart O2.OY (O2.Q x ab1 ab2 z) b → O2'.tau x ab1 ab2 z b = O2.tau x ab1 ab2 z b)
    (hComp : IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h) :
    IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2') h := by
  have hAt1 := h4hb_at hO1; have hAt2 := h4hb_at hO2; have hAt2' := h4hb_at hO2'
  have hSameIff : ∀ p q, AtlasSame O2'.OY O2'.phiY p q ↔ AtlasSame O2.OY O2.phiY p q := fun p q => by
    constructor <;> rintro ⟨h1, h2⟩
    · rw [hOY] at h1; exact ⟨h1, by rw [← hPhi p.1 q.1 p.2 h1]; exact h2⟩
    · exact ⟨by rwa [hOY], by rw [hPhi p.1 q.1 p.2 h1]; exact h2⟩
  have hMpF : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2'.OY O2'.phiY h.Vsrc h.f p q ↔
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p q := fun p q =>
    ⟨fun ⟨r, h1, h2, h3⟩ => ⟨r, h1, h2, (hSameIff _ _).mp h3⟩,
     fun ⟨r, h1, h2, h3⟩ => ⟨r, h1, h2, (hSameIff _ _).mpr h3⟩⟩
  have hMpI : ∀ p q, AtlasMapsTo O2'.OY O2'.phiY O1.OY O1.phiY h.Vtgt h.fInv p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv p q := fun p q =>
    ⟨fun ⟨r, h1, h2, h3⟩ => ⟨r, (hSameIff _ _).mp h1, h2, h3⟩,
     fun ⟨r, h1, h2, h3⟩ => ⟨r, (hSameIff _ _).mpr h1, h2, h3⟩⟩
  refine ⟨hComp.1, hComp.2.1, hComp.2.2.1, hComp.2.2.2.1,
    ⟨fun j => by change IsOpen (h.Vtgt j) ∧ h.Vtgt j ⊆ O2'.UY j; rw [hU]; exact hComp.2.2.2.2.1.1 j,
      fun q ⟨a, b, z, hq⟩ => by
        subst hq; rcases hComp.2.2.2.2.1.2 (O2.Q 0 a b z) ⟨a, b, z, rfl⟩ with ⟨r, hSr, hrV⟩
        exact ⟨r, (hSameIff _ _).mpr (h4hb_same_trans hAt2 (hQ.self_of_nhds a b z).1 hSr), hrV⟩⟩,
    ⟨fun p q hp hq hS => (hSameIff _ _).mpr (hComp.2.2.2.2.2.1.1 p q hp hq hS), fun p hp => by
      rcases hComp.2.2.2.2.2.1.2 p hp with ⟨j, hEv, hDiff⟩
      refine ⟨j, by simpa only [AtlasInChart, opToCalibratedAffine, hOY] using hEv, hDiff.congr_of_eventuallyEq ?_⟩
      filter_upwards [hEv] with w hw
      exact hPhi _ j _ hw⟩,
    ⟨fun p q hp hq hS => hComp.2.2.2.2.2.2.1.1 p q hp hq ((hSameIff _ _).mp hS), hComp.2.2.2.2.2.2.1.2⟩,
    fun p q h1 => (hMpI _ _).mpr (hComp.2.2.2.2.2.2.2.1 p q ((hMpF _ _).mp h1)),
    fun p q h1 => (hMpF _ _).mpr (hComp.2.2.2.2.2.2.2.2.1 p q ((hMpI _ _).mp h1)),
    fun i j => by
      have hD := hComp.2.2.2.2.2.2.2.2.2.1 i j
      simpa only [AtlasInChart, opToCalibratedAffine, hOY] using hD,
    fun i y j hy hj => by
      have hj2 : AtlasInChart O2.OY (h.f (i, y)) j := by change (h.f (i, y)).2 ∈ O2'.OY (h.f (i, y)).1 j at hj; rwa [hOY] at hj
      have hC := hComp.2.2.2.2.2.2.2.2.2.2.1 i y j hy hj2
      refine ⟨hC.1, fun w => ?_⟩
      have hOp := (h4hb_open_atlasIn hAt2 (fun k => (hComp.2.2.2.1.1 k).1) hComp.2.2.2.2.2.1 i j).1
      have hEqF : (fun y' => atlasCoord O2'.phiY (h.f (i, y')) j) =ᶠ[𝓝 y]
          fun y' => atlasCoord O2.phiY (h.f (i, y')) j :=
        Filter.mem_of_superset (hOp.mem_nhds ⟨hy, hj2⟩) fun u ⟨_, hu2⟩ => hPhi _ j _ hu2
      have hEqAt : atlasCoord O2'.phiY (h.f (i, y)) j = atlasCoord O2.phiY (h.f (i, y)) j := hEqF.self_of_nhds
      change O2'.alphaY j (atlasCoord O2'.phiY (h.f (i, y)) j)
          (fderiv ℂ (fun y' => atlasCoord O2'.phiY (h.f (i, y')) j) y w) = h.unit i j y * O1.alphaY i y w
      rw [hEqF.fderiv_eq, hEqAt, hAl j _ (h4hb_in_mem hAt2 hj2).2]; exact hC.2 w,
    fun i1 i2 j1 j2 y1 y2 hy1 hy2 hS hj1 hj2 => by
      have hj1' : AtlasInChart O2.OY (h.f (i1, y1)) j1 := by change (h.f (i1, y1)).2 ∈ O2'.OY _ j1 at hj1; rwa [hOY] at hj1
      have hj2' : AtlasInChart O2.OY (h.f (i2, y2)) j2 := by change (h.f (i2, y2)).2 ∈ O2'.OY _ j2 at hj2; rwa [hOY] at hj2
      have hC := hComp.2.2.2.2.2.2.2.2.2.2.2.1 i1 i2 j1 j2 y1 y2 hy1 hy2 hS hj1' hj2'
      have hCoord : atlasCoord O2'.phiY (h.f (i1, y1)) j1 = atlasCoord O2.phiY (h.f (i1, y1)) j1 := hPhi _ j1 _ hj1'
      have hOv : atlasCoord O2.phiY (h.f (i1, y1)) j1 ∈ O2.OY j1 j2 :=
        (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 (h4hb_in_same_coord hj1'))
          (h4hb_same_trans hAt2 (hComp.2.2.2.2.2.1.1 _ _ hy1 hy2 hS) (h4hb_in_same_coord hj2'))).1
      change (h.unit i2 j2 y2 * O1.cY i1 i2 y1 = O2'.cY j1 j2 (atlasCoord O2'.phiY (h.f (i1, y1)) j1) * h.unit i1 j1 y1) ∧
        ((h.unit i2 j2 y2)⁻¹ * O1.u1Shift i1 i2 y1 + h.shift i2 j2 y2 =
          (O2'.cY j1 j2 (atlasCoord O2'.phiY (h.f (i1, y1)) j1))⁻¹ * h.shift i1 j1 y1 +
            O2'.u1Shift j1 j2 (atlasCoord O2'.phiY (h.f (i1, y1)) j1))
      rw [hCoord, hCY j1 j2 _ hOv, hSh j1 j2 _ hOv]; exact hC,
    ?_⟩
  have hEvQ : ∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z,
      AtlasSame O2.OY O2.phiY (O2'.Q (h.base x) ab1 ab2 z) (O2.Q (h.base x) ab1 ab2 z) ∧
      ∀ b, AtlasInChart O2.OY (O2.Q (h.base x) ab1 ab2 z) b →
        O2'.tau (h.base x) ab1 ab2 z b = O2.tau (h.base x) ab1 ab2 z b := by
    have hB0' : Filter.Tendsto h.base (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
      have hC0 : Filter.Tendsto h.base (𝓝 (0 : MPt)) (𝓝 (h.base 0)) := hComp.1.continuousAt
      rwa [hComp.2.1] at hC0
    exact hB0'.eventually hQ
  filter_upwards [hComp.2.2.2.2.2.2.2.2.2.2.2.2, hEvQ] with x ⟨r1, r2, hSky⟩ hQx
  refine ⟨r1, r2, fun a b z => ?_⟩
  have h1 := hSky a b z
  set a' := (r1 a z.1).1; set b' := (r2 b z.2).1; set z' := ((r1 a z.1).2, (r2 b z.2).2)
  refine ⟨(hMpF _ _).mpr (h4hb_mapsTo_congr hAt1 hAt2
      (h4hb_same_refl hAt1 ((hAt1.2.1 _ _).2 h1.1.choose_spec.1.1))
      (h4hb_same_symm hAt2 (hQx a' b' z').1) h1.1),
    fun i j hi hy hf hj => ?_⟩
  have hj2 : AtlasInChart O2.OY (O2.Q (h.base x) a' b' z') j :=
    (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 (hQx a' b' z').1) ((hSameIff _ _).mp (h4hb_in_same_coord hj))).1
  dsimp only [opToCalibratedAffine]
  rw [(hQx a' b' z').2 j hj2]
  exact h1.2 i j hi hy (by change (h.f (i, atlasCoord O1.phiY (O1.Q x a b z) i)).2 ∈ O2'.OY _ j at hf; rwa [hOY] at hf) hj2

private lemma h4hb_ref_shift_zero_from {Lam : ℂ} {ι α : Type} [Fintype α]
    (hA1 : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple α}
    {ref : α → ι} {h_from : CalibratedAffineHom α ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hO' : IsIndependentOperatorObjectV2 Lam O')
    (hRef : IsOpFiniteRefinementV2 O O' ref)
    (hFromV : h_from.Vsrc = O'.UY) (hFromF : h_from.f = fun p => (ref p.1, p.2))
    (hFromC : IsCalibratedAffineComparison (opToCalibratedAffine O') (opToCalibratedAffine O) h_from) :
    ∃ W : α → Set P9Pt,
      IsAtlasNbhd O'.UY O'.OY O'.phiY W {p | ∃ a b z, p = O'.Q 0 a b z} ∧
      (∀ ab1 ab2 z a, AtlasInChart O'.OY (O'.Q 0 ab1 ab2 z) a →
        atlasCoord O'.phiY (O'.Q 0 ab1 ab2 z) a ∈ W a) ∧
      ∀ a y i, y ∈ W a → AtlasInChart O.OY (ref a, y) i →
        h_from.unit a i y = O.cY (ref a) i y ∧ h_from.shift a i y = O.u1Shift (ref a) i y := by
  have hAt := h4hb_at hO; have hAt' := h4hb_at hO'
  have hLb := h4hb_lb hO; have hLb' := h4hb_lb hO'
  -- On O'.UY a, Ψ a y := h_from.shift a (ref a) y is holomorphic and transforms by (O'.cY a1 a2)⁻¹
  let Ψ : α → P9Pt → ℂ := fun a y => h_from.shift a (ref a) y
  have hU1 : ∀ a y, y ∈ O'.UY a → h_from.unit a (ref a) y = 1 :=
    fun a y hy => hA1.2.2.2.2.2.1.1 hO hO' hRef hFromV hFromF hFromC hy
  have hUany : ∀ a y i, y ∈ O'.UY a → AtlasInChart O.OY (ref a, y) i → h_from.unit a i y = O.cY (ref a) i y := by
    intro a y i hy hi
    have hCoc := (hFromC.2.2.2.2.2.2.2.2.2.2.2.1 a a (ref a) i y y (by rwa [hFromV]) (by rwa [hFromV])
      (h4hb_same_refl hAt' hy) (by rw [hFromF]; exact (h4hb_same_refl hAt ((hRef.1 a).2.1 hy)).1)
      (by rw [hFromF]; exact hi)).1
    change h_from.unit a i y * O'.cY a a y = O.cY (ref a) i (atlasCoord O.phiY (h_from.f (a, y)) (ref a)) * h_from.unit a (ref a) y at hCoc
    rw [hFromF, atlasCoord, (hAt.2.2.1 (ref a)).2 y ((hRef.1 a).2.1 hy), hU1 a y hy, (hLb'.2.1 a y hy), mul_one, mul_one] at hCoc
    exact hCoc
  have hPsiD : ∀ a, DifferentiableOn ℂ (Ψ a) (O'.UY a) := fun a =>
    (hFromC.2.2.2.2.2.2.2.2.2.1 a (ref a)).2.mono fun y hy =>
      ⟨by rwa [hFromV], by rw [hFromF]; exact (h4hb_same_refl hAt ((hRef.1 a).2.1 hy)).1⟩
  have hPsiTr : ∀ a1 a2 y, y ∈ O'.OY a1 a2 → Ψ a2 (O'.phiY a1 a2 y) = (O'.cY a1 a2 y)⁻¹ * Ψ a1 y := by
    intro a1 a2 y hy
    have hy1 := (hAt'.2.1 a1 a2).2 hy
    have hy2 := (hAt'.2.1 a2 a1).2 (hAt'.2.2.2.2.1 a1 a2 hy)
    have hCoc := (hFromC.2.2.2.2.2.2.2.2.2.2.2.1 a1 a2 (ref a1) (ref a2) y (O'.phiY a1 a2 y)
      (by rwa [hFromV]) (by rwa [hFromV]) ⟨hy, rfl⟩
      (by rw [hFromF]; exact (h4hb_same_refl hAt ((hRef.1 a1).2.1 hy1)).1)
      (by rw [hFromF]; exact (h4hb_same_refl hAt ((hRef.1 a2).2.1 hy2)).1)).2
    have hRefD := hRef.2.2.2.2.2.2.1 a1 a2 y hy
    change (h_from.unit a2 (ref a2) (O'.phiY a1 a2 y))⁻¹ * O'.u1Shift a1 a2 y + h_from.shift a2 (ref a2) (O'.phiY a1 a2 y) =
      (O.cY (ref a1) (ref a2) (atlasCoord O.phiY (h_from.f (a1, y)) (ref a1)))⁻¹ * h_from.shift a1 (ref a1) y +
        O.u1Shift (ref a1) (ref a2) (atlasCoord O.phiY (h_from.f (a1, y)) (ref a1)) at hCoc
    rw [hFromF, atlasCoord, (hAt.2.2.1 (ref a1)).2 y ((hRef.1 a1).2.1 hy1), hU1 a2 _ hy2,
      ← hRefD.2.1, ← hRefD.2.2, inv_one, one_mul] at hCoc
    change h_from.shift a2 (ref a2) (O'.phiY a1 a2 y) = (O'.cY a1 a2 y)⁻¹ * h_from.shift a1 (ref a1) y
    linear_combination hCoc
  -- Vanishing on O'.Q x near 0 via hC2a.1.2.2 (exact H^0(P1xP1, O(-1,-1)) = 0)
  have hZeroSky : ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (a : α),
      AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a → Ψ a (atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) = 0 := by
    rcases (h4hb_cal hO').1.2.2.1 with ⟨W1, hW1n, hQ1hol⟩
    filter_upwards [hW1n, (h4hb_cal hO').1.2.2.2] with x hxW1 hSkyx
    rcases hSkyx.2.2.2.1 with ⟨σ, hσSec, hσNz⟩
    have hCovX : ∀ a b z, ∃ k, AtlasInChart O'.OY (O'.Q x a b z) k := fun a b z =>
      let ⟨k, hkEv, _⟩ := hQ1hol a b (x, z) ⟨hxW1, Set.mem_univ _⟩; ⟨k, hkEv.self_of_nhds⟩
    let F : Bool → Bool → ℂ × ℂ → ℂ := fun a b z =>
      let k := (hCovX a b z).choose
      Ψ k (atlasCoord O'.phiY (O'.Q x a b z) k) * σ a b z k
    have hF_eval : ∀ a b z k, AtlasInChart O'.OY (O'.Q x a b z) k →
        F a b z = Ψ k (atlasCoord O'.phiY (O'.Q x a b z) k) * σ a b z k := by
      intro a b z k hk
      let k0 := (hCovX a b z).choose
      have hk0 : AtlasInChart O'.OY (O'.Q x a b z) k0 := (hCovX a b z).choose_spec
      have hS0k := h4hb_same_trans hAt' (h4hb_same_symm hAt' (h4hb_in_same_coord hk0)) (h4hb_in_same_coord hk)
      have hTrans := hPsiTr k0 k _ hS0k.1
      rw [hS0k.2] at hTrans
      have hSig := hσSec.2.1 a b z k0 k hk0 hk
      have hcne : O'.cY k0 k (atlasCoord O'.phiY (O'.Q x a b z) k0) ≠ 0 := h4hb_c_ne hAt' hLb' hS0k.1
      change Ψ k0 (atlasCoord O'.phiY (O'.Q x a b z) k0) * σ a b z k0 =
        Ψ k (atlasCoord O'.phiY (O'.Q x a b z) k) * σ a b z k
      change σ a b z k = O'.cY k0 k (atlasCoord O'.phiY (O'.Q x a b z) k0) * σ a b z k0 at hSig
      rw [hTrans, hSig]
      calc Ψ k0 (atlasCoord O'.phiY (O'.Q x a b z) k0) * σ a b z k0
          = ((O'.cY k0 k (atlasCoord O'.phiY (O'.Q x a b z) k0))⁻¹ *
              O'.cY k0 k (atlasCoord O'.phiY (O'.Q x a b z) k0)) *
            (Ψ k0 (atlasCoord O'.phiY (O'.Q x a b z) k0) * σ a b z k0) := by rw [inv_mul_cancel₀ hcne, one_mul]
        _ = _ := by ring
    have hF_diff : ∀ a b, Differentiable ℂ (F a b) := fun a b z => by
      rcases hCovX a b z with ⟨k, hk⟩
      rcases hQ1hol a b (x, z) ⟨hxW1, Set.mem_univ _⟩ with ⟨k1, hk1Ev, hk1D⟩
      have hSk1 := h4hb_same_trans hAt' (h4hb_same_symm hAt' (h4hb_in_same_coord hk1Ev.self_of_nhds)) (h4hb_in_same_coord hk)
      have hDq1 : DifferentiableAt ℂ (fun w => atlasCoord O'.phiY (O'.Q x a b w) k1) z :=
        hk1D.comp z ((differentiableAt_const x).prodMk differentiableAt_id)
      have hDq : DifferentiableAt ℂ (fun w => atlasCoord O'.phiY (O'.Q x a b w) k) z := by
        have hDp : DifferentiableAt ℂ (O'.phiY k1 k) (atlasCoord O'.phiY (O'.Q x a b z) k1) :=
          (hAt'.2.2.2.1 k1 k _ hSk1.1).differentiableAt ((hAt'.2.1 k1 k).1.mem_nhds hSk1.1)
        refine (hDp.comp z hDq1).congr_of_eventuallyEq ?_
        filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hk1Ev,
          hDq1.continuousAt.preimage_mem_nhds ((hAt'.2.1 k1 k).1.mem_nhds hSk1.1)] with w hw1 hw2
        have hS : AtlasSame O'.OY O'.phiY (O'.Q x a b w)
            (k, O'.phiY k1 k (atlasCoord O'.phiY (O'.Q x a b w) k1)) :=
          h4hb_same_trans hAt' (h4hb_in_same_coord hw1) ⟨hw2, rfl⟩
        exact hS.2
      have hDpsi : DifferentiableAt ℂ (Ψ k) (atlasCoord O'.phiY (O'.Q x a b z) k) :=
        (hPsiD k _ (h4hb_in_mem hAt' hk).2).differentiableAt ((hAt'.1 k).mem_nhds (h4hb_in_mem hAt' hk).2)
      have hMemK : {w : ℂ × ℂ | AtlasInChart O'.OY (O'.Q x a b w) k} ∈ 𝓝 z := by
        filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hk1Ev,
          hDq1.continuousAt.preimage_mem_nhds ((hAt'.2.1 k1 k).1.mem_nhds hSk1.1)] with w hw1 hw2
        have hS : AtlasSame O'.OY O'.phiY (O'.Q x a b w)
            (k, O'.phiY k1 k (atlasCoord O'.phiY (O'.Q x a b w) k1)) :=
          h4hb_same_trans hAt' (h4hb_in_same_coord hw1) ⟨hw2, rfl⟩
        exact hS.1
      have hDsig : DifferentiableAt ℂ (fun w => σ a b w k) z := (hσSec.1 a b k z hk).differentiableAt hMemK
      refine ((hDpsi.comp z hDq).mul hDsig).congr_of_eventuallyEq ?_
      filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hk1Ev,
        hDq1.continuousAt.preimage_mem_nhds ((hAt'.2.1 k1 k).1.mem_nhds hSk1.1)] with w hw1 hw2
      have hS : AtlasSame O'.OY O'.phiY (O'.Q x a b w)
          (k, O'.phiY k1 k (atlasCoord O'.phiY (O'.Q x a b w) k1)) :=
        h4hb_same_trans hAt' (h4hb_in_same_coord hw1) ⟨hw2, rfl⟩
      exact hF_eval a b w k hS.1
    have hF_trans : ∀ b (z : ℂ × ℂ), z.1 ≠ 0 → F false b z = z.1⁻¹ * F true b (z.1⁻¹, z.2) := by
      intro b z hz
      rcases hCovX false b z with ⟨k, hk⟩
      have hSt := hSkyx.1 false b z true b (z.1⁻¹, z.2) ⟨Or.inr ⟨by decide, hz, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      have hkt := h4hb_same_trans hAt' (h4hb_same_symm hAt' hSt) (h4hb_in_same_coord hk)
      have hkt_eq : atlasCoord O'.phiY (O'.Q x true b (z.1⁻¹, z.2)) k = atlasCoord O'.phiY (O'.Q x false b z) k := hkt.2
      rw [hF_eval false b z k hk, hF_eval true b (z.1⁻¹, z.2) k hkt.1, hkt_eq, hσSec.2.2.1 b z k hz hk hkt.1]
      simp; ring
    have hF_zero : ∀ a b z, F a b z = 0 := fun a b z => by
      have hZF : ∀ w : ℂ, F false b (w, z.2) = 0 := fun w =>
        sq_eq_zero_iff.mp (hC2a.1.2.2 (fun t => (F false b (t, z.2)) ^ 2) (fun t => -(F true b (t, z.2)) ^ 2)
          (((hF_diff false b).comp (differentiable_id.prodMk (differentiable_const z.2))).pow 2)
          ((((hF_diff true b).comp (differentiable_id.prodMk (differentiable_const z.2))).pow 2).neg)
          (fun t ht => by rw [hF_trans b (t, z.2) ht]; field_simp [ht]) w)
      cases a
      · exact hZF z.1
      · exact sq_eq_zero_iff.mp (hC2a.1.2.2 (fun t => (F true b (t, z.2)) ^ 2) (fun t => -(F false b (t, z.2)) ^ 2)
          (((hF_diff true b).comp (differentiable_id.prodMk (differentiable_const z.2))).pow 2)
          ((((hF_diff false b).comp (differentiable_id.prodMk (differentiable_const z.2))).pow 2).neg)
          (fun t ht => by
            have h1 := hF_trans b (t⁻¹, z.2) (inv_ne_zero ht); simp only [inv_inv] at h1
            have h2 : F true b (t, z.2) = t⁻¹ * F false b (t⁻¹, z.2) := by rw [h1]; field_simp [ht]
            rw [h2]; field_simp [ht]) z.1)
    intro a b z k hk
    have h0 := hF_zero a b z; rw [hF_eval a b z k hk] at h0
    exact (mul_eq_zero.mp h0).resolve_right (hσNz a b z k hk)
  -- Upgrade vanishing on O'.Q x near 0 to an open nbhd W of O'.Q 0 via h4hb_sky_submersion_nbhd
  let W : α → Set P9Pt := fun a => interior {y ∈ O'.UY a | Ψ a y = 0}
  have hWall : ∀ ab1 ab2 z a, AtlasInChart O'.OY (O'.Q 0 ab1 ab2 z) a →
      atlasCoord O'.phiY (O'.Q 0 ab1 ab2 z) a ∈ W a := by
    intro ab1 ab2 z a ha; rw [mem_interior_iff_mem_nhds]
    have hSubm := hA1.2.2.2.2.2.1.2.2.2.2 hO' (h4hb_localSky0 hO') ha hZeroSky
    filter_upwards [(hAt'.1 a).mem_nhds (h4hb_in_mem hAt' ha).2, hSubm] with y hy ⟨x, hxZ, z', ha', hEq⟩
    exact ⟨hy, hEq ▸ hxZ ab1 ab2 z' a ha'⟩
  refine ⟨W, ⟨fun a => ⟨isOpen_interior, interior_subset.trans fun _ h => h.1⟩, fun p ⟨ab1, ab2, z, hp⟩ => ?_⟩, hWall, ?_⟩
  · subst hp
    rcases (hRef.2.2.2.2.1.self_of_nhds ab1 ab2 z).1 with ⟨a, ha, _⟩
    exact ⟨(a, atlasCoord O'.phiY (O'.Q 0 ab1 ab2 z) a), h4hb_in_same_coord ha, hWall ab1 ab2 z a ha⟩
  · intro a y i hyW hi
    have hy : y ∈ O'.UY a := (interior_subset hyW).1
    have hPsi0 : Ψ a y = 0 := (interior_subset hyW).2
    refine ⟨hUany a y i hy hi, ?_⟩
    have hCoc := (hFromC.2.2.2.2.2.2.2.2.2.2.2.1 a a (ref a) i y y (by rwa [hFromV]) (by rwa [hFromV])
      (h4hb_same_refl hAt' hy) (by rw [hFromF]; exact (h4hb_same_refl hAt ((hRef.1 a).2.1 hy)).1)
      (by rw [hFromF]; exact hi)).2
    have hTor' := (h4hb_cal hO').2.2.2.1
    change (h_from.unit a i y)⁻¹ * O'.u1Shift a a y + h_from.shift a i y =
      (O.cY (ref a) i (atlasCoord O.phiY (h_from.f (a, y)) (ref a)))⁻¹ * h_from.shift a (ref a) y +
        O.u1Shift (ref a) i (atlasCoord O.phiY (h_from.f (a, y)) (ref a)) at hCoc
    have hU1z : O'.u1Shift a a y = 0 := hTor'.2.1 a y hy
    rw [hFromF, atlasCoord, (hAt.2.2.1 (ref a)).2 y ((hRef.1 a).2.1 hy),
      show h_from.shift a (ref a) y = 0 from hPsi0, hU1z,
      mul_zero, zero_add, mul_zero, zero_add] at hCoc
    exact hCoc

private lemma h4hb_anchored_std {Lam : ℂ} {ι α α₀ ν : Type} [Fintype α] [Fintype α₀] [Fintype ν]
    (hRetRoot : T_h_4c2c_moving_retained_incidence_root_atlas_v1)
    {O : IndependentOperatorTuple ι} {x : MPt} {ref : ν → ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hSky : h4HasLocalSkyModuleDataV1 O x)
    (old : H4OriginalRootAtEndpointV1 (α := α₀) O x)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := ν × α₀) (fun _ => O) (fun _ => x)
      (fun _ i q => (∃ n, ref n = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O.modDom x i))
    (hAnc : h4AnchoredEndpointRootV1 (C := old) ref C)
    {O' : IndependentOperatorTuple α} {keep' : MPt → α → H3ModQ → Prop} {β : Type} [Fintype β]
    (N : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O') (fun _ => x) keep')
    (oldN : β → ν × α₀) (hSame : h4SameOriginalRootSliceV1 C N oldN) :
    h4RootSliceStandardAtV1 N := by
  rcases hRetRoot ref (fun _ => x) old.atlas rfl hO hSky old.standard old.rootAnalytic old.canonical old.canonicalBase
    (fun n q _ => by
      have h1 := old.cover (O.modPatch (ref n)).1 (O.modPatch (ref n)).2 (q 0, q 1)
      rcases h1 with ⟨a, z, hXa, hzV, hSameP⟩
      exact ⟨a, z, hXa, hzV, hSameP⟩) with ⟨N0, _, hV0, hX0, _, _, hStd0, _, hStdProp⟩
  intro b _ W hWo hWsub
  rcases hOb : oldN b with ⟨n, a⟩
  have h0X : (0 : MPt) ∈ C.X (n, a) := hOb ▸ (hSame.1 b).1
  have hSubC : W ⊆ C.V (n, a) := hWsub.trans (hOb ▸ (hSame.1 b).2)
  have hVeq : N0.V (n, a) = C.V (n, a) := by rw [hV0 n a, hAnc.2.1 n a]; rfl
  have h0X0 : (0 : MPt) ∈ N0.X (n, a) := by
    rw [hX0 n a, hVeq, ← hAnc.2.2.1 n a 0]; exact h0X
  have hStdEq : N.standard b x = N0.standard (n, a) 0 := by
    rw [hSame.2.1 b x, hOb]; funext v d q t
    rw [hAnc.2.2.2.2.2.1 n a 0 v d q t, hStd0 n a 0 v d q t]
  rw [hStdEq]
  exact hStdProp n a 0 h0X0 W hWo (by rwa [hVeq])

private lemma h4hb_sameSlice_comp {ι κ μ α β γ : Type} [Fintype κ] [Fintype μ] [Fintype α] [Fintype β] [Fintype γ]
    {O : IndependentOperatorTuple ι} {R1 : IndependentOperatorTuple κ} {R2 : IndependentOperatorTuple μ}
    {x : MPt} {r0 : MPt → ι → H3ModQ → Prop} {r1 : MPt → κ → H3ModQ → Prop} {r2 : MPt → μ → H3ModQ → Prop}
    {C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) r0}
    {N1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => R1) (fun _ => x) r1}
    {N2 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R2) (fun _ => x) r2}
    {old1 : β → α} {old2 : γ → β}
    {ref2 : μ → κ}
    (hRef2 : IsOpFiniteRefinementV2 R1 R2 ref2) (hNear2 : h4IsOpRefinementNear R1 R2 ref2 x)
    (hIdx2 : ∀ c, N1.index (old2 c) = ref2 (N2.index c))
    (h1 : h4SameOriginalRootSliceV1 C N1 old1) (h2 : h4SameOriginalRootSliceV1 N1 N2 old2) :
    h4SameOriginalRootSliceV1 C N2 (old1 ∘ old2) := by
  refine ⟨fun c => ⟨(h1.1 (old2 c)).1, (h2.1 c).2.trans (h1.1 (old2 c)).2⟩,
    fun c s => (h2.2.1 c s).trans (h1.2.1 (old2 c) 0),
    fun c s q => (h2.2.2.1 c s q).trans (h1.2.2.1 (old2 c) 0 q),
    fun c s => (h2.2.2.2.1 c s).trans (h1.2.2.2.1 (old2 c) 0),
    fun c s hs p hp => ?_⟩
  rcases h2.2.2.2.2 c s hs p hp with ⟨hs1, hp1, e2, hAng2, hFwd2, hBwd2⟩
  rcases h1.2.2.2.2 (old2 c) 0 hs1 p hp1 with ⟨hs0, hp0, e1, hAng1, hFwd1, hBwd1⟩
  refine ⟨hs0, hp0, e2.trans e1, fun v => (hAng2 v).trans (hAng1 (e2 v)), fun v => ?_, fun v => ?_⟩
  · rcases hFwd2 v with ⟨L1, hE2⟩
    rcases hFwd1 ⟨v.U, v.W, L1, v.at_point, v.rep⟩ with ⟨L0, hE1⟩
    exact ⟨L0, by change e1 (e2 (Quot.mk _ v)) = _; rw [hE2, hE1]⟩
  · rcases hBwd1 v with ⟨L1, hW1, hv1, hE1⟩
    rcases hBwd2 ⟨v.U ∩ R1.UOp (N1.index (old2 c)), v.W ∩ R1.modDom x (N1.index (old2 c)), L1, hW1, ⟨v.rep.val, hv1⟩⟩
      with ⟨L2, hW2, hv2, hE2⟩
    have hUeq : (v.U ∩ R1.UOp (N1.index (old2 c))) ∩ R2.UOp (N2.index c) = v.U ∩ R2.UOp (N2.index c) := by
      ext q; simp only [Set.mem_inter_iff]; constructor
      · rintro ⟨⟨hU, _⟩, hR⟩; exact ⟨hU, hR⟩
      · rintro ⟨hU, hR⟩; exact ⟨⟨hU, hIdx2 c ▸ (hRef2.1 (N2.index c)).2.2 hR⟩, hR⟩
    have hWeq : (v.W ∩ R1.modDom x (N1.index (old2 c))) ∩ R2.modDom x (N2.index c) = v.W ∩ R2.modDom x (N2.index c) := by
      ext q; simp only [Set.mem_inter_iff]; constructor
      · rintro ⟨⟨hW, _⟩, hR⟩; exact ⟨hW, hR⟩
      · rintro ⟨hW, hR⟩; exact ⟨⟨hW, hIdx2 c ▸ hNear2.self_of_nhds.2.2.1 (N2.index c) hR⟩, hR⟩
    have hTransRep : ∀ {U1 U2 : Set F1PhasePt} {W1 W2 : Set ((ℂ × ℂ) × ℂ)}
        (eU : U1 = U2) (eW : W1 = W2)
        (L : OpModDomLiftsInto R2 x (N2.index c) U1 W1) (hW : p ∈ W1) (hv : opModIsAnalytic 0 W1 v.rep.val),
        (Quot.mk H1RootGermRelV1 ⟨U1, W1, L, hW, ⟨v.rep.val, hv⟩⟩ : H1RootGermV1 R2 x (N2.index c) p) =
        Quot.mk H1RootGermRelV1 ⟨U2, W2, eU ▸ eW ▸ L, eW ▸ hW, ⟨v.rep.val, eW ▸ hv⟩⟩ := by
      rintro _ _ _ _ rfl rfl _ _ _; rfl
    refine ⟨hUeq ▸ hWeq ▸ L2, hWeq ▸ hW2, hWeq ▸ hv2, ?_⟩
    change e2.symm (e1.symm (Quot.mk _ v)) = _
    rw [hE1, hE2]
    exact hTransRep hUeq hWeq L2 hW2 hv2

private lemma h4hb_mod_phase_open {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hSky : h4HasLocalSkyModuleDataV1 O x)
    {i : ι} {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U) (hUsub : U ⊆ O.UOp i)
    {pt : (ℂ × ℂ) × ℂ} (hpt : pt ∈ O.modDom x i)
    (hLift : f1ContactToPhase (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 pt.1) i) pt.2 ∈ U) :
    ∃ W : Set ((ℂ × ℂ) × ℂ), pt ∈ W ∧ OpModDomLiftsInto O x i U W := by
  rcases hSky with ⟨Wx, hWxn, _, hQhol, hQat⟩
  have hAt := h4hb_at hO; have hMod := (hQat x (mem_of_mem_nhds hWxn)).2.2
  have hi : AtlasInChart O.OY (O.Q x (O.modPatch i).1 (O.modPatch i).2 pt.1) i := ((hMod.2.1 i pt.1 pt.2).mp hpt).2
  have ht0 : pt.2 ≠ 0 := ((hMod.2.1 i pt.1 pt.2).mp hpt).1
  rcases hQhol (O.modPatch i).1 (O.modPatch i).2 (x, pt.1) ⟨mem_of_mem_nhds hWxn, Set.mem_univ _⟩ with ⟨k, hkEv, hkD⟩
  have hki := (h4hb_same_trans hAt (h4hb_same_symm hAt (h4hb_in_same_coord hkEv.self_of_nhds)) (h4hb_in_same_coord hi)).1
  have hContQ : ContinuousAt (fun w => atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 w) i) pt.1 := by
    have hD1 : ContinuousAt (fun w => atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 w) k) pt.1 :=
      hkD.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    have hCp : ContinuousAt (O.phiY k i) (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 pt.1) k) :=
      (hAt.2.2.2.1 k i).continuousOn.continuousAt ((hAt.2.1 k i).1.mem_nhds hki)
    have hComp : ContinuousAt (fun w => O.phiY k i (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 w) k)) pt.1 :=
      ContinuousAt.comp (g := O.phiY k i) (f := fun w => atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 w) k) hCp hD1
    refine hComp.congr ?_
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hkEv,
      hD1.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki)] with w hw1 hw2
    have hS : AtlasSame O.OY O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 w)
        (i, O.phiY k i (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 w) k)) :=
      h4hb_same_trans hAt (h4hb_in_same_coord hw1) ⟨hw2, rfl⟩
    exact hS.2.symm
  have hL1 : f1ContactToPhase (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 pt.1) i) 1 ∈ U := by
    have h := hUc _ hLift pt.2⁻¹ (inv_ne_zero ht0)
    rw [← h4hb_c2p_smul, inv_mul_cancel₀ ht0] at h; exact h
  have hContL : ContinuousAt (fun w => f1ContactToPhase (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 w) i) 1) pt.1 :=
    (h4hb_c2p_cont.continuousAt.comp (hContQ.prodMk continuousAt_const))
  have hEv : ∀ᶠ w in 𝓝 pt.1, AtlasInChart O.OY (O.Q x (O.modPatch i).1 (O.modPatch i).2 w) i ∧
      f1ContactToPhase (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 w) i) 1 ∈ U := by
    have hIn : ∀ᶠ w in 𝓝 pt.1, AtlasInChart O.OY (O.Q x (O.modPatch i).1 (O.modPatch i).2 w) i := by
      filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hkEv,
        (hkD.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki)]
        with w hw1 hw2
      have hS : AtlasSame O.OY O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 w)
          (i, O.phiY k i (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 w) k)) :=
        h4hb_same_trans hAt (h4hb_in_same_coord hw1) ⟨hw2, rfl⟩
      exact hS.1
    exact hIn.and (hContL.preimage_mem_nhds (hUo.mem_nhds hL1))
  rcases mem_nhds_iff.mp hEv with ⟨V, hVsub, hVo, hptV⟩
  let W : Set ((ℂ × ℂ) × ℂ) := V ×ˢ {t : ℂ | t ≠ 0}
  refine ⟨W, ⟨hptV, ht0⟩, hUo, hUc, hUsub, hVo.prod isOpen_ne,
    fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩,
    fun p hp => (hMod.2.1 i p.1 p.2).mpr ⟨hp.2, (hVsub hp.1).1⟩,
    fun p hp => ⟨(hVsub hp.1).1, by
      have h := hUc _ (hVsub hp.1).2 p.2 hp.2
      rw [← h4hb_c2p_smul, mul_one] at h; exact h⟩⟩

private lemma h4hb_opModIsAnalytic_mono {d : ℤ} {W W' : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hW'o : IsOpen W') (hW'c : ∀ pt ∈ W', pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W')
    (hSub : W' ⊆ W) (hv : opModIsAnalytic d W v) : opModIsAnalytic d W' v := by
  have hSubH : opModToH3Set W' ⊆ opModToH3Set W := fun qt hqt => hSub hqt
  have hCont : Continuous (fun qt : H3ModPt => ((qt.1 0, qt.1 1), qt.2)) :=
    ((continuous_apply 0).comp continuous_fst |>.prodMk ((continuous_apply 1).comp continuous_fst)).prodMk continuous_snd
  refine ⟨fun r hr pt hpt => hv.1 r hr pt (hSub hpt),
    hW'o.preimage hCont,
    fun qt hqt c hc => (hW'c _ hqt).2 c hc,
    fun qt hqt => (hW'c _ hqt).1,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hSubH, fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hSubH hqt) c hc⟩,
    fun K hK hKsub => hv.2.2.2.2.2 K hK (hKsub.trans hSubH)⟩

private lemma h4hb_anchor_angular_ratio {Lam : ℂ} {ι α₀ ν₁ κ₁ κ₂ γ₁ γ₂ : Type}
    [Fintype α₀] [Fintype ν₁] [Fintype κ₁] [Fintype κ₂] [Fintype γ₁] [Fintype γ₂]
    {O : IndependentOperatorTuple ι} {O1 : IndependentOperatorTuple κ₁} {O2 : IndependentOperatorTuple κ₂}
    {x : MPt} {r1' : ν₁ → ι} {r1 : κ₁ → ι} {r2 : κ₂ → ι}
    {keep1 : MPt → κ₁ → H3ModQ → Prop} {keep2 : MPt → κ₂ → H3ModQ → Prop}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hSky : h4HasLocalSkyModuleDataV1 O x)
    (old : H4OriginalRootAtEndpointV1 (α := α₀) O x)
    {C1 : H1SlitProjectiveCalibrationAtlasV1 (α := ν₁ × α₀) (fun _ => O) (fun _ => x)
      (fun _ i q => (∃ n, r1' n = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O.modDom x i)}
    {C2 : H1SlitProjectiveCalibrationAtlasV1 (α := κ₂ × α₀) (fun _ => O) (fun _ => x)
      (fun _ i q => (∃ b, r2 b = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O.modDom x i)}
    {N1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ => O1) (fun _ => x) keep1}
    {N2 : H1SlitProjectiveCalibrationAtlasV1 (α := γ₂) (fun _ => O2) (fun _ => x) keep2}
    (hAnc1 : h4AnchoredEndpointRootV1 (C := old) r1' C1)
    {old1 : γ₁ → ν₁ × α₀} (hSame1 : h4SameOriginalRootSliceV1 C1 N1 old1)
    (hIdx1 : ∀ a, C1.index (old1 a) = r1 (N1.index a))
    (hAnc2 : h4AnchoredEndpointRootV1 (C := old) r2 C2)
    {old2 : γ₂ → κ₂ × α₀} (hSame2 : h4SameOriginalRootSliceV1 C2 N2 old2)
    (hIdx2 : ∀ b, C2.index (old2 b) = r2 (N2.index b))
    {a1 : γ₁} {a2 : γ₂} (ha1 : x ∈ N1.X a1) (ha2 : x ∈ N2.X a2)
    {p1 p2 : (ℂ × ℂ) × ℂ} (hp1 : p1 ∈ h1SymbolCone (N1.V a1)) (hp2 : p2 ∈ h1SymbolCone (N2.V a2))
    (hpEq : p1p1Coord (O.modPatch (r2 (N2.index a2))) (O.modPatch (r1 (N1.index a1))) p2.1 = p1.1 ∧ p2.2 = p1.2)
    (w1 : H1RootGermRepV1 O1 x (N1.index a1) p1) (w2 : H1RootGermRepV1 O2 x (N2.index a2) p2)
    (hTau : ∃ W_ov, IsOpen W_ov ∧ (∀ pt ∈ W_ov, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_ov) ∧
      p2 ∈ W_ov ∧ W_ov ⊆ w2.W ∧ W_ov ⊆ opModDomOv O x (r2 (N2.index a2)) (r1 (N1.index a1)) ∧
      (∀ pt ∈ W_ov, (p1p1Coord (O.modPatch (r2 (N2.index a2))) (O.modPatch (r1 (N1.index a1))) pt.1, pt.2) ∈ w1.W) ∧
      opModEqOn W_ov w2.rep.val (O.tauMod x (r2 (N2.index a2)) (r1 (N1.index a1)) w1.rep.val)) :
    h1GermAngularReadV1 (N2.line a2) x ha2 p2 hp2 (Quot.mk _ w2) =
      O.rootTrans (r2 (N2.index a2)) (r1 (N1.index a1)) x
        (O.modPatch (r2 (N2.index a2))).1 (O.modPatch (r2 (N2.index a2))).2 p2.1 *
      h1GermAngularReadV1 (N1.line a1) x ha1 p1 hp1 (Quot.mk _ w1) := by
  have hData := hSky.choose_spec.2.2.2 x (mem_of_mem_nhds hSky.choose_spec.1)
  have hMod := hData.2.2; have hPh := hData.2.1; have hSkyAt := hData.1; have hAt := h4hb_at hO
  set n1 := (old1 a1).1; set b1 := (old1 a1).2
  set n2 := (old2 a2).1; set b2 := (old2 a2).2
  set i1 := C1.index (n1, b1); set i2 := C2.index (n2, b2)
  set k1 := old.atlas.index b1; set k2 := old.atlas.index b2
  have hi1_eq : i1 = r1 (N1.index a1) := hIdx1 a1
  have hi2_eq : i2 = r2 (N2.index a2) := hIdx2 a2
  have hr1_eq : r1' n1 = i1 := (hAnc1.1 n1 b1).symm
  have hr2_eq : r2 n2 = i2 := (hAnc2.1 n2 b2).symm
  -- Lift w1 to C1 and w2 to C2 via hSame1, hSame2
  rcases hSame1.2.2.2.2 a1 x ha1 p1 hp1 with ⟨hs1, hp1C, e1, hAng1, hFwd1, _⟩
  rcases hFwd1 w1 with ⟨L1_O, hE1⟩
  let w1O : H1RootGermRepV1 O x i1 p1 := ⟨w1.U, w1.W, L1_O, w1.at_point, w1.rep⟩
  have hR1 : h1GermAngularReadV1 (N1.line a1) x ha1 p1 hp1 (Quot.mk _ w1) =
      h1GermAngularReadV1 (C1.line (n1, b1)) 0 hs1 p1 hp1C (Quot.mk _ w1O) := by
    rw [hAng1, hE1]
  rcases hSame2.2.2.2.2 a2 x ha2 p2 hp2 with ⟨hs2, hp2C, e2, hAng2, hFwd2, _⟩
  rcases hFwd2 w2 with ⟨L2_O, hE2⟩
  let w2O : H1RootGermRepV1 O x i2 p2 := ⟨w2.U, w2.W, L2_O, w2.at_point, w2.rep⟩
  have hR2 : h1GermAngularReadV1 (N2.line a2) x ha2 p2 hp2 (Quot.mk _ w2) =
      h1GermAngularReadV1 (C2.line (n2, b2)) 0 hs2 p2 hp2C (Quot.mk _ w2O) := by
    rw [hAng2, hE2]
  -- Extract conic open points q1 in old.atlas.V b1 and q2 in old.atlas.V b2
  have hX1 : (0 : MPt) ∈ old.atlas.X b1 := ((hAnc1.2.2.1 n1 b1 0).mp hs1).1
  have hX2 : (0 : MPt) ∈ old.atlas.X b2 := ((hAnc2.2.2.1 n2 b2 0).mp hs2).1
  have hp1V : h1ProjectiveAngleV1 p1 ∈ C1.V (n1, b1) := hp1C.1
  rw [hAnc1.2.1 n1 b1, hr1_eq] at hp1V
  have hp2V : h1ProjectiveAngleV1 p2 ∈ C2.V (n2, b2) := hp2C.1
  rw [hAnc2.2.1 n2 b2, hr2_eq] at hp2V
  let q1 : (ℂ × ℂ) × ℂ := (p1p1Coord (O.modPatch i1) (O.modPatch k1) p1.1, p1.2)
  let q2 : (ℂ × ℂ) × ℂ := (p1p1Coord (O.modPatch i2) (O.modPatch k2) p2.1, p2.2)
  have hq1C : q1 ∈ h1SymbolCone (old.atlas.V b1) := ⟨by simpa [q1, h1ProjectiveAngleV1] using hp1V.2, hp1C.2⟩
  have hq2C : q2 ∈ h1SymbolCone (old.atlas.V b2) := ⟨by simpa [q2, h1ProjectiveAngleV1] using hp2V.2, hp2C.2⟩
  -- Build germs v1 = tauMod k1 i1 w1 and v2 = tauMod k2 i2 w2 on small conic open domains
  rcases hTau with ⟨W_ov, hWovo, hWovc, hp2Wov, hWovW2, hWovDom, hWovMap, hTauEq⟩
  rw [← hi1_eq, ← hi2_eq] at hpEq hWovDom hWovMap hTauEq
  have hOv_i1k1 : p1 ∈ opModDomOv O x i1 k1 := by
    have h1 := hp1V.1; simp only [h1ProjectiveAngleV1] at h1
    simpa [mul_one] using h4hb_opModOv_scale hO hMod h1 hp1C.2
  have hOv_i2k2 : p2 ∈ opModDomOv O x i2 k2 := by
    have h1 := hp2V.1; simp only [h1ProjectiveAngleV1] at h1
    simpa [mul_one] using h4hb_opModOv_scale hO hMod h1 hp2C.2
  have hOv_k1i1 : q1 ∈ opModDomOv O x k1 i1 := h4hb_opModOv_symm hO hSky hOv_i1k1
  have hOv_k2i2 : q2 ∈ opModDomOv O x k2 i2 := h4hb_opModOv_symm hO hSky hOv_i2k2
  -- Helper: make conic open neighborhood from open base set V and lift into a conic open U_ph
  have hConicProd : ∀ (i : ι) (pt : (ℂ × ℂ) × ℂ) (S : Set ((ℂ × ℂ) × ℂ)),
      IsOpen S → (∀ p ∈ S, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ S) → pt ∈ S →
      S ⊆ O.modDom x i →
      ∀ (U_ph : Set F1PhasePt), IsOpen U_ph → f1IsConic U_ph → U_ph ⊆ O.UOp i →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 pt.1) i) pt.2 ∈ U_ph →
        ∃ W, pt ∈ W ∧ W ⊆ S ∧ OpModDomLiftsInto O x i U_ph W := by
    intro i pt S hSo hSc hptS hSsub U_ph hUo hUc hUsub hLpt
    rcases h4hb_mod_phase_open hO hSky hUo hUc hUsub (hSsub hptS) hLpt with ⟨W0, hpt0, hL0⟩
    refine ⟨W0 ∩ S, ⟨hpt0, hptS⟩, Set.inter_subset_right, hUo, hUc, hUsub, hL0.2.2.2.1.inter hSo,
      fun p hp => ⟨(hL0.2.2.2.2.1 p hp.1).1, fun c hc => ⟨(hL0.2.2.2.2.1 p hp.1).2 c hc, (hSc p hp.2).2 c hc⟩⟩,
      Set.inter_subset_left.trans hL0.2.2.2.2.2.1, fun p hp => hL0.2.2.2.2.2.2 p hp.1⟩
  -- Build v1 on Wk1 around q1, and relate ang(C1, w1O) = rootTrans i1 k1 * ang(old.atlas, v1)
  rcases old.atlas.lift b1 0 hX1 with ⟨Uk1, hLk1⟩
  have hWk1_open : IsOpen (h1SymbolCone (old.atlas.V b1) ∩ opModDomOv O x k1 i1 ∩
      ((fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch k1) (O.modPatch i1) pt.1, pt.2)) ⁻¹'
        (w1.W ∩ opModDomOv O x i1 k1))) := by
    have hCon : ContinuousOn (fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch k1) (O.modPatch i1) pt.1, pt.2))
        (opModDomOv O x k1 i1) :=
      ContinuousOn.prodMk (fun pt hpt => ((h4hb_p1p1Coord_contAt hpt.2.1 hpt.2.2.1).comp continuousAt_fst).continuousWithinAt)
        continuous_snd.continuousOn
    have hEq : h1SymbolCone (old.atlas.V b1) ∩ opModDomOv O x k1 i1 ∩
        ((fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch k1) (O.modPatch i1) pt.1, pt.2)) ⁻¹'
          (w1.W ∩ opModDomOv O x i1 k1)) =
        (opModDomOv O x k1 i1 ∩ ((fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch k1) (O.modPatch i1) pt.1, pt.2)) ⁻¹'
          (w1.W ∩ opModDomOv O x i1 k1))) ∩ h1SymbolCone (old.atlas.V b1) := by
      ext p; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h2, h3⟩, h1⟩, fun ⟨⟨h2, h3⟩, h1⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    rw [hEq]
    exact (hCon.isOpen_inter_preimage (h4hb_opModOv_isOpen hO hSky k1 i1)
      (w1.lift.2.2.2.1.inter (h4hb_opModOv_isOpen hO hSky i1 k1))).inter (h4hb_cone_open (old.atlas.open_angle b1))
  let Wk1 := h1SymbolCone (old.atlas.V b1) ∩ opModDomOv O x k1 i1 ∩
      ((fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch k1) (O.modPatch i1) pt.1, pt.2)) ⁻¹'
        (w1.W ∩ opModDomOv O x i1 k1))
  have hWk1c : ∀ pt ∈ Wk1, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ Wk1 := fun pt hpt =>
    ⟨hpt.1.1.2, fun c hc => ⟨⟨⟨by simpa [h1ProjectiveAngleV1] using hpt.1.1.1, mul_ne_zero hc hpt.1.1.2⟩,
      h4hb_opModOv_scale hO hMod hpt.1.2 hc⟩,
      (w1.lift.2.2.2.2.1 _ hpt.2.1).2 c hc, h4hb_opModOv_scale hO hMod hpt.2.2 hc⟩⟩
  have hq1Wk1 : q1 ∈ Wk1 :=
    ⟨⟨hq1C, hOv_k1i1⟩, by simpa [q1, h4hb_p1p1Coord_inv hOv_i1k1.2.1 hOv_i1k1.2.2.1] using ⟨w1.at_point, hOv_i1k1⟩⟩
  have hOv_k1i1_pair : OpModOvPair O x k1 i1 (w1.W ∩ opModDomOv O x i1 k1) Wk1 :=
    ⟨w1.lift.2.2.2.1.inter (h4hb_opModOv_isOpen hO hSky i1 k1),
     fun pt hpt => ⟨(w1.lift.2.2.2.2.1 pt hpt.1).1, fun c hc => ⟨(w1.lift.2.2.2.2.1 pt hpt.1).2 c hc,
       h4hb_opModOv_scale hO hMod hpt.2 hc⟩⟩,
     Set.inter_subset_right, hWk1_open, hWk1c, fun _ h => h.1.2, fun _ h => h.2⟩
  have hv1_an : opModIsAnalytic 0 Wk1 (O.tauMod x k1 i1 w1.rep.val) :=
    (hMod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k1 i1 _ _ hOv_k1i1_pair).2.2.2 0 w1.rep.val
      (h4hb_opModIsAnalytic_mono hOv_k1i1_pair.1 hOv_k1i1_pair.2.1 Set.inter_subset_left w1.rep.property)
  have hLk1_sub : OpModDomLiftsInto O x k1 Uk1 Wk1 :=
    ⟨hLk1.1, hLk1.2.1, hLk1.2.2.1, hWk1_open, hWk1c,
     fun _ h => hLk1.2.2.2.2.2.1 h.1.1, fun _ h => hLk1.2.2.2.2.2.2 _ h.1.1⟩
  let v1Rep : H1RootGermRepV1 O x k1 q1 := ⟨Uk1, Wk1, hLk1_sub, hq1Wk1, ⟨O.tauMod x k1 i1 w1.rep.val, hv1_an⟩⟩
  -- Compare w1O with O.tauMod x i1 k1 v1Rep = O.modAct x i1 (O.COp i1 k1 i1) w1O
  have hC1_i1k1 : f1ContactToPhase (atlasCoord O.phiY (O.Q x (O.modPatch i1).1 (O.modPatch i1).2 p1.1) i1) p1.2 ∈
      O.O3Op i1 k1 i1 :=
    (hPh _ _ p1.1 p1.2 hp1C.2).2.2.1 i1 k1 i1 hOv_i1k1.2.2.2.1 hOv_i1k1.2.2.2.2.1 hOv_i1k1.2.2.2.1
  have hWi1_open : IsOpen (w1.W ∩ opModDomOv O x i1 k1 ∩
      ((fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch i1) (O.modPatch k1) pt.1, pt.2)) ⁻¹' Wk1)) := by
    have hCon : ContinuousOn (fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch i1) (O.modPatch k1) pt.1, pt.2))
        (opModDomOv O x i1 k1) :=
      ContinuousOn.prodMk (fun pt hpt => ((h4hb_p1p1Coord_contAt hpt.2.1 hpt.2.2.1).comp continuousAt_fst).continuousWithinAt)
        continuous_snd.continuousOn
    have hEq : w1.W ∩ opModDomOv O x i1 k1 ∩
        ((fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch i1) (O.modPatch k1) pt.1, pt.2)) ⁻¹' Wk1) =
        (opModDomOv O x i1 k1 ∩ ((fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch i1) (O.modPatch k1) pt.1, pt.2)) ⁻¹' Wk1)) ∩
        w1.W := by ext p; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h2, h3⟩, h1⟩, fun ⟨⟨h2, h3⟩, h1⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    rw [hEq]; exact (hCon.isOpen_inter_preimage (h4hb_opModOv_isOpen hO hSky i1 k1) hWk1_open).inter w1.lift.2.2.2.1
  rcases hConicProd i1 p1 _ hWi1_open (fun pt hpt => ⟨(w1.lift.2.2.2.2.1 pt hpt.1.1).1, fun c hc =>
      ⟨⟨(w1.lift.2.2.2.2.1 pt hpt.1.1).2 c hc, h4hb_opModOv_scale hO hMod hpt.1.2 hc⟩,
       (hWk1c _ hpt.2).2 c hc⟩⟩)
    ⟨⟨w1.at_point, hOv_i1k1⟩, hq1Wk1⟩ (fun _ h => L1_O.2.2.2.2.2.1 h.1.1)
    (O.O3Op i1 k1 i1) (hO.1.2.2.1 i1 k1 i1).1 (hO.1.2.2.1 i1 k1 i1).2.1
    ((hO.1.2.2.1 i1 k1 i1).2.2.1.trans (hO.1.2.1 i1 k1).2.2) hC1_i1k1 with ⟨Wi1, hp1Wi1, hWi1Sub, hLi1⟩
  have hw1_Wi1 : opModIsAnalytic 0 Wi1 w1.rep.val :=
    h4hb_opModIsAnalytic_mono hLi1.2.2.2.1 hLi1.2.2.2.2.1
      (hWi1Sub.trans (Set.inter_subset_left.trans Set.inter_subset_left)) w1.rep.property
  have hTau1_an : opModIsAnalytic 0 Wi1 (O.tauMod x i1 k1 v1Rep.rep.val) :=
    (hMod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i1 k1 Wk1 Wi1
      ⟨hWk1_open, hWk1c, fun _ h => h.1.2, hLi1.2.2.2.1, hLi1.2.2.2.2.1,
       fun _ h => (hWi1Sub h).1.2, fun _ h => (hWi1Sub h).2⟩).2.2.2 0 _ hv1_an
  have hStep1_eq : opModEqOn Wi1 (O.tauMod x i1 k1 v1Rep.rep.val) (O.modAct x i1 (O.COp i1 k1 i1) w1.rep.val) := by
    have hCoc := hMod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i1 k1 i1 (w1.W ∩ opModDomOv O x i1 k1) Wi1
      ⟨hOv_k1i1_pair.1, hOv_k1i1_pair.2.1⟩
      (fun pt hpt => ⟨hpt.2, h4hb_opModOv_refl hSky hpt.2.1⟩)
      ⟨hLi1.2.2.2.1, hLi1.2.2.2.2.1⟩
      (fun pt hpt => h4hb_opMod3_mk hSky (hWi1Sub hpt).1.2 (h4hb_opModOv_refl hSky (hWi1Sub hpt).1.2.1) (hWi1Sub hpt).2.1.2)
      (fun pt hpt => by simpa [p1p1Coord, p1FactorCoord] using (hWi1Sub hpt).1)
      0 w1.rep.val (h4hb_opModIsAnalytic_mono hOv_k1i1_pair.1 hOv_k1i1_pair.2.1 Set.inter_subset_left w1.rep.property)
    have hIdPair : OpModOvPair O x i1 i1 Wi1 Wi1 :=
      ⟨hLi1.2.2.2.1, hLi1.2.2.2.2.1, fun pt hpt => h4hb_opModOv_refl hSky (hLi1.2.2.2.2.2.1 hpt),
       hLi1.2.2.2.1, hLi1.2.2.2.2.1, fun pt hpt => h4hb_opModOv_refl hSky (hLi1.2.2.2.2.2.1 hpt),
       fun pt hpt => by simpa [p1p1Coord, p1FactorCoord] using hpt⟩
    have hId := hMod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i1 Wi1 0 w1.rep.val hIdPair hw1_Wi1
    have hModCong := hMod.2.2.2.2.1 i1 (O.O3Op i1 k1 i1) Wi1 0 0 _ _ _ _ hLi1
      (hO.1.2.2.2.2.2.2.2.1 i1 k1 i1).1 (hO.1.2.2.2.2.2.2.2.1 i1 k1 i1).1
      ((hMod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i1 i1 Wi1 Wi1 hIdPair).2.2.2 0 w1.rep.val hw1_Wi1)
      hw1_Wi1 (fun _ _ _ => rfl) hId
    intro k pt hpt; rw [hCoc k pt hpt, hModCong k pt hpt]
  let w1T : H1RootGermRepV1 O x i1 p1 := ⟨O.O3Op i1 k1 i1, Wi1, hLi1, hp1Wi1, ⟨O.tauMod x i1 k1 v1Rep.rep.val, hTau1_an⟩⟩
  have hAng1_old : h1GermAngularReadV1 (C1.line (n1, b1)) 0 hs1 p1 hp1C (Quot.mk _ w1O) =
      O.rootTrans i1 k1 x (O.modPatch i1).1 (O.modPatch i1).2 p1.1 *
      h1GermAngularReadV1 (old.atlas.line b1) 0 hX1 q1 hq1C (Quot.mk _ v1Rep) := by
    have hAct1_an : opModIsAnalytic 0 Wi1 (O.modAct x i1 (O.COp i1 k1 i1) w1.rep.val) := by
      simpa only [zero_add] using hMod.2.2.2.2.2.1 i1 _ Wi1 0 0 _ _ hLi1 (hO.1.2.2.2.2.2.2.2.1 i1 k1 i1).1 hw1_Wi1
    have hEqGerm : (Quot.mk _ w1T : H1RootGermV1 O x i1 p1) =
        Quot.mk _ ⟨O.O3Op i1 k1 i1, Wi1, hLi1, hp1Wi1, ⟨O.modAct x i1 (O.COp i1 k1 i1) w1.rep.val, hAct1_an⟩⟩ :=
      h4hb_germ_restrict hLi1 hLi1 Subset.rfl Subset.rfl hp1Wi1 hp1Wi1 _ _ hStep1_eq
    have h1 := h4hb_germ_modAct_firstUnit hMod hLi1 hp1Wi1
      (hO.1.2.2.2.2.2.2.2.1 i1 k1 i1).1 (hO.1.2.2.2.2.2.2.2.1 i1 k1 i1).2.1 ⟨w1.rep.val, hw1_Wi1⟩
    have hRestr : (Quot.mk _ w1O : H1RootGermV1 O x i1 p1) =
        Quot.mk _ ⟨O.O3Op i1 k1 i1, Wi1, hLi1, hp1Wi1, ⟨w1.rep.val, hw1_Wi1⟩⟩ := by
      have hU_inter : IsOpen (w1.U ∩ O.O3Op i1 k1 i1) := w1.lift.1.inter (hO.1.2.2.1 i1 k1 i1).1
      have hUc_inter : f1IsConic (w1.U ∩ O.O3Op i1 k1 i1) := fun q hq c hc =>
        ⟨w1.lift.2.1 q hq.1 c hc, (hO.1.2.2.1 i1 k1 i1).2.1 q hq.2 c hc⟩
      have hL1_int : f1ContactToPhase (atlasCoord O.phiY (O.Q x (O.modPatch i1).1 (O.modPatch i1).2 p1.1) i1) p1.2 ∈
          w1.U ∩ O.O3Op i1 k1 i1 := ⟨(L1_O.2.2.2.2.2.2 p1 w1.at_point).2, hC1_i1k1⟩
      rcases hConicProd i1 p1 Wi1 hLi1.2.2.2.1 hLi1.2.2.2.2.1 hp1Wi1 hLi1.2.2.2.2.2.1
        (w1.U ∩ O.O3Op i1 k1 i1) hU_inter hUc_inter (Set.inter_subset_left.trans L1_O.2.2.1) hL1_int with
        ⟨Wmid, hp1Mid, hMidSub, hLmid⟩
      have hMidW1 : Wmid ⊆ w1.W := hMidSub.trans (hWi1Sub.trans (Set.inter_subset_left.trans Set.inter_subset_left))
      have hw1_mid : opModIsAnalytic 0 Wmid w1.rep.val :=
        h4hb_opModIsAnalytic_mono hLmid.2.2.2.1 hLmid.2.2.2.2.1 hMidW1 w1.rep.property
      exact (h4hb_germ_restrict L1_O hLmid Set.inter_subset_left hMidW1 w1.at_point hp1Mid w1.rep ⟨w1.rep.val, hw1_mid⟩
        (fun _ _ _ => rfl)).trans
        (h4hb_germ_restrict hLi1 hLmid Set.inter_subset_right hMidSub hp1Wi1 hp1Mid ⟨w1.rep.val, hw1_Wi1⟩ ⟨w1.rep.val, hw1_mid⟩
          (fun _ _ _ => rfl)).symm
    have hAnc := hAnc1.2.2.2.2.2.2 n1 b1 0 hs1 p1 q1 hp1C hq1C hX1 (by simp [q1, hr1_eq, k1]) v1Rep w1T (by simp [w1T, hr1_eq, k1])
    rw [hr1_eq] at hAnc
    rw [hRestr, ← h1, ← hEqGerm, hAnc]
  -- Side 2: build v2 = tauMod k2 i2 w2 on Wk2 around q2
  rcases old.atlas.lift b2 0 hX2 with ⟨Uk2, hLk2⟩
  have hWk2_open : IsOpen (h1SymbolCone (old.atlas.V b2) ∩ opModDomOv O x k2 i2 ∩
      ((fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch k2) (O.modPatch i2) pt.1, pt.2)) ⁻¹'
        (W_ov ∩ opModDomOv O x i2 k2))) := by
    have hCon : ContinuousOn (fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch k2) (O.modPatch i2) pt.1, pt.2))
        (opModDomOv O x k2 i2) :=
      ContinuousOn.prodMk (fun pt hpt => ((h4hb_p1p1Coord_contAt hpt.2.1 hpt.2.2.1).comp continuousAt_fst).continuousWithinAt)
        continuous_snd.continuousOn
    have hEq : h1SymbolCone (old.atlas.V b2) ∩ opModDomOv O x k2 i2 ∩
        ((fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch k2) (O.modPatch i2) pt.1, pt.2)) ⁻¹'
          (W_ov ∩ opModDomOv O x i2 k2)) =
        (opModDomOv O x k2 i2 ∩ ((fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch k2) (O.modPatch i2) pt.1, pt.2)) ⁻¹'
          (W_ov ∩ opModDomOv O x i2 k2))) ∩ h1SymbolCone (old.atlas.V b2) := by
      ext p; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h2, h3⟩, h1⟩, fun ⟨⟨h2, h3⟩, h1⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    rw [hEq]
    exact (hCon.isOpen_inter_preimage (h4hb_opModOv_isOpen hO hSky k2 i2)
      (hWovo.inter (h4hb_opModOv_isOpen hO hSky i2 k2))).inter (h4hb_cone_open (old.atlas.open_angle b2))
  let Wk2 := h1SymbolCone (old.atlas.V b2) ∩ opModDomOv O x k2 i2 ∩
      ((fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch k2) (O.modPatch i2) pt.1, pt.2)) ⁻¹'
        (W_ov ∩ opModDomOv O x i2 k2))
  have hWk2c : ∀ pt ∈ Wk2, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ Wk2 := fun pt hpt =>
    ⟨hpt.1.1.2, fun c hc => ⟨⟨⟨by simpa [h1ProjectiveAngleV1] using hpt.1.1.1, mul_ne_zero hc hpt.1.1.2⟩,
      h4hb_opModOv_scale hO hMod hpt.1.2 hc⟩,
      (hWovc _ hpt.2.1).2 c hc, h4hb_opModOv_scale hO hMod hpt.2.2 hc⟩⟩
  have hq2Wk2 : q2 ∈ Wk2 :=
    ⟨⟨hq2C, hOv_k2i2⟩, by simpa [q2, h4hb_p1p1Coord_inv hOv_i2k2.2.1 hOv_i2k2.2.2.1] using ⟨hp2Wov, hOv_i2k2⟩⟩
  have hOv_k2i2_pair : OpModOvPair O x k2 i2 (W_ov ∩ opModDomOv O x i2 k2) Wk2 :=
    ⟨hWovo.inter (h4hb_opModOv_isOpen hO hSky i2 k2),
     fun pt hpt => ⟨(hWovc pt hpt.1).1, fun c hc => ⟨(hWovc pt hpt.1).2 c hc,
       h4hb_opModOv_scale hO hMod hpt.2 hc⟩⟩,
     Set.inter_subset_right, hWk2_open, hWk2c, fun _ h => h.1.2, fun _ h => h.2⟩
  have hv2_an : opModIsAnalytic 0 Wk2 (O.tauMod x k2 i2 w2.rep.val) :=
    (hMod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k2 i2 _ _ hOv_k2i2_pair).2.2.2 0 w2.rep.val
      (h4hb_opModIsAnalytic_mono hOv_k2i2_pair.1 hOv_k2i2_pair.2.1 (Set.inter_subset_left.trans hWovW2) w2.rep.property)
  have hLk2_sub : OpModDomLiftsInto O x k2 Uk2 Wk2 :=
    ⟨hLk2.1, hLk2.2.1, hLk2.2.2.1, hWk2_open, hWk2c,
     fun _ h => hLk2.2.2.2.2.2.1 h.1.1, fun _ h => hLk2.2.2.2.2.2.2 _ h.1.1⟩
  let v2Rep : H1RootGermRepV1 O x k2 q2 := ⟨Uk2, Wk2, hLk2_sub, hq2Wk2, ⟨O.tauMod x k2 i2 w2.rep.val, hv2_an⟩⟩
  have hC2_i2k2 : f1ContactToPhase (atlasCoord O.phiY (O.Q x (O.modPatch i2).1 (O.modPatch i2).2 p2.1) i2) p2.2 ∈
      O.O3Op i2 k2 i2 :=
    (hPh _ _ p2.1 p2.2 hp2C.2).2.2.1 i2 k2 i2 hOv_i2k2.2.2.2.1 hOv_i2k2.2.2.2.2.1 hOv_i2k2.2.2.2.1
  have hWi2_open : IsOpen (W_ov ∩ opModDomOv O x i2 k2 ∩
      ((fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch i2) (O.modPatch k2) pt.1, pt.2)) ⁻¹' Wk2)) := by
    have hCon : ContinuousOn (fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch i2) (O.modPatch k2) pt.1, pt.2))
        (opModDomOv O x i2 k2) :=
      ContinuousOn.prodMk (fun pt hpt => ((h4hb_p1p1Coord_contAt hpt.2.1 hpt.2.2.1).comp continuousAt_fst).continuousWithinAt)
        continuous_snd.continuousOn
    have hEq : W_ov ∩ opModDomOv O x i2 k2 ∩
        ((fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch i2) (O.modPatch k2) pt.1, pt.2)) ⁻¹' Wk2) =
        (opModDomOv O x i2 k2 ∩ ((fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch i2) (O.modPatch k2) pt.1, pt.2)) ⁻¹' Wk2)) ∩
        W_ov := by ext p; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h2, h3⟩, h1⟩, fun ⟨⟨h2, h3⟩, h1⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    rw [hEq]; exact (hCon.isOpen_inter_preimage (h4hb_opModOv_isOpen hO hSky i2 k2) hWk2_open).inter hWovo
  rcases hConicProd i2 p2 _ hWi2_open (fun pt hpt => ⟨(hWovc pt hpt.1.1).1, fun c hc =>
      ⟨⟨(hWovc pt hpt.1.1).2 c hc, h4hb_opModOv_scale hO hMod hpt.1.2 hc⟩,
       (hWk2c _ hpt.2).2 c hc⟩⟩)
    ⟨⟨hp2Wov, hOv_i2k2⟩, hq2Wk2⟩ (fun _ h => L2_O.2.2.2.2.2.1 (hWovW2 h.1.1))
    (O.O3Op i2 k2 i2) (hO.1.2.2.1 i2 k2 i2).1 (hO.1.2.2.1 i2 k2 i2).2.1
    ((hO.1.2.2.1 i2 k2 i2).2.2.1.trans (hO.1.2.1 i2 k2).2.2) hC2_i2k2 with ⟨Wi2, hp2Wi2, hWi2Sub, hLi2⟩
  have hw2_Wi2 : opModIsAnalytic 0 Wi2 w2.rep.val :=
    h4hb_opModIsAnalytic_mono hLi2.2.2.2.1 hLi2.2.2.2.2.1
      (hWi2Sub.trans (Set.inter_subset_left.trans (Set.inter_subset_left.trans hWovW2))) w2.rep.property
  have hTau2_an : opModIsAnalytic 0 Wi2 (O.tauMod x i2 k2 v2Rep.rep.val) :=
    (hMod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i2 k2 Wk2 Wi2
      ⟨hWk2_open, hWk2c, fun _ h => h.1.2, hLi2.2.2.2.1, hLi2.2.2.2.2.1,
       fun _ h => (hWi2Sub h).1.2, fun _ h => (hWi2Sub h).2⟩).2.2.2 0 _ hv2_an
  have hStep2_eq : opModEqOn Wi2 (O.tauMod x i2 k2 v2Rep.rep.val) (O.modAct x i2 (O.COp i2 k2 i2) w2.rep.val) := by
    have hCoc := hMod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i2 k2 i2 (W_ov ∩ opModDomOv O x i2 k2) Wi2
      ⟨hOv_k2i2_pair.1, hOv_k2i2_pair.2.1⟩
      (fun pt hpt => ⟨hpt.2, h4hb_opModOv_refl hSky hpt.2.1⟩)
      ⟨hLi2.2.2.2.1, hLi2.2.2.2.2.1⟩
      (fun pt hpt => h4hb_opMod3_mk hSky (hWi2Sub hpt).1.2 (h4hb_opModOv_refl hSky (hWi2Sub hpt).1.2.1) (hWi2Sub hpt).2.1.2)
      (fun pt hpt => by simpa [p1p1Coord, p1FactorCoord] using (hWi2Sub hpt).1)
      0 w2.rep.val (h4hb_opModIsAnalytic_mono hOv_k2i2_pair.1 hOv_k2i2_pair.2.1 (Set.inter_subset_left.trans hWovW2) w2.rep.property)
    have hIdPair : OpModOvPair O x i2 i2 Wi2 Wi2 :=
      ⟨hLi2.2.2.2.1, hLi2.2.2.2.2.1, fun pt hpt => h4hb_opModOv_refl hSky (hLi2.2.2.2.2.2.1 hpt),
       hLi2.2.2.2.1, hLi2.2.2.2.2.1, fun pt hpt => h4hb_opModOv_refl hSky (hLi2.2.2.2.2.2.1 hpt),
       fun pt hpt => by simpa [p1p1Coord, p1FactorCoord] using hpt⟩
    have hId := hMod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i2 Wi2 0 w2.rep.val hIdPair hw2_Wi2
    have hModCong := hMod.2.2.2.2.1 i2 (O.O3Op i2 k2 i2) Wi2 0 0 _ _ _ _ hLi2
      (hO.1.2.2.2.2.2.2.2.1 i2 k2 i2).1 (hO.1.2.2.2.2.2.2.2.1 i2 k2 i2).1
      ((hMod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i2 i2 Wi2 Wi2 hIdPair).2.2.2 0 w2.rep.val hw2_Wi2)
      hw2_Wi2 (fun _ _ _ => rfl) hId
    intro k pt hpt; rw [hCoc k pt hpt, hModCong k pt hpt]
  let w2T : H1RootGermRepV1 O x i2 p2 := ⟨O.O3Op i2 k2 i2, Wi2, hLi2, hp2Wi2, ⟨O.tauMod x i2 k2 v2Rep.rep.val, hTau2_an⟩⟩
  have hAng2_old : h1GermAngularReadV1 (C2.line (n2, b2)) 0 hs2 p2 hp2C (Quot.mk _ w2O) =
      O.rootTrans i2 k2 x (O.modPatch i2).1 (O.modPatch i2).2 p2.1 *
      h1GermAngularReadV1 (old.atlas.line b2) 0 hX2 q2 hq2C (Quot.mk _ v2Rep) := by
    have hAct2_an : opModIsAnalytic 0 Wi2 (O.modAct x i2 (O.COp i2 k2 i2) w2.rep.val) := by
      simpa only [zero_add] using hMod.2.2.2.2.2.1 i2 _ Wi2 0 0 _ _ hLi2 (hO.1.2.2.2.2.2.2.2.1 i2 k2 i2).1 hw2_Wi2
    have hEqGerm : (Quot.mk _ w2T : H1RootGermV1 O x i2 p2) =
        Quot.mk _ ⟨O.O3Op i2 k2 i2, Wi2, hLi2, hp2Wi2, ⟨O.modAct x i2 (O.COp i2 k2 i2) w2.rep.val, hAct2_an⟩⟩ :=
      h4hb_germ_restrict hLi2 hLi2 Subset.rfl Subset.rfl hp2Wi2 hp2Wi2 _ _ hStep2_eq
    have h2 := h4hb_germ_modAct_firstUnit hMod hLi2 hp2Wi2
      (hO.1.2.2.2.2.2.2.2.1 i2 k2 i2).1 (hO.1.2.2.2.2.2.2.2.1 i2 k2 i2).2.1 ⟨w2.rep.val, hw2_Wi2⟩
    have hRestr : (Quot.mk _ w2O : H1RootGermV1 O x i2 p2) =
        Quot.mk _ ⟨O.O3Op i2 k2 i2, Wi2, hLi2, hp2Wi2, ⟨w2.rep.val, hw2_Wi2⟩⟩ := by
      have hU_inter : IsOpen (w2.U ∩ O.O3Op i2 k2 i2) := w2.lift.1.inter (hO.1.2.2.1 i2 k2 i2).1
      have hUc_inter : f1IsConic (w2.U ∩ O.O3Op i2 k2 i2) := fun q hq c hc =>
        ⟨w2.lift.2.1 q hq.1 c hc, (hO.1.2.2.1 i2 k2 i2).2.1 q hq.2 c hc⟩
      have hL2_int : f1ContactToPhase (atlasCoord O.phiY (O.Q x (O.modPatch i2).1 (O.modPatch i2).2 p2.1) i2) p2.2 ∈
          w2.U ∩ O.O3Op i2 k2 i2 := ⟨(L2_O.2.2.2.2.2.2 p2 w2.at_point).2, hC2_i2k2⟩
      rcases hConicProd i2 p2 Wi2 hLi2.2.2.2.1 hLi2.2.2.2.2.1 hp2Wi2 hLi2.2.2.2.2.2.1
        (w2.U ∩ O.O3Op i2 k2 i2) hU_inter hUc_inter (Set.inter_subset_left.trans L2_O.2.2.1) hL2_int with
        ⟨Wmid, hp2Mid, hMidSub, hLmid⟩
      have hMidW2 : Wmid ⊆ w2.W := hMidSub.trans (hWi2Sub.trans (Set.inter_subset_left.trans (Set.inter_subset_left.trans hWovW2)))
      have hw2_mid : opModIsAnalytic 0 Wmid w2.rep.val :=
        h4hb_opModIsAnalytic_mono hLmid.2.2.2.1 hLmid.2.2.2.2.1 hMidW2 w2.rep.property
      exact (h4hb_germ_restrict L2_O hLmid Set.inter_subset_left hMidW2 w2.at_point hp2Mid w2.rep ⟨w2.rep.val, hw2_mid⟩
        (fun _ _ _ => rfl)).trans
        (h4hb_germ_restrict hLi2 hLmid Set.inter_subset_right hMidSub hp2Wi2 hp2Mid ⟨w2.rep.val, hw2_Wi2⟩ ⟨w2.rep.val, hw2_mid⟩
          (fun _ _ _ => rfl)).symm
    have hAnc := hAnc2.2.2.2.2.2.2 n2 b2 0 hs2 p2 q2 hp2C hq2C hX2 (by simp [q2, hr2_eq, k2]) v2Rep w2T (by simp [w2T, hr2_eq, k2])
    rw [hr2_eq] at hAnc
    rw [hRestr, ← h2, ← hEqGerm, hAnc]
  -- Compare v2Rep and O.tauMod x k2 k1 v1Rep inside old.atlas via O.COp k2 i2 i1 and O.COp k2 k1 i1
  have hP_k2i2 : P1P1Same (O.modPatch k2).1 (O.modPatch k2).2 q2.1 (O.modPatch i2).1 (O.modPatch i2).2 p2.1 :=
    p1p1Same_symm (h4hb_p1p1Same_coord hOv_i2k2.2.1 hOv_i2k2.2.2.1)
  have hP_i2i1 : P1P1Same (O.modPatch i2).1 (O.modPatch i2).2 p2.1 (O.modPatch i1).1 (O.modPatch i1).2 p1.1 := by
    have h := h4hb_p1p1Same_coord (hWovDom hp2Wov).2.1 (hWovDom hp2Wov).2.2.1; rwa [hpEq.1] at h
  have hP_i1k1 : P1P1Same (O.modPatch i1).1 (O.modPatch i1).2 p1.1 (O.modPatch k1).1 (O.modPatch k1).2 q1.1 :=
    h4hb_p1p1Same_coord hOv_i1k1.2.1 hOv_i1k1.2.2.1
  have hP_k2i1 := p1p1Same_trans hP_k2i2 hP_i2i1
  have hP_k2k1 := p1p1Same_trans hP_k2i1 hP_i1k1
  have hEq_k2i1 : p1p1Coord (O.modPatch k2) (O.modPatch i1) q2.1 = p1.1 := (h4hb_p1p1Same_eq_coord hP_k2i1).2.2.symm
  have hEq_k2k1 : p1p1Coord (O.modPatch k2) (O.modPatch k1) q2.1 = q1.1 := (h4hb_p1p1Same_eq_coord hP_k2k1).2.2.symm
  have hOv_k2i1 : q2 ∈ opModDomOv O x k2 i1 := h4hb_opModOv_of_same hO hSky hOv_k2i2.1 hOv_i1k1.1 hP_k2i1 hpEq.2
  have hOv_k2k1 : q2 ∈ opModDomOv O x k2 k1 := h4hb_opModOv_of_same hO hSky hOv_k2i2.1 hOv_k1i1.1 hP_k2k1 hpEq.2
  have hOv_i1k2 : p1 ∈ opModDomOv O x i1 k2 := by
    simpa [hEq_k2i1, show q2.2 = p1.2 from hpEq.2] using h4hb_opModOv_symm hO hSky hOv_k2i1
  have hOv_i1i2 : p1 ∈ opModDomOv O x i1 i2 := by
    simpa [hpEq.1, hpEq.2] using h4hb_opModOv_symm hO hSky (hWovDom hp2Wov)
  let U_k2' := Uk2 ∩ O.O3Op k2 i2 i1 ∩ O.O3Op k2 k1 i1
  have hUk2'_o : IsOpen U_k2' := (hLk2.1.inter (hO.1.2.2.1 k2 i2 i1).1).inter (hO.1.2.2.1 k2 k1 i1).1
  have hUk2'_c : f1IsConic U_k2' := fun q hq c hc =>
    ⟨⟨hLk2.2.1 q hq.1.1 c hc, (hO.1.2.2.1 k2 i2 i1).2.1 q hq.1.2 c hc⟩, (hO.1.2.2.1 k2 k1 i1).2.1 q hq.2 c hc⟩
  have hLift_k2' : f1ContactToPhase (atlasCoord O.phiY (O.Q x (O.modPatch k2).1 (O.modPatch k2).2 q2.1) k2) q2.2 ∈ U_k2' :=
    ⟨⟨(hLk2.2.2.2.2.2.2 q2 hq2C).2,
      (hPh _ _ q2.1 q2.2 hp2C.2).2.2.1 k2 i2 i1 hOv_k2i2.2.2.2.1 hOv_k2i2.2.2.2.2.1 hOv_k2i1.2.2.2.2.1⟩,
     (hPh _ _ q2.1 q2.2 hp2C.2).2.2.1 k2 k1 i1 hOv_k2i2.2.2.2.1 hOv_k2k1.2.2.2.2.1 hOv_k2i1.2.2.2.2.1⟩
  let Ws1 := w1.W ∩ opModDomOv O x i1 i2 ∩ opModDomOv O x i1 k1 ∩ opModDomOv O x i1 k2
  have hWs1o : IsOpen Ws1 :=
    ((w1.lift.2.2.2.1.inter (h4hb_opModOv_isOpen hO hSky i1 i2)).inter (h4hb_opModOv_isOpen hO hSky i1 k1)).inter
      (h4hb_opModOv_isOpen hO hSky i1 k2)
  have hWs1c : ∀ pt ∈ Ws1, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ Ws1 := fun pt hpt =>
    ⟨(w1.lift.2.2.2.2.1 pt hpt.1.1.1).1, fun c hc =>
      ⟨⟨⟨(w1.lift.2.2.2.2.1 pt hpt.1.1.1).2 c hc, h4hb_opModOv_scale hO hMod hpt.1.1.2 hc⟩,
        h4hb_opModOv_scale hO hMod hpt.1.2 hc⟩,
        h4hb_opModOv_scale hO hMod hpt.2 hc⟩⟩
  let Wov' := W_ov ∩ opModDomOv O x i2 k2 ∩
    ((fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch i2) (O.modPatch i1) pt.1, pt.2)) ⁻¹' Ws1)
  have hWov'o : IsOpen Wov' := by
    have hCon : ContinuousOn (fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch i2) (O.modPatch i1) pt.1, pt.2))
        (opModDomOv O x i2 i1) :=
      ContinuousOn.prodMk (fun pt hpt => ((h4hb_p1p1Coord_contAt hpt.2.1 hpt.2.2.1).comp continuousAt_fst).continuousWithinAt)
        continuous_snd.continuousOn
    have hEq : Wov' = (opModDomOv O x i2 i1 ∩
        ((fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch i2) (O.modPatch i1) pt.1, pt.2)) ⁻¹' Ws1)) ∩
        (W_ov ∩ opModDomOv O x i2 k2) := by ext pt; exact ⟨fun h => ⟨⟨hWovDom h.1.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
    rw [hEq]; exact (hCon.isOpen_inter_preimage (h4hb_opModOv_isOpen hO hSky i2 i1) hWs1o).inter hOv_k2i2_pair.1
  have hWov'c : ∀ pt ∈ Wov', pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ Wov' := fun pt hpt =>
    ⟨(hOv_k2i2_pair.2.1 pt hpt.1).1, fun c hc => ⟨(hOv_k2i2_pair.2.1 pt hpt.1).2 c hc, (hWs1c _ hpt.2).2 c hc⟩⟩
  let S_k2' := Wk2 ∩ opModDomOv O x k2 k1 ∩ opModDomOv O x k2 i1 ∩
    ((fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch k2) (O.modPatch k1) pt.1, pt.2)) ⁻¹' Wk1) ∩
    ((fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch k2) (O.modPatch i1) pt.1, pt.2)) ⁻¹' Ws1) ∩
    ((fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch k2) (O.modPatch i2) pt.1, pt.2)) ⁻¹' Wov')
  have hSk2'_o : IsOpen S_k2' := by
    have hCon1 : ContinuousOn (fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch k2) (O.modPatch k1) pt.1, pt.2))
        (opModDomOv O x k2 k1) :=
      ContinuousOn.prodMk (fun pt hpt => ((h4hb_p1p1Coord_contAt hpt.2.1 hpt.2.2.1).comp continuousAt_fst).continuousWithinAt)
        continuous_snd.continuousOn
    have hCon2 : ContinuousOn (fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch k2) (O.modPatch i1) pt.1, pt.2))
        (opModDomOv O x k2 i1) :=
      ContinuousOn.prodMk (fun pt hpt => ((h4hb_p1p1Coord_contAt hpt.2.1 hpt.2.2.1).comp continuousAt_fst).continuousWithinAt)
        continuous_snd.continuousOn
    have hCon3 : ContinuousOn (fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch k2) (O.modPatch i2) pt.1, pt.2))
        (opModDomOv O x k2 i2) :=
      ContinuousOn.prodMk (fun pt hpt => ((h4hb_p1p1Coord_contAt hpt.2.1 hpt.2.2.1).comp continuousAt_fst).continuousWithinAt)
        continuous_snd.continuousOn
    have hEq : S_k2' = Wk2 ∩
        (opModDomOv O x k2 k1 ∩ ((fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch k2) (O.modPatch k1) pt.1, pt.2)) ⁻¹' Wk1)) ∩
        (opModDomOv O x k2 i1 ∩ ((fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch k2) (O.modPatch i1) pt.1, pt.2)) ⁻¹' Ws1)) ∩
        (opModDomOv O x k2 i2 ∩ ((fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord (O.modPatch k2) (O.modPatch i2) pt.1, pt.2)) ⁻¹' Wov')) := by
      ext pt; exact ⟨fun h => ⟨⟨⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.2⟩, h.1.1.1.2, h.1.2⟩, h.1.1.1.1.1.1.2, h.2⟩,
        fun h => ⟨⟨⟨⟨⟨h.1.1.1, h.1.1.2.1⟩, h.1.2.1⟩, h.1.1.2.2⟩, h.1.2.2⟩, h.2.2⟩⟩
    rw [hEq]
    exact ((hWk2_open.inter (hCon1.isOpen_inter_preimage (h4hb_opModOv_isOpen hO hSky k2 k1) hWk1_open)).inter
      (hCon2.isOpen_inter_preimage (h4hb_opModOv_isOpen hO hSky k2 i1) hWs1o)).inter
      (hCon3.isOpen_inter_preimage (h4hb_opModOv_isOpen hO hSky k2 i2) hWov'o)
  have hSk2'_c : ∀ pt ∈ S_k2', pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ S_k2' := fun pt hpt =>
    ⟨(hWk2c pt hpt.1.1.1.1.1).1, fun c hc =>
      ⟨⟨⟨⟨⟨(hWk2c pt hpt.1.1.1.1.1).2 c hc, h4hb_opModOv_scale hO hMod hpt.1.1.1.1.2 hc⟩,
        h4hb_opModOv_scale hO hMod hpt.1.1.1.2 hc⟩,
        (hWk1c _ hpt.1.1.2).2 c hc⟩, (hWs1c _ hpt.1.2).2 c hc⟩, (hWov'c _ hpt.2).2 c hc⟩⟩
  have hq2Sk2' : q2 ∈ S_k2' :=
    ⟨⟨⟨⟨⟨hq2Wk2, hOv_k2k1⟩, hOv_k2i1⟩, by simpa [hEq_k2k1, show q2.2 = q1.2 from hpEq.2] using hq1Wk1⟩,
      by simpa [hEq_k2i1, show q2.2 = p1.2 from hpEq.2] using ⟨⟨⟨w1.at_point, hOv_i1i2⟩, hOv_i1k1⟩, hOv_i1k2⟩⟩,
     by
      have hq2_p2 : (p1p1Coord (O.modPatch k2) (O.modPatch i2) q2.1, q2.2) = p2 :=
        Prod.ext (h4hb_p1p1Coord_inv hOv_i2k2.2.1 hOv_i2k2.2.2.1) rfl
      show (p1p1Coord (O.modPatch k2) (O.modPatch i2) q2.1, q2.2) ∈ Wov'
      rw [hq2_p2]
      exact ⟨⟨hp2Wov, hOv_i2k2⟩, by
        show (p1p1Coord (O.modPatch i2) (O.modPatch i1) p2.1, p2.2) ∈ Ws1
        rw [hpEq.1, hpEq.2]; exact ⟨⟨⟨w1.at_point, hOv_i1i2⟩, hOv_i1k1⟩, hOv_i1k2⟩⟩⟩
  rcases hConicProd k2 q2 S_k2' hSk2'_o hSk2'_c hq2Sk2' (fun _ h => hLk2_sub.2.2.2.2.2.1 h.1.1.1.1.1)
    U_k2' hUk2'_o hUk2'_c (Set.inter_subset_left.trans (Set.inter_subset_left.trans hLk2.2.2.1)) hLift_k2' with
    ⟨Wk2', hq2Wk2', hWk2'Sub, hLk2'⟩
  have hw1_Ws1 : opModIsAnalytic 0 Ws1 w1.rep.val :=
    h4hb_opModIsAnalytic_mono hWs1o hWs1c (Set.inter_subset_left.trans (Set.inter_subset_left.trans Set.inter_subset_left)) w1.rep.property
  have hTauK2i1_an : opModIsAnalytic 0 Wk2' (O.tauMod x k2 i1 w1.rep.val) :=
    (hMod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k2 i1 Ws1 Wk2'
      ⟨hWs1o, hWs1c, Set.inter_subset_right, hLk2'.2.2.2.1, hLk2'.2.2.2.2.1,
       fun _ h => (hWk2'Sub h).1.1.1.2, fun _ h => (hWk2'Sub h).1.2⟩).2.2.2 0 _ hw1_Ws1
  have hV2_eq_C : opModEqOn Wk2' v2Rep.rep.val (O.modAct x k2 (O.COp k2 i2 i1) (O.tauMod x k2 i1 w1.rep.val)) := by
    have hTauI2I1_an : opModIsAnalytic 0 Wov' (O.tauMod x i2 i1 w1.rep.val) :=
      (hMod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i2 i1 Ws1 Wov'
        ⟨hWs1o, hWs1c, Set.inter_subset_left.trans (Set.inter_subset_left.trans Set.inter_subset_right),
         hWov'o, hWov'c, fun _ h => hWovDom h.1.1, fun _ h => h.2⟩).2.2.2 0 _ hw1_Ws1
    have hTauC := (hMod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k2 i2 Wov' Wk2'
      ⟨hWov'o, hWov'c, fun _ h => h.1.2, hLk2'.2.2.2.1, hLk2'.2.2.2.2.1,
       fun _ h => (hWk2'Sub h).1.1.1.1.1.1.2, fun _ h => (hWk2'Sub h).2⟩).1 0 w2.rep.val (O.tauMod x i2 i1 w1.rep.val)
      (h4hb_opModIsAnalytic_mono hWov'o hWov'c (Set.inter_subset_left.trans (Set.inter_subset_left.trans hWovW2)) w2.rep.property)
      hTauI2I1_an (fun k pt hpt => hTauEq k pt hpt.1.1)
    have hCoc := hMod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k2 i2 i1 Ws1 Wk2' ⟨hWs1o, hWs1c⟩
      (fun _ h => ⟨h.1.1.2, h.2⟩) ⟨hLk2'.2.2.2.1, hLk2'.2.2.2.2.1⟩
      (fun pt hpt => h4hb_opMod3_mk hSky (hWk2'Sub hpt).1.1.1.1.1.1.2 (hWk2'Sub hpt).1.1.1.2 (hWovDom (hWk2'Sub hpt).2.1.1))
      (fun _ h => (hWk2'Sub h).1.2) 0 w1.rep.val hw1_Ws1
    intro k pt hpt
    change O.tauMod x k2 i2 w2.rep.val k pt.1 pt.2 = _
    rw [hTauC k pt hpt, hCoc k pt hpt]
  have hK2K1_eq_C : opModEqOn Wk2' (O.tauMod x k2 k1 v1Rep.rep.val)
      (O.modAct x k2 (O.COp k2 k1 i1) (O.tauMod x k2 i1 w1.rep.val)) :=
    hMod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k2 k1 i1 Ws1 Wk2' ⟨hWs1o, hWs1c⟩
      (fun _ h => ⟨h.1.2, h.2⟩) ⟨hLk2'.2.2.2.1, hLk2'.2.2.2.2.1⟩
      (fun pt hpt => h4hb_opMod3_mk hSky (hWk2'Sub hpt).1.1.1.1.2 (hWk2'Sub hpt).1.1.1.2 (hWk2'Sub hpt).1.1.2.1.2)
      (fun _ h => (hWk2'Sub h).1.2) 0 w1.rep.val hw1_Ws1
  let Wk1' := Wk1 ∩ opModDomOv O x k1 k2
  have hWk1'o : IsOpen Wk1' := hWk1_open.inter (h4hb_opModOv_isOpen hO hSky k1 k2)
  have hWk1'c : ∀ pt ∈ Wk1', pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ Wk1' := fun pt hpt =>
    ⟨(hWk1c pt hpt.1).1, fun c hc => ⟨(hWk1c pt hpt.1).2 c hc, h4hb_opModOv_scale hO hMod hpt.2 hc⟩⟩
  have hOv_k1k2 : q1 ∈ opModDomOv O x k1 k2 := by
    simpa [hEq_k2k1, show q2.2 = q1.2 from hpEq.2] using h4hb_opModOv_symm hO hSky hOv_k2k1
  have hMap_k2k1' : ∀ pt ∈ Wk2', (p1p1Coord (O.modPatch k2) (O.modPatch k1) pt.1, pt.2) ∈ Wk1' := fun pt hpt =>
    ⟨(hWk2'Sub hpt).1.1.2, h4hb_opModOv_symm hO hSky (hWk2'Sub hpt).1.1.1.1.2⟩
  have hOvPair_k2k1 : OpModOvPair O x k2 k1 Wk1' Wk2' :=
    ⟨hWk1'o, hWk1'c, Set.inter_subset_right, hLk2'.2.2.2.1, hLk2'.2.2.2.2.1,
     fun _ h => (hWk2'Sub h).1.1.1.1.2, hMap_k2k1'⟩
  have hv1_Wk1' : opModIsAnalytic 0 Wk1' v1Rep.rep.val :=
    h4hb_opModIsAnalytic_mono hWk1'o hWk1'c Set.inter_subset_left hv1_an
  have hK2K1_an : opModIsAnalytic 0 Wk2' (O.tauMod x k2 k1 v1Rep.rep.val) :=
    (hMod.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k2 k1 Wk1' Wk2' hOvPair_k2k1).2.2.2 0 _ hv1_Wk1'
  have hLk1'_sub : OpModDomLiftsInto O x k1 Uk1 Wk1' :=
    ⟨hLk1_sub.1, hLk1_sub.2.1, hLk1_sub.2.2.1, hWk1'o, hWk1'c,
     Set.inter_subset_left.trans hLk1_sub.2.2.2.2.2.1, fun p hp => hLk1_sub.2.2.2.2.2.2 p hp.1⟩
  have hAng_old_eq : h1GermAngularReadV1 (old.atlas.line b2) 0 hX2 q2 hq2C (Quot.mk _ v2Rep) =
      O.rootTrans k2 k1 x (O.modPatch k2).1 (O.modPatch k2).2 q2.1 *
      h1GermAngularReadV1 (old.atlas.line b1) 0 hX1 q1 hq1C (Quot.mk _ v1Rep) := by
    let gMid : H1RootGermRepV1 O x k2 q2 := ⟨U_k2', Wk2', hLk2', hq2Wk2', ⟨O.tauMod x k2 i1 w1.rep.val, hTauK2i1_an⟩⟩
    have hV2_rest : (Quot.mk _ v2Rep : H1RootGermV1 O x k2 q2) = Quot.mk _ gMid := by
      have hC_an := h4hb_zAn_mono hUk2'_o hUk2'_c (Set.inter_subset_left.trans Set.inter_subset_right) (hO.1.2.2.2.2.2.2.2.1 k2 i2 i1).1
      have hC_fu : f1FirstUnitClass U_k2' (O.COp k2 i2 i1) :=
        ⟨fun d hd q hq => (hO.1.2.2.2.2.2.2.2.1 k2 i2 i1).2.1.1 d hd q hq.1.2,
         fun q hq => (hO.1.2.2.2.2.2.2.2.1 k2 i2 i1).2.1.2 q hq.1.2⟩
      have hAct_an : opModIsAnalytic 0 Wk2' (O.modAct x k2 (O.COp k2 i2 i1) gMid.rep.val) := by
        simpa only [zero_add] using hMod.2.2.2.2.2.1 k2 U_k2' Wk2' 0 0 _ _ hLk2' hC_an hTauK2i1_an
      have h1 := h4hb_germ_modAct_firstUnit hMod hLk2' hq2Wk2' hC_an hC_fu gMid.rep
      have h2 := h4hb_germ_restrict hLk2_sub hLk2' (Set.inter_subset_left.trans Set.inter_subset_left)
        (fun _ h => (hWk2'Sub h).1.1.1.1.1) hq2Wk2 hq2Wk2' v2Rep.rep
        ⟨O.modAct x k2 (O.COp k2 i2 i1) gMid.rep.val, hAct_an⟩ hV2_eq_C
      exact h2.trans h1
    have hK2_rest : (Quot.mk _ ⟨U_k2', Wk2', hLk2', hq2Wk2', ⟨O.tauMod x k2 k1 v1Rep.rep.val, hK2K1_an⟩⟩ : H1RootGermV1 O x k2 q2) =
        Quot.mk _ gMid := by
      have hC_an := h4hb_zAn_mono hUk2'_o hUk2'_c Set.inter_subset_right (hO.1.2.2.2.2.2.2.2.1 k2 k1 i1).1
      have hC_fu : f1FirstUnitClass U_k2' (O.COp k2 k1 i1) :=
        ⟨fun d hd q hq => (hO.1.2.2.2.2.2.2.2.1 k2 k1 i1).2.1.1 d hd q hq.2,
         fun q hq => (hO.1.2.2.2.2.2.2.2.1 k2 k1 i1).2.1.2 q hq.2⟩
      have hAct_an : opModIsAnalytic 0 Wk2' (O.modAct x k2 (O.COp k2 k1 i1) gMid.rep.val) := by
        simpa only [zero_add] using hMod.2.2.2.2.2.1 k2 U_k2' Wk2' 0 0 _ _ hLk2' hC_an hTauK2i1_an
      have h1 := h4hb_germ_modAct_firstUnit hMod hLk2' hq2Wk2' hC_an hC_fu gMid.rep
      have h2 := h4hb_germ_restrict hLk2' hLk2' Subset.rfl Subset.rfl hq2Wk2' hq2Wk2'
        ⟨O.tauMod x k2 k1 v1Rep.rep.val, hK2K1_an⟩ ⟨O.modAct x k2 (O.COp k2 k1 i1) gMid.rep.val, hAct_an⟩ hK2K1_eq_C
      exact h2.trans h1
    have hOldAng := old.atlas.angular b2 b1 0 hX2 hX1 U_k2' Uk1 Wk2' Wk1' hOvPair_k2k1 hLk2' hLk1'_sub
      (fun _ h => (hWk2'Sub h).1.1.1.1.1.1.1) (Set.inter_subset_left.trans fun _ h => h.1.1)
      q2 q1 hEq_k2k1 hq2Wk2' ⟨hq1Wk1, hOv_k1k2⟩ hq2C hq1C ⟨v1Rep.rep.val, hv1_Wk1'⟩ hK2K1_an
    have hV1_rest : (Quot.mk _ v1Rep : H1RootGermV1 O x k1 q1) =
        Quot.mk _ ⟨Uk1, Wk1', hLk1'_sub, ⟨hq1Wk1, hOv_k1k2⟩, ⟨v1Rep.rep.val, hv1_Wk1'⟩⟩ :=
      h4hb_germ_restrict hLk1_sub hLk1'_sub Subset.rfl Set.inter_subset_left hq1Wk1 ⟨hq1Wk1, hOv_k1k2⟩
        v1Rep.rep ⟨v1Rep.rep.val, hv1_Wk1'⟩ (fun _ _ _ => rfl)
    rw [hV2_rest, ← hK2_rest, hOldAng, ← hV1_rest]
  -- Combine rootTrans factors via h4hb_rootTrans_cocycle_at (zero division!)
  have hOv_i2k1 : p2 ∈ opModDomOv O x i2 k1 :=
    h4hb_opModOv_of_same hO hSky hOv_i2k2.1 hOv_k1i1.1 (p1p1Same_trans hP_i2i1 hP_i1k1) hpEq.2
  have hCoc1 := h4hb_rootTrans_cocycle_at hO hSky hOv_i2k2 hOv_i2k1 hOv_k2k1
  have hCoc2 := h4hb_rootTrans_cocycle_at hO hSky (hWovDom hp2Wov) hOv_i2k1 (by simpa [hpEq.1, hpEq.2] using hOv_i1k1)
  rw [hpEq.1] at hCoc2
  rw [hR2, hAng2_old, hAng_old_eq, ← mul_assoc, ← hi1_eq, ← hi2_eq]
  change (O.rootTrans i2 k2 x (O.modPatch i2).1 (O.modPatch i2).2 p2.1 *
      O.rootTrans k2 k1 x (O.modPatch k2).1 (O.modPatch k2).2 (p1p1Coord (O.modPatch i2) (O.modPatch k2) p2.1)) * _ = _
  rw [hCoc1, ← hCoc2, mul_assoc, ← hAng1_old, ← hR1]


/-! ### 3. Main Proof (Helper 1D2b-b1) -/

theorem S_h_4c2c_common_refinement_cover_and_anchor_v1_v1
    (hA1 : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hRetRoot : T_h_4c2c_moving_retained_incidence_root_atlas_v1) :
    T_h_4c2c_common_refinement_cover_and_anchor_v1 :=
  ⟨fun hO t1 t2 t3 s1 s2 s3 => h4hb_d_unit_and_overlap hF1 hO t1 t2 t3 s1 s2 s3,
   by
     intro _ _ _ _ hO hSky t1 t2 s1 s2 _ _ _ hWs2o hWs2c hWt1o hWt1c hL hUsub hW3a hW3b hWs2sub hMap _ _ hv
     exact h4hb_tauMod_d_descent hF1 hO hSky t1 t2 s1 s2 hWs2o hWs2c hWt1o hWt1c hL hUsub hW3a hW3b hWs2sub hMap hv,
   fun hO P2 P3 hP2 hP3 hSky0 => h4hb_shrink_phase hO P2 P3 hP2 hP3 hSky0,
   by
     intro _ _ _ _ _ _ _ _ _ _ _ _ hO hOA hOB hRefA hRefB hSkyO hSkyA hSkyB hNearA hNearB _ _ hVBo hGB hGBiff hVBcov EA EB hEAo hEBo hEAc hEBc
     exact h4hb_common_sky_cover hO hOA hOB hRefA hRefB hSkyO hSkyA hSkyB hNearA hNearB hVBo hGB hGBiff hVBcov EA EB hEAo hEBo hEAc hEBc,
   ⟨fun hO1 hO1' hO2 hUY hOY hPhi hC hSh hAl hQ hComp =>
      h4hb_calComp_transfer_src hO1 hO1' hO2 hUY hOY hPhi hC hSh hAl hQ hComp,
    fun hO1 hO2 hO2' hUY hOY hPhi hC hSh hAl hQ hComp =>
      h4hb_calComp_transfer_tgt hO1 hO2 hO2' hUY hOY hPhi hC hSh hAl hQ hComp,
    fun hO hO' hRef hFromV hFromF hFromC =>
      h4hb_ref_shift_zero_from hA1 hC2a hO hO' hRef hFromV hFromF hFromC⟩,
   ⟨by
      intro _ _ _ _ _ _ _ _ _ _ _ hO hSky old C hAnc _ _ _ _ N oldN hSame
      exact h4hb_anchored_std hRetRoot hO hSky old C hAnc N oldN hSame,
    fun hRef2 hNear2 hIdx2 h1 h2 => h4hb_sameSlice_comp hRef2 hNear2 hIdx2 h1 h2,
    by
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hO hSky old _ _ _ _ hAnc1 _ hSame1 hIdx1 hAnc2 _ hSame2 hIdx2 _ _ ha1 ha2 _ _ hp1 hp2 hpEq w1 w2 hTau
      exact h4hb_anchor_angular_ratio hO hSky old hAnc1 hSame1 hIdx1 hAnc2 hSame2 hIdx2 ha1 ha2 hp1 hp2 hpEq w1 w2 hTau⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
