module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_and_arrow_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_conj_slit_window_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_aff_germ_cancellation_and_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_cover_and_anchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_refinement_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_conjugate_aff_hom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_op_conjugation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_mod_conjugation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_unconditional_arrow_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_chosen_moving_sky_clock_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_faithfulness_v1
import Mathlib.Tactic.FinCases

/-!
# Proof of `T_h_4c2c_common_refinement_and_arrow_lift_v1`
(`S_h_4c2c_common_refinement_and_arrow_lift_v1_v1`)

Assembles cross-refinement common-refinement existence, conjugated operator/module/slit-mark
descent, `OpPhysicalHomEquivV2` descent, and the unconditional moving full-spin arrow lift
directly from the registered helper cards and `T_h_4c2c_conj_slit_window_v1`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### 1. Projection, Atlas, Phase-Space, Sky, and Refinement Helpers -/

private lemma h4hb_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h4hb_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloAtlas 5 O.UY O.OY O.phiY := (h4hb_cal hO).1.1

private lemma h4hb_lb {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloLineBundle O.UY O.OY O.phiY O.cY := (h4hb_cal hO).1.2.1.1

private lemma h4hb_uop {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i : ι) :
    O.UOp i ⊆ f1ConicSector ∧ Set.MapsTo f1PhaseToContact (O.UOp i) (O.UY i) := hO.2.2.2.2.1 i

private lemma h4hb_oop {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) :
    Set.MapsTo f1PhaseToContact (O.OOp i j) (O.OY i j) ∧
    Set.MapsTo (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.OOp i j) (O.OOp j i) :=
  hO.2.2.2.2.2.1 i j

private lemma h4hb_ref_cone {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O R ref) :
    R.coneLocSys = O.coneLocSys ∧ R.coneFrame = O.coneFrame :=
  ⟨hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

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
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have h := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨h.1, by rw [← h.2, h1.2, h2.2]⟩

private lemma h4hb_mapsTo_congr {ι κ : Type}
    {U1 : ι → Set P9Pt} {O1 : ι → ι → Set P9Pt} {phi1 : ι → ι → P9Pt → P9Pt}
    {U2 : κ → Set P9Pt} {O2 : κ → κ → Set P9Pt} {phi2 : κ → κ → P9Pt → P9Pt}
    (hAt1 : IsHoloAtlas 5 U1 O1 phi1) (hAt2 : IsHoloAtlas 5 U2 O2 phi2)
    {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    {p p' : ι × P9Pt} {q q' : κ × P9Pt}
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

private lemma h4hb_symp_smul (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ) {q : F1PhasePt} {c0 : ℂ} (hc0 : c0 ≠ 0) :
    f1ContactSymplect Φ c (q.1, c0 • q.2) =
      ((f1ContactSymplect Φ c q).1, c0 • (f1ContactSymplect Φ c q).2) := by
  simp only [f1ContactSymplect, h4hb_p2c_smul hc0, Pi.smul_apply, smul_eq_mul]
  rw [← h4hb_c2p_smul]; congr 1; exact mul_left_comm _ _ _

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

private lemma h4hb_utube_sub {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U)
    {y0 : P9Pt} (hy0 : f1ContactToPhase y0 1 ∈ U) :
    ∃ Vy : Set P9Pt, IsOpen Vy ∧ y0 ∈ Vy ∧
      {z ∈ f1ConicSector | f1PhaseToContact z ∈ Vy} ⊆ U := by
  let Vy : Set P9Pt := {y : P9Pt | f1ContactToPhase y 1 ∈ U}
  have hVyo : IsOpen Vy := hUo.preimage (h4hb_c2p_cont.comp (continuous_id.prodMk continuous_const))
  refine ⟨Vy, hVyo, hy0, fun z ⟨hz0, hzV⟩ => ?_⟩
  have hEq : z = ((f1ContactToPhase (f1PhaseToContact z) 1).1, z.2 0 • (f1ContactToPhase (f1PhaseToContact z) 1).2) := by
    rw [← h4hb_c2p_smul, mul_one]; exact (h4hb_c2p_p2c hz0).symm
  rw [hEq]; exact hUc _ hzV (z.2 0) hz0

private lemma h4hb_p1p1Same_symm {a b a' b' : Bool} {z z' : ℂ × ℂ}
    (h : P1P1Same a b z a' b' z') : P1P1Same a' b' z' a b z :=
  ⟨by rcases h.1 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr ⟨Ne.symm h1, by rw [h3]; exact inv_ne_zero h2, by rw [h3, inv_inv]⟩,
   by rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr ⟨Ne.symm h1, by rw [h3]; exact inv_ne_zero h2, by rw [h3, inv_inv]⟩⟩

private lemma h4hb_p1p1Same_trans {a1 b1 a2 b2 a3 b3 : Bool} {z1 z2 z3 : ℂ × ℂ}
    (h12 : P1P1Same a1 b1 z1 a2 b2 z2) (h23 : P1P1Same a2 b2 z2 a3 b3 z3) :
    P1P1Same a1 b1 z1 a3 b3 z3 :=
  ⟨by rcases h12.1 with ⟨rfl, hz⟩ | ⟨h1, h2, h3⟩
      · rw [hz]; exact h23.1
      · rcases h23.1 with ⟨rfl, hz⟩ | ⟨h4, _, h6⟩
        · rw [← hz]; exact Or.inr ⟨h1, h2, h3⟩
        · have hEq : a1 = a3 := by cases a1 <;> cases a2 <;> cases a3 <;> first | rfl | exact (h1 rfl).elim | exact (h4 rfl).elim
          exact Or.inl ⟨hEq, by rw [h6, h3, inv_inv]⟩,
   by rcases h12.2 with ⟨rfl, hz⟩ | ⟨h1, h2, h3⟩
      · rw [hz]; exact h23.2
      · rcases h23.2 with ⟨rfl, hz⟩ | ⟨h4, _, h6⟩
        · rw [← hz]; exact Or.inr ⟨h1, h2, h3⟩
        · have hEq : b1 = b3 := by cases b1 <;> cases b2 <;> cases b3 <;> first | rfl | exact (h1 rfl).elim | exact (h4 rfl).elim
          exact Or.inl ⟨hEq, by rw [h6, h3, inv_inv]⟩⟩

private lemma h4hb_p1p1Same_coord {σ τ : P1P1Chart} {q : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) :=
  ⟨if he : σ.1 = τ.1 then Or.inl ⟨he, by simp [p1p1Coord, p1FactorCoord, he]⟩
    else Or.inr ⟨he, h1 he, by simp [p1p1Coord, p1FactorCoord, he]⟩,
   if he : σ.2 = τ.2 then Or.inl ⟨he, by simp [p1p1Coord, p1FactorCoord, he]⟩
    else Or.inr ⟨he, h2 he, by simp [p1p1Coord, p1FactorCoord, he]⟩⟩

private lemma h4hb_p1p1Same_eq_coord {a b c d : Bool} {z w : ℂ × ℂ}
    (h : P1P1Same a b z c d w) :
    (a ≠ c → z.1 ≠ 0) ∧ (b ≠ d → z.2 ≠ 0) ∧ p1p1Coord (a, b) (c, d) z = w := by
  refine ⟨fun hne => by rcases h.1 with ⟨he, _⟩ | ⟨_, hnz, _⟩; exact (hne he).elim; exact hnz,
    fun hne => by rcases h.2 with ⟨he, _⟩ | ⟨_, hnz, _⟩; exact (hne he).elim; exact hnz,
    Prod.ext ?_ ?_⟩
  · rcases h.1 with ⟨he, h2⟩ | ⟨hne, _, h2⟩
    · simp [p1p1Coord, p1FactorCoord, he, h2]
    · simp [p1p1Coord, p1FactorCoord, hne, h2]
  · rcases h.2 with ⟨he, h2⟩ | ⟨hne, _, h2⟩
    · simp [p1p1Coord, p1FactorCoord, he, h2]
    · simp [p1p1Coord, p1FactorCoord, hne, h2]

private lemma h4hb_p1p1Coord_contAt {σ τ : P1P1Chart} {q : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    ContinuousAt (p1p1Coord σ τ) q := by
  refine ContinuousAt.prodMk ?_ ?_
  · simp only [p1FactorCoord]; by_cases h : σ.1 = τ.1
    · simp only [h, ite_true]; exact continuous_fst.continuousAt
    · simp only [h, ite_false]; exact continuous_fst.continuousAt.inv₀ (h1 h)
  · simp only [p1FactorCoord]; by_cases h : σ.2 = τ.2
    · simp only [h, ite_true]; exact continuous_snd.continuousAt
    · simp only [h, ite_false]; exact continuous_snd.continuousAt.inv₀ (h2 h)

private lemma h4hb_sky0_of_obj {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases (h4hb_cal hO).1.2.2.1 with ⟨W1, hW1m, hQ1⟩
  have hS := (h4hb_cal hO).1.2.2.2
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W2, hW2m, _, hPh⟩
  rcases hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨W3, hW3m, _, hMod, _⟩
  have hEv : ∀ᶠ x in 𝓝 (0 : MPt), x ∈ W1 ∧ x ∈ W2 ∧ x ∈ W3 ∧ IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x := by
    filter_upwards [hW1m, hW2m, hW3m, hS] with x hx1 hx2 hx3 hSx
    exact ⟨hx1, hx2, hx3, hSx⟩
  rcases mem_nhds_iff.mp hEv with ⟨W, hWsub, hWo, h0W⟩
  refine ⟨W, hWo.mem_nhds h0W, hWo, fun ab1 ab2 p hp => ?_, fun x hx =>
    ⟨(hWsub hx).2.2.2, hPh x (hWsub hx).2.1, hMod x (hWsub hx).2.2.1⟩⟩
  rcases hQ1 ab1 ab2 p ⟨(hWsub hp.1).1, hp.2⟩ with ⟨k, hEvK, hDk⟩
  exact ⟨k, hEvK, hDk⟩

private lemma h4hb_near0_of_ref {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) : h4IsOpRefinementNear O O' ref 0 := by
  filter_upwards [hRef.2.2.2.2.1, hRef.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.1] with x h1 h2 h3
  exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩

private lemma h4hb_clk_ref {Lam : ℂ} {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple α} {ref : α → ι} {x0 : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hO' : IsIndependentOperatorObjectV2 Lam O')
    (hRef : IsOpFiniteRefinementV2 O O' ref) (hNear : h4IsOpRefinementNear O O' ref x0)
    (hClk : ∀ᶠ x in 𝓝 x0, h4MovingAffineClockAtV1 O x) :
    ∀ᶠ x in 𝓝 x0, h4MovingAffineClockAtV1 O' x := by
  have hAt := h4hb_at hO; have hAt' := h4hb_at hO'
  filter_upwards [hClk, hNear] with x hCx hNx a b z i j hi hj
  have hSi := (hNx.1 a b z).2 i hi
  have hSj := (hNx.1 a b z).2 j hj
  have hInI : AtlasInChart O.OY (O.Q x a b z) (ref i) := (h4hb_same_symm hAt hSi.1).1
  have hInJ : AtlasInChart O.OY (O.Q x a b z) (ref j) := (h4hb_same_symm hAt hSj.1).1
  have hEqY : atlasCoord O.phiY (O.Q x a b z) (ref i) = atlasCoord O'.phiY (O'.Q x a b z) i :=
    (h4hb_same_symm hAt hSi.1).2
  have hOy : atlasCoord O'.phiY (O'.Q x a b z) i ∈ O'.OY i j :=
    (h4hb_same_trans hAt' (h4hb_same_symm hAt' (h4hb_in_same_coord hi)) (h4hb_in_same_coord hj)).1
  have hR := hRef.2.2.2.2.2.2.1 i j _ hOy
  dsimp only
  rw [hSi.2, hSj.2, hR.2.1, hR.2.2, ← hEqY]
  exact hCx a b z (ref i) (ref j) hInI hInJ

private lemma h4hb_near_trans {Lam : ℂ} {ι α β : Type} [Fintype α] [Fintype β]
    {O : IndependentOperatorTuple ι} {O1 : IndependentOperatorTuple α} {O2 : IndependentOperatorTuple β}
    {r1 : α → ι} {r2 : β → α} {x0 : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (_hRef1 : IsOpFiniteRefinementV2 O O1 r1) (hRef2 : IsOpFiniteRefinementV2 O1 O2 r2)
    (hN1 : h4IsOpRefinementNear O O1 r1 x0) (hN2 : h4IsOpRefinementNear O1 O2 r2 x0) :
    h4IsOpRefinementNear O O2 (r1 ∘ r2) x0 := by
  have hAt := h4hb_at hO; have hAt1 := h4hb_at hO1
  filter_upwards [hN1, hN2] with x h1 h2
  refine ⟨fun ab1 ab2 z => ?_, h2.2.1, fun a => (h2.2.2.1 a).trans (h1.2.2.1 (r2 a)), ?_, ?_, ?_⟩
  · have hAll : ∀ a, AtlasInChart O2.OY (O2.Q x ab1 ab2 z) a →
        AtlasSame O.OY O.phiY (r1 (r2 a), atlasCoord O2.phiY (O2.Q x ab1 ab2 z) a) (O.Q x ab1 ab2 z) ∧
        O2.tau x ab1 ab2 z a = O.tau x ab1 ab2 z (r1 (r2 a)) := fun a ha => by
      have h2a := (h2.1 ab1 ab2 z).2 a ha
      have h1a := (h1.1 ab1 ab2 z).2 (r2 a) (h4hb_same_symm hAt1 h2a.1).1
      have hEq : atlasCoord O1.phiY (O1.Q x ab1 ab2 z) (r2 a) = atlasCoord O2.phiY (O2.Q x ab1 ab2 z) a :=
        (h4hb_same_symm hAt1 h2a.1).2
      rw [hEq] at h1a
      exact ⟨h1a.1, h2a.2.trans h1a.2⟩
    rcases (h2.1 ab1 ab2 z).1 with ⟨a, ha, _⟩
    exact ⟨⟨a, ha, (hAll a ha).1⟩, hAll⟩
  · intro a U W m d P v hL hP hv
    have hPatch2 : O2.modPatch a = O1.modPatch (r2 a) := (hRef2.1 a).1
    have hL1 : OpModDomLiftsInto O1 x (r2 a) U W :=
      ⟨hL.1, hL.2.1, hL.2.2.1.trans (hRef2.1 a).2.2, hL.2.2.2.1, hL.2.2.2.2.1,
       hL.2.2.2.2.2.1.trans (h2.2.2.1 a), fun pt hpt => by
         have hS := hL.2.2.2.2.2.2 pt hpt
         have hSame := ((h2.1 (O2.modPatch a).1 (O2.modPatch a).2 pt.1).2 a hS.1).1
         have hIn1 : AtlasInChart O1.OY (O1.Q x (O2.modPatch a).1 (O2.modPatch a).2 pt.1) (r2 a) :=
           (h4hb_same_symm hAt1 hSame).1
         have hEq1 : atlasCoord O1.phiY (O1.Q x (O2.modPatch a).1 (O2.modPatch a).2 pt.1) (r2 a) =
             atlasCoord O2.phiY (O2.Q x (O2.modPatch a).1 (O2.modPatch a).2 pt.1) a :=
           (h4hb_same_symm hAt1 hSame).2
         rw [← hPatch2]; exact ⟨hIn1, by rw [hEq1]; exact hS.2⟩⟩
    have hE2 := h2.2.2.2.1 a U W m d P v hL hP hv
    have hE1 := h1.2.2.2.1 (r2 a) U W m d P v hL1 hP hv
    intro k pt hpt; change O2.modAct x a P v k pt.1 pt.2 = O.modAct x (r1 (r2 a)) P v k pt.1 pt.2
    rw [hE2 k pt hpt, hE1 k pt hpt]
  · intro a b Ws Wt d v hOv hv
    have hPa : O2.modPatch a = O1.modPatch (r2 a) := (hRef2.1 a).1
    have hPb : O2.modPatch b = O1.modPatch (r2 b) := (hRef2.1 b).1
    have hOvSub : ∀ c d', opModDomOv O2 x c d' ⊆ opModDomOv O1 x (r2 c) (r2 d') := fun c d' pt hpt => by
      have hPc := (hRef2.1 c).1; have hPd := (hRef2.1 d').1
      have hSc := ((h2.1 (O2.modPatch c).1 (O2.modPatch c).2 pt.1).2 c hpt.2.2.2.1).1
      have hSd := ((h2.1 (O2.modPatch c).1 (O2.modPatch c).2 pt.1).2 d' hpt.2.2.2.2.1).1
      have hInC : AtlasInChart O1.OY (O1.Q x (O2.modPatch c).1 (O2.modPatch c).2 pt.1) (r2 c) :=
        (h4hb_same_symm hAt1 hSc).1
      have hInD : AtlasInChart O1.OY (O1.Q x (O2.modPatch c).1 (O2.modPatch c).2 pt.1) (r2 d') :=
        (h4hb_same_symm hAt1 hSd).1
      have hEqC : atlasCoord O1.phiY (O1.Q x (O2.modPatch c).1 (O2.modPatch c).2 pt.1) (r2 c) =
          atlasCoord O2.phiY (O2.Q x (O2.modPatch c).1 (O2.modPatch c).2 pt.1) c :=
        (h4hb_same_symm hAt1 hSc).2
      refine ⟨h2.2.2.1 c hpt.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hPc, ← hPd]; exact hpt.2.1
      · rw [← hPc, ← hPd]; exact hpt.2.2.1
      · rw [← hPc]; exact hInC
      · rw [← hPc]; exact hInD
      · rw [← hPc, hEqC]; exact (hRef2.2.1 c d').2 hpt.2.2.2.2.2.1
      · rw [← hPc, ← hPd]; exact h2.2.2.1 d' hpt.2.2.2.2.2.2
    have hOv1 : OpModOvPair O1 x (r2 a) (r2 b) Ws Wt :=
      ⟨hOv.1, hOv.2.1, hOv.2.2.1.trans (hOvSub b a), hOv.2.2.2.1, hOv.2.2.2.2.1,
       hOv.2.2.2.2.2.1.trans (hOvSub a b),
       fun pt hpt => by rw [← hPa, ← hPb]; exact hOv.2.2.2.2.2.2 pt hpt⟩
    have hE2 := h2.2.2.2.2.1 a b Ws Wt d v hOv hv
    have hE1 := h1.2.2.2.2.1 (r2 a) (r2 b) Ws Wt d v hOv1 hv
    intro k pt hpt; change O2.tauMod x a b v k pt.1 pt.2 = O.tauMod x (r1 (r2 a)) (r1 (r2 b)) v k pt.1 pt.2
    rw [hE2 k pt hpt, hE1 k pt hpt]
  · intro a q; change O2.skyFrame x a q = O.skyFrame x (r1 (r2 a)) q
    rw [h2.2.2.2.2.2 a q, h1.2.2.2.2.2 (r2 a) q]

private lemma h4hb_cover_lift {Lam : ℂ} {ι α β : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} {O_A : IndependentOperatorTuple α}
    {rA : α → ι} {pA : β → α} {U : β → Set P9Pt} {x0 : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hRefA : IsOpFiniteRefinementV2 O O_A rA)
    (hNearA : h4IsOpRefinementNear O O_A rA x0) (hCov : h4c2c_chartsCoverSky O_A x0 pA U) :
    h4c2c_chartsCoverSky O x0 (rA ∘ pA) U := by
  have hAt := h4hb_at hO
  intro a b z
  rcases hCov a b z with ⟨u, h1, h2, hInA, hMemU⟩
  have hPatch : O_A.modPatch (pA u) = O.modPatch (rA (pA u)) := (hRefA.1 (pA u)).1
  have hS := ((hNearA.self_of_nhds.1 _ _ _).2 (pA u) hInA).1
  have hInO : AtlasInChart O.OY (O.Q x0 (O_A.modPatch (pA u)).1 (O_A.modPatch (pA u)).2
      (p1p1Coord (a, b) (O_A.modPatch (pA u)) z)) (rA (pA u)) := (h4hb_same_symm hAt hS).1
  have hEqO : atlasCoord O.phiY (O.Q x0 (O_A.modPatch (pA u)).1 (O_A.modPatch (pA u)).2
      (p1p1Coord (a, b) (O_A.modPatch (pA u)) z)) (rA (pA u)) =
      atlasCoord O_A.phiY (O_A.Q x0 (O_A.modPatch (pA u)).1 (O_A.modPatch (pA u)).2
        (p1p1Coord (a, b) (O_A.modPatch (pA u)) z)) (pA u) := (h4hb_same_symm hAt hS).2
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · change (a ≠ (O.modPatch (rA (pA u))).1 → z.1 ≠ 0); rw [← hPatch]; exact h1
  · change (b ≠ (O.modPatch (rA (pA u))).2 → z.2 ≠ 0); rw [← hPatch]; exact h2
  · change AtlasInChart O.OY (O.Q x0 (O.modPatch (rA (pA u))).1 (O.modPatch (rA (pA u))).2
      (p1p1Coord (a, b) (O.modPatch (rA (pA u))) z)) (rA (pA u))
    rw [← hPatch]; exact hInO
  · change atlasCoord O.phiY (O.Q x0 (O.modPatch (rA (pA u))).1 (O.modPatch (rA (pA u))).2
      (p1p1Coord (a, b) (O.modPatch (rA (pA u))) z)) (rA (pA u)) ∈ U u
    rw [← hPatch, hEqO]; exact hMemU

private lemma h4hb_id_cover {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {V : ι → Set P9Pt}
    (hMod : OpIsLocallyStandardModuleAtV2 O x)
    (hV : ∀ a b z i, AtlasInChart O.OY (O.Q x a b z) i → atlasCoord O.phiY (O.Q x a b z) i ∈ V i) :
    h4c2c_chartsCoverSky O x id V := fun a b z => by
  rcases hMod.2.2.2.1 a b z with ⟨i, h1, h2, hIn⟩
  exact ⟨i, h1, h2, hIn, hV _ _ _ i hIn⟩

private lemma h4hb_comp_surj_of_rooted {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {c : OpPhysicalComparison ι κ}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c.affHom.base 0) rt}
    (hO2 : IsIndependentOperatorObjectV2 Lam O2) (hSky2 : h4HasLocalSkyModuleDataV1 O2 (c.affHom.base 0))
    (hc : IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c Cs Ct) :
    ∀ a b z, ∃ a' b' z',
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY c.affHom.Vtgt c.affHom.fInv
        (O2.Q (c.affHom.base 0) a b z) (O1.Q 0 a' b' z') := by
  have hAt2 := h4hb_at hO2
  have hS2 := (hSky2.choose_spec.2.2.2 (c.affHom.base 0) (mem_of_mem_nhds hSky2.choose_spec.1)).1
  rcases hc.2.2.2.2.2.2.2.2.2.2 with ⟨cover, hCov, _⟩
  intro a b z
  rcases hCov a b z with ⟨R, _, w, hSame2, hw⟩
  have hM := (R.P.spec.2.2.2.2.2.2.2.1 ![w.1, w.2] (R.in_parent hw)).2.2
  have hSameQ := hS2.1 _ _ _ _ _ _ (h4hb_p1p1Same_symm hSame2)
  rcases hM with ⟨p0, hp0s, hp0v, hfp0⟩
  exact ⟨(O1.modPatch R.P.i).1, (O1.modPatch R.P.i).2,
    (R.P.angle ![w.1, w.2] 0, R.P.angle ![w.1, w.2] 1),
    hc.1.2.2.2.2.2.2.2.2.1 _ _ ⟨p0, hp0s, hp0v, h4hb_same_trans hAt2 hfp0 hSameQ⟩⟩

/-! ### 2. Axis-Avoiding Common Sky Cover -/

private lemma h4hb_p1_disk (c : Bool) (u : ℂ) :
    ∃ c' w, P1Same c u c' w ∧ w ∈ Metric.closedBall (0 : ℂ) 1 := by
  by_cases hu : ‖u‖ ≤ 1
  · exact ⟨c, u, Or.inl ⟨rfl, rfl⟩, by simpa [Metric.mem_closedBall] using hu⟩
  · push Not at hu
    have hnz : u ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hu)
    exact ⟨!c, u⁻¹, Or.inr ⟨by cases c <;> decide, hnz, rfl⟩,
      by rw [Metric.mem_closedBall, dist_zero_right, norm_inv]; exact inv_le_one_of_one_le₀ hu.le⟩

private lemma h4hb_shrink_avoid_axis {Lam : ℂ} {α : Type}
    {O_A : IndependentOperatorTuple α} {x_nv : MPt}
    (hOA : IsIndependentOperatorObjectV2 Lam O_A)
    (hSkyA : h4HasLocalSkyModuleDataV1 O_A x_nv)
    {a : α} {y0 : P9Pt} (hy0 : y0 ∈ O_A.UY a)
    (hAxis : Bool)
    (hAvoid : ∀ (b0 : Bool) (w : ℂ), w ∈ Metric.closedBall (0 : ℂ) 1 →
      let τ := O_A.modPatch a
      let pt := if hAxis then O_A.Q x_nv b0 τ.2 (w, 0) else O_A.Q x_nv τ.1 b0 (0, w)
      ¬ AtlasSame O_A.OY O_A.phiY pt (a, y0)) :
    ∃ V : Set P9Pt, IsOpen V ∧ y0 ∈ V ∧
      ∀ z : ℂ × ℂ, (if hAxis then z.2 = 0 else z.1 = 0) →
        AtlasInChart O_A.OY (O_A.Q x_nv (O_A.modPatch a).1 (O_A.modPatch a).2 z) a →
        atlasCoord O_A.phiY (O_A.Q x_nv (O_A.modPatch a).1 (O_A.modPatch a).2 z) a ∉ V := by
  have hAtA := h4hb_at hOA
  have hQholA := hSkyA.choose_spec.2.2.1
  have hSkyAt := (hSkyA.choose_spec.2.2.2 x_nv (mem_of_mem_nhds hSkyA.choose_spec.1)).1
  set τ := O_A.modPatch a
  have hOne : ∀ b0 : Bool, ∃ k : ℕ, ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      AtlasInChart O_A.OY (if hAxis then O_A.Q x_nv b0 τ.2 (w, 0) else O_A.Q x_nv τ.1 b0 (0, w)) a →
      atlasCoord O_A.phiY (if hAxis then O_A.Q x_nv b0 τ.2 (w, 0) else O_A.Q x_nv τ.1 b0 (0, w)) a ∉
        Metric.ball y0 (1 / ((k : ℝ) + 1)) := by
    intro b0
    by_contra hAll; push Not at hAll
    choose w hw using hAll
    have hwMem : ∀ k : ℕ, w k ∈ Metric.closedBall (0 : ℂ) 1 := fun k => (hw k).1
    have hwIn : ∀ k : ℕ, AtlasInChart O_A.OY (if hAxis then O_A.Q x_nv b0 τ.2 (w k, 0) else O_A.Q x_nv τ.1 b0 (0, w k)) a :=
      fun k => (hw k).2.1
    have hwBall : ∀ k : ℕ, atlasCoord O_A.phiY (if hAxis then O_A.Q x_nv b0 τ.2 (w k, 0) else O_A.Q x_nv τ.1 b0 (0, w k)) a ∈
        Metric.ball y0 (1 / ((k : ℝ) + 1)) := fun k => (hw k).2.2
    rcases (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hwMem with ⟨wstar, hwstar, φ, hMono, hTend⟩
    let mkPt : Bool → MPt → ℂ → α × P9Pt := fun b x z =>
      if hAxis then O_A.Q x b τ.2 (z, 0) else O_A.Q x τ.1 b (0, z)
    have hHol : ∃ c : α, (∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x_nv, if hAxis then (wstar, 0) else (0, wstar)),
        AtlasInChart O_A.OY (if hAxis then O_A.Q p.1 b0 τ.2 p.2 else O_A.Q p.1 τ.1 b0 p.2) c) ∧
        DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) =>
          atlasCoord O_A.phiY (if hAxis then O_A.Q p.1 b0 τ.2 p.2 else O_A.Q p.1 τ.1 b0 p.2) c)
          (x_nv, if hAxis then (wstar, 0) else (0, wstar)) := by
      cases hAxis
      · exact hQholA τ.1 b0 (x_nv, (0, wstar)) ⟨mem_of_mem_nhds hSkyA.choose_spec.1, Set.mem_univ _⟩
      · exact hQholA b0 τ.2 (x_nv, (wstar, 0)) ⟨mem_of_mem_nhds hSkyA.choose_spec.1, Set.mem_univ _⟩
    rcases hHol with ⟨c, hEvC, hDiffC⟩
    let pairSeq : ℕ → MPt × (ℂ × ℂ) := fun m => (x_nv, if hAxis then (w (φ m), 0) else (0, w (φ m)))
    have hTendPair : Tendsto pairSeq atTop (𝓝 (x_nv, if hAxis then (wstar, 0) else (0, wstar))) := by
      cases hAxis
      · exact tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hTend)
      · exact tendsto_const_nhds.prodMk_nhds (hTend.prodMk_nhds tendsto_const_nhds)
    rcases Filter.eventually_atTop.mp (hTendPair.eventually hEvC) with ⟨M, hM⟩
    let s : ℕ → P9Pt := fun m =>
      atlasCoord O_A.phiY (mkPt b0 x_nv (w (φ (m + M)))) c
    have hsInC : ∀ m, AtlasInChart O_A.OY (mkPt b0 x_nv (w (φ (m + M)))) c := fun m => by
      have h := hM (m + M) (Nat.le_add_left M m)
      cases hAxis <;> simpa [mkPt, pairSeq] using h
    have hsInA : ∀ m, AtlasInChart O_A.OY (mkPt b0 x_nv (w (φ (m + M)))) a := fun m =>
      hwIn (φ (m + M))
    have hsSame : ∀ m, AtlasSame O_A.OY O_A.phiY (c, s m)
        (a, atlasCoord O_A.phiY (mkPt b0 x_nv (w (φ (m + M)))) a) := fun m =>
      h4hb_same_trans hAtA (h4hb_same_symm hAtA (h4hb_in_same_coord (hsInC m))) (h4hb_in_same_coord (hsInA m))
    have hsTend : Tendsto s atTop (𝓝 (atlasCoord O_A.phiY (mkPt b0 x_nv wstar) c)) := by
      have h1 := hDiffC.continuousAt.tendsto.comp (hTendPair.comp (tendsto_add_atTop_nat M))
      cases hAxis <;> exact h1
    have hphiTend : Tendsto (fun m => O_A.phiY c a (s m)) atTop (𝓝 y0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      rcases exists_nat_one_div_lt hε with ⟨N, hN⟩
      refine ⟨N, fun m hm => ?_⟩
      rw [(hsSame m).2]
      have hDist : dist (atlasCoord O_A.phiY (mkPt b0 x_nv (w (φ (m + M)))) a) y0 <
          1 / ((φ (m + M) : ℝ) + 1) := by
        simpa [Metric.mem_ball, mkPt] using hwBall (φ (m + M))
      have hLe : (N : ℝ) + 1 ≤ (φ (m + M) : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (le_trans hm (le_trans (Nat.le_add_right m M) (hMono.id_le (m + M)))) 1
      have hPos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      exact lt_trans (lt_of_lt_of_le hDist (one_div_le_one_div_of_le hPos hLe)) hN
    have hStarInC : AtlasInChart O_A.OY (mkPt b0 x_nv wstar) c := by
      have h := hEvC.self_of_nhds; cases hAxis <;> simpa [mkPt] using h
    have hHaus := hAtA.2.2.2.2.2.2.2 c a (atlasCoord O_A.phiY (mkPt b0 x_nv wstar) c)
      (h4hb_in_mem hAtA hStarInC).2 y0 hy0 ⟨s, fun m => (hsSame m).1, hsTend, hphiTend⟩
    exact hAvoid b0 wstar hwstar (h4hb_same_trans hAtA (h4hb_in_same_coord hStarInC) hHaus)
  rcases hOne false with ⟨kf, hkf⟩
  rcases hOne true with ⟨kt, hkt⟩
  refine ⟨Metric.ball y0 (1 / ((kf : ℝ) + 1)) ∩ Metric.ball y0 (1 / ((kt : ℝ) + 1)),
    Metric.isOpen_ball.inter Metric.isOpen_ball,
    ⟨Metric.mem_ball_self (by positivity), Metric.mem_ball_self (by positivity)⟩, ?_⟩
  intro z hz hInA hMem
  cases hAxis
  · simp only [Bool.false_eq_true, ↓reduceIte] at hz
    rcases h4hb_p1_disk τ.2 z.2 with ⟨b0, w, hp2, hw⟩
    have hSameP : P1P1Same τ.1 τ.2 z τ.1 b0 (0, w) :=
      ⟨Or.inl ⟨rfl, hz⟩, hp2⟩
    have hSameQ := hSkyAt.1 _ _ _ _ _ _ hSameP
    have hInB : AtlasInChart O_A.OY (O_A.Q x_nv τ.1 b0 (0, w)) a :=
      (h4hb_same_trans hAtA (h4hb_same_symm hAtA hSameQ) (h4hb_in_same_coord hInA)).1
    have hEqC : atlasCoord O_A.phiY (O_A.Q x_nv τ.1 b0 (0, w)) a = atlasCoord O_A.phiY (O_A.Q x_nv τ.1 τ.2 z) a :=
      (h4hb_same_trans hAtA (h4hb_same_symm hAtA hSameQ) (h4hb_in_same_coord hInA)).2
    cases b0
    · exact hkf w hw hInB (by simpa [hEqC] using hMem.1)
    · exact hkt w hw hInB (by simpa [hEqC] using hMem.2)
  · simp only [↓reduceIte] at hz
    rcases h4hb_p1_disk τ.1 z.1 with ⟨b0, w, hp1, hw⟩
    have hSameP : P1P1Same τ.1 τ.2 z b0 τ.2 (w, 0) :=
      ⟨hp1, Or.inl ⟨rfl, hz⟩⟩
    have hSameQ := hSkyAt.1 _ _ _ _ _ _ hSameP
    have hInB : AtlasInChart O_A.OY (O_A.Q x_nv b0 τ.2 (w, 0)) a :=
      (h4hb_same_trans hAtA (h4hb_same_symm hAtA hSameQ) (h4hb_in_same_coord hInA)).1
    have hEqC : atlasCoord O_A.phiY (O_A.Q x_nv b0 τ.2 (w, 0)) a = atlasCoord O_A.phiY (O_A.Q x_nv τ.1 τ.2 z) a :=
      (h4hb_same_trans hAtA (h4hb_same_symm hAtA hSameQ) (h4hb_in_same_coord hInA)).2
    cases b0
    · exact hkf w hw hInB (by simpa [hEqC] using hMem.1)
    · exact hkt w hw hInB (by simpa [hEqC] using hMem.2)

private lemma h4hb_common_sky_cover_nv_pt {Lam : ℂ} {ι α γ : Type} [Fintype α] [Fintype γ]
    {O : IndependentOperatorTuple ι} {O_A : IndependentOperatorTuple α}
    {O_B : IndependentOperatorTuple γ} {rA : α → ι} {rB : γ → ι} {x0 x_nv : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hOA : IsIndependentOperatorObjectV2 Lam O_A)
    (hOB : IsIndependentOperatorObjectV2 Lam O_B)
    (hSkyO : h4HasLocalSkyModuleDataV1 O x0) (hSkyA : h4HasLocalSkyModuleDataV1 O_A x0)
    (hSkyB : h4HasLocalSkyModuleDataV1 O_B x0)
    (hNearA : h4IsOpRefinementNear O O_A rA x0) (hNearB : h4IsOpRefinementNear O O_B rB x0)
    (hSkyO_nv : h4HasLocalSkyModuleDataV1 O x_nv) (hSkyA_nv : h4HasLocalSkyModuleDataV1 O_A x_nv)
    (hSkyB_nv : h4HasLocalSkyModuleDataV1 O_B x_nv)
    (hNearA_nv : h4IsOpRefinementNear O O_A rA x_nv) (hNearB_nv : h4IsOpRefinementNear O O_B rB x_nv)
    {VB : ι → Set P9Pt} {gB : ι × P9Pt → γ × P9Pt}
    (hVBo : ∀ i, IsOpen (VB i) ∧ VB i ⊆ O.UY i)
    (hgB : IsAtlasMapOn O.OY O.phiY O_B.OY O_B.phiY VB gB)
    (hB_equiv : ∀ p q, AtlasMapsTo O.OY O.phiY O_B.OY O_B.phiY VB gB p q ↔
      AtlasMapsTo O_B.OY O_B.phiY O.OY O.phiY O_B.UY (fun u => (rB u.1, u.2)) q p)
    (hBCov : ∀ a b z, AtlasIn O.OY O.phiY VB (O.Q x0 a b z))
    (EA : α → Set P9Pt) (EB : γ → Set P9Pt)
    (hEAo : ∀ a, IsOpen (EA a)) (hEBo : ∀ b, IsOpen (EB b))
    (hEAc : ∀ a b z i, AtlasInChart O_A.OY (O_A.Q x0 a b z) i → atlasCoord O_A.phiY (O_A.Q x0 a b z) i ∈ EA i)
    (hEBc : ∀ a b z j, AtlasInChart O_B.OY (O_B.Q x0 a b z) j → atlasCoord O_B.phiY (O_B.Q x0 a b z) j ∈ EB j)
    (ab : Bool × Bool) (z0 : ℂ × ℂ) :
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
        {q ∈ f1ConicSector | f1PhaseToContact q ∈ U0} (O_B.UOp b) ∧
      (∀ z : ℂ × ℂ,
        AtlasInChart O_A.OY (O_A.Q x_nv (O_A.modPatch a).1 (O_A.modPatch a).2 z) a →
        atlasCoord O_A.phiY (O_A.Q x_nv (O_A.modPatch a).1 (O_A.modPatch a).2 z) a ∈ U0 →
        ((O_A.modPatch a).1 ≠ (O_B.modPatch b).1 → z.1 ≠ 0) ∧
        ((O_A.modPatch a).2 ≠ (O_B.modPatch b).2 → z.2 ≠ 0)) := by
  have hAt := h4hb_at hO; have hAtA := h4hb_at hOA; have hAtB := h4hb_at hOB
  have hDataO := hSkyO.choose_spec.2.2.2 x0 (mem_of_mem_nhds hSkyO.choose_spec.1)
  have hDataA := hSkyA.choose_spec.2.2.2 x0 (mem_of_mem_nhds hSkyA.choose_spec.1)
  have hDataB := hSkyB.choose_spec.2.2.2 x0 (mem_of_mem_nhds hSkyB.choose_spec.1)
  have hDataO_nv := hSkyO_nv.choose_spec.2.2.2 x_nv (mem_of_mem_nhds hSkyO_nv.choose_spec.1)
  have hDataA_nv := hSkyA_nv.choose_spec.2.2.2 x_nv (mem_of_mem_nhds hSkyA_nv.choose_spec.1)
  have hDataB_nv := hSkyB_nv.choose_spec.2.2.2 x_nv (mem_of_mem_nhds hSkyB_nv.choose_spec.1)
  have hQholA := hSkyA.choose_spec.2.2.1
  rcases hDataA.2.2.2.2.2.1 ab.1 ab.2 z0 with ⟨a, hne1, hne2, haIn⟩
  set τ := O_A.modPatch a; set w0 := p1p1Coord ab τ z0
  set y0 := atlasCoord O_A.phiY (O_A.Q x0 τ.1 τ.2 w0) a
  have hy0_A : y0 ∈ O_A.UY a := (h4hb_in_mem hAtA haIn).2
  have hSA := (hNearA.self_of_nhds.1 τ.1 τ.2 w0).2 a haIn
  rcases hBCov τ.1 τ.2 w0 with ⟨⟨k, yk⟩, hkS, hykV⟩
  have hbPick : ∃ b : γ, AtlasInChart O_B.OY (O_B.Q x0 τ.1 τ.2 w0) b ∧
      AtlasSame O.OY O.phiY (rB b, atlasCoord O_B.phiY (O_B.Q x0 τ.1 τ.2 w0) b) (O.Q x0 τ.1 τ.2 w0) ∧
      (τ.1 ≠ (O_B.modPatch b).1 → ∀ (b0 : Bool) (w : ℂ), w ∈ Metric.closedBall (0 : ℂ) 1 →
        ¬ AtlasSame O_A.OY O_A.phiY (O_A.Q x_nv τ.1 b0 (0, w)) (a, y0)) ∧
      (τ.2 ≠ (O_B.modPatch b).2 → ∀ (b0 : Bool) (w : ℂ), w ∈ Metric.closedBall (0 : ℂ) 1 →
        ¬ AtlasSame O_A.OY O_A.phiY (O_A.Q x_nv b0 τ.2 (w, 0)) (a, y0)) := by
    by_cases hOn : ∃ a' b' z', AtlasSame O_A.OY O_A.phiY (O_A.Q x_nv a' b' z') (a, y0)
    · rcases hOn with ⟨a', b', z', hOnS⟩
      rcases hDataB_nv.2.2.2.2.2.1 a' b' z' with ⟨b, hneB1, hneB2, hbIn_nv⟩
      set σ := O_B.modPatch b; set wb := p1p1Coord (a', b') σ z'
      set yb := atlasCoord O_B.phiY (O_B.Q x_nv σ.1 σ.2 wb) b
      have hOnInA : AtlasInChart O_A.OY (O_A.Q x_nv a' b' z') a := hOnS.1
      have hSA_nv := ((hNearA_nv.self_of_nhds.1 a' b' z').2 a hOnInA).1
      have hOnEq : atlasCoord O_A.phiY (O_A.Q x_nv a' b' z') a = y0 := hOnS.2
      rw [hOnEq] at hSA_nv
      have hSB_nv := ((hNearB_nv.self_of_nhds.1 σ.1 σ.2 wb).2 b hbIn_nv).1
      have hP1B := h4hb_p1p1Same_coord (σ := (a', b')) (τ := σ) (q := z') hneB1 hneB2
      have hQO_nv := hDataO_nv.1.1 _ _ _ _ _ _ hP1B
      have hS_yb_Q0 : AtlasSame O.OY O.phiY (rB b, yb) (O.Q x0 τ.1 τ.2 w0) :=
        h4hb_same_trans hAt hSB_nv
          (h4hb_same_trans hAt (h4hb_same_symm hAt hQO_nv)
            (h4hb_same_trans hAt (h4hb_same_symm hAt hSA_nv) hSA.1))
      rcases (hNearB.self_of_nhds.1 τ.1 τ.2 w0).1 with ⟨b1, hb1In, hSB1⟩
      have hMp_b1 : AtlasMapsTo O.OY O.phiY O_B.OY O_B.phiY VB gB (O.Q x0 τ.1 τ.2 w0) (O_B.Q x0 τ.1 τ.2 w0) :=
        (hB_equiv _ _).mpr ⟨(b1, atlasCoord O_B.phiY (O_B.Q x0 τ.1 τ.2 w0) b1),
          h4hb_in_same_coord hb1In, (h4hb_in_mem hAtB hb1In).2, hSB1⟩
      have hMp_b : AtlasMapsTo O.OY O.phiY O_B.OY O_B.phiY VB gB (O.Q x0 τ.1 τ.2 w0) (b, yb) :=
        (hB_equiv _ _).mpr ⟨(b, yb), h4hb_same_refl hAtB (h4hb_in_mem hAtB hbIn_nv).2,
          (h4hb_in_mem hAtB hbIn_nv).2, hS_yb_Q0⟩
      have hEv1 := h4hb_mapsTo_eval hAtB hgB.1 hykV
        (h4hb_mapsTo_congr hAt hAtB hkS (h4hb_same_refl hAtB (h4hb_in_mem hAtB hb1In).1) hMp_b1)
      have hEv2 := h4hb_mapsTo_eval hAtB hgB.1 hykV
        (h4hb_mapsTo_congr hAt hAtB hkS (h4hb_same_refl hAtB (h4hb_in_mem hAtB hbIn_nv).2) hMp_b)
      have hQ0_b : AtlasSame O_B.OY O_B.phiY (O_B.Q x0 τ.1 τ.2 w0) (b, yb) :=
        h4hb_same_trans hAtB (h4hb_same_symm hAtB hEv1) hEv2
      refine ⟨b, hQ0_b.1, by change AtlasSame O.OY O.phiY (rB b, O_B.phiY _ b _) _; rw [hQ0_b.2]; exact hS_yb_Q0,
        fun hne b0 w _ hS => ?_, fun hne b0 w _ hS => ?_⟩
      · have hPP := hDataA_nv.1.2.1.1 _ _ _ _ _ _ (h4hb_same_trans hAtA hS (h4hb_same_symm hAtA hOnS))
        rcases hPP.1 with ⟨hEq, h0⟩ | ⟨_, hnz, _⟩
        · exact hneB1 (hEq ▸ hne) h0.symm
        · exact hnz rfl
      · have hPP := hDataA_nv.1.2.1.1 _ _ _ _ _ _ (h4hb_same_trans hAtA hS (h4hb_same_symm hAtA hOnS))
        rcases hPP.2 with ⟨hEq, h0⟩ | ⟨_, hnz, _⟩
        · exact hneB2 (hEq ▸ hne) h0.symm
        · exact hnz rfl
    · rcases (hNearB.self_of_nhds.1 τ.1 τ.2 w0).1 with ⟨b, hbIn, hSB⟩
      exact ⟨b, hbIn, hSB, fun _ b0 w _ hS => hOn ⟨τ.1, b0, (0, w), hS⟩,
        fun _ b0 w _ hS => hOn ⟨b0, τ.2, (w, 0), hS⟩⟩
  rcases hbPick with ⟨b, hbIn, hSB, hAv1, hAv2⟩
  have hV1 : ∃ V1 : Set P9Pt, IsOpen V1 ∧ y0 ∈ V1 ∧
      ∀ z : ℂ × ℂ, AtlasInChart O_A.OY (O_A.Q x_nv τ.1 τ.2 z) a →
        atlasCoord O_A.phiY (O_A.Q x_nv τ.1 τ.2 z) a ∈ V1 →
        (τ.1 ≠ (O_B.modPatch b).1 → z.1 ≠ 0) := by
    by_cases h1 : τ.1 ≠ (O_B.modPatch b).1
    · rcases h4hb_shrink_avoid_axis hOA hSkyA_nv hy0_A false (hAv1 h1) with ⟨V1, hV1o, hy01, hV1av⟩
      exact ⟨V1, hV1o, hy01, fun z hIn hMem _ hz0 => hV1av z hz0 hIn hMem⟩
    · exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ _ _ h => (h1 h).elim⟩
  have hV2 : ∃ V2 : Set P9Pt, IsOpen V2 ∧ y0 ∈ V2 ∧
      ∀ z : ℂ × ℂ, AtlasInChart O_A.OY (O_A.Q x_nv τ.1 τ.2 z) a →
        atlasCoord O_A.phiY (O_A.Q x_nv τ.1 τ.2 z) a ∈ V2 →
        (τ.2 ≠ (O_B.modPatch b).2 → z.2 ≠ 0) := by
    by_cases h2 : τ.2 ≠ (O_B.modPatch b).2
    · rcases h4hb_shrink_avoid_axis hOA hSkyA_nv hy0_A true (hAv2 h2) with ⟨V2, hV2o, hy02, hV2av⟩
      exact ⟨V2, hV2o, hy02, fun z hIn hMem _ hz0 => hV2av z hz0 hIn hMem⟩
    · exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ _ _ h => (h2 h).elim⟩
  rcases hV1 with ⟨V1, hV1o, hy0V1, hV1p⟩
  rcases hV2 with ⟨V2, hV2o, hy0V2, hV2p⟩
  have hS_ab : AtlasSame O.OY O.phiY (rA a, y0) (rB b, atlasCoord O_B.phiY (O_B.Q x0 τ.1 τ.2 w0) b) :=
    h4hb_same_trans hAt hSA.1 (h4hb_same_symm hAt hSB)
  have hS_ak : AtlasSame O.OY O.phiY (rA a, y0) (k, yk) := h4hb_same_trans hAt hSA.1 hkS
  have hgB_in : AtlasInChart O_B.OY (gB (k, yk)) b := by
    have hMpB : AtlasMapsTo O.OY O.phiY O_B.OY O_B.phiY VB gB (O.Q x0 τ.1 τ.2 w0) (O_B.Q x0 τ.1 τ.2 w0) :=
      (hB_equiv _ _).mpr ⟨(b, atlasCoord O_B.phiY (O_B.Q x0 τ.1 τ.2 w0) b), h4hb_in_same_coord hbIn,
        (h4hb_in_mem hAtB hbIn).2, hSB⟩
    have hEv := h4hb_mapsTo_eval hAtB hgB.1 hykV
      (h4hb_mapsTo_congr hAt hAtB hkS (h4hb_same_refl hAtB (h4hb_in_mem hAtB hbIn).1) hMpB)
    exact (h4hb_same_trans hAtB hEv (h4hb_in_same_coord hbIn)).1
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
      dsimp only [f1ContactSymplect]; rw [h4hb_recovers y0 one_ne_zero, hS_ab.2]; rfl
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
  rcases h4hb_utube_sub hUop2_o hUop2_c hPh2 with ⟨Vy, hVyo, hy0Vy, hVySub⟩
  have hOpGB := (h4hb_open_atlasIn hAtB (fun i => (hVBo i).1) hgB k b).1
  have hS1_o : IsOpen (O.OY (rA a) (rB b) ∩ O.phiY (rA a) (rB b) ⁻¹' (O_B.UY b ∩ EB b)) :=
    (hAt.2.2.2.1 (rA a) (rB b)).continuousOn.isOpen_inter_preimage (hAt.2.1 (rA a) (rB b)).1 ((hAtB.1 b).inter (hEBo b))
  have hS2_o : IsOpen (O.OY (rA a) k ∩ O.phiY (rA a) k ⁻¹' {u | u ∈ VB k ∧ AtlasInChart O_B.OY (gB (k, u)) b}) :=
    (hAt.2.2.2.1 (rA a) k).continuousOn.isOpen_inter_preimage (hAt.2.1 (rA a) k).1 hOpGB
  let U0 : Set P9Pt :=
    O_A.UY a ∩ EA a ∩ (O.OY (rA a) (rB b) ∩ O.phiY (rA a) (rB b) ⁻¹' (O_B.UY b ∩ EB b)) ∩
    (O.OY (rA a) k ∩ O.phiY (rA a) k ⁻¹' {u | u ∈ VB k ∧ AtlasInChart O_B.OY (gB (k, u)) b}) ∩
    (Vy ∩ V1 ∩ V2)
  have hU0o : IsOpen U0 :=
    ((((hAtA.1 a).inter (hEAo a)).inter hS1_o).inter hS2_o).inter ((hVyo.inter hV1o).inter hV2o)
  have hy0U0 : y0 ∈ U0 :=
    ⟨⟨⟨⟨hy0_A, hy0_EA⟩, hS_ab.1, hy0_B⟩, hS_ak.1,
      by change O.phiY (rA a) k y0 ∈ VB k ∧ AtlasInChart O_B.OY (gB (k, O.phiY (rA a) k y0)) b
         rw [hS_ak.2]; exact ⟨hykV, hgB_in⟩⟩, ⟨hy0Vy, hy0V1⟩, hy0V2⟩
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
    fun q hq => (hVySub ⟨hq.1, hq.2.2.1.1⟩).1,
    fun q hq => (hVySub ⟨hq.1, hq.2.2.1.1⟩).2,
    fun z hIn hMem => ⟨hV1p z hIn hMem.2.1.2, hV2p z hIn hMem.2.2⟩⟩

private lemma h4hb_common_sky_cover_nv {Lam : ℂ} {ι α γ : Type} [Fintype α] [Fintype γ]
    {O : IndependentOperatorTuple ι} {O_A : IndependentOperatorTuple α}
    {O_B : IndependentOperatorTuple γ} {rA : α → ι} {rB : γ → ι} {x0 x_nv : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hOA : IsIndependentOperatorObjectV2 Lam O_A)
    (hOB : IsIndependentOperatorObjectV2 Lam O_B)
    (hSkyO : h4HasLocalSkyModuleDataV1 O x0) (hSkyA : h4HasLocalSkyModuleDataV1 O_A x0)
    (hSkyB : h4HasLocalSkyModuleDataV1 O_B x0)
    (hNearA : h4IsOpRefinementNear O O_A rA x0) (hNearB : h4IsOpRefinementNear O O_B rB x0)
    (hSkyO_nv : h4HasLocalSkyModuleDataV1 O x_nv) (hSkyA_nv : h4HasLocalSkyModuleDataV1 O_A x_nv)
    (hSkyB_nv : h4HasLocalSkyModuleDataV1 O_B x_nv)
    (hNearA_nv : h4IsOpRefinementNear O O_A rA x_nv) (hNearB_nv : h4IsOpRefinementNear O O_B rB x_nv)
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
          {q ∈ f1ConicSector | f1PhaseToContact q ∈ U u} (O_B.UOp (pB u)) ∧
        (∀ z : ℂ × ℂ,
          AtlasInChart O_A.OY (O_A.Q x_nv (O_A.modPatch (pA u)).1 (O_A.modPatch (pA u)).2 z) (pA u) →
          atlasCoord O_A.phiY (O_A.Q x_nv (O_A.modPatch (pA u)).1 (O_A.modPatch (pA u)).2 z) (pA u) ∈ U u →
          ((O_A.modPatch (pA u)).1 ≠ (O_B.modPatch (pB u)).1 → z.1 ≠ 0) ∧
          ((O_A.modPatch (pA u)).2 ≠ (O_B.modPatch (pB u)).2 → z.2 ≠ 0))) := by
  let K : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  have hPt := h4hb_common_sky_cover_nv_pt hO hOA hOB hSkyO hSkyA hSkyB hNearA hNearB
    hSkyO_nv hSkyA_nv hSkyB_nv hNearA_nv hNearB_nv hVBo hgB hB_equiv hBCov EA EB hEAo hEBo hEAc hEBc
  choose aPt bPt kPt UPt WzPt hWzO hz0 hWzCov hU0Prop using hPt
  have hFin : ∀ ab : Bool × Bool, ∃ s : Finset (ℂ × ℂ), K ⊆ ⋃ z0 ∈ s, WzPt ab z0 :=
    fun ab => hK.elim_finite_subcover (WzPt ab) (hWzO ab)
      (fun z0 _ => Set.mem_iUnion.mpr ⟨z0, hz0 ab z0⟩)
  choose sFin hsFin using hFin
  let allPts : Finset ((Bool × Bool) × (ℂ × ℂ)) :=
    Finset.biUnion Finset.univ fun ab => (sFin ab).image fun z0 => (ab, z0)
  let e : Fin allPts.card ≃ allPts := (Fintype.equivFinOfCardEq (Fintype.card_coe allPts)).symm
  refine ⟨allPts.card,
    fun u => aPt (e u).1.1 (e u).1.2,
    fun u => bPt (e u).1.1 (e u).1.2,
    fun u => kPt (e u).1.1 (e u).1.2,
    fun u => UPt (e u).1.1 (e u).1.2,
    ?_, fun u => hU0Prop (e u).1.1 (e u).1.2⟩
  intro a1 b1 z
  rcases h4hb_p1_disk a1 z.1 with ⟨a2, w1, hp1, hw1⟩
  rcases h4hb_p1_disk b1 z.2 with ⟨b2, w2, hp2, hw2⟩
  rcases Set.mem_iUnion₂.mp (hsFin (a2, b2) (show (w1, w2) ∈ K from ⟨hw1, hw2⟩)) with ⟨z0, hz0s, hwWz⟩
  have hMem : ((a2, b2), z0) ∈ allPts :=
    Finset.mem_biUnion.mpr ⟨(a2, b2), Finset.mem_univ _, Finset.mem_image.mpr ⟨z0, hz0s, rfl⟩⟩
  let u : Fin allPts.card := e.symm ⟨((a2, b2), z0), hMem⟩
  refine ⟨u, ?_⟩
  have hP := hWzCov (a2, b2) z0 (w1, w2) hwWz
  have heu : (e u).1 = ((a2, b2), z0) := by simp [u]
  dsimp only; rw [heu]
  set τ := O_A.modPatch (aPt (a2, b2) z0)
  have hS12 : P1P1Same a1 b1 z τ.1 τ.2 (p1p1Coord (a2, b2) τ (w1, w2)) :=
    h4hb_p1p1Same_trans ⟨hp1, hp2⟩ (h4hb_p1p1Same_coord hP.1 hP.2.1)
  have hEq := h4hb_p1p1Same_eq_coord hS12
  rw [hEq.2.2]; exact ⟨hEq.1, hEq.2.1, hP.2.2.1, hP.2.2.2⟩

/-! ### 3. Common-Refinement Construction, Comparison Transfer, `kB` Pullback, and Phase Shrinkage -/

private lemma h4hb_oy_eq_and_transfer {Lam : ℂ} {ι α : Type} {m : ℕ} [Fintype α]
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    {O : IndependentOperatorTuple ι} {O_A : IndependentOperatorTuple α}
    {rA : α → ι} {pA : Fin m → α} {U : Fin m → Set P9Pt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hOA : IsIndependentOperatorObjectV2 Lam O_A)
    (hRefA : IsOpFiniteRefinementV2 O O_A rA)
    {VA : ι → Set P9Pt} {gA : ι × P9Pt → α × P9Pt}
    (hgA : IsAtlasMapOn O.OY O.phiY O_A.OY O_A.phiY VA gA)
    (hA_equiv : ∀ p q, AtlasMapsTo O.OY O.phiY O_A.OY O_A.phiY VA gA p q ↔
      AtlasMapsTo O_A.OY O_A.phiY O.OY O.phiY O_A.UY (fun u => (rA u.1, u.2)) q p)
    (R_A : H4C2cChosenRefinement Lam O_A pA U)
    (R_O : H4C2cChosenRefinement Lam O (rA ∘ pA) U) :
    IsCalibratedAffineComparison (opToCalibratedAffine R_A.object) (opToCalibratedAffine O) R_O.fromHom ∧
    IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine R_A.object) R_O.toHom := by
  have hAt := h4hb_at hO; have hAtA := h4hb_at hOA
  have hAtCA := h4hb_at R_A.independent; have hAtCO := h4hb_at R_O.independent
  have hUY_eq : R_A.object.UY = R_O.object.UY := by rw [R_A.chart, R_O.chart]
  have hInj_RO : ∀ a b y y', y ∈ U a → y' ∈ U b →
      AtlasSame O.OY O.phiY (rA (pA a), y) (rA (pA b), y') →
      AtlasSame R_O.object.OY R_O.object.phiY (a, y) (b, y') := fun a b y y' hy hy' hS => by
    have hyO : y ∈ O.UY (rA (pA a)) := (hRefA.1 (pA a)).2.1 ((R_A.finite.1 a).2.1 (R_A.chart.symm ▸ hy))
    have hySrc : y ∈ R_O.toHom.Vsrc (rA (pA a)) := by
      rw [R_O.toSrc]; exact ⟨hyO, a, (hAt.2.2.1 _).1.symm ▸ hyO, by
        change O.phiY (rA (pA a)) (rA (pA a)) y ∈ U a; rw [(hAt.2.2.1 _).2 y hyO]; exact hy⟩
    have hMp1 : AtlasMapsTo O.OY O.phiY R_O.object.OY R_O.object.phiY R_O.toHom.Vsrc R_O.toHom.f
        (rA (pA a), y) (a, y) :=
      R_O.forward.2.2.2.2.2.2.2.2.1 _ _
        ⟨(a, y), h4hb_same_refl hAtCO (R_O.chart.symm ▸ hy), R_O.toTgt.symm ▸ hy,
          by rw [R_O.toInv]; exact h4hb_same_refl hAt hyO⟩
    have hMp2 : AtlasMapsTo O.OY O.phiY R_O.object.OY R_O.object.phiY R_O.toHom.Vsrc R_O.toHom.f
        (rA (pA a), y) (b, y') :=
      R_O.forward.2.2.2.2.2.2.2.2.1 _ _
        ⟨(b, y'), h4hb_same_refl hAtCO (R_O.chart.symm ▸ hy'), R_O.toTgt.symm ▸ hy',
          by rw [R_O.toInv]; exact h4hb_same_symm hAt hS⟩
    have hE1 := h4hb_mapsTo_eval hAtCO R_O.forward.2.2.2.2.2.1.1 hySrc hMp1
    have hE2 := h4hb_mapsTo_eval hAtCO R_O.forward.2.2.2.2.2.1.1 hySrc hMp2
    exact h4hb_same_trans hAtCO (h4hb_same_symm hAtCO hE1) hE2
  have hOY_eq : R_A.object.OY = R_O.object.OY := by
    funext a b; ext y; constructor
    · intro hy
      have hyU : y ∈ U a := Eq.mp (congrArg (y ∈ ·) (congrFun R_A.chart a)) ((hAtCA.2.1 a b).2 hy)
      have hy'U : R_A.object.phiY a b y ∈ U b :=
        Eq.mp (congrArg (R_A.object.phiY a b y ∈ ·) (congrFun R_A.chart b)) ((hAtCA.2.1 b a).2 (hAtCA.2.2.2.2.1 a b hy))
      have hyOA : y ∈ O_A.OY (pA a) (pA b) := (R_A.finite.2.1 a b).1 hy
      have hS_O : AtlasSame O.OY O.phiY (rA (pA a), y) (rA (pA b), R_A.object.phiY a b y) :=
        ⟨(hRefA.2.1 _ _).1 hyOA,
          by rw [← (hRefA.2.2.2.2.2.2.1 _ _ _ hyOA).1, ← (R_A.finite.2.2.2.2.2.2.1 a b y hy).1]⟩
      exact (hInj_RO a b y _ hyU hy'U hS_O).1
    · intro hy
      have hyU : y ∈ U a := Eq.mp (congrArg (y ∈ ·) (congrFun R_O.chart a)) ((hAtCO.2.1 a b).2 hy)
      have hy'U : R_O.object.phiY a b y ∈ U b :=
        Eq.mp (congrArg (R_O.object.phiY a b y ∈ ·) (congrFun R_O.chart b)) ((hAtCO.2.1 b a).2 (hAtCO.2.2.2.2.1 a b hy))
      have hyUA : y ∈ O_A.UY (pA a) := (R_A.finite.1 a).2.1 (R_A.chart.symm ▸ hyU)
      have hy'UA : R_O.object.phiY a b y ∈ O_A.UY (pA b) := (R_A.finite.1 b).2.1 (R_A.chart.symm ▸ hy'U)
      have hS_O : AtlasSame O.OY O.phiY (rA (pA a), y) (rA (pA b), R_O.object.phiY a b y) :=
        ⟨(R_O.finite.2.1 a b).1 hy, by
          change O.phiY (rA (pA a)) (rA (pA b)) y = R_O.object.phiY a b y
          exact (R_O.finite.2.2.2.2.2.2.1 a b y hy).1.symm⟩
      have hMpA1 : AtlasMapsTo O.OY O.phiY O_A.OY O_A.phiY VA gA (rA (pA a), y) (pA a, y) :=
        (hA_equiv _ _).mpr ⟨(pA a, y), h4hb_same_refl hAtA hyUA, hyUA,
          h4hb_same_refl hAt ((hRefA.1 (pA a)).2.1 hyUA)⟩
      have hMpA2 : AtlasMapsTo O.OY O.phiY O_A.OY O_A.phiY VA gA (rA (pA a), y) (pA b, R_O.object.phiY a b y) :=
        (hA_equiv _ _).mpr ⟨(pA b, R_O.object.phiY a b y), h4hb_same_refl hAtA hy'UA, hy'UA, h4hb_same_symm hAt hS_O⟩
      rcases hMpA1 with ⟨p0, hp0S, hp0V, hgp0⟩
      have hEA2 := h4hb_mapsTo_eval hAtA hgA.1 hp0V
        (h4hb_mapsTo_congr hAt hAtA hp0S (h4hb_same_refl hAtA hy'UA) hMpA2)
      have hS_A : AtlasSame O_A.OY O_A.phiY (pA a, y) (pA b, R_O.object.phiY a b y) :=
        h4hb_same_trans hAtA (h4hb_same_symm hAtA hgp0) hEA2
      have hySrcA : y ∈ R_A.toHom.Vsrc (pA a) := by
        rw [R_A.toSrc]; exact ⟨hyUA, a, (hAtA.2.2.1 _).1.symm ▸ hyUA, by rw [(hAtA.2.2.1 _).2 y hyUA]; exact hyU⟩
      have hMpCA1 : AtlasMapsTo O_A.OY O_A.phiY R_A.object.OY R_A.object.phiY R_A.toHom.Vsrc R_A.toHom.f
          (pA a, y) (a, y) :=
        R_A.forward.2.2.2.2.2.2.2.2.1 _ _
          ⟨(a, y), h4hb_same_refl hAtCA (R_A.chart.symm ▸ hyU), R_A.toTgt.symm ▸ hyU,
            by rw [R_A.toInv]; exact h4hb_same_refl hAtA hyUA⟩
      have hMpCA2 : AtlasMapsTo O_A.OY O_A.phiY R_A.object.OY R_A.object.phiY R_A.toHom.Vsrc R_A.toHom.f
          (pA a, y) (b, R_O.object.phiY a b y) :=
        R_A.forward.2.2.2.2.2.2.2.2.1 _ _
          ⟨(b, R_O.object.phiY a b y), h4hb_same_refl hAtCA (R_A.chart.symm ▸ hy'U), R_A.toTgt.symm ▸ hy'U,
            by rw [R_A.toInv]; exact h4hb_same_symm hAtA hS_A⟩
      have hECA1 := h4hb_mapsTo_eval hAtCA R_A.forward.2.2.2.2.2.1.1 hySrcA hMpCA1
      have hECA2 := h4hb_mapsTo_eval hAtCA R_A.forward.2.2.2.2.2.1.1 hySrcA hMpCA2
      exact (h4hb_same_trans hAtCA (h4hb_same_symm hAtCA hECA1) hECA2).1
  have hPhi : ∀ a b, ∀ y ∈ R_O.object.OY a b, R_A.object.phiY a b y = R_O.object.phiY a b y := fun a b y hy => by
    have hyA : y ∈ R_A.object.OY a b := hOY_eq.symm ▸ hy
    rw [(R_A.finite.2.2.2.2.2.2.1 a b y hyA).1, (hRefA.2.2.2.2.2.2.1 _ _ _ ((R_A.finite.2.1 a b).1 hyA)).1]
    exact (R_O.finite.2.2.2.2.2.2.1 a b y hy).1.symm
  have hcY : ∀ a b, ∀ y ∈ R_O.object.OY a b, R_A.object.cY a b y = R_O.object.cY a b y := fun a b y hy => by
    have hyA : y ∈ R_A.object.OY a b := hOY_eq.symm ▸ hy
    rw [(R_A.finite.2.2.2.2.2.2.1 a b y hyA).2.1, (hRefA.2.2.2.2.2.2.1 _ _ _ ((R_A.finite.2.1 a b).1 hyA)).2.1]
    exact (R_O.finite.2.2.2.2.2.2.1 a b y hy).2.1.symm
  have hu1 : ∀ a b, ∀ y ∈ R_O.object.OY a b, R_A.object.u1Shift a b y = R_O.object.u1Shift a b y := fun a b y hy => by
    have hyA : y ∈ R_A.object.OY a b := hOY_eq.symm ▸ hy
    rw [(R_A.finite.2.2.2.2.2.2.1 a b y hyA).2.2, (hRefA.2.2.2.2.2.2.1 _ _ _ ((R_A.finite.2.1 a b).1 hyA)).2.2]
    exact (R_O.finite.2.2.2.2.2.2.1 a b y hy).2.2.symm
  have hAl : ∀ a, ∀ y ∈ R_O.object.UY a, R_A.object.alphaY a y = R_O.object.alphaY a y := fun a y hy => by
    have hyA : y ∈ R_A.object.UY a := hUY_eq.symm ▸ hy
    rw [R_A.finite.2.2.2.2.2.2.2.1 a y hyA, hRefA.2.2.2.2.2.2.2.1 _ _ ((R_A.finite.1 a).2.1 hyA)]
    exact (R_O.finite.2.2.2.2.2.2.2.1 a y hy).symm
  have hQtau : ∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z,
      AtlasSame R_O.object.OY R_O.object.phiY (R_A.object.Q x ab1 ab2 z) (R_O.object.Q x ab1 ab2 z) ∧
      ∀ a, AtlasInChart R_O.object.OY (R_O.object.Q x ab1 ab2 z) a →
        R_A.object.tau x ab1 ab2 z a = R_O.object.tau x ab1 ab2 z a := by
    filter_upwards [hRefA.2.2.2.2.1, R_A.finite.2.2.2.2.1, R_O.finite.2.2.2.2.1] with x h1 h2 h3 ab1 ab2 z
    rcases (h2 ab1 ab2 z).1 with ⟨a, haIn, hSaA⟩
    rcases (h3 ab1 ab2 z).1 with ⟨b, hbIn, hSbO⟩
    have hSaO := ((h1 ab1 ab2 z).2 (pA a) (h4hb_same_symm hAtA hSaA).1).1
    have hEqA : atlasCoord O_A.phiY (O_A.Q x ab1 ab2 z) (pA a) = atlasCoord R_A.object.phiY (R_A.object.Q x ab1 ab2 z) a :=
      (h4hb_same_symm hAtA hSaA).2
    rw [hEqA] at hSaO
    have hSO : AtlasSame O.OY O.phiY (rA (pA a), atlasCoord R_A.object.phiY (R_A.object.Q x ab1 ab2 z) a)
        (rA (pA b), atlasCoord R_O.object.phiY (R_O.object.Q x ab1 ab2 z) b) :=
      h4hb_same_trans hAt hSaO (h4hb_same_symm hAt hSbO)
    have hSab := hInj_RO a b _ _
      (Eq.mp (congrArg (_ ∈ ·) (congrFun R_A.chart a)) (h4hb_in_mem hAtCA haIn).2)
      (Eq.mp (congrArg (_ ∈ ·) (congrFun R_O.chart b)) (h4hb_in_mem hAtCO hbIn).2) hSO
    have hQ1 : AtlasSame R_O.object.OY R_O.object.phiY (R_A.object.Q x ab1 ab2 z)
        (a, atlasCoord R_A.object.phiY (R_A.object.Q x ab1 ab2 z) a) :=
      ⟨hOY_eq ▸ haIn, (hPhi _ _ _ (hOY_eq ▸ haIn)).symm⟩
    have hQsame : AtlasSame R_O.object.OY R_O.object.phiY (R_A.object.Q x ab1 ab2 z) (R_O.object.Q x ab1 ab2 z) :=
      h4hb_same_trans hAtCO hQ1 (h4hb_same_trans hAtCO hSab (h4hb_same_symm hAtCO (h4hb_in_same_coord hbIn)))
    refine ⟨hQsame, fun c hc => ?_⟩
    have hcA : AtlasInChart R_A.object.OY (R_A.object.Q x ab1 ab2 z) c :=
      hOY_eq.symm ▸ (h4hb_same_trans hAtCO hQsame (h4hb_in_same_coord hc)).1
    have h2c := (h2 ab1 ab2 z).2 c hcA
    have h1c := (h1 ab1 ab2 z).2 (pA c) (h4hb_same_symm hAtA h2c.1).1
    have h3c := (h3 ab1 ab2 z).2 c hc
    rw [h2c.2, h1c.2, h3c.2]; rfl
  exact ⟨hCoverAnc.2.2.2.2.1.1 R_O.independent R_A.independent hO hUY_eq hOY_eq hPhi hcY hu1 hAl hQtau R_O.backward,
    hCoverAnc.2.2.2.2.1.2.1 hO R_O.independent R_A.independent hUY_eq hOY_eq hPhi hcY hu1 hAl hQtau R_O.forward⟩

private lemma h4hb_toB_of_kB {Lam : ℂ} {ι γ : Type} {m : ℕ} [Fintype γ]
    {O : IndependentOperatorTuple ι} {O_B : IndependentOperatorTuple γ}
    {O_C : IndependentOperatorTuple (Fin m)} {rB : γ → ι} {rC : Fin m → ι}
    {pB : Fin m → γ} {kB : Fin m → ι} {x0 : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hOB : IsIndependentOperatorObjectV2 Lam O_B)
    (hOC : IsIndependentOperatorObjectV2 Lam O_C)
    (hNearB : h4IsOpRefinementNear O O_B rB x0) (hNearC : h4IsOpRefinementNear O O_C rC x0)
    {VB : ι → Set P9Pt} {gB : ι × P9Pt → γ × P9Pt}
    (hgB : IsAtlasMapOn O.OY O.phiY O_B.OY O_B.phiY VB gB)
    (hB_equiv : ∀ p q, AtlasMapsTo O.OY O.phiY O_B.OY O_B.phiY VB gB p q ↔
      AtlasMapsTo O_B.OY O_B.phiY O.OY O.phiY O_B.UY (fun u => (rB u.1, u.2)) q p)
    (hkB : ∀ u, O_C.UY u ⊆ O.OY (rC u) (kB u) ∧
      ∀ y ∈ O_C.UY u, O.phiY (rC u) (kB u) y ∈ VB (kB u) ∧
        AtlasInChart O_B.OY (gB (kB u, O.phiY (rC u) (kB u) y)) (pB u)) :
    ∀ᶠ x in 𝓝 x0, ∀ a b z u, AtlasInChart O_C.OY (O_C.Q x a b z) u →
      AtlasInChart O_B.OY (O_B.Q x a b z) (pB u) := by
  have hAt := h4hb_at hO; have hAtB := h4hb_at hOB; have hAtC := h4hb_at hOC
  filter_upwards [hNearB, hNearC] with x hNB hNC a b z u hu
  set y := atlasCoord O_C.phiY (O_C.Q x a b z) u
  have hyU : y ∈ O_C.UY u := (h4hb_in_mem hAtC hu).2
  have hSC := ((hNC.1 a b z).2 u hu).1
  rcases (hNB.1 a b z).1 with ⟨b0, hb0, hSB0⟩
  have hMp : AtlasMapsTo O.OY O.phiY O_B.OY O_B.phiY VB gB (O.Q x a b z) (O_B.Q x a b z) :=
    (hB_equiv _ _).mpr ⟨(b0, atlasCoord O_B.phiY (O_B.Q x a b z) b0),
      h4hb_in_same_coord hb0, (h4hb_in_mem hAtB hb0).2, hSB0⟩
  have hSk : AtlasSame O.OY O.phiY (kB u, O.phiY (rC u) (kB u) y) (O.Q x a b z) :=
    h4hb_same_trans hAt (h4hb_same_symm hAt ⟨(hkB u).1 hyU, rfl⟩) hSC
  have hEv := h4hb_mapsTo_eval hAtB hgB.1 ((hkB u).2 y hyU).1
    (h4hb_mapsTo_congr hAt hAtB (h4hb_same_symm hAt hSk) (h4hb_same_refl hAtB (h4hb_in_mem hAtB hb0).1) hMp)
  exact (h4hb_same_trans hAtB (h4hb_same_symm hAtB hEv) (h4hb_in_same_coord ((hkB u).2 y hyU).2)).1

private lemma h4hb_shrink_phase_1 {Lam : ℂ} {ι α γ : Type} {m : ℕ} [Fintype α] [Fintype γ]
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    {O1 : IndependentOperatorTuple ι} {O1_A : IndependentOperatorTuple α}
    {O1_B : IndependentOperatorTuple γ} {O1_C0 : IndependentOperatorTuple (Fin m)}
    {r1A : α → ι} {r1B : γ → ι} {p1A : Fin m → α} {p1B : Fin m → γ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO1B : IsIndependentOperatorObjectV2 Lam O1_B)
    (hO1C0 : IsIndependentOperatorObjectV2 Lam O1_C0)
    (hRef1C0 : IsOpFiniteRefinementV2 O1 O1_C0 (r1A ∘ p1A))
    (hRef1CA0 : IsOpFiniteRefinementV2 O1_A O1_C0 p1A)
    (hSky1C0 : h4HasLocalSkyModuleDataV1 O1_C0 0)
    (hNear1B : h4IsOpRefinementNear O1 O1_B r1B 0)
    (hNear1C0 : h4IsOpRefinementNear O1 O1_C0 (r1A ∘ p1A) 0)
    (hNear1CA0 : h4IsOpRefinementNear O1_A O1_C0 p1A 0)
    (hToB : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z u, AtlasInChart O1_C0.OY (O1_C0.Q x a b z) u →
      AtlasInChart O1_B.OY (O1_B.Q x a b z) (p1B u))
    (hUOpPh : ∀ a, O1_C0.UOp a ⊆ O1.OOp (r1A (p1A a)) (r1B (p1B a))) :
    let r1C := r1A ∘ p1A
    ∃ O1_C : IndependentOperatorTuple (Fin m),
      opToCalibratedAffine O1_C = opToCalibratedAffine O1_C0 ∧
      O1_C.UY = O1_C0.UY ∧ O1_C.OY = O1_C0.OY ∧
      O1_C.Q = O1_C0.Q ∧ O1_C.UOp = O1_C0.UOp ∧
      IsIndependentOperatorObjectV2 Lam O1_C ∧
      IsOpFiniteRefinementV2 O1 O1_C r1C ∧ IsOpFiniteRefinementV2 O1_A O1_C p1A ∧
      h4HasLocalSkyModuleDataV1 O1_C 0 ∧
      h4IsOpRefinementNear O1 O1_C r1C 0 ∧ h4IsOpRefinementNear O1_A O1_C p1A 0 ∧
      (∀ a1 a2, Set.MapsTo (f1ContactSymplect (O1.phiY (r1C a1) (r1B (p1B a1))) (O1.cY (r1C a1) (r1B (p1B a1))))
        (O1_C.OOp a1 a2) (O1_B.OOp (p1B a1) (p1B a2) ∩
          O1.O3Op (r1B (p1B a1)) (r1C a1) (r1C a2) ∩ O1.O3Op (r1B (p1B a1)) (r1B (p1B a2)) (r1C a2))) ∧
      (∀ a1 a2 a3, Set.MapsTo (f1ContactSymplect (O1.phiY (r1C a1) (r1B (p1B a1))) (O1.cY (r1C a1) (r1B (p1B a1))))
        (O1_C.O3Op a1 a2 a3) (O1_B.O3Op (p1B a1) (p1B a2) (p1B a3) ∩
          O1.O4Op (r1B (p1B a1)) (r1C a1) (r1C a2) (r1C a3) ∩
          O1.O4Op (r1B (p1B a1)) (r1B (p1B a2)) (r1C a2) (r1C a3) ∩
          O1.O4Op (r1B (p1B a1)) (r1B (p1B a2)) (r1B (p1B a3)) (r1C a3))) := by
  intro r1C
  have hAt1 := h4hb_at hO1; have hLb1 := h4hb_lb hO1
  let s1 : Fin m → F1PhasePt → F1PhasePt := fun a =>
    f1ContactSymplect (O1.phiY (r1C a) (r1B (p1B a))) (O1.cY (r1C a) (r1B (p1B a)))
  let P2 : Fin m → Fin m → Set F1PhasePt := fun a1 a2 =>
    O1_C0.OOp a1 a2 ∩ s1 a1 ⁻¹' (O1_B.OOp (p1B a1) (p1B a2) ∩
      O1.O3Op (r1B (p1B a1)) (r1C a1) (r1C a2) ∩ O1.O3Op (r1B (p1B a1)) (r1B (p1B a2)) (r1C a2))
  let P3 : Fin m → Fin m → Fin m → Set F1PhasePt := fun a1 a2 a3 =>
    O1_C0.O3Op a1 a2 a3 ∩ s1 a1 ⁻¹' (O1_B.O3Op (p1B a1) (p1B a2) (p1B a3) ∩
      O1.O4Op (r1B (p1B a1)) (r1C a1) (r1C a2) (r1C a3) ∩
      O1.O4Op (r1B (p1B a1)) (r1B (p1B a2)) (r1C a2) (r1C a3) ∩
      O1.O4Op (r1B (p1B a1)) (r1B (p1B a2)) (r1B (p1B a3)) (r1C a3))
  have hP2oc : ∀ a1 a2, IsOpen (P2 a1 a2) ∧ f1IsConic (P2 a1 a2) ∧ P2 a1 a2 ⊆ O1_C0.OOp a1 a2 := fun a1 a2 => by
    have hCont : ContinuousOn (s1 a1) (O1_C0.OOp a1 a2) :=
      (h4hb_symp_contOn hO1 (r1C a1) (r1B (p1B a1))).mono fun q hq => hUOpPh a1 ((hO1C0.1.2.1 a1 a2).2.2 hq)
    refine ⟨hCont.isOpen_inter_preimage (hO1C0.1.2.1 a1 a2).1
      (((hO1B.1.2.1 _ _).1.inter (hO1.1.2.2.1 _ _ _).1).inter (hO1.1.2.2.1 _ _ _).1),
      fun q hq c hc => ⟨(hO1C0.1.2.1 a1 a2).2.1 q hq.1 c hc, by
        rw [Set.mem_preimage]; dsimp only [s1]; rw [h4hb_symp_smul _ _ hc]
        exact ⟨⟨(hO1B.1.2.1 _ _).2.1 _ hq.2.1.1 c hc, (hO1.1.2.2.1 _ _ _).2.1 _ hq.2.1.2 c hc⟩,
          (hO1.1.2.2.1 _ _ _).2.1 _ hq.2.2 c hc⟩⟩, Set.inter_subset_left⟩
  have hP3oc : ∀ a1 a2 a3, IsOpen (P3 a1 a2 a3) ∧ f1IsConic (P3 a1 a2 a3) ∧ P3 a1 a2 a3 ⊆ O1_C0.O3Op a1 a2 a3 := fun a1 a2 a3 => by
    have hCont : ContinuousOn (s1 a1) (O1_C0.O3Op a1 a2 a3) :=
      (h4hb_symp_contOn hO1 (r1C a1) (r1B (p1B a1))).mono fun q hq =>
        hUOpPh a1 ((hO1C0.1.2.1 a1 a2).2.2 ((hO1C0.1.2.2.1 a1 a2 a3).2.2.1 hq))
    refine ⟨hCont.isOpen_inter_preimage (hO1C0.1.2.2.1 a1 a2 a3).1
      ((((hO1B.1.2.2.1 _ _ _).1.inter (hO1.1.2.2.2.1 _ _ _ _).1).inter (hO1.1.2.2.2.1 _ _ _ _).1).inter (hO1.1.2.2.2.1 _ _ _ _).1),
      fun q hq c hc => ⟨(hO1C0.1.2.2.1 a1 a2 a3).2.1 q hq.1 c hc, by
        rw [Set.mem_preimage]; dsimp only [s1]; rw [h4hb_symp_smul _ _ hc]
        exact ⟨⟨⟨(hO1B.1.2.2.1 _ _ _).2.1 _ hq.2.1.1.1 c hc, (hO1.1.2.2.2.1 _ _ _ _).2.1 _ hq.2.1.1.2 c hc⟩,
          (hO1.1.2.2.2.1 _ _ _ _).2.1 _ hq.2.1.2 c hc⟩, (hO1.1.2.2.2.1 _ _ _ _).2.1 _ hq.2.2 c hc⟩⟩, Set.inter_subset_left⟩
  have hEv0 : ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
      (∀ a1 a2, AtlasInChart O1_C0.OY (O1_C0.Q x ab1 ab2 z) a1 → AtlasInChart O1_C0.OY (O1_C0.Q x ab1 ab2 z) a2 →
        f1ContactToPhase (atlasCoord O1_C0.phiY (O1_C0.Q x ab1 ab2 z) a1) t ∈ P2 a1 a2) ∧
      (∀ a1 a2 a3, AtlasInChart O1_C0.OY (O1_C0.Q x ab1 ab2 z) a1 → AtlasInChart O1_C0.OY (O1_C0.Q x ab1 ab2 z) a2 →
        AtlasInChart O1_C0.OY (O1_C0.Q x ab1 ab2 z) a3 →
        f1ContactToPhase (atlasCoord O1_C0.phiY (O1_C0.Q x ab1 ab2 z) a1) t ∈ P3 a1 a2 a3) := by
    filter_upwards [hO1.2.2.2.2.2.2.2.2.1.choose_spec.1, hO1B.2.2.2.2.2.2.2.2.1.choose_spec.1,
      hO1C0.2.2.2.2.2.2.2.2.1.choose_spec.1, hNear1B, hNear1C0, hToB] with x hPh1 hPhB hPhC hNB hNC hTB ab1 ab2 z t ht
    have hD1 := hO1.2.2.2.2.2.2.2.2.1.choose_spec.2.2 x hPh1 ab1 ab2 z
    have hDB := hO1B.2.2.2.2.2.2.2.2.1.choose_spec.2.2 x hPhB ab1 ab2 z
    have hDC := hO1C0.2.2.2.2.2.2.2.2.1.choose_spec.2.2 x hPhC ab1 ab2 z
    have hIn : ∀ a, AtlasInChart O1_C0.OY (O1_C0.Q x ab1 ab2 z) a →
        AtlasInChart O1_B.OY (O1_B.Q x ab1 ab2 z) (p1B a) ∧
        AtlasInChart O1.OY (O1.Q x ab1 ab2 z) (r1C a) ∧
        AtlasInChart O1.OY (O1.Q x ab1 ab2 z) (r1B (p1B a)) ∧
        ∃ t' ≠ 0, s1 a (f1ContactToPhase (atlasCoord O1_C0.phiY (O1_C0.Q x ab1 ab2 z) a) t) =
          f1ContactToPhase (atlasCoord O1.phiY (O1.Q x ab1 ab2 z) (r1B (p1B a))) t' ∧
        atlasCoord O1_B.phiY (O1_B.Q x ab1 ab2 z) (p1B a) =
          atlasCoord O1.phiY (O1.Q x ab1 ab2 z) (r1B (p1B a)) := fun a ha => by
      have haB := hTB ab1 ab2 z a ha
      have hSC := ((hNC.1 ab1 ab2 z).2 a ha).1
      have hSB := ((hNB.1 ab1 ab2 z).2 (p1B a) haB).1
      have hS_ab := h4hb_same_trans hAt1 hSC (h4hb_same_symm hAt1 hSB)
      have hEqB : atlasCoord O1.phiY (O1.Q x ab1 ab2 z) (r1B (p1B a)) =
          atlasCoord O1_B.phiY (O1_B.Q x ab1 ab2 z) (p1B a) := (h4hb_same_symm hAt1 hSB).2
      have hPhiEq : O1.phiY (r1C a) (r1B (p1B a)) (atlasCoord O1_C0.phiY (O1_C0.Q x ab1 ab2 z) a) =
          atlasCoord O1_B.phiY (O1_B.Q x ab1 ab2 z) (p1B a) := hS_ab.2
      refine ⟨haB, (h4hb_same_symm hAt1 hSC).1, (h4hb_same_symm hAt1 hSB).1,
        (O1.cY (r1C a) (r1B (p1B a)) (atlasCoord O1_C0.phiY (O1_C0.Q x ab1 ab2 z) a))⁻¹ * t,
        mul_ne_zero (inv_ne_zero (h4hb_c_ne hAt1 hLb1 hS_ab.1)) ht, ?_, hEqB.symm⟩
      dsimp only [s1, f1ContactSymplect]
      rw [h4hb_recovers _ ht, hPhiEq, ← hEqB]; rfl
    refine ⟨fun a1 a2 h1 h2 => ?_, fun a1 a2 a3 h1 h2 h3 => ?_⟩
    · have hI1 := hIn a1 h1; have hI2 := hIn a2 h2
      rcases hI1.2.2.2 with ⟨t', ht', hEq, hEqB⟩
      refine ⟨(hDC t ht).2.1 a1 a2 h1 h2, ?_⟩
      rw [Set.mem_preimage, hEq]
      exact ⟨⟨by rw [← hEqB]; exact (hDB t' ht').2.1 _ _ hI1.1 hI2.1,
        (hD1 t' ht').2.2.1 _ _ _ hI1.2.2.1 hI1.2.1 hI2.2.1⟩,
        (hD1 t' ht').2.2.1 _ _ _ hI1.2.2.1 hI2.2.2.1 hI2.2.1⟩
    · have hI1 := hIn a1 h1; have hI2 := hIn a2 h2; have hI3 := hIn a3 h3
      rcases hI1.2.2.2 with ⟨t', ht', hEq, hEqB⟩
      refine ⟨(hDC t ht).2.2.1 a1 a2 a3 h1 h2 h3, ?_⟩
      rw [Set.mem_preimage, hEq]
      exact ⟨⟨⟨by rw [← hEqB]; exact (hDB t' ht').2.2.1 _ _ _ hI1.1 hI2.1 hI3.1,
        (hD1 t' ht').2.2.2 _ _ _ _ hI1.2.2.1 hI1.2.1 hI2.2.1 hI3.2.1⟩,
        (hD1 t' ht').2.2.2 _ _ _ _ hI1.2.2.1 hI2.2.2.1 hI2.2.1 hI3.2.1⟩,
        (hD1 t' ht').2.2.2 _ _ _ _ hI1.2.2.1 hI2.2.2.1 hI3.2.2.1 hI3.2.1⟩
  have hSh := hCoverAnc.2.2.1 hO1C0 P2 P3 hP2oc hP3oc hEv0
  refine ⟨_, hSh.1, rfl, rfl, rfl, rfl, hSh.2.1,
    hSh.2.2.2.2.1 hRef1C0, hSh.2.2.2.2.1 hRef1CA0,
    (hSh.2.2.2.2.2 hEv0).1 hSky1C0, (hSh.2.2.2.2.2 hEv0).2 hNear1C0, (hSh.2.2.2.2.2 hEv0).2 hNear1CA0,
    fun a1 a2 q hq => (hSh.2.2.1 a1 a2 hq).2, fun a1 a2 a3 q hq => (hSh.2.2.2.1 a1 a2 a3 hq).2⟩

private lemma h4hb_shrink_phase_2 {Lam : ℂ} {ι α γ : Type} {m : ℕ} [Fintype α] [Fintype γ]
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    {O2 : IndependentOperatorTuple ι} {O2_A : IndependentOperatorTuple α}
    {O2_B : IndependentOperatorTuple γ} {O2_C0 : IndependentOperatorTuple (Fin m)}
    {r2A : α → ι} {r2B : γ → ι} {p2A : Fin m → α} {p2B : Fin m → γ} {x2 : MPt}
    (hO2 : IsIndependentOperatorObjectV2 Lam O2) (hO2B : IsIndependentOperatorObjectV2 Lam O2_B)
    (hO2C0 : IsIndependentOperatorObjectV2 Lam O2_C0)
    (hRef2C0 : IsOpFiniteRefinementV2 O2 O2_C0 (r2A ∘ p2A))
    (hRef2CA0 : IsOpFiniteRefinementV2 O2_A O2_C0 p2A)
    (hSky2_0 : h4HasLocalSkyModuleDataV1 O2 0) (hSky2B_0 : h4HasLocalSkyModuleDataV1 O2_B 0)
    (hSky2C0_0 : h4HasLocalSkyModuleDataV1 O2_C0 0)
    (hNear2B_0 : h4IsOpRefinementNear O2 O2_B r2B 0) (hNear2C0_0 : h4IsOpRefinementNear O2 O2_C0 (r2A ∘ p2A) 0)
    (hSky2_x2 : h4HasLocalSkyModuleDataV1 O2 x2) (hSky2B_x2 : h4HasLocalSkyModuleDataV1 O2_B x2)
    (hSky2C0_x2 : h4HasLocalSkyModuleDataV1 O2_C0 x2)
    (hNear2B_x2 : h4IsOpRefinementNear O2 O2_B r2B x2) (hNear2C0_x2 : h4IsOpRefinementNear O2 O2_C0 (r2A ∘ p2A) x2)
    (hNear2CA0_x2 : h4IsOpRefinementNear O2_A O2_C0 p2A x2)
    (hToB_0 : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z v, AtlasInChart O2_C0.OY (O2_C0.Q x a b z) v →
      AtlasInChart O2_B.OY (O2_B.Q x a b z) (p2B v))
    (hToB_x2 : ∀ᶠ x in 𝓝 x2, ∀ a b z v, AtlasInChart O2_C0.OY (O2_C0.Q x a b z) v →
      AtlasInChart O2_B.OY (O2_B.Q x a b z) (p2B v))
    (hUOpPh : ∀ b, O2_C0.UOp b ⊆ O2.OOp (r2A (p2A b)) (r2B (p2B b))) :
    let r2C := r2A ∘ p2A
    ∃ O2_C : IndependentOperatorTuple (Fin m),
      opToCalibratedAffine O2_C = opToCalibratedAffine O2_C0 ∧
      O2_C.UY = O2_C0.UY ∧ O2_C.OY = O2_C0.OY ∧
      O2_C.Q = O2_C0.Q ∧ O2_C.UOp = O2_C0.UOp ∧
      IsIndependentOperatorObjectV2 Lam O2_C ∧
      IsOpFiniteRefinementV2 O2 O2_C r2C ∧ IsOpFiniteRefinementV2 O2_A O2_C p2A ∧
      h4HasLocalSkyModuleDataV1 O2_C x2 ∧
      h4IsOpRefinementNear O2 O2_C r2C x2 ∧ h4IsOpRefinementNear O2_A O2_C p2A x2 ∧
      (∀ b1 b2, Set.MapsTo (f1ContactSymplect (O2.phiY (r2C b1) (r2B (p2B b1))) (O2.cY (r2C b1) (r2B (p2B b1))))
          (O2_C.OOp b1 b2) (O2_B.OOp (p2B b1) (p2B b2)) ∧
        O2_C.OOp b1 b2 ⊆ O2.O3Op (r2C b1) (r2B (p2B b1)) (r2B (p2B b2)) ∩ O2.O3Op (r2C b1) (r2C b2) (r2B (p2B b2))) ∧
      (∀ b1 b2 b3, Set.MapsTo (f1ContactSymplect (O2.phiY (r2C b1) (r2B (p2B b1))) (O2.cY (r2C b1) (r2B (p2B b1))))
          (O2_C.O3Op b1 b2 b3) (O2_B.O3Op (p2B b1) (p2B b2) (p2B b3)) ∧
        O2_C.O3Op b1 b2 b3 ⊆ O2.O4Op (r2C b1) (r2B (p2B b1)) (r2B (p2B b2)) (r2B (p2B b3)) ∩
          O2.O4Op (r2C b1) (r2C b2) (r2B (p2B b2)) (r2B (p2B b3)) ∩
          O2.O4Op (r2C b1) (r2C b2) (r2C b3) (r2B (p2B b3))) := by
  intro r2C
  have hAt2 := h4hb_at hO2; have hLb2 := h4hb_lb hO2
  let s2 : Fin m → F1PhasePt → F1PhasePt := fun b =>
    f1ContactSymplect (O2.phiY (r2C b) (r2B (p2B b))) (O2.cY (r2C b) (r2B (p2B b)))
  let P2 : Fin m → Fin m → Set F1PhasePt := fun b1 b2 =>
    O2_C0.OOp b1 b2 ∩ s2 b1 ⁻¹' O2_B.OOp (p2B b1) (p2B b2) ∩
      (O2.O3Op (r2C b1) (r2B (p2B b1)) (r2B (p2B b2)) ∩ O2.O3Op (r2C b1) (r2C b2) (r2B (p2B b2)))
  let P3 : Fin m → Fin m → Fin m → Set F1PhasePt := fun b1 b2 b3 =>
    O2_C0.O3Op b1 b2 b3 ∩ s2 b1 ⁻¹' O2_B.O3Op (p2B b1) (p2B b2) (p2B b3) ∩
      (O2.O4Op (r2C b1) (r2B (p2B b1)) (r2B (p2B b2)) (r2B (p2B b3)) ∩
       O2.O4Op (r2C b1) (r2C b2) (r2B (p2B b2)) (r2B (p2B b3)) ∩
       O2.O4Op (r2C b1) (r2C b2) (r2C b3) (r2B (p2B b3)))
  have hP2oc : ∀ b1 b2, IsOpen (P2 b1 b2) ∧ f1IsConic (P2 b1 b2) ∧ P2 b1 b2 ⊆ O2_C0.OOp b1 b2 := fun b1 b2 => by
    have hCont : ContinuousOn (s2 b1) (O2_C0.OOp b1 b2) :=
      (h4hb_symp_contOn hO2 (r2C b1) (r2B (p2B b1))).mono fun q hq => hUOpPh b1 ((hO2C0.1.2.1 b1 b2).2.2 hq)
    refine ⟨(hCont.isOpen_inter_preimage (hO2C0.1.2.1 b1 b2).1 (hO2B.1.2.1 _ _).1).inter
      ((hO2.1.2.2.1 _ _ _).1.inter (hO2.1.2.2.1 _ _ _).1),
      fun q hq c hc => ⟨⟨(hO2C0.1.2.1 b1 b2).2.1 q hq.1.1 c hc, by
        rw [Set.mem_preimage]; dsimp only [s2]; rw [h4hb_symp_smul _ _ hc]; exact (hO2B.1.2.1 _ _).2.1 _ hq.1.2 c hc⟩,
        ⟨(hO2.1.2.2.1 _ _ _).2.1 q hq.2.1 c hc, (hO2.1.2.2.1 _ _ _).2.1 q hq.2.2 c hc⟩⟩,
      fun _ h => h.1.1⟩
  have hP3oc : ∀ b1 b2 b3, IsOpen (P3 b1 b2 b3) ∧ f1IsConic (P3 b1 b2 b3) ∧ P3 b1 b2 b3 ⊆ O2_C0.O3Op b1 b2 b3 := fun b1 b2 b3 => by
    have hCont : ContinuousOn (s2 b1) (O2_C0.O3Op b1 b2 b3) :=
      (h4hb_symp_contOn hO2 (r2C b1) (r2B (p2B b1))).mono fun q hq =>
        hUOpPh b1 ((hO2C0.1.2.1 b1 b2).2.2 ((hO2C0.1.2.2.1 b1 b2 b3).2.2.1 hq))
    refine ⟨(hCont.isOpen_inter_preimage (hO2C0.1.2.2.1 b1 b2 b3).1 (hO2B.1.2.2.1 _ _ _).1).inter
      (((hO2.1.2.2.2.1 _ _ _ _).1.inter (hO2.1.2.2.2.1 _ _ _ _).1).inter (hO2.1.2.2.2.1 _ _ _ _).1),
      fun q hq c hc => ⟨⟨(hO2C0.1.2.2.1 b1 b2 b3).2.1 q hq.1.1 c hc, by
        rw [Set.mem_preimage]; dsimp only [s2]; rw [h4hb_symp_smul _ _ hc]; exact (hO2B.1.2.2.1 _ _ _).2.1 _ hq.1.2 c hc⟩,
        ⟨⟨(hO2.1.2.2.2.1 _ _ _ _).2.1 q hq.2.1.1 c hc, (hO2.1.2.2.2.1 _ _ _ _).2.1 q hq.2.1.2 c hc⟩,
          (hO2.1.2.2.2.1 _ _ _ _).2.1 q hq.2.2 c hc⟩⟩, fun _ h => h.1.1⟩
  have hEvAt : ∀ {x0 : MPt}, h4HasLocalSkyModuleDataV1 O2 x0 → h4HasLocalSkyModuleDataV1 O2_B x0 →
      h4HasLocalSkyModuleDataV1 O2_C0 x0 →
      h4IsOpRefinementNear O2 O2_B r2B x0 → h4IsOpRefinementNear O2 O2_C0 r2C x0 →
      (∀ᶠ x in 𝓝 x0, ∀ a b z v, AtlasInChart O2_C0.OY (O2_C0.Q x a b z) v →
        AtlasInChart O2_B.OY (O2_B.Q x a b z) (p2B v)) →
      ∀ᶠ x in 𝓝 x0, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
        (∀ b1 b2, AtlasInChart O2_C0.OY (O2_C0.Q x ab1 ab2 z) b1 → AtlasInChart O2_C0.OY (O2_C0.Q x ab1 ab2 z) b2 →
          f1ContactToPhase (atlasCoord O2_C0.phiY (O2_C0.Q x ab1 ab2 z) b1) t ∈ P2 b1 b2) ∧
        (∀ b1 b2 b3, AtlasInChart O2_C0.OY (O2_C0.Q x ab1 ab2 z) b1 → AtlasInChart O2_C0.OY (O2_C0.Q x ab1 ab2 z) b2 →
          AtlasInChart O2_C0.OY (O2_C0.Q x ab1 ab2 z) b3 →
          f1ContactToPhase (atlasCoord O2_C0.phiY (O2_C0.Q x ab1 ab2 z) b1) t ∈ P3 b1 b2 b3) := by
    intro x0 hS2 hS2B hS2C hNB hNC hTB
    filter_upwards [hS2.choose_spec.1, hS2B.choose_spec.1, hS2C.choose_spec.1, hNB, hNC, hTB]
      with x hx2 hx2B hx2C hNBx hNCx hTBx ab1 ab2 z t ht
    have hD2 := (hS2.choose_spec.2.2.2 x hx2).2.1 ab1 ab2 z
    have hDB := (hS2B.choose_spec.2.2.2 x hx2B).2.1 ab1 ab2 z
    have hDC := (hS2C.choose_spec.2.2.2 x hx2C).2.1 ab1 ab2 z
    have hIn : ∀ b, AtlasInChart O2_C0.OY (O2_C0.Q x ab1 ab2 z) b →
        AtlasInChart O2_B.OY (O2_B.Q x ab1 ab2 z) (p2B b) ∧
        AtlasInChart O2.OY (O2.Q x ab1 ab2 z) (r2C b) ∧
        AtlasInChart O2.OY (O2.Q x ab1 ab2 z) (r2B (p2B b)) ∧
        atlasCoord O2_C0.phiY (O2_C0.Q x ab1 ab2 z) b = atlasCoord O2.phiY (O2.Q x ab1 ab2 z) (r2C b) ∧
        ∃ t' ≠ 0, s2 b (f1ContactToPhase (atlasCoord O2_C0.phiY (O2_C0.Q x ab1 ab2 z) b) t) =
          f1ContactToPhase (atlasCoord O2_B.phiY (O2_B.Q x ab1 ab2 z) (p2B b)) t' := fun b hb => by
      have hbB := hTBx ab1 ab2 z b hb
      have hSC := ((hNCx.1 ab1 ab2 z).2 b hb).1
      have hSB := ((hNBx.1 ab1 ab2 z).2 (p2B b) hbB).1
      have hS_ab := h4hb_same_trans hAt2 hSC (h4hb_same_symm hAt2 hSB)
      refine ⟨hbB, (h4hb_same_symm hAt2 hSC).1, (h4hb_same_symm hAt2 hSB).1, (h4hb_same_symm hAt2 hSC).2.symm,
        (O2.cY (r2C b) (r2B (p2B b)) (atlasCoord O2_C0.phiY (O2_C0.Q x ab1 ab2 z) b))⁻¹ * t,
        mul_ne_zero (inv_ne_zero (h4hb_c_ne hAt2 hLb2 hS_ab.1)) ht, ?_⟩
      simp only [s2, f1ContactSymplect, h4hb_recovers _ ht, hS_ab.2]; rfl
    refine ⟨fun b1 b2 h1 h2 => ?_, fun b1 b2 b3 h1 h2 h3 => ?_⟩
    · have hI1 := hIn b1 h1; have hI2 := hIn b2 h2
      rcases hI1.2.2.2.2 with ⟨t', ht', hEqS⟩
      refine ⟨⟨(hDC t ht).2.1 b1 b2 h1 h2, by rw [Set.mem_preimage, hEqS]; exact (hDB t' ht').2.1 _ _ hI1.1 hI2.1⟩,
        by rw [hI1.2.2.2.1]; exact (hD2 t ht).2.2.1 _ _ _ hI1.2.1 hI1.2.2.1 hI2.2.2.1,
        by rw [hI1.2.2.2.1]; exact (hD2 t ht).2.2.1 _ _ _ hI1.2.1 hI2.2.1 hI2.2.2.1⟩
    · have hI1 := hIn b1 h1; have hI2 := hIn b2 h2; have hI3 := hIn b3 h3
      rcases hI1.2.2.2.2 with ⟨t', ht', hEqS⟩
      refine ⟨⟨(hDC t ht).2.2.1 b1 b2 b3 h1 h2 h3, by rw [Set.mem_preimage, hEqS]; exact (hDB t' ht').2.2.1 _ _ _ hI1.1 hI2.1 hI3.1⟩,
        ⟨by rw [hI1.2.2.2.1]; exact (hD2 t ht).2.2.2 _ _ _ _ hI1.2.1 hI1.2.2.1 hI2.2.2.1 hI3.2.2.1,
         by rw [hI1.2.2.2.1]; exact (hD2 t ht).2.2.2 _ _ _ _ hI1.2.1 hI2.2.1 hI2.2.2.1 hI3.2.2.1⟩,
        by rw [hI1.2.2.2.1]; exact (hD2 t ht).2.2.2 _ _ _ _ hI1.2.1 hI2.2.1 hI3.2.1 hI3.2.2.1⟩
  have hEv0 := hEvAt hSky2_0 hSky2B_0 hSky2C0_0 hNear2B_0 hNear2C0_0 hToB_0
  have hEvX2 := hEvAt hSky2_x2 hSky2B_x2 hSky2C0_x2 hNear2B_x2 hNear2C0_x2 hToB_x2
  have hSh := hCoverAnc.2.2.1 hO2C0 P2 P3 hP2oc hP3oc hEv0
  refine ⟨_, hSh.1, rfl, rfl, rfl, rfl, hSh.2.1,
    hSh.2.2.2.2.1 hRef2C0, hSh.2.2.2.2.1 hRef2CA0,
    (hSh.2.2.2.2.2 hEvX2).1 hSky2C0_x2, (hSh.2.2.2.2.2 hEvX2).2 hNear2C0_x2,
    (hSh.2.2.2.2.2 hEvX2).2 hNear2CA0_x2,
    fun b1 b2 => ⟨fun q hq => (hSh.2.2.1 b1 b2 hq).1.2, fun q hq => (hSh.2.2.1 b1 b2 hq).2⟩,
    fun b1 b2 b3 => ⟨fun q hq => (hSh.2.2.2.1 b1 b2 b3 hq).1.2, fun q hq => (hSh.2.2.2.1 b1 b2 b3 hq).2⟩⟩

/-! ### 4. Calibrated-Affine Germ Transfer for `c1_C` and `(h1_O, h2_O)` -/

private lemma h4hb_compAff_eval {Lam : ℂ} {ι₁ ι₂ ι₃ : Type}
    {C1 : CalibratedAffineTuple ι₁} {C2 : CalibratedAffineTuple ι₂} {C3 : CalibratedAffineTuple ι₃}
    (hC1 : IsCalibratedAffineObject Lam C1) (hC2 : IsCalibratedAffineObject Lam C2)
    (hC3 : IsCalibratedAffineObject Lam C3)
    {h12 : CalibratedAffineHom ι₁ ι₂} {h23 : CalibratedAffineHom ι₂ ι₃}
    (hM23 : ∀ p q : ι₂ × P9Pt, p.2 ∈ h23.Vsrc p.1 → q.2 ∈ h23.Vsrc q.1 →
      AtlasSame C2.O C2.phi p q → AtlasSame C3.O C3.phi (h23.f p) (h23.f q))
    (hCoc12 : ∀ i i' j j' y y', y ∈ h12.Vsrc i → y' ∈ h12.Vsrc i' →
      AtlasSame C1.O C1.phi (i, y) (i', y') → AtlasInChart C2.O (h12.f (i, y)) j →
      AtlasInChart C2.O (h12.f (i', y')) j' →
      h12.unit i' j' y' * C1.c i i' y = C2.c j j' (atlasCoord C2.phi (h12.f (i, y)) j) * h12.unit i j y ∧
      (h12.unit i' j' y')⁻¹ * C1.a i i' y + h12.shift i' j' y' =
        (C2.c j j' (atlasCoord C2.phi (h12.f (i, y)) j))⁻¹ * h12.shift i j y +
          C2.a j j' (atlasCoord C2.phi (h12.f (i, y)) j))
    (hCoc23 : ∀ j j' k k' w w', w ∈ h23.Vsrc j → w' ∈ h23.Vsrc j' →
      AtlasSame C2.O C2.phi (j, w) (j', w') → AtlasInChart C3.O (h23.f (j, w)) k →
      AtlasInChart C3.O (h23.f (j', w')) k' →
      h23.unit j' k' w' * C2.c j j' w = C3.c k k' (atlasCoord C3.phi (h23.f (j, w)) k) * h23.unit j k w ∧
      (h23.unit j' k' w')⁻¹ * C2.a j j' w + h23.shift j' k' w' =
        (C3.c k k' (atlasCoord C3.phi (h23.f (j, w)) k))⁻¹ * h23.shift j k w +
          C3.a k k' (atlasCoord C3.phi (h23.f (j, w)) k))
    {i : ι₁} {j : ι₂} {k : ι₃} {y : P9Pt} (hy1 : y ∈ h12.Vsrc i) (hV1 : y ∈ C1.U i)
    (hj : AtlasInChart C2.O (h12.f (i, y)) j) (hw : atlasCoord C2.phi (h12.f (i, y)) j ∈ h23.Vsrc j)
    (hk : AtlasInChart C3.O (h23.f (j, atlasCoord C2.phi (h12.f (i, y)) j)) k) :
    let w := atlasCoord C2.phi (h12.f (i, y)) j; let h13 := h4CompAffHom C2 h12 h23
    y ∈ h13.Vsrc i ∧ AtlasSame C3.O C3.phi (h13.f (i, y)) (h23.f (j, w)) ∧
    h13.unit i k y = h23.unit j k w * h12.unit i j y ∧
    h13.shift i k y = (h23.unit j k w)⁻¹ * h12.shift i j y + h23.shift j k w := by
  intro w h13
  have hex : ∃ j', AtlasInChart C2.O (h12.f (i, y)) j' ∧
      atlasCoord C2.phi (h12.f (i, y)) j' ∈ h23.Vsrc j' := ⟨j, hj, hw⟩
  set j' := hex.choose; set w' := atlasCoord C2.phi (h12.f (i, y)) j'
  have hSW := h4hb_same_trans hC2.1.1 (h4hb_same_symm hC2.1.1 (h4hb_in_same_coord hj))
    (h4hb_in_same_coord hex.choose_spec.1)
  have hSF := hM23 (j', w') (j, w) hex.choose_spec.2 hw (h4hb_same_symm hC2.1.1 hSW)
  have hk' : AtlasInChart C3.O (h23.f (j', w')) k :=
    (h4hb_same_trans hC3.1.1 hSF (h4hb_in_same_coord hk)).1
  have h1 := hCoc12 i i j j' y y hy1 hy1 (h4hb_same_refl hC1.1.1 hV1) hj hex.choose_spec.1
  rw [hC1.1.2.1.1.2.1 i y hV1, mul_one, hC1.2.2.2.1.2.1 i y hV1, mul_zero, zero_add] at h1
  have h2 := hCoc23 j j' k k w w' hw hex.choose_spec.2 hSW hk hk'
  have hwkU := (h4hb_in_mem hC3.1.1 hk).2
  rw [hC3.1.2.1.1.2.1 k _ hwkU, one_mul, inv_one, one_mul, hC3.2.2.2.1.2.1 k _ hwkU, add_zero] at h2
  refine ⟨⟨hy1, hex⟩, by simpa [h13, h4CompAffHom, hex] using hSF,
    by simp only [h13, h4CompAffHom, dite_eq_left hex]
       change h23.unit j' k w' * h12.unit i j' y = _
       rw [h1.1, ← mul_assoc, h2.1], ?_⟩
  simp only [h13, h4CompAffHom, dite_eq_left hex]
  change (h23.unit j' k w')⁻¹ * h12.shift i j' y + h23.shift j' k w' = _
  rw [h1.2, mul_add, ← mul_assoc, ← mul_inv, h2.1, add_assoc, h2.2]

private lemma h4hb_compAff_respects {Lam : ℂ} {ι₁ ι₂ ι₃ : Type}
    {C1 : CalibratedAffineTuple ι₁} {C2 : CalibratedAffineTuple ι₂} {C3 : CalibratedAffineTuple ι₃}
    (hC2 : IsCalibratedAffineObject Lam C2)
    {h12 : CalibratedAffineHom ι₁ ι₂} {h23 : CalibratedAffineHom ι₂ ι₃}
    (hR12 : ∀ p q : ι₁ × P9Pt, p.2 ∈ h12.Vsrc p.1 → q.2 ∈ h12.Vsrc q.1 →
      AtlasSame C1.O C1.phi p q → AtlasSame C2.O C2.phi (h12.f p) (h12.f q))
    (hR23 : ∀ p q : ι₂ × P9Pt, p.2 ∈ h23.Vsrc p.1 → q.2 ∈ h23.Vsrc q.1 →
      AtlasSame C2.O C2.phi p q → AtlasSame C3.O C3.phi (h23.f p) (h23.f q)) :
    ∀ p q : ι₁ × P9Pt, p.2 ∈ (h4CompAffHom C2 h12 h23).Vsrc p.1 →
      q.2 ∈ (h4CompAffHom C2 h12 h23).Vsrc q.1 →
      AtlasSame C1.O C1.phi p q →
      AtlasSame C3.O C3.phi ((h4CompAffHom C2 h12 h23).f p) ((h4CompAffHom C2 h12 h23).f q) := by
  intro p q hp hq hsp; simp only [h4CompAffHom, dite_eq_left hp.2, dite_eq_left hq.2]
  exact hR23 _ _ hp.2.choose_spec.2 hq.2.choose_spec.2
    (h4hb_same_trans hC2.1.1 (h4hb_same_symm hC2.1.1 (h4hb_in_same_coord hp.2.choose_spec.1))
      (h4hb_same_trans hC2.1.1 (hR12 p q hp.1 hq.1 hsp) (h4hb_in_same_coord hq.2.choose_spec.1)))

private lemma h4hb_compAff_unit_ne {ι₁ ι₂ ι₃ : Type}
    {C2 : CalibratedAffineTuple ι₂} {C3 : CalibratedAffineTuple ι₃}
    {h12 : CalibratedAffineHom ι₁ ι₂} {h23 : CalibratedAffineHom ι₂ ι₃}
    (hU12 : ∀ i y j, y ∈ h12.Vsrc i → AtlasInChart C2.O (h12.f (i, y)) j → h12.unit i j y ≠ 0)
    (hU23 : ∀ j w k, w ∈ h23.Vsrc j → AtlasInChart C3.O (h23.f (j, w)) k → h23.unit j k w ≠ 0) :
    ∀ i y k, y ∈ (h4CompAffHom C2 h12 h23).Vsrc i →
      AtlasInChart C3.O ((h4CompAffHom C2 h12 h23).f (i, y)) k →
      (h4CompAffHom C2 h12 h23).unit i k y ≠ 0 := by
  intro i y k hy hk; simp only [h4CompAffHom, dite_eq_left hy.2] at hk ⊢
  exact mul_ne_zero (hU23 _ _ k hy.2.choose_spec.2 hk) (hU12 i y _ hy.1 hy.2.choose_spec.1)

private lemma h4hb_compAff_cocycle {Lam : ℂ} {ι₁ ι₂ ι₃ : Type}
    {C1 : CalibratedAffineTuple ι₁} {C2 : CalibratedAffineTuple ι₂} {C3 : CalibratedAffineTuple ι₃}
    (hC2 : IsCalibratedAffineObject Lam C2)
    {h12 : CalibratedAffineHom ι₁ ι₂} {h23 : CalibratedAffineHom ι₂ ι₃}
    (hR12 : ∀ p q : ι₁ × P9Pt, p.2 ∈ h12.Vsrc p.1 → q.2 ∈ h12.Vsrc q.1 →
      AtlasSame C1.O C1.phi p q → AtlasSame C2.O C2.phi (h12.f p) (h12.f q))
    (hCoc12 : ∀ i i' j j' y y', y ∈ h12.Vsrc i → y' ∈ h12.Vsrc i' →
      AtlasSame C1.O C1.phi (i, y) (i', y') → AtlasInChart C2.O (h12.f (i, y)) j →
      AtlasInChart C2.O (h12.f (i', y')) j' →
      h12.unit i' j' y' * C1.c i i' y = C2.c j j' (atlasCoord C2.phi (h12.f (i, y)) j) * h12.unit i j y ∧
      (h12.unit i' j' y')⁻¹ * C1.a i i' y + h12.shift i' j' y' =
        (C2.c j j' (atlasCoord C2.phi (h12.f (i, y)) j))⁻¹ * h12.shift i j y +
          C2.a j j' (atlasCoord C2.phi (h12.f (i, y)) j))
    (hCoc23 : ∀ j j' k k' w w', w ∈ h23.Vsrc j → w' ∈ h23.Vsrc j' →
      AtlasSame C2.O C2.phi (j, w) (j', w') → AtlasInChart C3.O (h23.f (j, w)) k →
      AtlasInChart C3.O (h23.f (j', w')) k' →
      h23.unit j' k' w' * C2.c j j' w = C3.c k k' (atlasCoord C3.phi (h23.f (j, w)) k) * h23.unit j k w ∧
      (h23.unit j' k' w')⁻¹ * C2.a j j' w + h23.shift j' k' w' =
        (C3.c k k' (atlasCoord C3.phi (h23.f (j, w)) k))⁻¹ * h23.shift j k w +
          C3.a k k' (atlasCoord C3.phi (h23.f (j, w)) k)) :
    let h13 := h4CompAffHom C2 h12 h23
    ∀ i i' k k' y y', y ∈ h13.Vsrc i → y' ∈ h13.Vsrc i' →
      AtlasSame C1.O C1.phi (i, y) (i', y') → AtlasInChart C3.O (h13.f (i, y)) k →
      AtlasInChart C3.O (h13.f (i', y')) k' →
      h13.unit i' k' y' * C1.c i i' y = C3.c k k' (atlasCoord C3.phi (h13.f (i, y)) k) * h13.unit i k y ∧
      (h13.unit i' k' y')⁻¹ * C1.a i i' y + h13.shift i' k' y' =
        (C3.c k k' (atlasCoord C3.phi (h13.f (i, y)) k))⁻¹ * h13.shift i k y +
          C3.a k k' (atlasCoord C3.phi (h13.f (i, y)) k) := by
  intro h13 i i' k k' y y' hy hy' hS hk hk'
  simp only [h13, h4CompAffHom, dite_eq_left hy.2, dite_eq_left hy'.2] at hk hk' ⊢
  set j := hy.2.choose; set w := atlasCoord C2.phi (h12.f (i, y)) j
  set j' := hy'.2.choose; set w' := atlasCoord C2.phi (h12.f (i', y')) j'
  have hSW := h4hb_same_trans hC2.1.1 (h4hb_same_symm hC2.1.1 (h4hb_in_same_coord hy.2.choose_spec.1))
    (h4hb_same_trans hC2.1.1 (hR12 (i, y) (i', y') hy.1 hy'.1 hS) (h4hb_in_same_coord hy'.2.choose_spec.1))
  have h1 := hCoc12 i i' j j' y y' hy.1 hy'.1 hS hy.2.choose_spec.1 hy'.2.choose_spec.1
  have h2 := hCoc23 j j' k k' w w' hy.2.choose_spec.2 hy'.2.choose_spec.2 hSW hk hk'
  refine ⟨by rw [mul_assoc, h1.1, ← mul_assoc, h2.1, mul_assoc], ?_⟩
  calc (h23.unit j' k' w' * h12.unit i' j' y')⁻¹ * C1.a i i' y +
        ((h23.unit j' k' w')⁻¹ * h12.shift i' j' y' + h23.shift j' k' w')
      = (h23.unit j' k' w')⁻¹ * ((h12.unit i' j' y')⁻¹ * C1.a i i' y + h12.shift i' j' y') +
        h23.shift j' k' w' := by
          rw [mul_inv, mul_assoc, ← add_assoc, ← mul_add]
    _ = (h23.unit j' k' w' * C2.c j j' w)⁻¹ * h12.shift i j y +
        ((h23.unit j' k' w')⁻¹ * C2.a j j' w + h23.shift j' k' w') := by
          rw [h1.2, mul_add, ← mul_assoc, ← mul_inv, add_assoc]
    _ = (C3.c k k' (atlasCoord C3.phi (h23.f (j, w)) k))⁻¹ *
        ((h23.unit j k w)⁻¹ * h12.shift i j y + h23.shift j k w) +
        C3.a k k' (atlasCoord C3.phi (h23.f (j, w)) k) := by
          rw [h2.1, h2.2, mul_inv, mul_assoc, ← add_assoc, ← mul_add]

private lemma h4hb_compAff_isAtlasMapOn {Lam : ℂ} {ι₁ ι₂ ι₃ : Type}
    {C1 : CalibratedAffineTuple ι₁} {C2 : CalibratedAffineTuple ι₂} {C3 : CalibratedAffineTuple ι₃}
    (hC2 : IsCalibratedAffineObject Lam C2) (hC3 : IsCalibratedAffineObject Lam C3)
    {h12 : CalibratedAffineHom ι₁ ι₂} {h23 : CalibratedAffineHom ι₂ ι₃}
    (hV12o : ∀ i, IsOpen (h12.Vsrc i)) (hV23o : ∀ j, IsOpen (h23.Vsrc j))
    (hM12 : IsAtlasMapOn C1.O C1.phi C2.O C2.phi h12.Vsrc h12.f)
    (hM23 : IsAtlasMapOn C2.O C2.phi C3.O C3.phi h23.Vsrc h23.f) :
    IsAtlasMapOn C1.O C1.phi C3.O C3.phi (h4CompAffHom C2 h12 h23).Vsrc (h4CompAffHom C2 h12 h23).f := by
  refine ⟨h4hb_compAff_respects hC2 hM12.1 hM23.1, fun ⟨i, y⟩ hy => ?_⟩
  rcases hy.2 with ⟨j, hj, hw⟩
  rcases hM23.2 (j, atlasCoord C2.phi (h12.f (i, y)) j) hw with ⟨k, hEvK, hDiffK⟩
  have hOp := h4hb_open_atlasIn hC2.1.1 hV12o hM12 i j
  have hC12 : ContinuousAt (fun y' => atlasCoord C2.phi (h12.f (i, y')) j) y :=
    hOp.2.continuousAt (hOp.1.mem_nhds ⟨hy.1, hj⟩)
  have hD12 : DifferentiableAt ℂ (fun y' => atlasCoord C2.phi (h12.f (i, y')) j) y := by
    rcases hM12.2 (i, y) hy.1 with ⟨j0, hEv0, hD0⟩
    have hj0j : atlasCoord C2.phi (h12.f (i, y)) j0 ∈ C2.O j0 j :=
      (h4hb_same_trans hC2.1.1 (h4hb_same_symm hC2.1.1 (h4hb_in_same_coord hEv0.self_of_nhds)) (h4hb_in_same_coord hj)).1
    have hDtr : DifferentiableAt ℂ (C2.phi j0 j) (atlasCoord C2.phi (h12.f (i, y)) j0) :=
      (hC2.1.1.2.2.2.1 j0 j).differentiableAt ((hC2.1.1.2.1 j0 j).1.mem_nhds hj0j)
    refine (hDtr.comp y hD0).congr_of_eventuallyEq ?_
    filter_upwards [hEv0, hD0.continuousAt.preimage_mem_nhds ((hC2.1.1.2.1 j0 j).1.mem_nhds hj0j)] with y' hy' hO'
    show atlasCoord C2.phi (h12.f (i, y')) j = C2.phi j0 j (atlasCoord C2.phi (h12.f (i, y')) j0)
    exact (h4hb_same_trans hC2.1.1 (h4hb_in_same_coord hy') (h4hb_in_same_coord hO')).2
  have hEvGood : ∀ᶠ y' in 𝓝 y, y' ∈ h12.Vsrc i ∧ AtlasInChart C2.O (h12.f (i, y')) j ∧
      atlasCoord C2.phi (h12.f (i, y')) j ∈ h23.Vsrc j ∧
      AtlasInChart C3.O (h23.f (j, atlasCoord C2.phi (h12.f (i, y')) j)) k := by
    filter_upwards [hOp.1.mem_nhds ⟨hy.1, hj⟩,
      hC12.preimage_mem_nhds ((hV23o j).mem_nhds hw), hC12.eventually hEvK] with y' h1 h2 h3
    exact ⟨h1.1, h1.2, h2, h3⟩
  refine ⟨k, ?_, (hDiffK.comp y hD12).congr_of_eventuallyEq ?_⟩
  · filter_upwards [hEvGood] with y' h'
    have hex : ∃ j', AtlasInChart C2.O (h12.f (i, y')) j' ∧ atlasCoord C2.phi (h12.f (i, y')) j' ∈ h23.Vsrc j' :=
      ⟨j, h'.2.1, h'.2.2.1⟩
    simp only [h4CompAffHom, dite_eq_left hex]
    have hSW := h4hb_same_trans hC2.1.1 (h4hb_same_symm hC2.1.1 (h4hb_in_same_coord hex.choose_spec.1))
      (h4hb_in_same_coord h'.2.1)
    exact (h4hb_same_trans hC3.1.1 (hM23.1 _ _ hex.choose_spec.2 h'.2.2.1 hSW) (h4hb_in_same_coord h'.2.2.2)).1
  · filter_upwards [hEvGood] with y' h'
    have hex : ∃ j', AtlasInChart C2.O (h12.f (i, y')) j' ∧ atlasCoord C2.phi (h12.f (i, y')) j' ∈ h23.Vsrc j' :=
      ⟨j, h'.2.1, h'.2.2.1⟩
    simp only [h4CompAffHom, dite_eq_left hex]
    have hSW := h4hb_same_trans hC2.1.1 (h4hb_same_symm hC2.1.1 (h4hb_in_same_coord hex.choose_spec.1))
      (h4hb_in_same_coord h'.2.1)
    exact (h4hb_same_trans hC3.1.1 (hM23.1 _ _ hex.choose_spec.2 h'.2.2.1 hSW) (h4hb_in_same_coord h'.2.2.2)).2

private lemma h4hb_germEq_of_eval {Lam : ℂ} {ι κ : Type}
    {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    (hC1 : IsCalibratedAffineObject Lam C1) (hC2 : IsCalibratedAffineObject Lam C2)
    {h1 h2 : CalibratedAffineHom ι κ} {W : ι → Set P9Pt}
    (hBase : h1.base =ᶠ[𝓝 (0 : MPt)] h2.base)
    (hW : IsAtlasNbhd C1.U C1.O C1.phi W {p | ∃ a b z, p = C1.Q 0 a b z})
    (hR1 : ∀ p q : ι × P9Pt, p.2 ∈ h1.Vsrc p.1 → q.2 ∈ h1.Vsrc q.1 →
      AtlasSame C1.O C1.phi p q → AtlasSame C2.O C2.phi (h1.f p) (h1.f q))
    (hR2 : ∀ p q : ι × P9Pt, p.2 ∈ h2.Vsrc p.1 → q.2 ∈ h2.Vsrc q.1 →
      AtlasSame C1.O C1.phi p q → AtlasSame C2.O C2.phi (h2.f p) (h2.f q))
    (hCoc1 : ∀ i i' j j' y y', y ∈ h1.Vsrc i → y' ∈ h1.Vsrc i' →
      AtlasSame C1.O C1.phi (i, y) (i', y') → AtlasInChart C2.O (h1.f (i, y)) j →
      AtlasInChart C2.O (h1.f (i', y')) j' →
      h1.unit i' j' y' * C1.c i i' y = C2.c j j' (atlasCoord C2.phi (h1.f (i, y)) j) * h1.unit i j y ∧
      (h1.unit i' j' y')⁻¹ * C1.a i i' y + h1.shift i' j' y' =
        (C2.c j j' (atlasCoord C2.phi (h1.f (i, y)) j))⁻¹ * h1.shift i j y +
          C2.a j j' (atlasCoord C2.phi (h1.f (i, y)) j))
    (hCoc2 : ∀ i i' j j' y y', y ∈ h2.Vsrc i → y' ∈ h2.Vsrc i' →
      AtlasSame C1.O C1.phi (i, y) (i', y') → AtlasInChart C2.O (h2.f (i, y)) j →
      AtlasInChart C2.O (h2.f (i', y')) j' →
      h2.unit i' j' y' * C1.c i i' y = C2.c j j' (atlasCoord C2.phi (h2.f (i, y)) j) * h2.unit i j y ∧
      (h2.unit i' j' y')⁻¹ * C1.a i i' y + h2.shift i' j' y' =
        (C2.c j j' (atlasCoord C2.phi (h2.f (i, y)) j))⁻¹ * h2.shift i j y +
          C2.a j j' (atlasCoord C2.phi (h2.f (i, y)) j))
    (hEval : ∀ i y, y ∈ W i → y ∈ h1.Vsrc i ∧ y ∈ h2.Vsrc i ∧
      AtlasSame C2.O C2.phi (h1.f (i, y)) (h2.f (i, y)) ∧
      ∃ j, AtlasInChart C2.O (h1.f (i, y)) j ∧ h1.unit i j y = h2.unit i j y ∧ h1.shift i j y = h2.shift i j y) :
    CalibratedAffineComparisonGermEq C1 C2 h1 h2 := by
  have hEvalAll : ∀ i y, y ∈ W i → y ∈ h1.Vsrc i ∧ y ∈ h2.Vsrc i ∧
      AtlasSame C2.O C2.phi (h1.f (i, y)) (h2.f (i, y)) ∧
      ∀ k, AtlasInChart C2.O (h1.f (i, y)) k → h1.unit i k y = h2.unit i k y ∧ h1.shift i k y = h2.shift i k y := by
    intro i y hy
    rcases hEval i y hy with ⟨hy1, hy2, hSf, j, hj1, hu, hs⟩
    refine ⟨hy1, hy2, hSf, fun k hk1 => ?_⟩
    have hj2 : AtlasInChart C2.O (h2.f (i, y)) j :=
      (h4hb_same_trans hC2.1.1 (h4hb_same_symm hC2.1.1 hSf) (h4hb_in_same_coord hj1)).1
    have hk2 : AtlasInChart C2.O (h2.f (i, y)) k :=
      (h4hb_same_trans hC2.1.1 (h4hb_same_symm hC2.1.1 hSf) (h4hb_in_same_coord hk1)).1
    have hEqJ : atlasCoord C2.phi (h2.f (i, y)) j = atlasCoord C2.phi (h1.f (i, y)) j :=
      (h4hb_same_trans hC2.1.1 (h4hb_same_symm hC2.1.1 hSf) (h4hb_in_same_coord hj1)).2
    have h1jk := hCoc1 i i j k y y hy1 hy1 (h4hb_same_refl hC1.1.1 ((hW.1 i).2 hy)) hj1 hk1
    have h2jk := hCoc2 i i j k y y hy2 hy2 (h4hb_same_refl hC1.1.1 ((hW.1 i).2 hy)) hj2 hk2
    rw [hC1.1.2.1.1.2.1 i y ((hW.1 i).2 hy), mul_one, hC1.2.2.2.1.2.1 i y ((hW.1 i).2 hy), mul_zero, zero_add] at h1jk h2jk
    rw [hEqJ] at h2jk
    exact ⟨by rw [h1jk.1, h2jk.1, hu], by rw [h1jk.2, h2jk.2, hs]⟩
  refine ⟨hBase, W, hW,
    fun _ ⟨q, hpq, hq⟩ => ⟨⟨q, hpq, (hEvalAll q.1 q.2 hq).1⟩, ⟨q, hpq, (hEvalAll q.1 q.2 hq).2.1⟩⟩,
    fun p q ⟨r, hpr, hr⟩ => let he := hEvalAll r.1 r.2 hr
      ⟨fun ⟨p0, hpp0, hp01, hf⟩ => ⟨r, hpr, he.2.1,
          h4hb_same_trans hC2.1.1 (h4hb_same_symm hC2.1.1 he.2.2.1)
            (h4hb_same_trans hC2.1.1 (hR1 r p0 he.1 hp01
              (h4hb_same_trans hC1.1.1 (h4hb_same_symm hC1.1.1 hpr) hpp0)) hf)⟩,
       fun ⟨p0, hpp0, hp02, hf⟩ => ⟨r, hpr, he.1,
          h4hb_same_trans hC2.1.1 he.2.2.1
            (h4hb_same_trans hC2.1.1 (hR2 r p0 he.2.1 hp02
              (h4hb_same_trans hC1.1.1 (h4hb_same_symm hC1.1.1 hpr) hpp0)) hf)⟩⟩,
    fun a1 a2 b y1 y2 hy1 hy2 ⟨r, hpr, hr⟩ hSame hb1 hb2 => ?_⟩
  have hEr := hEvalAll r.1 r.2 hr
  have hbr : AtlasInChart C2.O (h1.f r) b :=
    (h4hb_same_trans hC2.1.1 (hR1 r (a1, y1) hEr.1 hy1 (h4hb_same_symm hC1.1.1 hpr))
      (h4hb_in_same_coord hb1)).1
  have hC1c := hCoc1 r.1 a1 b b r.2 y1 hEr.1 hy1 (h4hb_same_symm hC1.1.1 hpr) hbr hb1
  have hbr2 : AtlasInChart C2.O (h2.f r) b :=
    (h4hb_same_trans hC2.1.1 (h4hb_same_symm hC2.1.1 hEr.2.2.1) (h4hb_in_same_coord hbr)).1
  have hC2c := hCoc2 r.1 a2 b b r.2 y2 hEr.2.1 hy2
    (h4hb_same_trans hC1.1.1 (h4hb_same_symm hC1.1.1 hpr) hSame) hbr2 hb2
  have hu1 := (h4hb_in_mem hC2.1.1 hbr).2; have hu2 := (h4hb_in_mem hC2.1.1 hbr2).2
  rw [hC2.1.2.1.1.2.1 b _ hu1, one_mul, inv_one, one_mul, hC2.2.2.2.1.2.1 b _ hu1, add_zero] at hC1c
  rw [hC2.1.2.1.1.2.1 b _ hu2, one_mul, inv_one, one_mul, hC2.2.2.2.1.2.1 b _ hu2, add_zero,
      ← (hEr.2.2.2 b hbr).1, ← (hEr.2.2.2 b hbr).2] at hC2c
  have hSra1 := h4hb_same_symm hC1.1.1 hpr
  have hc_coc : C1.c a1 a2 y1 * C1.c r.1 a1 r.2 = C1.c r.1 a2 r.2 := by
    have := hC1.1.2.1.1.2.2 r.1 a1 a2 r.2 hSra1.1 (by rw [hSra1.2]; exact hSame.1); rwa [hSra1.2] at this
  have ha_coc : (C1.c a1 a2 y1)⁻¹ * C1.a r.1 a1 r.2 + C1.a a1 a2 y1 = C1.a r.1 a2 r.2 := by
    have := hC1.2.2.2.1.2.2 r.1 a1 a2 r.2 hSra1.1 (by rw [hSra1.2]; exact hSame.1)
    rw [hSra1.2, add_comm] at this; exact this.symm
  have hc_r := h4hb_c_ne hC1.1.1 hC1.1.2.1.1 hSra1.1
  have hEqU : h2.unit a2 b y2 * C1.c a1 a2 y1 = h1.unit a1 b y1 :=
    mul_right_cancel₀ hc_r (by rw [mul_assoc, hc_coc, hC2c.1, ← hC1c.1])
  have hs1 : h1.shift a1 b y1 = h1.shift r.1 b r.2 - (h1.unit a1 b y1)⁻¹ * C1.a r.1 a1 r.2 :=
    eq_sub_of_add_eq' hC1c.2
  have hs2 : h2.shift a2 b y2 = h1.shift r.1 b r.2 - (h2.unit a2 b y2)⁻¹ * C1.a r.1 a2 r.2 :=
    eq_sub_of_add_eq' hC2c.2
  refine ⟨hEqU, ?_⟩
  rw [hs1, hs2, ← ha_coc, ← hEqU, mul_add, mul_inv, mul_assoc, ← sub_sub, add_comm, sub_add_cancel]

private lemma h4hb_c1C_germ_eq {Lam : ℂ} {ι κ α β : Type} {m n : ℕ} [Fintype α] [Fintype β]
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1_A : IndependentOperatorTuple α} {O2_A : IndependentOperatorTuple β}
    {O1_C : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {r1A : α → ι} {r2A : β → κ} {p1A : Fin m → α} {p2A : Fin n → β}
    {h_from1A : CalibratedAffineHom α ι} {h_to2A : CalibratedAffineHom κ β}
    {h_from1C : CalibratedAffineHom (Fin m) ι} {h_to2C : CalibratedAffineHom κ (Fin n)}
    {h_from1CA : CalibratedAffineHom (Fin m) α} {h_to2AC : CalibratedAffineHom β (Fin n)}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h1_O : CalibratedAffineHom ι κ} {c1 : OpPhysicalComparison α β}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1A : IsIndependentOperatorObjectV2 Lam O1_A) (hO2A : IsIndependentOperatorObjectV2 Lam O2_A)
    (hO1C : IsIndependentOperatorObjectV2 Lam O1_C) (hO2C : IsIndependentOperatorObjectV2 Lam O2_C)
    (hRef1A : IsOpFiniteRefinementV2 O1 O1_A r1A) (hRef2A : IsOpFiniteRefinementV2 O2 O2_A r2A)
    (hRef1C : IsOpFiniteRefinementV2 O1 O1_C (r1A ∘ p1A)) (hRef2C : IsOpFiniteRefinementV2 O2 O2_C (r2A ∘ p2A))
    (hRef1CA : IsOpFiniteRefinementV2 O1_A O1_C p1A) (hRef2CA : IsOpFiniteRefinementV2 O2_A O2_C p2A)
    (hSky2_O : h4HasLocalSkyModuleDataV1 O2 (h1_O.base 0))
    (hSky2_A : h4HasLocalSkyModuleDataV1 O2_A (h1_O.base 0))
    (hSky2_C : h4HasLocalSkyModuleDataV1 O2_C (h1_O.base 0))
    (hNear2A : h4IsOpRefinementNear O2 O2_A r2A (h1_O.base 0))
    (hNear2C : h4IsOpRefinementNear O2 O2_C (r2A ∘ p2A) (h1_O.base 0))
    (hNear2CA : h4IsOpRefinementNear O2_A O2_C p2A (h1_O.base 0))
    (hf1A_b : h_from1A.base = id) (hf1A_v : h_from1A.Vsrc = O1_A.UY) (hf1A_f : h_from1A.f = fun p => (r1A p.1, p.2))
    (hf1A_c : IsCalibratedAffineComparison (opToCalibratedAffine O1_A) (opToCalibratedAffine O1) h_from1A)
    (ht2A_b : h_to2A.base = id) (ht2A_v : h_to2A.Vtgt = O2_A.UY) (ht2A_f : h_to2A.fInv = fun p => (r2A p.1, p.2))
    (ht2A_c : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2_A) h_to2A)
    (ht2A_cov : ∀ a b z j, AtlasInChart O2.OY (O2.Q (h1_O.base 0) a b z) j →
      atlasCoord O2.phiY (O2.Q (h1_O.base 0) a b z) j ∈ h_to2A.Vsrc j)
    (hf1C_b : h_from1C.base = id) (hf1C_v : h_from1C.Vsrc = O1_C.UY) (hf1C_f : h_from1C.f = fun p => ((r1A ∘ p1A) p.1, p.2))
    (hf1C_c : IsCalibratedAffineComparison (opToCalibratedAffine O1_C) (opToCalibratedAffine O1) h_from1C)
    (ht2C_b : h_to2C.base = id) (ht2C_v : h_to2C.Vtgt = O2_C.UY) (ht2C_f : h_to2C.fInv = fun p => ((r2A ∘ p2A) p.1, p.2))
    (ht2C_c : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2_C) h_to2C)
    (ht2C_cov : ∀ a b z j, AtlasInChart O2.OY (O2.Q (h1_O.base 0) a b z) j →
      atlasCoord O2.phiY (O2.Q (h1_O.base 0) a b z) j ∈ h_to2C.Vsrc j)
    (hf1CA_b : h_from1CA.base = id) (hf1CA_v : h_from1CA.Vsrc = O1_C.UY) (hf1CA_f : h_from1CA.f = fun p => (p1A p.1, p.2))
    (hf1CA_c : IsCalibratedAffineComparison (opToCalibratedAffine O1_C) (opToCalibratedAffine O1_A) h_from1CA)
    (ht2AC_b : h_to2AC.base = id) (ht2AC_v : h_to2AC.Vtgt = O2_C.UY) (ht2AC_f : h_to2AC.fInv = fun p => (p2A p.1, p.2))
    (ht2AC_c : IsCalibratedAffineComparison (opToCalibratedAffine O2_A) (opToCalibratedAffine O2_C) h_to2AC)
    (ht2AC_src : ∀ v z, z ∈ O2_C.UY v → z ∈ h_to2AC.Vsrc (p2A v))
    (hU1C_vsrc : ∀ u, O1_C.UY u ⊆ c1.affHom.Vsrc (p1A u))
    (hArr1O : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h1_O c1.spin)
    (hArrC1 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_A) (opToCalibratedAffine O2_A) rho E phi psi c1.affHom c1.spin)
    (hGerm1A : CalibratedAffineComparisonGermEq (opToCalibratedAffine O1_A) (opToCalibratedAffine O2_A)
      c1.affHom (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1A h1_O) h_to2A)) :
    CalibratedAffineComparisonGermEq (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
      (h4CompAffHom (opToCalibratedAffine O2_A) (h4CompAffHom (opToCalibratedAffine O1_A) h_from1CA c1.affHom) h_to2AC)
      (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1C h1_O) h_to2C) := by
  let x2 := h1_O.base 0
  let C1 := opToCalibratedAffine O1; let C2 := opToCalibratedAffine O2
  let C1A := opToCalibratedAffine O1_A; let C2A := opToCalibratedAffine O2_A
  let C1C := opToCalibratedAffine O1_C; let C2C := opToCalibratedAffine O2_C
  let r1C := r1A ∘ p1A; let r2C := r2A ∘ p2A
  let hMid1 := h4CompAffHom C1A h_from1CA c1.affHom
  let h1 := h4CompAffHom C2A hMid1 h_to2AC
  let hMid2 := h4CompAffHom C1 h_from1C h1_O
  let h2 := h4CompAffHom C2 hMid2 h_to2C
  let hMidA := h4CompAffHom C1 h_from1A h1_O
  let hCompA := h4CompAffHom C2 hMidA h_to2A
  have hAt1 := h4hb_at hO1; have hAt2 := h4hb_at hO2
  have hAt1A := h4hb_at hO1A; have hAt2A := h4hb_at hO2A
  have hAt1C := h4hb_at hO1C; have hAt2C := h4hb_at hO2C
  rcases hGerm1A.2 with ⟨VG1, hVG1⟩
  have hBaseEq : h1.base =ᶠ[𝓝 (0 : MPt)] h2.base := by
    have h1b : h1.base = c1.affHom.base := by funext x; dsimp only [h1, hMid1, h4CompAffHom]; rw [hf1CA_b, ht2AC_b]; rfl
    have h2b : h2.base = h1_O.base := by funext x; dsimp only [h2, hMid2, h4CompAffHom]; rw [hf1C_b, ht2C_b]; rfl
    have hAb : hCompA.base = h1_O.base := by funext x; dsimp only [hCompA, hMidA, h4CompAffHom]; rw [hf1A_b, ht2A_b]; rfl
    rw [h1b, h2b]; exact hGerm1A.1.trans (Filter.EventuallyEq.of_eq hAb)
  rcases hCoverAnc.2.2.2.2.1.2.2 hO1A hO1C hRef1CA hf1CA_v hf1CA_f hf1CA_c with ⟨W1CA_s, hW1CA⟩
  rcases hCoverAnc.2.2.2.2.1.2.2 hO1 hO1A hRef1A hf1A_v hf1A_f hf1A_c with ⟨W1A_s, hW1A⟩
  rcases hCoverAnc.2.2.2.2.1.2.2 hO1 hO1C hRef1C hf1C_v hf1C_f hf1C_c with ⟨W1C_s, hW1C⟩
  rcases hAffGerm.2.2.2.2.2.1.2.2.2.1 hO2 hO2A hRef2A hSky2_O hSky2_A hNear2A ht2A_v ht2A_f ht2A_c with ⟨Φ2A, hPhi2A⟩
  rcases hAffGerm.2.2.2.2.2.1.2.2.2.1 hO2A hO2C hRef2CA hSky2_A hSky2_C hNear2CA ht2AC_v ht2AC_f ht2AC_c with ⟨Φ2AC, hPhi2AC⟩
  rcases hAffGerm.2.2.2.2.2.1.2.2.2.1 hO2 hO2C hRef2C hSky2_O hSky2_C hNear2C ht2C_v ht2C_f ht2C_c with ⟨Φ2C, hPhi2C⟩
  let W2A_0 : β → Set P9Pt := fun j => interior {w ∈ O2_A.UY j | Φ2A j w = 0}
  let W2AC_0 : Fin n → Set P9Pt := fun v => interior {w ∈ O2_C.UY v | Φ2AC v w = 0}
  let W2C_0 : Fin n → Set P9Pt := fun v => interior {w ∈ O2_C.UY v | Φ2C v w = 0}
  have hW2A_all : ∀ a b z j, AtlasInChart O2_A.OY (O2_A.Q x2 a b z) j → atlasCoord O2_A.phiY (O2_A.Q x2 a b z) j ∈ W2A_0 j := by
    intro a b z j hj; rw [mem_interior_iff_mem_nhds]
    filter_upwards [(hAt2A.1 j).mem_nhds (h4hb_in_mem hAt2A hj).2,
      hAffGerm.2.2.2.2.2.1.2.2.2.2 hO2A hSky2_A hj hPhi2A.2.2] with w hw ⟨u, hu0, z', hj', hEq⟩
    exact ⟨hw, hEq ▸ hu0 a b z' j hj'⟩
  have hW2AC_all : ∀ a b z v, AtlasInChart O2_C.OY (O2_C.Q x2 a b z) v → atlasCoord O2_C.phiY (O2_C.Q x2 a b z) v ∈ W2AC_0 v := by
    intro a b z v hv; rw [mem_interior_iff_mem_nhds]
    filter_upwards [(hAt2C.1 v).mem_nhds (h4hb_in_mem hAt2C hv).2,
      hAffGerm.2.2.2.2.2.1.2.2.2.2 hO2C hSky2_C hv hPhi2AC.2.2] with w hw ⟨u, hu0, z', hv', hEq⟩
    exact ⟨hw, hEq ▸ hu0 a b z' v hv'⟩
  have hW2C_all : ∀ a b z v, AtlasInChart O2_C.OY (O2_C.Q x2 a b z) v → atlasCoord O2_C.phiY (O2_C.Q x2 a b z) v ∈ W2C_0 v := by
    intro a b z v hv; rw [mem_interior_iff_mem_nhds]
    filter_upwards [(hAt2C.1 v).mem_nhds (h4hb_in_mem hAt2C hv).2,
      hAffGerm.2.2.2.2.2.1.2.2.2.2 hO2C hSky2_C hv hPhi2C.2.2] with w hw ⟨u, hu0, z', hv', hEq⟩
    exact ⟨hw, hEq ▸ hu0 a b z' v hv'⟩
  have hMid1_resp := h4hb_compAff_respects (h4hb_cal hO1A) hf1CA_c.2.2.2.2.2.1.1 hArrC1.2.2.2.2.2.2.1.1
  have h1_resp := h4hb_compAff_respects (h4hb_cal hO2A) hMid1_resp ht2AC_c.2.2.2.2.2.1.1
  have hMid2_resp := h4hb_compAff_respects (h4hb_cal hO1) hf1C_c.2.2.2.2.2.1.1 hArr1O.2.2.2.2.2.2.1.1
  have h2_resp := h4hb_compAff_respects (h4hb_cal hO2) hMid2_resp ht2C_c.2.2.2.2.2.1.1
  have hMidA_resp := h4hb_compAff_respects (h4hb_cal hO1) hf1A_c.2.2.2.2.2.1.1 hArr1O.2.2.2.2.2.2.1.1
  have hCompA_resp := h4hb_compAff_respects (h4hb_cal hO2) hMidA_resp ht2A_c.2.2.2.2.2.1.1
  have hMid1_coc := h4hb_compAff_cocycle (h4hb_cal hO1A) hf1CA_c.2.2.2.2.2.1.1
    hf1CA_c.2.2.2.2.2.2.2.2.2.2.2.1 hArrC1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h1_coc := h4hb_compAff_cocycle (h4hb_cal hO2A) hMid1_resp hMid1_coc
    ht2AC_c.2.2.2.2.2.2.2.2.2.2.2.1
  have hMid2_coc := h4hb_compAff_cocycle (h4hb_cal hO1) hf1C_c.2.2.2.2.2.1.1
    hf1C_c.2.2.2.2.2.2.2.2.2.2.2.1 hArr1O.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h2_coc := h4hb_compAff_cocycle (h4hb_cal hO2) hMid2_resp hMid2_coc
    ht2C_c.2.2.2.2.2.2.2.2.2.2.2.1
  have hMidA_coc := h4hb_compAff_cocycle (h4hb_cal hO1) hf1A_c.2.2.2.2.2.1.1
    hf1A_c.2.2.2.2.2.2.2.2.2.2.2.1 hArr1O.2.2.2.2.2.2.2.2.2.2.2.2.1
  let W : Fin m → Set P9Pt := fun u => interior {y ∈ O1_C.UY u |
    y ∈ W1CA_s u ∧ y ∈ W1C_s u ∧ y ∈ W1A_s (p1A u) ∧
    ∃ (a0 : α) (i : ι) (j : κ) (v : Fin n),
      AtlasInChart O1_A.OY (p1A u, y) a0 ∧ O1_A.phiY (p1A u) a0 y ∈ VG1 a0 ∧
      AtlasInChart O1.OY (r1C u, y) i ∧ O1.phiY (r1C u) i y ∈ h1_O.Vsrc i ∧
      AtlasInChart O2.OY (h1_O.f (i, O1.phiY (r1C u) i y)) j ∧
      atlasCoord O2.phiY (h1_O.f (i, O1.phiY (r1C u) i y)) j ∈ h_to2A.Vsrc j ∩ h_to2C.Vsrc j ∧
      AtlasInChart O2_C.OY (h_to2C.f (j, atlasCoord O2.phiY (h1_O.f (i, O1.phiY (r1C u) i y)) j)) v ∧
      atlasCoord O2_C.phiY (h_to2C.f (j, atlasCoord O2.phiY (h1_O.f (i, O1.phiY (r1C u) i y)) j)) v ∈
        W2A_0 (p2A v) ∩ W2AC_0 v ∩ W2C_0 v}
  have hW_nb : IsAtlasNbhd C1C.U C1C.O C1C.phi W {p | ∃ a b z, p = C1C.Q 0 a b z} := by
    refine ⟨fun u => ⟨isOpen_interior, interior_subset.trans fun _ h => h.1⟩, ?_⟩
    rintro _ ⟨ab1, ab2, z, rfl⟩
    rcases (hRef1CA.2.2.2.2.1.self_of_nhds ab1 ab2 z).1 with ⟨u, huIn, hSuA⟩
    set y := atlasCoord O1_C.phiY (O1_C.Q 0 ab1 ab2 z) u
    have hyU : y ∈ O1_C.UY u := (h4hb_in_mem hAt1C huIn).2
    have hSuO := ((hRef1C.2.2.2.2.1.self_of_nhds ab1 ab2 z).2 u huIn).1
    have hInA : AtlasInChart O1_A.OY (O1_A.Q 0 ab1 ab2 z) (p1A u) := (h4hb_same_symm hAt1A hSuA).1
    have hEqA : atlasCoord O1_A.phiY (O1_A.Q 0 ab1 ab2 z) (p1A u) = y := (h4hb_same_symm hAt1A hSuA).2
    rcases hVG1.1.2 (O1_A.Q 0 ab1 ab2 z) ⟨ab1, ab2, z, rfl⟩ with ⟨⟨a0, ya0⟩, hSa0, hya0V⟩
    have hS_ua0 : AtlasSame O1_A.OY O1_A.phiY (p1A u, y) (a0, ya0) := h4hb_same_trans hAt1A hSuA hSa0
    rcases hArr1O.2.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨r1, r2, hrSky⟩
    rcases hArr1O.2.2.2.2.1.2 (O1.Q 0 ab1 ab2 z) ⟨ab1, ab2, z, rfl⟩ with ⟨⟨i, yi⟩, hSi, hyiV⟩
    have hS_ui : AtlasSame O1.OY O1.phiY (r1C u, y) (i, yi) := h4hb_same_trans hAt1 hSuO hSi
    have hMp1O := (hrSky ab1 ab2 z).1
    set a' := (r1 ab1 z.1).1; set b' := (r2 ab2 z.2).1; set z' := ((r1 ab1 z.1).2, (r2 ab2 z.2).2)
    have hEv1O : AtlasSame O2.OY O2.phiY (h1_O.f (i, yi)) (O2.Q x2 a' b' z') :=
      h4hb_mapsTo_eval hAt2 hArr1O.2.2.2.2.2.2.1.1 hyiV
        (h4hb_mapsTo_congr hAt1 hAt2 hSi (h4hb_same_refl hAt2 (h4hb_in_mem hAt2 (h4hb_same_symm hAt2 ((hNear2C.self_of_nhds.1 a' b' z').1.choose_spec.2)).1).1) hMp1O)
    rcases (hNear2C.self_of_nhds.1 a' b' z').1 with ⟨v, hvIn, hSvO⟩
    have hIn2O : AtlasInChart O2.OY (O2.Q x2 a' b' z') (r2C v) := (h4hb_same_symm hAt2 hSvO).1
    have hIn2A : AtlasInChart O2_A.OY (O2_A.Q x2 a' b' z') (p2A v) :=
      (h4hb_same_symm hAt2A ((hNear2CA.self_of_nhds.1 a' b' z').2 v hvIn).1).1
    have hEq2A : atlasCoord O2_A.phiY (O2_A.Q x2 a' b' z') (p2A v) = atlasCoord O2_C.phiY (O2_C.Q x2 a' b' z') v :=
      (h4hb_same_symm hAt2A ((hNear2CA.self_of_nhds.1 a' b' z').2 v hvIn).1).2
    let j := r2C v
    have hjIn : AtlasInChart O2.OY (h1_O.f (i, yi)) j := (h4hb_same_trans hAt2 hEv1O (h4hb_in_same_coord hIn2O)).1
    have hwjEq : atlasCoord O2.phiY (h1_O.f (i, yi)) j = atlasCoord O2.phiY (O2.Q x2 a' b' z') j :=
      (h4hb_same_trans hAt2 hEv1O (h4hb_in_same_coord hIn2O)).2
    have hwjV2A : atlasCoord O2.phiY (h1_O.f (i, yi)) j ∈ h_to2A.Vsrc j := by rw [hwjEq]; exact ht2A_cov a' b' z' j hIn2O
    have hwjV2C : atlasCoord O2.phiY (h1_O.f (i, yi)) j ∈ h_to2C.Vsrc j := by rw [hwjEq]; exact ht2C_cov a' b' z' j hIn2O
    have hEqO2 : atlasCoord O2.phiY (O2.Q x2 a' b' z') j = atlasCoord O2_C.phiY (O2_C.Q x2 a' b' z') v :=
      (h4hb_same_symm hAt2 hSvO).2
    have hwjEqC : atlasCoord O2.phiY (h1_O.f (i, yi)) j = atlasCoord O2_C.phiY (O2_C.Q x2 a' b' z') v :=
      hwjEq.trans hEqO2
    have hS2C : AtlasSame O2_C.OY O2_C.phiY (h_to2C.f (j, atlasCoord O2.phiY (h1_O.f (i, yi)) j))
        (v, atlasCoord O2_C.phiY (O2_C.Q x2 a' b' z') v) := by
      rw [hwjEqC]
      exact (hAffGerm.2.2.2.2.2.1.2.1 hO2 hO2C hRef2C ht2C_v ht2C_f ht2C_c (h4hb_in_mem hAt2C hvIn).2
        (by rw [← hwjEqC]; exact hwjV2C)).1
    have hEq2C : atlasCoord O2_C.phiY (h_to2C.f (j, atlasCoord O2.phiY (h1_O.f (i, yi)) j)) v =
        atlasCoord O2_C.phiY (O2_C.Q x2 a' b' z') v := hS2C.2
    refine ⟨(u, y), h4hb_in_same_coord huIn, ?_⟩
    rw [mem_interior_iff_mem_nhds]
    have hC_a0 : ContinuousAt (O1_A.phiY (p1A u) a0) y :=
      (hAt1A.2.2.2.1 (p1A u) a0).continuousOn.continuousAt ((hAt1A.2.1 (p1A u) a0).1.mem_nhds hS_ua0.1)
    have hC_i : ContinuousAt (O1.phiY (r1C u) i) y :=
      (hAt1.2.2.2.1 (r1C u) i).continuousOn.continuousAt ((hAt1.2.1 (r1C u) i).1.mem_nhds hS_ui.1)
    have hOp1O := h4hb_open_atlasIn hAt2 (fun k => (hArr1O.2.2.2.2.1.1 k).1) hArr1O.2.2.2.2.2.2.1 i j
    have hC_f1 : ContinuousAt (fun w => atlasCoord O2.phiY (h1_O.f (i, w)) j) yi :=
      hOp1O.2.continuousAt (hOp1O.1.mem_nhds ⟨hyiV, hjIn⟩)
    have hOp2C := h4hb_open_atlasIn hAt2C (fun k => (ht2C_c.2.2.2.1.1 k).1) ht2C_c.2.2.2.2.2.1 j v
    have hC_t2 : ContinuousAt (fun w => atlasCoord O2_C.phiY (h_to2C.f (j, w)) v) (atlasCoord O2.phiY (h1_O.f (i, yi)) j) :=
      hOp2C.2.continuousAt (hOp2C.1.mem_nhds ⟨hwjV2C, hS2C.1⟩)
    have hC_comp1 : ContinuousAt (fun y' => atlasCoord O2.phiY (h1_O.f (i, O1.phiY (r1C u) i y')) j) y :=
      ContinuousAt.comp (g := fun w => atlasCoord O2.phiY (h1_O.f (i, w)) j) (f := O1.phiY (r1C u) i)
        (by rw [hS_ui.2]; exact hC_f1) hC_i
    have hC_comp2 : ContinuousAt (fun y' => atlasCoord O2_C.phiY (h_to2C.f (j, atlasCoord O2.phiY (h1_O.f (i, O1.phiY (r1C u) i y')) j)) v) y :=
      ContinuousAt.comp (g := fun w => atlasCoord O2_C.phiY (h_to2C.f (j, w)) v)
        (f := fun y' => atlasCoord O2.phiY (h1_O.f (i, O1.phiY (r1C u) i y')) j)
        (by rw [hS_ui.2]; exact hC_t2) hC_comp1
    filter_upwards [(hAt1C.1 u).mem_nhds hyU,
      (hW1CA.1.1 u).1.mem_nhds (hW1CA.2.1 ab1 ab2 z u huIn),
      (hW1C.1.1 u).1.mem_nhds (hW1C.2.1 ab1 ab2 z u huIn),
      (hW1A.1.1 (p1A u)).1.mem_nhds (by rw [← hEqA]; exact hW1A.2.1 ab1 ab2 z (p1A u) hInA),
      (hAt1A.2.1 (p1A u) a0).1.mem_nhds hS_ua0.1,
      hC_a0.preimage_mem_nhds ((hVG1.1.1 a0).1.mem_nhds (hS_ua0.2.symm ▸ hya0V)),
      (hAt1.2.1 (r1C u) i).1.mem_nhds hS_ui.1,
      hC_i.preimage_mem_nhds (hOp1O.1.mem_nhds (hS_ui.2.symm ▸ ⟨hyiV, hjIn⟩)),
      hC_comp1.preimage_mem_nhds (((ht2A_c.2.2.2.1.1 j).1.inter hOp2C.1).mem_nhds (by
        rw [hS_ui.2]; exact ⟨hwjV2A, hwjV2C, hS2C.1⟩)),
      hC_comp2.preimage_mem_nhds (((isOpen_interior.inter isOpen_interior).inter isOpen_interior).mem_nhds (by
        rw [hS_ui.2, hEq2C]
        exact ⟨⟨by rw [← hEq2A]; exact hW2A_all a' b' z' (p2A v) hIn2A, hW2AC_all a' b' z' v hvIn⟩,
          hW2C_all a' b' z' v hvIn⟩))]
      with y' h1' h2' h3' h4' h5' h6' h7' h8' h9' h10'
    exact ⟨h1', h2', h3', h4', a0, i, j, v, h5', h6', h7', h8'.1, h8'.2, ⟨h9'.1, h9'.2.1⟩, h9'.2.2, h10'⟩
  refine h4hb_germEq_of_eval (h4hb_cal hO1C) (h4hb_cal hO2C) hBaseEq hW_nb h1_resp h2_resp h1_coc h2_coc ?_
  intro u y hyW
  have hWi := interior_subset hyW
  rcases hWi.2.2.2.2 with ⟨a0, i, j, v, hV⟩
  set yi := O1.phiY (r1C u) i y
  set wj := atlasCoord O2.phiY (h1_O.f (i, yi)) j
  set z := atlasCoord O2_C.phiY (h_to2C.f (j, wj)) v
  have hyUA : y ∈ O1_A.UY (p1A u) := (hRef1CA.1 u).2.1 hWi.1
  have hzUC : z ∈ O2_C.UY v := (h4hb_in_mem hAt2C hV.2.2.2.2.2.2.1).2
  have hzUA : z ∈ O2_A.UY (p2A v) := (hRef2CA.1 v).2.1 hzUC
  have hMp2C : AtlasMapsTo O2.OY O2.phiY O2_C.OY O2_C.phiY h_to2C.Vsrc h_to2C.f (j, wj) (v, z) :=
    ⟨(j, wj), h4hb_same_refl hAt2 ((ht2C_c.2.2.2.1.1 j).2 hV.2.2.2.2.2.1.2), hV.2.2.2.2.2.1.2, h4hb_in_same_coord hV.2.2.2.2.2.2.1⟩
  have hS_O2 : AtlasSame O2.OY O2.phiY (r2C v, z) (j, wj) := by
    have hInv := ht2C_c.2.2.2.2.2.2.2.1 _ _ hMp2C
    have hE := h4hb_mapsTo_eval hAt2 ht2C_c.2.2.2.2.2.2.1.1 (ht2C_v.symm ▸ hzUC) hInv
    rwa [ht2C_f] at hE
  have hS_O2_2C : O2.phiY ((r2A ∘ p2A) v) j z = wj := hS_O2.2
  have hS_O2_2A : O2.phiY (r2A (p2A v)) j z = wj := hS_O2.2
  have h2C_u := hAffGerm.2.2.2.2.2.1.2.2.1 hO2 hO2C hRef2C ht2C_v ht2C_f ht2C_c hzUC hS_O2.1 (by rw [hS_O2_2C]; exact hV.2.2.2.2.2.1.2)
  have h2A_u := hAffGerm.2.2.2.2.2.1.2.2.1 hO2 hO2A hRef2A ht2A_v ht2A_f ht2A_c hzUA hS_O2.1 (by rw [hS_O2_2A]; exact hV.2.2.2.2.2.1.1)
  have h2AC_u := hAffGerm.2.2.2.2.2.1.2.1 hO2A hO2C hRef2CA ht2AC_v ht2AC_f ht2AC_c hzUC (ht2AC_src v z hzUC)
  dsimp only at h2C_u h2A_u
  rw [hS_O2_2C] at h2C_u
  rw [hS_O2_2A] at h2A_u
  have h2C_s : h_to2C.shift j v wj = O2.u1Shift j ((r2A ∘ p2A) v) wj := by
    have h0 := (interior_subset hV.2.2.2.2.2.2.2.2).2
    rw [hPhi2C.1 v z j hzUC hS_O2.1 (by rw [hS_O2_2C]; exact hV.2.2.2.2.2.1.2), hS_O2_2C] at h0
    exact sub_eq_zero.mp h0
  have h2A_s : h_to2A.shift j (p2A v) wj = O2.u1Shift j (r2A (p2A v)) wj := by
    have h0 := (interior_subset hV.2.2.2.2.2.2.2.1.1).2
    rw [hPhi2A.1 (p2A v) z j hzUA hS_O2.1 (by rw [hS_O2_2A]; exact hV.2.2.2.2.2.1.1), hS_O2_2A] at h0
    exact sub_eq_zero.mp h0
  have h2AC_s : h_to2AC.shift (p2A v) v z = 0 := by
    have h0 := (interior_subset hV.2.2.2.2.2.2.2.1.2).2
    have hInSelf : AtlasInChart O2_A.OY (p2A v, z) (p2A v) := by
      show z ∈ O2_A.OY (p2A v) (p2A v); rw [(hAt2A.2.2.1 (p2A v)).1]; exact hzUA
    have hPhiSelf : O2_A.phiY (p2A v) (p2A v) z = z := (hAt2A.2.2.1 (p2A v)).2 z hzUA
    have ha2A : O2_A.u1Shift (p2A v) (p2A v) z = 0 := (h4hb_cal hO2A).2.2.2.1.2.1 (p2A v) z hzUA
    rw [hPhi2AC.1 v z (p2A v) hzUC hInSelf (by rw [hPhiSelf]; exact ht2AC_src v z hzUC), hPhiSelf,
        ha2A, sub_zero] at h0
    exact h0
  have hIn1A : AtlasInChart O1_A.OY (p1A u, y) (p1A u) := by
    show y ∈ O1_A.OY (p1A u) (p1A u); rw [(hAt1A.2.2.1 (p1A u)).1]; exact hyUA
  have h1CA_us := hW1CA.2.2 u y (p1A u) hWi.2.1 hIn1A
  have hc1A : O1_A.cY (p1A u) (p1A u) y = 1 := (h4hb_cal hO1A).1.2.1.1.2.1 (p1A u) y hyUA
  have ha1A : O1_A.u1Shift (p1A u) (p1A u) y = 0 := (h4hb_cal hO1A).2.2.2.1.2.1 (p1A u) y hyUA
  rw [hc1A, ha1A] at h1CA_us
  have h1A_us := hW1A.2.2 (p1A u) y i hWi.2.2.2.1 hV.2.2.1
  have h1C_us := hW1C.2.2 u y i hWi.2.2.1 hV.2.2.1
  have hE_Mid2 := h4hb_compAff_eval (h4hb_cal hO1C) (h4hb_cal hO1) (h4hb_cal hO2)
    hArr1O.2.2.2.2.2.2.1.1 hf1C_c.2.2.2.2.2.2.2.2.2.2.2.1 hArr1O.2.2.2.2.2.2.2.2.2.2.2.2.1
    (hf1C_v.symm ▸ hWi.1) hWi.1 (by rw [hf1C_f]; exact hV.2.2.1) (by dsimp [atlasCoord]; rw [hf1C_f]; exact hV.2.2.2.1)
    (by dsimp [atlasCoord]; rw [hf1C_f]; exact hV.2.2.2.2.1)
  have hE_MidA := h4hb_compAff_eval (h4hb_cal hO1A) (h4hb_cal hO1) (h4hb_cal hO2)
    hArr1O.2.2.2.2.2.2.1.1 hf1A_c.2.2.2.2.2.2.2.2.2.2.2.1 hArr1O.2.2.2.2.2.2.2.2.2.2.2.2.1
    (hf1A_v.symm ▸ hyUA) hyUA (by rw [hf1A_f]; exact hV.2.2.1) (by dsimp [atlasCoord]; rw [hf1A_f]; exact hV.2.2.2.1)
    (by dsimp [atlasCoord]; rw [hf1A_f]; exact hV.2.2.2.2.1)
  have hMid2_S : AtlasSame O2.OY O2.phiY (hMid2.f (u, y)) (j, wj) :=
    h4hb_same_trans hAt2 hE_Mid2.2.1
      (by show AtlasSame O2.OY O2.phiY (h1_O.f (i, atlasCoord O1.phiY (h_from1C.f (u, y)) i)) (j, wj)
          dsimp only [atlasCoord]; rw [hf1C_f]; exact h4hb_in_same_coord hV.2.2.2.2.1)
  have hMidA_S : AtlasSame O2.OY O2.phiY (hMidA.f (p1A u, y)) (j, wj) :=
    h4hb_same_trans hAt2 hE_MidA.2.1
      (by show AtlasSame O2.OY O2.phiY (h1_O.f (i, atlasCoord O1.phiY (h_from1A.f (p1A u, y)) i)) (j, wj)
          dsimp only [atlasCoord]; rw [hf1A_f]; exact h4hb_in_same_coord hV.2.2.2.2.1)
  have hMid2_inJ : AtlasInChart (opToCalibratedAffine O2).O ((h4CompAffHom (opToCalibratedAffine O1) h_from1C h1_O).f (u, y)) j :=
    hMid2_S.1
  have hMid2_w : atlasCoord (opToCalibratedAffine O2).phi ((h4CompAffHom (opToCalibratedAffine O1) h_from1C h1_O).f (u, y)) j = wj :=
    hMid2_S.2
  have hMidA_inJ : AtlasInChart (opToCalibratedAffine O2).O ((h4CompAffHom (opToCalibratedAffine O1) h_from1A h1_O).f (p1A u, y)) j :=
    hMidA_S.1
  have hMidA_w : atlasCoord (opToCalibratedAffine O2).phi ((h4CompAffHom (opToCalibratedAffine O1) h_from1A h1_O).f (p1A u, y)) j = wj :=
    hMidA_S.2
  have hE_h2 := h4hb_compAff_eval (h4hb_cal hO1C) (h4hb_cal hO2) (h4hb_cal hO2C)
    ht2C_c.2.2.2.2.2.1.1 hMid2_coc ht2C_c.2.2.2.2.2.2.2.2.2.2.2.1
    hE_Mid2.1 hWi.1 hMid2_inJ (by rw [hMid2_w]; exact hV.2.2.2.2.2.1.2) (by rw [hMid2_w]; exact hV.2.2.2.2.2.2.1)
  have hE_CompA := h4hb_compAff_eval (h4hb_cal hO1A) (h4hb_cal hO2) (h4hb_cal hO2A)
    ht2A_c.2.2.2.2.2.1.1 hMidA_coc ht2A_c.2.2.2.2.2.2.2.2.2.2.2.1
    hE_MidA.1 hyUA hMidA_inJ (by rw [hMidA_w]; exact hV.2.2.2.2.2.1.1) (by rw [hMidA_w]; exact h2A_u.1.1)
  have hCompA_f : AtlasSame O2_A.OY O2_A.phiY (hCompA.f (p1A u, y)) (p2A v, z) :=
    h4hb_same_trans hAt2A hE_CompA.2.1 (by rw [hMidA_w]; exact h2A_u.1)
  have hInVG : AtlasIn O1_A.OY O1_A.phiY VG1 (p1A u, y) := ⟨(a0, O1_A.phiY (p1A u) a0 y), ⟨hV.1, rfl⟩, hV.2.1⟩
  have hMpCompA : AtlasMapsTo O1_A.OY O1_A.phiY O2_A.OY O2_A.phiY hCompA.Vsrc hCompA.f (p1A u, y) (p2A v, z) :=
    ⟨(p1A u, y), h4hb_same_refl hAt1A hyUA, hE_CompA.1, hCompA_f⟩
  have hMpC1 : AtlasMapsTo O1_A.OY O1_A.phiY O2_A.OY O2_A.phiY c1.affHom.Vsrc c1.affHom.f (p1A u, y) (p2A v, z) :=
    (hVG1.2.2.1 _ _ hInVG).mpr hMpCompA
  have hC1_f : AtlasSame O2_A.OY O2_A.phiY (c1.affHom.f (p1A u, y)) (p2A v, z) :=
    h4hb_mapsTo_eval hAt2A hArrC1.2.2.2.2.2.2.1.1 (hU1C_vsrc u hWi.1) hMpC1
  have hC1_us := hVG1.2.2.2 (p1A u) (p1A u) (p2A v) y y (hU1C_vsrc u hWi.1) hE_CompA.1 hInVG
    (h4hb_same_refl hAt1A hyUA) hC1_f.1 hCompA_f.1
  rw [(h4hb_cal hO1A).1.2.1.1.2.1 (p1A u) y hyUA, mul_one,
      (h4hb_cal hO1A).2.2.2.1.2.1 (p1A u) y hyUA, mul_zero, zero_add] at hC1_us
  have hE_Mid1 := h4hb_compAff_eval (h4hb_cal hO1C) (h4hb_cal hO1A) (h4hb_cal hO2A)
    hArrC1.2.2.2.2.2.2.1.1 hf1CA_c.2.2.2.2.2.2.2.2.2.2.2.1 hArrC1.2.2.2.2.2.2.2.2.2.2.2.2.1
    (hf1CA_v.symm ▸ hWi.1) hWi.1 (by rw [hf1CA_f]; exact hIn1A)
    (by dsimp [atlasCoord, opToCalibratedAffine]; rw [hf1CA_f, (hAt1A.2.2.1 (p1A u)).2 y hyUA]; exact hU1C_vsrc u hWi.1)
    (by dsimp [atlasCoord, opToCalibratedAffine]; rw [hf1CA_f, (hAt1A.2.2.1 (p1A u)).2 y hyUA]; exact hC1_f.1)
  have hMid1_f : AtlasSame O2_A.OY O2_A.phiY (hMid1.f (u, y)) (p2A v, z) :=
    h4hb_same_trans hAt2A hE_Mid1.2.1
      (by show AtlasSame O2_A.OY O2_A.phiY (c1.affHom.f (p1A u, atlasCoord O1_A.phiY (h_from1CA.f (u, y)) (p1A u))) (p2A v, z)
          dsimp only [atlasCoord]; rw [hf1CA_f, (hAt1A.2.2.1 (p1A u)).2 y hyUA]; exact hC1_f)
  have hMid1_w : atlasCoord (opToCalibratedAffine O2_A).phi ((h4CompAffHom (opToCalibratedAffine O1_A) h_from1CA c1.affHom).f (u, y)) (p2A v) = z :=
    hMid1_f.2
  have hE_h1 := h4hb_compAff_eval (h4hb_cal hO1C) (h4hb_cal hO2A) (h4hb_cal hO2C)
    ht2AC_c.2.2.2.2.2.1.1 hMid1_coc ht2AC_c.2.2.2.2.2.2.2.2.2.2.2.1
    hE_Mid1.1 hWi.1 hMid1_f.1 (by rw [hMid1_w]; exact ht2AC_src v z hzUC) (by rw [hMid1_w]; exact h2AC_u.1.1)
  have h1_f : AtlasSame O2_C.OY O2_C.phiY (h1.f (u, y)) (v, z) :=
    h4hb_same_trans hAt2C hE_h1.2.1 (by rw [hMid1_w]; exact h2AC_u.1)
  have h2_f : AtlasSame O2_C.OY O2_C.phiY (h2.f (u, y)) (v, z) :=
    h4hb_same_trans hAt2C hE_h2.2.1 (by rw [hMid2_w]; exact h4hb_in_same_coord hV.2.2.2.2.2.2.1)
  have hMid_uEq : (h4CompAffHom (opToCalibratedAffine O1) h_from1A h1_O).unit (p1A u) j y =
      (h4CompAffHom (opToCalibratedAffine O1) h_from1C h1_O).unit u j y := by
    rw [hE_MidA.2.2.1, hE_Mid2.2.2.1]; dsimp [atlasCoord, opToCalibratedAffine]; rw [hf1A_f, hf1C_f, h1A_us.1, h1C_us.1]; rfl
  have hMid_sEq : (h4CompAffHom (opToCalibratedAffine O1) h_from1A h1_O).shift (p1A u) j y =
      (h4CompAffHom (opToCalibratedAffine O1) h_from1C h1_O).shift u j y := by
    rw [hE_MidA.2.2.2, hE_Mid2.2.2.2]; dsimp [atlasCoord, opToCalibratedAffine]; rw [hf1A_f, hf1C_f, h1A_us.2, h1C_us.2]; rfl
  have hCA_y : atlasCoord (opToCalibratedAffine O1_A).phi (h_from1CA.f (u, y)) (p1A u) = y := by
    dsimp [atlasCoord, opToCalibratedAffine]; rw [hf1CA_f, (hAt1A.2.2.1 (p1A u)).2 y hyUA]
  have hU_eq : h1.unit u v y = h2.unit u v y := by
    dsimp only [h1, h2, hMid1, hMid2, C1, C2, C1A, C2A]
    rw [hE_h1.2.2.1, hMid1_w, h2AC_u.2, one_mul, hE_Mid1.2.2.1, hCA_y, h1CA_us.1, mul_one,
      ← hC1_us.1, hE_CompA.2.2.1, hMidA_w, hE_h2.2.2.1, hMid2_w]
    dsimp only
    rw [h2A_u.2, h2C_u.2, hMid_uEq]; rfl
  have hS_eq : h1.shift u v y = h2.shift u v y := by
    dsimp only [h1, h2, hMid1, hMid2, C1, C2, C1A, C2A]
    rw [hE_h1.2.2.2, hMid1_w, h2AC_u.2, h2AC_s, inv_one, one_mul, add_zero, hE_Mid1.2.2.2, hCA_y,
      h1CA_us.2, mul_zero, zero_add, ← hC1_us.2, hE_CompA.2.2.2, hMidA_w, hE_h2.2.2.2, hMid2_w]
    dsimp only
    rw [h2A_u.2, h2C_u.2, h2A_s, h2C_s, hMid_sEq]; rfl
  exact ⟨hE_h1.1, hE_h2.1, h4hb_same_trans hAt2C h1_f (h4hb_same_symm hAt2C h2_f), v, h1_f.1, hU_eq, hS_eq⟩

private lemma h4hb_comp12_germ_eq {Lam : ℂ} {ι κ : Type} {m n : ℕ}
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1_C : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {r1C : Fin m → ι}
    {h_from1C : CalibratedAffineHom (Fin m) ι} {h_to2C : CalibratedAffineHom κ (Fin n)}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h1_O h2_O : CalibratedAffineHom ι κ} {s1 s2 : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1C : IsIndependentOperatorObjectV2 Lam O1_C) (hO2C : IsIndependentOperatorObjectV2 Lam O2_C)
    (hRef1C : IsOpFiniteRefinementV2 O1 O1_C r1C)
    (hf1C_b : h_from1C.base = id) (hf1C_v : h_from1C.Vsrc = O1_C.UY) (hf1C_f : h_from1C.f = fun p => (r1C p.1, p.2))
    (hf1C_c : IsCalibratedAffineComparison (opToCalibratedAffine O1_C) (opToCalibratedAffine O1) h_from1C)
    (ht2C_b : h_to2C.base = id)
    (ht2C_c : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2_C) h_to2C)
    (ht2C_cov : ∀ a b z j, AtlasInChart O2.OY (O2.Q (h1_O.base 0) a b z) j →
      atlasCoord O2.phiY (O2.Q (h1_O.base 0) a b z) j ∈ h_to2C.Vsrc j)
    (hArr1O : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h1_O s1)
    (hArr2O : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h2_O s2)
    (hGerm12 : CalibratedAffineComparisonGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) h1_O h2_O) :
    CalibratedAffineComparisonGermEq (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
      (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1C h1_O) h_to2C)
      (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1C h2_O) h_to2C) := by
  let C1 := opToCalibratedAffine O1; let C2 := opToCalibratedAffine O2
  let C1C := opToCalibratedAffine O1_C; let C2C := opToCalibratedAffine O2_C
  have hAt1 := h4hb_at hO1; have hAt1C := h4hb_at hO1C
  have hReflF : CalibratedAffineComparisonGermEq C1C C1 h_from1C h_from1C :=
    hAffGerm.2.1.1 (h4hb_cal hO1C) (h4hb_cal hO1) hf1C_c.2.2.2.1 hf1C_c.2.2.2.2.2.2.2.2.2.2.2.1
  have hMidEq : CalibratedAffineComparisonGermEq C1C C2 (h4CompAffHom C1 h_from1C h1_O) (h4CompAffHom C1 h_from1C h2_O) :=
    hAffGerm.2.2.1 (h4hb_cal hO1C) (h4hb_cal hO1) (h4hb_cal hO2)
      hf1C_c.1.continuousAt hf1C_c.2.1 hf1C_c.2.2.2.1 hf1C_c.2.2.2.1
      hArr1O.2.2.2.2.1 hArr2O.2.2.2.2.1
      hf1C_c.2.2.2.2.2.1 hf1C_c.2.2.2.2.2.1 hArr1O.2.2.2.2.2.2.1 hArr2O.2.2.2.2.2.2.1
      (fun a b z => by
        rcases hf1C_c.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨r1, r2, hr⟩
        exact ⟨(r1 a z.1).1, (r2 b z.2).1, ((r1 a z.1).2, (r2 b z.2).2), by simpa [hf1C_b] using (hr a b z).1⟩)
      (fun i y j a b => (hf1C_c.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1)
      (fun i y j a b => (hf1C_c.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1)
      (fun i y j a b => (hArr1O.2.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1)
      (fun i y j a b => (hArr2O.2.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1)
      hf1C_c.2.2.2.2.2.2.2.2.2.2.2.1 hf1C_c.2.2.2.2.2.2.2.2.2.2.2.1
      hArr1O.2.2.2.2.2.2.2.2.2.2.2.2.1 hArr2O.2.2.2.2.2.2.2.2.2.2.2.2.1
      hReflF hGerm12
  have hMkNb : ∀ (hO_ : CalibratedAffineHom ι κ) (s : FullSpinGroup.Spin),
      IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi hO_ s →
      IsAtlasNbhd C1C.U C1C.O C1C.phi (h4CompAffHom C1 h_from1C hO_).Vsrc {p | ∃ a b z, p = C1C.Q 0 a b z} := by
    intro hO_ s hAO
    refine ⟨fun u => ⟨?_, fun y hy => (hf1C_c.2.2.2.1.1 u).2 hy.1⟩, ?_⟩
    · refine isOpen_iff_mem_nhds.mpr fun y ⟨hy1, i, hiIn, hyi⟩ => ?_
      have hOp := h4hb_open_atlasIn hAt1 (fun k => (hf1C_c.2.2.2.1.1 k).1) hf1C_c.2.2.2.2.2.1 u i
      filter_upwards [hOp.1.mem_nhds ⟨hy1, hiIn⟩,
        (hOp.2.continuousAt (hOp.1.mem_nhds ⟨hy1, hiIn⟩)).preimage_mem_nhds ((hAO.2.2.2.2.1.1 i).1.mem_nhds hyi)]
        with y' h1' h2'
      exact ⟨h1'.1, i, h1'.2, h2'⟩
    · rintro _ ⟨a, b, z, rfl⟩
      rcases (hRef1C.2.2.2.2.1.self_of_nhds a b z).1 with ⟨u, huIn, hSu⟩
      rcases hAO.2.2.2.2.1.2 (O1.Q 0 a b z) ⟨a, b, z, rfl⟩ with ⟨⟨i, yi⟩, hSi, hyi⟩
      have hSui := h4hb_same_trans hAt1 hSu hSi
      exact ⟨(u, atlasCoord O1_C.phiY (O1_C.Q 0 a b z) u), h4hb_in_same_coord huIn,
        hf1C_v.symm ▸ (h4hb_in_mem hAt1C huIn).2, i, by rw [hf1C_f]; exact hSui.1,
        by
          have hSuiEq : O1.phiY (r1C u) i (atlasCoord O1_C.phiY (O1_C.Q 0 a b z) u) = yi := hSui.2
          change O1.phiY (h_from1C.f (u, atlasCoord O1_C.phiY (O1_C.Q 0 a b z) u)).1 i
            (h_from1C.f (u, atlasCoord O1_C.phiY (O1_C.Q 0 a b z) u)).2 ∈ hO_.Vsrc i
          rw [hf1C_f, hSuiEq]; exact hyi⟩
  have hBaseM : (h4CompAffHom C1 h_from1C h1_O).base 0 = h1_O.base 0 := by simp [h4CompAffHom, hf1C_b]
  refine hAffGerm.2.2.2.1.2.2.2.1 (h4hb_cal hO1C) (h4hb_cal hO2) (h4hb_cal hO2C) ht2C_b
    (hMkNb h1_O s1 hArr1O) (hMkNb h2_O s2 hArr2O)
    (h4hb_compAff_isAtlasMapOn (h4hb_cal hO1) (h4hb_cal hO2) (fun i => (hf1C_c.2.2.2.1.1 i).1)
      (fun j => (hArr1O.2.2.2.2.1.1 j).1) hf1C_c.2.2.2.2.2.1 hArr1O.2.2.2.2.2.2.1)
    (h4hb_compAff_isAtlasMapOn (h4hb_cal hO1) (h4hb_cal hO2) (fun i => (hf1C_c.2.2.2.1.1 i).1)
      (fun j => (hArr2O.2.2.2.2.1.1 j).1) hf1C_c.2.2.2.2.2.1 hArr2O.2.2.2.2.2.2.1)
    ht2C_c.2.2.2.2.2.1 ht2C_c.2.2.2.1.1 ?_ (by rw [hBaseM]; exact ht2C_cov)
    (h4hb_compAff_unit_ne (fun i y j a b => (hf1C_c.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1)
      (fun i y j a b => (hArr1O.2.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1))
    (h4hb_compAff_unit_ne (fun i y j a b => (hf1C_c.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1)
      (fun i y j a b => (hArr2O.2.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1))
    (fun i y j a b => (ht2C_c.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1)
    (h4hb_compAff_cocycle (h4hb_cal hO1) hf1C_c.2.2.2.2.2.1.1
      hf1C_c.2.2.2.2.2.2.2.2.2.2.2.1 hArr1O.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (h4hb_compAff_cocycle (h4hb_cal hO1) hf1C_c.2.2.2.2.2.1.1
      hf1C_c.2.2.2.2.2.2.2.2.2.2.2.1 hArr2O.2.2.2.2.2.2.2.2.2.2.2.2.1)
    ht2C_c.2.2.2.2.2.2.2.2.2.2.2.1 hMidEq
  intro a b z
  rcases hArr1O.2.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨r1, r2, hr1⟩
  rcases (hRef1C.2.2.2.2.1.self_of_nhds a b z).1 with ⟨u, huIn, hSu⟩
  rcases hArr1O.2.2.2.2.1.2 (O1.Q 0 a b z) ⟨a, b, z, rfl⟩ with ⟨⟨i, yi⟩, hSi, hyi⟩
  have hSui := h4hb_same_trans hAt1 hSu hSi
  have hIn1 : AtlasInChart O1.OY (h_from1C.f (u, atlasCoord O1_C.phiY (O1_C.Q 0 a b z) u)) i := by
    rw [hf1C_f]; exact hSui.1
  have hEq1 : atlasCoord O1.phiY (h_from1C.f (u, atlasCoord O1_C.phiY (O1_C.Q 0 a b z) u)) i = yi := by
    dsimp [atlasCoord]; rw [hf1C_f]; exact hSui.2
  have hV : atlasCoord O1_C.phiY (O1_C.Q 0 a b z) u ∈ (h4CompAffHom C1 h_from1C h1_O).Vsrc u :=
    ⟨hf1C_v.symm ▸ (h4hb_in_mem hAt1C huIn).2, i, hIn1, hEq1.symm ▸ hyi⟩
  refine ⟨(r1 a z.1).1, (r2 b z.2).1, ((r1 a z.1).2, (r2 b z.2).2),
    (u, atlasCoord O1_C.phiY (O1_C.Q 0 a b z) u), h4hb_in_same_coord huIn, hV, ?_⟩
  rw [hBaseM]
  have hEq1' : atlasCoord (opToCalibratedAffine O1).phi (h_from1C.f (u, atlasCoord O1_C.phiY (O1_C.Q 0 a b z) u)) i = yi := hEq1
  have hEv := h4hb_compAff_eval (h4hb_cal hO1C) (h4hb_cal hO1) (h4hb_cal hO2)
    hArr1O.2.2.2.2.2.2.1.1 hf1C_c.2.2.2.2.2.2.2.2.2.2.2.1 hArr1O.2.2.2.2.2.2.2.2.2.2.2.2.1
    (hf1C_v.symm ▸ (h4hb_in_mem hAt1C huIn).2) (h4hb_in_mem hAt1C huIn).2 hIn1 (hEq1.symm ▸ hyi)
    (by rw [hEq1']; exact (hArr1O.2.2.2.2.2.2.1.2 (i, yi) hyi).choose_spec.1.self_of_nhds)
  have hM1 := h4hb_mapsTo_eval (h4hb_at hO2) hArr1O.2.2.2.2.2.2.1.1 hyi
    (h4hb_mapsTo_congr hAt1 (h4hb_at hO2) hSi (h4hb_same_refl (h4hb_at hO2)
      (h4hb_in_mem (h4hb_at hO2) (h4hb_same_symm (h4hb_at hO2) (hr1 a b z).1.choose_spec.2.2).1).1) (hr1 a b z).1)
  exact h4hb_same_trans (h4hb_at hO2) hEv.2.1 (by rw [hEq1']; exact hM1)

/-! ### 5. Dependent-Basepoint Wrappers, `c2_C` Assembly, and Rooted Faithfulness -/

private lemma h4hb_germRep_congr {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {p : (ℂ × ℂ) × ℂ} {U1 U2 : Set F1PhasePt} {W1 W2 : Set ((ℂ × ℂ) × ℂ)}
    (hU : U1 = U2) (hW : W1 = W2) (L1 : OpModDomLiftsInto O x i U1 W1) (h1 : p ∈ W1)
    (r1 : H1SymbolSection W1) :
    ∃ (L2 : OpModDomLiftsInto O x i U2 W2) (h2 : p ∈ W2) (hr2 : opModIsAnalytic 0 W2 r1.val),
      (Quot.mk _ ⟨U1, W1, L1, h1, r1⟩ : H1RootGermV1 O x i p) = Quot.mk _ ⟨U2, W2, L2, h2, ⟨r1.val, hr2⟩⟩ := by
  cases hU; cases hW; exact ⟨L1, h1, r1.property, rfl⟩

private lemma h4hb_same_root_trans_x2 {ι κ μ α β γ : Type} [Fintype κ] [Fintype μ]
    [Fintype α] [Fintype β] [Fintype γ]
    {O : IndependentOperatorTuple ι} {R1 : IndependentOperatorTuple κ} {R2 : IndependentOperatorTuple μ}
    {x2 : MPt} {r0 : MPt → ι → H3ModQ → Prop} {r1 : MPt → κ → H3ModQ → Prop} {r2 : MPt → μ → H3ModQ → Prop}
    {C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x2) r0}
    {N1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => R1) (fun _ => x2) r1}
    {N2 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R2) (fun _ => x2) r2}
    {old1 : β → α} {old2 : γ → β} {ref2 : μ → κ}
    (hRef2 : IsOpFiniteRefinementV2 R1 R2 ref2) (hNear2 : h4IsOpRefinementNear R1 R2 ref2 x2)
    (hIdx2 : ∀ b, N1.index (old2 b) = ref2 (N2.index b))
    (hSame1 : h4SameOriginalRootSliceV1 C N1 old1)
    (hXV2 : ∀ b, x2 ∈ N1.X (old2 b) ∧ N2.V b ⊆ N1.V (old2 b))
    (hStd2 : ∀ b s, N2.standard b s = N1.standard (old2 b) x2)
    (hSq2 : ∀ b s q, (N2.line b).frame.relativeSquare (s, q) = (N1.line (old2 b)).frame.relativeSquare (x2, q))
    (hBf2 : ∀ b s, (N2.line b).frame.baseFrame s = (N1.line (old2 b)).frame.baseFrame x2)
    (hGerm2 : ∀ b s (hs : s ∈ N2.X b) p (hp : p ∈ h1SymbolCone (N2.V b)),
      ∃ (hs₀ : x2 ∈ N1.X (old2 b)) (hp₀ : p ∈ h1SymbolCone (N1.V (old2 b)))
        (e : H1RootGermV1 R2 x2 (N2.index b) p ≃ H1RootGermV1 R1 x2 (N1.index (old2 b)) p),
        (∀ v, h1GermAngularReadV1 (N2.line b) s hs p hp v =
          h1GermAngularReadV1 (N1.line (old2 b)) x2 hs₀ p hp₀ (e v)) ∧
        (∀ v : H1RootGermRepV1 R2 x2 (N2.index b) p,
          ∃ L : OpModDomLiftsInto R1 x2 (N1.index (old2 b)) v.U v.W,
            e (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, L, v.at_point, v.rep⟩) ∧
        ∀ v : H1RootGermRepV1 R1 x2 (N1.index (old2 b)) p,
          let U := v.U ∩ R2.UOp (N2.index b)
          let W := v.W ∩ R2.modDom x2 (N2.index b)
          ∃ (L : OpModDomLiftsInto R2 x2 (N2.index b) U W) (hW : p ∈ W)
            (hv : opModIsAnalytic 0 W v.rep.val),
            e.symm (Quot.mk _ v) = Quot.mk _ ⟨U, W, L, hW, ⟨v.rep.val, hv⟩⟩) :
    h4SameOriginalRootSliceV1 C N2 (old1 ∘ old2) := by
  refine ⟨fun b => ⟨(hSame1.1 (old2 b)).1, (hXV2 b).2.trans (hSame1.1 (old2 b)).2⟩,
    fun b s => by rw [hStd2 b s, hSame1.2.1 (old2 b) x2]; rfl,
    fun b s q => by rw [hSq2 b s q, hSame1.2.2.1 (old2 b) x2 q]; rfl,
    fun b s => by rw [hBf2 b s, hSame1.2.2.2.1 (old2 b) x2]; rfl,
    fun b s hs p hp => ?_⟩
  rcases hGerm2 b s hs p hp with ⟨hs1, hp1, e2, he2_read, he2_fwd, he2_symm⟩
  rcases hSame1.2.2.2.2 (old2 b) x2 hs1 p hp1 with ⟨hs0, hp0, e1, he1_read, he1_fwd, he1_symm⟩
  refine ⟨hs0, hp0, e2.trans e1,
    fun v => by simp only [Equiv.trans_apply]; rw [he2_read v, he1_read (e2 v)]; rfl,
    fun v => by
      rcases he2_fwd v with ⟨L1, h1⟩
      rcases he1_fwd ⟨v.U, v.W, L1, v.at_point, v.rep⟩ with ⟨L0, h0⟩
      exact ⟨L0, by simp only [Equiv.trans_apply, h1, h0]⟩,
    fun v => by
      rcases he1_symm v with ⟨L1, hW1, hv1, h1⟩
      rcases he2_symm ⟨v.U ∩ R1.UOp (N1.index (old2 b)), v.W ∩ R1.modDom x2 (N1.index (old2 b)), L1, hW1, ⟨v.rep.val, hv1⟩⟩
        with ⟨L2, hW2, hv2, h2⟩
      have hUeq : (v.U ∩ R1.UOp (N1.index (old2 b))) ∩ R2.UOp (N2.index b) = v.U ∩ R2.UOp (N2.index b) := by
        rw [hIdx2 b]; ext q; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (hRef2.1 (N2.index b)).2.2 h.2⟩, h.2⟩⟩
      have hWeq : (v.W ∩ R1.modDom x2 (N1.index (old2 b))) ∩ R2.modDom x2 (N2.index b) = v.W ∩ R2.modDom x2 (N2.index b) := by
        rw [hIdx2 b]; ext pt; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hNear2.self_of_nhds.2.2.1 (N2.index b) h.2⟩, h.2⟩⟩
      rcases h4hb_germRep_congr hUeq hWeq L2 hW2 ⟨v.rep.val, hv2⟩ with ⟨L', hW', hv', hQ⟩
      exact ⟨L', hW', hv', by simp only [Equiv.symm_trans_apply, h1, h2, hQ]⟩⟩

private lemma h4hb_rooted_recast {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {c : OpPhysicalComparison ι κ} {x2 : MPt} (hx : c.affHom.base 0 = x2)
    {rs : MPt → ι → H3ModQ → Prop}
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => x2)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom x2 b))
    (h : IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c Cs (hx.symm ▸ Ct)) :
    let keep2 : MPt → κ → H3ModQ → Prop := fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom x2 b
    let Ct' : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => x2) keep2 := Ct
    IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c Cs (hx.symm ▸ Ct') := by
  subst hx; exact h

private lemma h4hb_call_ref_restrict {Lam : ℂ} {ι κ α β α₀ β₀ α₁ β₁ : Type} {m n : ℕ}
    [Fintype α] [Fintype β] [Fintype α₀] [Fintype β₀] [Fintype α₁] [Fintype β₁]
    (hRefRestr : T_h_4c2c_refinement_restriction_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1_A : IndependentOperatorTuple α} {O2_A : IndependentOperatorTuple β}
    {O1_C : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {r1A : α → ι} {r2A : β → κ} {p1A : Fin m → α} {p2A : Fin n → β}
    {h_from1CA : CalibratedAffineHom (Fin m) α} {h_to2AC : CalibratedAffineHom β (Fin n)}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {c1 : OpPhysicalComparison α β} {x2 : MPt} (hx1 : c1.affHom.base 0 = x2)
    {asrc : MPt → α → H3ModQ → Prop} {atgt : MPt → β → H3ModQ → Prop}
    (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0)
    (oldT : H4OriginalRootAtEndpointV1 (α := β₀) O2 x2)
    (CsA : H1SlitProjectiveCalibrationAtlasV1 (α := α × α₀) (fun _ => O1) (fun _ => (0 : MPt))
      (fun _ i q => (∃ a, r1A a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i))
    (CtA : H1SlitProjectiveCalibrationAtlasV1 (α := β × β₀) (fun _ => O2) (fun _ => x2)
      (fun _ j q => (∃ b, r2A b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom x2 j))
    (A1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1_A) (fun _ => (0 : MPt)) asrc)
    (A2 : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O2_A) (fun _ => c1.affHom.base 0) atgt)
    (oldAS : α₁ → α × α₀) (oldAT : β₁ → β × β₀)
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1A : IsIndependentOperatorObjectV2 Lam O1_A) (hO2A : IsIndependentOperatorObjectV2 Lam O2_A)
    (hO1C : IsIndependentOperatorObjectV2 Lam O1_C) (hO2C : IsIndependentOperatorObjectV2 Lam O2_C)
    (hRef1A : IsOpFiniteRefinementV2 O1 O1_A r1A) (hRef2A : IsOpFiniteRefinementV2 O2 O2_A r2A)
    (hRef1CA : IsOpFiniteRefinementV2 O1_A O1_C p1A) (hRef2CA : IsOpFiniteRefinementV2 O2_A O2_C p2A)
    (hSky1_O : h4HasLocalSkyModuleDataV1 O1 0) (hSky2_O : h4HasLocalSkyModuleDataV1 O2 x2)
    (hSky1A : h4HasLocalSkyModuleDataV1 O1_A 0) (hSky2A : h4HasLocalSkyModuleDataV1 O2_A x2)
    (hSky1C : h4HasLocalSkyModuleDataV1 O1_C 0) (hSky2C : h4HasLocalSkyModuleDataV1 O2_C x2)
    (hNear1CA : h4IsOpRefinementNear O1_A O1_C p1A 0) (hNear2CA : h4IsOpRefinementNear O2_A O2_C p2A x2)
    (hf1CA_b : h_from1CA.base = id) (hf1CA_v : h_from1CA.Vsrc = O1_C.UY) (hf1CA_f : h_from1CA.f = fun p => (p1A p.1, p.2))
    (hf1CA_c : IsCalibratedAffineComparison (opToCalibratedAffine O1_C) (opToCalibratedAffine O1_A) h_from1CA)
    (ht2AC_b : h_to2AC.base = id) (ht2AC_v : h_to2AC.Vtgt = O2_C.UY) (ht2AC_f : h_to2AC.fInv = fun p => (p2A p.1, p.2))
    (ht2AC_c : IsCalibratedAffineComparison (opToCalibratedAffine O2_A) (opToCalibratedAffine O2_C) h_to2AC)
    (ht2AC_cov : ∀ a b z j, AtlasInChart O2_A.OY (O2_A.Q x2 a b z) j →
      atlasCoord O2_A.phiY (O2_A.Q x2 a b z) j ∈ h_to2AC.Vsrc j)
    (hU1C_vsrc : ∀ a, O1_C.UY a ⊆ c1.affHom.Vsrc (p1A a))
    (hAncS : h4AnchoredEndpointRootV1 (C := oldS) r1A CsA)
    (hAncT : h4AnchoredEndpointRootV1 (C := oldT) r2A CtA)
    (hFlatA1 : ∀ s, A1.flat s = CsA.flat 0) (hFlatA2 : ∀ s, A2.flat s = CtA.flat 0)
    (hAsrcKeep : ∀ a q, ((q 0, q 1), (1 : ℂ)) ∈ O1_A.modDom 0 a → asrc 0 a q)
    (hAtgtKeep : ∀ b q, ((q 0, q 1), (1 : ℂ)) ∈ O2_A.modDom (c1.affHom.base 0) b → atgt (c1.affHom.base 0) b q)
    (hSameAS : h4SameOriginalRootSliceV1 CsA A1 oldAS) (hSameAT : h4SameOriginalRootSliceV1 CtA A2 oldAT)
    (hc1 : IsRootedOpPhysicalComparisonV1 O1_A O2_A rho E phi psi c1 A1 A2) :
    ∃ (c1_C : OpPhysicalComparison (Fin m) (Fin n)) (γC δC : Type) (fγC : Fintype γC) (fδC : Fintype δC),
      letI := fγC; letI := fδC
      let keep1C : MPt → Fin m → H3ModQ → Prop := fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1_C.modDom 0 a
      let keep2C : MPt → Fin n → H3ModQ → Prop := fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom x2 b
      ∃ (Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := γC) (fun _ => O1_C) (fun _ => (0 : MPt)) keep1C)
        (Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := δC) (fun _ => O2_C) (fun _ => x2) keep2C)
        (old1C : γC → α₁) (old2C : δC → β₁) (h1C0 : c1_C.affHom.base 0 = x2),
        c1_C.affHom.base = c1.affHom.base ∧ c1_C.spin = c1.spin ∧
        (∀ a b, c1_C.kOp a b = c1.kOp (p1A a) (p2A b)) ∧
        (∀ a1 a2 b1 b2, c1_C.TOp a1 a2 b1 b2 = c1.TOp (p1A a1) (p1A a2) (p2A b1) (p2A b2)) ∧
        (∀ a b, c1_C.FMod a b = c1.FMod (p1A a) (p2A b)) ∧
        CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
          (c1_C.affHom, c1_C.spin)
          (h4CompAffHom (opToCalibratedAffine O2_A) (h4CompAffHom (opToCalibratedAffine O1_A) h_from1CA c1.affHom) h_to2AC, c1.spin) ∧
        h4SameOriginalRootSliceV1 A1 Cs_C old1C ∧
        h4SameOriginalRootSliceV1 CtA Ct_C (oldAT ∘ old2C) ∧
        (∀ a, A1.index (old1C a) = p1A (Cs_C.index a)) ∧
        (∀ s, Cs_C.flat s = A1.flat 0) ∧
        (∀ b, A2.index (old2C b) = p2A (Ct_C.index b)) ∧
        (∀ b, x2 ∈ A2.X (old2C b) ∧ Ct_C.V b ⊆ A2.V (old2C b)) ∧
        (∀ s, Ct_C.flat s = A2.flat x2) ∧
        IsRootedOpPhysicalComparisonV1 O1_C O2_C rho E phi psi c1_C Cs_C (h1C0.symm ▸ Ct_C) := by
  subst hx1
  have hStd1 : h4RootSliceStandardAtV1 A1 := hCoverAnc.2.2.2.2.2.1 hO1 hSky1_O oldS CsA hAncS A1 oldAS hSameAS
  have hStd2 : h4RootSliceStandardAtV1 A2 := hCoverAnc.2.2.2.2.2.1 hO2 hSky2_O oldT CtA hAncT A2 oldAT hSameAT
  have hFlat1 : A1.flat 0 ((false, false), false) f1CalibratedConePt = O1_A.coneFrame 0 := by
    rw [hFlatA1 0, hAncS.2.2.2.1 0, oldS.reference, (h4hb_ref_cone hRef1A).2]
  have hFlat2 : A2.flat (c1.affHom.base 0) ((false, false), false) f1CalibratedConePt = O2_A.coneFrame (c1.affHom.base 0) := by
    rw [hFlatA2 _, hAncT.2.2.2.1 0, oldT.reference, (h4hb_ref_cone hRef2A).2]
  rcases hRefRestr.2.1 A1 A2 hO1A hO2A hO1C hO2C hRef1CA hRef2CA hSky1A hSky2A hSky1C hSky2C
    hNear1CA hNear2CA hf1CA_b hf1CA_v hf1CA_f hf1CA_c ht2AC_b ht2AC_v ht2AC_f ht2AC_c ht2AC_cov
    hU1C_vsrc hStd1 hStd2
    (fun a q hq => hAsrcKeep (p1A a) q (hNear1CA.self_of_nhds.2.2.1 a hq))
    (fun b q hq => hAtgtKeep (p2A b) q (hNear2CA.self_of_nhds.2.2.1 b hq))
    hFlat1 hFlat2 hc1 with
    ⟨c1_C, γC, δC, fγC, fδC, Cs_C, Ct_C, old1C, old2C, h1C0, hR⟩
  let _ := fγC; let _ := fδC
  have hSameCtC : h4SameOriginalRootSliceV1 CtA Ct_C (oldAT ∘ old2C) :=
    h4hb_same_root_trans_x2 hRef2CA hNear2CA hR.2.2.2.2.2.2.2.2.2.1 hSameAT
      hR.2.2.2.2.2.2.2.2.2.2.1 hR.2.2.2.2.2.2.2.2.2.2.2.1 hR.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨c1_C, γC, δC, fγC, fδC, Cs_C, Ct_C, old1C, old2C, h1C0,
    hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2.1,
    hR.2.2.2.2.2.2.1, hSameCtC, hR.2.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2.1,
    hR.2.2.2.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h4hb_rooted_recast h1C0 Cs_C Ct_C hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private lemma h4hb_build_c2C_rooted {Lam : ℂ} {ι κ α β γ δ α₀ β₀ α₂ β₂ γC δC : Type} {m n : ℕ}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype α₀] [Fintype β₀]
    [Fintype α₂] [Fintype β₂] [Fintype γC] [Fintype δC]
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hConjAff : T_h_4c2c_conjugate_aff_hom_v1)
    (hOpConj : T_h_4c2c_common_refinement_op_conjugation_v1)
    (hModConj : T_h_4c2c_common_refinement_mod_conjugation_v1)
    (hGluing : T_h_4c2c_fixed_slice_designated_root_gluing_v1)
    (hConjSlit : T_h_4c2c_conj_slit_window_v1)
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1_B : IndependentOperatorTuple γ} {O2_B : IndependentOperatorTuple δ}
    {O1_C : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {r1A : α → ι} {r2A : β → κ} {r1B : γ → ι} {r2B : δ → κ}
    {r1C : Fin m → ι} {r2C : Fin n → κ} {p1B : Fin m → γ} {p2B : Fin n → δ}
    {h_from1B : CalibratedAffineHom γ ι} {h_to2B : CalibratedAffineHom κ δ}
    {h_from1C : CalibratedAffineHom (Fin m) ι} {h_to2C : CalibratedAffineHom κ (Fin n)}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h2_O : CalibratedAffineHom ι κ} {c2 : OpPhysicalComparison γ δ}
    {x2 : MPt} (hx2 : c2.affHom.base 0 = x2)
    {bsrc : MPt → γ → H3ModQ → Prop} {btgt : MPt → δ → H3ModQ → Prop}
    {keep1C : MPt → Fin m → H3ModQ → Prop} {keep2C : MPt → Fin n → H3ModQ → Prop}
    (hKeep1C : keep1C = fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1_C.modDom 0 a)
    (hKeep2C : keep2C = fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom x2 b)
    (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0)
    (oldT : H4OriginalRootAtEndpointV1 (α := β₀) O2 x2)
    (CsA : H1SlitProjectiveCalibrationAtlasV1 (α := α × α₀) (fun _ => O1) (fun _ => (0 : MPt))
      (fun _ i q => (∃ a, r1A a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i))
    (CtA : H1SlitProjectiveCalibrationAtlasV1 (α := β × β₀) (fun _ => O2) (fun _ => x2)
      (fun _ j q => (∃ b, r2A b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom x2 j))
    (CsB : H1SlitProjectiveCalibrationAtlasV1 (α := γ × α₀) (fun _ => O1) (fun _ => (0 : MPt))
      (fun _ i q => (∃ a, r1B a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i))
    (CtB : H1SlitProjectiveCalibrationAtlasV1 (α := δ × β₀) (fun _ => O2) (fun _ => x2)
      (fun _ j q => (∃ b, r2B b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom x2 j))
    (B1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O1_B) (fun _ => (0 : MPt)) bsrc)
    (B2 : H1SlitProjectiveCalibrationAtlasV1 (α := β₂) (fun _ => O2_B) (fun _ => c2.affHom.base 0) btgt)
    (Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := γC) (fun _ => O1_C) (fun _ => (0 : MPt)) keep1C)
    (Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := δC) (fun _ => O2_C) (fun _ => x2) keep2C)
    (oldCS : γC → α × α₀) (oldCT : δC → β × β₀)
    (oldBS : α₂ → γ × α₀) (oldBT : β₂ → δ × β₀)
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1B : IsIndependentOperatorObjectV2 Lam O1_B) (hO2B : IsIndependentOperatorObjectV2 Lam O2_B)
    (hO1C : IsIndependentOperatorObjectV2 Lam O1_C) (hO2C : IsIndependentOperatorObjectV2 Lam O2_C)
    (hRef1B : IsOpFiniteRefinementV2 O1 O1_B r1B) (hRef2B : IsOpFiniteRefinementV2 O2 O2_B r2B)
    (hRef1C : IsOpFiniteRefinementV2 O1 O1_C r1C) (hRef2C : IsOpFiniteRefinementV2 O2 O2_C r2C)
    (hSky1_O : h4HasLocalSkyModuleDataV1 O1 0) (hSky2_O : h4HasLocalSkyModuleDataV1 O2 x2)
    (hSky1B : h4HasLocalSkyModuleDataV1 O1_B 0) (hSky2B : h4HasLocalSkyModuleDataV1 O2_B x2)
    (hSky1C : h4HasLocalSkyModuleDataV1 O1_C 0) (hSky2C : h4HasLocalSkyModuleDataV1 O2_C x2)
    (hNear1B : h4IsOpRefinementNear O1 O1_B r1B 0) (hNear2B : h4IsOpRefinementNear O2 O2_B r2B x2)
    (hNear1C : h4IsOpRefinementNear O1 O1_C r1C 0) (hNear2C : h4IsOpRefinementNear O2 O2_C r2C x2)
    (hClk2_O : ∀ᶠ x in 𝓝 x2, h4MovingAffineClockAtV1 O2 x)
    (hf1B_b : h_from1B.base = id) (hf1B_v : h_from1B.Vsrc = O1_B.UY) (hf1B_f : h_from1B.f = fun p => (r1B p.1, p.2))
    (hf1B_c : IsCalibratedAffineComparison (opToCalibratedAffine O1_B) (opToCalibratedAffine O1) h_from1B)
    (ht2B_b : h_to2B.base = id) (ht2B_v : h_to2B.Vtgt = O2_B.UY) (ht2B_f : h_to2B.fInv = fun p => (r2B p.1, p.2))
    (ht2B_c : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2_B) h_to2B)
    (ht2B_cov : ∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j → atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h_to2B.Vsrc j)
    (hf1C_b : h_from1C.base = id) (hf1C_v : h_from1C.Vsrc = O1_C.UY) (hf1C_f : h_from1C.f = fun p => (r1C p.1, p.2))
    (hf1C_c : IsCalibratedAffineComparison (opToCalibratedAffine O1_C) (opToCalibratedAffine O1) h_from1C)
    (ht2C_b : h_to2C.base = id) (ht2C_v : h_to2C.Vtgt = O2_C.UY) (ht2C_f : h_to2C.fInv = fun p => (r2C p.1, p.2))
    (ht2C_c : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2_C) h_to2C)
    (ht2C_cov : ∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j → atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h_to2C.Vsrc j)
    (hArr2O : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h2_O c2.spin)
    (hGerm2B : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_B) (opToCalibratedAffine O2_B)
      (c2.affHom, c2.spin) (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1B h2_O) h_to2B, c2.spin))
    (hc2 : IsRootedOpPhysicalComparisonV1 O1_B O2_B rho E phi psi c2 B1 B2)
    (hO1C_sub : ∀ a, O1_C.UY a ⊆ O1.OY (r1C a) (r1B (p1B a)) ∧
      Set.MapsTo (O1.phiY (r1C a) (r1B (p1B a))) (O1_C.UY a) (O1_B.UY (p1B a) ∩ c2.affHom.Vsrc (p1B a)))
    (hO2C_sub : ∀ b, O2_C.UY b ⊆ O2.OY (r2C b) (r2B (p2B b)) ∧
      Set.MapsTo (O2.phiY (r2C b) (r2B (p2B b))) (O2_C.UY b) (O2_B.UY (p2B b)))
    (hO1C_toB : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z u, AtlasInChart O1_C.OY (O1_C.Q x a b z) u →
      AtlasInChart O1_B.OY (O1_B.Q x a b z) (p1B u))
    (hO2C_toB : ∀ᶠ x in 𝓝 x2, ∀ a b z v, AtlasInChart O2_C.OY (O2_C.Q x a b z) v →
      AtlasInChart O2_B.OY (O2_B.Q x a b z) (p2B v))
    (hO1C_ph : ∀ a, O1_C.UOp a ⊆ O1.OOp (r1C a) (r1B (p1B a)) ∧
      Set.MapsTo (f1ContactSymplect (O1.phiY (r1C a) (r1B (p1B a))) (O1.cY (r1C a) (r1B (p1B a))))
        (O1_C.UOp a) (O1_B.UOp (p1B a)))
    (hO2C_ph : ∀ b, O2_C.UOp b ⊆ O2.OOp (r2C b) (r2B (p2B b)) ∧
      Set.MapsTo (f1ContactSymplect (O2.phiY (r2C b) (r2B (p2B b))) (O2.cY (r2C b) (r2B (p2B b))))
        (O2_C.UOp b) (O2_B.UOp (p2B b)))
    (hO1C_o2 : ∀ a1 a2, Set.MapsTo (f1ContactSymplect (O1.phiY (r1C a1) (r1B (p1B a1))) (O1.cY (r1C a1) (r1B (p1B a1))))
      (O1_C.OOp a1 a2) (O1_B.OOp (p1B a1) (p1B a2) ∩
        O1.O3Op (r1B (p1B a1)) (r1C a1) (r1C a2) ∩ O1.O3Op (r1B (p1B a1)) (r1B (p1B a2)) (r1C a2)))
    (hO1C_o3 : ∀ a1 a2 a3, Set.MapsTo (f1ContactSymplect (O1.phiY (r1C a1) (r1B (p1B a1))) (O1.cY (r1C a1) (r1B (p1B a1))))
      (O1_C.O3Op a1 a2 a3) (O1_B.O3Op (p1B a1) (p1B a2) (p1B a3) ∩
        O1.O4Op (r1B (p1B a1)) (r1C a1) (r1C a2) (r1C a3) ∩
        O1.O4Op (r1B (p1B a1)) (r1B (p1B a2)) (r1C a2) (r1C a3) ∩
        O1.O4Op (r1B (p1B a1)) (r1B (p1B a2)) (r1B (p1B a3)) (r1C a3)))
    (hO2C_o2 : ∀ b1 b2, Set.MapsTo (f1ContactSymplect (O2.phiY (r2C b1) (r2B (p2B b1))) (O2.cY (r2C b1) (r2B (p2B b1))))
        (O2_C.OOp b1 b2) (O2_B.OOp (p2B b1) (p2B b2)) ∧
      O2_C.OOp b1 b2 ⊆ O2.O3Op (r2C b1) (r2B (p2B b1)) (r2B (p2B b2)) ∩ O2.O3Op (r2C b1) (r2C b2) (r2B (p2B b2)))
    (hO2C_o3 : ∀ b1 b2 b3, Set.MapsTo (f1ContactSymplect (O2.phiY (r2C b1) (r2B (p2B b1))) (O2.cY (r2C b1) (r2B (p2B b1))))
        (O2_C.O3Op b1 b2 b3) (O2_B.O3Op (p2B b1) (p2B b2) (p2B b3)) ∧
      O2_C.O3Op b1 b2 b3 ⊆ O2.O4Op (r2C b1) (r2B (p2B b1)) (r2B (p2B b2)) (r2B (p2B b3)) ∩
        O2.O4Op (r2C b1) (r2C b2) (r2B (p2B b2)) (r2B (p2B b3)) ∩
        O2.O4Op (r2C b1) (r2C b2) (r2C b3) (r2B (p2B b3)))
    (hMod1NV : ∀ u, ∀ pt ∈ O1_C.modDom 0 u,
      ((O1_C.modPatch u).1 ≠ (O1_B.modPatch (p1B u)).1 → pt.1.1 ≠ 0) ∧
      ((O1_C.modPatch u).2 ≠ (O1_B.modPatch (p1B u)).2 → pt.1.2 ≠ 0))
    (hMod2NV : ∀ v, ∀ pt ∈ O2_C.modDom x2 v,
      ((O2_C.modPatch v).1 ≠ (O2_B.modPatch (p2B v)).1 → pt.1.1 ≠ 0) ∧
      ((O2_C.modPatch v).2 ≠ (O2_B.modPatch (p2B v)).2 → pt.1.2 ≠ 0))
    (hAncCsA : h4AnchoredEndpointRootV1 (C := oldS) r1A CsA)
    (hAncCtA : h4AnchoredEndpointRootV1 (C := oldT) r2A CtA)
    (hAncCsB : h4AnchoredEndpointRootV1 (C := oldS) r1B CsB)
    (hAncCtB : h4AnchoredEndpointRootV1 (C := oldT) r2B CtB)
    (hSameCS : h4SameOriginalRootSliceV1 CsA Cs_C oldCS)
    (hSameCT : h4SameOriginalRootSliceV1 CtA Ct_C oldCT)
    (hIdxCS : ∀ a, CsA.index (oldCS a) = r1C (Cs_C.index a))
    (hIdxCT : ∀ b, CtA.index (oldCT b) = r2C (Ct_C.index b))
    (hFlatCsC : Cs_C.flat 0 ((false, false), false) f1CalibratedConePt = O1_C.coneFrame 0)
    (hFlatCtC : Ct_C.flat x2 ((false, false), false) f1CalibratedConePt = O2_C.coneFrame x2)
    (hSameBS : h4SameOriginalRootSliceV1 CsB B1 oldBS)
    (hSameBT : h4SameOriginalRootSliceV1 CtB B2 oldBT)
    (hIdxBS : ∀ a, CsB.index (oldBS a) = r1B (B1.index a))
    (hIdxBT : ∀ b, CtB.index (oldBT b) = r2B (B2.index b)) :
    ∃ (c2_C : OpPhysicalComparison (Fin m) (Fin n)) (h2C0 : c2_C.affHom.base 0 = x2),
      c2_C.spin = c2.spin ∧ c2_C.affHom.base = c2.affHom.base ∧
      (∀ a b, c2_C.kOp a b =
        O2.phiOp (r2C b) (r2B (p2B b)) ∘ c2.kOp (p1B a) (p2B b) ∘ O1.phiOp (r1B (p1B a)) (r1C a)) ∧
      (∀ a1 a2 b1 b2,
        let dS := f1ZProd 0 0 (O1.COp (r1B (p1B a1)) (r1C a1) (r1C a2))
          (f1ZAdjoint 0 (O1.COp (r1B (p1B a1)) (r1B (p1B a2)) (r1C a2)))
        let dT := f1ZProd 0 0 (O2.COp (r2C b1) (r2B (p2B b1)) (r2B (p2B b2)))
          (f1ZAdjoint 0 (O2.COp (r2C b1) (r2C b2) (r2B (p2B b2))))
        c2_C.TOp a1 a2 b1 b2 =
          f1ZProd 0 0 (O2.phiOp (r2C b1) (r2B (p2B b1))
            (f1ZProd 0 0 (c2.kOp (p1B a1) (p2B b1) dS) (c2.TOp (p1B a1) (p1B a2) (p2B b1) (p2B b2)))) dT) ∧
      (∀ a b, c2_C.FMod a b =
        O2.tauMod x2 (r2C b) (r2B (p2B b)) ∘ c2.FMod (p1B a) (p2B b) ∘ O1.tauMod 0 (r1B (p1B a)) (r1C a)) ∧
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
        (c2_C.affHom, c2_C.spin)
        (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1C h2_O) h_to2C, c2.spin) ∧
      IsRootedOpPhysicalComparisonV1 O1_C O2_C rho E phi psi c2_C Cs_C (h2C0.symm ▸ Ct_C) := by
  subst hx2
  have hc2_surj := h4hb_comp_surj_of_rooted hO2B hSky2B hc2
  rcases hConjAff hO1 hO2 hO1B hO2B hO1C hO2C hRef1B hRef2B hRef1C hRef2C
    hSky2_O hSky2B hSky2C hNear2B hNear2C hClk2_O
    hf1B_b hf1B_v hf1B_f hf1B_c ht2B_b ht2B_v ht2B_f ht2B_c ht2B_cov
    hf1C_b hf1C_v hf1C_f hf1C_c ht2C_b ht2C_v ht2C_f ht2C_c ht2C_cov
    hArr2O hc2.1 hGerm2B hc2_surj hO1C_sub hO2C_sub hO1C_toB hO2C_toB
    (fun a b z j hj => (hc2.2.2.2.1 a b z j hj).1) hO1C_ph hO2C_ph with ⟨h2C, hC⟩
  have hOp2C := hOpConj hO1 hO2 hO1B hO2B hO1C hO2C hRef1B hRef2B hRef1C hRef2C
    hc2 hC.2.1 hO1C_sub hO1C_ph hO2C_ph hO1C_o2 hO1C_o3 hO2C_o2 hO2C_o3 hC.2.2.2.2.2.2.1
    (fun u v y2 hy2 hu => (hC.2.2.2.2.2.1 u v y2 hy2 hu).2.2.2)
  have hMod2C := hModConj hO1 hO2 hO1B hO2B hO1C hO2C hRef1B hRef2B hRef1C hRef2C
    hSky1_O hSky2_O hSky1B hSky2B hSky1C hSky2C hNear1B hNear2B hNear1C hNear2C
    hc2 hC.1 hC.2.1 hO1C_sub hO2C_sub hO1C_ph hO2C_ph hO1C_o2 hO2C_o2 hC.2.2.2.2.2.2.1
    hO1C_toB.self_of_nhds hO2C_toB.self_of_nhds hMod1NV hMod2NV
    (fun u v y hy hv => ⟨(hC.2.2.2.2.1 u v y hy hv).1, (hC.2.2.2.2.1 u v y hy hv).2.1⟩)
    (fun u v y2 hy2 hu => (hC.2.2.2.2.2.1 u v y2 hy2 hu).2.2.2)
  let kOp2 : Fin m → Fin n → F1ZSym → F1ZSym := fun a b =>
    O2.phiOp (r2C b) (r2B (p2B b)) ∘ c2.kOp (p1B a) (p2B b) ∘ O1.phiOp (r1B (p1B a)) (r1C a)
  let TOp2 : Fin m → Fin m → Fin n → Fin n → F1ZSym := fun a1 a2 b1 b2 =>
    let dS := f1ZProd 0 0 (O1.COp (r1B (p1B a1)) (r1C a1) (r1C a2))
      (f1ZAdjoint 0 (O1.COp (r1B (p1B a1)) (r1B (p1B a2)) (r1C a2)))
    let dT := f1ZProd 0 0 (O2.COp (r2C b1) (r2B (p2B b1)) (r2B (p2B b2)))
      (f1ZAdjoint 0 (O2.COp (r2C b1) (r2C b2) (r2B (p2B b2))))
    f1ZProd 0 0 (O2.phiOp (r2C b1) (r2B (p2B b1))
      (f1ZProd 0 0 (c2.kOp (p1B a1) (p2B b1) dS) (c2.TOp (p1B a1) (p1B a2) (p2B b1) (p2B b2)))) dT
  let FMod2 : Fin m → Fin n → OpModSec → OpModSec := fun a b =>
    O2.tauMod (c2.affHom.base 0) (r2C b) (r2B (p2B b)) ∘ c2.FMod (p1B a) (p2B b) ∘ O1.tauMod 0 (r1B (p1B a)) (r1C a)
  let c2_C : OpPhysicalComparison (Fin m) (Fin n) := ⟨h2C, c2.spin, kOp2, TOp2, FMod2⟩
  have h2C0 : c2_C.affHom.base 0 = c2.affHom.base 0 := congrFun hC.1 0
  have hMod1C := (hSky1C.choose_spec.2.2.2 0 (mem_of_mem_nhds hSky1C.choose_spec.1)).2.2
  have hData2C := hSky2C.choose_spec.2.2.2 (c2.affHom.base 0) (mem_of_mem_nhds hSky2C.choose_spec.1)
  have hStdCsC : h4RootSliceStandardAtV1 Cs_C := hCoverAnc.2.2.2.2.2.1 hO1 hSky1_O oldS CsA hAncCsA Cs_C oldCS hSameCS
  have hStdCtC : h4RootSliceStandardAtV1 Ct_C := hCoverAnc.2.2.2.2.2.1 hO2 hSky2_O oldT CtA hAncCtA Ct_C oldCT hSameCT
  have hGl : h4HasSliceGluedModuleMapsV1 O1_C O2_C h2C kOp2 TOp2 Cs_C (h2C0.symm ▸ Ct_C) := by
    have hCov1 := h4hb_id_cover hMod1C hC.2.2.1
    have hCov2 : h4c2c_chartsCoverSky O2_C (h2C.base 0) id h2C.Vtgt := by
      rw [h2C0]; exact h4hb_id_cover hData2C.2.2 hC.2.2.2.1
    have hT : ∀ (y : MPt) (hy : y = c2.affHom.base 0),
        h4RootSliceStandardAtV1 (hy.symm ▸ Ct_C) ∧
        (hy.symm ▸ Ct_C).flat y ((false, false), false) f1CalibratedConePt = O2_C.coneFrame y := by
      rintro _ rfl; exact ⟨hStdCtC, hFlatCtC⟩
    exact hGluing O1_C O2_C h2C c2.spin kOp2 hO1C hO2C hC.2.1 hOp2C.1 hC.2.1.1.continuousAt
      hC.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2 hSky1C (h2C0.symm ▸ hSky2C) hCov1 hCov2 TOp2 hOp2C.2.1
      Cs_C (h2C0.symm ▸ Ct_C) hStdCsC (hT _ h2C0).1
      (fun i j q hq => by rw [hKeep1C]; simpa using hq.1.1)
      (fun i j q hq => by rw [hKeep2C]; have hq' := hq.1.1; rw [h2C0] at hq'; simpa using hq')
      hFlatCsC (hT _ h2C0).2
  rcases hGl with ⟨cover, _, _, hGlR⟩
  have hSlit : ∀ R ∈ cover, h4GluedSliceWindowSlitMarkComparisonV1 R c2_C.FMod := fun R _ =>
    hConjSlit oldS oldT CsA CtA CsB CtB B1 B2 Cs_C Ct_C oldCS oldCT oldBS oldBT h2C0
      hO1 hO2 hO1B hO2B hO1C hO2C hRef1B hRef2B hRef1C hRef2C
      hSky1_O hSky2_O hSky1B hSky2B hSky1C hSky2C hNear1B hNear2B hNear1C hNear2C
      hc2 hC.2.1 (fun i j Ws Wt hP d v hv => ((hMod2C.1 i j).1 Ws Wt hP).2.2.2 d v hv)
      hC.1 (fun _ _ => rfl) hO1C_sub hO2C_sub hO1C_toB.self_of_nhds hO2C_toB.self_of_nhds
      hC.2.2.2.2.1 (fun u v => ⟨(hC.2.2.2.2.2.2.1 u v).1, fun q hq => ((hC.2.2.2.2.2.2.1 u v).2 q hq).1⟩)
      hMod1NV hMod2NV hAncCsA hAncCtA hAncCsB hAncCtB
      hSameCS hSameCT hIdxCS hIdxCT hSameBS hSameBT hIdxBS hIdxBT R
  have hCone : ∃ hF : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
      ∀ᶠ x in 𝓝 (0 : MPt), O1_C.coneFrame x ≠ 0 ∧ O2_C.coneFrame (c2_C.affHom.base x) ≠ 0 ∧
        f1IsConeLocalSystemIso (O2_C.coneLocSys (c2_C.affHom.base x)) (O1_C.coneLocSys x) (hF x) ∧
        hF x ((false, false), false) f1CalibratedConePt * O1_C.coneFrame x = O2_C.coneFrame (c2_C.affHom.base x) := by
    rcases hc2.2.2.2.2.2.2.2.2.2.1 with ⟨hF, hhF⟩
    refine ⟨hF, ?_⟩
    filter_upwards [hhF] with x hx
    change O1_C.coneFrame x ≠ 0 ∧ O2_C.coneFrame (h2C.base x) ≠ 0 ∧ _
    rw [hC.1, (h4hb_ref_cone hRef1C).1, (h4hb_ref_cone hRef1C).2,
        (h4hb_ref_cone hRef2C).1, (h4hb_ref_cone hRef2C).2]
    rw [(h4hb_ref_cone hRef1B).1, (h4hb_ref_cone hRef1B).2,
        (h4hb_ref_cone hRef2B).1, (h4hb_ref_cone hRef2B).2] at hx
    exact hx
  have h2C0' : h2C.base 0 = c2.affHom.base 0 := h2C0
  have hRoot2C : IsRootedOpPhysicalComparisonV1 O1_C O2_C rho E phi psi c2_C Cs_C (h2C0.symm ▸ Ct_C) :=
    ⟨hC.2.1, h2C0.symm ▸ hData2C.2.2, hC.2.2.1,
     fun a b z j hj => by
       have hj' : AtlasInChart O2_C.OY (O2_C.Q (c2.affHom.base 0) a b z) j := by
         change AtlasInChart O2_C.OY (O2_C.Q (h2C.base 0) a b z) j at hj; rwa [h2C0'] at hj
       exact ⟨by change atlasCoord O2_C.phiY (O2_C.Q (h2C.base 0) a b z) j ∈ h2C.Vtgt j; rw [h2C0']; exact hC.2.2.2.1 a b z j hj',
         fun t ht => by
           change f1ContactToPhase (atlasCoord O2_C.phiY (O2_C.Q (h2C.base 0) a b z) j) t ∈ O2_C.UOp j
           rw [h2C0']; exact (hData2C.2.1 a b z t ht).1 j hj'⟩,
     hOp2C.1, hOp2C.2.1, hOp2C.2.2, hMod2C.1, hMod2C.2, hCone, ⟨cover, hGlR.1, hSlit⟩⟩
  exact ⟨c2_C, h2C0, rfl, hC.1, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, ⟨hC.2.2.2.2.2.2.2, rfl⟩, hRoot2C⟩

private lemma h4hb_call_rooted_faithfulness {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    (hFaith : T_h_4c2c_rooted_faithfulness_v1)
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {c1 c2 : OpPhysicalComparison ι κ} {x2 : MPt}
    (h10 : c1.affHom.base 0 = x2) (h20 : c2.affHom.base 0 = x2)
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => x2) rt)
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hSky2 : h4HasLocalSkyModuleDataV1 O2 x2) (hStdCt : h4RootSliceStandardAtV1 Ct)
    (hc1 : IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c1 Cs (h10.symm ▸ Ct))
    (hc2 : IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c2 Cs (h20.symm ▸ Ct))
    (hGerm : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      (c1.affHom, c1.spin) (c2.affHom, c2.spin)) :
    OpPhysicalHomEquivV2 O1 O2 c1 c2 := by
  subst h10
  exact (hFaith.1 Cs Ct (h20.symm ▸ Ct) hO1 hO2 hSky2 hStdCt (fun _ => rfl) hc1 hc2).mpr hGerm

/-! ### 6. Main Assembly and Final Theorem -/

theorem S_h_4c2c_common_refinement_and_arrow_lift_v1_v1
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hRefRestr : T_h_4c2c_refinement_restriction_v1)
    (hConjAff : T_h_4c2c_conjugate_aff_hom_v1)
    (hOpConj : T_h_4c2c_common_refinement_op_conjugation_v1)
    (hModConj : T_h_4c2c_common_refinement_mod_conjugation_v1)
    (hUncondLift : T_h_4c2c_unconditional_arrow_lift_v1)
    (hClock : T_h_4c2c_chosen_moving_sky_clock_v1)
    (hGluing : T_h_4c2c_fixed_slice_designated_root_gluing_v1)
    (hFaith : T_h_4c2c_rooted_faithfulness_v1)
    (hConjSlit : T_h_4c2c_conj_slit_window_v1) :
    T_h_4c2c_common_refinement_and_arrow_lift_v1 := by
  refine ⟨?_, hUncondLift⟩
  intro Lam ι κ α β γ δ α₀ β₀ α₁ β₁ α₂ β₂ _ _ _ _ _ _ _ _ _ _
    O1 O2 O1_A O2_A O1_B O2_B r1A r2A r1B r2B h_from1A h_to2A h_from1B h_to2B
    rho E phi psi h1_O h2_O c1 c2 oldS oldT asrc atgt bsrc btgt
    CsA CtA CsB CtB A1 A2 B1 B2 oldAS oldAT oldBS oldBT C1 C2 x2
    hO1 hO2 hO1A hO2A hO1B hO2B hSky2_O hClk2_O
    hRef1A hRef2A hRef1B hRef2B hSky2_A hSky2_B hNear2A hNear2B
    hf1A_b hf1A_v hf1A_f hf1A_c ht2A_b ht2A_v ht2A_f ht2A_c ht2A_cov
    hf1B_b hf1B_v hf1B_f hf1B_c ht2B_b ht2B_v ht2B_f ht2B_c ht2B_cov
    hArr1O hArr2O hGerm1A hGerm2B
    hAncCsA hAncCtA hAncCsB hAncCtB hIdxAS hIdxAT hIdxBS hIdxBT
    hFlatA1 hFlatA2 hFlatB1 hFlatB2 hAsrcKeep hAtgtKeep
    hSameAS hSameAT hSameBS hSameBT hc1 hc2 hGerm12
  -- Basepoint equalities
  have hx2_eq : h1_O.base 0 = h2_O.base 0 := hGerm12.1.1.self_of_nhds
  have hc1_0 : c1.affHom.base 0 = x2 := by
    have h := hGerm1A.1.1.self_of_nhds
    dsimp only [h4CompAffHom] at h; rw [hf1A_b, ht2A_b] at h; exact h
  have hc2_0 : c2.affHom.base 0 = x2 := by
    have h := hGerm2B.1.1.self_of_nhds
    dsimp only [h4CompAffHom] at h; rw [hf1B_b, ht2B_b] at h; exact h.trans hx2_eq.symm
  have hSky1_O := h4hb_sky0_of_obj hO1; have hSky1_A := h4hb_sky0_of_obj hO1A
  have hSky1_B := h4hb_sky0_of_obj hO1B
  have hSky2_O0 := h4hb_sky0_of_obj hO2; have hSky2_A0 := h4hb_sky0_of_obj hO2A
  have hSky2_B0 := h4hb_sky0_of_obj hO2B
  have hNear1A := h4hb_near0_of_ref hRef1A; have hNear1B := h4hb_near0_of_ref hRef1B
  have hNear2A_0 := h4hb_near0_of_ref hRef2A; have hNear2B_0 := h4hb_near0_of_ref hRef2B
  have hClk2_A := h4hb_clk_ref hO2 hO2A hRef2A hNear2A hClk2_O
  -- Step A: Axis-avoiding common sky covers for O1 (at 0) and O2 (at 0 and x2, avoiding axes at x2)
  have h1B_equiv : ∀ p q, AtlasMapsTo O1.OY O1.phiY O1_B.OY O1_B.phiY h_from1B.Vtgt h_from1B.fInv p q ↔
      AtlasMapsTo O1_B.OY O1_B.phiY O1.OY O1.phiY O1_B.UY (fun u => (r1B u.1, u.2)) q p := fun p q =>
    ⟨fun h => by have h' := hf1B_c.2.2.2.2.2.2.2.2.1 q p h; rwa [hf1B_v, hf1B_f] at h',
     fun h => hf1B_c.2.2.2.2.2.2.2.1 q p (by rwa [hf1B_v, hf1B_f])⟩
  have h2B_equiv : ∀ p q, AtlasMapsTo O2.OY O2.phiY O2_B.OY O2_B.phiY h_to2B.Vsrc h_to2B.f p q ↔
      AtlasMapsTo O2_B.OY O2_B.phiY O2.OY O2.phiY O2_B.UY (fun u => (r2B u.1, u.2)) q p := fun p q =>
    ⟨fun h => by have h' := ht2B_c.2.2.2.2.2.2.2.1 p q h; rwa [ht2B_v, ht2B_f] at h',
     fun h => ht2B_c.2.2.2.2.2.2.2.2.1 p q (by rwa [ht2B_v, ht2B_f])⟩
  rcases h4hb_common_sky_cover_nv hO1 hO1A hO1B hSky1_O hSky1_A hSky1_B hNear1A hNear1B
    hSky1_O hSky1_A hSky1_B hNear1A hNear1B
    hf1B_c.2.2.2.2.1.1 hf1B_c.2.2.2.2.2.2.1 h1B_equiv
    (fun a b z => hf1B_c.2.2.2.2.1.2 (O1.Q 0 a b z) ⟨a, b, z, rfl⟩)
    c1.affHom.Vsrc c2.affHom.Vsrc
    (fun a => (hc1.1.2.2.2.2.1.1 a).1) (fun b => (hc2.1.2.2.2.2.1.1 b).1)
    hc1.2.2.1 hc2.2.2.1 with ⟨m, p1A, p1B, k1B, U1, hCov1⟩
  have h2B_cov_x2 : ∀ a b z, AtlasIn O2.OY O2.phiY h_to2B.Vsrc (O2.Q x2 a b z) := fun a b z => by
    rcases (hSky2_O.choose_spec.2.2.2 x2 (mem_of_mem_nhds hSky2_O.choose_spec.1)).2.2.2.2.2.1 a b z
      with ⟨j, h1, h2, hjIn⟩
    have hSameQ := (hSky2_O.choose_spec.2.2.2 x2 (mem_of_mem_nhds hSky2_O.choose_spec.1)).1.1 _ _ _ _ _ _
      (h4hb_p1p1Same_coord (σ := (a, b)) (τ := O2.modPatch j) (q := z) h1 h2)
    exact ⟨(j, atlasCoord O2.phiY (O2.Q x2 (O2.modPatch j).1 (O2.modPatch j).2 (p1p1Coord (a, b) (O2.modPatch j) z)) j),
      h4hb_same_trans (h4hb_at hO2) hSameQ (h4hb_in_same_coord hjIn), ht2B_cov _ _ _ j hjIn⟩
  rcases h4hb_common_sky_cover_nv hO2 hO2A hO2B hSky2_O0 hSky2_A0 hSky2_B0 hNear2A_0 hNear2B_0
    hSky2_O hSky2_A hSky2_B hNear2A hNear2B
    ht2B_c.2.2.2.1.1 ht2B_c.2.2.2.2.2.1 h2B_equiv
    (fun a b z => ht2B_c.2.2.2.1.2 (O2.Q 0 a b z) ⟨a, b, z, rfl⟩)
    (fun _ => Set.univ) (fun _ => Set.univ) (fun _ => isOpen_univ) (fun _ => isOpen_univ)
    (fun _ _ _ _ _ => Set.mem_univ _) (fun _ _ _ _ _ => Set.mem_univ _) with
    ⟨n0, p2A0, p2B0, k2B0, U20, hCov20⟩
  rcases h4hb_common_sky_cover_nv hO2 hO2A hO2B hSky2_O hSky2_A hSky2_B hNear2A hNear2B
    hSky2_O hSky2_A hSky2_B hNear2A hNear2B
    ht2B_c.2.2.2.1.1 ht2B_c.2.2.2.2.2.1 h2B_equiv h2B_cov_x2
    (fun _ => Set.univ) (fun _ => Set.univ) (fun _ => isOpen_univ) (fun _ => isOpen_univ)
    (fun _ _ _ _ _ => Set.mem_univ _) (fun _ _ _ _ _ => Set.mem_univ _) with
    ⟨n2, p2A2, p2B2, k2B2, U22, hCov22⟩
  let n : ℕ := n0 + n2
  let p2A : Fin n → β := Fin.addCases p2A0 p2A2
  let p2B : Fin n → δ := Fin.addCases p2B0 p2B2
  let k2B : Fin n → κ := Fin.addCases k2B0 k2B2
  let U2 : Fin n → Set P9Pt := Fin.addCases U20 U22
  have hU2 : ∀ v : Fin n, IsOpen (U2 v) ∧ U2 v ⊆ O2_A.UY (p2A v) ∧
      U2 v ⊆ O2.OY (r2A (p2A v)) (r2B (p2B v)) ∧
      Set.MapsTo (O2.phiY (r2A (p2A v)) (r2B (p2B v))) (U2 v) (O2_B.UY (p2B v)) ∧
      U2 v ⊆ O2.OY (r2A (p2A v)) (k2B v) ∧
      (∀ y ∈ U2 v, O2.phiY (r2A (p2A v)) (k2B v) y ∈ h_to2B.Vsrc (k2B v) ∧
        AtlasInChart O2_B.OY (h_to2B.f (k2B v, O2.phiY (r2A (p2A v)) (k2B v) y)) (p2B v)) ∧
      {q ∈ f1ConicSector | f1PhaseToContact q ∈ U2 v} ⊆ O2.OOp (r2A (p2A v)) (r2B (p2B v)) ∧
      Set.MapsTo (f1ContactSymplect (O2.phiY (r2A (p2A v)) (r2B (p2B v))) (O2.cY (r2A (p2A v)) (r2B (p2B v))))
        {q ∈ f1ConicSector | f1PhaseToContact q ∈ U2 v} (O2_B.UOp (p2B v)) ∧
      (∀ z : ℂ × ℂ,
        AtlasInChart O2_A.OY (O2_A.Q x2 (O2_A.modPatch (p2A v)).1 (O2_A.modPatch (p2A v)).2 z) (p2A v) →
        atlasCoord O2_A.phiY (O2_A.Q x2 (O2_A.modPatch (p2A v)).1 (O2_A.modPatch (p2A v)).2 z) (p2A v) ∈ U2 v →
        ((O2_A.modPatch (p2A v)).1 ≠ (O2_B.modPatch (p2B v)).1 → z.1 ≠ 0) ∧
        ((O2_A.modPatch (p2A v)).2 ≠ (O2_B.modPatch (p2B v)).2 → z.2 ≠ 0)) := by
    intro v
    refine Fin.addCases (fun i => ?_) (fun j => ?_) v
    · simp only [p2A, p2B, k2B, U2, Fin.addCases_left]
      have h := hCov20.2 i
      exact ⟨h.1, h.2.1, h.2.2.2.1, fun y hy => (h.2.2.2.2.1 hy).1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩
    · simp only [p2A, p2B, k2B, U2, Fin.addCases_right]
      have h := hCov22.2 j
      exact ⟨h.1, h.2.1, h.2.2.2.1, fun y hy => (h.2.2.2.2.1 hy).1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩
  have hCov2A_all0 : h4c2c_chartsCoverSky O2_A 0 p2A U2 := fun a b z =>
    let ⟨i, hi⟩ := hCov20.1 a b z; ⟨Fin.castAdd n2 i, by simp only [p2A, U2, Fin.addCases_left]; exact hi⟩
  have hCov2A_allx2 : h4c2c_chartsCoverSky O2_A x2 p2A U2 := fun a b z =>
    let ⟨j, hj⟩ := hCov22.1 a b z; ⟨Fin.natAdd n0 j, by simp only [p2A, U2, Fin.addCases_right]; exact hj⟩
  -- Step B: Chosen refinements O1_C0, O2_C0 and h_from1C, h_to2C
  let r1C : Fin m → ι := r1A ∘ p1A
  let r2C : Fin n → κ := r2A ∘ p2A
  rcases hClock Lam α m O1_A p1A U1 hO1A (fun u => (hCov1.2 u).1) (fun u => (hCov1.2 u).2.1) hCov1.1 with ⟨R1_A, _⟩
  rcases hClock Lam ι m O1 r1C U1 hO1 (fun u => (hCov1.2 u).1) (fun u => (hCov1.2 u).2.1.trans (hRef1A.1 (p1A u)).2.1)
    (h4hb_cover_lift hO1 hRef1A hNear1A hCov1.1) with ⟨R1_O, _⟩
  rcases hClock Lam β n O2_A p2A U2 hO2A (fun v => (hU2 v).1) (fun v => (hU2 v).2.1) hCov2A_all0 with ⟨R2_A, hCl2_A⟩
  rcases hClock Lam κ n O2 r2C U2 hO2 (fun v => (hU2 v).1) (fun v => (hU2 v).2.1.trans (hRef2A.1 (p2A v)).2.1)
    (h4hb_cover_lift hO2 hRef2A hNear2A_0 hCov2A_all0) with ⟨R2_O, hCl2_O⟩
  have h1A_equiv : ∀ p q, AtlasMapsTo O1.OY O1.phiY O1_A.OY O1_A.phiY h_from1A.Vtgt h_from1A.fInv p q ↔
      AtlasMapsTo O1_A.OY O1_A.phiY O1.OY O1.phiY O1_A.UY (fun u => (r1A u.1, u.2)) q p := fun p q =>
    ⟨fun h => by have h' := hf1A_c.2.2.2.2.2.2.2.2.1 q p h; rwa [hf1A_v, hf1A_f] at h',
     fun h => hf1A_c.2.2.2.2.2.2.2.1 q p (by rwa [hf1A_v, hf1A_f])⟩
  have h2A_equiv : ∀ p q, AtlasMapsTo O2.OY O2.phiY O2_A.OY O2_A.phiY h_to2A.Vsrc h_to2A.f p q ↔
      AtlasMapsTo O2_A.OY O2_A.phiY O2.OY O2.phiY O2_A.UY (fun u => (r2A u.1, u.2)) q p := fun p q =>
    ⟨fun h => by have h' := ht2A_c.2.2.2.2.2.2.2.1 p q h; rwa [ht2A_v, ht2A_f] at h',
     fun h => ht2A_c.2.2.2.2.2.2.2.2.1 p q (by rwa [ht2A_v, ht2A_f])⟩
  have hTr1 := h4hb_oy_eq_and_transfer hCoverAnc hO1 hO1A hRef1A hf1A_c.2.2.2.2.2.2.1 h1A_equiv R1_A R1_O
  have hTr2 := h4hb_oy_eq_and_transfer hCoverAnc hO2 hO2A hRef2A ht2A_c.2.2.2.2.2.1 h2A_equiv R2_A R2_O
  have hRef1C0 : IsOpFiniteRefinementV2 O1 R1_A.object r1C := hAffGerm.1 hO1 hO1A R1_A.independent hRef1A R1_A.finite
  have hRef2C0 : IsOpFiniteRefinementV2 O2 R2_A.object r2C := hAffGerm.1 hO2 hO2A R2_A.independent hRef2A R2_A.finite
  have hSky1C0 := h4hb_sky0_of_obj R1_A.independent
  have hSky2C0_0 := h4hb_sky0_of_obj R2_A.independent
  have hNear1C0 := h4hb_near0_of_ref hRef1C0
  have hNear1CA0 := h4hb_near0_of_ref R1_A.finite
  have hNear2C0_0 := h4hb_near0_of_ref hRef2C0
  have hMv2A_x2 := hCl2_A.2 x2 hSky2_A hClk2_A hCov2A_allx2
  have hMv2O_x2 := hCl2_O.2 x2 hSky2_O hClk2_O (h4hb_cover_lift hO2 hRef2A hNear2A hCov2A_allx2)
  have hNear2C0_x2 : h4IsOpRefinementNear O2 R2_A.object r2C x2 :=
    h4hb_near_trans hO2 hO2A hRef2A R2_A.finite hNear2A hMv2A_x2.2.1
  have hToB1 : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z u, AtlasInChart R1_A.object.OY (R1_A.object.Q x a b z) u →
      AtlasInChart O1_B.OY (O1_B.Q x a b z) (p1B u) :=
    h4hb_toB_of_kB hO1 hO1B R1_A.independent hNear1B hNear1C0 hf1B_c.2.2.2.2.2.2.1 h1B_equiv
      (fun u => by rw [R1_A.chart]; exact ⟨(hCov1.2 u).2.2.2.2.2.1, (hCov1.2 u).2.2.2.2.2.2.1⟩)
  have hToB2_0 : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z v, AtlasInChart R2_A.object.OY (R2_A.object.Q x a b z) v →
      AtlasInChart O2_B.OY (O2_B.Q x a b z) (p2B v) :=
    h4hb_toB_of_kB hO2 hO2B R2_A.independent hNear2B_0 hNear2C0_0 ht2B_c.2.2.2.2.2.1 h2B_equiv
      (fun v => by rw [R2_A.chart]; exact ⟨(hU2 v).2.2.2.2.1, (hU2 v).2.2.2.2.2.1⟩)
  have hToB2_x2 : ∀ᶠ x in 𝓝 x2, ∀ a b z v, AtlasInChart R2_A.object.OY (R2_A.object.Q x a b z) v →
      AtlasInChart O2_B.OY (O2_B.Q x a b z) (p2B v) :=
    h4hb_toB_of_kB hO2 hO2B R2_A.independent hNear2B hNear2C0_x2 ht2B_c.2.2.2.2.2.1 h2B_equiv
      (fun v => by rw [R2_A.chart]; exact ⟨(hU2 v).2.2.2.2.1, (hU2 v).2.2.2.2.2.1⟩)
  have hUOpPh1 : ∀ a, R1_A.object.UOp a ⊆ O1.OOp (r1C a) (r1B (p1B a)) ∧
      Set.MapsTo (f1ContactSymplect (O1.phiY (r1C a) (r1B (p1B a))) (O1.cY (r1C a) (r1B (p1B a))))
        (R1_A.object.UOp a) (O1_B.UOp (p1B a)) := fun a => by
    have hSub : R1_A.object.UOp a ⊆ {q ∈ f1ConicSector | f1PhaseToContact q ∈ U1 a} := fun q hq => by
      rw [R1_A.phase a] at hq; exact ⟨(h4hb_uop hO1A (p1A a)).1 hq.1, hq.2⟩
    exact ⟨hSub.trans (hCov1.2 a).2.2.2.2.2.2.2.1, (hCov1.2 a).2.2.2.2.2.2.2.2.1.mono_left hSub⟩
  have hUOpPh2 : ∀ b, R2_A.object.UOp b ⊆ O2.OOp (r2C b) (r2B (p2B b)) ∧
      Set.MapsTo (f1ContactSymplect (O2.phiY (r2C b) (r2B (p2B b))) (O2.cY (r2C b) (r2B (p2B b))))
        (R2_A.object.UOp b) (O2_B.UOp (p2B b)) := fun b => by
    have hSub : R2_A.object.UOp b ⊆ {q ∈ f1ConicSector | f1PhaseToContact q ∈ U2 b} := fun q hq => by
      rw [R2_A.phase b] at hq; exact ⟨(h4hb_uop hO2A (p2A b)).1 hq.1, hq.2⟩
    exact ⟨hSub.trans (hU2 b).2.2.2.2.2.2.1, (hU2 b).2.2.2.2.2.2.2.1.mono_left hSub⟩
  -- Step C: Shrink phase domains to O1_C, O2_C
  rcases h4hb_shrink_phase_1 hCoverAnc hO1 hO1B R1_A.independent hRef1C0 R1_A.finite hSky1C0
    hNear1B hNear1C0 hNear1CA0 hToB1 (fun a => (hUOpPh1 a).1) with ⟨O1_C, hS1⟩
  rcases h4hb_shrink_phase_2 hCoverAnc hO2 hO2B R2_A.independent hRef2C0 R2_A.finite
    hSky2_O0 hSky2_B0 hSky2C0_0 hNear2B_0 hNear2C0_0 hSky2_O hSky2_B hMv2A_x2.1
    hNear2B hNear2C0_x2 hMv2A_x2.2.1 hToB2_0 hToB2_x2 (fun b => (hUOpPh2 b).1) with ⟨O2_C, hS2⟩
  let h_from1C := R1_O.fromHom
  let h_to2C := R2_O.toHom
  have hf1C_c : IsCalibratedAffineComparison (opToCalibratedAffine O1_C) C1 h_from1C := by
    rw [hS1.1]; exact hTr1.1
  have ht2C_c : IsCalibratedAffineComparison C2 (opToCalibratedAffine O2_C) h_to2C := by
    rw [hS2.1]; exact hTr2.2
  have hf1CA_c : IsCalibratedAffineComparison (opToCalibratedAffine O1_C) (opToCalibratedAffine O1_A) R1_A.fromHom := by
    rw [hS1.1]; exact R1_A.backward
  have ht2AC_c : IsCalibratedAffineComparison (opToCalibratedAffine O2_A) (opToCalibratedAffine O2_C) R2_A.toHom := by
    rw [hS2.1]; exact R2_A.forward
  have hUY1C_eq : O1_C.UY = U1 := hS1.2.1.trans R1_A.chart
  have hUY2C_eq : O2_C.UY = U2 := hS2.2.1.trans R2_A.chart
  have hO1C_sub : ∀ a, O1_C.UY a ⊆ O1.OY (r1C a) (r1B (p1B a)) ∧
      Set.MapsTo (O1.phiY (r1C a) (r1B (p1B a))) (O1_C.UY a) (O1_B.UY (p1B a) ∩ c2.affHom.Vsrc (p1B a)) := fun a => by
    rw [hUY1C_eq]; exact ⟨(hCov1.2 a).2.2.2.1, (hCov1.2 a).2.2.2.2.1⟩
  have hO2C_sub : ∀ b, O2_C.UY b ⊆ O2.OY (r2C b) (r2B (p2B b)) ∧
      Set.MapsTo (O2.phiY (r2C b) (r2B (p2B b))) (O2_C.UY b) (O2_B.UY (p2B b)) := fun b => by
    rw [hUY2C_eq]; exact ⟨(hU2 b).2.2.1, (hU2 b).2.2.2.1⟩
  -- Non-vanishing hMod1NV and hMod2NV
  have hMod1NV : ∀ u, ∀ pt ∈ O1_C.modDom 0 u,
      ((O1_C.modPatch u).1 ≠ (O1_B.modPatch (p1B u)).1 → pt.1.1 ≠ 0) ∧
      ((O1_C.modPatch u).2 ≠ (O1_B.modPatch (p1B u)).2 → pt.1.2 ≠ 0) := fun u pt hpt => by
    have hM1C := (hS1.2.2.2.2.2.2.2.2.1.choose_spec.2.2.2 0 (mem_of_mem_nhds hS1.2.2.2.2.2.2.2.2.1.choose_spec.1)).2.2
    have hInC := ((hM1C.2.1 u pt.1 pt.2).mp hpt).2
    have hSC := ((hS1.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds.1 _ _ _).2 u hInC).1
    have hInA : AtlasInChart O1_A.OY (O1_A.Q 0 (O1_A.modPatch (p1A u)).1 (O1_A.modPatch (p1A u)).2 pt.1) (p1A u) := by
      rw [← (hS1.2.2.2.2.2.2.2.1.1 u).1]; exact (h4hb_same_symm (h4hb_at hO1A) hSC).1
    have hEqA : atlasCoord O1_A.phiY (O1_A.Q 0 (O1_C.modPatch u).1 (O1_C.modPatch u).2 pt.1) (p1A u) =
        atlasCoord O1_C.phiY (O1_C.Q 0 (O1_C.modPatch u).1 (O1_C.modPatch u).2 pt.1) u :=
      (h4hb_same_symm (h4hb_at hO1A) hSC).2
    have hMemU : atlasCoord O1_A.phiY (O1_A.Q 0 (O1_A.modPatch (p1A u)).1 (O1_A.modPatch (p1A u)).2 pt.1) (p1A u) ∈ U1 u := by
      rw [← hUY1C_eq, ← (hS1.2.2.2.2.2.2.2.1.1 u).1, hEqA]
      exact (h4hb_in_mem (h4hb_at hS1.2.2.2.2.2.1) hInC).2
    rw [(hS1.2.2.2.2.2.2.2.1.1 u).1]
    exact (hCov1.2 u).2.2.2.2.2.2.2.2.2 pt.1 hInA hMemU
  have hMod2NV : ∀ v, ∀ pt ∈ O2_C.modDom x2 v,
      ((O2_C.modPatch v).1 ≠ (O2_B.modPatch (p2B v)).1 → pt.1.1 ≠ 0) ∧
      ((O2_C.modPatch v).2 ≠ (O2_B.modPatch (p2B v)).2 → pt.1.2 ≠ 0) := fun v pt hpt => by
    have hM2C := (hS2.2.2.2.2.2.2.2.2.1.choose_spec.2.2.2 x2 (mem_of_mem_nhds hS2.2.2.2.2.2.2.2.2.1.choose_spec.1)).2.2
    have hInC := ((hM2C.2.1 v pt.1 pt.2).mp hpt).2
    have hSC := ((hS2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds.1 _ _ _).2 v hInC).1
    have hInA : AtlasInChart O2_A.OY (O2_A.Q x2 (O2_A.modPatch (p2A v)).1 (O2_A.modPatch (p2A v)).2 pt.1) (p2A v) := by
      rw [← (hS2.2.2.2.2.2.2.2.1.1 v).1]; exact (h4hb_same_symm (h4hb_at hO2A) hSC).1
    have hEqA : atlasCoord O2_A.phiY (O2_A.Q x2 (O2_C.modPatch v).1 (O2_C.modPatch v).2 pt.1) (p2A v) =
        atlasCoord O2_C.phiY (O2_C.Q x2 (O2_C.modPatch v).1 (O2_C.modPatch v).2 pt.1) v :=
      (h4hb_same_symm (h4hb_at hO2A) hSC).2
    have hMemU : atlasCoord O2_A.phiY (O2_A.Q x2 (O2_A.modPatch (p2A v)).1 (O2_A.modPatch (p2A v)).2 pt.1) (p2A v) ∈ U2 v := by
      rw [← hUY2C_eq, ← (hS2.2.2.2.2.2.2.2.1.1 v).1, hEqA]
      exact (h4hb_in_mem (h4hb_at hS2.2.2.2.2.2.1) hInC).2
    rw [(hS2.2.2.2.2.2.2.2.1.1 v).1]
    exact (hU2 v).2.2.2.2.2.2.2.2 pt.1 hInA hMemU
  -- Step D: Restrict c1 to c1_C on (O1_C, O2_C)
  rcases h4hb_call_ref_restrict hRefRestr hCoverAnc hc1_0 oldS oldT CsA CtA A1 A2 oldAS oldAT
    hO1 hO2 hO1A hO2A hS1.2.2.2.2.2.1 hS2.2.2.2.2.2.1
    hRef1A hRef2A hS1.2.2.2.2.2.2.2.1 hS2.2.2.2.2.2.2.2.1
    hSky1_O hSky2_O hSky1_A hSky2_A hS1.2.2.2.2.2.2.2.2.1 hS2.2.2.2.2.2.2.2.2.1
    hS1.2.2.2.2.2.2.2.2.2.2.1 hS2.2.2.2.2.2.2.2.2.2.2.1
    R1_A.fromBase (R1_A.fromSrc.trans hUY1C_eq.symm) R1_A.fromMap hf1CA_c
    R2_A.toBase (R2_A.toTgt.trans hUY2C_eq.symm) R2_A.toInv ht2AC_c hMv2A_x2.2.2.2.1
    (fun a => hUY1C_eq.symm ▸ (hCov1.2 a).2.2.1) hAncCsA hAncCtA hFlatA1 hFlatA2
    hAsrcKeep hAtgtKeep hSameAS hSameAT hc1 with
    ⟨c1_C, γC, δC, fγC, fδC, Cs_C, Ct_C, old1C, old2C, h1C0, hR1⟩
  let _ := fγC; let _ := fδC
  -- Step D2: Transfer c1_C germ equivalence to h_from1C ∘ h1_O ∘ h_to2C
  have ht2AC_src : ∀ v z, z ∈ O2_C.UY v → z ∈ R2_A.toHom.Vsrc (p2A v) := fun v z hz => by
    rw [R2_A.toSrc]; have hzA := (hS2.2.2.2.2.2.2.2.1.1 v).2.1 hz
    exact ⟨hzA, v, ((h4hb_at hO2A).2.2.1 (p2A v)).1.symm ▸ hzA,
      by rw [((h4hb_at hO2A).2.2.1 (p2A v)).2 z hzA, ← hUY2C_eq]; exact hz⟩
  have hGerm1_bridge := h4hb_c1C_germ_eq hAffGerm hCoverAnc hO1 hO2 hO1A hO2A hS1.2.2.2.2.2.1 hS2.2.2.2.2.2.1
    hRef1A hRef2A hS1.2.2.2.2.2.2.1 hS2.2.2.2.2.2.2.1 hS1.2.2.2.2.2.2.2.1 hS2.2.2.2.2.2.2.2.1
    hSky2_O hSky2_A hS2.2.2.2.2.2.2.2.2.1 hNear2A hS2.2.2.2.2.2.2.2.2.2.1 hS2.2.2.2.2.2.2.2.2.2.2.1
    hf1A_b hf1A_v hf1A_f hf1A_c ht2A_b ht2A_v ht2A_f ht2A_c ht2A_cov
    R1_O.fromBase (R1_O.fromSrc.trans hUY1C_eq.symm) R1_O.fromMap hf1C_c
    R2_O.toBase (R2_O.toTgt.trans hUY2C_eq.symm) R2_O.toInv ht2C_c hMv2O_x2.2.2.2.1
    R1_A.fromBase (R1_A.fromSrc.trans hUY1C_eq.symm) R1_A.fromMap hf1CA_c
    R2_A.toBase (R2_A.toTgt.trans hUY2C_eq.symm) R2_A.toInv ht2AC_c ht2AC_src
    (fun u => hUY1C_eq.symm ▸ (hCov1.2 u).2.2.1) hArr1O hc1.1 hGerm1A.1
  have hMid1_resp := h4hb_compAff_respects (h4hb_cal hO1A) hf1CA_c.2.2.2.2.2.1.1 hc1.1.2.2.2.2.2.2.1.1
  have hComp1A_resp := h4hb_compAff_respects (h4hb_cal hO2A) hMid1_resp ht2AC_c.2.2.2.2.2.1.1
  have hComp1O_uNe := h4hb_compAff_unit_ne
    (h4hb_compAff_unit_ne (fun i y j a b => (hf1C_c.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1)
      (fun i y j a b => (hArr1O.2.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1))
    (fun i y j a b => (ht2C_c.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1)
  have hGerm1C_O : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
      (c1_C.affHom, c1_C.spin)
      (h4CompAffHom C2 (h4CompAffHom C1 h_from1C h1_O) h_to2C, c1.spin) :=
    ⟨hAffGerm.2.1.2.2 (h4hb_cal hS1.2.2.2.2.2.1) (h4hb_cal hS2.2.2.2.2.2.1) hComp1A_resp hComp1O_uNe
      hR1.2.2.2.2.2.1.1 hGerm1_bridge, hR1.2.1⟩
  -- Step E: Build c2_C and verify IsRootedOpPhysicalComparisonV1
  have hSameCsC : h4SameOriginalRootSliceV1 CsA Cs_C (oldAS ∘ old1C) :=
    hCoverAnc.2.2.2.2.2.2.1 hS1.2.2.2.2.2.2.2.1 hS1.2.2.2.2.2.2.2.2.2.2.1
      hR1.2.2.2.2.2.2.2.2.1 hSameAS hR1.2.2.2.2.2.2.1
  have hFlatCsC : Cs_C.flat 0 ((false, false), false) f1CalibratedConePt = O1_C.coneFrame 0 := by
    rw [hR1.2.2.2.2.2.2.2.2.2.1 0, hFlatA1 0, hAncCsA.2.2.2.1 0, oldS.reference,
        (h4hb_ref_cone hS1.2.2.2.2.2.2.1).2]
  have hFlatCtC : Ct_C.flat x2 ((false, false), false) f1CalibratedConePt = O2_C.coneFrame x2 := by
    rw [hR1.2.2.2.2.2.2.2.2.2.2.2.2.1 x2, hFlatA2 x2, hAncCtA.2.2.2.1 0, oldT.reference,
        (h4hb_ref_cone hS2.2.2.2.2.2.2.1).2]
  rcases h4hb_build_c2C_rooted hCoverAnc hConjAff hOpConj hModConj hGluing hConjSlit hc2_0 rfl rfl
    oldS oldT CsA CtA CsB CtB B1 B2 Cs_C Ct_C (oldAS ∘ old1C) (oldAT ∘ old2C) oldBS oldBT
    hO1 hO2 hO1B hO2B hS1.2.2.2.2.2.1 hS2.2.2.2.2.2.1
    hRef1B hRef2B hS1.2.2.2.2.2.2.1 hS2.2.2.2.2.2.2.1
    hSky1_O hSky2_O hSky1_B hSky2_B hS1.2.2.2.2.2.2.2.2.1 hS2.2.2.2.2.2.2.2.2.1
    hNear1B hNear2B hS1.2.2.2.2.2.2.2.2.2.1 hS2.2.2.2.2.2.2.2.2.2.1 hClk2_O
    hf1B_b hf1B_v hf1B_f hf1B_c ht2B_b ht2B_v ht2B_f ht2B_c ht2B_cov
    R1_O.fromBase (R1_O.fromSrc.trans hUY1C_eq.symm) R1_O.fromMap hf1C_c
    R2_O.toBase (R2_O.toTgt.trans hUY2C_eq.symm) R2_O.toInv ht2C_c hMv2O_x2.2.2.2.1
    hArr2O hGerm2B hc2 hO1C_sub hO2C_sub
    (by rw [hS1.2.2.1, hS1.2.2.2.1]; exact hToB1) (by rw [hS2.2.2.1, hS2.2.2.2.1]; exact hToB2_x2)
    (fun a => by rw [hS1.2.2.2.2.1]; exact hUOpPh1 a) (fun b => by rw [hS2.2.2.2.2.1]; exact hUOpPh2 b)
    hS1.2.2.2.2.2.2.2.2.2.2.2.1 hS1.2.2.2.2.2.2.2.2.2.2.2.2
    hS2.2.2.2.2.2.2.2.2.2.2.2.1 hS2.2.2.2.2.2.2.2.2.2.2.2.2
    hMod1NV hMod2NV
    hAncCsA hAncCtA hAncCsB hAncCtB hSameCsC hR1.2.2.2.2.2.2.2.1
    (fun a => (hIdxAS (old1C a)).trans (congrArg r1A (hR1.2.2.2.2.2.2.2.2.1 a)))
    (fun b => (hIdxAT (old2C b)).trans (congrArg r2A (hR1.2.2.2.2.2.2.2.2.2.2.1 b)))
    hFlatCsC hFlatCtC hSameBS hSameBT hIdxBS hIdxBT with ⟨c2_C, h2C0, hR2⟩
  -- Step F: Conclude OpPhysicalHomEquivV2 O1_C O2_C c1_C c2_C via T_h_4c2c_rooted_faithfulness_v1
  have hGerm12_C := h4hb_comp12_germ_eq hAffGerm hO1 hO2 hS1.2.2.2.2.2.1 hS2.2.2.2.2.2.1
    hS1.2.2.2.2.2.2.1
    R1_O.fromBase (R1_O.fromSrc.trans hUY1C_eq.symm) R1_O.fromMap hf1C_c
    R2_O.toBase ht2C_c hMv2O_x2.2.2.2.1 hArr1O hArr2O hGerm12.1
  have hComp1O_resp := h4hb_compAff_respects (h4hb_cal hO2)
    (h4hb_compAff_respects (h4hb_cal hO1) hf1C_c.2.2.2.2.2.1.1 hArr1O.2.2.2.2.2.2.1.1) ht2C_c.2.2.2.2.2.1.1
  have hComp2O_resp := h4hb_compAff_respects (h4hb_cal hO2)
    (h4hb_compAff_respects (h4hb_cal hO1) hf1C_c.2.2.2.2.2.1.1 hArr2O.2.2.2.2.2.2.1.1) ht2C_c.2.2.2.2.2.1.1
  have hComp2O_uNe := h4hb_compAff_unit_ne
    (h4hb_compAff_unit_ne (fun i y j a b => (hf1C_c.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1)
      (fun i y j a b => (hArr2O.2.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1))
    (fun i y j a b => (ht2C_c.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1)
  have hGerm_c1c2 : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
      (c1_C.affHom, c1_C.spin) (c2_C.affHom, c2_C.spin) :=
    ⟨hAffGerm.2.1.2.2 (h4hb_cal hS1.2.2.2.2.2.1) (h4hb_cal hS2.2.2.2.2.2.1) hComp2O_resp
        (fun i y j a b => (hR2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1)
        (hAffGerm.2.1.2.2 (h4hb_cal hS1.2.2.2.2.2.1) (h4hb_cal hS2.2.2.2.2.2.1)
          hComp1O_resp hComp2O_uNe hGerm1C_O.1 hGerm12_C)
        (hAffGerm.2.1.2.1 (h4hb_cal hS1.2.2.2.2.2.1) hComp2O_uNe hR2.2.2.2.2.2.1.1),
      by rw [hR1.2.1, hR2.1, hGerm12.2]⟩
  have hStdCtC : h4RootSliceStandardAtV1 Ct_C :=
    hCoverAnc.2.2.2.2.2.1 hO2 hSky2_O oldT CtA hAncCtA Ct_C (oldAT ∘ old2C) hR1.2.2.2.2.2.2.2.1
  have hEquiv := h4hb_call_rooted_faithfulness hFaith h1C0 h2C0 Cs_C Ct_C
    hS1.2.2.2.2.2.1 hS2.2.2.2.2.2.1 hS2.2.2.2.2.2.2.2.2.1 hStdCtC
    hR1.2.2.2.2.2.2.2.2.2.2.2.2.2 hR2.2.2.2.2.2.2 hGerm_c1c2
  exact ⟨m, n, O1_C, O2_C, p1A, p2A, p1B, p2B, h_from1C, h_to2C, c1_C, c2_C, γC, δC, fγC, fδC,
    Cs_C, Ct_C, old1C, old2C, h1C0, h2C0,
    hS1.2.2.2.2.2.1, hS2.2.2.2.2.2.1, hS1.2.2.2.2.2.2.1, hS2.2.2.2.2.2.2.1,
    hS1.2.2.2.2.2.2.2.1, hS2.2.2.2.2.2.2.2.1, hS1.2.2.2.2.2.2.2.2.1, hS2.2.2.2.2.2.2.2.2.1,
    hS1.2.2.2.2.2.2.2.2.2.1, hS2.2.2.2.2.2.2.2.2.2.1,
    fun a => ⟨(hO1C_sub a).1, fun y hy => ((hO1C_sub a).2 hy).1⟩, hO2C_sub,
    R1_O.fromBase, R1_O.fromSrc.trans hUY1C_eq.symm, R1_O.fromMap, hf1C_c,
    R2_O.toBase, R2_O.toTgt.trans hUY2C_eq.symm, R2_O.toInv, ht2C_c, hMv2O_x2.2.2.2.1,
    hR1.2.2.2.2.2.2.1, hR1.2.2.2.2.2.2.2.1, hR1.2.2.2.2.2.2.2.2.1,
    hR1.2.2.2.2.2.2.2.2.2.2.1, hR1.2.2.2.2.2.2.2.2.2.2.2.1,
    hR1.2.1, hR1.1, hR1.2.2.1, hR1.2.2.2.1, hR1.2.2.2.2.1, hGerm1C_O,
    hR2.1, hR2.2.1, hR2.2.2.1, hR2.2.2.2.1, hR2.2.2.2.2.1, hR2.2.2.2.2.2.1,
    hR1.2.2.2.2.2.2.2.2.2.2.2.2.2, hR2.2.2.2.2.2.2, hEquiv⟩

end ProjectiveTwistorEinsteinGerms.Cards

end