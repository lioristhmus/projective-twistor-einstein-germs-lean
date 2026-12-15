module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_refinement_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_aff_germ_cancellation_and_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_refinement_op_module_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_faithfulness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_refined_slit_root_slice_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_slice_designated_root_gluing_v1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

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

private lemma h4hb_ph {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
      (∀ i, AtlasInChart O.OY (O.Q 0 ab1 ab2 z) i →
        f1ContactToPhase (atlasCoord O.phiY (O.Q 0 ab1 ab2 z) i) t ∈ O.UOp i) ∧
      (∀ i j, AtlasInChart O.OY (O.Q 0 ab1 ab2 z) i → AtlasInChart O.OY (O.Q 0 ab1 ab2 z) j →
        f1ContactToPhase (atlasCoord O.phiY (O.Q 0 ab1 ab2 z) i) t ∈ O.OOp i j) ∧
      (∀ i j k, AtlasInChart O.OY (O.Q 0 ab1 ab2 z) i → AtlasInChart O.OY (O.Q 0 ab1 ab2 z) j →
        AtlasInChart O.OY (O.Q 0 ab1 ab2 z) k →
        f1ContactToPhase (atlasCoord O.phiY (O.Q 0 ab1 ab2 z) i) t ∈ O.O3Op i j k) ∧
      (∀ i j k l, AtlasInChart O.OY (O.Q 0 ab1 ab2 z) i → AtlasInChart O.OY (O.Q 0 ab1 ab2 z) j →
        AtlasInChart O.OY (O.Q 0 ab1 ab2 z) k → AtlasInChart O.OY (O.Q 0 ab1 ab2 z) l →
        f1ContactToPhase (atlasCoord O.phiY (O.Q 0 ab1 ab2 z) i) t ∈ O.O4Op i j k l) :=
  hO.2.2.2.2.2.2.2.2.1.choose_spec.2.2 0 (mem_of_mem_nhds hO.2.2.2.2.2.2.2.2.1.choose_spec.1)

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

private lemma h4hb_mod0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleAtV2 O 0 :=
  let ⟨_, hWn, _, hM, _⟩ := h4hb_mod hO; hM 0 (mem_of_mem_nhds hWn)

private lemma h4hb_ref_cone {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O R ref) :
    R.coneLocSys = O.coneLocSys ∧ R.coneFrame = O.coneFrame ∧
    (∀ a, R.modDom 0 a ⊆ O.modDom 0 (ref a)) ∧ (∀ a q, R.skyFrame 0 a q = O.skyFrame 0 (ref a) q) :=
  ⟨hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
   hRef.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds.1, hRef.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds.2.2.2⟩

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

private lemma h4hb_in_same {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {V : ι → Set P9Pt} {p q : ι × P9Pt} (h : AtlasSame O phi p q)
    (hp : AtlasIn O phi V p) : AtlasIn O phi V q :=
  let ⟨r, hpr, hr⟩ := hp; ⟨r, h4hb_same_trans hAt (h4hb_same_symm hAt h) hpr, hr⟩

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

private lemma h4hb_nbhd_inter {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {S : Set (ι × P9Pt)} {V1 V2 : ι → Set P9Pt}
    (hAt : IsHoloAtlas 5 U O phi) (h1 : IsAtlasNbhd U O phi V1 S) (h2 : IsAtlasNbhd U O phi V2 S) :
    IsAtlasNbhd U O phi (fun i => {y ∈ V1 i | ∃ j, y ∈ O i j ∧ phi i j y ∈ V2 j}) S := by
  refine ⟨fun i => ⟨isOpen_iff_mem_nhds.mpr fun y ⟨hy1, j, hyO, hphi⟩ =>
      Filter.mem_of_superset (((h1.1 i).1.inter ((hAt.2.2.2.1 i j).continuousOn.isOpen_inter_preimage
        (hAt.2.1 i j).1 (h2.1 j).1)).mem_nhds ⟨hy1, hyO, hphi⟩)
        fun _ ⟨hz1, hzO, hz2⟩ => ⟨hz1, j, hzO, hz2⟩, fun _ hy => (h1.1 i).2 hy.1⟩, fun p hp => ?_⟩
  rcases h1.2 p hp with ⟨q1, hpq1, hq1⟩; rcases h2.2 p hp with ⟨q2, hpq2, hq2⟩
  have hq12 := h4hb_same_trans hAt (h4hb_same_symm hAt hpq1) hpq2
  exact ⟨q1, hpq1, hq1, q2.1, hq12.1, by rw [hq12.2]; exact hq2⟩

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

private lemma h4hb_fin2_eta (v : H3ModQ) : (![v 0, v 1] : H3ModQ) = v := by
  ext a; fin_cases a <;> rfl

private lemma h4hb_pairC : Continuous (fun p : (ℂ × ℂ) × ℂ => (![p.1.1, p.1.2] : H3ModQ)) :=
  continuous_pi fun | 0 => continuous_fst.comp continuous_fst | 1 => continuous_snd.comp continuous_fst

private lemma h4hb_cone_open {V : Set H3ModQ} (hVo : IsOpen V) : IsOpen (h1SymbolCone V) :=
  (hVo.preimage h4hb_pairC).inter (isOpen_ne.preimage continuous_snd)

private lemma h4hb_modAn_mono {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {V : Set H3ModQ} {v : OpModSec}
    (hVo : IsOpen (h1SymbolCone V)) (hSub : h1SymbolCone V ⊆ W) (hv : opModIsAnalytic d W v) :
    opModIsAnalytic d (h1SymbolCone V) v := by
  have hSubH : opModToH3Set (h1SymbolCone V) ⊆ opModToH3Set W := fun qt hqt => hSub hqt
  have hCont : Continuous (fun qt : H3ModPt => ((qt.1 0, qt.1 1), qt.2)) :=
    ((continuous_apply 0).comp continuous_fst |>.prodMk ((continuous_apply 1).comp continuous_fst)).prodMk continuous_snd
  refine ⟨fun r hr pt hpt => hv.1 r hr pt (hSub hpt),
    hVo.preimage hCont,
    fun qt hqt c hc => ⟨hqt.1, mul_ne_zero hc hqt.2⟩,
    fun qt hqt => hqt.2,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hSubH, fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hSubH hqt) c hc⟩,
    fun K hK hKsub => hv.2.2.2.2.2 K hK (hKsub.trans hSubH)⟩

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

private lemma h4hb_zAn_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hSub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hSub hq), hVo, hVc,
   fun r => ⟨(hP.2.2.2.1 r).1.mono hSub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hSub hq) c hc⟩,
   fun K hK hKV => hP.2.2.2.2 K hK (hKV.trans hSub)⟩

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
      atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i := by
    ext k; fin_cases k <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ hpt2]
  have hcne : O.cY i j (atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i) ≠ 0 := by
    rw [← hp2c]; exact h4hb_c_ne (h4hb_at hO) (h4hb_lb hO) ((h4hb_oop hO i j).1 hpt.2.2.2.2.2.1)
  have hF : O.rootTrans i j x σ.1 σ.2 pt.1 =
      O.cY i j (atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i) * O.skyFrame x i pt.1 /
        O.skyFrame x j (p1p1Coord σ τ pt.1) :=
    eq_div_of_mul_eq hsf2 hEq.symm
  exact ⟨hF, by rw [hF]; exact div_ne_zero (mul_ne_zero hcne hsf1) hsf2⟩

private lemma h4hb_slitRead_eq_of_angular {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct)
    {q : H3ModQ} {Is It : F1ConeCoverIdx} {zs zt : F1QuadricPt}
    {ps pt : (ℂ × ℂ) × ℂ} (_hps : ps = h1RootOpMarkV1 Is zs) (_hpt : pt = h1RootOpMarkV1 It zt)
    (hps1 : ps.1 = (R.P.angle q 0, R.P.angle q 1)) (hpt1 : pt.1 = (q 0, q 1))
    {angS angT : ℂ}
    (hCF1 : O1.coneFrame 0 ≠ 0) (hSF1 : O1.skyFrame 0 R.P.i ps.1 ≠ 0)
    (hνs : h1ProjectiveFlatReadV1 (Cs.flat 0) Is zs ≠ 0)
    (hAng : angT = ((O2.coneFrame (h.base 0) / O1.coneFrame 0) * R.contactFactor q) * angS) :
    let νs := h1ProjectiveFlatReadV1 (Cs.flat 0) Is zs
    let νt := h1ProjectiveFlatReadV1 (Ct.flat (h.base 0)) It zt
    let source := angS * νs
    let target := angT * νt
    let ks := O1.skyFrame 0 R.P.i ps.1
    let kt := O2.skyFrame (h.base 0) R.P.j pt.1
    let y := atlasCoord O1.phiY (O1.Q 0 (O1.modPatch R.P.i).1 (O1.modPatch R.P.i).2 ps.1) R.P.i
    target * νs = ((O2.coneFrame (h.base 0) / O1.coneFrame 0) * R.contactFactor q) * source * νt ∧
    (source = (ks * O1.coneFrame 0) * νs →
      target = (h.unit R.P.i R.P.j y)⁻¹ * (kt * O2.coneFrame (h.base 0)) * νt) := by
  intro νs νt source target ks kt y
  have h1 : target * νs = ((O2.coneFrame (h.base 0) / O1.coneFrame 0) * R.contactFactor q) * source * νt := by
    dsimp only [target, source]; rw [hAng]; ring
  refine ⟨h1, fun hSrc => ?_⟩
  have hAngS : angS = ks * O1.coneFrame 0 := mul_right_cancel₀ hνs hSrc
  have hCF : R.contactFactor q = (h.unit R.P.i R.P.j y)⁻¹ * kt / ks := by
    simp only [H4RootedPhysicalSliceWindowV1.contactFactor, ks, kt, y, hps1, hpt1]
  dsimp only [target]
  rw [hAng, hAngS, hCF]
  have hCancel : ((O2.coneFrame (h.base 0) / O1.coneFrame 0) * ((h.unit R.P.i R.P.j y)⁻¹ * kt / ks)) *
      (ks * O1.coneFrame 0) = (h.unit R.P.i R.P.j y)⁻¹ * (kt * O2.coneFrame (h.base 0)) := by
    rw [show ((O2.coneFrame (h.base 0) / O1.coneFrame 0) * ((h.unit R.P.i R.P.j y)⁻¹ * kt / ks)) *
          (ks * O1.coneFrame 0) =
        (h.unit R.P.i R.P.j y)⁻¹ * (kt * O2.coneFrame (h.base 0)) *
          (ks / ks) * (O1.coneFrame 0 / O1.coneFrame 0) by ring,
      div_self hSF1, div_self hCF1]; ring
  rw [hCancel]

private lemma h4hb_mark_lift (q : ℂ × ℂ) {t : ℂ} (ht : t ≠ 0) :
    ∃ (I : F1ConeCoverIdx) (z : F1QuadricPt), z ∈ f1SkyConeSlitDom I ∧ h1RootOpMarkV1 I z = (q, t) := by
  let z := f1SkyConeChartInv (false, false) (q.1, q.2, t)
  have hzSet : z ∈ f1SkyConeSet := ⟨fun h0 => ht (by simpa [z, f1SkyConeChartInv] using congrArg Prod.fst h0),
    by simp [z, f1SkyConeChartInv]; ring⟩
  have hCoord : f1SkyConeChartCoord (false, false) z = (q.1, q.2, t) := by
    simp [z, f1SkyConeChartInv, f1SkyConeChartCoord, mul_div_cancel_right₀ _ ht]
  have hSlot : f1SkyConeSlot (false, false) z = t := rfl
  by_cases hs : t.im = 0 ∧ t.re ≤ 0
  · refine ⟨((false, false), true), z, ⟨hzSet, ?_⟩, ?_⟩
    · simp only [f1SlitPlane, ite_true, hSlot]; intro ⟨_, hle⟩
      exact ht (Complex.ext (le_antisymm hs.2 hle) hs.1)
    · simp [h1RootOpMarkV1, h1FrameConePointV1, hCoord]
  · refine ⟨((false, false), false), z, ⟨hzSet, ?_⟩, ?_⟩
    · simp only [f1SlitPlane, Bool.false_eq_true, ite_false, hSlot]; exact hs
    · simp [h1RootOpMarkV1, h1FrameConePointV1, hCoord]

private lemma h4hb_flatRead_ne {g : F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ}
    {flat : F1ConeCoverIdx → F1QuadricPt → ℂ}
    (hIso : f1IsConeLocalSystemIso g f1TrivialConeLocalSystem flat)
    {I : F1ConeCoverIdx} {z : F1QuadricPt} (hz : z ∈ f1SkyConeSlitDom I) :
    h1ProjectiveFlatReadV1 flat I z ≠ 0 := by
  have hCal : f1CalibratedConePt ∈ f1SkyConeSlitDom ((false, false), false) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro h0; have := congrArg Prod.fst h0; simp [f1CalibratedConePt] at this
    · simp [f1CalibratedConePt]
    · simp [f1SlitPlane, f1SkyConeSlot, f1CalibratedConePt]
  exact div_ne_zero (hIso.2.1 I z hz) (hIso.2.1 ((false, false), false) f1CalibratedConePt hCal)

private lemma h4hb_singleLine_ang {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {r : MPt → ι → H3ModQ → Prop} {x : MPt}
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) r)
    {a : α} (hx : x ∈ A.X a) {i : ι} (hi : A.index a = i)
    {p : (ℂ × ℂ) × ℂ} (hp : p ∈ h1SymbolCone (A.V a)) (v : H1RootGermV1 O x i p) :
    h1GermAngularReadV1 (h4SingleRootSliceLineV1 A hx hi) x (Set.mem_singleton x) p hp v =
      h1GermAngularReadV1 (A.line a) x hx p hp (hi.symm ▸ v) := by
  subst hi; rfl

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
  have hContC2P : Continuous (fun y : P9Pt => f1ContactToPhase y (1 : ℂ)) := by
    refine (continuous_pi fun i => ?_).prodMk (continuous_pi fun i => ?_)
    · fin_cases i
      · change Continuous (fun y : P9Pt => y 0); exact continuous_apply 0
      · change Continuous (fun y : P9Pt => y 1); exact continuous_apply 1
      · change Continuous (fun y : P9Pt => y 4); exact continuous_apply 4
    · fin_cases i
      · change Continuous (fun _ : P9Pt => (1 : ℂ)); exact continuous_const
      · change Continuous (fun y : P9Pt => (1 : ℂ) * y 2); exact continuous_const.mul (continuous_apply 2)
      · change Continuous (fun y : P9Pt => (1 : ℂ) * y 3); exact continuous_const.mul (continuous_apply 3)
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

private lemma h4hb_c2p_p2c {q : F1PhasePt} (hq0 : q.2 0 ≠ 0) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  rcases q with ⟨y, p⟩
  ext i <;> fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq0]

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


private lemma h4hb_quot_cast_mk {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    {i1 i2 : ι} {p : (ℂ × ℂ) × ℂ} (h : i1 = i2) (rep : H1RootGermRepV1 O x i1 p) :
    (h ▸ (Quot.mk H1RootGermRelV1 rep : H1RootGermV1 O x i1 p)) =
    (Quot.mk H1RootGermRelV1 (h ▸ rep) : H1RootGermV1 O x i2 p) := by
  subst h; rfl

private lemma h4hb_rep_cast_lift {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    {i1 i2 : ι} {p : (ℂ × ℂ) × ℂ} (h : i1 = i2)
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)}
    (hL : OpModDomLiftsInto O x i1 U W) (hp : p ∈ W) (v : H1SymbolSection W) :
    (h ▸ (⟨U, W, hL, hp, v⟩ : H1RootGermRepV1 O x i1 p)) =
    (⟨U, W, h ▸ hL, hp, v⟩ : H1RootGermRepV1 O x i2 p) := by
  subst h; rfl

private lemma h4hb_germ_eq_cast {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    {i1 i2 : ι} {p : (ℂ × ℂ) × ℂ} (h : i1 = i2)
    {U1 U2 : Set F1PhasePt} {W1 W2 : Set ((ℂ × ℂ) × ℂ)}
    (hL1 : OpModDomLiftsInto O x i1 U1 W1) (hL2 : OpModDomLiftsInto O x i1 U2 W2)
    (hp1 : p ∈ W1) (hp2 : p ∈ W2) (v1 : H1SymbolSection W1) (v2 : H1SymbolSection W2)
    (hEq : (Quot.mk H1RootGermRelV1 ⟨U1, W1, hL1, hp1, v1⟩ : H1RootGermV1 O x i1 p) =
      Quot.mk H1RootGermRelV1 ⟨U2, W2, hL2, hp2, v2⟩) :
    (Quot.mk H1RootGermRelV1 ⟨U1, W1, h ▸ hL1, hp1, v1⟩ : H1RootGermV1 O x i2 p) =
    Quot.mk H1RootGermRelV1 ⟨U2, W2, h ▸ hL2, hp2, v2⟩ := by
  subst h; exact hEq

private lemma h4hb_atlas_angular_cast {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {x : MPt} {r : MPt → ι → H3ModQ → Prop}
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) r)
    {a b : α} (ha : x ∈ A.X a) (hb : x ∈ A.X b)
    {i j : ι} (ei : A.index a = i) (ej : A.index b = j)
    {Ua Ub : Set F1PhasePt} {Wa Wb : Set ((ℂ × ℂ) × ℂ)}
    (hOv : OpModOvPair O x i j Wb Wa)
    (La : OpModDomLiftsInto O x i Ua Wa) (Lb : OpModDomLiftsInto O x j Ub Wb)
    (hWa : Wa ⊆ h1SymbolCone (A.V a)) (hWb : Wb ⊆ h1SymbolCone (A.V b))
    {pa pb : (ℂ × ℂ) × ℂ} (hp : p1p1Coord (O.modPatch i) (O.modPatch j) pa.1 = pb.1)
    (hpa : pa ∈ Wa) (hpb : pb ∈ Wb)
    (hpaV : pa ∈ h1SymbolCone (A.V a)) (hpbV : pb ∈ h1SymbolCone (A.V b))
    (v : H1SymbolSection Wb) (htau : opModIsAnalytic 0 Wa (O.tauMod x i j v.val)) :
    h1GermAngularReadV1 (A.line a) x ha pa hpaV
        (Quot.mk _ ⟨Ua, Wa, ei.symm ▸ La, hpa, ⟨O.tauMod x i j v.val, htau⟩⟩) =
      O.rootTrans i j x (O.modPatch i).1 (O.modPatch i).2 pa.1 *
      h1GermAngularReadV1 (A.line b) x hb pb hpbV
        (Quot.mk _ ⟨Ub, Wb, ej.symm ▸ Lb, hpb, v⟩) := by
  subst ei ej
  exact A.angular a b x ha hb Ua Ub Wa Wb hOv La Lb hWa hWb pa pb hp hpa hpb hpaV hpbV v htau

private lemma h4hb_p1p1H3_contAt {σ τ : P1P1Chart} {q : H3ModQ}
    (h1 : σ.1 ≠ τ.1 → q 0 ≠ 0) (h2 : σ.2 ≠ τ.2 → q 1 ≠ 0) :
    ContinuousAt (fun u : H3ModQ =>
      (![(p1p1Coord σ τ (u 0, u 1)).1, (p1p1Coord σ τ (u 0, u 1)).2] : H3ModQ)) q := by
  have hP : ContinuousAt (fun u : H3ModQ => (u 0, u 1)) q :=
    (continuous_apply 0).continuousAt.prodMk (continuous_apply 1).continuousAt
  have hC : ContinuousAt (fun u : H3ModQ => p1p1Coord σ τ (u 0, u 1)) q :=
    ContinuousAt.comp (g := p1p1Coord σ τ) (f := fun u : H3ModQ => (u 0, u 1))
      (h4hb_p1p1Coord_contAt h1 h2) hP
  exact ContinuousAt.comp (g := fun p : (ℂ × ℂ) × ℂ => (![p.1.1, p.1.2] : H3ModQ))
    (f := fun u : H3ModQ => (p1p1Coord σ τ (u 0, u 1), (1 : ℂ)))
    h4hb_pairC.continuousAt (hC.prodMk continuousAt_const)

/-! ### 2. Modular Sub-Lemmas for Finite-Refinement Restriction (`h4hb_restrict_rooted`) -/


private lemma h4hb_restrict_slit_window {Lam : ℂ} {ι κ α β α₁ β₁ γ δ : Type}
    [Fintype α] [Fintype β] [Fintype α₁] [Fintype β₁] [Fintype γ] [Fintype δ]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1' : IndependentOperatorTuple α} {O2' : IndependentOperatorTuple β}
    {ref1 : α → ι} {ref2 : β → κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {c : OpPhysicalComparison ι κ} {h' : CalibratedAffineHom α β}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O2) (fun _ => c.affHom.base 0) rt}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1' : IsIndependentOperatorObjectV2 Lam O1') (hO2' : IsIndependentOperatorObjectV2 Lam O2')
    (hRef1 : IsOpFiniteRefinementV2 O1 O1' ref1) (hRef2 : IsOpFiniteRefinementV2 O2 O2' ref2)
    (hSky1 : h4HasLocalSkyModuleDataV1 O1 0) (hSky2 : h4HasLocalSkyModuleDataV1 O2 (c.affHom.base 0))
    (hSky2' : h4HasLocalSkyModuleDataV1 O2' (c.affHom.base 0))
    (hNear1 : h4IsOpRefinementNear O1 O1' ref1 0) (hNear2 : h4IsOpRefinementNear O2 O2' ref2 (c.affHom.base 0))
    (hc : IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c Cs Ct)
    (hB' : h'.base = c.affHom.base)
    (hMapsProj : ∀ p q, AtlasMapsTo O1'.OY O1'.phiY O2'.OY O2'.phiY h'.Vsrc h'.f p q →
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c.affHom.Vsrc c.affHom.f (ref1 p.1, p.2) (ref2 q.1, q.2))
    (hU'eq : ∀ a b, h'.unit a b = c.affHom.unit (ref1 a) (ref2 b))
    (hModPairSub : ∀ a b Ws Wt, OpCompModPair O1' O2' h' a b Ws Wt →
      OpCompModPair O1 O2 c.affHom (ref1 a) (ref2 b) Ws Wt)
    (hLiftSub1 : ∀ a U W, OpModDomLiftsInto O1' 0 a U W → OpModDomLiftsInto O1 0 (ref1 a) U W)
    (hLiftSub2 : ∀ b U W, OpModDomLiftsInto O2' (c.affHom.base 0) b U W →
      OpModDomLiftsInto O2 (c.affHom.base 0) (ref2 b) U W)
    (hC4' : ∀ a b,
      (∀ Ws Wt, OpCompModPair O1' O2' h' a b Ws Wt →
        (∀ d m1 m2, opModIsAnalytic d Ws m1 → opModIsAnalytic d Ws m2 → opModEqOn Ws m1 m2 →
          opModEqOn Wt (c.FMod (ref1 a) (ref2 b) m1) (c.FMod (ref1 a) (ref2 b) m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d Ws m1 → opModIsAnalytic d Ws m2 →
          opModEqOn Wt (c.FMod (ref1 a) (ref2 b) (opModAdd m1 m2))
            (opModAdd (c.FMod (ref1 a) (ref2 b) m1) (c.FMod (ref1 a) (ref2 b) m2))) ∧
        (∀ d (c0 : ℂ) v, opModIsAnalytic d Ws v →
          opModEqOn Wt (c.FMod (ref1 a) (ref2 b) (opModSmul c0 v))
            (opModSmul c0 (c.FMod (ref1 a) (ref2 b) v))) ∧
        (∀ d v, opModIsAnalytic d Ws v → opModIsAnalytic d Wt (c.FMod (ref1 a) (ref2 b) v))))
    (Cs' : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O1') (fun _ => (0 : MPt))
      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a))
    (Ct' : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2') (fun _ => c.affHom.base 0)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom (c.affHom.base 0) b))
    (old1 : γ → α₁) (old2 : δ → β₁)
    (hIdx1 : ∀ a, Cs.index (old1 a) = ref1 (Cs'.index a))
    (hX1 : ∀ a, (0 : MPt) ∈ Cs.X (old1 a))
    (hV1 : ∀ a, Cs'.V a = Cs.V (old1 a) ∩ {q | ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 (Cs'.index a)})
    (hGerm1 : ∀ (a : γ) (s : MPt) (hs : s ∈ Cs'.X a) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone (Cs'.V a)),
      ∃ e : H1RootGermV1 O1' 0 (Cs'.index a) p ≃ H1RootGermV1 O1 0 (Cs.index (old1 a)) p,
        (∀ g, h1GermAngularReadV1 (Cs'.line a) s hs p hp g =
          h1GermAngularReadV1 (Cs.line (old1 a)) 0 (hX1 a) p
            ⟨by have h := hp.1; change h1ProjectiveAngleV1 p ∈ Cs'.V a at h; rw [hV1 a] at h; exact h.1, hp.2⟩
            (e g)) ∧
        (∀ rep : H1RootGermRepV1 O1' 0 (Cs'.index a) p,
          ∃ hL : OpModDomLiftsInto O1 0 (Cs.index (old1 a)) rep.U rep.W,
            e (Quot.mk _ rep) = Quot.mk _ ⟨rep.U, rep.W, hL, rep.at_point, rep.rep⟩))
    (hIdx2 : ∀ b, Ct.index (old2 b) = ref2 (Ct'.index b))
    (hX2 : ∀ b, c.affHom.base 0 ∈ Ct.X (old2 b))
    (hV2 : ∀ b, Ct'.V b = Ct.V (old2 b) ∩ {q | ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom (c.affHom.base 0) (Ct'.index b)})
    (hGerm2 : ∀ (b : δ) (s : MPt) (hs : s ∈ Ct'.X b) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone (Ct'.V b)),
      ∃ e : H1RootGermV1 O2' (c.affHom.base 0) (Ct'.index b) p ≃ H1RootGermV1 O2 (c.affHom.base 0) (Ct.index (old2 b)) p,
        (∀ g, h1GermAngularReadV1 (Ct'.line b) s hs p hp g =
          h1GermAngularReadV1 (Ct.line (old2 b)) (c.affHom.base 0) (hX2 b) p
            ⟨by have h := hp.1; change h1ProjectiveAngleV1 p ∈ Ct'.V b at h; rw [hV2 b] at h; exact h.1, hp.2⟩
            (e g)) ∧
        (∀ rep : H1RootGermRepV1 O2' (c.affHom.base 0) (Ct'.index b) p,
          ∃ hL : OpModDomLiftsInto O2 (c.affHom.base 0) (Ct.index (old2 b)) rep.U rep.W,
            e (Quot.mk _ rep) = Quot.mk _ ⟨rep.U, rep.W, hL, rep.at_point, rep.rep⟩))
    (R : H4RootedPhysicalSliceWindowV1 (h := h') (k := fun a b => c.kOp (ref1 a) (ref2 b)) Cs' (hB'.symm ▸ Ct'))
    (hMarkG1 : ∀ q ∈ R.window,
      ∃ (Vs Vt : Set H3ModQ) (Us Ut : Set F1PhasePt),
        IsOpen Vs ∧ IsOpen Vt ∧ R.P.angle q ∈ Vs ∧ q ∈ Vt ∧
        Vs ⊆ R.P.source ∩ Cs'.V R.s ∧ Vt ⊆ R.window ∧
        Set.MapsTo R.P.angle Vt Vs ∧ Set.MapsTo R.P.angleInv Vs Vt ∧
        OpModDomLiftsInto O1' 0 R.P.i Us (h1SymbolCone Vs) ∧
        OpModDomLiftsInto O2' (h'.base 0) R.P.j Ut (h1SymbolCone Vt)) :
    h4GluedSliceWindowSlitMarkComparisonV1 R (fun a b => c.FMod (ref1 a) (ref2 b)) := by
  rcases h' with ⟨hBase, hVsrc, hVtgt, hfMap, hfInvMap, hUnit, hShift⟩
  dsimp only at hB' hMapsProj hU'eq hModPairSub hC4' R hMarkG1 ⊢
  subst hB'
  let h' : CalibratedAffineHom α β := ⟨c.affHom.base, hVsrc, hVtgt, hfMap, hfInvMap, hUnit, hShift⟩
  let x2 : MPt := c.affHom.base 0
  let c' : OpPhysicalComparison α β :=
    { affHom := h', spin := c.spin,
      kOp := fun a b => c.kOp (ref1 a) (ref2 b),
      TOp := fun a1 a2 b1 b2 => c.TOp (ref1 a1) (ref1 a2) (ref2 b1) (ref2 b2),
      FMod := fun a b => c.FMod (ref1 a) (ref2 b) }
  have hAt1 := h4hb_at hO1; have hAt2 := h4hb_at hO2; have hAt1' := h4hb_at hO1'; have hAt2' := h4hb_at hO2'
  have hMod1 := h4hb_mod0 hO1; have hMod2 := hc.2.1; have hMod1' := h4hb_mod0 hO1'
  have hMod2' : OpIsLocallyStandardModuleAtV2 O2' x2 :=
    (hSky2'.choose_spec.2.2.2 x2 (mem_of_mem_nhds hSky2'.choose_spec.1)).2.2
  have hSky1At : IsSkyAt O1.OY O1.phiY O1.alphaY O1.cY O1.Q 0 :=
    (hSky1.choose_spec.2.2.2 0 (mem_of_mem_nhds hSky1.choose_spec.1)).1
  have hSky2At : IsSkyAt O2.OY O2.phiY O2.alphaY O2.cY O2.Q x2 :=
    (hSky2.choose_spec.2.2.2 x2 (mem_of_mem_nhds hSky2.choose_spec.1)).1
  rcases hc.2.2.2.2.2.2.2.2.2.2 with ⟨cover_c, hCov_c, hMark_c⟩
  refine ⟨hMarkG1, ?_⟩
  intro q hq Vs Vt hVso hVs hVto hVt hAngM hAngInvM Us Ut Ls Lt Is It zs zt hzs hzt ps pt hps1 hpt1 hs ht v
  let a1 := R.P.i; let b1 := R.P.j; let i1 := ref1 a1; let j1 := ref2 b1
  have hP1a := (hRef1.1 a1).1; have hP1b := (hRef2.1 b1).1
  have hPairR : OpCompModPair O1' O2' h' a1 b1 (h1SymbolCone Vs) (h1SymbolCone Vt) := by
    refine ⟨h4hb_cone_open hVso, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
      fun p hp => R.P.spec.2.2.2.1 ⟨(hVs hp.1).1, hp.2⟩,
      h4hb_cone_open hVto, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
      fun p hp => R.P.spec.2.2.2.2.1 ⟨R.in_parent (hVt hp.1), hp.2⟩,
      fun p hp => ⟨(R.P.angle ![p.1.1, p.1.2] 0, R.P.angle ![p.1.1, p.1.2] 1),
        ⟨by simpa [h4hb_fin2_eta] using hAngM hp.1, hp.2⟩,
        (R.P.spec.2.2.2.2.2.2.2.1 ![p.1.1, p.1.2] (R.in_parent (hVt hp.1))).2.2⟩⟩
  have hf : opModIsAnalytic 0 (h1SymbolCone Vt) (c'.FMod a1 b1 v.val) :=
    (hC4' a1 b1 _ _ hPairR).2.2.2 0 v.val v.property
  refine ⟨hf, ?_⟩
  -- Compute angular read transfer via coarse window Rc ∈ cover_c!
  have hCF1 : O1'.coneFrame 0 ≠ 0 := by
    rw [(h4hb_ref_cone hRef1).2.1]; exact hc.2.2.2.2.2.2.2.2.2.1.choose_spec.self_of_nhds.1
  have hSF1 : O1'.skyFrame 0 a1 ps.1 ≠ 0 := (hMod1'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a1 ps (Ls.2.2.2.2.2.1 hs)).2
  have hνs : h1ProjectiveFlatReadV1 (Cs'.flat 0) Is zs ≠ 0 :=
    h4hb_flatRead_ne (Cs'.flat_iso 0 ⟨R.s, R.source_base⟩) hzs
  refine h4hb_slitRead_eq_of_angular R rfl rfl hps1 hpt1 hCF1 hSF1 hνs ?_
  -- Step 1: Pass from Cs', Ct' to coarse Cs, Ct via hGerm1, hGerm2!
  let s1 := old1 R.s; let t1 := old2 R.t
  have hs1Idx : Cs.index s1 = i1 := by rw [hIdx1, R.source_index]
  have ht1Idx : Ct.index t1 = j1 := by rw [hIdx2, R.target_index]
  have hs' : ps ∈ h1SymbolCone (Cs'.V R.s) := ⟨(hVs hs.1).2, hs.2⟩
  have ht' : pt ∈ h1SymbolCone (Ct'.V R.t) := ⟨R.in_target (hVt ht.1), ht.2⟩
  have hRefS_e := hGerm1 R.s 0 R.source_base ps hs'
  rcases hRefS_e with ⟨e1, he1_ang, he1_fwd⟩
  have hRefT_e := hGerm2 R.t x2 R.target_base pt ht'
  rcases hRefT_e with ⟨e2, he2_ang, he2_fwd⟩
  have hAngS_c : h1GermAngularReadV1 (h4SingleRootSliceLineV1 Cs' R.source_base R.source_index) 0 (Set.mem_singleton _) ps hs'
      (Quot.mk _ ⟨Us, h1SymbolCone Vs, Ls, hs, v⟩) =
      h1GermAngularReadV1 (Cs.line s1) 0 (hX1 R.s) ps ⟨by have h := hs'.1; change h1ProjectiveAngleV1 ps ∈ Cs'.V R.s at h; rw [hV1 R.s] at h; exact h.1, hs'.2⟩
        (Quot.mk _ ⟨Us, h1SymbolCone Vs, hs1Idx.symm ▸ hLiftSub1 a1 Us _ Ls, hs, v⟩) := by
    rw [h4hb_singleLine_ang Cs' R.source_base R.source_index hs', he1_ang]
    rcases he1_fwd ⟨Us, h1SymbolCone Vs, R.source_index.symm ▸ Ls, hs, v⟩ with ⟨L1c, hL1c⟩
    rw [h4hb_quot_cast_mk R.source_index.symm ⟨Us, h1SymbolCone Vs, Ls, hs, v⟩,
      h4hb_rep_cast_lift R.source_index.symm Ls hs v, hL1c]
  have ht_c_mem : pt ∈ h1SymbolCone (Ct.V t1) :=
    ⟨by have h : h1ProjectiveAngleV1 pt ∈ Ct'.V R.t := ht'.1
        rw [hV2 R.t] at h; exact h.1, ht'.2⟩
  have hAngT_c : h1GermAngularReadV1 (h4SingleRootSliceLineV1 Ct' R.target_base R.target_index) (h'.base 0) (Set.mem_singleton _) pt ht'
      (Quot.mk _ ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨c'.FMod a1 b1 v.val, hf⟩⟩) =
      h1GermAngularReadV1 (Ct.line t1) x2 (hX2 R.t) pt ht_c_mem
        (Quot.mk _ ⟨Ut, h1SymbolCone Vt, ht1Idx.symm ▸ hLiftSub2 b1 Ut _ Lt, ht, ⟨c.FMod i1 j1 v.val, hf⟩⟩) := by
    rw [h4hb_singleLine_ang Ct' R.target_base R.target_index ht', he2_ang]
    rcases he2_fwd ⟨Ut, h1SymbolCone Vt, R.target_index.symm ▸ Lt, ht, ⟨c'.FMod a1 b1 v.val, hf⟩⟩ with ⟨L2c, hL2c⟩
    rw [h4hb_quot_cast_mk R.target_index.symm ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨c'.FMod a1 b1 v.val, hf⟩⟩,
      h4hb_rep_cast_lift R.target_index.symm Lt ht ⟨c'.FMod a1 b1 v.val, hf⟩, hL2c]
  rw [hAngS_c, hAngT_c]
  -- Step 2: Pick coarse window Rc ∈ cover_c covering pt.1!
  rcases hCov_c (O2.modPatch j1).1 (O2.modPatch j1).2 pt.1 with ⟨Rc, hRc, w2, hSameW2, hw2Win⟩
  let i2 := Rc.P.i; let j2 := Rc.P.j; let qc : H3ModQ := ![w2.1, w2.2]
  have hw2Eq : p1p1Coord (O2.modPatch j1) (O2.modPatch j2) pt.1 = w2 := (h4hb_p1p1Same_eq_coord hSameW2).2.2.symm
  have hSameW2_symm : P1P1Same (O2.modPatch j2).1 (O2.modPatch j2).2 w2 (O2.modPatch j1).1 (O2.modPatch j1).2 pt.1 :=
    ⟨hSameW2.1.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h1.symm, h2.symm⟩) (fun ⟨h1, h2, h3⟩ => Or.inr ⟨h1.symm, h3 ▸ inv_ne_zero h2, by rw [h3, inv_inv]⟩),
     hSameW2.2.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h1.symm, h2.symm⟩) (fun ⟨h1, h2, h3⟩ => Or.inr ⟨h1.symm, h3 ▸ inv_ne_zero h2, by rw [h3, inv_inv]⟩)⟩
  have hpt1Eq : p1p1Coord (O2.modPatch j2) (O2.modPatch j1) w2 = pt.1 := (h4hb_p1p1Same_eq_coord hSameW2_symm).2.2.symm
  let ps2 : ℂ × ℂ := (Rc.P.angle qc 0, Rc.P.angle qc 1)
  have hMp_R : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c.affHom.Vsrc c.affHom.f
      (O1.Q 0 (O1.modPatch i1).1 (O1.modPatch i1).2 ps.1) (O2.Q x2 (O2.modPatch j1).1 (O2.modPatch j1).2 pt.1) := by
    have hMp1 := (R.P.spec.2.2.2.2.2.2.2.1 q (R.in_parent hq)).2.2
    rw [hps1, hpt1, ← hP1a, ← hP1b]
    rcases (hRef1.2.2.2.2.1.self_of_nhds (O1'.modPatch a1).1 (O1'.modPatch a1).2 (R.P.angle q 0, R.P.angle q 1)).1 with ⟨a0, ha0, hSa0⟩
    rcases (hNear2.self_of_nhds.1 (O2'.modPatch b1).1 (O2'.modPatch b1).2 (q 0, q 1)).1 with ⟨b0, hb0, hSb0⟩
    exact h4hb_mapsTo_congr hAt1 hAt2 hSa0 hSb0
      (hMapsProj _ _ (h4hb_mapsTo_congr hAt1' hAt2' (h4hb_in_same_coord ha0) (h4hb_in_same_coord hb0) hMp1))
  have hMp_Rc : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c.affHom.Vsrc c.affHom.f
      (O1.Q 0 (O1.modPatch i2).1 (O1.modPatch i2).2 ps2) (O2.Q x2 (O2.modPatch j2).1 (O2.modPatch j2).2 w2) := by
    simpa [ps2, qc] using (Rc.P.spec.2.2.2.2.2.2.2.1 qc (Rc.in_parent hw2Win)).2.2
  have hSamePs : P1P1Same (O1.modPatch i1).1 (O1.modPatch i1).2 ps.1 (O1.modPatch i2).1 (O1.modPatch i2).2 ps2 := by
    have hInv1 := hc.1.2.2.2.2.2.2.2.2.1 _ _ hMp_R
    have hInv2 := hc.1.2.2.2.2.2.2.2.2.1 _ _ (h4hb_mapsTo_congr hAt1 hAt2
      (h4hb_same_refl hAt1 ((hAt1.2.1 _ _).2 hMp_Rc.choose_spec.1.1))
      (h4hb_same_symm hAt2 (hSky2At.1 _ _ pt.1 _ _ w2 hSameW2)) hMp_Rc)
    rcases hInv1 with ⟨p0, hp0s, hp0V, hp0f⟩
    exact hSky1At.2.1.1 _ _ ps.1 _ _ ps2 (h4hb_same_trans hAt1 (h4hb_same_symm hAt1 hp0f)
      (h4hb_mapsTo_eval hAt1 hc.1.2.2.2.2.2.2.2.1.1 hp0V
        (h4hb_mapsTo_congr hAt2 hAt1 hp0s (h4hb_same_refl hAt1 ((hAt1.2.1 _ _).2 (h4hb_same_symm hAt1 hInv2.choose_spec.2.2).1)) hInv2)))
  have hSamePs_symm : P1P1Same (O1.modPatch i2).1 (O1.modPatch i2).2 ps2 (O1.modPatch i1).1 (O1.modPatch i1).2 ps.1 :=
    ⟨hSamePs.1.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h1.symm, h2.symm⟩) (fun ⟨h1, h2, h3⟩ => Or.inr ⟨h1.symm, h3 ▸ inv_ne_zero h2, by rw [h3, inv_inv]⟩),
     hSamePs.2.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h1.symm, h2.symm⟩) (fun ⟨h1, h2, h3⟩ => Or.inr ⟨h1.symm, h3 ▸ inv_ne_zero h2, by rw [h3, inv_inv]⟩)⟩
  have hps2Eq : p1p1Coord (O1.modPatch i1) (O1.modPatch i2) ps.1 = ps2 := (h4hb_p1p1Same_eq_coord hSamePs).2.2.symm
  have hps1Eq : p1p1Coord (O1.modPatch i2) (O1.modPatch i1) ps2 = ps.1 := (h4hb_p1p1Same_eq_coord hSamePs_symm).2.2.symm
  rcases (hMark_c Rc hRc).1 qc hw2Win with
    ⟨Vs_c, Vt_c, Us_c, Ut_c, hVsco, hVtco, hRcAngIn, hqcIn, hVscSub, hVtcSub, hRcM, hRcMi, Ls_c, Lt_c⟩
  -- Build tiny shrunk open sets Vt_c0, Vs_c0, Vt0, Vs0 and phase tubes Us0, Ut0!
  have hIn1_ps : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch i1).1 (O1.modPatch i1).2 ps.1) i1 :=
    ((hMod1.2.1 i1 ps.1 ps.2).mp ((hLiftSub1 a1 Us _ Ls).2.2.2.2.2.1 hs)).2
  have hIn2_ps2 : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch i2).1 (O1.modPatch i2).2 ps2) i2 :=
    ((hMod1.2.1 i2 ps2 1).mp (Ls_c.2.2.2.2.2.1 ⟨by simpa [ps2, h4hb_fin2_eta] using hRcAngIn, one_ne_zero⟩)).2
  have hIn2_ps : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch i1).1 (O1.modPatch i1).2 ps.1) i2 :=
    (h4hb_same_trans hAt1 (hSky1At.1 _ _ ps.1 _ _ ps2 hSamePs) (h4hb_in_same_coord hIn2_ps2)).1
  have hIn1_ps2 : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch i2).1 (O1.modPatch i2).2 ps2) i1 :=
    (h4hb_same_trans hAt1 (h4hb_same_symm hAt1 (hSky1At.1 _ _ ps.1 _ _ ps2 hSamePs)) (h4hb_in_same_coord hIn1_ps)).1
  have hIn1_pt : AtlasInChart O2.OY (O2.Q x2 (O2.modPatch j1).1 (O2.modPatch j1).2 pt.1) j1 :=
    ((hMod2.2.1 j1 pt.1 pt.2).mp ((hLiftSub2 b1 Ut _ Lt).2.2.2.2.2.1 ht)).2
  have hIn2_w2 : AtlasInChart O2.OY (O2.Q x2 (O2.modPatch j2).1 (O2.modPatch j2).2 w2) j2 :=
    ((hMod2.2.1 j2 w2 1).mp (Lt_c.2.2.2.2.2.1 ⟨hqcIn, one_ne_zero⟩)).2
  have hIn2_pt : AtlasInChart O2.OY (O2.Q x2 (O2.modPatch j1).1 (O2.modPatch j1).2 pt.1) j2 :=
    (h4hb_same_trans hAt2 (hSky2At.1 _ _ pt.1 _ _ w2 hSameW2) (h4hb_in_same_coord hIn2_w2)).1
  have hIn1_w2 : AtlasInChart O2.OY (O2.Q x2 (O2.modPatch j2).1 (O2.modPatch j2).2 w2) j1 :=
    (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 (hSky2At.1 _ _ pt.1 _ _ w2 hSameW2)) (h4hb_in_same_coord hIn1_pt)).1
  have h12_s : ((O1.modPatch i1).1 ≠ (O1.modPatch i2).1 → ps.1.1 ≠ 0) ∧
      ((O1.modPatch i1).2 ≠ (O1.modPatch i2).2 → ps.1.2 ≠ 0) :=
    ⟨fun h => hSamePs.1.elim (fun ⟨he, _⟩ => (h he).elim) (fun ⟨_, hnz, _⟩ => hnz),
     fun h => hSamePs.2.elim (fun ⟨he, _⟩ => (h he).elim) (fun ⟨_, hnz, _⟩ => hnz)⟩
  have h21_s : ((O1.modPatch i2).1 ≠ (O1.modPatch i1).1 → ps2.1 ≠ 0) ∧
      ((O1.modPatch i2).2 ≠ (O1.modPatch i1).2 → ps2.2 ≠ 0) :=
    ⟨fun h => hSamePs_symm.1.elim (fun ⟨he, _⟩ => (h he).elim) (fun ⟨_, hnz, _⟩ => hnz),
     fun h => hSamePs_symm.2.elim (fun ⟨he, _⟩ => (h he).elim) (fun ⟨_, hnz, _⟩ => hnz)⟩
  have h12_t : ((O2.modPatch j1).1 ≠ (O2.modPatch j2).1 → pt.1.1 ≠ 0) ∧
      ((O2.modPatch j1).2 ≠ (O2.modPatch j2).2 → pt.1.2 ≠ 0) :=
    ⟨fun h => hSameW2.1.elim (fun ⟨he, _⟩ => (h he).elim) (fun ⟨_, hnz, _⟩ => hnz),
     fun h => hSameW2.2.elim (fun ⟨he, _⟩ => (h he).elim) (fun ⟨_, hnz, _⟩ => hnz)⟩
  have h21_t : ((O2.modPatch j2).1 ≠ (O2.modPatch j1).1 → w2.1 ≠ 0) ∧
      ((O2.modPatch j2).2 ≠ (O2.modPatch j1).2 → w2.2 ≠ 0) :=
    ⟨fun h => hSameW2_symm.1.elim (fun ⟨he, _⟩ => (h he).elim) (fun ⟨_, hnz, _⟩ => hnz),
     fun h => hSameW2_symm.2.elim (fun ⟨he, _⟩ => (h he).elim) (fun ⟨_, hnz, _⟩ => hnz)⟩
  -- Phase tubes Us0 ⊆ Us ∩ O1.O3Op i1 i2 i1 and Ut0 ⊆ Ut ∩ opCompDov O1 O2 c.affHom i1 i2 j1 j2:
  let y10 := atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i1).1 (O1.modPatch i1).2 ps.1) i1
  let y20 := atlasCoord O2.phiY (O2.Q x2 (O2.modPatch j1).1 (O2.modPatch j1).2 pt.1) j1
  have hy10_us : f1ContactToPhase y10 1 ∈ Us ∩ O1.O3Op i1 i2 i1 := by
    have h1 := ((hLiftSub1 a1 Us _ Ls).2.2.2.2.2.2 (ps.1, 1) ⟨hs.1, one_ne_zero⟩).2
    have h2 := (h4hb_ph hO1 _ _ ps.1 1 one_ne_zero).2.2.1 i1 i2 i1 hIn1_ps hIn2_ps hIn1_ps
    exact ⟨h1, h2⟩
  rcases h4hb_utube_sub (Ls.1.inter (hO1.1.2.2.1 i1 i2 i1).1)
    (fun z ⟨hz1, hz2⟩ c0 hc0 => ⟨Ls.2.1 z hz1 c0 hc0, (hO1.1.2.2.1 i1 i2 i1).2.1 z hz2 c0 hc0⟩) hy10_us with
    ⟨Vy1, hVy1o, hy10Vy1, hUs0o, hUs0c, hUs0Sub⟩
  have hy20_ut : f1ContactToPhase y20 1 ∈ Ut ∩ opCompDov O1 O2 c.affHom i1 i2 j1 j2 := by
    have h1 := ((hLiftSub2 b1 Ut _ Lt).2.2.2.2.2.2 (pt.1, 1) ⟨ht.1, one_ne_zero⟩).2
    have hO2_12 : f1ContactToPhase y20 1 ∈ O2.OOp j1 j2 :=
      ((hSky2.choose_spec.2.2.2 x2 (mem_of_mem_nhds hSky2.choose_spec.1)).2.1 _ _ pt.1 1 one_ne_zero).2.1 j1 j2 hIn1_pt hIn2_pt
    have hS2_12 : O2.phiY j1 j2 y20 = atlasCoord O2.phiY (O2.Q x2 (O2.modPatch j2).1 (O2.modPatch j2).2 w2) j2 :=
      (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 (h4hb_in_same_coord hIn1_pt))
        (h4hb_same_trans hAt2 (hSky2At.1 _ _ pt.1 _ _ w2 hSameW2) (h4hb_in_same_coord hIn2_w2))).2
    have hV1 : y20 ∈ c.affHom.Vtgt j1 := (hc.2.2.2.1 _ _ pt.1 j1 hIn1_pt).1
    have hV2 : O2.phiY j1 j2 y20 ∈ c.affHom.Vtgt j2 := by rw [hS2_12]; exact (hc.2.2.2.1 _ _ w2 j2 hIn2_w2).1
    have hInv1 := h4hb_mapsTo_eval hAt1 hc.1.2.2.2.2.2.2.2.1.1 hV1
      (h4hb_mapsTo_congr hAt2 hAt1 (h4hb_in_same_coord hIn1_pt) (h4hb_in_same_coord hIn1_ps)
        (hc.1.2.2.2.2.2.2.2.2.1 _ _ hMp_R))
    have hInv2 := h4hb_mapsTo_eval hAt1 hc.1.2.2.2.2.2.2.2.1.1 (by rwa [hS2_12] at hV2)
      (h4hb_mapsTo_congr hAt2 hAt1 (h4hb_in_same_coord hIn2_w2) (h4hb_in_same_coord hIn2_ps2)
        (hc.1.2.2.2.2.2.2.2.2.1 _ _ hMp_Rc))
    have hF1 := h4hb_mapsTo_eval hAt2 hc.1.2.2.2.2.2.2.1.1 (hc.2.2.1 _ _ ps.1 i1 hIn1_ps)
      (h4hb_mapsTo_congr hAt1 hAt2 (h4hb_in_same_coord hIn1_ps) (h4hb_in_same_coord hIn1_pt) hMp_R)
    have hF2 := h4hb_mapsTo_eval hAt2 hc.1.2.2.2.2.2.2.1.1 (hc.2.2.1 _ _ ps2 i2 hIn2_ps2)
      (h4hb_mapsTo_congr hAt1 hAt2 (h4hb_in_same_coord hIn2_ps2) (h4hb_in_same_coord hIn2_w2) hMp_Rc)
    have hu1ne : c.affHom.unit i1 j1 y10 ≠ 0 := (hc.1.2.2.2.2.2.2.2.2.2.2.2.1 i1 y10 j1 (hc.2.2.1 _ _ ps.1 i1 hIn1_ps) hF1.1).1
    have hu2ne : c.affHom.unit i2 j2 (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i2).1 (O1.modPatch i2).2 ps2) i2) ≠ 0 :=
      (hc.1.2.2.2.2.2.2.2.2.2.2.2.1 i2 _ j2 (hc.2.2.1 _ _ ps2 i2 hIn2_ps2) hF2.1).1
    have hPh1 : opCompPhaseMap O1 c.affHom i1 j1 (f1ContactToPhase y20 1) ∈ O1.OOp i1 i2 := by
      rw [opCompPhaseMap, h4hb_recovers y20 one_ne_zero]
      have hInv1_eq : atlasCoord O1.phiY (c.affHom.fInv (j1, y20)) i1 = y10 := hInv1.2
      have h10 : (f1ContactToPhase y20 1).2 0 = 1 := rfl
      rw [hInv1_eq, h10, mul_one]
      exact (h4hb_ph hO1 _ _ ps.1 (c.affHom.unit i1 j1 y10) hu1ne).2.1 i1 i2 hIn1_ps hIn2_ps
    have hPh2 : opCompPhaseMap O1 c.affHom i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) (f1ContactToPhase y20 1)) ∈ O1.UOp i2 := by
      have hc2ne := h4hb_c_ne hAt2 (h4hb_lb hO2) ((h4hb_oop hO2 j1 j2).1 hO2_12)
      have hsp : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) (f1ContactToPhase y20 1)) =
          atlasCoord O2.phiY (O2.Q x2 (O2.modPatch j2).1 (O2.modPatch j2).2 w2) j2 := by
        rw [h4hb_symp_p2c (by simpa [h4hb_recovers y20 one_ne_zero] using hc2ne) (by simp [f1ContactToPhase]),
          h4hb_recovers y20 one_ne_zero, hS2_12]
      have hsc : c.affHom.unit i2 j2 (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i2).1 (O1.modPatch i2).2 ps2) i2) *
          ((O2.cY j1 j2 y20)⁻¹ * 1) ≠ 0 :=
        mul_ne_zero hu2ne (mul_ne_zero (inv_ne_zero (by simpa [h4hb_recovers y20 one_ne_zero] using hc2ne)) one_ne_zero)
      rw [opCompPhaseMap, hsp]
      have hInv2_eq : atlasCoord O1.phiY (c.affHom.fInv (j2, atlasCoord O2.phiY (O2.Q x2 (O2.modPatch j2).1 (O2.modPatch j2).2 w2) j2)) i2 =
          atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i2).1 (O1.modPatch i2).2 ps2) i2 := hInv2.2
      have hSym0 : (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) (f1ContactToPhase y20 1)).2 0 = (O2.cY j1 j2 y20)⁻¹ * 1 := by
        rw [f1ContactSymplect, h4hb_recovers y20 one_ne_zero]; rfl
      rw [hInv2_eq, hSym0]
      exact (h4hb_ph hO1 _ _ ps2 _ hsc).1 i2 hIn2_ps2
    exact ⟨h1, hO2_12, by rw [h4hb_recovers y20 one_ne_zero]; exact hV1,
      by rw [h4hb_recovers y20 one_ne_zero]; exact hV2,
      by rw [h4hb_recovers y20 one_ne_zero]; exact hInv1.1,
      by rw [h4hb_recovers y20 one_ne_zero, hS2_12]; exact hInv2.1, hPh1, hPh2⟩
  have hDovO_c := (hc.2.2.2.2.2.1 i1 i2 j1 j2).1.2.1
  have hDovC_c := (hc.2.2.2.2.2.1 i1 i2 j1 j2).1.2.2.1
  rcases h4hb_utube_sub (Lt.1.inter hDovO_c)
    (fun z ⟨hz1, hz2⟩ c0 hc0 => ⟨Lt.2.1 z hz1 c0 hc0, hDovC_c z hz2 c0 hc0⟩) hy20_ut with
    ⟨Vy2, hVy2o, hy20Vy2, _, _, hVy2Sub⟩
  have hAg1 := h4hb_open_atlasIn hAt1 (fun j => (hc.1.2.2.2.2.2.1.1 j).1) hc.1.2.2.2.2.2.2.2.1 j1 i1
  let Vy2' : Set P9Pt := {y2 ∈ Vy2 | y2 ∈ c.affHom.Vtgt j1 ∧ AtlasInChart O1.OY (c.affHom.fInv (j1, y2)) i1 ∧
    atlasCoord O1.phiY (c.affHom.fInv (j1, y2)) i1 ∈ Vy1 ∩ c.affHom.Vsrc i1}
  have hVy2'o : IsOpen Vy2' := by
    have h1 := hAg1.2.isOpen_inter_preimage hAg1.1 (hVy1o.inter (hc.1.2.2.2.2.1.1 i1).1)
    have h2 := hVy2o.inter h1
    convert h2 using 1; ext y; exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, ⟨h2, h3⟩, h4⟩, fun ⟨h1, ⟨h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
  have hy20Vy2' : y20 ∈ Vy2' := by
    have hInv1 := h4hb_mapsTo_eval hAt1 hc.1.2.2.2.2.2.2.2.1.1 (hc.2.2.2.1 _ _ pt.1 j1 hIn1_pt).1
      (h4hb_mapsTo_congr hAt2 hAt1 (h4hb_in_same_coord hIn1_pt) (h4hb_in_same_coord hIn1_ps)
        (hc.1.2.2.2.2.2.2.2.2.1 _ _ hMp_R))
    have hInv1_eq : atlasCoord O1.phiY (c.affHom.fInv (j1, y20)) i1 = y10 := hInv1.2
    exact ⟨hy20Vy2, (hc.2.2.2.1 _ _ pt.1 j1 hIn1_pt).1, hInv1.1, by rw [hInv1_eq]; exact ⟨hy10Vy1, hc.2.2.1 _ _ ps.1 i1 hIn1_ps⟩⟩
  let Us0 : Set F1PhasePt := {z ∈ f1ConicSector | f1PhaseToContact z ∈ Vy1}
  let Ut0 : Set F1PhasePt := {z ∈ f1ConicSector | f1PhaseToContact z ∈ Vy2'}
  have hUt0o : IsOpen Ut0 :=
    h4hb_p2c_contOn.isOpen_inter_preimage (isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)) hVy2'o
  have hUt0c : f1IsConic Ut0 := fun z ⟨hz0, hzV⟩ c0 hc0 =>
    ⟨by simpa [f1ConicSector] using mul_ne_zero hc0 hz0, by simpa [h4hb_p2c_smul hc0] using hzV⟩
  have hUt0Sub : Ut0 ⊆ Ut ∩ opCompDov O1 O2 c.affHom i1 i2 j1 j2 := fun z ⟨hz0, hzV⟩ => hVy2Sub ⟨hz0, hzV.1⟩
  have hUt0Map : Set.MapsTo (opCompPhaseMap O1 c.affHom i1 j1) Ut0 Us0 := fun z ⟨hz0, hzV⟩ => by
    have hD := (hUt0Sub ⟨hz0, hzV⟩).2
    have hProdNe : c.affHom.unit i1 j1 (atlasCoord O1.phiY (c.affHom.fInv (j1, f1PhaseToContact z)) i1) * z.2 0 ≠ 0 :=
      (h4hb_uop hO1 i1).1 ((hO1.1.2.1 i1 i2).2.2 hD.2.2.2.2.2.1)
    have huNe : c.affHom.unit i1 j1 (atlasCoord O1.phiY (c.affHom.fInv (j1, f1PhaseToContact z)) i1) ≠ 0 :=
      left_ne_zero_of_mul hProdNe
    exact ⟨show (opCompPhaseMap O1 c.affHom i1 j1 z).2 0 ≠ 0 from mul_ne_zero huNe hz0,
      by rw [opCompPhaseMap, h4hb_recovers _ (mul_ne_zero huNe hz0)]; exact hzV.2.2.2.1⟩
  -- Shrink angular windows Vt_c0, Vs_c0, Vt0, Vs0 around qc, Rc.P.angle qc, q, R.P.angle q!
  have hContR := R.P.spec.2.2.2.2.2.1.continuousOn; have hContRi := R.P.spec.2.2.2.2.2.2.1.continuousOn
  have hContRc := Rc.P.spec.2.2.2.2.2.1.continuousOn; have hContRci := Rc.P.spec.2.2.2.2.2.2.1.continuousOn
  have hOv1_12 := h4hb_opModOv_shrink hO1 hSky1 hIn1_ps hIn2_ps h12_s.1 h12_s.2
  have hOv1_21 := h4hb_opModOv_shrink hO1 hSky1 hIn2_ps2 hIn1_ps2 h21_s.1 h21_s.2
  have hOv2_12 := h4hb_opModOv_shrink hO2 hSky2 hIn1_pt hIn2_pt h12_t.1 h12_t.2
  have hOv2_21 := h4hb_opModOv_shrink hO2 hSky2 hIn2_w2 hIn1_w2 h21_t.1 h21_t.2
  have hQ1_c : ContinuousAt (fun w : H3ModQ => atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i1).1 (O1.modPatch i1).2 (w 0, w 1)) i1) (R.P.angle q) := by
    rcases hSky1.choose_spec.2.2.1 (O1.modPatch i1).1 (O1.modPatch i1).2 (0, ps.1) ⟨mem_of_mem_nhds hSky1.choose_spec.1, Set.mem_univ _⟩ with ⟨k0, hk0Ev, hk0D⟩
    have hki := (h4hb_same_trans hAt1 (h4hb_same_symm hAt1 (h4hb_in_same_coord hk0Ev.self_of_nhds)) (h4hb_in_same_coord hIn1_ps)).1
    have hP : ContinuousAt (fun w : H3ModQ => (w 0, w 1)) (R.P.angle q) := (continuous_apply 0).continuousAt.prodMk (continuous_apply 1).continuousAt
    rw [hps1] at hk0Ev hk0D hki
    have hD1 : ContinuousAt (fun w : H3ModQ => atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i1).1 (O1.modPatch i1).2 (w 0, w 1)) k0) (R.P.angle q) :=
      ContinuousAt.comp (g := fun y' : MPt × (ℂ × ℂ) => atlasCoord O1.phiY (O1.Q y'.1 (O1.modPatch i1).1 (O1.modPatch i1).2 y'.2) k0)
        (f := fun w : H3ModQ => ((0 : MPt), (w 0, w 1))) hk0D.continuousAt (continuousAt_const.prodMk hP)
    have hCp : ContinuousAt (O1.phiY k0 i1) (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i1).1 (O1.modPatch i1).2 (R.P.angle q 0, R.P.angle q 1)) k0) :=
      (hAt1.2.2.2.1 k0 i1).continuousOn.continuousAt ((hAt1.2.1 k0 i1).1.mem_nhds hki)
    have hComp : ContinuousAt (fun w : H3ModQ => O1.phiY k0 i1 (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i1).1 (O1.modPatch i1).2 (w 0, w 1)) k0)) (R.P.angle q) :=
      ContinuousAt.comp (g := O1.phiY k0 i1) (f := fun w : H3ModQ => atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i1).1 (O1.modPatch i1).2 (w 0, w 1)) k0) hCp hD1
    refine hComp.congr ?_
    filter_upwards [(continuousAt_const.prodMk hP).eventually hk0Ev,
      hD1.preimage_mem_nhds ((hAt1.2.1 k0 i1).1.mem_nhds hki)] with w hw1 hw2
    have hS : AtlasSame O1.OY O1.phiY (O1.Q 0 (O1.modPatch i1).1 (O1.modPatch i1).2 (w 0, w 1))
          (i1, O1.phiY k0 i1 (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i1).1 (O1.modPatch i1).2 (w 0, w 1)) k0)) :=
      h4hb_same_trans hAt1 (h4hb_in_same_coord hw1) ⟨(hw2 : atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i1).1 (O1.modPatch i1).2 (w 0, w 1)) k0 ∈ O1.OY k0 i1), rfl⟩
    exact hS.2.symm
  have hQ2_c : ContinuousAt (fun w : H3ModQ => atlasCoord O2.phiY (O2.Q x2 (O2.modPatch j1).1 (O2.modPatch j1).2 (w 0, w 1)) j1) q := by
    rcases hSky2.choose_spec.2.2.1 (O2.modPatch j1).1 (O2.modPatch j1).2 (x2, pt.1) ⟨mem_of_mem_nhds hSky2.choose_spec.1, Set.mem_univ _⟩ with ⟨k0, hk0Ev, hk0D⟩
    have hki := (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 (h4hb_in_same_coord hk0Ev.self_of_nhds)) (h4hb_in_same_coord hIn1_pt)).1
    have hP : ContinuousAt (fun w : H3ModQ => (w 0, w 1)) q := (continuous_apply 0).continuousAt.prodMk (continuous_apply 1).continuousAt
    rw [hpt1] at hk0Ev hk0D hki
    have hD1 : ContinuousAt (fun w : H3ModQ => atlasCoord O2.phiY (O2.Q x2 (O2.modPatch j1).1 (O2.modPatch j1).2 (w 0, w 1)) k0) q :=
      ContinuousAt.comp (g := fun y' : MPt × (ℂ × ℂ) => atlasCoord O2.phiY (O2.Q y'.1 (O2.modPatch j1).1 (O2.modPatch j1).2 y'.2) k0)
        (f := fun w : H3ModQ => (x2, (w 0, w 1))) hk0D.continuousAt (continuousAt_const.prodMk hP)
    have hCp : ContinuousAt (O2.phiY k0 j1) (atlasCoord O2.phiY (O2.Q x2 (O2.modPatch j1).1 (O2.modPatch j1).2 (q 0, q 1)) k0) :=
      (hAt2.2.2.2.1 k0 j1).continuousOn.continuousAt ((hAt2.2.1 k0 j1).1.mem_nhds hki)
    have hComp : ContinuousAt (fun w : H3ModQ => O2.phiY k0 j1 (atlasCoord O2.phiY (O2.Q x2 (O2.modPatch j1).1 (O2.modPatch j1).2 (w 0, w 1)) k0)) q :=
      ContinuousAt.comp (g := O2.phiY k0 j1) (f := fun w : H3ModQ => atlasCoord O2.phiY (O2.Q x2 (O2.modPatch j1).1 (O2.modPatch j1).2 (w 0, w 1)) k0) hCp hD1
    refine hComp.congr ?_
    filter_upwards [(continuousAt_const.prodMk hP).eventually hk0Ev,
      hD1.preimage_mem_nhds ((hAt2.2.1 k0 j1).1.mem_nhds hki)] with w hw1 hw2
    have hS : AtlasSame O2.OY O2.phiY (O2.Q x2 (O2.modPatch j1).1 (O2.modPatch j1).2 (w 0, w 1))
          (j1, O2.phiY k0 j1 (atlasCoord O2.phiY (O2.Q x2 (O2.modPatch j1).1 (O2.modPatch j1).2 (w 0, w 1)) k0)) :=
      h4hb_same_trans hAt2 (h4hb_in_same_coord hw1) ⟨(hw2 : atlasCoord O2.phiY (O2.Q x2 (O2.modPatch j1).1 (O2.modPatch j1).2 (w 0, w 1)) k0 ∈ O2.OY k0 j1), rfl⟩
    exact hS.2.symm
  have hVs1_ev : ∀ᶠ u : H3ModQ in 𝓝 (R.P.angle q), u ∈ Vs ∧ ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O1 0 i1 i2 := by
    have hP : ContinuousAt (fun u : H3ModQ => (u 0, u 1)) (R.P.angle q) :=
      (continuous_apply 0).continuousAt.prodMk (continuous_apply 1).continuousAt
    filter_upwards [hVso.mem_nhds (by simpa [hps1, h4hb_fin2_eta] using hs.1),
      hP.eventually (by simpa [hps1] using hOv1_12)] with u h1 h2; exact ⟨h1, h2⟩
  rcases mem_nhds_iff.mp hVs1_ev with ⟨Vs1, hVs1Sub, hVs1o, hqVs1⟩
  have hVsc0_ev : ∀ᶠ u : H3ModQ in 𝓝 (Rc.P.angle qc),
      u ∈ Vs_c ∧ ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O1 0 i2 i1 ∧
      (![(p1p1Coord (O1.modPatch i2) (O1.modPatch i1) (u 0, u 1)).1,
        (p1p1Coord (O1.modPatch i2) (O1.modPatch i1) (u 0, u 1)).2] : H3ModQ) ∈ Vs1 := by
    have hP : ContinuousAt (fun u : H3ModQ => (u 0, u 1)) (Rc.P.angle qc) :=
      (continuous_apply 0).continuousAt.prodMk (continuous_apply 1).continuousAt
    have hCp : ContinuousAt (fun u : H3ModQ =>
        (![(p1p1Coord (O1.modPatch i2) (O1.modPatch i1) (u 0, u 1)).1,
          (p1p1Coord (O1.modPatch i2) (O1.modPatch i1) (u 0, u 1)).2] : H3ModQ)) (Rc.P.angle qc) :=
      h4hb_p1p1H3_contAt h21_s.1 h21_s.2
    have hEq_ps : (![(p1p1Coord (O1.modPatch i2) (O1.modPatch i1) (Rc.P.angle qc 0, Rc.P.angle qc 1)).1,
        (p1p1Coord (O1.modPatch i2) (O1.modPatch i1) (Rc.P.angle qc 0, Rc.P.angle qc 1)).2] : H3ModQ) = R.P.angle q := by
      change (![(p1p1Coord (O1.modPatch i2) (O1.modPatch i1) ps2).1, (p1p1Coord (O1.modPatch i2) (O1.modPatch i1) ps2).2] : H3ModQ) = R.P.angle q
      rw [hps1Eq, hps1]; exact h4hb_fin2_eta _
    filter_upwards [hVsco.mem_nhds hRcAngIn, hP.eventually hOv1_21,
      hCp.preimage_mem_nhds (hEq_ps.symm ▸ hVs1o.mem_nhds hqVs1)]
      with u h1 h2 h3; exact ⟨h1, h2, h3⟩
  rcases mem_nhds_iff.mp hVsc0_ev with ⟨Vs_c1, hVsc1Sub, hVsc1o, hRcAng1⟩
  have hVtc0_ev : ∀ᶠ u : H3ModQ in 𝓝 qc,
      u ∈ Vt_c ∧ Rc.P.angle u ∈ Vs_c1 ∧ ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O2 x2 j2 j1 ∧
      (![(p1p1Coord (O2.modPatch j2) (O2.modPatch j1) (u 0, u 1)).1,
        (p1p1Coord (O2.modPatch j2) (O2.modPatch j1) (u 0, u 1)).2] : H3ModQ) ∈ Vt := by
    have hP : ContinuousAt (fun u : H3ModQ => (u 0, u 1)) qc :=
      (continuous_apply 0).continuousAt.prodMk (continuous_apply 1).continuousAt
    have hCp : ContinuousAt (fun u : H3ModQ =>
        (![(p1p1Coord (O2.modPatch j2) (O2.modPatch j1) (u 0, u 1)).1,
          (p1p1Coord (O2.modPatch j2) (O2.modPatch j1) (u 0, u 1)).2] : H3ModQ)) qc :=
      h4hb_p1p1H3_contAt (by simpa [qc] using h21_t.1) (by simpa [qc] using h21_t.2)
    have hEq_pt : (![(p1p1Coord (O2.modPatch j2) (O2.modPatch j1) (qc 0, qc 1)).1,
        (p1p1Coord (O2.modPatch j2) (O2.modPatch j1) (qc 0, qc 1)).2] : H3ModQ) = q := by
      change (![(p1p1Coord (O2.modPatch j2) (O2.modPatch j1) w2).1, (p1p1Coord (O2.modPatch j2) (O2.modPatch j1) w2).2] : H3ModQ) = q
      rw [hpt1Eq, hpt1]; exact h4hb_fin2_eta _
    have hqVt : q ∈ Vt := by simpa [hpt1, h4hb_fin2_eta] using ht.1
    have hCa : ContinuousAt Rc.P.angle qc := hContRc.continuousAt (Metric.isOpen_ball.mem_nhds (Rc.in_parent hw2Win))
    filter_upwards [hVtco.mem_nhds hqcIn, hCa.preimage_mem_nhds (hVsc1o.mem_nhds hRcAng1),
      hP.eventually (by simpa [qc] using hOv2_21),
      hCp.preimage_mem_nhds (hEq_pt.symm ▸ hVto.mem_nhds hqVt)]
      with u h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
  rcases mem_nhds_iff.mp hVtc0_ev with ⟨Vt_c0, hVtc0Sub, hVtc0o, hqc0⟩
  let Vs_c0 : Set H3ModQ := {u ∈ Vs_c1 | Rc.P.angleInv u ∈ Vt_c0}
  have hVsc0o : IsOpen Vs_c0 :=
    (hContRci.mono (fun u hu => (hVscSub (hVsc1Sub hu).1).1)).isOpen_inter_preimage hVsc1o hVtc0o
  have hRcAng0 : Rc.P.angle qc ∈ Vs_c0 :=
    ⟨hRcAng1, by rw [(Rc.P.spec.2.2.2.2.2.2.2.1 qc (Rc.in_parent hw2Win)).2.1]; exact hqc0⟩
  have hRcM0 : Set.MapsTo Rc.P.angle Vt_c0 Vs_c0 := fun u hu =>
    ⟨(hVtc0Sub hu).2.1, by rw [(Rc.P.spec.2.2.2.2.2.2.2.1 u (Rc.in_parent (hVtcSub (hVtc0Sub hu).1))).2.1]; exact hu⟩
  have hRcMi0 : Set.MapsTo Rc.P.angleInv Vs_c0 Vt_c0 := fun _ hu => hu.2
  -- Shrink Vt0 around q and set Vs0 := {u ∈ Vs | R.P.angleInv u ∈ Vt0}!
  have hVt0_ev : ∀ᶠ u : H3ModQ in 𝓝 q,
      u ∈ Vt ∧ ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O2 x2 j1 j2 ∧
      (![(p1p1Coord (O2.modPatch j1) (O2.modPatch j2) (u 0, u 1)).1,
        (p1p1Coord (O2.modPatch j1) (O2.modPatch j2) (u 0, u 1)).2] : H3ModQ) ∈ Vt_c0 ∧
      atlasCoord O2.phiY (O2.Q x2 (O2.modPatch j1).1 (O2.modPatch j1).2 (u 0, u 1)) j1 ∈ Vy2' ∧
      ((R.P.angle u 0, R.P.angle u 1), (1 : ℂ)) ∈ opModDomOv O1 0 i1 i2 ∧
      (![(p1p1Coord (O1.modPatch i1) (O1.modPatch i2) (R.P.angle u 0, R.P.angle u 1)).1,
        (p1p1Coord (O1.modPatch i1) (O1.modPatch i2) (R.P.angle u 0, R.P.angle u 1)).2] : H3ModQ) ∈ Vs_c0 ∧
      atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i1).1 (O1.modPatch i1).2 (R.P.angle u 0, R.P.angle u 1)) i1 ∈ Vy1 := by
    have hP : ContinuousAt (fun u : H3ModQ => (u 0, u 1)) q := (continuous_apply 0).continuousAt.prodMk (continuous_apply 1).continuousAt
    have hCp2 : ContinuousAt (fun u : H3ModQ =>
        (![(p1p1Coord (O2.modPatch j1) (O2.modPatch j2) (u 0, u 1)).1,
          (p1p1Coord (O2.modPatch j1) (O2.modPatch j2) (u 0, u 1)).2] : H3ModQ)) q :=
      h4hb_p1p1H3_contAt (by simpa [hpt1] using h12_t.1) (by simpa [hpt1] using h12_t.2)
    have hCa : ContinuousAt R.P.angle q := hContR.continuousAt (Metric.isOpen_ball.mem_nhds (R.in_parent hq))
    have hPa : ContinuousAt (fun u : H3ModQ => (R.P.angle u 0, R.P.angle u 1)) q :=
      ContinuousAt.comp (g := fun u : H3ModQ => (u 0, u 1)) (f := R.P.angle)
        ((continuous_apply 0).continuousAt.prodMk (continuous_apply 1).continuousAt) hCa
    have hCp1 : ContinuousAt (fun u : H3ModQ =>
        (![(p1p1Coord (O1.modPatch i1) (O1.modPatch i2) (R.P.angle u 0, R.P.angle u 1)).1,
          (p1p1Coord (O1.modPatch i1) (O1.modPatch i2) (R.P.angle u 0, R.P.angle u 1)).2] : H3ModQ)) q :=
      ContinuousAt.comp
        (g := fun u : H3ModQ => (![(p1p1Coord (O1.modPatch i1) (O1.modPatch i2) (u 0, u 1)).1,
          (p1p1Coord (O1.modPatch i1) (O1.modPatch i2) (u 0, u 1)).2] : H3ModQ))
        (f := R.P.angle)
        (h4hb_p1p1H3_contAt (by simpa [hps1] using h12_s.1) (by simpa [hps1] using h12_s.2)) hCa
    have hEq_qc : (![(p1p1Coord (O2.modPatch j1) (O2.modPatch j2) (q 0, q 1)).1,
        (p1p1Coord (O2.modPatch j1) (O2.modPatch j2) (q 0, q 1)).2] : H3ModQ) = qc := by
      rw [← hpt1, hw2Eq]
    have hEq_rc : (![(p1p1Coord (O1.modPatch i1) (O1.modPatch i2) (R.P.angle q 0, R.P.angle q 1)).1,
        (p1p1Coord (O1.modPatch i1) (O1.modPatch i2) (R.P.angle q 0, R.P.angle q 1)).2] : H3ModQ) = Rc.P.angle qc := by
      rw [← hps1, hps2Eq]; exact h4hb_fin2_eta _
    filter_upwards [hVto.mem_nhds (by simpa [hpt1, h4hb_fin2_eta] using ht.1),
      hP.eventually (by simpa [hpt1] using hOv2_12),
      hCp2.preimage_mem_nhds (hEq_qc.symm ▸ hVtc0o.mem_nhds hqc0),
      hQ2_c.preimage_mem_nhds (by simpa [hpt1, y20] using hVy2'o.mem_nhds hy20Vy2'),
      hPa.eventually (by simpa [hps1] using hOv1_12),
      hCp1.preimage_mem_nhds (hEq_rc.symm ▸ hVsc0o.mem_nhds hRcAng0),
      (hQ1_c.comp hCa).preimage_mem_nhds (by simpa [hps1, y10] using hVy1o.mem_nhds hy10Vy1)]
      with u h1 h2 h3 h4 h5 h6 h7; exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  rcases mem_nhds_iff.mp hVt0_ev with ⟨Vt0, hVt0Sub, hVt0o, hq0⟩
  let Vs0 : Set H3ModQ := {u ∈ Vs | R.P.angleInv u ∈ Vt0}
  have hVs0o : IsOpen Vs0 :=
    (hContRi.mono (fun u hu => (hVs hu).1)).isOpen_inter_preimage hVso hVt0o
  have hqVs0 : R.P.angle q ∈ Vs0 :=
    ⟨by simpa [hps1, h4hb_fin2_eta] using hs.1, by rw [(R.P.spec.2.2.2.2.2.2.2.1 q (R.in_parent hq)).2.1]; exact hq0⟩
  -- Helper lifts on shrunk domains:
  have hLs0 : OpModDomLiftsInto O1 0 i1 Us0 (h1SymbolCone Vs0) := by
    refine ⟨hUs0o, hUs0c, fun z hz => (hO1.1.2.1 i1 i2).2.2 ((hO1.1.2.2.1 i1 i2 i1).2.2.1 (hUs0Sub hz).2),
      h4hb_cone_open hVs0o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
      fun p hp => (hLiftSub1 a1 Us _ Ls).2.2.2.2.2.1 ⟨hp.1.1, hp.2⟩, fun p hp => ?_⟩
    have h1 := ((hLiftSub1 a1 Us _ Ls).2.2.2.2.2.2 p ⟨hp.1.1, hp.2⟩).1
    have h2 := (hVt0Sub hp.1.2).2.2.2.2.2.2
    rw [(R.P.spec.2.2.2.2.2.2.2.2.1 ![p.1.1, p.1.2] (hVs hp.1.1).1).2] at h2
    refine ⟨h1, show (f1ContactToPhase _ p.2).2 0 ≠ 0 from hp.2, ?_⟩
    rw [h4hb_recovers _ hp.2]; simpa using h2
  have hLt0 : OpModDomLiftsInto O2 x2 j1 Ut0 (h1SymbolCone Vt0) := by
    refine ⟨hUt0o, hUt0c, fun z hz => (hLiftSub2 b1 Ut _ Lt).2.2.1 (hUt0Sub hz).1,
      h4hb_cone_open hVt0o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
      fun p hp => (hLiftSub2 b1 Ut _ Lt).2.2.2.2.2.1 ⟨(hVt0Sub hp.1).1, hp.2⟩, fun p hp => ?_⟩
    have h1 := ((hLiftSub2 b1 Ut _ Lt).2.2.2.2.2.2 p ⟨(hVt0Sub hp.1).1, hp.2⟩).1
    refine ⟨h1, show (f1ContactToPhase _ p.2).2 0 ≠ 0 from hp.2, ?_⟩
    rw [h4hb_recovers _ hp.2]; exact (hVt0Sub hp.1).2.2.2.1
  have hLs_c0 : OpModDomLiftsInto O1 0 i2 Us_c (h1SymbolCone Vs_c0) :=
    ⟨Ls_c.1, Ls_c.2.1, Ls_c.2.2.1, h4hb_cone_open hVsc0o,
      fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
      fun p hp => Ls_c.2.2.2.2.2.1 ⟨(hVsc1Sub hp.1.1).1, hp.2⟩,
      fun p hp => Ls_c.2.2.2.2.2.2 p ⟨(hVsc1Sub hp.1.1).1, hp.2⟩⟩
  have hLt_c0 : OpModDomLiftsInto O2 x2 j2 Ut_c (h1SymbolCone Vt_c0) :=
    ⟨Lt_c.1, Lt_c.2.1, Lt_c.2.2.1, h4hb_cone_open hVtc0o,
      fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
      fun p hp => Lt_c.2.2.2.2.2.1 ⟨(hVtc0Sub hp.1).1, hp.2⟩,
      fun p hp => Lt_c.2.2.2.2.2.2 p ⟨(hVtc0Sub hp.1).1, hp.2⟩⟩
  -- OpModOvPair for O1 (i2 → i1 and i1 → i2) and O2 (j1 → j2):
  have hOvCone : ∀ {κ : Type} {O : IndependentOperatorTuple κ} {x : MPt} {u1 u2 : κ} {p : (ℂ × ℂ) × ℂ},
      IsIndependentOperatorObjectV2 Lam O → OpIsLocallyStandardModuleAtV2 O x →
      (p.1, (1 : ℂ)) ∈ opModDomOv O x u1 u2 → p.2 ≠ 0 → p ∈ opModDomOv O x u1 u2 := by
    intro κ O x u1 u2 p hO hM hp hp2
    exact ⟨by simpa using ((hM.1 u1).2 _ hp.1).2 p.2 hp2, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
      by have h1 := (hO.1.2.1 u1 u2).2.1 _ hp.2.2.2.2.2.1 p.2 hp2; rw [← h4hb_c2p_smul, mul_one] at h1; exact h1,
      by simpa using ((hM.1 u2).2 _ hp.2.2.2.2.2.2).2 p.2 hp2⟩
  have hOv1_21_p : OpModOvPair O1 0 i2 i1 (h1SymbolCone Vs1) (h1SymbolCone Vs_c0) :=
    ⟨h4hb_cone_open hVs1o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => hOvCone hO1 hMod1 (hVs1Sub hp.1).2 hp.2,
     h4hb_cone_open hVsc0o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => hOvCone hO1 hMod1 (hVsc1Sub hp.1.1).2.1 hp.2,
     fun p hp => ⟨(hVsc1Sub hp.1.1).2.2, hp.2⟩⟩
  have hOv1_12_p : OpModOvPair O1 0 i1 i2 (h1SymbolCone Vs_c0) (h1SymbolCone Vs0) :=
    ⟨h4hb_cone_open hVsc0o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => hOvCone hO1 hMod1 (hVsc1Sub hp.1.1).2.1 hp.2,
     h4hb_cone_open hVs0o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => by
       have h := (hVt0Sub hp.1.2).2.2.2.2.1
       rw [(R.P.spec.2.2.2.2.2.2.2.2.1 ![p.1.1, p.1.2] (hVs hp.1.1).1).2] at h
       exact hOvCone hO1 hMod1 h hp.2,
     fun p hp => by
       have h := (hVt0Sub hp.1.2).2.2.2.2.2.1
       rw [(R.P.spec.2.2.2.2.2.2.2.2.1 ![p.1.1, p.1.2] (hVs hp.1.1).1).2] at h
       exact ⟨h, hp.2⟩⟩
  have hOv2_12_p : OpModOvPair O2 x2 j1 j2 (h1SymbolCone Vt_c0) (h1SymbolCone Vt0) :=
    ⟨h4hb_cone_open hVtc0o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => hOvCone hO2 hMod2 (hVtc0Sub hp.1).2.2.1 hp.2,
     h4hb_cone_open hVt0o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => hOvCone hO2 hMod2 (hVt0Sub hp.1).2.1 hp.2,
     fun p hp => ⟨(hVt0Sub hp.1).2.2.1, hp.2⟩⟩
  -- Define u := O1.tauMod 0 i2 i1 v.val on h1SymbolCone Vs_c0!
  have hv1 : opModIsAnalytic 0 (h1SymbolCone Vs1) v.val :=
    h4hb_modAn_mono (W := h1SymbolCone Vs) (h4hb_cone_open hVs1o) (fun p hp => ⟨(hVs1Sub hp.1).1, hp.2⟩) v.property
  have hu_an : opModIsAnalytic 0 (h1SymbolCone Vs_c0) (O1.tauMod 0 i2 i1 v.val) :=
    (hMod1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i2 i1 _ _ hOv1_21_p).2.2.2 0 v.val hv1
  -- Apply (hMark_c Rc hRc).2 to u on (Vs_c0, Vt_c0)!
  rcases h4hb_mark_lift ps2 one_ne_zero with ⟨Is2, zs2, hzs2, hps2M⟩
  rcases h4hb_mark_lift w2 one_ne_zero with ⟨It2, zt2, hzt2, hpt2M⟩
  have hps2_in_Vsc0 : h1RootOpMarkV1 Is2 zs2 ∈ h1SymbolCone Vs_c0 :=
    ⟨by rw [hps2M]; simpa [ps2, h4hb_fin2_eta] using hRcAng0, by simp [hps2M]⟩
  have hpt2_in_Vtc0 : h1RootOpMarkV1 It2 zt2 ∈ h1SymbolCone Vt_c0 :=
    ⟨by rw [hpt2M]; exact hqc0, by simp [hpt2M]⟩
  have hps2_in_Cs : h1RootOpMarkV1 Is2 zs2 ∈ h1SymbolCone (Cs.V Rc.s) :=
    ⟨(hVscSub (hVsc1Sub hps2_in_Vsc0.1.1).1).2, hps2_in_Vsc0.2⟩
  have hpt2_in_Ct : h1RootOpMarkV1 It2 zt2 ∈ h1SymbolCone (Ct.V Rc.t) :=
    ⟨Rc.in_target (hVtcSub (hVtc0Sub hpt2_in_Vtc0.1).1), hpt2_in_Vtc0.2⟩
  have hMarkRc := (hMark_c Rc hRc).2 qc hw2Win Vs_c0 Vt_c0 hVsc0o
    (fun u hu => hVscSub (hVsc1Sub hu.1).1) hVtc0o (fun u hu => hVtcSub (hVtc0Sub hu).1)
    hRcM0 hRcMi0 Us_c Ut_c hLs_c0 hLt_c0 Is2 It2 zs2 zt2 hzs2 hzt2
    (by simp [hps2M, ps2]) (by simp [hpt2M, qc]) hps2_in_Vsc0 hpt2_in_Vtc0
    ⟨O1.tauMod 0 i2 i1 v.val, hu_an⟩
  rcases hMarkRc with ⟨hFu_an, hMarkEq, _⟩
  -- Extract the angular read relation from hMarkEq by cancelling νs2, νt2!
  have hνs2 : h1ProjectiveFlatReadV1 (Cs.flat 0) Is2 zs2 ≠ 0 :=
    h4hb_flatRead_ne (Cs.flat_iso 0 ⟨Rc.s, Rc.source_base⟩) hzs2
  have hνt2 : h1ProjectiveFlatReadV1 (Ct.flat x2) It2 zt2 ≠ 0 :=
    h4hb_flatRead_ne (Ct.flat_iso x2 ⟨Rc.t, Rc.target_base⟩) hzt2
  have hAngRc : h1GermAngularReadV1 (Ct.line Rc.t) x2 Rc.target_base (h1RootOpMarkV1 It2 zt2) hpt2_in_Ct
        (Quot.mk _ ⟨Ut_c, h1SymbolCone Vt_c0, Rc.target_index.symm ▸ hLt_c0, hpt2_in_Vtc0,
          ⟨c.FMod i2 j2 (O1.tauMod 0 i2 i1 v.val), hFu_an⟩⟩) =
      ((O2.coneFrame x2 / O1.coneFrame 0) * Rc.contactFactor qc) *
      h1GermAngularReadV1 (Cs.line Rc.s) 0 Rc.source_base (h1RootOpMarkV1 Is2 zs2) hps2_in_Cs
        (Quot.mk _ ⟨Us_c, h1SymbolCone Vs_c0, Rc.source_index.symm ▸ hLs_c0, hps2_in_Vsc0,
          ⟨O1.tauMod 0 i2 i1 v.val, hu_an⟩⟩) := by
    have h1 : h1GermSlitReadV1 (h4SingleRootSliceLineV1 Ct Rc.target_base Rc.target_index) x2 (Set.mem_singleton _)
        (Ct.flat x2) It2 zt2 hpt2_in_Ct
        (Quot.mk _ ⟨Ut_c, h1SymbolCone Vt_c0, hLt_c0, hpt2_in_Vtc0, ⟨c.FMod i2 j2 (O1.tauMod 0 i2 i1 v.val), hFu_an⟩⟩) =
        h1GermAngularReadV1 (Ct.line Rc.t) x2 Rc.target_base (h1RootOpMarkV1 It2 zt2) hpt2_in_Ct
          (Quot.mk _ ⟨Ut_c, h1SymbolCone Vt_c0, Rc.target_index.symm ▸ hLt_c0, hpt2_in_Vtc0, ⟨c.FMod i2 j2 (O1.tauMod 0 i2 i1 v.val), hFu_an⟩⟩) *
          h1ProjectiveFlatReadV1 (Ct.flat x2) It2 zt2 := by
      rw [h1GermSlitReadV1, h4hb_singleLine_ang Ct Rc.target_base Rc.target_index hpt2_in_Ct,
        h4hb_quot_cast_mk Rc.target_index.symm, h4hb_rep_cast_lift Rc.target_index.symm]
    have h2 : h1GermSlitReadV1 (h4SingleRootSliceLineV1 Cs Rc.source_base Rc.source_index) 0 (Set.mem_singleton _)
        (Cs.flat 0) Is2 zs2 hps2_in_Cs
        (Quot.mk _ ⟨Us_c, h1SymbolCone Vs_c0, hLs_c0, hps2_in_Vsc0, ⟨O1.tauMod 0 i2 i1 v.val, hu_an⟩⟩) =
        h1GermAngularReadV1 (Cs.line Rc.s) 0 Rc.source_base (h1RootOpMarkV1 Is2 zs2) hps2_in_Cs
          (Quot.mk _ ⟨Us_c, h1SymbolCone Vs_c0, Rc.source_index.symm ▸ hLs_c0, hps2_in_Vsc0, ⟨O1.tauMod 0 i2 i1 v.val, hu_an⟩⟩) *
          h1ProjectiveFlatReadV1 (Cs.flat 0) Is2 zs2 := by
      rw [h1GermSlitReadV1, h4hb_singleLine_ang Cs Rc.source_base Rc.source_index hps2_in_Cs,
        h4hb_quot_cast_mk Rc.source_index.symm, h4hb_rep_cast_lift Rc.source_index.symm]
    rw [h1, h2] at hMarkEq
    apply mul_right_cancel₀ (mul_ne_zero hνt2 hνs2)
    linear_combination hMarkEq
  -- Step 3: Apply Cs.angular (i2 → i1) to relate u to v!
  have hLs1 : OpModDomLiftsInto O1 0 i1 Us (h1SymbolCone Vs1) :=
    ⟨Ls.1, Ls.2.1, Ls.2.2.1.trans (hRef1.1 a1).2.2, h4hb_cone_open hVs1o,
     fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => (hLiftSub1 a1 Us _ Ls).2.2.2.2.2.1 ⟨(hVs1Sub hp.1).1, hp.2⟩,
     fun p hp => (hLiftSub1 a1 Us _ Ls).2.2.2.2.2.2 p ⟨(hVs1Sub hp.1).1, hp.2⟩⟩
  have hCsAng' : h1GermAngularReadV1 (Cs.line Rc.s) 0 Rc.source_base (h1RootOpMarkV1 Is2 zs2) hps2_in_Cs
        (Quot.mk _ ⟨Us_c, h1SymbolCone Vs_c0, Rc.source_index.symm ▸ hLs_c0, hps2_in_Vsc0,
          ⟨O1.tauMod 0 i2 i1 v.val, hu_an⟩⟩) =
      O1.rootTrans i2 i1 0 (O1.modPatch i2).1 (O1.modPatch i2).2 ps2 *
      h1GermAngularReadV1 (Cs.line s1) 0 (hX1 R.s) ps
        ⟨by have h := hs'.1; change h1ProjectiveAngleV1 ps ∈ Cs'.V R.s at h; rw [hV1 R.s] at h; exact h.1, hs'.2⟩
        (Quot.mk _ ⟨Us, h1SymbolCone Vs, hs1Idx.symm ▸ hLiftSub1 a1 Us _ Ls, hs, v⟩) := by
    have hGeq : (Quot.mk _ ⟨Us, h1SymbolCone Vs1, hs1Idx.symm ▸ hLs1,
          ⟨by simpa [hps1, h4hb_fin2_eta] using hqVs1, hs.2⟩, ⟨v.val, hv1⟩⟩ : H1RootGermV1 O1 0 (Cs.index s1) ps) =
        Quot.mk _ ⟨Us, h1SymbolCone Vs, hs1Idx.symm ▸ hLiftSub1 a1 Us _ Ls, hs, v⟩ :=
      (h4hb_germ_restrict (W := h1SymbolCone Vs) (W' := h1SymbolCone Vs1) _ _ Subset.rfl
        (fun p hp => ⟨(hVs1Sub hp.1).1, hp.2⟩) _ _ _ _ (fun _ _ _ => rfl)).symm
    rw [← hGeq]
    simpa [hps2M] using h4hb_atlas_angular_cast Cs Rc.source_base (hX1 R.s) Rc.source_index hs1Idx
      hOv1_21_p hLs_c0 hLs1
      (fun p hp => ⟨(hVscSub (hVsc1Sub hp.1.1).1).2, hp.2⟩)
      (fun p hp => ⟨by have h := (hVs (hVs1Sub hp.1).1).2; rw [hV1 R.s] at h; exact h.1, hp.2⟩)
      (by rw [hps2M]; exact hps1Eq) hps2_in_Vsc0 ⟨by simpa [hps1, h4hb_fin2_eta] using hqVs1, hs.2⟩
      hps2_in_Cs ⟨by have h := hs'.1; change h1ProjectiveAngleV1 ps ∈ Cs'.V R.s at h; rw [hV1 R.s] at h; exact h.1, hs'.2⟩
      ⟨v.val, hv1⟩ hu_an
  -- Step 4: Apply Ct.angular (j1 → j2) + c Clause (5) + firstUnit germ identity!
  have hTau2_an : opModIsAnalytic 0 (h1SymbolCone Vt0) (O2.tauMod x2 j1 j2 (c.FMod i2 j2 (O1.tauMod 0 i2 i1 v.val))) :=
    (hMod2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j1 j2 _ _ hOv2_12_p).2.2.2 0 _ hFu_an
  have hVt0_toCt : h1SymbolCone Vt0 ⊆ h1SymbolCone (Ct.V t1) := fun p hp =>
    ⟨by have h : h1ProjectiveAngleV1 p ∈ Ct'.V R.t := R.in_target (hVt (hVt0Sub hp.1).1)
        rw [hV2 R.t] at h; exact h.1, hp.2⟩
  -- Show germ of c.FMod i1 j1 v.val equals germ of O2.tauMod x2 j1 j2 (c.FMod i2 j2 (O1.tauMod 0 i2 i1 v.val)) at pt!
  have hGermEqT : (Quot.mk _ ⟨Ut, h1SymbolCone Vt, ht1Idx.symm ▸ hLiftSub2 b1 Ut _ Lt, ht,
        ⟨c.FMod i1 j1 v.val, hf⟩⟩ : H1RootGermV1 O2 x2 (Ct.index t1) pt) =
      Quot.mk _ ⟨Ut0, h1SymbolCone Vt0, ht1Idx.symm ▸ hLt0, ⟨by simpa [hpt1, h4hb_fin2_eta] using hq0, ht.2⟩,
        ⟨O2.tauMod x2 j1 j2 (c.FMod i2 j2 (O1.tauMod 0 i2 i1 v.val)), hTau2_an⟩⟩ := by
    -- First prove equality on index j1, then transport along ht1Idx!
    have hCore : (Quot.mk _ ⟨Ut, h1SymbolCone Vt, hLiftSub2 b1 Ut _ Lt, ht,
          ⟨c.FMod i1 j1 v.val, hf⟩⟩ : H1RootGermV1 O2 x2 j1 pt) =
        Quot.mk _ ⟨Ut0, h1SymbolCone Vt0, hLt0, ⟨by simpa [hpt1, h4hb_fin2_eta] using hq0, ht.2⟩,
          ⟨O2.tauMod x2 j1 j2 (c.FMod i2 j2 (O1.tauMod 0 i2 i1 v.val)), hTau2_an⟩⟩ := by
      have hT_an : f1ZIsAnalytic 0 Ut0 (c.TOp i1 i2 j1 j2) :=
        h4hb_zAn_mono hUt0o hUt0c (fun z hz => (hUt0Sub hz).2) (hc.2.2.2.2.2.1 i1 i2 j1 j2).1
      have hT_u1 : f1FirstUnitClass Ut0 (c.TOp i1 i2 j1 j2) :=
        ⟨fun d hd z hz => (hc.2.2.2.2.2.1 i1 i2 j1 j2).2.1.1 d hd z (hUt0Sub hz).2,
         fun z hz => (hc.2.2.2.2.2.1 i1 i2 j1 j2).2.1.2 z (hUt0Sub hz).2⟩
      have hCOp_an : f1ZIsAnalytic 0 Us0 (O1.COp i1 i2 i1) :=
        h4hb_zAn_mono hUs0o hUs0c (fun z hz => (hUs0Sub hz).2) (hO1.1.2.2.2.2.2.2.2.1 i1 i2 i1).1
      have hCOp_u1 : f1FirstUnitClass Us0 (O1.COp i1 i2 i1) :=
        ⟨fun d hd z hz => (hO1.1.2.2.2.2.2.2.2.1 i1 i2 i1).2.1.1 d hd z (hUs0Sub hz).2,
         fun z hz => (hO1.1.2.2.2.2.2.2.2.1 i1 i2 i1).2.1.2 z (hUs0Sub hz).2⟩
      have hUt0Dtgt : Ut0 ⊆ opCompDtgt O1 O2 c.affHom i1 j1 := fun z hz =>
        ⟨(hO2.1.2.1 j1 j2).2.2 (hUt0Sub hz).2.1, (hUt0Sub hz).2.2.1, (hUt0Sub hz).2.2.2.2.1,
         (hO1.1.2.1 i1 i2).2.2 (hUt0Sub hz).2.2.2.2.2.2.1⟩
      have hK_loc := hc.2.2.2.2.1 i1 j1 Us0 Ut0 hUs0o hUs0c hLs0.2.2.1 hUt0o hUt0c hUt0Dtgt hUt0Map
      have hkC_an : f1ZIsAnalytic 0 Ut0 (c.kOp i1 j1 (O1.COp i1 i2 i1)) := (hK_loc.2.2.2.2.1 0 _ hCOp_an).1
      have hkC_u1 : f1FirstUnitClass Ut0 (c.kOp i1 j1 (O1.COp i1 i2 i1)) :=
        ⟨hkC_an.1, fun z hz => by rw [show c.kOp i1 j1 (O1.COp i1 i2 i1) 0 z.1 z.2 =
            f1Principal 0 (c.kOp i1 j1 (O1.COp i1 i2 i1)) z from rfl,
            (hK_loc.2.2.2.2.1 0 _ hCOp_an).2 z hz]; exact hCOp_u1.2 _ (hUt0Map hz)⟩
      have hv0 : opModIsAnalytic 0 (h1SymbolCone Vs0) v.val :=
        h4hb_modAn_mono (W := h1SymbolCone Vs) (h4hb_cone_open hVs0o) (fun p hp => ⟨hp.1.1, hp.2⟩) v.property
      have hfv0 : opModIsAnalytic 0 (h1SymbolCone Vt0) (c.FMod i1 j1 v.val) :=
        h4hb_modAn_mono (W := h1SymbolCone Vt) (h4hb_cone_open hVt0o) (fun p hp => ⟨(hVt0Sub hp.1).1, hp.2⟩) hf
      -- On h1SymbolCone Vs0: O1.tauMod i1 i2 (O1.tauMod i2 i1 v) = O1.modAct i1 (O1.COp i1 i2 i1) v!
      have hTauComp : opModEqOn (h1SymbolCone Vs0) (O1.tauMod 0 i1 i2 (O1.tauMod 0 i2 i1 v.val))
          (O1.modAct 0 i1 (O1.COp i1 i2 i1) v.val) := by
        have h1 := hMod1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i1 i2 i1 (h1SymbolCone Vs1) (h1SymbolCone Vs0)
          ⟨h4hb_cone_open hVs1o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩⟩
          (fun p hp => ⟨hOv1_21_p.2.2.1 hp, by
            have hIn := ((hMod1.2.1 i1 p.1 p.2).mp (hLs1.2.2.2.2.2.1 hp)).2
            have hO := (h4hb_ph hO1 _ _ p.1 p.2 hp.2).2.1 i1 i1 hIn hIn
            exact ⟨hLs1.2.2.2.2.2.1 hp, fun h => (h rfl).elim, fun h => (h rfl).elim, hIn, hIn, hO, by simpa [p1p1Coord, p1FactorCoord] using hLs1.2.2.2.2.2.1 hp⟩⟩)
          ⟨h4hb_cone_open hVs0o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩⟩
          (fun p hp => by
            have h12 := hOv1_12_p.2.2.2.2.2.1 hp
            have hIn1 := h12.2.2.2.1
            have h11 : p ∈ opModDomOv O1 0 i1 i1 :=
              ⟨h12.1, fun h => (h rfl).elim, fun h => (h rfl).elim, hIn1, hIn1,
                (h4hb_ph hO1 _ _ p.1 p.2 hp.2).2.1 i1 i1 hIn1 hIn1,
                by simpa [p1p1Coord, p1FactorCoord] using h12.1⟩
            have h21 : (p1p1Coord (O1.modPatch i1) (O1.modPatch i2) p.1, p.2) ∈ opModDomOv O1 0 i2 i1 :=
              hOv1_21_p.2.2.2.2.2.1 (hOv1_12_p.2.2.2.2.2.2 p hp)
            exact ⟨⟨h12, h11⟩, fun h => (h rfl).elim, fun h => (h rfl).elim, h21.2.1, h21.2.2.1, hIn1,
              (hUs0Sub (hLs0.2.2.2.2.2.2 p hp).2).2, h21⟩)
          (fun p hp => by simpa [p1p1Coord, p1FactorCoord] using ⟨by
            have h := (hVt0Sub hp.1.2).2.2.2.2.1
            rw [(R.P.spec.2.2.2.2.2.2.2.2.1 ![p.1.1, p.1.2] (hVs hp.1.1).1).2] at h
            exact (h4hb_p1p1Coord_inv h.2.1 h.2.2.1 ▸ (hVsc1Sub (hOv1_12_p.2.2.2.2.2.2 p hp).1.1).2.2), hp.2⟩)
          0 v.val hv1
        have hOv1_11 : OpModOvPair O1 0 i1 i1 (h1SymbolCone Vs0) (h1SymbolCone Vs0) :=
          ⟨h4hb_cone_open hVs0o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
           fun p hp => by
             have hIn := (hLs0.2.2.2.2.2.2 p hp).1
             exact ⟨hLs0.2.2.2.2.2.1 hp, fun h => (h rfl).elim, fun h => (h rfl).elim, hIn, hIn,
               (h4hb_ph hO1 _ _ p.1 p.2 hp.2).2.1 i1 i1 hIn hIn,
               by simpa [p1p1Coord, p1FactorCoord] using hLs0.2.2.2.2.2.1 hp⟩,
           h4hb_cone_open hVs0o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
           fun p hp => by
             have hIn := (hLs0.2.2.2.2.2.2 p hp).1
             exact ⟨hLs0.2.2.2.2.2.1 hp, fun h => (h rfl).elim, fun h => (h rfl).elim, hIn, hIn,
               (h4hb_ph hO1 _ _ p.1 p.2 hp.2).2.1 i1 i1 hIn hIn,
               by simpa [p1p1Coord, p1FactorCoord] using hLs0.2.2.2.2.2.1 hp⟩,
           fun p hp => by simpa [p1p1Coord, p1FactorCoord] using hp⟩
        have hId := hMod1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i1 (h1SymbolCone Vs0) 0 v.val hOv1_11 hv0
        have h2 := hMod1.2.2.2.2.1 i1 Us0 (h1SymbolCone Vs0) 0 0 (O1.COp i1 i2 i1) (O1.COp i1 i2 i1)
          (O1.tauMod 0 i1 i1 v.val) v.val hLs0 hCOp_an hCOp_an
          ((hMod1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i1 i1 _ _ hOv1_11).2.2.2 0 v.val hv0) hv0 (fun _ _ _ => rfl) hId
        intro r p hp; rw [h1 r p hp, h2 r p hp]
      -- Pair (h1SymbolCone Vs0, h1SymbolCone Vt0) for c.FMod i1 j1:
      have hPair0 : OpCompModPair O1 O2 c.affHom i1 j1 (h1SymbolCone Vs0) (h1SymbolCone Vt0) := by
        have hPc := hModPairSub a1 b1 _ _ hPairR
        refine ⟨h4hb_cone_open hVs0o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
          fun p hp => hPc.2.2.1 ⟨hp.1.1, hp.2⟩,
          h4hb_cone_open hVt0o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
          fun p hp => hPc.2.2.2.2.2.1 ⟨(hVt0Sub hp.1).1, hp.2⟩,
          fun p hp => by
            have hM := (R.P.spec.2.2.2.2.2.2.2.1 ![p.1.1, p.1.2] (R.in_parent (hVt (hVt0Sub hp.1).1))).2.2
            have hq_in : R.P.angle ![p.1.1, p.1.2] ∈ Vs0 :=
              ⟨hAngM (hVt0Sub hp.1).1, by rw [(R.P.spec.2.2.2.2.2.2.2.1 _ (R.in_parent (hVt (hVt0Sub hp.1).1))).2.1]; exact hp.1⟩
            refine ⟨(R.P.angle ![p.1.1, p.1.2] 0, R.P.angle ![p.1.1, p.1.2] 1), ⟨by simpa [h4hb_fin2_eta] using hq_in, hp.2⟩, ?_⟩
            rw [← hP1a, ← hP1b]
            rcases (hRef1.2.2.2.2.1.self_of_nhds (O1'.modPatch a1).1 (O1'.modPatch a1).2 _).1 with ⟨a0, ha0, hSa0⟩
            rcases (hNear2.self_of_nhds.1 (O2'.modPatch b1).1 (O2'.modPatch b1).2 p.1).1 with ⟨b0, hb0, hSb0⟩
            exact h4hb_mapsTo_congr hAt1 hAt2 hSa0 hSb0
              (hMapsProj _ _ (h4hb_mapsTo_congr hAt1' hAt2' (h4hb_in_same_coord ha0) (h4hb_in_same_coord hb0) hM))⟩
      have hF_modAct : opModEqOn (h1SymbolCone Vt0) (c.FMod i1 j1 (O1.tauMod 0 i1 i2 (O1.tauMod 0 i2 i1 v.val)))
          (O2.modAct x2 j1 (c.kOp i1 j1 (O1.COp i1 i2 i1)) (c.FMod i1 j1 v.val)) := by
        have h1 := ((hc.2.2.2.2.2.2.2.1 i1 j1).1 _ _ hPair0).1 0 _ _
          ((hMod1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i1 i2 _ _ hOv1_12_p).2.2.2 0 _ hu_an)
          (hMod1.2.2.2.2.2.1 i1 Us0 _ 0 0 _ _ hLs0 hCOp_an hv0) hTauComp
        have h2 := (hc.2.2.2.2.2.2.2.1 i1 j1).2.2 Us0 Ut0 _ _ hPair0 hLs0 hLt0 hUt0Dtgt hUt0Map 0 0 _ _ hCOp_an hv0
        intro r p hp; rw [h1 r p hp, h2 r p hp]
      -- c Clause (5) on (h1SymbolCone Vs_c0, h1SymbolCone Vt0):
      have hF_cl5 : opModEqOn (h1SymbolCone Vt0) (c.FMod i1 j1 (O1.tauMod 0 i1 i2 (O1.tauMod 0 i2 i1 v.val)))
          (O2.modAct x2 j1 (c.TOp i1 i2 j1 j2) (O2.tauMod x2 j1 j2 (c.FMod i2 j2 (O1.tauMod 0 i2 i1 v.val)))) := by
        refine hc.2.2.2.2.2.2.2.2.1 i1 i2 j1 j2 (h1SymbolCone Vs_c0) (h1SymbolCone Vt0)
          ⟨h4hb_cone_open hVsc0o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩⟩
          (fun p hp => ⟨Rc.P.spec.2.2.2.1 ⟨(hVscSub (hVsc1Sub hp.1.1).1).1, hp.2⟩,
            hOv1_21_p.2.2.2.2.2.1 hp⟩)
          ⟨h4hb_cone_open hVt0o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩⟩
          (fun p hp => by
            have hOv := hOv2_12_p.2.2.2.2.2.1 hp
            have hD := (hUt0Sub (hLt0.2.2.2.2.2.2 p hp).2).2
            have hIn2 := hOv2_12_p.2.2.2.2.2.2 p hp
            have hDt2 : (p1p1Coord (O2.modPatch j1) (O2.modPatch j2) p.1, p.2) ∈ opCompModDtgtV2 O1 O2 c.affHom i2 j2 :=
              Rc.P.spec.2.2.2.2.1 ⟨Rc.in_parent (hVtcSub (hVtc0Sub hIn2.1).1), hp.2⟩
            exact ⟨⟨(hPair0.2.2.2.2.2.1 hp).1, hOv.2.1, hOv.2.2.1, hOv.2.2.2.2.1, hDt2.1, hD⟩,
              hPair0.2.2.2.2.2.1 hp, hDt2⟩)
          (fun p hp q1 hMp => by
            rcases hPair0.2.2.2.2.2.2 p hp with ⟨q1', hq1'S, hMp'⟩
            have hInv1 := hc.1.2.2.2.2.2.2.2.2.1 _ _ hMp
            have hInv2 := hc.1.2.2.2.2.2.2.2.2.1 _ _ hMp'
            rcases hInv1 with ⟨r0, hr0s, hr0V, hr0f⟩
            have hSq := h4hb_same_trans hAt1 (h4hb_same_symm hAt1 hr0f)
              (h4hb_mapsTo_eval hAt1 hc.1.2.2.2.2.2.2.2.1.1 hr0V
                (h4hb_mapsTo_congr hAt2 hAt1 hr0s (h4hb_same_refl hAt1 ((hAt1.2.1 _ _).2 (h4hb_same_symm hAt1 hInv2.choose_spec.2.2).1)) hInv2))
            have hqEq : q1 = q1' := by
              have hP := hSky1At.2.1.1 _ _ q1 _ _ q1' hSq
              rcases hP.1 with ⟨_, h1⟩ | ⟨h, _, _⟩
              · rcases hP.2 with ⟨_, h2⟩ | ⟨h, _, _⟩
                · exact Prod.ext h1 h2
                · exact (h rfl).elim
              · exact (h rfl).elim
            rw [hqEq]; exact hOv1_12_p.2.2.2.2.2.2 (q1', p.2) hq1'S)
          0 _ hu_an
      have hEqOn0 : opModEqOn (h1SymbolCone Vt0)
          (O2.modAct x2 j1 (c.kOp i1 j1 (O1.COp i1 i2 i1)) (c.FMod i1 j1 v.val))
          (O2.modAct x2 j1 (c.TOp i1 i2 j1 j2) (O2.tauMod x2 j1 j2 (c.FMod i2 j2 (O1.tauMod 0 i2 i1 v.val)))) :=
        fun r p hp => by rw [← hF_modAct r p hp, hF_cl5 r p hp]
      have h1 := h4hb_germ_restrict (hLiftSub2 b1 Ut _ Lt) hLt0
        (fun z hz => (hUt0Sub hz).1) (fun p hp => ⟨(hVt0Sub hp.1).1, hp.2⟩) ht
        ⟨by simpa [hpt1, h4hb_fin2_eta] using hq0, ht.2⟩ ⟨c.FMod i1 j1 v.val, hf⟩ ⟨c.FMod i1 j1 v.val, hfv0⟩ (fun _ _ _ => rfl)
      have h2 := (h4hb_germ_modAct_firstUnit hMod2 hLt0 ⟨by simpa [hpt1, h4hb_fin2_eta] using hq0, ht.2⟩
        hkC_an hkC_u1 ⟨c.FMod i1 j1 v.val, hfv0⟩).symm
      have h3 := h4hb_germ_restrict hLt0 hLt0 Subset.rfl Subset.rfl
        ⟨by simpa [hpt1, h4hb_fin2_eta] using hq0, ht.2⟩ ⟨by simpa [hpt1, h4hb_fin2_eta] using hq0, ht.2⟩
        ⟨O2.modAct x2 j1 (c.kOp i1 j1 (O1.COp i1 i2 i1)) (c.FMod i1 j1 v.val),
          by simpa using hMod2.2.2.2.2.2.1 j1 Ut0 _ 0 0 _ _ hLt0 hkC_an hfv0⟩
        ⟨O2.modAct x2 j1 (c.TOp i1 i2 j1 j2) (O2.tauMod x2 j1 j2 (c.FMod i2 j2 (O1.tauMod 0 i2 i1 v.val))),
          by simpa using hMod2.2.2.2.2.2.1 j1 Ut0 _ 0 0 _ _ hLt0 hT_an hTau2_an⟩ hEqOn0
      have h4 := h4hb_germ_modAct_firstUnit hMod2 hLt0 ⟨by simpa [hpt1, h4hb_fin2_eta] using hq0, ht.2⟩
        hT_an hT_u1 ⟨O2.tauMod x2 j1 j2 (c.FMod i2 j2 (O1.tauMod 0 i2 i1 v.val)), hTau2_an⟩
      exact h1.trans (h2.trans (h3.trans h4))
    exact h4hb_germ_eq_cast ht1Idx.symm (hLiftSub2 b1 Ut _ Lt) hLt0 ht
      ⟨by simpa [hpt1, h4hb_fin2_eta] using hq0, ht.2⟩
      ⟨c.FMod i1 j1 v.val, hf⟩
      ⟨O2.tauMod x2 j1 j2 (c.FMod i2 j2 (O1.tauMod 0 i2 i1 v.val)), hTau2_an⟩ hCore
  have hCtAng' : h1GermAngularReadV1 (Ct.line t1) x2 (hX2 R.t) pt ht_c_mem
        (Quot.mk _ ⟨Ut, h1SymbolCone Vt, ht1Idx.symm ▸ hLiftSub2 b1 Ut _ Lt, ht, ⟨c.FMod i1 j1 v.val, hf⟩⟩) =
      O2.rootTrans j1 j2 x2 (O2.modPatch j1).1 (O2.modPatch j1).2 pt.1 *
      h1GermAngularReadV1 (Ct.line Rc.t) x2 Rc.target_base (h1RootOpMarkV1 It2 zt2) hpt2_in_Ct
        (Quot.mk _ ⟨Ut_c, h1SymbolCone Vt_c0, Rc.target_index.symm ▸ hLt_c0, hpt2_in_Vtc0,
          ⟨c.FMod i2 j2 (O1.tauMod 0 i2 i1 v.val), hFu_an⟩⟩) := by
    rw [hGermEqT]
    exact h4hb_atlas_angular_cast Ct (hX2 R.t) Rc.target_base ht1Idx Rc.target_index
      hOv2_12_p hLt0 hLt_c0 hVt0_toCt
      (fun p hp => ⟨Rc.in_target (hVtcSub (hVtc0Sub hp.1).1), hp.2⟩)
      (by rw [hpt2M]; exact hw2Eq)
      ⟨by simpa [hpt1, h4hb_fin2_eta] using hq0, ht.2⟩ hpt2_in_Vtc0
      ht_c_mem hpt2_in_Ct ⟨c.FMod i2 j2 (O1.tauMod 0 i2 i1 v.val), hFu_an⟩ hTau2_an
  -- Step 5: Multiply factors and cancel via h4hb_skyFrame_rootTrans + c.affHom unit cocycle!
  rw [hCtAng', hAngRc, hCsAng']
  have hRT1 := (h4hb_skyFrame_rootTrans hO1 hMod1 (hOv1_21_p.2.2.2.2.2.1 (⟨by simpa [h1ProjectiveAngleV1, ps2, h4hb_fin2_eta] using hRcAng0, one_ne_zero⟩ : (ps2, (1 : ℂ)) ∈ h1SymbolCone Vs_c0))).1
  have hRT2 := (h4hb_skyFrame_rootTrans hO2 hMod2 (hOv2_12_p.2.2.2.2.2.1 (⟨by simpa [h1ProjectiveAngleV1, hpt1, h4hb_fin2_eta] using hq0, one_ne_zero⟩ : (pt.1, (1 : ℂ)) ∈ h1SymbolCone Vt0))).1
  rw [hps1Eq] at hRT1; rw [hw2Eq] at hRT2
  let y1_2 := atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i2).1 (O1.modPatch i2).2 ps2) i2
  have hS_ps : AtlasSame O1.OY O1.phiY (i2, y1_2) (i1, y10) :=
    h4hb_same_trans hAt1 (h4hb_same_symm hAt1 (h4hb_in_same_coord hIn2_ps2))
      (h4hb_same_trans hAt1 (hSky1At.1 _ _ ps2 _ _ ps.1 hSamePs_symm) (h4hb_in_same_coord hIn1_ps))
  have hF_ps1 := h4hb_mapsTo_eval hAt2 hc.1.2.2.2.2.2.2.1.1 (hc.2.2.1 _ _ ps.1 i1 hIn1_ps)
    (h4hb_mapsTo_congr hAt1 hAt2 (h4hb_in_same_coord hIn1_ps) (h4hb_in_same_coord hIn1_pt) hMp_R)
  have hF_ps2 := h4hb_mapsTo_eval hAt2 hc.1.2.2.2.2.2.2.1.1 (hc.2.2.1 _ _ ps2 i2 hIn2_ps2)
    (h4hb_mapsTo_congr hAt1 hAt2 (h4hb_in_same_coord hIn2_ps2) (h4hb_in_same_coord hIn2_w2) hMp_Rc)
  have hCocU := (hc.1.2.2.2.2.2.2.2.2.2.2.2.2.1 i2 i1 j2 j1 y1_2 y10
    (hc.2.2.1 _ _ ps2 i2 hIn2_ps2) (hc.2.2.1 _ _ ps.1 i1 hIn1_ps) hS_ps hF_ps2.1 hF_ps1.1).1
  have hF_ps2_eq : atlasCoord O2.phiY (c.affHom.f (i2, y1_2)) j2 =
      atlasCoord O2.phiY (O2.Q x2 (O2.modPatch j2).1 (O2.modPatch j2).2 w2) j2 := hF_ps2.2
  change c.affHom.unit i1 j1 y10 * O1.cY i2 i1 y1_2 =
    O2.cY j2 j1 (atlasCoord O2.phiY (c.affHom.f (i2, y1_2)) j2) * c.affHom.unit i2 j2 y1_2 at hCocU
  rw [hF_ps2_eq] at hCocU
  have hC2_inv : O2.cY j2 j1 (atlasCoord O2.phiY (O2.Q x2 (O2.modPatch j2).1 (O2.modPatch j2).2 w2) j2) * O2.cY j1 j2 y20 = 1 := by
    have hS2_12 : AtlasSame O2.OY O2.phiY (j1, y20) (j2, atlasCoord O2.phiY (O2.Q x2 (O2.modPatch j2).1 (O2.modPatch j2).2 w2) j2) :=
      h4hb_same_trans hAt2 (h4hb_same_symm hAt2 (h4hb_in_same_coord hIn1_pt))
        (h4hb_same_trans hAt2 (hSky2At.1 _ _ pt.1 _ _ w2 hSameW2) (h4hb_in_same_coord hIn2_w2))
    have hCyc := (h4hb_lb hO2).2.2 j1 j2 j1 y20 hS2_12.1 (hAt2.2.2.2.2.1 j1 j2 hS2_12.1)
    rw [hS2_12.2, (h4hb_lb hO2).2.1 j1 y20 ((hAt2.2.1 j1 j2).2 hS2_12.1)] at hCyc
    exact hCyc
  have hSF1_c : O1.skyFrame 0 i1 ps.1 ≠ 0 := (hMod1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i1 (ps.1, 1) ((hMod1.2.1 i1 ps.1 1).mpr ⟨one_ne_zero, hIn1_ps⟩)).2
  have hSF2_c : O1.skyFrame 0 i2 ps2 ≠ 0 := (hMod1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i2 (ps2, 1) ((hMod1.2.1 i2 ps2 1).mpr ⟨one_ne_zero, hIn2_ps2⟩)).2
  have hST2_c : O2.skyFrame x2 j2 w2 ≠ 0 := (hMod2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j2 (w2, 1) ((hMod2.2.1 j2 w2 1).mpr ⟨one_ne_zero, hIn2_w2⟩)).2
  have hu1_ne : c.affHom.unit i1 j1 y10 ≠ 0 := (hc.1.2.2.2.2.2.2.2.2.2.2.2.1 i1 y10 j1 (hc.2.2.1 _ _ ps.1 i1 hIn1_ps) hF_ps1.1).1
  have hu2_ne : c.affHom.unit i2 j2 y1_2 ≠ 0 := (hc.1.2.2.2.2.2.2.2.2.2.2.2.1 i2 y1_2 j2 (hc.2.2.1 _ _ ps2 i2 hIn2_ps2) hF_ps2.1).1
  have hCF_eq : R.contactFactor q = (c.affHom.unit i1 j1 y10)⁻¹ * O2.skyFrame x2 j1 pt.1 / O1.skyFrame 0 i1 ps.1 := by
    have hS1' := (hRef1.2.2.2.2.1.self_of_nhds (O1'.modPatch a1).1 (O1'.modPatch a1).2 ps.1).2 a1
      (((hMod1'.2.1 a1 ps.1 ps.2).mp (Ls.2.2.2.2.2.1 hs)).2)
    have hYeq : atlasCoord O1'.phiY (O1'.Q 0 (O1'.modPatch a1).1 (O1'.modPatch a1).2 ps.1) a1 = y10 := by
      simpa [y10, i1, atlasCoord, hP1a] using (h4hb_same_symm hAt1 hS1'.1).2.symm
    change (hUnit a1 b1 (atlasCoord O1'.phiY (O1'.Q 0 (O1'.modPatch a1).1 (O1'.modPatch a1).2 (R.P.angle q 0, R.P.angle q 1)) a1))⁻¹ *
      O2'.skyFrame x2 b1 (q 0, q 1) / O1'.skyFrame 0 a1 (R.P.angle q 0, R.P.angle q 1) = _
    rw [← hps1, ← hpt1, hYeq, hU'eq a1 b1, hNear1.self_of_nhds.2.2.2.2.2 a1, hNear2.self_of_nhds.2.2.2.2.2 b1]
  have hCF_rc : Rc.contactFactor qc = (c.affHom.unit i2 j2 y1_2)⁻¹ * O2.skyFrame x2 j2 w2 / O1.skyFrame 0 i2 ps2 := by
    rfl
  have hC1_eq : O1'.coneFrame 0 = O1.coneFrame 0 := (h4hb_ref_cone hRef1).2.1 ▸ rfl
  have hC2_eq : O2'.coneFrame (h'.base 0) = O2.coneFrame x2 := (h4hb_ref_cone hRef2).2.1 ▸ rfl
  have hCF_prod : O2.rootTrans j1 j2 x2 (O2.modPatch j1).1 (O2.modPatch j1).2 pt.1 *
      ((O2.coneFrame x2 / O1.coneFrame 0) * Rc.contactFactor qc) *
      O1.rootTrans i2 i1 0 (O1.modPatch i2).1 (O1.modPatch i2).2 ps2 =
      (O2'.coneFrame (h'.base 0) / O1'.coneFrame 0) * R.contactFactor q := by
    rw [hC1_eq, hC2_eq, hCF_eq, hCF_rc, hRT1, hRT2]
    have hRatio : O2.cY j1 j2 y20 * (c.affHom.unit i2 j2 y1_2)⁻¹ * O1.cY i2 i1 y1_2 = (c.affHom.unit i1 j1 y10)⁻¹ := by
      have h1 : O2.cY j1 j2 y20 * O1.cY i2 i1 y1_2 * c.affHom.unit i1 j1 y10 = c.affHom.unit i2 j2 y1_2 := by
        calc O2.cY j1 j2 y20 * O1.cY i2 i1 y1_2 * c.affHom.unit i1 j1 y10
            = O2.cY j1 j2 y20 * (c.affHom.unit i1 j1 y10 * O1.cY i2 i1 y1_2) := by ring
          _ = O2.cY j1 j2 y20 * (O2.cY j2 j1 (atlasCoord O2.phiY (O2.Q x2 (O2.modPatch j2).1 (O2.modPatch j2).2 w2) j2) *
                c.affHom.unit i2 j2 y1_2) := by rw [hCocU]
          _ = (O2.cY j2 j1 (atlasCoord O2.phiY (O2.Q x2 (O2.modPatch j2).1 (O2.modPatch j2).2 w2) j2) * O2.cY j1 j2 y20) *
                c.affHom.unit i2 j2 y1_2 := by ring
          _ = c.affHom.unit i2 j2 y1_2 := by rw [hC2_inv, one_mul]
      field_simp [hu1_ne, hu2_ne]; linear_combination h1
    change (O2.cY j1 j2 y20 * O2.skyFrame x2 j1 pt.1 / O2.skyFrame x2 j2 w2) *
        (O2.coneFrame x2 / O1.coneFrame 0 * ((c.affHom.unit i2 j2 y1_2)⁻¹ * O2.skyFrame x2 j2 w2 / O1.skyFrame 0 i2 ps2)) *
        (O1.cY i2 i1 y1_2 * O1.skyFrame 0 i2 ps2 / O1.skyFrame 0 i1 ps.1) =
        O2.coneFrame x2 / O1.coneFrame 0 * ((c.affHom.unit i1 j1 y10)⁻¹ * O2.skyFrame x2 j1 pt.1 / O1.skyFrame 0 i1 ps.1)
    calc (O2.cY j1 j2 y20 * O2.skyFrame x2 j1 pt.1 / O2.skyFrame x2 j2 w2) *
          (O2.coneFrame x2 / O1.coneFrame 0 * ((c.affHom.unit i2 j2 y1_2)⁻¹ * O2.skyFrame x2 j2 w2 / O1.skyFrame 0 i2 ps2)) *
          (O1.cY i2 i1 y1_2 * O1.skyFrame 0 i2 ps2 / O1.skyFrame 0 i1 ps.1)
        = O2.coneFrame x2 / O1.coneFrame 0 *
          (((O2.cY j1 j2 y20 * (c.affHom.unit i2 j2 y1_2)⁻¹ * O1.cY i2 i1 y1_2) * O2.skyFrame x2 j1 pt.1 / O1.skyFrame 0 i1 ps.1) *
          (O2.skyFrame x2 j2 w2 / O2.skyFrame x2 j2 w2) * (O1.skyFrame 0 i2 ps2 / O1.skyFrame 0 i2 ps2)) := by ring
      _ = O2.coneFrame x2 / O1.coneFrame 0 * ((c.affHom.unit i1 j1 y10)⁻¹ * O2.skyFrame x2 j1 pt.1 / O1.skyFrame 0 i1 ps.1) := by
          rw [hRatio, div_self hST2_c, div_self hSF2_c, mul_one, mul_one]
  rw [← hCF_prod]; ring

/-! ### 3. Master Finite-Refinement Restriction (`h4hb_restrict_rooted`), Part (1a), and Part (1b-converse) -/

private lemma h4hb_restrict_rooted {Lam : ℂ} {ι κ α β α₁ β₁ : Type}
    [Fintype α] [Fintype β] [Fintype α₁] [Fintype β₁]
    (hA1 : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hDesc : T_h_4c2c_refinement_op_module_descent_v1)
    (hRefSlice : T_h_1_refined_slit_root_slice_v1)
    (hGluing : T_h_4c2c_fixed_slice_designated_root_gluing_v1)
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1' : IndependentOperatorTuple α} {O2' : IndependentOperatorTuple β}
    {ref1 : α → ι} {ref2 : β → κ}
    {h_from1 : CalibratedAffineHom α ι} {h_to2 : CalibratedAffineHom κ β}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {c : OpPhysicalComparison ι κ}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) rs)
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O2)
      (fun _ => c.affHom.base 0) rt)
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1' : IsIndependentOperatorObjectV2 Lam O1') (hO2' : IsIndependentOperatorObjectV2 Lam O2')
    (hRef1 : IsOpFiniteRefinementV2 O1 O1' ref1) (hRef2 : IsOpFiniteRefinementV2 O2 O2' ref2)
    (hSky1 : h4HasLocalSkyModuleDataV1 O1 0) (hSky2 : h4HasLocalSkyModuleDataV1 O2 (c.affHom.base 0))
    (hSky1' : h4HasLocalSkyModuleDataV1 O1' 0) (hSky2' : h4HasLocalSkyModuleDataV1 O2' (c.affHom.base 0))
    (hNear1 : h4IsOpRefinementNear O1 O1' ref1 0) (hNear2 : h4IsOpRefinementNear O2 O2' ref2 (c.affHom.base 0))
    (hFromB : h_from1.base = id) (hFromV : h_from1.Vsrc = O1'.UY)
    (hFromF : h_from1.f = fun p => (ref1 p.1, p.2))
    (hFromC : IsCalibratedAffineComparison (opToCalibratedAffine O1') (opToCalibratedAffine O1) h_from1)
    (hToB : h_to2.base = id) (hToV : h_to2.Vtgt = O2'.UY)
    (hToI : h_to2.fInv = fun p => (ref2 p.1, p.2))
    (hToC : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2') h_to2)
    (hToCov : ∀ a b z j, AtlasInChart O2.OY (O2.Q (c.affHom.base 0) a b z) j →
      atlasCoord O2.phiY (O2.Q (c.affHom.base 0) a b z) j ∈ h_to2.Vsrc j)
    (hSubSrc : ∀ a, O1'.UY a ⊆ c.affHom.Vsrc (ref1 a))
    (hStdS : h4RootSliceStandardAtV1 Cs) (hStdT : h4RootSliceStandardAtV1 Ct)
    (hKeepS : ∀ a q, ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a → rs 0 (ref1 a) q)
    (hKeepT : ∀ b q, ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom (c.affHom.base 0) b → rt (c.affHom.base 0) (ref2 b) q)
    (hFlatS : Cs.flat 0 ((false, false), false) f1CalibratedConePt = O1.coneFrame 0)
    (hFlatT : Ct.flat (c.affHom.base 0) ((false, false), false) f1CalibratedConePt = O2.coneFrame (c.affHom.base 0))
    (hc : IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c Cs Ct) :
    ∃ (c' : OpPhysicalComparison α β) (γ δ : Type) (fγ : Fintype γ) (fδ : Fintype δ),
      ∃ (Cs' : @H1SlitProjectiveCalibrationAtlasV1 _ _ γ _ _ fγ (fun _ => O1') (fun _ => (0 : MPt))
          (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a))
        (Ct' : @H1SlitProjectiveCalibrationAtlasV1 _ _ δ _ _ fδ (fun _ => O2') (fun _ => c.affHom.base 0)
          (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom (c.affHom.base 0) b))
        (old1 : γ → α₁) (old2 : δ → β₁) (hc'0 : c'.affHom.base 0 = c.affHom.base 0),
        c'.affHom.base = c.affHom.base ∧
        c'.spin = c.spin ∧
        (∀ a b, c'.kOp a b = c.kOp (ref1 a) (ref2 b)) ∧
        (∀ a1 a2 b1 b2, c'.TOp a1 a2 b1 b2 = c.TOp (ref1 a1) (ref1 a2) (ref2 b1) (ref2 b2)) ∧
        (∀ a b, c'.FMod a b = c.FMod (ref1 a) (ref2 b)) ∧
        CalibratedAffinePhysicalArrowGermEq
          (opToCalibratedAffine O1') (opToCalibratedAffine O2')
          (c'.affHom, c'.spin)
          (h4CompAffHom (opToCalibratedAffine O2)
            (h4CompAffHom (opToCalibratedAffine O1) h_from1 c.affHom) h_to2, c.spin) ∧
        @h4SameOriginalRootSliceV1 _ _ _ _ _ fγ _ _ _ _ _ _ Cs Cs' old1 ∧
        (∀ a, Cs.index (old1 a) = ref1 (Cs'.index a)) ∧
        (∀ s, Cs'.flat s = Cs.flat 0) ∧
        (∀ b, Ct.index (old2 b) = ref2 (Ct'.index b)) ∧
        (∀ b, c.affHom.base 0 ∈ Ct.X (old2 b) ∧ Ct'.V b ⊆ Ct.V (old2 b)) ∧
        (∀ b s, Ct'.standard b s = Ct.standard (old2 b) (c.affHom.base 0)) ∧
        (∀ s, Ct'.flat s = Ct.flat (c.affHom.base 0)) ∧
        (∀ b s q, (Ct'.line b).frame.relativeSquare (s, q) = (Ct.line (old2 b)).frame.relativeSquare (c.affHom.base 0, q)) ∧
        (∀ b s, (Ct'.line b).frame.baseFrame s = (Ct.line (old2 b)).frame.baseFrame (c.affHom.base 0)) ∧
        (∀ b s (hs : s ∈ Ct'.X b) p (hp : p ∈ h1SymbolCone (Ct'.V b)),
          ∃ (hs₀ : c.affHom.base 0 ∈ Ct.X (old2 b)) (hp₀ : p ∈ h1SymbolCone (Ct.V (old2 b)))
            (e : H1RootGermV1 O2' (c.affHom.base 0) (Ct'.index b) p ≃ H1RootGermV1 O2 (c.affHom.base 0) (Ct.index (old2 b)) p),
            (∀ v, h1GermAngularReadV1 (Ct'.line b) s hs p hp v =
              h1GermAngularReadV1 (Ct.line (old2 b)) (c.affHom.base 0) hs₀ p hp₀ (e v)) ∧
            (∀ v : H1RootGermRepV1 O2' (c.affHom.base 0) (Ct'.index b) p,
              ∃ L : OpModDomLiftsInto O2 (c.affHom.base 0) (Ct.index (old2 b)) v.U v.W,
                e (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, L, v.at_point, v.rep⟩) ∧
            ∀ v : H1RootGermRepV1 O2 (c.affHom.base 0) (Ct.index (old2 b)) p,
              let U := v.U ∩ O2'.UOp (Ct'.index b)
              let W := v.W ∩ O2'.modDom (c.affHom.base 0) (Ct'.index b)
              ∃ (L : OpModDomLiftsInto O2' (c.affHom.base 0) (Ct'.index b) U W) (hW : p ∈ W)
                (hv : opModIsAnalytic 0 W v.rep.val),
                e.symm (Quot.mk _ v) = Quot.mk _ ⟨U, W, L, hW, ⟨v.rep.val, hv⟩⟩) ∧
        @IsRootedOpPhysicalComparisonV1 _ _ _ _ fγ fδ O1' O2' rho E phi psi c' _ _ Cs' (hc'0.symm ▸ Ct') := by
  let x2 : MPt := c.affHom.base 0
  have hAt1 := h4hb_at hO1; have hAt2 := h4hb_at hO2; have hAt1' := h4hb_at hO1'; have hAt2' := h4hb_at hO2'
  have hMod1 := h4hb_mod0 hO1; have hMod2 := hc.2.1
  have hMod1' := h4hb_mod0 hO1'
  have hMod2' : OpIsLocallyStandardModuleAtV2 O2' x2 := (hSky2'.choose_spec.2.2.2 x2 (mem_of_mem_nhds hSky2'.choose_spec.1)).2.2
  have hSky1At : IsSkyAt O1.OY O1.phiY O1.alphaY O1.cY O1.Q 0 :=
    (hSky1.choose_spec.2.2.2 0 (mem_of_mem_nhds hSky1.choose_spec.1)).1
  have hSky2At : IsSkyAt O2.OY O2.phiY O2.alphaY O2.cY O2.Q x2 :=
    (hSky2.choose_spec.2.2.2 x2 (mem_of_mem_nhds hSky2.choose_spec.1)).1
  rcases hc.2.2.2.2.2.2.2.2.2.2 with ⟨cover_c, hCov_c, hMark_c⟩
  have hInvSky_c : ∀ a b z, ∃ a' b' z', AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY c.affHom.Vtgt c.affHom.fInv
      (O2.Q x2 a b z) (O1.Q 0 a' b' z') := by
    intro a b z
    rcases hCov_c a b z with ⟨R, _, w, hSameW, hwWin⟩
    have hMp := (R.P.spec.2.2.2.2.2.2.2.1 ![w.1, w.2] (R.in_parent hwWin)).2.2
    have hSameQ := hSky2At.1 a b z (O2.modPatch R.P.j).1 (O2.modPatch R.P.j).2 w hSameW
    exact ⟨(O1.modPatch R.P.i).1, (O1.modPatch R.P.i).2,
      (R.P.angle ![w.1, w.2] 0, R.P.angle ![w.1, w.2] 1),
      hc.1.2.2.2.2.2.2.2.2.1 _ _ (h4hb_mapsTo_congr hAt1 hAt2
        (h4hb_same_refl hAt1 ((hAt1.2.1 _ _).2 hMp.choose_spec.1.1)) (h4hb_same_symm hAt2 hSameQ) hMp)⟩
  rcases hA1.2.2.2.2.2.2 hO1 hO2 hO1' hO2' hRef1 hRef2 hSky2 hSky1' hSky2' hNear1 hNear2
    hFromB hFromV hFromF hFromC hToB hToV hToI hToC hToCov hc.1 hc.2.2.1 (fun a b z j hj => (hc.2.2.2.1 a b z j hj).1)
    hInvSky_c with ⟨h'0, hB', hV1sub, hV2sub, hF'proj, hG'proj, hMapsProj, hU'eq, hArr', hAllSrc', hAllTgt', hGerm'⟩
  let h' : CalibratedAffineHom α β :=
    { base := c.affHom.base, Vsrc := h'0.Vsrc, Vtgt := h'0.Vtgt, f := h'0.f, fInv := h'0.fInv,
      unit := h'0.unit, shift := h'0.shift }
  have hh' : h' = h'0 := by cases h'0; cases hB'; rfl
  rw [← hh'] at hV1sub hV2sub hF'proj hG'proj hMapsProj hU'eq hArr' hAllSrc' hAllTgt' hGerm'
  let c' : OpPhysicalComparison α β :=
    { affHom := h', spin := c.spin,
      kOp := fun a b => c.kOp (ref1 a) (ref2 b),
      TOp := fun a1 a2 b1 b2 => c.TOp (ref1 a1) (ref1 a2) (ref2 b1) (ref2 b2),
      FMod := fun a b => c.FMod (ref1 a) (ref2 b) }
  have hRefSame1 : ∀ p q : α × P9Pt, AtlasSame O1'.OY O1'.phiY p q →
      AtlasSame O1.OY O1.phiY (ref1 p.1, p.2) (ref1 q.1, q.2) :=
    fun p q hs => ⟨(hRef1.2.1 p.1 q.1).1 hs.1, by rw [← (hRef1.2.2.2.2.2.2.1 p.1 q.1 p.2 hs.1).1]; exact hs.2⟩
  have hRefSame2 : ∀ p q : β × P9Pt, AtlasSame O2'.OY O2'.phiY p q →
      AtlasSame O2.OY O2.phiY (ref2 p.1, p.2) (ref2 q.1, q.2) :=
    fun p q hs => ⟨(hRef2.2.1 p.1 q.1).1 hs.1, by rw [← (hRef2.2.2.2.2.2.2.1 p.1 q.1 p.2 hs.1).1]; exact hs.2⟩
  have hDtgtSub : ∀ a b q, q ∈ opCompDtgt O1' O2' h' a b →
      q ∈ opCompDtgt O1 O2 c.affHom (ref1 a) (ref2 b) ∧
      opCompPhaseMap O1' h' a b q = opCompPhaseMap O1 c.affHom (ref1 a) (ref2 b) q := by
    intro a b q ⟨hqU, hqVt, hqIn, hqPh⟩
    have hSame := h4hb_same_trans hAt1 (hG'proj b (f1PhaseToContact q) hqVt) (hRefSame1 _ _ (h4hb_in_same_coord hqIn))
    have hSameEq : atlasCoord O1.phiY (c.affHom.fInv (ref2 b, f1PhaseToContact q)) (ref1 a) =
        atlasCoord O1'.phiY (h'.fInv (b, f1PhaseToContact q)) a := hSame.2
    have hPhEq : opCompPhaseMap O1' h' a b q = opCompPhaseMap O1 c.affHom (ref1 a) (ref2 b) q := by
      simp only [opCompPhaseMap, hU'eq a b, hSameEq]
    exact ⟨⟨(hRef2.1 b).2.2 hqU, (hV2sub b hqVt).2, hSame.1, hPhEq ▸ (hRef1.1 a).2.2 hqPh⟩, hPhEq⟩
  have hDovSub : ∀ a1 a2 b1 b2 q, q ∈ opCompDov O1' O2' h' a1 a2 b1 b2 →
      q ∈ opCompDov O1 O2 c.affHom (ref1 a1) (ref1 a2) (ref2 b1) (ref2 b2) ∧
      f1ContactSymplect (O2'.phiY b1 b2) (O2'.cY b1 b2) q =
        f1ContactSymplect (O2.phiY (ref2 b1) (ref2 b2)) (O2.cY (ref2 b1) (ref2 b2)) q := by
    intro a1 a2 b1 b2 q ⟨hqO, hy1, hy2, hi1, hi2, hPh1, hPh2⟩
    have hyO2' : f1PhaseToContact q ∈ O2'.OY b1 b2 := (h4hb_oop hO2' b1 b2).1 hqO
    have hEq1 := hRef2.2.2.2.2.2.2.1 b1 b2 (f1PhaseToContact q) hyO2'
    have hSympEq : f1ContactSymplect (O2'.phiY b1 b2) (O2'.cY b1 b2) q =
        f1ContactSymplect (O2.phiY (ref2 b1) (ref2 b2)) (O2.cY (ref2 b1) (ref2 b2)) q := by
      simp only [f1ContactSymplect, hEq1.1, hEq1.2.1]
    have hS1 := h4hb_same_trans hAt1 (hG'proj b1 _ hy1) (hRefSame1 _ _ (h4hb_in_same_coord hi1))
    have hS2 := h4hb_same_trans hAt1 (hG'proj b2 _ hy2) (hRefSame1 _ _ (h4hb_in_same_coord hi2))
    have hS1Eq : atlasCoord O1.phiY (c.affHom.fInv (ref2 b1, f1PhaseToContact q)) (ref1 a1) =
        atlasCoord O1'.phiY (h'.fInv (b1, f1PhaseToContact q)) a1 := hS1.2
    have hS2Eq : atlasCoord O1.phiY (c.affHom.fInv (ref2 b2, O2'.phiY b1 b2 (f1PhaseToContact q))) (ref1 a2) =
        atlasCoord O1'.phiY (h'.fInv (b2, O2'.phiY b1 b2 (f1PhaseToContact q))) a2 := hS2.2
    have hPh1Eq : opCompPhaseMap O1' h' a1 b1 q = opCompPhaseMap O1 c.affHom (ref1 a1) (ref2 b1) q := by
      simp only [opCompPhaseMap, hU'eq a1 b1, hS1Eq]
    have hPh2Eq : opCompPhaseMap O1' h' a2 b2 (f1ContactSymplect (O2'.phiY b1 b2) (O2'.cY b1 b2) q) =
        opCompPhaseMap O1 c.affHom (ref1 a2) (ref2 b2)
          (f1ContactSymplect (O2.phiY (ref2 b1) (ref2 b2)) (O2.cY (ref2 b1) (ref2 b2)) q) := by
      rw [hSympEq]
      have hy2_eq : f1PhaseToContact (f1ContactSymplect (O2.phiY (ref2 b1) (ref2 b2)) (O2.cY (ref2 b1) (ref2 b2)) q) =
          O2'.phiY b1 b2 (f1PhaseToContact q) := by
        rw [← hSympEq]
        exact h4hb_symp_p2c (h4hb_c_ne hAt2' (h4hb_lb hO2') hyO2') ((h4hb_uop hO2' b1).1 ((hO2'.1.2.1 b1 b2).2.2 hqO))
      simp only [opCompPhaseMap, hU'eq a2 b2, hy2_eq, hS2Eq]
    refine ⟨⟨(hRef2.2.1 b1 b2).2 hqO, (hV2sub b1 hy1).2,
      by rw [← hEq1.1]; exact (hV2sub b2 hy2).2,
      hS1.1, by rw [← hEq1.1]; exact hS2.1,
      hPh1Eq ▸ (hRef1.2.1 a1 a2).2 hPh1, hPh2Eq ▸ (hRef1.1 a2).2.2 hPh2⟩, hSympEq⟩
  have hD3Sub : ∀ a1 a2 a3 b1 b2 b3 q, q ∈ opCompD3 O1' O2' h' a1 a2 a3 b1 b2 b3 →
      q ∈ opCompD3 O1 O2 c.affHom (ref1 a1) (ref1 a2) (ref1 a3) (ref2 b1) (ref2 b2) (ref2 b3) := by
    intro a1 a2 a3 b1 b2 b3 q ⟨hq3, hy1, hy2, hy3, hi1, hi2, hi3, hPh1⟩
    have hy12 : f1PhaseToContact q ∈ O2'.OY b1 b2 := (h4hb_oop hO2' b1 b2).1 ((hO2'.1.2.2.1 b1 b2 b3).2.2.1 hq3)
    have hy13 : f1PhaseToContact q ∈ O2'.OY b1 b3 := (h4hb_oop hO2' b1 b3).1 ((hO2'.1.2.2.1 b1 b2 b3).2.2.2 hq3)
    have hS1 := h4hb_same_trans hAt1 (hG'proj b1 _ hy1) (hRefSame1 _ _ (h4hb_in_same_coord hi1))
    have hS2 := h4hb_same_trans hAt1 (hG'proj b2 _ hy2) (hRefSame1 _ _ (h4hb_in_same_coord hi2))
    have hS3 := h4hb_same_trans hAt1 (hG'proj b3 _ hy3) (hRefSame1 _ _ (h4hb_in_same_coord hi3))
    have hS1Eq : atlasCoord O1.phiY (c.affHom.fInv (ref2 b1, f1PhaseToContact q)) (ref1 a1) =
        atlasCoord O1'.phiY (h'.fInv (b1, f1PhaseToContact q)) a1 := hS1.2
    have hPh1Eq : opCompPhaseMap O1' h' a1 b1 q = opCompPhaseMap O1 c.affHom (ref1 a1) (ref2 b1) q := by
      simp only [opCompPhaseMap, hU'eq a1 b1, hS1Eq]
    exact ⟨hRef2.2.2.1 b1 b2 b3 hq3, (hV2sub b1 hy1).2,
      by rw [← (hRef2.2.2.2.2.2.2.1 b1 b2 _ hy12).1]; exact (hV2sub b2 hy2).2,
      by rw [← (hRef2.2.2.2.2.2.2.1 b1 b3 _ hy13).1]; exact (hV2sub b3 hy3).2,
      hS1.1, by rw [← (hRef2.2.2.2.2.2.2.1 b1 b2 _ hy12).1]; exact hS2.1,
      by rw [← (hRef2.2.2.2.2.2.2.1 b1 b3 _ hy13).1]; exact hS3.1,
      hPh1Eq ▸ hRef1.2.2.1 a1 a2 a3 hPh1⟩
  have hModPairSub : ∀ a b Ws Wt, OpCompModPair O1' O2' h' a b Ws Wt →
      OpCompModPair O1 O2 c.affHom (ref1 a) (ref2 b) Ws Wt := by
    intro a b Ws Wt ⟨hWso, hWsc, hWss, hWto, hWtc, hWts, hWmap⟩
    have hP1 := (hRef1.1 a).1; have hP2 := (hRef2.1 b).1
    have hDtgtMod : ∀ pt, pt ∈ opCompModDtgt O1' O2' h' a b →
        pt ∈ opCompModDtgt O1 O2 c.affHom (ref1 a) (ref2 b) := fun pt ⟨hm, hi, hph⟩ => by
      have hS2 := (hNear2.self_of_nhds.1 (O2'.modPatch b).1 (O2'.modPatch b).2 pt.1).2 b hi
      have hIn2 : AtlasInChart O2.OY (O2.Q x2 (O2.modPatch (ref2 b)).1 (O2.modPatch (ref2 b)).2 pt.1) (ref2 b) := by
        rw [← hP2]; exact (h4hb_same_symm hAt2 hS2.1).1
      have hEq2 : atlasCoord O2.phiY (O2.Q x2 (O2.modPatch (ref2 b)).1 (O2.modPatch (ref2 b)).2 pt.1) (ref2 b) =
          atlasCoord O2'.phiY (O2'.Q x2 (O2'.modPatch b).1 (O2'.modPatch b).2 pt.1) b := by
        simpa [atlasCoord, x2, hP2] using (h4hb_same_symm hAt2 hS2.1).2
      exact ⟨hNear2.self_of_nhds.2.2.1 b hm, hIn2, by rw [hEq2]; exact (hDtgtSub a b _ hph).1⟩
    have hDsrcMod : ∀ pt, pt ∈ opCompModDsrc O1' O2' h' a b →
        pt ∈ opCompModDsrc O1 O2 c.affHom (ref1 a) (ref2 b) := fun pt ⟨hm, hi, hyV, hjIn, hph⟩ => by
      have hS1 := (hRef1.2.2.2.2.1.self_of_nhds (O1'.modPatch a).1 (O1'.modPatch a).2 pt.1).2 a hi
      have hIn1 : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch (ref1 a)).1 (O1.modPatch (ref1 a)).2 pt.1) (ref1 a) := by
        rw [← hP1]; exact (h4hb_same_symm hAt1 hS1.1).1
      have hEq1 : atlasCoord O1.phiY (O1.Q 0 (O1.modPatch (ref1 a)).1 (O1.modPatch (ref1 a)).2 pt.1) (ref1 a) =
          atlasCoord O1'.phiY (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 pt.1) a := by
        simpa [atlasCoord, hP1] using (h4hb_same_symm hAt1 hS1.1).2
      have hSb := h4hb_same_trans hAt2 (hF'proj a _ hyV) (hRefSame2 _ _ (h4hb_in_same_coord hjIn))
      have hSbEq : atlasCoord O2.phiY (c.affHom.f (ref1 a, atlasCoord O1'.phiY (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 pt.1) a)) (ref2 b) =
          atlasCoord O2'.phiY (h'.f (a, atlasCoord O1'.phiY (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 pt.1) a)) b := hSb.2
      refine ⟨hNear1.self_of_nhds.2.2.1 a hm, hIn1, by rw [hEq1]; exact (hV1sub a hyV).2,
        by rw [hEq1]; exact hSb.1, ?_⟩
      rw [hEq1, hSbEq]; exact (hDtgtSub a b _ (by simpa [hU'eq a b] using hph)).1
    have hMapsMod : ∀ q1 q2, AtlasMapsTo O1'.OY O1'.phiY O2'.OY O2'.phiY h'.Vsrc h'.f
        (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 q1) (O2'.Q x2 (O2'.modPatch b).1 (O2'.modPatch b).2 q2) →
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c.affHom.Vsrc c.affHom.f
        (O1.Q 0 (O1.modPatch (ref1 a)).1 (O1.modPatch (ref1 a)).2 q1)
        (O2.Q x2 (O2.modPatch (ref2 b)).1 (O2.modPatch (ref2 b)).2 q2) := fun q1 q2 hMp => by
      rcases (hRef1.2.2.2.2.1.self_of_nhds (O1'.modPatch a).1 (O1'.modPatch a).2 q1).1 with ⟨a0, ha0, hSa0⟩
      rcases (hNear2.self_of_nhds.1 (O2'.modPatch b).1 (O2'.modPatch b).2 q2).1 with ⟨b0, hb0, hSb0⟩
      have hMp' := hMapsProj _ _ (h4hb_mapsTo_congr hAt1' hAt2' (h4hb_in_same_coord ha0) (h4hb_in_same_coord hb0) hMp)
      rw [← hP1, ← hP2]; exact h4hb_mapsTo_congr hAt1 hAt2 hSa0 hSb0 hMp'
    refine ⟨hWso, hWsc, fun pt hpt => ?_, hWto, hWtc, fun pt hpt => ?_, fun pt hpt => ?_⟩
    · rcases hWss hpt with ⟨h1, q', hq', hMp⟩; exact ⟨hDsrcMod pt h1, q', hDtgtMod _ hq', hMapsMod pt.1 q' hMp⟩
    · rcases hWts hpt with ⟨h1, q, hq, hMp⟩; exact ⟨hDtgtMod pt h1, q, hDsrcMod _ hq, hMapsMod q pt.1 hMp⟩
    · rcases hWmap pt hpt with ⟨q, hq, hMp⟩; exact ⟨q, hq, hMapsMod q pt.1 hMp⟩
  have hBiPairSub : ∀ a b Ws Wt, OpCompModBiPair O1' O2' h' a b Ws Wt →
      OpCompModBiPair O1 O2 c.affHom (ref1 a) (ref2 b) Ws Wt := by
    intro a b Ws Wt ⟨hP, hRev⟩
    have hP1 := (hRef1.1 a).1; have hP2 := (hRef2.1 b).1
    refine ⟨hModPairSub a b Ws Wt hP, fun pt hpt => ?_⟩
    rcases hRev pt hpt with ⟨q', hq', hMp⟩
    rcases (hRef1.2.2.2.2.1.self_of_nhds (O1'.modPatch a).1 (O1'.modPatch a).2 pt.1).1 with ⟨a0, ha0, hSa0⟩
    rcases (hNear2.self_of_nhds.1 (O2'.modPatch b).1 (O2'.modPatch b).2 q').1 with ⟨b0, hb0, hSb0⟩
    have hMp' := hMapsProj _ _ (h4hb_mapsTo_congr hAt1' hAt2' (h4hb_in_same_coord ha0) (h4hb_in_same_coord hb0) hMp)
    exact ⟨q', hq', by rw [← hP1, ← hP2]; exact h4hb_mapsTo_congr hAt1 hAt2 hSa0 hSb0 hMp'⟩
  have hLiftSub1 : ∀ a U W, OpModDomLiftsInto O1' 0 a U W → OpModDomLiftsInto O1 0 (ref1 a) U W := by
    intro a U W ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have hP1 := (hRef1.1 a).1
    refine ⟨h1, h2, h3.trans (hRef1.1 a).2.2, h4, h5, h6.trans (hNear1.self_of_nhds.2.2.1 a), fun pt hpt => ?_⟩
    have hS := (hRef1.2.2.2.2.1.self_of_nhds (O1'.modPatch a).1 (O1'.modPatch a).2 pt.1).2 a (h7 pt hpt).1
    have hEq : atlasCoord O1.phiY (O1.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 pt.1) (ref1 a) =
        atlasCoord O1'.phiY (O1'.Q 0 (O1'.modPatch a).1 (O1'.modPatch a).2 pt.1) a := (h4hb_same_symm hAt1 hS.1).2
    rw [← hP1]
    exact ⟨(h4hb_same_symm hAt1 hS.1).1, by rw [hEq]; exact (h7 pt hpt).2⟩
  have hLiftSub2 : ∀ b U W, OpModDomLiftsInto O2' x2 b U W → OpModDomLiftsInto O2 x2 (ref2 b) U W := by
    intro b U W ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have hP2 := (hRef2.1 b).1
    refine ⟨h1, h2, h3.trans (hRef2.1 b).2.2, h4, h5, h6.trans (hNear2.self_of_nhds.2.2.1 b), fun pt hpt => ?_⟩
    have hS := (hNear2.self_of_nhds.1 (O2'.modPatch b).1 (O2'.modPatch b).2 pt.1).2 b (h7 pt hpt).1
    have hEq : atlasCoord O2.phiY (O2.Q x2 (O2'.modPatch b).1 (O2'.modPatch b).2 pt.1) (ref2 b) =
        atlasCoord O2'.phiY (O2'.Q x2 (O2'.modPatch b).1 (O2'.modPatch b).2 pt.1) b := (h4hb_same_symm hAt2 hS.1).2
    rw [← hP2]
    exact ⟨(h4hb_same_symm hAt2 hS.1).1, by rw [hEq]; exact (h7 pt hpt).2⟩
  have hC1' : ∀ a b, f1IsSheafLocalOpMap (O1'.UOp a) (opCompDtgt O1' O2' h' a b) (c'.kOp a b) (opCompPhaseMap O1' h' a b) :=
    fun a b Vs Vt hVso hVsc hVsSub hVto hVtc hVtSub hMap => by
      have hL := hc.2.2.2.2.1 (ref1 a) (ref2 b) Vs Vt hVso hVsc (hVsSub.trans (hRef1.1 a).2.2)
        hVto hVtc (fun q hq => (hDtgtSub a b q (hVtSub hq)).1)
        (fun q hq => by rw [← (hDtgtSub a b q (hVtSub hq)).2]; exact hMap hq)
      exact ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1,
        fun m P hP => ⟨(hL.2.2.2.2.1 m P hP).1, fun q hq => by dsimp only; rw [(hDtgtSub a b q (hVtSub hq)).2]; exact (hL.2.2.2.2.1 m P hP).2 q hq⟩,
        hL.2.2.2.2.2.1, hL.2.2.2.2.2.2⟩
  have hC2' := hDesc.1 hO1 hO2 hO1' hO2' hRef1 hRef2 hc hG'proj hU'eq hArr' hDtgtSub hDovSub hC1'
  have hC3' := hDesc.2.1 hO1 hO2 hO1' hO2' hRef1 hRef2 hSubSrc hc hV2sub hG'proj hU'eq hArr' hD3Sub hC1'
  -- Clause (4): FMod sheaf-local analyticity, inverse, and modAct intertwining.
  have hC4' : ∀ a b,
      (∀ Ws Wt, OpCompModPair O1' O2' h' a b Ws Wt →
        (∀ d m1 m2, opModIsAnalytic d Ws m1 → opModIsAnalytic d Ws m2 → opModEqOn Ws m1 m2 →
          opModEqOn Wt (c'.FMod a b m1) (c'.FMod a b m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d Ws m1 → opModIsAnalytic d Ws m2 →
          opModEqOn Wt (c'.FMod a b (opModAdd m1 m2)) (opModAdd (c'.FMod a b m1) (c'.FMod a b m2))) ∧
        (∀ d (c0 : ℂ) v, opModIsAnalytic d Ws v →
          opModEqOn Wt (c'.FMod a b (opModSmul c0 v)) (opModSmul c0 (c'.FMod a b v))) ∧
        (∀ d v, opModIsAnalytic d Ws v → opModIsAnalytic d Wt (c'.FMod a b v))) ∧
      (∃ inv : OpModSec → OpModSec,
        ∀ Ws Wt, OpCompModBiPair O1' O2' h' a b Ws Wt →
          (∀ d m1 m2, opModIsAnalytic d Wt m1 → opModIsAnalytic d Wt m2 → opModEqOn Wt m1 m2 →
            opModEqOn Ws (inv m1) (inv m2)) ∧
          (∀ d m1 m2, opModIsAnalytic d Wt m1 → opModIsAnalytic d Wt m2 →
            opModEqOn Ws (inv (opModAdd m1 m2)) (opModAdd (inv m1) (inv m2))) ∧
          (∀ d (c0 : ℂ) v, opModIsAnalytic d Wt v →
            opModEqOn Ws (inv (opModSmul c0 v)) (opModSmul c0 (inv v))) ∧
          (∀ d v, opModIsAnalytic d Wt v → opModIsAnalytic d Ws (inv v)) ∧
          (∀ d v, opModIsAnalytic d Ws v → opModEqOn Ws (inv (c'.FMod a b v)) v) ∧
          (∀ d v, opModIsAnalytic d Wt v → opModEqOn Wt (c'.FMod a b (inv v)) v)) ∧
      (∀ Us Ut Ws Wt, OpCompModPair O1' O2' h' a b Ws Wt →
        OpModDomLiftsInto O1' 0 a Us Ws → OpModDomLiftsInto O2' x2 b Ut Wt →
        Ut ⊆ opCompDtgt O1' O2' h' a b → Set.MapsTo (opCompPhaseMap O1' h' a b) Ut Us →
        ∀ m d P v, f1ZIsAnalytic m Us P → opModIsAnalytic d Ws v →
          opModEqOn Wt (c'.FMod a b (O1'.modAct 0 a P v)) (O2'.modAct x2 b (c'.kOp a b P) (c'.FMod a b v))) := by
    intro a b
    have h4c := hc.2.2.2.2.2.2.2.1 (ref1 a) (ref2 b)
    refine ⟨fun Ws Wt hP => h4c.1 Ws Wt (hModPairSub a b Ws Wt hP),
      let ⟨inv, hInv⟩ := h4c.2.1; ⟨inv, fun Ws Wt hB => hInv Ws Wt (hBiPairSub a b Ws Wt hB)⟩,
      fun Us Ut Ws Wt hP hLs hLt hUt hMap m d P v hPan hv => ?_⟩
    have hP_c := hModPairSub a b Ws Wt hP
    have hLs_c := hLiftSub1 a Us Ws hLs
    have hLt_c := hLiftSub2 b Ut Wt hLt
    have hAct1_eq : opModEqOn Ws (O1'.modAct 0 a P v) (O1.modAct 0 (ref1 a) P v) :=
      hNear1.self_of_nhds.2.2.2.1 a Us Ws m d P v hLs hPan hv
    have hAct1_an' : opModIsAnalytic (m + d) Ws (O1'.modAct 0 a P v) :=
      hMod1'.2.2.2.2.2.1 a Us Ws m d P v hLs hPan hv
    have hAct1_an : opModIsAnalytic (m + d) Ws (O1.modAct 0 (ref1 a) P v) :=
      hMod1.2.2.2.2.2.1 (ref1 a) Us Ws m d P v hLs_c hPan hv
    have hE1 := (h4c.1 Ws Wt hP_c).1 (m + d) _ _ hAct1_an' hAct1_an hAct1_eq
    have hE2 := h4c.2.2 Us Ut Ws Wt hP_c hLs_c hLt_c
      (fun q hq => (hDtgtSub a b q (hUt hq)).1)
      (fun q hq => by rw [← (hDtgtSub a b q (hUt hq)).2]; exact hMap hq) m d P v hPan hv
    have hkP_an : f1ZIsAnalytic m Ut (c'.kOp a b P) :=
      ((hC1' a b Us Ut hLs.1 hLs.2.1 hLs.2.2.1 hLt.1 hLt.2.1 hUt hMap).2.2.2.2.1 m P hPan).1
    have hFv_an : opModIsAnalytic d Wt (c'.FMod a b v) := (h4c.1 Ws Wt hP_c).2.2.2 d v hv
    have hE3 := hNear2.self_of_nhds.2.2.2.1 b Ut Wt m d (c'.kOp a b P) (c'.FMod a b v) hLt hkP_an hFv_an
    intro k pt hpt; rw [hE1 k pt hpt, hE2 k pt hpt, ← hE3 k pt hpt]
  -- Build refined root atlases Cs', Ct' via hRefSlice and glued slice windows via hGluing.
  let keep1 : MPt → α → H3ModQ → Prop := fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a
  let keep2 : MPt → β → H3ModQ → Prop := fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom x2 b
  rcases hRefSlice (E := MPt) (fun _ : MPt => O1) (fun _ => (0 : MPt)) Cs 0 O1' ref1 (fun a q => keep1 0 a q)
    hAt1 hRef1 hNear1 hMod1 hMod1' (fun a => hO1'.1.1 a) (fun a q hq => ⟨hq, hKeepS a q hq⟩) with
    ⟨γ, fγ, Cs', old1, hIdx1, hX1, hV1, hX1u, hStd1, hFlat1, _, hSq1, hBf1, _, _, hGerm1⟩
  rcases hRefSlice (E := MPt) (fun _ : MPt => O2) (fun _ => x2) Ct x2 O2' ref2 (fun b q => keep2 x2 b q)
    hAt2 hRef2 hNear2 hMod2 hMod2' (fun b => hO2'.1.1 b) (fun b q hq => ⟨hq, hKeepT b q hq⟩) with
    ⟨δ, fδ, Ct', old2, hIdx2, hX2, hV2, hX2u, hStd2, hFlat2, _, hSq2, hBf2, _, _, hGerm2⟩
  have hFinish : ∀ {γ δ : Type} [instγ : Fintype γ] [instδ : Fintype δ]
      (Cs' : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O1') (fun _ => (0 : MPt)) (fun _ a q => keep1 0 a q))
      (Ct' : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2') (fun _ => x2) (fun _ b q => keep2 x2 b q))
      (old1 : γ → α₁) (old2 : δ → β₁)
      (hIdx1 : ∀ a, Cs.index (old1 a) = ref1 (Cs'.index a))
      (hX1 : ∀ a, (0 : MPt) ∈ Cs.X (old1 a))
      (hV1 : ∀ a, Cs'.V a = Cs.V (old1 a) ∩ {q | keep1 0 (Cs'.index a) q})
      (hStd1 : ∀ a s, Cs'.standard a s = Cs.standard (old1 a) 0)
      (hFlat1 : ∀ s, Cs'.flat s = Cs.flat 0)
      (hSq1 : ∀ a s q, (Cs'.line a).frame.relativeSquare (s, q) = (Cs.line (old1 a)).frame.relativeSquare (0, q))
      (hBf1 : ∀ a s, (Cs'.line a).frame.baseFrame s = (Cs.line (old1 a)).frame.baseFrame 0)
      (hGerm1 : ∀ (a : γ) (s : MPt) (hs : s ∈ Cs'.X a) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone (Cs'.V a)),
        ∃ e : H1RootGermV1 O1' 0 (Cs'.index a) p ≃ H1RootGermV1 O1 0 (Cs.index (old1 a)) p,
          (∀ v, h1GermAngularReadV1 (Cs'.line a) s hs p hp v =
            h1GermAngularReadV1 (Cs.line (old1 a)) 0 (hX1 a) p
              ⟨by have hq := hp.1; change h1ProjectiveAngleV1 p ∈ Cs'.V a at hq; rw [hV1 a] at hq; exact hq.1, hp.2⟩ (e v)) ∧
          (∀ v : H1RootGermRepV1 O1' 0 (Cs'.index a) p,
            ∃ L : OpModDomLiftsInto O1 0 (Cs.index (old1 a)) v.U v.W,
              e (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, L, v.at_point, v.rep⟩) ∧
          (∀ v : H1RootGermRepV1 O1 0 (Cs.index (old1 a)) p,
            let U := v.U ∩ O1'.UOp (Cs'.index a)
            let W := v.W ∩ O1'.modDom 0 (Cs'.index a)
            ∃ (L : OpModDomLiftsInto O1' 0 (Cs'.index a) U W) (hW : p ∈ W) (hv : opModIsAnalytic 0 W v.rep.val),
              e.symm (Quot.mk _ v) = Quot.mk _ ⟨U, W, L, hW, ⟨v.rep.val, hv⟩⟩))
      (hIdx2 : ∀ b, Ct.index (old2 b) = ref2 (Ct'.index b))
      (hX2 : ∀ b, x2 ∈ Ct.X (old2 b))
      (hV2 : ∀ b, Ct'.V b = Ct.V (old2 b) ∩ {q | keep2 x2 (Ct'.index b) q})
      (hStd2 : ∀ b s, Ct'.standard b s = Ct.standard (old2 b) x2)
      (hFlat2 : ∀ s, Ct'.flat s = Ct.flat x2)
      (hSq2 : ∀ b s q, (Ct'.line b).frame.relativeSquare (s, q) = (Ct.line (old2 b)).frame.relativeSquare (x2, q))
      (hBf2 : ∀ b s, (Ct'.line b).frame.baseFrame s = (Ct.line (old2 b)).frame.baseFrame x2)
      (hGerm2 : ∀ (b : δ) (s : MPt) (hs : s ∈ Ct'.X b) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone (Ct'.V b)),
        ∃ e : H1RootGermV1 O2' x2 (Ct'.index b) p ≃ H1RootGermV1 O2 x2 (Ct.index (old2 b)) p,
          (∀ v, h1GermAngularReadV1 (Ct'.line b) s hs p hp v =
            h1GermAngularReadV1 (Ct.line (old2 b)) x2 (hX2 b) p
              ⟨by have hq := hp.1; change h1ProjectiveAngleV1 p ∈ Ct'.V b at hq; rw [hV2 b] at hq; exact hq.1, hp.2⟩ (e v)) ∧
          (∀ v : H1RootGermRepV1 O2' x2 (Ct'.index b) p,
            ∃ L : OpModDomLiftsInto O2 x2 (Ct.index (old2 b)) v.U v.W,
              e (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, L, v.at_point, v.rep⟩) ∧
          (∀ v : H1RootGermRepV1 O2 x2 (Ct.index (old2 b)) p,
            let U := v.U ∩ O2'.UOp (Ct'.index b)
            let W := v.W ∩ O2'.modDom x2 (Ct'.index b)
            ∃ (L : OpModDomLiftsInto O2' x2 (Ct'.index b) U W) (hW : p ∈ W) (hv : opModIsAnalytic 0 W v.rep.val),
              e.symm (Quot.mk _ v) = Quot.mk _ ⟨U, W, L, hW, ⟨v.rep.val, hv⟩⟩)),
      @h4SameOriginalRootSliceV1 _ _ _ _ _ instγ _ _ _ _ _ _ Cs Cs' old1 ∧
      (∀ b s (hs : s ∈ Ct'.X b) p (hp : p ∈ h1SymbolCone (Ct'.V b)),
        ∃ (hs₀ : x2 ∈ Ct.X (old2 b)) (hp₀ : p ∈ h1SymbolCone (Ct.V (old2 b)))
          (e : H1RootGermV1 O2' x2 (Ct'.index b) p ≃ H1RootGermV1 O2 x2 (Ct.index (old2 b)) p),
          (∀ v, h1GermAngularReadV1 (Ct'.line b) s hs p hp v =
            h1GermAngularReadV1 (Ct.line (old2 b)) x2 hs₀ p hp₀ (e v)) ∧
          (∀ v : H1RootGermRepV1 O2' x2 (Ct'.index b) p,
            ∃ L : OpModDomLiftsInto O2 x2 (Ct.index (old2 b)) v.U v.W,
              e (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, L, v.at_point, v.rep⟩) ∧
          ∀ v : H1RootGermRepV1 O2 x2 (Ct.index (old2 b)) p,
            let U := v.U ∩ O2'.UOp (Ct'.index b)
            let W := v.W ∩ O2'.modDom x2 (Ct'.index b)
            ∃ (L : OpModDomLiftsInto O2' x2 (Ct'.index b) U W) (hW : p ∈ W)
              (hv : opModIsAnalytic 0 W v.rep.val),
              e.symm (Quot.mk _ v) = Quot.mk _ ⟨U, W, L, hW, ⟨v.rep.val, hv⟩⟩) ∧
      @IsRootedOpPhysicalComparisonV1 _ _ _ _ instγ instδ O1' O2' rho E phi psi c' _ _ Cs' Ct' := by
    intro γ δ instγ instδ Cs' Ct' old1 old2 hIdx1 hX1 hV1 hStd1 hFlat1 hSq1 hBf1 hGerm1
      hIdx2 hX2 hV2 hStd2 hFlat2 hSq2 hBf2 hGerm2
    have hSameS : h4SameOriginalRootSliceV1 Cs Cs' old1 :=
      ⟨fun a => ⟨hX1 a, by rw [hV1 a]; exact Set.inter_subset_left⟩, hStd1, hSq1, hBf1,
        fun a s hs p hp => let ⟨e, he1, he2, he3⟩ := hGerm1 a s hs p hp
          ⟨hX1 a, ⟨by have hq := hp.1; change h1ProjectiveAngleV1 p ∈ Cs'.V a at hq; rw [hV1 a] at hq; exact hq.1, hp.2⟩,
            e, he1, he2, he3⟩⟩
    have hGermT : ∀ b s (hs : s ∈ Ct'.X b) p (hp : p ∈ h1SymbolCone (Ct'.V b)),
        ∃ (hs₀ : x2 ∈ Ct.X (old2 b)) (hp₀ : p ∈ h1SymbolCone (Ct.V (old2 b)))
          (e : H1RootGermV1 O2' x2 (Ct'.index b) p ≃ H1RootGermV1 O2 x2 (Ct.index (old2 b)) p),
          (∀ v, h1GermAngularReadV1 (Ct'.line b) s hs p hp v =
            h1GermAngularReadV1 (Ct.line (old2 b)) x2 hs₀ p hp₀ (e v)) ∧
          (∀ v : H1RootGermRepV1 O2' x2 (Ct'.index b) p,
            ∃ L : OpModDomLiftsInto O2 x2 (Ct.index (old2 b)) v.U v.W,
              e (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, L, v.at_point, v.rep⟩) ∧
          ∀ v : H1RootGermRepV1 O2 x2 (Ct.index (old2 b)) p,
            let U := v.U ∩ O2'.UOp (Ct'.index b)
            let W := v.W ∩ O2'.modDom x2 (Ct'.index b)
            ∃ (L : OpModDomLiftsInto O2' x2 (Ct'.index b) U W) (hW : p ∈ W)
              (hv : opModIsAnalytic 0 W v.rep.val),
              e.symm (Quot.mk _ v) = Quot.mk _ ⟨U, W, L, hW, ⟨v.rep.val, hv⟩⟩ :=
      fun b s hs p hp => let ⟨e, he1, he2, he3⟩ := hGerm2 b s hs p hp
        ⟨hX2 b, ⟨by have hq := hp.1; change h1ProjectiveAngleV1 p ∈ Ct'.V b at hq; rw [hV2 b] at hq; exact hq.1, hp.2⟩,
          e, he1, he2, he3⟩
    have hStdS' : h4RootSliceStandardAtV1 Cs' := fun a _ W hWo hW => by
      rw [hStd1 a 0]; exact hStdS (old1 a) (hX1 a) W hWo (hW.trans (by rw [hV1 a]; exact Set.inter_subset_left))
    have hStdT' : h4RootSliceStandardAtV1 Ct' := fun a _ W hWo hW => by
      rw [hStd2 a x2]; exact hStdT (old2 a) (hX2 a) W hWo (hW.trans (by rw [hV2 a]; exact Set.inter_subset_left))
    have hCovSrc' : h4c2c_chartsCoverSky O1' 0 id h'.Vsrc := fun a b z => by
      rcases hMod1'.2.2.2.1 a b z with ⟨i, h1, h2, hIn⟩
      exact ⟨i, h1, h2, hIn, hAllSrc' _ _ _ i hIn⟩
    have hCovTgt' : h4c2c_chartsCoverSky O2' (h'.base 0) id h'.Vtgt := fun a b z => by
      rcases hMod2'.2.2.2.1 a b z with ⟨j, h1, h2, hIn⟩
      exact ⟨j, h1, h2, hIn, hAllTgt' _ _ _ j hIn⟩
    have hGlM : h4HasSliceGluedModuleMapsV1 O1' O2' h' c'.kOp c'.TOp Cs' Ct' := by
      have h1 := hGluing O1' O2' h' c.spin c'.kOp hO1' hO2' hArr' hC1' hArr'.1.continuousAt
        hArr'.2.2.2.2.2.2.2.2.2.2.2.2.2 hSky1' hSky2' hCovSrc' hCovTgt' c'.TOp hC2' Cs' Ct'
        hStdS' hStdT' (fun i j q hq => hq.1.1) (fun i j q hq => hq.1.1)
        (by rw [hFlat1 0, hFlatS, (h4hb_ref_cone hRef1).2.1])
        (by rw [hFlat2 x2, hFlatT, (h4hb_ref_cone hRef2).2.1])
      exact h1
    -- Clause (5): FMod overlap descent using local angle maps from hGlM!
    have hC5' := hDesc.2.2 hO1 hO2 hO1' hO2' hRef1 hRef2 hSky1 hSky1' hSky2' hNear1 hNear2 hc rfl
      hMapsProj hArr' hDovSub hModPairSub hLiftSub2 hGlM (fun a b => (hC4' a b).1)
    -- Clause (6a): Universal whole-parameter cone local-system isomorphism (literal via hRef1/hRef2!).
    have hC6a' : ∃ hF : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
        ∀ᶠ x in 𝓝 (0 : MPt),
          O1'.coneFrame x ≠ 0 ∧ O2'.coneFrame (h'.base x) ≠ 0 ∧
          f1IsConeLocalSystemIso (O2'.coneLocSys (h'.base x)) (O1'.coneLocSys x) (hF x) ∧
          hF x ((false, false), false) f1CalibratedConePt * O1'.coneFrame x = O2'.coneFrame (h'.base x) := by
      have h1 := h4hb_ref_cone hRef1; have h2 := h4hb_ref_cone hRef2
      simpa only [h1.1, h1.2.1, h2.1, h2.2.1, h'] using hc.2.2.2.2.2.2.2.2.2.1
    -- Clause (6b): Sky-covering rooted slit-mark comparison using cover' from hGlM and transfer from cover_c!
    rcases hGlM with ⟨cover', _, _, hCov', _⟩
    have hExistR : ∀ R : H4RootedPhysicalSliceWindowV1 (h := h') (k := c'.kOp) Cs' Ct',
        ∀ q ∈ R.window, ∃ (Vs Vt : Set H3ModQ) (Us Ut : Set F1PhasePt),
          IsOpen Vs ∧ IsOpen Vt ∧ R.P.angle q ∈ Vs ∧ q ∈ Vt ∧
          Vs ⊆ R.P.source ∩ Cs'.V R.s ∧ Vt ⊆ R.window ∧
          Set.MapsTo R.P.angle Vt Vs ∧ Set.MapsTo R.P.angleInv Vs Vt ∧
          OpModDomLiftsInto O1' 0 R.P.i Us (h1SymbolCone Vs) ∧
          OpModDomLiftsInto O2' x2 R.P.j Ut (h1SymbolCone Vt) := fun R q hq => by
      let Vs : Set H3ModQ := {p ∈ R.P.source ∩ Cs'.V R.s | R.P.angleInv p ∈ R.window}
      have hVso : IsOpen Vs :=
        (R.P.spec.2.2.2.2.2.2.1.continuousOn.mono Set.inter_subset_left).isOpen_inter_preimage
          (R.P.spec.2.1.inter (Cs'.open_angle R.s)) Metric.isOpen_ball
      refine ⟨Vs, R.window, O1'.UOp R.P.i, O2'.UOp R.P.j, hVso, Metric.isOpen_ball,
        ⟨⟨(R.P.spec.2.2.2.2.2.2.2.1 q (R.in_parent hq)).1, R.in_source hq⟩,
         by rw [(R.P.spec.2.2.2.2.2.2.2.1 q (R.in_parent hq)).2.1]; exact hq⟩,
        hq, fun _ hp => hp.1, Subset.rfl,
        fun u hu => ⟨⟨(R.P.spec.2.2.2.2.2.2.2.1 u (R.in_parent hu)).1, R.in_source hu⟩,
          by rw [(R.P.spec.2.2.2.2.2.2.2.1 u (R.in_parent hu)).2.1]; exact hu⟩,
        fun _ hp => hp.2,
        ⟨(hO1'.1.1 R.P.i).1, (hO1'.1.1 R.P.i).2, Subset.rfl, h4hb_cone_open hVso,
          fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
          fun p hp => (R.P.spec.2.2.2.1 ⟨hp.1.1.1, hp.2⟩).1.1,
          fun p hp => let hm := (R.P.spec.2.2.2.1 ⟨hp.1.1.1, hp.2⟩).1.1
            ⟨((hMod1'.2.1 R.P.i p.1 p.2).mp hm).2, hMod1'.2.2.1 R.P.i p hm⟩⟩,
        ⟨(hO2'.1.1 R.P.j).1, (hO2'.1.1 R.P.j).2, Subset.rfl, h4hb_cone_open Metric.isOpen_ball,
          fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
          fun p hp => (R.P.spec.2.2.2.2.1 ⟨R.in_parent hp.1, hp.2⟩).1.1,
          fun p hp => let hm := (R.P.spec.2.2.2.2.1 ⟨R.in_parent hp.1, hp.2⟩).1.1
            ⟨((hMod2'.2.1 R.P.j p.1 p.2).mp hm).2, hMod2'.2.2.1 R.P.j p hm⟩⟩⟩
    have hC6b' : ∀ R ∈ cover', h4GluedSliceWindowSlitMarkComparisonV1 R c'.FMod := fun R _ =>
      h4hb_restrict_slit_window hO1 hO2 hO1' hO2' hRef1 hRef2 hSky1 hSky2 hSky2' hNear1 hNear2 hc rfl
        hMapsProj hU'eq hModPairSub hLiftSub1 hLiftSub2 (fun a b => (hC4' a b).1)
        Cs' Ct' old1 old2 hIdx1 hX1 hV1 (fun a s hs p hp => let ⟨e, h1, h2, _⟩ := hGerm1 a s hs p hp; ⟨e, h1, h2⟩)
        hIdx2 hX2 hV2 (fun b s hs p hp => let ⟨e, h1, h2, _⟩ := hGerm2 b s hs p hp; ⟨e, h1, h2⟩) R (hExistR R)
    exact ⟨hSameS, hGermT, hArr', hMod2', hAllSrc',
      fun a b z j hj => ⟨hAllTgt' a b z j hj, fun t ht => (hNear2.self_of_nhds.2.1 a b z t ht).1 j hj⟩,
      hC1', hC2', hC3', hC4', hC5', hC6a', ⟨cover', hCov', hC6b'⟩⟩
  rcases @hFinish γ δ fγ fδ Cs' Ct' old1 old2 hIdx1 hX1 hV1 hStd1 hFlat1 hSq1 hBf1 hGerm1
      hIdx2 hX2 hV2 hStd2 hFlat2 hSq2 hBf2 hGerm2 with ⟨hSameS, hGermT, hRoot'⟩
  exact ⟨c', γ, δ, fγ, fδ, Cs', Ct', old1, old2, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
    ⟨hGerm', rfl⟩, hSameS, hIdx1, hFlat1, hIdx2, fun b => ⟨hX2 b, by rw [hV2 b]; exact Set.inter_subset_left⟩,
    hStd2, hFlat2, hSq2, hBf2, hGermT, hRoot'⟩


private lemma h4hb_part1a_equiv {Lam : ℂ} {ι κ α β α₁ β₁ γ δ : Type}
    [Fintype α] [Fintype β] [Fintype α₁] [Fintype β₁] [Fintype γ] [Fintype δ]
    (hA1 : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hFaith : T_h_4c2c_rooted_faithfulness_v1)
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1' : IndependentOperatorTuple α} {O2' : IndependentOperatorTuple β}
    {ref1 : α → ι} {ref2 : β → κ}
    {h_from1 : CalibratedAffineHom α ι} {h_to2 : CalibratedAffineHom κ β}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {c1 c2 : OpPhysicalComparison ι κ} {c1' c2' : OpPhysicalComparison α β}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {rs' : MPt → α → H3ModQ → Prop} {rt' : MPt → β → H3ModQ → Prop}
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) rs)
    (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O2) (fun _ => c1.affHom.base 0) rt)
    (Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O2) (fun _ => c2.affHom.base 0) rt)
    (Cs' : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O1') (fun _ => (0 : MPt)) rs')
    (Ct1' : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2') (fun _ => c1'.affHom.base 0) rt')
    (Ct2' : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2') (fun _ => c2'.affHom.base 0) rt')
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1' : IsIndependentOperatorObjectV2 Lam O1') (hO2' : IsIndependentOperatorObjectV2 Lam O2')
    (hRef1 : IsOpFiniteRefinementV2 O1 O1' ref1) (_hRef2 : IsOpFiniteRefinementV2 O2 O2' ref2)
    (hSky2 : h4HasLocalSkyModuleDataV1 O2 (c1.affHom.base 0))
    (hSky2' : h4HasLocalSkyModuleDataV1 O2' (c1'.affHom.base 0))
    (hFromB : h_from1.base = id) (hFromV : h_from1.Vsrc = O1'.UY) (hFromF : h_from1.f = fun p => (ref1 p.1, p.2))
    (hFromC : IsCalibratedAffineComparison (opToCalibratedAffine O1') (opToCalibratedAffine O1) h_from1)
    (hToB : h_to2.base = id) (hToV : h_to2.Vtgt = O2'.UY) (hToI : h_to2.fInv = fun p => (ref2 p.1, p.2))
    (hToC : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2') h_to2)
    (hToCov : ∀ a b z j, AtlasInChart O2.OY (O2.Q (c1.affHom.base 0) a b z) j →
      atlasCoord O2.phiY (O2.Q (c1.affHom.base 0) a b z) j ∈ h_to2.Vsrc j)
    (hStd1 : h4RootSliceStandardAtV1 Ct1) (hStd1' : h4RootSliceStandardAtV1 Ct1')
    (hCtEq : ∀ h0 : c1.affHom.base 0 = c2.affHom.base 0, h0 ▸ Ct1 = Ct2)
    (hCtEq' : ∀ h0 : c1'.affHom.base 0 = c2'.affHom.base 0, h0 ▸ Ct1' = Ct2')
    (hc1 : IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c1 Cs Ct1)
    (hc2 : IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c2 Cs Ct2)
    (hc1' : IsRootedOpPhysicalComparisonV1 O1' O2' rho E phi psi c1' Cs' Ct1')
    (hc2' : IsRootedOpPhysicalComparisonV1 O1' O2' rho E phi psi c2' Cs' Ct2')
    (hG1 : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1') (opToCalibratedAffine O2')
      (c1'.affHom, c1'.spin) (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1 c1.affHom) h_to2, c1.spin))
    (hG2 : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1') (opToCalibratedAffine O2')
      (c2'.affHom, c2'.spin) (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1 c2.affHom) h_to2, c2.spin)) :
    OpPhysicalHomEquivV2 O1 O2 c1 c2 ↔ OpPhysicalHomEquivV2 O1' O2' c1' c2' := by
  let C1 := opToCalibratedAffine O1; let C2 := opToCalibratedAffine O2
  let C1' := opToCalibratedAffine O1'; let C2' := opToCalibratedAffine O2'
  have hC1 := h4hb_cal hO1; have hC2 := h4hb_cal hO2; have hC1' := h4hb_cal hO1'; have hC2' := h4hb_cal hO2'
  have hAt1 := hC1.1.1; have hAt2 := hC2.1.1; have hAt1' := hC1'.1.1
  rw [hFaith.1 Cs Ct1 Ct2 hO1 hO2 hSky2 hStd1 hCtEq hc1 hc2,
      hFaith.1 Cs' Ct1' Ct2' hO1' hO2' hSky2' hStd1' hCtEq' hc1' hc2']
  have hCompU : ∀ (h : CalibratedAffineHom ι κ),
      (∀ i y j, y ∈ h.Vsrc i → AtlasInChart C2.O (h.f (i, y)) j → h.unit i j y ≠ 0) →
      ∀ a y b, y ∈ (h4CompAffHom C2 (h4CompAffHom C1 h_from1 h) h_to2).Vsrc a →
        AtlasInChart C2'.O ((h4CompAffHom C2 (h4CompAffHom C1 h_from1 h) h_to2).f (a, y)) b →
        (h4CompAffHom C2 (h4CompAffHom C1 h_from1 h) h_to2).unit a b y ≠ 0 := by
    intro h hUh a y b hy hb
    let g1 := h4CompAffHom C1 h_from1 h
    have h1 : y ∈ g1.Vsrc a := hy.1
    have h2 : ∃ j, AtlasInChart C2.O (g1.f (a, y)) j ∧ atlasCoord C2.phi (g1.f (a, y)) j ∈ h_to2.Vsrc j := hy.2
    have hbf : AtlasInChart C2'.O (h_to2.f (h2.choose, atlasCoord C2.phi (g1.f (a, y)) h2.choose)) b := by
      change AtlasInChart C2'.O (if h' : ∃ j, AtlasInChart C2.O (g1.f (a, y)) j ∧
          atlasCoord C2.phi (g1.f (a, y)) j ∈ h_to2.Vsrc j then
        h_to2.f (h'.choose, atlasCoord C2.phi (g1.f (a, y)) h'.choose) else h_to2.f (g1.f (a, y))) b at hb
      rwa [dite_eq_left h2] at hb
    have h1in : AtlasInChart C2.O (h.f (h1.2.choose, atlasCoord C1.phi (h_from1.f (a, y)) h1.2.choose)) h2.choose := by
      have htmp := h2.choose_spec.1
      change AtlasInChart C2.O (if h' : ∃ j, AtlasInChart C1.O (h_from1.f (a, y)) j ∧
          atlasCoord C1.phi (h_from1.f (a, y)) j ∈ h.Vsrc j then
        h.f (h'.choose, atlasCoord C1.phi (h_from1.f (a, y)) h'.choose) else h.f (h_from1.f (a, y))) h2.choose at htmp
      rwa [dite_eq_left h1.2] at htmp
    change (if h' : ∃ j, AtlasInChart C2.O (g1.f (a, y)) j ∧
        atlasCoord C2.phi (g1.f (a, y)) j ∈ h_to2.Vsrc j then
      h_to2.unit h'.choose b (atlasCoord C2.phi (g1.f (a, y)) h'.choose) * g1.unit a h'.choose y else 1) ≠ 0
    rw [dite_eq_left h2]
    refine mul_ne_zero (hToC.2.2.2.2.2.2.2.2.2.2.1 _ _ b h2.choose_spec.2 hbf).1 ?_
    change (if h' : ∃ j, AtlasInChart C1.O (h_from1.f (a, y)) j ∧
        atlasCoord C1.phi (h_from1.f (a, y)) j ∈ h.Vsrc j then
      h.unit h'.choose h2.choose (atlasCoord C1.phi (h_from1.f (a, y)) h'.choose) * h_from1.unit a h'.choose y else 1) ≠ 0
    rw [dite_eq_left h1.2]
    exact mul_ne_zero (hUh _ _ _ h1.2.choose_spec.2 h1in)
      (hFromC.2.2.2.2.2.2.2.2.2.2.1 a y _ h1.1 h1.2.choose_spec.1).1
  constructor
  · rintro ⟨hG12, hS12⟩
    have hB12_0 : c1.affHom.base 0 = c2.affHom.base 0 := hG12.1.self_of_nhds
    have hSkyFrom : ∀ a b z, ∃ a' b' z', AtlasMapsTo C1'.O C1'.phi C1.O C1.phi h_from1.Vsrc h_from1.f
        (C1'.Q 0 a b z) (C1.Q 0 a' b' z') := by
      rcases hFromC.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨r1, r2, hSF⟩
      rw [hFromB] at hSF
      exact fun a b z => ⟨(r1 a z.1).1, (r2 b z.2).1, ((r1 a z.1).2, (r2 b z.2).2), (hSF a b z).1⟩
    have hInvFrom : ∀ a b z, ∃ a' b' z', AtlasMapsTo C1.O C1.phi C1'.O C1'.phi h_from1.Vtgt h_from1.fInv
        (C1.Q 0 a b z) (C1'.Q 0 a' b' z') := fun a b z => by
      rcases (hRef1.2.2.2.2.1.self_of_nhds a b z).1 with ⟨i, hi, hSi⟩
      exact ⟨a, b, z, hFromC.2.2.2.2.2.2.2.1 _ _
        ⟨(i, atlasCoord O1'.phiY (O1'.Q 0 a b z) i), h4hb_in_same_coord hi,
          by rw [hFromV]; exact (h4hb_in_mem hAt1' hi).2, by rw [hFromF]; exact hSi⟩⟩
    have hSky2At : IsSkyAt O2.OY O2.phiY O2.alphaY O2.cY O2.Q (c1.affHom.base 0) :=
      (hSky2.choose_spec.2.2.2 _ (mem_of_mem_nhds hSky2.choose_spec.1)).1
    have hInvC : ∀ {c0 : OpPhysicalComparison ι κ} {Ct0 : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O2) (fun _ => c0.affHom.base 0) rt},
        c0.affHom.base 0 = c1.affHom.base 0 →
        IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c0 Cs Ct0 →
        ∀ a b z, ∃ a' b' z', AtlasMapsTo C2.O C2.phi C1.O C1.phi c0.affHom.Vtgt c0.affHom.fInv
          (C2.Q (c0.affHom.base 0) a b z) (C1.Q 0 a' b' z') := by
      intro c0 Ct0 h0 hc0 a b z
      rcases hc0.2.2.2.2.2.2.2.2.2.2 with ⟨cov, hCov, _⟩
      rcases hCov a b z with ⟨R, _, w, hSameW, hwWin⟩
      have hMp := (R.P.spec.2.2.2.2.2.2.2.1 ![w.1, w.2] (R.in_parent hwWin)).2.2
      have hSameQ : AtlasSame O2.OY O2.phiY (O2.Q (c0.affHom.base 0) a b z)
          (O2.Q (c0.affHom.base 0) (O2.modPatch R.P.j).1 (O2.modPatch R.P.j).2 w) := by
        rw [h0]; exact hSky2At.1 a b z (O2.modPatch R.P.j).1 (O2.modPatch R.P.j).2 w hSameW
      exact ⟨(O1.modPatch R.P.i).1, (O1.modPatch R.P.i).2,
        (R.P.angle ![w.1, w.2] 0, R.P.angle ![w.1, w.2] 1),
        hc0.1.2.2.2.2.2.2.2.2.1 _ _ (h4hb_mapsTo_congr hAt1 hAt2
          (h4hb_same_refl hAt1 ((hAt1.2.1 _ _).2 hMp.choose_spec.1.1)) (h4hb_same_symm hAt2 hSameQ) hMp)⟩
    have hf1p := (hA1.2.2.2.1.2.2.1 hC1' hC1 hC2 hFromB hFromC hc1.1 hInvFrom (hInvC rfl hc1)).1
    have hf2p := (hA1.2.2.2.1.2.2.1 hC1' hC1 hC2 hFromB hFromC hc2.1 hInvFrom (hInvC hB12_0.symm hc2)).1
    have hMid := hA1.2.2.1 hC1' hC1 hC2 hFromC.1.continuousAt hFromC.2.1
      hFromC.2.2.2.1 hFromC.2.2.2.1 hc1.1.2.2.2.2.1 hc2.1.2.2.2.2.1
      hFromC.2.2.2.2.2.1 hFromC.2.2.2.2.2.1 hc1.1.2.2.2.2.2.2.1 hc2.1.2.2.2.2.2.2.1 hSkyFrom
      (fun i y j a b => (hFromC.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1)
      (fun i y j a b => (hFromC.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1)
      (fun i y j a b => (hc1.1.2.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1)
      (fun i y j a b => (hc2.1.2.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1)
      hFromC.2.2.2.2.2.2.2.2.2.2.2.1 hFromC.2.2.2.2.2.2.2.2.2.2.2.1
      hc1.1.2.2.2.2.2.2.2.2.2.2.2.2.1 hc2.1.2.2.2.2.2.2.2.2.2.2.2.2.1
      (hA1.2.1.1 hC1' hC1 hFromC.2.2.2.1 hFromC.2.2.2.2.2.2.2.2.2.2.2.1) hG12
    have hSkyF1 : ∀ a b z, ∃ a' b' z', AtlasMapsTo C1'.O C1'.phi C2.O C2.phi
        (h4CompAffHom C1 h_from1 c1.affHom).Vsrc (h4CompAffHom C1 h_from1 c1.affHom).f
        (C1'.Q 0 a b z) (C2.Q ((h4CompAffHom C1 h_from1 c1.affHom).base 0) a' b' z') := by
      rcases hf1p.2.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨r1, r2, hSF1⟩
      exact fun a b z => ⟨(r1 a z.1).1, (r2 b z.2).1, ((r1 a z.1).2, (r2 b z.2).2), (hSF1 a b z).1⟩
    have hComp12 := hA1.2.2.2.1.2.2.2.1 hC1' hC2 hC2' hToB
      hf1p.2.2.2.2.1 hf2p.2.2.2.2.1 hf1p.2.2.2.2.2.2.1 hf2p.2.2.2.2.2.2.1 hToC.2.2.2.2.2.1
      hToC.2.2.2.1.1 hSkyF1 (by simp only [h4CompAffHom, hFromB, id_eq]; exact hToCov)
      (fun i y j a b => (hf1p.2.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1)
      (fun i y j a b => (hf2p.2.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1)
      (fun i y j a b => (hToC.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1)
      hf1p.2.2.2.2.2.2.2.2.2.2.2.2.1 hf2p.2.2.2.2.2.2.2.2.2.2.2.2.1 hToC.2.2.2.2.2.2.2.2.2.2.2.1 hMid
    have hG2s := hA1.2.1.2.1 hC1' (hCompU c2.affHom fun i y j a b => (hc2.1.2.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1) hG2.1
    have hCompResp : ∀ {g : CalibratedAffineHom α κ},
        (∀ p q : α × P9Pt, p.2 ∈ g.Vsrc p.1 → q.2 ∈ g.Vsrc q.1 →
          AtlasSame C1'.O C1'.phi p q → AtlasSame C2.O C2.phi (g.f p) (g.f q)) →
        ∀ p q : α × P9Pt, p.2 ∈ (h4CompAffHom C2 g h_to2).Vsrc p.1 →
          q.2 ∈ (h4CompAffHom C2 g h_to2).Vsrc q.1 →
          AtlasSame C1'.O C1'.phi p q →
          AtlasSame C2'.O C2'.phi ((h4CompAffHom C2 g h_to2).f p) ((h4CompAffHom C2 g h_to2).f q) := by
      intro g hg p q hp hq hS
      have hp2 : ∃ j, AtlasInChart C2.O (g.f p) j ∧ atlasCoord C2.phi (g.f p) j ∈ h_to2.Vsrc j := hp.2
      have hq2 : ∃ j, AtlasInChart C2.O (g.f q) j ∧ atlasCoord C2.phi (g.f q) j ∈ h_to2.Vsrc j := hq.2
      simp only [h4CompAffHom, dite_eq_left hp2, dite_eq_left hq2]
      exact hToC.2.2.2.2.2.1.1 _ _ hp2.choose_spec.2 hq2.choose_spec.2
        (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 (h4hb_in_same_coord hp2.choose_spec.1))
          (h4hb_same_trans hAt2 (hg p q hp.1 hq.1 hS) (h4hb_in_same_coord hq2.choose_spec.1)))
    have hStep2 := hA1.2.1.2.2 hC1' hC2'
      (hCompResp hf2p.2.2.2.2.2.2.1.1)
      (fun i y j a b => (hc2'.1.2.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1) hComp12 hG2s
    have hStep1 := hA1.2.1.2.2 hC1' hC2'
      (hCompResp hf1p.2.2.2.2.2.2.1.1)
      (fun i y j a b => (hc2'.1.2.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1) hG1.1 hStep2
    exact ⟨hStep1, by rw [hG1.2, hS12, ← hG2.2]⟩
  · rintro ⟨hG12', hS12'⟩
    have hG1s := hA1.2.1.2.1 hC1' (hCompU c1.affHom fun i y j a b => (hc1.1.2.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1) hG1.1
    have hStep2 := hA1.2.1.2.2 hC1' hC2' hc2'.1.2.2.2.2.2.2.1.1
      (hCompU c2.affHom fun i y j a b => (hc2.1.2.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1) hG12' hG2.1
    have hComp12 := hA1.2.1.2.2 hC1' hC2' hc1'.1.2.2.2.2.2.2.1.1
      (hCompU c2.affHom fun i y j a b => (hc2.1.2.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1) hG1s hStep2
    exact ⟨hA1.2.2.2.2.1 hO1 hO2 hO1' hO2' hRef1 hFromB hFromV hFromF hFromC
        hToB hToV hToI hToC hToCov hc1.1 hc2.1 hComp12,
      by rw [← hG1.2, hS12', hG2.2]⟩

private lemma h4hb_part1b_converse {Lam : ℂ} {ι κ : Type} {m n : ℕ}
    (hA1 : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1_C : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {r1C : Fin m → ι} {r2C : Fin n → κ}
    {h_from1C : CalibratedAffineHom (Fin m) ι} {h_to2C : CalibratedAffineHom κ (Fin n)}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h1_O h2_O : CalibratedAffineHom ι κ} {s1 s2 : FullSpinGroup.Spin}
    {c1_C c2_C : OpPhysicalComparison (Fin m) (Fin n)}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1C : IsIndependentOperatorObjectV2 Lam O1_C) (hO2C : IsIndependentOperatorObjectV2 Lam O2_C)
    (hRef1 : IsOpFiniteRefinementV2 O1 O1_C r1C) (_hRef2 : IsOpFiniteRefinementV2 O2 O2_C r2C)
    (hFromB : h_from1C.base = id) (hFromV : h_from1C.Vsrc = O1_C.UY)
    (hFromF : h_from1C.f = fun p => (r1C p.1, p.2))
    (hFromC : IsCalibratedAffineComparison (opToCalibratedAffine O1_C) (opToCalibratedAffine O1) h_from1C)
    (hToB : h_to2C.base = id) (hToV : h_to2C.Vtgt = O2_C.UY)
    (hToI : h_to2C.fInv = fun p => (r2C p.1, p.2))
    (hToC : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2_C) h_to2C)
    (hToCov : ∀ a b z j, AtlasInChart O2.OY (O2.Q (h1_O.base 0) a b z) j →
      atlasCoord O2.phiY (O2.Q (h1_O.base 0) a b z) j ∈ h_to2C.Vsrc j)
    (hp1 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h1_O s1)
    (hp2 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h2_O s2)
    (hG1 : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
      (c1_C.affHom, c1_C.spin)
      (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1C h1_O) h_to2C, s1))
    (hG2 : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
      (c2_C.affHom, c2_C.spin)
      (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1C h2_O) h_to2C, s2))
    (hEqC : OpPhysicalHomEquivV2 O1_C O2_C c1_C c2_C) :
    CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      (h1_O, s1) (h2_O, s2) := by
  let C1 := opToCalibratedAffine O1; let C2 := opToCalibratedAffine O2
  let C1C := opToCalibratedAffine O1_C; let C2C := opToCalibratedAffine O2_C
  have hC1C := h4hb_cal hO1C; have hC2C := h4hb_cal hO2C
  have hAt1C := hC1C.1.1; have hAt2C := hC2C.1.1
  let g1 := h4CompAffHom C2 (h4CompAffHom C1 h_from1C h1_O) h_to2C
  let g2 := h4CompAffHom C2 (h4CompAffHom C1 h_from1C h2_O) h_to2C
  have hEq12 : CalibratedAffinePhysicalArrowGermEq C1C C2C (c1_C.affHom, c1_C.spin) (c2_C.affHom, c2_C.spin) :=
    hEqC.choose_spec.1
  rcases hG1.1 with ⟨hB1, W1, hW1, hIn1, hMap1, hUS1⟩
  rcases hEq12.1 with ⟨hB12, W12, hW12, hIn12, hMap12, hUS12⟩
  rcases hG2.1 with ⟨hB2, W2, hW2, hIn2, hMap2, hUS2⟩
  let W1a := fun i => {y ∈ W1 i | ∃ j, y ∈ C1C.O i j ∧ C1C.phi i j y ∈ W12 j}
  have hW1a : IsAtlasNbhd C1C.U C1C.O C1C.phi W1a {p | ∃ a b z, p = C1C.Q 0 a b z} :=
    h4hb_nbhd_inter hAt1C hW1 hW12
  let W := fun i => {y ∈ W1a i | ∃ j, y ∈ C1C.O i j ∧ C1C.phi i j y ∈ W2 j}
  have hW : IsAtlasNbhd C1C.U C1C.O C1C.phi W {p | ∃ a b z, p = C1C.Q 0 a b z} :=
    h4hb_nbhd_inter hAt1C hW1a hW2
  have hToW1 : ∀ p, AtlasIn C1C.O C1C.phi W p → AtlasIn C1C.O C1C.phi W1 p :=
    fun _ ⟨r, hpr, hr⟩ => ⟨r, hpr, hr.1.1⟩
  have hToW12 : ∀ p, AtlasIn C1C.O C1C.phi W p → AtlasIn C1C.O C1C.phi W12 p :=
    fun _ ⟨r, hpr, ⟨_, j, hjO, hjW⟩, _⟩ => ⟨(j, C1C.phi r.1 j r.2), h4hb_same_trans hAt1C hpr ⟨hjO, rfl⟩, hjW⟩
  have hToW2 : ∀ p, AtlasIn C1C.O C1C.phi W p → AtlasIn C1C.O C1C.phi W2 p :=
    fun _ ⟨r, hpr, _, j, hjO, hjW⟩ => ⟨(j, C1C.phi r.1 j r.2), h4hb_same_trans hAt1C hpr ⟨hjO, rfl⟩, hjW⟩
  have hCompU : ∀ (h : CalibratedAffineHom ι κ),
      (∀ i y j, y ∈ h.Vsrc i → AtlasInChart C2.O (h.f (i, y)) j → h.unit i j y ≠ 0) →
      ∀ a y b, y ∈ (h4CompAffHom C2 (h4CompAffHom C1 h_from1C h) h_to2C).Vsrc a →
        AtlasInChart C2C.O ((h4CompAffHom C2 (h4CompAffHom C1 h_from1C h) h_to2C).f (a, y)) b →
        (h4CompAffHom C2 (h4CompAffHom C1 h_from1C h) h_to2C).unit a b y ≠ 0 := by
    intro h hUh a y b hy hb
    let g1 := h4CompAffHom C1 h_from1C h
    have h1 : y ∈ g1.Vsrc a := hy.1
    have h2 : ∃ j, AtlasInChart C2.O (g1.f (a, y)) j ∧ atlasCoord C2.phi (g1.f (a, y)) j ∈ h_to2C.Vsrc j := hy.2
    have hbf : AtlasInChart C2C.O (h_to2C.f (h2.choose, atlasCoord C2.phi (g1.f (a, y)) h2.choose)) b := by
      change AtlasInChart C2C.O (if h' : ∃ j, AtlasInChart C2.O (g1.f (a, y)) j ∧
          atlasCoord C2.phi (g1.f (a, y)) j ∈ h_to2C.Vsrc j then
        h_to2C.f (h'.choose, atlasCoord C2.phi (g1.f (a, y)) h'.choose) else h_to2C.f (g1.f (a, y))) b at hb
      rwa [dite_eq_left h2] at hb
    have h1in : AtlasInChart C2.O (h.f (h1.2.choose, atlasCoord C1.phi (h_from1C.f (a, y)) h1.2.choose)) h2.choose := by
      have htmp := h2.choose_spec.1
      change AtlasInChart C2.O (if h' : ∃ j, AtlasInChart C1.O (h_from1C.f (a, y)) j ∧
          atlasCoord C1.phi (h_from1C.f (a, y)) j ∈ h.Vsrc j then
        h.f (h'.choose, atlasCoord C1.phi (h_from1C.f (a, y)) h'.choose) else h.f (h_from1C.f (a, y))) h2.choose at htmp
      rwa [dite_eq_left h1.2] at htmp
    change (if h' : ∃ j, AtlasInChart C2.O (g1.f (a, y)) j ∧
        atlasCoord C2.phi (g1.f (a, y)) j ∈ h_to2C.Vsrc j then
      h_to2C.unit h'.choose b (atlasCoord C2.phi (g1.f (a, y)) h'.choose) * g1.unit a h'.choose y else 1) ≠ 0
    rw [dite_eq_left h2]
    refine mul_ne_zero (hToC.2.2.2.2.2.2.2.2.2.2.1 _ _ b h2.choose_spec.2 hbf).1 ?_
    change (if h' : ∃ j, AtlasInChart C1.O (h_from1C.f (a, y)) j ∧
        atlasCoord C1.phi (h_from1C.f (a, y)) j ∈ h.Vsrc j then
      h.unit h'.choose h2.choose (atlasCoord C1.phi (h_from1C.f (a, y)) h'.choose) * h_from1C.unit a h'.choose y else 1) ≠ 0
    rw [dite_eq_left h1.2]
    exact mul_ne_zero (hUh _ _ _ h1.2.choose_spec.2 h1in)
      (hFromC.2.2.2.2.2.2.2.2.2.2.1 a y _ h1.1 h1.2.choose_spec.1).1
  have hUg1 := hCompU h1_O (fun i y j a b => (hp1.2.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1)
  have hUg2 := hCompU h2_O (fun i y j a b => (hp2.2.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1)
  have hCompGerm : CalibratedAffineComparisonGermEq C1C C2C g1 g2 := by
    refine ⟨hB1.symm.trans (hB12.trans hB2), W, hW,
      fun p hp => ⟨(hIn1 p (hToW1 p hp)).2, (hIn2 p (hToW2 p hp)).2⟩,
      fun p q hp => (hMap1 p q (hToW1 p hp)).symm.trans
        ((hMap12 p q (hToW12 p hp)).trans (hMap2 p q (hToW2 p hp))),
      fun i1 i2 j y1 y2 hy1 hy2 hpW hSame hj1 hj2 => ?_⟩
    have hy1U : y1 ∈ C1C.U i1 := by change y1 ∈ O1_C.UY i1; rw [← hFromV]; exact hy1.1.1
    have hMpG1 : AtlasMapsTo C1C.O C1C.phi C2C.O C2C.phi g1.Vsrc g1.f (i1, y1) (g1.f (i1, y1)) :=
      ⟨(i1, y1), h4hb_same_refl hAt1C hy1U, hy1, h4hb_same_refl hAt2C (h4hb_in_mem hAt2C hj1).1⟩
    rcases (hMap1 (i1, y1) (g1.f (i1, y1)) (hToW1 _ hpW)).mpr hMpG1 with ⟨r0, hS1r0, hr0V, hfr0⟩
    rcases (hMap12 (i1, y1) (g1.f (i1, y1)) (hToW12 _ hpW)).mp
      ((hMap1 (i1, y1) (g1.f (i1, y1)) (hToW1 _ hpW)).mpr hMpG1) with ⟨r0', hS1r0', hr0'V, hfr0'⟩
    have hSr0_1 : AtlasSame C1C.O C1C.phi r0 (i1, y1) := h4hb_same_symm hAt1C hS1r0
    have hSr0_r0' : AtlasSame C1C.O C1C.phi r0 r0' := h4hb_same_trans hAt1C hSr0_1 hS1r0'
    have hSr0'_2 : AtlasSame C1C.O C1C.phi r0' (i2, y2) :=
      h4hb_same_trans hAt1C (h4hb_same_symm hAt1C hS1r0') hSame
    have hjr0 : AtlasInChart C2C.O (c1_C.affHom.f r0) j := (h4hb_same_trans hAt2C hfr0 (h4hb_in_same_coord hj1)).1
    have hjr0' : AtlasInChart C2C.O (c2_C.affHom.f r0') j := (h4hb_same_trans hAt2C hfr0' (h4hb_in_same_coord hj1)).1
    have h1 := hUS1 r0.1 i1 j r0.2 y1 hr0V hy1 (h4hb_in_same hAt1C hS1r0 (hToW1 _ hpW)) hSr0_1 hjr0 hj1
    have h12 := hUS12 r0.1 r0'.1 j r0.2 r0'.2 hr0V hr0'V (h4hb_in_same hAt1C hS1r0 (hToW12 _ hpW)) hSr0_r0' hjr0 hjr0'
    have h2 := hUS2 r0'.1 i2 j r0'.2 y2 hr0'V hy2 (h4hb_in_same hAt1C hS1r0' (hToW2 _ hpW)) hSr0'_2 hjr0' hj2
    have hc_r0_1 : C1C.c r0.1 i1 r0.2 ≠ 0 := h4hb_c_ne hAt1C hC1C.1.2.1.1 hSr0_1.1
    have hc_r0'_2 : C1C.c r0'.1 i2 r0'.2 ≠ 0 := h4hb_c_ne hAt1C hC1C.1.2.1.1 hSr0'_2.1
    have hc_1_2 : C1C.c i1 i2 y1 ≠ 0 := h4hb_c_ne hAt1C hC1C.1.2.1.1 hSame.1
    have hu1 : g1.unit i1 j y1 ≠ 0 := hUg1 i1 y1 j hy1 hj1
    have hu2 : g2.unit i2 j y2 ≠ 0 := hUg2 i2 y2 j hy2 hj2
    have hCycA : C1C.c i1 i2 y1 * C1C.c r0.1 i1 r0.2 = C1C.c r0.1 i2 r0.2 := by
      have h := hC1C.1.2.1.1.2.2 r0.1 i1 i2 r0.2 hSr0_1.1 (by rw [hSr0_1.2]; exact hSame.1)
      have hEq : (opToCalibratedAffine O1_C).phi r0.1 i1 r0.2 = y1 := hSr0_1.2
      rw [hEq] at h; exact h
    have hCycB : C1C.c r0'.1 i2 r0'.2 * C1C.c r0.1 r0'.1 r0.2 = C1C.c r0.1 i2 r0.2 := by
      have h := hC1C.1.2.1.1.2.2 r0.1 r0'.1 i2 r0.2 hSr0_r0'.1 (by rw [hSr0_r0'.2]; exact hSr0'_2.1)
      have hEq : (opToCalibratedAffine O1_C).phi r0.1 r0'.1 r0.2 = r0'.2 := hSr0_r0'.2
      rw [hEq] at h; exact h
    have hUeq : g2.unit i2 j y2 * C1C.c i1 i2 y1 = g1.unit i1 j y1 := by
      refine mul_right_cancel₀ hc_r0_1 ?_
      calc g2.unit i2 j y2 * C1C.c i1 i2 y1 * C1C.c r0.1 i1 r0.2
          = g2.unit i2 j y2 * (C1C.c i1 i2 y1 * C1C.c r0.1 i1 r0.2) := by ring
        _ = g2.unit i2 j y2 * (C1C.c r0'.1 i2 r0'.2 * C1C.c r0.1 r0'.1 r0.2) := by rw [hCycA, ← hCycB]
        _ = (g2.unit i2 j y2 * C1C.c r0'.1 i2 r0'.2) * C1C.c r0.1 r0'.1 r0.2 := by ring
        _ = g1.unit i1 j y1 * C1C.c r0.1 i1 r0.2 := by rw [h2.1, h12.1, ← h1.1]
    have hTorA := hC1C.2.2.2.1.2.2 r0.1 i1 i2 r0.2 hSr0_1.1 (by rw [hSr0_1.2]; exact hSame.1)
    have hTorB := hC1C.2.2.2.1.2.2 r0.1 r0'.1 i2 r0.2 hSr0_r0'.1 (by rw [hSr0_r0'.2]; exact hSr0'_2.1)
    rw [hSr0_1.2] at hTorA; rw [hSr0_r0'.2] at hTorB
    have hTorEq : C1C.a i1 i2 y1 + (C1C.c i1 i2 y1)⁻¹ * C1C.a r0.1 i1 r0.2 =
        C1C.a r0'.1 i2 r0'.2 + (C1C.c r0'.1 i2 r0'.2)⁻¹ * C1C.a r0.1 r0'.1 r0.2 := hTorA.symm.trans hTorB
    refine ⟨hUeq, ?_⟩
    have hScomb : (g1.unit i1 j y1)⁻¹ * C1C.a r0.1 i1 r0.2 + g1.shift i1 j y1 =
        (g2.unit i2 j y2 * C1C.c r0'.1 i2 r0'.2)⁻¹ * C1C.a r0.1 r0'.1 r0.2 +
          ((g2.unit i2 j y2)⁻¹ * C1C.a r0'.1 i2 r0'.2 + g2.shift i2 j y2) := by
      rw [h1.2, ← h12.2, ← h2.1, ← h2.2]
    have hInv1 : (g1.unit i1 j y1)⁻¹ = (g2.unit i2 j y2)⁻¹ * (C1C.c i1 i2 y1)⁻¹ := by
      rw [← hUeq, mul_inv]
    have hInv2 : (g2.unit i2 j y2 * C1C.c r0'.1 i2 r0'.2)⁻¹ =
        (g2.unit i2 j y2)⁻¹ * (C1C.c r0'.1 i2 r0'.2)⁻¹ := mul_inv _ _
    rw [hInv1, hInv2] at hScomb
    linear_combination -hScomb + (g2.unit i2 j y2)⁻¹ * hTorEq
  exact ⟨hA1.2.2.2.2.1 hO1 hO2 hO1C hO2C hRef1 hFromB hFromV hFromF hFromC
      hToB hToV hToI hToC hToCov hp1 hp2 hCompGerm,
    by rw [← hG1.2, hEq12.2, hG2.2]⟩

/-! ### 4. Main Proof (Helper 1D2b-a) -/

theorem S_h_4c2c_refinement_restriction_v1_v1
    (hA1 : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hDesc : T_h_4c2c_refinement_op_module_descent_v1)
    (hFaith : T_h_4c2c_rooted_faithfulness_v1)
    (hRefSlice : T_h_1_refined_slit_root_slice_v1)
    (hGluing : T_h_4c2c_fixed_slice_designated_root_gluing_v1) :
    T_h_4c2c_refinement_restriction_v1 :=
  ⟨⟨fun hO1 hO2 hO1' hO2' hRef1 hFromB hFromV hFromF hFromC hToB hToV hToI hToC hToCov hp1 hp2 hEq =>
      ⟨hA1.2.2.2.2.1 hO1 hO2 hO1' hO2' hRef1 hFromB hFromV hFromF hFromC hToB hToV hToI hToC hToCov hp1 hp2 hEq.1, hEq.2⟩,
    hA1.2.2.2.1.2.2.2.2⟩,
   fun Cs Ct hO1 hO2 hO1' hO2' hRef1 hRef2 hSky1 hSky2 hSky1' hSky2' hNear1 hNear2
       hFromB hFromV hFromF hFromC hToB hToV hToI hToC hToCov hSubSrc hStdS hStdT hKeepS hKeepT hFlatS hFlatT hc => by
     rcases h4hb_restrict_rooted hA1 hDesc hRefSlice hGluing Cs Ct hO1 hO2 hO1' hO2' hRef1 hRef2
       hSky1 hSky2 hSky1' hSky2' hNear1 hNear2 hFromB hFromV hFromF hFromC hToB hToV hToI hToC hToCov
       hSubSrc hStdS hStdT hKeepS hKeepT hFlatS hFlatT hc with
       ⟨c', γ, δ, fγ, fδ, Cs', Ct', old1, old2, hc'0, hRest⟩
     exact ⟨c', γ, δ, fγ, fδ, Cs', Ct', old1, old2, hc'0, hRest⟩,
   fun Cs Ct1 Ct2 Cs' Ct1' Ct2' hO1 hO2 hO1' hO2' hRef1 hRef2 hSky2 hSky2'
       hFromB hFromV hFromF hFromC hToB hToV hToI hToC hToCov hStd1 hStd1' hCtEq hCtEq'
       hc1 hc2 hc1' hc2' hG1 hG2 =>
     h4hb_part1a_equiv hA1 hFaith Cs Ct1 Ct2 Cs' Ct1' Ct2' hO1 hO2 hO1' hO2' hRef1 hRef2 hSky2 hSky2'
       hFromB hFromV hFromF hFromC hToB hToV hToI hToC hToCov hStd1 hStd1' hCtEq hCtEq'
       hc1 hc2 hc1' hc2' hG1 hG2,
   fun hO1 hO2 hO1C hO2C hRef1 hRef2 hFromB hFromV hFromF hFromC hToB hToV hToI hToC hToCov hp1 hp2 hG1 hG2 hEqC =>
     h4hb_part1b_converse hA1 hO1 hO2 hO1C hO2C hRef1 hRef2 hFromB hFromV hFromF hFromC hToB hToV hToI hToC hToCov
       hp1 hp2 hG1 hG2 hEqC⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
