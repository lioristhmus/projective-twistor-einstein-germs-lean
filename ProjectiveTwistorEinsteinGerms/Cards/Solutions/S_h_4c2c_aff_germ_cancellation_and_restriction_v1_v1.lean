module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_aff_germ_cancellation_and_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_two_way_atlas_graph_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix Classical

/-! ### 1. Projection, Atlas, and Refinement Helpers -/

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
    (hAt'.2.2.2.1 k j).differentiableAt ((hAt'.2.1 k j).1.mem_nhds hjk)
  refine (hDphi.comp y hDiff).congr_of_eventuallyEq ?_
  filter_upwards [hEvIn, hDiff.continuousAt.preimage_mem_nhds ((hAt'.2.1 k j).1.mem_nhds hjk)] with w hw1 hw2
  have hS : AtlasSame O' phi' (f (i, w)) (j, phi' k j (atlasCoord phi' (f (i, w)) k)) :=
    h4hb_same_trans hAt' (h4hb_in_same_coord hw1) ⟨(hw2 : atlasCoord phi' (f (i, w)) k ∈ O' k j), rfl⟩
  exact hS.2

private lemma h4hb_ref_same_of_fromHom {Lam : ℂ} {ι α : Type}
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple α}
    {ref : α → ι} {h_from : CalibratedAffineHom α ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hO' : IsIndependentOperatorObjectV2 Lam O')
    (hV : h_from.Vsrc = O'.UY) (hf : h_from.f = fun p => (ref p.1, p.2))
    (hComp : IsCalibratedAffineComparison (opToCalibratedAffine O') (opToCalibratedAffine O) h_from)
    {a b : α} {y z : P9Pt} (hy : y ∈ O'.UY a) (hz : z ∈ O'.UY b)
    (hSame : AtlasSame O.OY O.phiY (ref a, y) (ref b, z)) :
    AtlasSame O'.OY O'.phiY (a, y) (b, z) := by
  have hAt := h4hb_at hO; have hAt' := h4hb_at hO'
  have hMa : AtlasMapsTo O'.OY O'.phiY O.OY O.phiY h_from.Vsrc h_from.f (a, y) (ref a, y) :=
    ⟨(a, y), h4hb_same_refl hAt' hy, by rwa [hV],
      by rw [hf]; exact h4hb_same_refl hAt ((hAt.2.1 _ _).2 hSame.1)⟩
  have hMb : AtlasMapsTo O'.OY O'.phiY O.OY O.phiY h_from.Vsrc h_from.f (b, z) (ref b, z) :=
    ⟨(b, z), h4hb_same_refl hAt' hz, by rwa [hV],
      by rw [hf]; exact h4hb_same_refl hAt ((hAt.2.1 _ _).2 (h4hb_same_symm hAt hSame).1)⟩
  rcases hComp.2.2.2.2.2.2.2.1 _ _ hMa with ⟨r1, hr1, hr1V, hfr1⟩
  rcases hComp.2.2.2.2.2.2.2.1 _ _ hMb with ⟨r2, hr2, hr2V, hfr2⟩
  have hr12 := h4hb_same_trans hAt (h4hb_same_symm hAt hr1) (h4hb_same_trans hAt hSame hr2)
  exact h4hb_same_trans hAt' (h4hb_same_symm hAt' hfr1)
    (h4hb_same_trans hAt' (hComp.2.2.2.2.2.2.1.1 r1 r2 hr1V hr2V hr12) hfr2)

private lemma h4hb_ref_same_of_toHom {Lam : ℂ} {κ β : Type}
    {O : IndependentOperatorTuple κ} {O' : IndependentOperatorTuple β}
    {ref : β → κ} {h_to : CalibratedAffineHom κ β}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hO' : IsIndependentOperatorObjectV2 Lam O')
    (hV : h_to.Vtgt = O'.UY) (hfInv : h_to.fInv = fun p => (ref p.1, p.2))
    (hComp : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O') h_to)
    {a b : β} {y z : P9Pt} (hy : y ∈ O'.UY a) (hz : z ∈ O'.UY b)
    (hSame : AtlasSame O.OY O.phiY (ref a, y) (ref b, z)) :
    AtlasSame O'.OY O'.phiY (a, y) (b, z) := by
  have hAt := h4hb_at hO; have hAt' := h4hb_at hO'
  have hMa : AtlasMapsTo O'.OY O'.phiY O.OY O.phiY h_to.Vtgt h_to.fInv (a, y) (ref a, y) :=
    ⟨(a, y), h4hb_same_refl hAt' hy, by rwa [hV],
      by rw [hfInv]; exact h4hb_same_refl hAt ((hAt.2.1 _ _).2 hSame.1)⟩
  have hMb : AtlasMapsTo O'.OY O'.phiY O.OY O.phiY h_to.Vtgt h_to.fInv (b, z) (ref b, z) :=
    ⟨(b, z), h4hb_same_refl hAt' hz, by rwa [hV],
      by rw [hfInv]; exact h4hb_same_refl hAt ((hAt.2.1 _ _).2 (h4hb_same_symm hAt hSame).1)⟩
  rcases hComp.2.2.2.2.2.2.2.2.1 _ _ hMa with ⟨r1, hr1, hr1V, hfr1⟩
  rcases hComp.2.2.2.2.2.2.2.2.1 _ _ hMb with ⟨r2, hr2, hr2V, hfr2⟩
  have hr12 := h4hb_same_trans hAt (h4hb_same_symm hAt hr1) (h4hb_same_trans hAt hSame hr2)
  exact h4hb_same_trans hAt' (h4hb_same_symm hAt' hfr1)
    (h4hb_same_trans hAt' (hComp.2.2.2.2.2.1.1 r1 r2 hr1V hr2V hr12) hfr2)

private lemma h4hb_ref_trans {Lam : ℂ} {ι α β : Type} [Fintype α] [Fintype β]
    {O : IndependentOperatorTuple ι} {O1 : IndependentOperatorTuple α}
    {O2 : IndependentOperatorTuple β} {r1 : α → ι} {r2 : β → α}
    (hO : IsIndependentOperatorObjectV2 Lam O)
    (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (h1 : IsOpFiniteRefinementV2 O O1 r1) (h2 : IsOpFiniteRefinementV2 O1 O2 r2) :
    IsOpFiniteRefinementV2 O O2 (r1 ∘ r2) := by
  have hAt := h4hb_at hO; have hAt1 := h4hb_at hO1
  refine ⟨fun a => ⟨(h2.1 a).1.trans (h1.1 (r2 a)).1, (h2.1 a).2.1.trans (h1.1 (r2 a)).2.1,
      (h2.1 a).2.2.trans (h1.1 (r2 a)).2.2⟩,
    fun a b => ⟨(h2.2.1 a b).1.trans (h1.2.1 (r2 a) (r2 b)).1,
      (h2.2.1 a b).2.trans (h1.2.1 (r2 a) (r2 b)).2⟩,
    fun a b c => (h2.2.2.1 a b c).trans (h1.2.2.1 (r2 a) (r2 b) (r2 c)),
    fun a b c d => (h2.2.2.2.1 a b c d).trans (h1.2.2.2.1 (r2 a) (r2 b) (r2 c) (r2 d)),
    ?_, h2.2.2.2.2.2.1,
    fun a b y hy => ⟨(h2.2.2.2.2.2.2.1 a b y hy).1.trans
        (h1.2.2.2.2.2.2.1 (r2 a) (r2 b) y ((h2.2.1 a b).1 hy)).1,
      (h2.2.2.2.2.2.2.1 a b y hy).2.1.trans
        (h1.2.2.2.2.2.2.1 (r2 a) (r2 b) y ((h2.2.1 a b).1 hy)).2.1,
      (h2.2.2.2.2.2.2.1 a b y hy).2.2.trans
        (h1.2.2.2.2.2.2.1 (r2 a) (r2 b) y ((h2.2.1 a b).1 hy)).2.2⟩,
    fun a y hy => (h2.2.2.2.2.2.2.2.1 a y hy).trans (h1.2.2.2.2.2.2.2.1 (r2 a) y ((h2.1 a).2.1 hy)),
    fun a b d q hq => (h2.2.2.2.2.2.2.2.2.1 a b d q hq).trans
      (h1.2.2.2.2.2.2.2.2.1 (r2 a) (r2 b) d q ((h2.2.1 a b).2 hq)),
    fun a b Vs Vt m P h1o h1c h1s h2o h2c h2s hM hP d q hq =>
      (h2.2.2.2.2.2.2.2.2.2.1 a b Vs Vt m P h1o h1c h1s h2o h2c h2s hM hP d q hq).trans <|
      h1.2.2.2.2.2.2.2.2.2.1 (r2 a) (r2 b) Vs Vt m P h1o h1c (h1s.trans (h2.1 b).2.2) h2o h2c
        (h2s.trans (h2.2.1 a b).2) (fun q' hq' => by
          have hy := (h4hb_oop hO2 a b).1 (h2s hq')
          have hEq := h2.2.2.2.2.2.2.1 a b _ hy
          have hM' := hM hq'
          simpa only [f1ContactSymplect, hEq.1, hEq.2.1] using hM') hP d q hq,
    fun a b c d q hq => (h2.2.2.2.2.2.2.2.2.2.2.1 a b c d q hq).trans
      (h1.2.2.2.2.2.2.2.2.2.2.1 (r2 a) (r2 b) (r2 c) d q (h2.2.2.1 a b c hq)),
    ?_,
    fun a b x ab1 ab2 p => (h2.2.2.2.2.2.2.2.2.2.2.2.2.1 a b x ab1 ab2 p).trans
      (h1.2.2.2.2.2.2.2.2.2.2.2.2.1 (r2 a) (r2 b) x ab1 ab2 p),
    fun a b x ab1 ab2 p => (h2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a b x ab1 ab2 p).trans
      (h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (r2 a) (r2 b) x ab1 ab2 p),
    fun a b x => (h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a b x).trans
      (h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (r2 a) (r2 b) x),
    fun a b x ab1 ab2 p => (h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a b x ab1 ab2 p).trans
      (h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (r2 a) (r2 b) x ab1 ab2 p),
    h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · filter_upwards [h1.2.2.2.2.1, h2.2.2.2.2.1] with x hx1 hx2 ab1 ab2 z
    have hLift : ∀ a : β, AtlasInChart O2.OY (O2.Q x ab1 ab2 z) a →
        AtlasSame O.OY O.phiY (r1 (r2 a), atlasCoord O2.phiY (O2.Q x ab1 ab2 z) a) (O.Q x ab1 ab2 z) ∧
        O2.tau x ab1 ab2 z a = O.tau x ab1 ab2 z (r1 (r2 a)) := fun a ha => by
      have h2a := (hx2 ab1 ab2 z).2 a ha
      have h1in : AtlasInChart O1.OY (O1.Q x ab1 ab2 z) (r2 a) := (h4hb_same_symm hAt1 h2a.1).1
      have h1c : atlasCoord O1.phiY (O1.Q x ab1 ab2 z) (r2 a) = atlasCoord O2.phiY (O2.Q x ab1 ab2 z) a :=
        (h4hb_same_symm hAt1 h2a.1).2
      have h1a := (hx1 ab1 ab2 z).2 (r2 a) h1in
      rw [h1c] at h1a
      exact ⟨h1a.1, h2a.2.trans h1a.2⟩
    rcases (hx2 ab1 ab2 z).1 with ⟨a, ha, _⟩
    exact ⟨⟨a, ha, (hLift a ha).1⟩, hLift⟩
  · filter_upwards [h1.2.2.2.2.1, h2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.2.2.1] with x hx1s hx2s hx1 hx2
    refine ⟨fun a => (hx2.1 a).trans (hx1.1 (r2 a)), fun a U W m d P v hL hP hv => ?_,
      fun a b Ws Wt d v hOv hv => ?_, fun a q => (hx2.2.2.2 a q).trans (hx1.2.2.2 (r2 a) q)⟩
    · have hL1 : OpModDomLiftsInto O1 x (r2 a) U W := by
        refine ⟨hL.1, hL.2.1, hL.2.2.1.trans (h2.1 a).2.2, hL.2.2.2.1, hL.2.2.2.2.1,
          hL.2.2.2.2.2.1.trans (hx2.1 a), fun pt hpt => ?_⟩
        have h2pt := hL.2.2.2.2.2.2 pt hpt
        have hS2 := (hx2s (O2.modPatch a).1 (O2.modPatch a).2 pt.1).2 a h2pt.1
        have hPatch : O2.modPatch a = O1.modPatch (r2 a) := (h2.1 a).1
        rw [hPatch] at hS2 h2pt
        have hIn1 := (h4hb_same_symm hAt1 hS2.1).1
        have hEq1 : atlasCoord O1.phiY (O1.Q x (O1.modPatch (r2 a)).1 (O1.modPatch (r2 a)).2 pt.1) (r2 a) =
            atlasCoord O2.phiY (O2.Q x (O1.modPatch (r2 a)).1 (O1.modPatch (r2 a)).2 pt.1) a :=
          (h4hb_same_symm hAt1 hS2.1).2
        exact ⟨hIn1, by rw [hEq1]; exact h2pt.2⟩
      exact fun k pt hpt => (hx2.2.1 a U W m d P v hL hP hv k pt hpt).trans
        (hx1.2.1 (r2 a) U W m d P v hL1 hP hv k pt hpt)
    · have hOv1 : OpModOvPair O1 x (r2 a) (r2 b) Ws Wt := by
        have hMem : ∀ (u v : β) (pt : (ℂ × ℂ) × ℂ), pt ∈ opModDomOv O2 x u v →
            pt ∈ opModDomOv O1 x (r2 u) (r2 v) := fun u v pt hpt => by
          have hPu := (h2.1 u).1; have hPv := (h2.1 v).1
          have hSu := (hx2s (O2.modPatch u).1 (O2.modPatch u).2 pt.1).2 u hpt.2.2.2.1
          have hSv := (hx2s (O2.modPatch u).1 (O2.modPatch u).2 pt.1).2 v hpt.2.2.2.2.1
          have hIu : AtlasInChart O1.OY (O1.Q x (O1.modPatch (r2 u)).1 (O1.modPatch (r2 u)).2 pt.1) (r2 u) := by
            rw [← hPu]; exact (h4hb_same_symm hAt1 hSu.1).1
          have hIv : AtlasInChart O1.OY (O1.Q x (O1.modPatch (r2 u)).1 (O1.modPatch (r2 u)).2 pt.1) (r2 v) := by
            rw [← hPu]; exact (h4hb_same_symm hAt1 hSv.1).1
          have hEqC : atlasCoord O1.phiY (O1.Q x (O1.modPatch (r2 u)).1 (O1.modPatch (r2 u)).2 pt.1) (r2 u) =
              atlasCoord O2.phiY (O2.Q x (O2.modPatch u).1 (O2.modPatch u).2 pt.1) u := by
            rw [← hPu]; exact (h4hb_same_symm hAt1 hSu.1).2
          exact ⟨hx2.1 u hpt.1, by simpa [hPu, hPv] using hpt.2.1, by simpa [hPu, hPv] using hpt.2.2.1,
            hIu, hIv, by rw [hEqC]; exact (h2.2.1 u v).2 hpt.2.2.2.2.2.1,
            by rw [← hPu, ← hPv]; exact hx2.1 v hpt.2.2.2.2.2.2⟩
        exact ⟨hOv.1, hOv.2.1, fun pt hpt => hMem b a pt (hOv.2.2.1 hpt),
          hOv.2.2.2.1, hOv.2.2.2.2.1, fun pt hpt => hMem a b pt (hOv.2.2.2.2.2.1 hpt),
          fun pt hpt => by rw [← (h2.1 a).1, ← (h2.1 b).1]; exact hOv.2.2.2.2.2.2 pt hpt⟩
      exact fun k pt hpt => (hx2.2.2.1 a b Ws Wt d v hOv hv k pt hpt).trans
        (hx1.2.2.1 (r2 a) (r2 b) Ws Wt d v hOv1 hv k pt hpt)


private lemma h4hb_affGerm_refl {Lam : ℂ} {ι κ : Type}
    {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    (_hC1 : IsCalibratedAffineObject Lam C1) (hC2 : IsCalibratedAffineObject Lam C2)
    {h : CalibratedAffineHom ι κ}
    (hV : IsAtlasNbhd C1.U C1.O C1.phi h.Vsrc {p | ∃ a b z, p = C1.Q 0 a b z})
    (hCoc : ∀ i i' j j' y y', y ∈ h.Vsrc i → y' ∈ h.Vsrc i' →
      AtlasSame C1.O C1.phi (i, y) (i', y') →
      AtlasInChart C2.O (h.f (i, y)) j → AtlasInChart C2.O (h.f (i', y')) j' →
      h.unit i' j' y' * C1.c i i' y = C2.c j j' (atlasCoord C2.phi (h.f (i, y)) j) * h.unit i j y ∧
      (h.unit i' j' y')⁻¹ * C1.a i i' y + h.shift i' j' y' =
        (C2.c j j' (atlasCoord C2.phi (h.f (i, y)) j))⁻¹ * h.shift i j y +
          C2.a j j' (atlasCoord C2.phi (h.f (i, y)) j)) :
    CalibratedAffineComparisonGermEq C1 C2 h h :=
  ⟨EventuallyEq.rfl, h.Vsrc, hV, fun _ hp => ⟨hp, hp⟩, fun _ _ _ => Iff.rfl,
    fun i i2 j y y2 hy1 hy2 _ hSame hj1 hj2 => by
      have hc := hCoc i i2 j j y y2 hy1 hy2 hSame hj1 hj2
      have hjU := (h4hb_in_mem hC2.1.1 hj1).2
      rw [hC2.1.2.1.1.2.1 j _ hjU, one_mul, inv_one, one_mul, hC2.2.2.2.1.2.1 j _ hjU, add_zero] at hc
      exact hc⟩

private lemma h4hb_affGerm_symm {Lam : ℂ} {ι κ : Type}
    {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    (hC1 : IsCalibratedAffineObject Lam C1) {h1 h2 : CalibratedAffineHom ι κ}
    (hU2 : ∀ i y j, y ∈ h2.Vsrc i → AtlasInChart C2.O (h2.f (i, y)) j → h2.unit i j y ≠ 0)
    (hEq : CalibratedAffineComparisonGermEq C1 C2 h1 h2) :
    CalibratedAffineComparisonGermEq C1 C2 h2 h1 := by
  rcases hEq with ⟨hBase, W, hW, hWin, hMap, hUS⟩
  refine ⟨hBase.symm, W, hW, fun p hp => (hWin p hp).symm, fun p q hp => (hMap p q hp).symm,
    fun i i2 j y y2 hy2 hy1 hW1 hSame hj2 hj1 => ?_⟩
  have hSame' := h4hb_same_symm hC1.1.1 hSame
  rcases hUS i2 i j y2 y hy1 hy2 (h4hb_in_same hC1.1.1 hSame hW1) hSame' hj1 hj2 with ⟨hu, hs⟩
  have h1c := hC1.1.2.1.1.2.2 i2 i i2 y2 hSame'.1 (by rw [hSame'.2]; exact hSame.1)
  rw [hSame'.2, hC1.1.2.1.1.2.1 i2 y2 ((hC1.1.1.2.1 i2 i).2 hSame'.1)] at h1c
  have h1a := hC1.2.2.2.1.2.2 i2 i i2 y2 hSame'.1 (by rw [hSame'.2]; exact hSame.1)
  rw [hSame'.2, hC1.2.2.2.1.2.1 i2 y2 ((hC1.1.1.2.1 i2 i).2 hSame'.1)] at h1a
  refine ⟨by rw [← hu, mul_assoc, mul_comm (C1.c i2 i y2), h1c, mul_one], ?_⟩
  have hcinv : C1.c i i2 y = (C1.c i2 i y2)⁻¹ := eq_inv_of_mul_eq_one_left h1c
  have ha_eq : C1.a i i2 y = -((C1.c i i2 y)⁻¹ * C1.a i2 i y2) := by linear_combination -h1a
  have hsh : h2.shift i j y = h1.shift i2 j y2 - (h2.unit i j y)⁻¹ * C1.a i2 i y2 := by
    linear_combination hs
  rw [ha_eq, ← hu, mul_inv, hcinv, inv_inv, hsh]
  field_simp [hU2 i y j hy2 hj2, h4hb_c_ne hC1.1.1 hC1.1.2.1.1 hSame'.1]; ring

private lemma h4hb_affGerm_trans {Lam : ℂ} {ι κ : Type}
    {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    (hC1 : IsCalibratedAffineObject Lam C1) (hC2 : IsCalibratedAffineObject Lam C2)
    {h1 h2 h3 : CalibratedAffineHom ι κ}
    (hR2 : ∀ p q : ι × P9Pt, p.2 ∈ h2.Vsrc p.1 → q.2 ∈ h2.Vsrc q.1 →
      AtlasSame C1.O C1.phi p q → AtlasSame C2.O C2.phi (h2.f p) (h2.f q))
    (hU3 : ∀ i y j, y ∈ h3.Vsrc i → AtlasInChart C2.O (h3.f (i, y)) j → h3.unit i j y ≠ 0)
    (h12 : CalibratedAffineComparisonGermEq C1 C2 h1 h2)
    (h23 : CalibratedAffineComparisonGermEq C1 C2 h2 h3) :
    CalibratedAffineComparisonGermEq C1 C2 h1 h3 := by
  rcases h12 with ⟨hB12, W1, hW1, hIn1, hMap1, hUS1⟩
  rcases h23 with ⟨hB23, W2, hW2, hIn2, hMap2, hUS2⟩
  let W := fun i => {y ∈ W1 i | ∃ j, y ∈ C1.O i j ∧ C1.phi i j y ∈ W2 j}
  have hto1 : ∀ p, AtlasIn C1.O C1.phi W p → AtlasIn C1.O C1.phi W1 p :=
    fun _ ⟨q, hpq, hq⟩ => ⟨q, hpq, hq.1⟩
  have hto2 : ∀ p, AtlasIn C1.O C1.phi W p → AtlasIn C1.O C1.phi W2 p :=
    fun _ ⟨q, hpq, _, j, hO, hq2⟩ => ⟨(j, C1.phi q.1 j q.2), h4hb_same_trans hC1.1.1 hpq ⟨hO, rfl⟩, hq2⟩
  refine ⟨hB12.trans hB23, W, h4hb_nbhd_inter hC1.1.1 hW1 hW2,
    fun p hp => ⟨(hIn1 p (hto1 p hp)).1, (hIn2 p (hto2 p hp)).2⟩,
    fun p q hp => (hMap1 p q (hto1 p hp)).trans (hMap2 p q (hto2 p hp)),
    fun i i3 j y y3 hy1 hy3 hWp hSame hj1 hj3 => ?_⟩
  rcases (hIn1 (i, y) (hto1 _ hWp)).2 with ⟨⟨i2, y2⟩, hS12, hy2V⟩
  have hS23 := h4hb_same_trans hC1.1.1 (h4hb_same_symm hC1.1.1 hS12) hSame
  have hj2 : AtlasInChart C2.O (h2.f (i2, y2)) j :=
    (h4hb_mapsTo_eval hC2.1.1 hR2 hy2V (h4hb_mapsTo_congr hC1.1.1 hC2.1.1 hS12
      (h4hb_same_refl hC2.1.1 (h4hb_in_mem hC2.1.1 hj1).2)
      ((hMap1 _ _ (hto1 _ hWp)).mp ⟨(i, y), h4hb_same_refl hC1.1.1 ((hC1.1.1.2.1 i i3).2 hSame.1),
        hy1, h4hb_in_same_coord hj1⟩))).1
  rcases hUS1 i i2 j y y2 hy1 hy2V (hto1 _ hWp) hS12 hj1 hj2 with ⟨hu12, hs12⟩
  rcases hUS2 i2 i3 j y2 y3 hy2V hy3 (h4hb_in_same hC1.1.1 hS12 (hto2 _ hWp)) hS23 hj2 hj3 with ⟨hu23, hs23⟩
  have hc_coc : C1.c i2 i3 y2 * C1.c i i2 y = C1.c i i3 y := by
    have := hC1.1.2.1.1.2.2 i i2 i3 y hS12.1 (by rw [hS12.2]; exact hS23.1); rwa [hS12.2] at this
  have ha_coc : (C1.c i2 i3 y2)⁻¹ * C1.a i i2 y + C1.a i2 i3 y2 = C1.a i i3 y := by
    have := hC1.2.2.2.1.2.2 i i2 i3 y hS12.1 (by rw [hS12.2]; exact hS23.1)
    rw [hS12.2] at this; linear_combination -this
  have hu2ne : h2.unit i2 j y2 ≠ 0 := by
    rw [← hu23]; exact mul_ne_zero (hU3 i3 y3 j hy3 hj3) (h4hb_c_ne hC1.1.1 hC1.1.2.1.1 hS23.1)
  refine ⟨by rw [← hc_coc, ← mul_assoc, hu23, hu12], ?_⟩
  rw [← ha_coc, ← hs12, ← hs23, ← hu23]
  field_simp [hu2ne, hU3 i3 y3 j hy3 hj3, h4hb_c_ne hC1.1.1 hC1.1.2.1.1 hS23.1]; ring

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
    (hU23 : ∀ j w k, w ∈ h23.Vsrc j → AtlasInChart C3.O (h23.f (j, w)) k → h23.unit j k w ≠ 0)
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
  rw [h1.2, ← h2.2, ← h2.1, mul_inv]
  field_simp [hU23 j' w' k hex.choose_spec.2 hk', h4hb_c_ne hC2.1.1 hC2.1.2.1.1 hSW.1]; ring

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
          C3.a k k' (atlasCoord C3.phi (h23.f (j, w)) k))
    (hU12 : ∀ i y j, y ∈ h12.Vsrc i → AtlasInChart C2.O (h12.f (i, y)) j → h12.unit i j y ≠ 0)
    (hU23 : ∀ j w k, w ∈ h23.Vsrc j → AtlasInChart C3.O (h23.f (j, w)) k → h23.unit j k w ≠ 0) :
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
  have hu23 := hU23 j' w' k' hy'.2.choose_spec.2 hk'
  have hc2 := h4hb_c_ne hC2.1.1 hC2.1.2.1.1 hSW.1
  have hc3 : C3.c k k' (atlasCoord C3.phi (h23.f (j, w)) k) ≠ 0 :=
    left_ne_zero_of_mul (by rw [← h2.1]; exact mul_ne_zero hu23 hc2)
  refine ⟨by rw [mul_assoc, h1.1, ← mul_assoc, h2.1, mul_assoc], ?_⟩
  calc (h23.unit j' k' w' * h12.unit i' j' y')⁻¹ * C1.a i i' y +
        ((h23.unit j' k' w')⁻¹ * h12.shift i' j' y' + h23.shift j' k' w')
      = (h23.unit j' k' w')⁻¹ * ((h12.unit i' j' y')⁻¹ * C1.a i i' y + h12.shift i' j' y') +
        h23.shift j' k' w' := by
          field_simp [hu23, hU12 i' y' j' hy'.1 hy'.2.choose_spec.1]; ring
    _ = (h23.unit j' k' w' * C2.c j j' w)⁻¹ * h12.shift i j y +
        ((h23.unit j' k' w')⁻¹ * C2.a j j' w + h23.shift j' k' w') := by
          rw [h1.2]; field_simp [hu23, hc2]; ring
    _ = (C3.c k k' (atlasCoord C3.phi (h23.f (j, w)) k))⁻¹ *
        ((h23.unit j k w)⁻¹ * h12.shift i j y + h23.shift j k w) +
        C3.a k k' (atlasCoord C3.phi (h23.f (j, w)) k) := by
          rw [h2.1, h2.2]; field_simp [hU23 j w k hy.2.choose_spec.2 hk, hc3]; ring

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
    (hU2 : ∀ i y j, y ∈ h2.Vsrc i → AtlasInChart C2.O (h2.f (i, y)) j → h2.unit i j y ≠ 0)
    (hEval : ∀ i y, y ∈ W i → y ∈ h1.Vsrc i ∧ y ∈ h2.Vsrc i ∧
      AtlasSame C2.O C2.phi (h1.f (i, y)) (h2.f (i, y)) ∧
      ∀ j, AtlasInChart C2.O (h1.f (i, y)) j → h1.unit i j y = h2.unit i j y ∧ h1.shift i j y = h2.shift i j y) :
    CalibratedAffineComparisonGermEq C1 C2 h1 h2 := by
  refine ⟨hBase, W, hW,
    fun _ ⟨q, hpq, hq⟩ => ⟨⟨q, hpq, (hEval q.1 q.2 hq).1⟩, ⟨q, hpq, (hEval q.1 q.2 hq).2.1⟩⟩,
    fun p q ⟨r, hpr, hr⟩ => let he := hEval r.1 r.2 hr
      ⟨fun ⟨p0, hpp0, hp01, hf⟩ => ⟨r, hpr, he.2.1,
          h4hb_same_trans hC2.1.1 (h4hb_same_symm hC2.1.1 he.2.2.1)
            (h4hb_same_trans hC2.1.1 (hR1 r p0 he.1 hp01
              (h4hb_same_trans hC1.1.1 (h4hb_same_symm hC1.1.1 hpr) hpp0)) hf)⟩,
       fun ⟨p0, hpp0, hp02, hf⟩ => ⟨r, hpr, he.1,
          h4hb_same_trans hC2.1.1 he.2.2.1
            (h4hb_same_trans hC2.1.1 (hR2 r p0 he.2.1 hp02
              (h4hb_same_trans hC1.1.1 (h4hb_same_symm hC1.1.1 hpr) hpp0)) hf)⟩⟩,
    fun a1 a2 b y1 y2 hy1 hy2 ⟨r, hpr, hr⟩ hSame hb1 hb2 => ?_⟩
  have hEr := hEval r.1 r.2 hr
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
    rw [hSra1.2] at this; linear_combination -this
  have hc_r := h4hb_c_ne hC1.1.1 hC1.1.2.1.1 hSra1.1
  have hEqU : h2.unit a2 b y2 * C1.c a1 a2 y1 = h1.unit a1 b y1 :=
    mul_right_cancel₀ hc_r (by rw [mul_assoc, hc_coc, hC2c.1, ← hC1c.1])
  have hs1 : h1.shift a1 b y1 = h1.shift r.1 b r.2 - (h1.unit a1 b y1)⁻¹ * C1.a r.1 a1 r.2 := by
    linear_combination hC1c.2
  have hs2 : h2.shift a2 b y2 = h1.shift r.1 b r.2 - (h2.unit a2 b y2)⁻¹ * C1.a r.1 a2 r.2 := by
    linear_combination hC2c.2
  refine ⟨hEqU, ?_⟩
  rw [hs1, hs2, ← ha_coc, ← hEqU]
  field_simp [hU2 a2 y2 b hy2 hb2, hc_r, h4hb_c_ne hC1.1.1 hC1.1.2.1.1 hSame.1]; ring

private lemma h4hb_compAff_germ_congr {Lam : ℂ} {ι₁ ι₂ ι₃ : Type}
    {C1 : CalibratedAffineTuple ι₁} {C2 : CalibratedAffineTuple ι₂} {C3 : CalibratedAffineTuple ι₃}
    (hC1 : IsCalibratedAffineObject Lam C1) (hC2 : IsCalibratedAffineObject Lam C2)
    (hC3 : IsCalibratedAffineObject Lam C3)
    {h12 h12' : CalibratedAffineHom ι₁ ι₂} {h23 h23' : CalibratedAffineHom ι₂ ι₃}
    (hB12c : ContinuousAt h12.base 0) (hB120 : h12.base 0 = 0)
    (hV12 : IsAtlasNbhd C1.U C1.O C1.phi h12.Vsrc {p | ∃ a b z, p = C1.Q 0 a b z})
    (hV12' : IsAtlasNbhd C1.U C1.O C1.phi h12'.Vsrc {p | ∃ a b z, p = C1.Q 0 a b z})
    (_hV23 : IsAtlasNbhd C2.U C2.O C2.phi h23.Vsrc {p | ∃ a b z, p = C2.Q 0 a b z})
    (_hV23' : IsAtlasNbhd C2.U C2.O C2.phi h23'.Vsrc {p | ∃ a b z, p = C2.Q 0 a b z})
    (hM12 : IsAtlasMapOn C1.O C1.phi C2.O C2.phi h12.Vsrc h12.f)
    (hM12' : IsAtlasMapOn C1.O C1.phi C2.O C2.phi h12'.Vsrc h12'.f)
    (hM23 : IsAtlasMapOn C2.O C2.phi C3.O C3.phi h23.Vsrc h23.f)
    (hM23' : IsAtlasMapOn C2.O C2.phi C3.O C3.phi h23'.Vsrc h23'.f)
    (hSky12 : ∀ a b z, ∃ a' b' z', AtlasMapsTo C1.O C1.phi C2.O C2.phi h12.Vsrc h12.f
      (C1.Q 0 a b z) (C2.Q 0 a' b' z'))
    (_hU12 : ∀ i y j, y ∈ h12.Vsrc i → AtlasInChart C2.O (h12.f (i, y)) j → h12.unit i j y ≠ 0)
    (hU12' : ∀ i y j, y ∈ h12'.Vsrc i → AtlasInChart C2.O (h12'.f (i, y)) j → h12'.unit i j y ≠ 0)
    (hU23 : ∀ j w k, w ∈ h23.Vsrc j → AtlasInChart C3.O (h23.f (j, w)) k → h23.unit j k w ≠ 0)
    (hU23' : ∀ j w k, w ∈ h23'.Vsrc j → AtlasInChart C3.O (h23'.f (j, w)) k → h23'.unit j k w ≠ 0)
    (hCoc12 : ∀ i i' j j' y y', y ∈ h12.Vsrc i → y' ∈ h12.Vsrc i' →
      AtlasSame C1.O C1.phi (i, y) (i', y') → AtlasInChart C2.O (h12.f (i, y)) j →
      AtlasInChart C2.O (h12.f (i', y')) j' →
      h12.unit i' j' y' * C1.c i i' y = C2.c j j' (atlasCoord C2.phi (h12.f (i, y)) j) * h12.unit i j y ∧
      (h12.unit i' j' y')⁻¹ * C1.a i i' y + h12.shift i' j' y' =
        (C2.c j j' (atlasCoord C2.phi (h12.f (i, y)) j))⁻¹ * h12.shift i j y +
          C2.a j j' (atlasCoord C2.phi (h12.f (i, y)) j))
    (hCoc12' : ∀ i i' j j' y y', y ∈ h12'.Vsrc i → y' ∈ h12'.Vsrc i' →
      AtlasSame C1.O C1.phi (i, y) (i', y') → AtlasInChart C2.O (h12'.f (i, y)) j →
      AtlasInChart C2.O (h12'.f (i', y')) j' →
      h12'.unit i' j' y' * C1.c i i' y = C2.c j j' (atlasCoord C2.phi (h12'.f (i, y)) j) * h12'.unit i j y ∧
      (h12'.unit i' j' y')⁻¹ * C1.a i i' y + h12'.shift i' j' y' =
        (C2.c j j' (atlasCoord C2.phi (h12'.f (i, y)) j))⁻¹ * h12'.shift i j y +
          C2.a j j' (atlasCoord C2.phi (h12'.f (i, y)) j))
    (hCoc23 : ∀ j j' k k' w w', w ∈ h23.Vsrc j → w' ∈ h23.Vsrc j' →
      AtlasSame C2.O C2.phi (j, w) (j', w') → AtlasInChart C3.O (h23.f (j, w)) k →
      AtlasInChart C3.O (h23.f (j', w')) k' →
      h23.unit j' k' w' * C2.c j j' w = C3.c k k' (atlasCoord C3.phi (h23.f (j, w)) k) * h23.unit j k w ∧
      (h23.unit j' k' w')⁻¹ * C2.a j j' w + h23.shift j' k' w' =
        (C3.c k k' (atlasCoord C3.phi (h23.f (j, w)) k))⁻¹ * h23.shift j k w +
          C3.a k k' (atlasCoord C3.phi (h23.f (j, w)) k))
    (hCoc23' : ∀ j j' k k' w w', w ∈ h23'.Vsrc j → w' ∈ h23'.Vsrc j' →
      AtlasSame C2.O C2.phi (j, w) (j', w') → AtlasInChart C3.O (h23'.f (j, w)) k →
      AtlasInChart C3.O (h23'.f (j', w')) k' →
      h23'.unit j' k' w' * C2.c j j' w = C3.c k k' (atlasCoord C3.phi (h23'.f (j, w)) k) * h23'.unit j k w ∧
      (h23'.unit j' k' w')⁻¹ * C2.a j j' w + h23'.shift j' k' w' =
        (C3.c k k' (atlasCoord C3.phi (h23'.f (j, w)) k))⁻¹ * h23'.shift j k w +
          C3.a k k' (atlasCoord C3.phi (h23'.f (j, w)) k))
    (hEq12 : CalibratedAffineComparisonGermEq C1 C2 h12 h12')
    (hEq23 : CalibratedAffineComparisonGermEq C2 C3 h23 h23') :
    CalibratedAffineComparisonGermEq C1 C3 (h4CompAffHom C2 h12 h23) (h4CompAffHom C2 h12' h23') := by
  rcases hEq12 with ⟨hB12, W1, hW1, hIn1, hMap1, hUS1⟩
  rcases hEq23 with ⟨hB23, W2, hW2, hIn2, hMap2, hUS2⟩
  have hBase : (h4CompAffHom C2 h12 h23).base =ᶠ[𝓝 (0 : MPt)] (h4CompAffHom C2 h12' h23').base := by
    have h1 : ∀ᶠ x in 𝓝 (0 : MPt), h23.base (h12.base x) = h23'.base (h12.base x) :=
      (hB12c.tendsto.mono_right (by rw [hB120])).eventually hB23
    filter_upwards [hB12, h1] with x hbx h2x
    show h23.base (h12.base x) = h23'.base (h12'.base x)
    rw [h2x, hbx]
  let W : ι₁ → Set P9Pt := fun i =>
    {y ∈ h12.Vsrc i |
      (∃ i0, y ∈ C1.O i i0 ∧ C1.phi i i0 y ∈ W1 i0) ∧
      ∃ j, AtlasInChart C2.O (h12.f (i, y)) j ∧ atlasCoord C2.phi (h12.f (i, y)) j ∈ W2 j}
  have hW : IsAtlasNbhd C1.U C1.O C1.phi W {p | ∃ a b z, p = C1.Q 0 a b z} := by
    refine ⟨fun i => ⟨isOpen_iff_mem_nhds.mpr fun y ⟨hy12, ⟨i0, hyO, hyW1⟩, j, hj, hw2⟩ => ?_,
        fun _ hy => (hV12.1 i).2 hy.1⟩, fun p ⟨a, b, z, hp⟩ => ?_⟩
    · have hA := h4hb_open_atlasIn hC2.1.1 (fun i' => (hV12.1 i').1) hM12 i j
      have hO1 : IsOpen {z ∈ h12.Vsrc i | z ∈ C1.O i i0 ∧ C1.phi i i0 z ∈ W1 i0} :=
        (hV12.1 i).1.inter ((hC1.1.1.2.2.2.1 i i0).continuousOn.isOpen_inter_preimage
          (hC1.1.1.2.1 i i0).1 (hW1.1 i0).1)
      have hO2 : IsOpen {z ∈ h12.Vsrc i | AtlasInChart C2.O (h12.f (i, z)) j ∧
          atlasCoord C2.phi (h12.f (i, z)) j ∈ W2 j} := by
        have hI := hA.2.isOpen_inter_preimage hA.1 (hW2.1 j).1
        convert hI using 1; ext z
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
      exact Filter.mem_of_superset ((hO1.inter hO2).mem_nhds ⟨⟨hy12, hyO, hyW1⟩, ⟨hy12, hj, hw2⟩⟩)
        fun _ hz => ⟨hz.1.1, ⟨i0, hz.1.2⟩, j, hz.2.2⟩
    · subst hp
      rcases hW1.2 (C1.Q 0 a b z) ⟨a, b, z, rfl⟩ with ⟨p0, hp0, hp0W⟩
      rcases (hIn1 (C1.Q 0 a b z) ⟨p0, hp0, hp0W⟩).1 with ⟨p1, hp1, hp1V⟩
      rcases hSky12 a b z with ⟨a', b', z', hMp⟩
      rcases hW2.2 (C2.Q 0 a' b' z') ⟨a', b', z', rfl⟩ with ⟨q2, hq2, hq2W⟩
      have hS10 := h4hb_same_trans hC1.1.1 (h4hb_same_symm hC1.1.1 hp1) hp0
      have hFp1 : AtlasSame C2.O C2.phi (h12.f p1) q2 :=
        h4hb_same_trans hC2.1.1 (h4hb_mapsTo_eval hC2.1.1 hM12.1 hp1V
          (h4hb_mapsTo_congr hC1.1.1 hC2.1.1 hp1 (h4hb_same_refl hC2.1.1 ((hC2.1.1.2.1 _ _).2 hq2.1)) hMp)) hq2
      exact ⟨p1, hp1, hp1V, ⟨p0.1, hS10.1, by rw [hS10.2]; exact hp0W⟩, q2.1, hFp1.1,
        by change C2.phi (h12.f p1).1 q2.1 (h12.f p1).2 ∈ W2 q2.1; rw [hFp1.2]; exact hq2W⟩
  have hW_to1 : ∀ p, AtlasIn C1.O C1.phi W p → AtlasIn C1.O C1.phi W1 p :=
    fun _ ⟨r, hpr, _, ⟨i0, hrO, hrW⟩, _⟩ => ⟨(i0, C1.phi r.1 i0 r.2), h4hb_same_trans hC1.1.1 hpr ⟨hrO, rfl⟩, hrW⟩
  have hW_to2 : ∀ i y, y ∈ h12.Vsrc i → AtlasIn C1.O C1.phi W (i, y) →
      AtlasIn C2.O C2.phi W2 (h12.f (i, y)) := fun i y hy ⟨r, hpr, hr12, _, j, hj, hw2⟩ =>
    ⟨(j, atlasCoord C2.phi (h12.f r) j),
      h4hb_same_trans hC2.1.1 (hM12.1 (i, y) r hy hr12 hpr) (h4hb_in_same_coord hj), hw2⟩
  let h13 := h4CompAffHom C2 h12 h23
  let h13' := h4CompAffHom C2 h12' h23'
  refine ⟨hBase, W, hW, fun p hp => ?_, fun p q hp => ?_,
    fun i i' k y y' hy hy' hpW hSame hk hk' => ?_⟩
  · rcases hp with ⟨r, hpr, hr12, ⟨i0, hrO, hrW⟩, j, hj, hw2⟩
    have hrW1 : AtlasIn C1.O C1.phi W1 r := ⟨(i0, C1.phi r.1 i0 r.2), ⟨hrO, rfl⟩, hrW⟩
    have hfrW2 : AtlasIn C2.O C2.phi W2 (h12.f r) := ⟨(j, atlasCoord C2.phi (h12.f r) j), h4hb_in_same_coord hj, hw2⟩
    rcases (hIn2 (h12.f r) hfrW2).1 with ⟨q2, hq2s, hq2V⟩
    rcases (hIn1 r hrW1).2 with ⟨r', hrr', hr'V⟩
    have hfr' : AtlasSame C2.O C2.phi (h12.f r) (h12'.f r') :=
      h4hb_same_symm hC2.1.1 <| h4hb_mapsTo_eval hC2.1.1 hM12'.1 hr'V
        ((hMap1 r' (h12.f r) (h4hb_in_same hC1.1.1 hrr' hrW1)).mp
          ⟨r, h4hb_same_symm hC1.1.1 hrr', hr12, h4hb_same_refl hC2.1.1 ((hC2.1.1.2.1 _ _).2 hq2s.1)⟩)
    rcases (hIn2 (h12'.f r') (h4hb_in_same hC2.1.1 hfr' hfrW2)).2 with ⟨q2', hq2's, hq2'V⟩
    exact ⟨⟨r, hpr, hr12, q2.1, hq2s.1, by change C2.phi (h12.f r).1 q2.1 (h12.f r).2 ∈ _; rw [hq2s.2]; exact hq2V⟩,
      ⟨r', h4hb_same_trans hC1.1.1 hpr hrr', hr'V, q2'.1, hq2's.1,
        by change C2.phi (h12'.f r').1 q2'.1 (h12'.f r').2 ∈ _; rw [hq2's.2]; exact hq2'V⟩⟩
  · rcases hp with ⟨r, hpr, hr12, ⟨i0, hrO, hrW⟩, j, hj, hw2⟩
    have hrW1 : AtlasIn C1.O C1.phi W1 r := ⟨(i0, C1.phi r.1 i0 r.2), ⟨hrO, rfl⟩, hrW⟩
    have hfrW2 : AtlasIn C2.O C2.phi W2 (h12.f r) := ⟨(j, atlasCoord C2.phi (h12.f r) j), h4hb_in_same_coord hj, hw2⟩
    rcases (hIn1 r hrW1).2 with ⟨r', hrr', hr'V⟩
    have hfr' : AtlasSame C2.O C2.phi (h12.f r) (h12'.f r') :=
      h4hb_same_symm hC2.1.1 <| h4hb_mapsTo_eval hC2.1.1 hM12'.1 hr'V
        ((hMap1 r' (h12.f r) (h4hb_in_same hC1.1.1 hrr' hrW1)).mp
          ⟨r, h4hb_same_symm hC1.1.1 hrr', hr12, h4hb_same_refl hC2.1.1 (h4hb_in_mem hC2.1.1 hj).1⟩)
    rcases (hIn2 (h12.f r) hfrW2).1 with ⟨q2, hq2s, hq2V⟩
    rcases (hIn2 (h12'.f r') (h4hb_in_same hC2.1.1 hfr' hfrW2)).2 with ⟨q2', hq2's, hq2'V⟩
    have hq23 : AtlasSame C3.O C3.phi (h23.f q2) (h23'.f q2') :=
      h4hb_same_symm hC3.1.1 <| h4hb_mapsTo_eval hC3.1.1 hM23'.1 hq2'V
        ((hMap2 q2' (h23.f q2) (h4hb_in_same hC2.1.1 (h4hb_same_trans hC2.1.1 hfr' hq2's) hfrW2)).mp
          ⟨q2, h4hb_same_trans hC2.1.1 (h4hb_same_symm hC2.1.1 hq2's)
            (h4hb_same_trans hC2.1.1 (h4hb_same_symm hC2.1.1 hfr') hq2s),
            hq2V, h4hb_same_refl hC3.1.1 ((hM23.2 q2 hq2V).choose_spec.1.self_of_nhds |> h4hb_in_mem hC3.1.1 |>.1)⟩)
    have hr13 : r.2 ∈ h13.Vsrc r.1 := ⟨hr12, q2.1, hq2s.1, by change C2.phi (h12.f r).1 q2.1 (h12.f r).2 ∈ _; rw [hq2s.2]; exact hq2V⟩
    have hr'13 : r'.2 ∈ h13'.Vsrc r'.1 := ⟨hr'V, q2'.1, hq2's.1, by change C2.phi (h12'.f r').1 q2'.1 (h12'.f r').2 ∈ _; rw [hq2's.2]; exact hq2'V⟩
    have hSame13 : AtlasSame C3.O C3.phi (h13.f r) (h13'.f r') := by
      have hq2eq : (q2.1, atlasCoord C2.phi (h12.f (r.1, r.2)) q2.1) = q2 := Prod.ext rfl hq2s.2
      have hq2'eq : (q2'.1, atlasCoord C2.phi (h12'.f (r'.1, r'.2)) q2'.1) = q2' := Prod.ext rfl hq2's.2
      have hE1 := h4hb_compAff_eval hC1 hC2 hC3 hM23.1 hCoc12 hCoc23 hU23 hr12 ((hV12.1 r.1).2 hr12)
        hq2s.1 (by change C2.phi (h12.f r).1 q2.1 (h12.f r).2 ∈ _; rw [hq2s.2]; exact hq2V)
        (by rw [hq2eq]; exact (hM23.2 q2 hq2V).choose_spec.1.self_of_nhds)
      have hE2 := h4hb_compAff_eval hC1 hC2 hC3 hM23'.1 hCoc12' hCoc23' hU23' hr'V ((hV12'.1 r'.1).2 hr'V)
        hq2's.1 (by change C2.phi (h12'.f r').1 q2'.1 (h12'.f r').2 ∈ _; rw [hq2's.2]; exact hq2'V)
        (by rw [hq2'eq]; exact (hM23'.2 q2' hq2'V).choose_spec.1.self_of_nhds)
      have hE1' := hE1.2.1; rw [hq2eq] at hE1'
      have hE2' := hE2.2.1; rw [hq2'eq] at hE2'
      exact h4hb_same_trans hC3.1.1 hE1' (h4hb_same_trans hC3.1.1 hq23 (h4hb_same_symm hC3.1.1 hE2'))
    constructor
    · intro ⟨p0, hpp0, hp0V, hf0⟩
      refine ⟨r', h4hb_same_trans hC1.1.1 hpr hrr', hr'13,
        h4hb_same_trans hC3.1.1 (h4hb_same_symm hC3.1.1 hSame13)
          (h4hb_same_trans hC3.1.1 (h4hb_compAff_respects hC2 hM12.1 hM23.1 r p0 hr13 hp0V
            (h4hb_same_trans hC1.1.1 (h4hb_same_symm hC1.1.1 hpr) hpp0)) hf0)⟩
    · intro ⟨p0, hpp0, hp0V, hf0⟩
      refine ⟨r, hpr, hr13,
        h4hb_same_trans hC3.1.1 hSame13
          (h4hb_same_trans hC3.1.1 (h4hb_compAff_respects hC2 hM12'.1 hM23'.1 r' p0 hr'13 hp0V
            (h4hb_same_trans hC1.1.1 (h4hb_same_symm hC1.1.1 (h4hb_same_trans hC1.1.1 hpr hrr')) hpp0)) hf0)⟩
  · simp only [h4CompAffHom, dite_eq_left hy.2, dite_eq_left hy'.2] at hk hk' ⊢
    set j := hy.2.choose; set w := atlasCoord C2.phi (h12.f (i, y)) j
    set j' := hy'.2.choose; set w' := atlasCoord C2.phi (h12'.f (i', y')) j'
    have hF12 : AtlasSame C2.O C2.phi (h12.f (i, y)) (h12'.f (i', y')) :=
      h4hb_same_symm hC2.1.1 <| h4hb_mapsTo_eval hC2.1.1 hM12'.1 hy'.1
        ((hMap1 (i', y') (h12.f (i, y)) (h4hb_in_same hC1.1.1 hSame (hW_to1 _ hpW))).mp
          ⟨(i, y), h4hb_same_symm hC1.1.1 hSame, hy.1, h4hb_same_refl hC2.1.1 (h4hb_in_mem hC2.1.1 hy.2.choose_spec.1).1⟩)
    have hSW : AtlasSame C2.O C2.phi (j, w) (j', w') :=
      h4hb_same_trans hC2.1.1 (h4hb_same_symm hC2.1.1 (h4hb_in_same_coord hy.2.choose_spec.1))
        (h4hb_same_trans hC2.1.1 hF12 (h4hb_in_same_coord hy'.2.choose_spec.1))
    have hj'1 : AtlasInChart C2.O (h12.f (i, y)) j' :=
      (h4hb_same_trans hC2.1.1 (h4hb_in_same_coord hy.2.choose_spec.1) hSW).1
    have hUS1' := hUS1 i i' j' y y' hy.1 hy'.1 (hW_to1 _ hpW) hSame hj'1 hy'.2.choose_spec.1
    have hCoc1 := hCoc12 i i j j' y y hy.1 hy.1 (h4hb_same_refl hC1.1.1 ((hV12.1 i).2 hy.1))
      hy.2.choose_spec.1 hj'1
    rw [hC1.1.2.1.1.2.1 i y ((hV12.1 i).2 hy.1), mul_one,
        hC1.2.2.2.1.2.1 i y ((hV12.1 i).2 hy.1), mul_zero, zero_add] at hCoc1
    have hW2jw : AtlasIn C2.O C2.phi W2 (j, w) :=
      h4hb_in_same hC2.1.1 (h4hb_in_same_coord hy.2.choose_spec.1) (hW_to2 i y hy.1 hpW)
    have hUS2' := hUS2 j j' k w w' hy.2.choose_spec.2 hy'.2.choose_spec.2 hW2jw hSW hk hk'
    have hu23' := hU23' j' w' k hy'.2.choose_spec.2 hk'
    have hu12' := hU12' i' y' j' hy'.1 hy'.2.choose_spec.1
    have hc2 := h4hb_c_ne hC2.1.1 hC2.1.2.1.1 hSW.1
    have hc1 := h4hb_c_ne hC1.1.1 hC1.1.2.1.1 hSame.1
    refine ⟨by rw [mul_assoc, hUS1'.1, hCoc1.1, ← mul_assoc, hUS2'.1], ?_⟩
    calc (h23'.unit j' k w' * h12'.unit i' j' y')⁻¹ * C1.a i i' y +
          ((h23'.unit j' k w')⁻¹ * h12'.shift i' j' y' + h23'.shift j' k w')
        = (h23'.unit j' k w')⁻¹ * ((h12'.unit i' j' y')⁻¹ * C1.a i i' y + h12'.shift i' j' y') +
          h23'.shift j' k w' := by field_simp [hu23', hu12']; ring
      _ = (h23'.unit j' k w')⁻¹ * h12.shift i j' y + h23'.shift j' k w' := by rw [hUS1'.2]
      _ = (h23'.unit j' k w')⁻¹ * ((C2.c j j' w)⁻¹ * h12.shift i j y + C2.a j j' w) +
          h23'.shift j' k w' := by rw [hCoc1.2]
      _ = (h23'.unit j' k w' * C2.c j j' w)⁻¹ * h12.shift i j y +
          ((h23'.unit j' k w')⁻¹ * C2.a j j' w + h23'.shift j' k w') := by field_simp [hu23', hc2]; ring
      _ = (h23.unit j k w)⁻¹ * h12.shift i j y + h23.shift j k w := by rw [hUS2'.1, hUS2'.2]

private lemma h4hb_compAff_assoc_phys {Lam : ℂ} {ι₁ ι₂ ι₃ ι₄ : Type}
    {C1 : CalibratedAffineTuple ι₁} {C2 : CalibratedAffineTuple ι₂}
    {C3 : CalibratedAffineTuple ι₃} {C4 : CalibratedAffineTuple ι₄}
    (hC1 : IsCalibratedAffineObject Lam C1) (hC2 : IsCalibratedAffineObject Lam C2)
    (hC3 : IsCalibratedAffineObject Lam C3) (hC4 : IsCalibratedAffineObject Lam C4)
    {h12 : CalibratedAffineHom ι₁ ι₂} {h23 : CalibratedAffineHom ι₂ ι₃}
    {h34 : CalibratedAffineHom ι₃ ι₄} {rho : ℝ} {E : Point → Matrix Index Index ℂ}
    {phi psi : Point → Point} {A : FullSpinGroup.Spin}
    (h12c : IsCalibratedAffineComparison C1 C2 h12)
    (h23c : IsCalibratedAffineComparison C2 C3 h23)
    (h34p : IsCalibratedAffinePhysicalArrow C3 C4 rho E phi psi h34 A) :
    CalibratedAffineComparisonGermEq C1 C4
      (h4CompAffHom C3 (h4CompAffHom C2 h12 h23) h34)
      (h4CompAffHom C2 h12 (h4CompAffHom C3 h23 h34)) := by
  let h13 := h4CompAffHom C2 h12 h23
  let h24 := h4CompAffHom C3 h23 h34
  let hL := h4CompAffHom C3 h13 h34
  let hR := h4CompAffHom C2 h12 h24
  have hM12 := h12c.2.2.2.2.2.1; have hM23 := h23c.2.2.2.2.2.1; have hM34 := h34p.2.2.2.2.2.2.1
  have hU12 : ∀ i y j, y ∈ h12.Vsrc i → AtlasInChart C2.O (h12.f (i, y)) j → h12.unit i j y ≠ 0 :=
    fun i y j h1 h2 => (h12c.2.2.2.2.2.2.2.2.2.2.1 i y j h1 h2).1
  have hU23 : ∀ j w k, w ∈ h23.Vsrc j → AtlasInChart C3.O (h23.f (j, w)) k → h23.unit j k w ≠ 0 :=
    fun j w k h1 h2 => (h23c.2.2.2.2.2.2.2.2.2.2.1 j w k h1 h2).1
  have hU34 : ∀ k u l, u ∈ h34.Vsrc k → AtlasInChart C4.O (h34.f (k, u)) l → h34.unit k l u ≠ 0 :=
    fun k u l h1 h2 => (h34p.2.2.2.2.2.2.2.2.2.2.2.1 k u l h1 h2).1
  have hCoc12 := h12c.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoc23 := h23c.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoc34 := h34p.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR13 := h4hb_compAff_respects hC2 hM12.1 hM23.1
  have hR24 := h4hb_compAff_respects hC3 hM23.1 hM34.1
  have hU13 := h4hb_compAff_unit_ne hU12 hU23
  have hU24 := h4hb_compAff_unit_ne hU23 hU34
  have hCoc13 := h4hb_compAff_cocycle hC2 hM12.1 hCoc12 hCoc23 hU12 hU23
  have hCoc24 := h4hb_compAff_cocycle hC3 hM23.1 hCoc23 hCoc34 hU23 hU34
  let W : ι₁ → Set P9Pt := fun i =>
    {y ∈ h12.Vsrc i | ∃ j, AtlasInChart C2.O (h12.f (i, y)) j ∧
      atlasCoord C2.phi (h12.f (i, y)) j ∈ h23.Vsrc j ∧
      ∃ k, AtlasInChart C3.O (h23.f (j, atlasCoord C2.phi (h12.f (i, y)) j)) k ∧
        atlasCoord C3.phi (h23.f (j, atlasCoord C2.phi (h12.f (i, y)) j)) k ∈ h34.Vsrc k}
  have hW : IsAtlasNbhd C1.U C1.O C1.phi W {p | ∃ a b z, p = C1.Q 0 a b z} := by
    refine ⟨fun i => ⟨isOpen_iff_mem_nhds.mpr fun y ⟨hy12, j, hj, hw23, k, hk, hu34⟩ => ?_,
        fun _ hy => (h12c.2.2.2.1.1 i).2 hy.1⟩, fun p ⟨a, b, z, hp⟩ => ?_⟩
    · have hA12 := h4hb_open_atlasIn hC2.1.1 (fun i' => (h12c.2.2.2.1.1 i').1) hM12 i j
      have hA23 := h4hb_open_atlasIn hC3.1.1 (fun j' => (h23c.2.2.2.1.1 j').1) hM23 j k
      have hO2 : IsOpen {w ∈ h23.Vsrc j | AtlasInChart C3.O (h23.f (j, w)) k ∧
          atlasCoord C3.phi (h23.f (j, w)) k ∈ h34.Vsrc k} := by
        have hI := hA23.2.isOpen_inter_preimage hA23.1 (h34p.2.2.2.2.1.1 k).1
        convert hI using 1; ext w
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
      have hO1 := hA12.2.isOpen_inter_preimage hA12.1 hO2
      exact Filter.mem_of_superset (hO1.mem_nhds ⟨⟨hy12, hj⟩, hw23, hk, hu34⟩)
        fun _ ⟨⟨hz12, hzj⟩, hzw, hzk, hzu⟩ => ⟨hz12, j, hzj, hzw, k, hzk, hzu⟩
    · subst hp
      rcases h12c.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨r1, r2, hS12⟩
      rcases h23c.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨r1', r2', hS23⟩
      rw [h12c.2.1] at hS12; rw [h23c.2.1] at hS23
      rcases (hS12 a b z).1 with ⟨p1, hp1s, hp1V, hfp1⟩
      rcases (hS23 _ _ _).1 with ⟨p2, hp2s, hp2V, hfp2⟩
      rcases h34p.2.2.2.2.1.2 (C3.Q 0 _ _ _) ⟨_, _, _, rfl⟩ with ⟨p3, hp3s, hp3V⟩
      have hfp12 := h4hb_same_trans hC2.1.1 hfp1 hp2s
      have hfp23 := h4hb_same_trans hC3.1.1 hfp2 hp3s
      refine ⟨p1, hp1s, hp1V, p2.1, hfp12.1,
        by change C2.phi (h12.f p1).1 p2.1 (h12.f p1).2 ∈ h23.Vsrc p2.1; rw [hfp12.2]; exact hp2V, p3.1, ?_, ?_⟩
      · have hEq : (p2.1, atlasCoord C2.phi (h12.f p1) p2.1) = p2 := Prod.ext rfl hfp12.2
        rw [hEq]; exact hfp23.1
      · have hEq : (p2.1, atlasCoord C2.phi (h12.f p1) p2.1) = p2 := Prod.ext rfl hfp12.2
        change C3.phi (h23.f (p2.1, atlasCoord C2.phi (h12.f p1) p2.1)).1 p3.1 _ ∈ h34.Vsrc p3.1
        rw [hEq, hfp23.2]; exact hp3V
  refine h4hb_germEq_of_eval hC1 hC4 EventuallyEq.rfl hW
    (h4hb_compAff_respects hC3 hR13 hM34.1) (h4hb_compAff_respects hC2 hM12.1 hR24)
    (h4hb_compAff_cocycle hC3 hR13 hCoc13 hCoc34 hU13 hU34)
    (h4hb_compAff_cocycle hC2 hM12.1 hCoc12 hCoc24 hU12 hU24)
    (h4hb_compAff_unit_ne hU12 hU24) fun i y ⟨hy12, j, hj, hw23, k, hk, hu34⟩ => ?_
  set w := atlasCoord C2.phi (h12.f (i, y)) j
  set u := atlasCoord C3.phi (h23.f (j, w)) k
  have hE13 := h4hb_compAff_eval hC1 hC2 hC3 hM23.1 hCoc12 hCoc23 hU23 hy12 ((h12c.2.2.2.1.1 i).2 hy12)
    hj hw23 hk
  have hE24 := h4hb_compAff_eval hC2 hC3 hC4 hM34.1 hCoc23 hCoc34 hU34 hw23 ((h23c.2.2.2.1.1 j).2 hw23)
    hk hu34 (hM34.2 (k, u) hu34).choose_spec.1.self_of_nhds
  have hk13 : AtlasInChart C3.O (h13.f (i, y)) k :=
    (h4hb_same_trans hC3.1.1 hE13.2.1 (h4hb_in_same_coord hk)).1
  have hu13 : atlasCoord C3.phi (h13.f (i, y)) k = u :=
    (h4hb_same_trans hC3.1.1 hE13.2.1 (h4hb_in_same_coord hk)).2
  have hl0 := (hM34.2 (k, u) hu34).choose_spec.1.self_of_nhds
  have hEL0 := h4hb_compAff_eval hC1 hC3 hC4 hM34.1 hCoc13 hCoc34 hU34 hE13.1 ((h12c.2.2.2.1.1 i).2 hy12)
    hk13 (by rw [hu13]; exact hu34) (by rw [hu13]; exact hl0)
  have hEL0' : AtlasSame C4.O C4.phi (hL.f (i, y)) (h34.f (k, u)) := by
    have h1 := hEL0.2.1; rw [show atlasCoord C3.phi (h13.f (i, y)) k = u from hu13] at h1; exact h1
  have hER0 := h4hb_compAff_eval hC1 hC2 hC4 hR24 hCoc12 hCoc24 hU24 hy12 ((h12c.2.2.2.1.1 i).2 hy12)
    hj hE24.1 (h4hb_same_trans hC4.1.1 hE24.2.1 (h4hb_in_same_coord hl0)).1
  refine ⟨hEL0.1, hER0.1,
    h4hb_same_trans hC4.1.1 hEL0'
      (h4hb_same_trans hC4.1.1 (h4hb_same_symm hC4.1.1 hE24.2.1) (h4hb_same_symm hC4.1.1 hER0.2.1)),
    fun l hl => ?_⟩
  have hlu : AtlasInChart C4.O (h34.f (k, u)) l :=
    (h4hb_same_trans hC4.1.1 (h4hb_same_symm hC4.1.1 hEL0')
      (h4hb_in_same_coord hl)).1
  have hEL := h4hb_compAff_eval hC1 hC3 hC4 hM34.1 hCoc13 hCoc34 hU34 hE13.1 ((h12c.2.2.2.1.1 i).2 hy12)
    hk13 (by rw [hu13]; exact hu34) (by rw [hu13]; exact hlu)
  have hE24' := h4hb_compAff_eval hC2 hC3 hC4 hM34.1 hCoc23 hCoc34 hU34 hw23 ((h23c.2.2.2.1.1 j).2 hw23)
    hk hu34 hlu
  have hER := h4hb_compAff_eval hC1 hC2 hC4 hR24 hCoc12 hCoc24 hU24 hy12 ((h12c.2.2.2.1.1 i).2 hy12)
    hj hE24'.1 (h4hb_same_trans hC4.1.1 hE24'.2.1 (h4hb_in_same_coord hlu)).1
  rw [hu13] at hEL
  refine ⟨by rw [hEL.2.2.1, hER.2.2.1, hE13.2.2.1, hE24'.2.2.1, mul_assoc], ?_⟩
  have hEL_s := hEL.2.2.2; have hER_s := hER.2.2.2; have hE13_s := hE13.2.2.2
  have hE24_u := hE24'.2.2.1; have hE24_s := hE24'.2.2.2
  dsimp only [w, u] at hEL_s hER_s hE13_s hE24_u hE24_s ⊢
  rw [hEL_s, hER_s, hE13_s, hE24_u, hE24_s]
  have hu34' : h34.unit k l (atlasCoord C3.phi (h23.f (j, atlasCoord C2.phi (h12.f (i, y)) j)) k) ≠ 0 :=
    hU34 k u l hu34 hlu
  have hu23' : h23.unit j k (atlasCoord C2.phi (h12.f (i, y)) j) ≠ 0 := hU23 j w k hw23 hk
  field_simp [hu34', hu23']; ring

private lemma h4hb_compAff_idL_phys {Lam : ℂ} {ι κ : Type}
    {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    (hC1 : IsCalibratedAffineObject Lam C1) (hC2 : IsCalibratedAffineObject Lam C2)
    {h : CalibratedAffineHom ι κ} {rho : ℝ} {E : Point → Matrix Index Index ℂ}
    {phi psi : Point → Point} {A : FullSpinGroup.Spin}
    (hp : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h A) :
    CalibratedAffineComparisonGermEq C1 C2 (h4CompAffHom C1 (idCalibratedAffineHom C1) h) h := by
  have hM := hp.2.2.2.2.2.2.1
  have hU : ∀ i y j, y ∈ h.Vsrc i → AtlasInChart C2.O (h.f (i, y)) j → h.unit i j y ≠ 0 :=
    fun i y j h1 h2 => (hp.2.2.2.2.2.2.2.2.2.2.2.1 i y j h1 h2).1
  have hCoc := hp.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMid : ∀ p q : ι × P9Pt, p.2 ∈ C1.U p.1 → q.2 ∈ C1.U q.1 →
      AtlasSame C1.O C1.phi p q → AtlasSame C1.O C1.phi p q := fun _ _ _ _ hS => hS
  have hUid : ∀ i y j, y ∈ C1.U i → AtlasInChart C1.O (i, y) j → C1.c i j y ≠ 0 :=
    fun _ _ _ _ hj => h4hb_c_ne hC1.1.1 hC1.1.2.1.1 hj
  have hCocId : ∀ i i' j j' y y', y ∈ C1.U i → y' ∈ C1.U i' →
      AtlasSame C1.O C1.phi (i, y) (i', y') → AtlasInChart C1.O (i, y) j → AtlasInChart C1.O (i', y') j' →
      C1.c i' j' y' * C1.c i i' y = C1.c j j' (atlasCoord C1.phi (i, y) j) * C1.c i j y ∧
      (C1.c i' j' y')⁻¹ * C1.a i i' y + C1.a i' j' y' =
        (C1.c j j' (atlasCoord C1.phi (i, y) j))⁻¹ * C1.a i j y +
          C1.a j j' (atlasCoord C1.phi (i, y) j) := fun i i' j j' y y' _ _ hS hj hj' => by
    have h1 := hC1.1.2.1.1.2.2 i i' j' y hS.1 (by rw [hS.2]; exact hj')
    have h2 := hC1.1.2.1.1.2.2 i j j' y hj
      ((h4hb_same_trans hC1.1.1 (h4hb_same_symm hC1.1.1 (h4hb_in_same_coord hj))
        (h4hb_same_trans hC1.1.1 hS (h4hb_in_same_coord hj'))).1)
    rw [hS.2] at h1
    have ha1 := hC1.2.2.2.1.2.2 i i' j' y hS.1 (by rw [hS.2]; exact hj')
    have ha2 := hC1.2.2.2.1.2.2 i j j' y hj
      ((h4hb_same_trans hC1.1.1 (h4hb_same_symm hC1.1.1 (h4hb_in_same_coord hj))
        (h4hb_same_trans hC1.1.1 hS (h4hb_in_same_coord hj'))).1)
    rw [hS.2] at ha1; dsimp only at ha1
    refine ⟨h1.trans h2.symm, ?_⟩
    dsimp only [atlasCoord]
    rw [add_comm ((C1.c i' j' y')⁻¹ * _), add_comm ((C1.c j j' _)⁻¹ * _)]
    exact ha1.symm.trans ha2
  refine h4hb_germEq_of_eval hC1 hC2 EventuallyEq.rfl hp.2.2.2.2.1
    (h4hb_compAff_respects hC1 hMid hM.1) hM.1
    (h4hb_compAff_cocycle hC1 hMid hCocId hCoc hUid hU) hCoc hU fun i y hy => ?_
  have hyU := (hp.2.2.2.2.1.1 i).2 hy
  have hRefl := h4hb_same_refl hC1.1.1 (p := (i, y)) hyU
  have hE0 := h4hb_compAff_eval (h12 := idCalibratedAffineHom C1) hC1 hC1 hC2 hM.1 hCocId hCoc hU hyU hyU hRefl.1
    (by simpa [idCalibratedAffineHom, atlasCoord, hRefl.2] using hy)
    (by simpa [idCalibratedAffineHom, atlasCoord, hRefl.2] using (hM.2 (i, y) hy).choose_spec.1.self_of_nhds)
  refine ⟨hE0.1, hy, by simpa [idCalibratedAffineHom, atlasCoord, hRefl.2] using hE0.2.1, fun j hj => ?_⟩
  have hj' : AtlasInChart C2.O (h.f (i, y)) j :=
    (h4hb_same_trans hC2.1.1 (h4hb_same_symm hC2.1.1 (by simpa [idCalibratedAffineHom, atlasCoord, hRefl.2] using hE0.2.1))
      (h4hb_in_same_coord hj)).1
  have hE := h4hb_compAff_eval (h12 := idCalibratedAffineHom C1) hC1 hC1 hC2 hM.1 hCocId hCoc hU hyU hyU hRefl.1
    (by simpa [idCalibratedAffineHom, atlasCoord, hRefl.2] using hy) (by simpa [idCalibratedAffineHom, atlasCoord, hRefl.2] using hj')
  simp only [idCalibratedAffineHom, id_eq, atlasCoord, hRefl.2, hC1.1.2.1.1.2.1 i y hyU,
    hC1.2.2.2.1.2.1 i y hyU, mul_one, mul_zero, zero_add] at hE
  exact ⟨hE.2.2.1, hE.2.2.2⟩

private lemma h4hb_comp_fixed_phys {Lam : ℂ} {ι₁ ι₂ ι₃ : Type}
    {C1 : CalibratedAffineTuple ι₁} {C2 : CalibratedAffineTuple ι₂} {C3 : CalibratedAffineTuple ι₃}
    (hC1 : IsCalibratedAffineObject Lam C1) (hC2 : IsCalibratedAffineObject Lam C2)
    (hC3 : IsCalibratedAffineObject Lam C3)
    {h12 : CalibratedAffineHom ι₁ ι₂} {h23 : CalibratedAffineHom ι₂ ι₃}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {A : FullSpinGroup.Spin}
    (hB12 : h12.base = id)
    (h12c : IsCalibratedAffineComparison C1 C2 h12)
    (h23p : IsCalibratedAffinePhysicalArrow C2 C3 rho E phi psi h23 A)
    (hInv12 : ∀ a b z, ∃ a' b' z',
      AtlasMapsTo C2.O C2.phi C1.O C1.phi h12.Vtgt h12.fInv (C2.Q 0 a b z) (C1.Q 0 a' b' z'))
    (hInv23 : ∀ a b z, ∃ a' b' z',
      AtlasMapsTo C3.O C3.phi C2.O C2.phi h23.Vtgt h23.fInv (C3.Q (h23.base 0) a b z) (C2.Q 0 a' b' z')) :
    IsCalibratedAffinePhysicalArrow C1 C3 rho E phi psi (h4CompAffHom C2 h12 h23) A ∧
    (∀ a b z, ∃ a' b' z',
      AtlasMapsTo C3.O C3.phi C1.O C1.phi (h4CompAffHom C2 h12 h23).Vtgt (h4CompAffHom C2 h12 h23).fInv
        (C3.Q ((h4CompAffHom C2 h12 h23).base 0) a b z) (C1.Q 0 a' b' z')) := by
  let h13 := h4CompAffHom C2 h12 h23
  have hB13 : h13.base = h23.base := by funext x; simp [h13, h4CompAffHom, hB12]
  have hM12 := h12c.2.2.2.2.2.1; have hM12i := h12c.2.2.2.2.2.2.1
  have hM23 := h23p.2.2.2.2.2.2.1; have hM23i := h23p.2.2.2.2.2.2.2.1
  have hU12 : ∀ i y j, y ∈ h12.Vsrc i → AtlasInChart C2.O (h12.f (i, y)) j → h12.unit i j y ≠ 0 :=
    fun i y j h1 h2 => (h12c.2.2.2.2.2.2.2.2.2.2.1 i y j h1 h2).1
  have hU23 : ∀ j w k, w ∈ h23.Vsrc j → AtlasInChart C3.O (h23.f (j, w)) k → h23.unit j k w ≠ 0 :=
    fun j w k h1 h2 => (h23p.2.2.2.2.2.2.2.2.2.2.2.1 j w k h1 h2).1
  have hCoc12 := h12c.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoc23 := h23p.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfIndep : ∀ i y j, y ∈ h12.Vsrc i → AtlasInChart C2.O (h12.f (i, y)) j →
      atlasCoord C2.phi (h12.f (i, y)) j ∈ h23.Vsrc j →
      AtlasSame C3.O C3.phi (h13.f (i, y)) (h23.f (j, atlasCoord C2.phi (h12.f (i, y)) j)) :=
    fun i y j hy hj hw => by
      have hex : ∃ j', AtlasInChart C2.O (h12.f (i, y)) j' ∧ atlasCoord C2.phi (h12.f (i, y)) j' ∈ h23.Vsrc j' :=
        ⟨j, hj, hw⟩
      simp only [h13, h4CompAffHom, dite_eq_left hex]
      exact hM23.1 _ _ hex.choose_spec.2 hw
        (h4hb_same_trans hC2.1.1 (h4hb_same_symm hC2.1.1 (h4hb_in_same_coord hex.choose_spec.1))
          (h4hb_in_same_coord hj))
  have hbIndep : ∀ k w j, w ∈ h23.Vtgt k → AtlasInChart C2.O (h23.fInv (k, w)) j →
      atlasCoord C2.phi (h23.fInv (k, w)) j ∈ h12.Vtgt j →
      AtlasSame C1.O C1.phi (h13.fInv (k, w)) (h12.fInv (j, atlasCoord C2.phi (h23.fInv (k, w)) j)) :=
    fun k w j hw hj hy => by
      have hex : ∃ j', AtlasInChart C2.O (h23.fInv (k, w)) j' ∧ atlasCoord C2.phi (h23.fInv (k, w)) j' ∈ h12.Vtgt j' :=
        ⟨j, hj, hy⟩
      simp only [h13, h4CompAffHom, dite_eq_left hex]
      exact hM12i.1 _ _ hex.choose_spec.2 hy
        (h4hb_same_trans hC2.1.1 (h4hb_same_symm hC2.1.1 (h4hb_in_same_coord hex.choose_spec.1))
          (h4hb_in_same_coord hj))
  have hVsrc : IsAtlasNbhd C1.U C1.O C1.phi h13.Vsrc {p | ∃ a b z, p = C1.Q 0 a b z} := by
    refine ⟨fun i => ⟨isOpen_iff_mem_nhds.mpr fun y ⟨hy12, j, hj, hw23⟩ => ?_,
        fun _ hy => (h12c.2.2.2.1.1 i).2 hy.1⟩, fun p ⟨a, b, z, hp⟩ => ?_⟩
    · have hA := h4hb_open_atlasIn hC2.1.1 (fun i' => (h12c.2.2.2.1.1 i').1) hM12 i j
      exact Filter.mem_of_superset
        ((hA.2.isOpen_inter_preimage hA.1 (h23p.2.2.2.2.1.1 j).1).mem_nhds ⟨⟨hy12, hj⟩, hw23⟩)
        fun _ ⟨⟨hz12, hzj⟩, hzw⟩ => ⟨hz12, j, hzj, hzw⟩
    · subst hp
      rcases h12c.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨r1, r2, hS⟩
      rw [hB12] at hS
      rcases (hS a b z).1 with ⟨p1, hp1s, hp1V, hfp1⟩
      rcases h23p.2.2.2.2.1.2 (C2.Q 0 _ _ _) ⟨_, _, _, rfl⟩ with ⟨q2, hq2s, hq2V⟩
      have hSq := h4hb_same_trans hC2.1.1 hfp1 hq2s
      exact ⟨p1, hp1s, hp1V, q2.1, hSq.1, by change C2.phi (h12.f p1).1 q2.1 (h12.f p1).2 ∈ _; rw [hSq.2]; exact hq2V⟩
  have hInv13 : ∀ a b z, ∃ a' b' z',
      AtlasMapsTo C3.O C3.phi C1.O C1.phi h13.Vtgt h13.fInv (C3.Q (h23.base 0) a b z) (C1.Q 0 a' b' z') := by
    intro a b z
    rcases hInv23 a b z with ⟨a1, b1, z1, q0, hq0s, hq0V, hq0f⟩
    rcases hInv12 a1 b1 z1 with ⟨a2, b2, z2, r0, hr0s, hr0V, hr0f⟩
    have hSr := h4hb_same_trans hC2.1.1 hq0f hr0s
    have hSrV : atlasCoord C2.phi (h23.fInv q0) r0.1 ∈ h12.Vtgt r0.1 := by
      change C2.phi (h23.fInv q0).1 r0.1 (h23.fInv q0).2 ∈ _; rw [hSr.2]; exact hr0V
    have hq0Vt : q0.2 ∈ h13.Vtgt q0.1 := ⟨hq0V, r0.1, hSr.1, hSrV⟩
    refine ⟨a2, b2, z2, q0, hq0s, hq0Vt,
      h4hb_same_trans hC1.1.1 (hbIndep q0.1 q0.2 r0.1 hq0V hSr.1 hSrV) ?_⟩
    have hEq : (r0.1, atlasCoord C2.phi (h23.fInv q0) r0.1) = r0 := Prod.ext rfl hSr.2
    rw [hEq]; exact hr0f
  have hVtgt : IsAtlasNbhd C3.U C3.O C3.phi h13.Vtgt {q | ∃ a b z, q = C3.Q (h13.base 0) a b z} := by
    refine ⟨fun k => ⟨isOpen_iff_mem_nhds.mpr fun w ⟨hw23, j, hj, hy12⟩ => ?_,
        fun _ hw => (h23p.2.2.2.2.2.1.1 k).2 hw.1⟩, fun q ⟨a, b, z, hq⟩ => ?_⟩
    · have hA := h4hb_open_atlasIn hC2.1.1 (fun k' => (h23p.2.2.2.2.2.1.1 k').1) hM23i k j
      exact Filter.mem_of_superset
        ((hA.2.isOpen_inter_preimage hA.1 (h12c.2.2.2.2.1.1 j).1).mem_nhds ⟨⟨hw23, hj⟩, hy12⟩)
        fun _ ⟨⟨hz23, hzj⟩, hzy⟩ => ⟨hz23, j, hzj, hzy⟩
    · subst hq; rw [hB13]
      rcases hInv13 a b z with ⟨_, _, _, q0, hq0s, hq0V, _⟩
      exact ⟨q0, hq0s, hq0V⟩
  have hMapF : IsAtlasMapOn C1.O C1.phi C3.O C3.phi h13.Vsrc h13.f := by
    refine ⟨h4hb_compAff_respects hC2 hM12.1 hM23.1, fun ⟨i, y⟩ ⟨hy12, j, hj, hw23⟩ => ?_⟩
    have hD1 := h4hb_diff_atlasCoord hC2.1.1 hM12 hy12 hj
    have hA1 := h4hb_open_atlasIn hC2.1.1 (fun i' => (h12c.2.2.2.1.1 i').1) hM12 i j
    rcases hM23.2 (j, atlasCoord C2.phi (h12.f (i, y)) j) hw23 with ⟨k, hkEv, hkD⟩
    have hEv : ∀ᶠ u in 𝓝 y, u ∈ h12.Vsrc i ∧ AtlasInChart C2.O (h12.f (i, u)) j ∧
        atlasCoord C2.phi (h12.f (i, u)) j ∈ h23.Vsrc j ∧
        AtlasInChart C3.O (h23.f (j, atlasCoord C2.phi (h12.f (i, u)) j)) k := by
      filter_upwards [(hA1.1.mem_nhds ⟨hy12, hj⟩),
        hD1.continuousAt.preimage_mem_nhds ((h23p.2.2.2.2.1.1 j).1.mem_nhds hw23),
        hD1.continuousAt.eventually hkEv] with u h1 h2 h3
      exact ⟨h1.1, h1.2, h2, h3⟩
    refine ⟨k, hEv.mono fun u ⟨h1, h2, h3, h4⟩ =>
        (h4hb_same_trans hC3.1.1 (hfIndep i u j h1 h2 h3) (h4hb_in_same_coord h4)).1,
      (hkD.comp y hD1).congr_of_eventuallyEq (hEv.mono fun u ⟨h1, h2, h3, h4⟩ => by
        show atlasCoord C3.phi (h13.f (i, u)) k = atlasCoord C3.phi (h23.f (j, atlasCoord C2.phi (h12.f (i, u)) j)) k
        exact (h4hb_same_trans hC3.1.1 (hfIndep i u j h1 h2 h3) (h4hb_in_same_coord h4)).2)⟩
  have hMapI : IsAtlasMapOn C3.O C3.phi C1.O C1.phi h13.Vtgt h13.fInv := by
    refine ⟨fun p q hp hq hS => ?_, fun ⟨k, w⟩ ⟨hw23, j, hj, hy12⟩ => ?_⟩
    · simp only [h13, h4CompAffHom, dite_eq_left hp.2, dite_eq_left hq.2]
      exact hM12i.1 _ _ hp.2.choose_spec.2 hq.2.choose_spec.2
        (h4hb_same_trans hC2.1.1 (h4hb_same_symm hC2.1.1 (h4hb_in_same_coord hp.2.choose_spec.1))
          (h4hb_same_trans hC2.1.1 (hM23i.1 p q hp.1 hq.1 hS) (h4hb_in_same_coord hq.2.choose_spec.1)))
    · have hD1 := h4hb_diff_atlasCoord hC2.1.1 hM23i hw23 hj
      have hA1 := h4hb_open_atlasIn hC2.1.1 (fun k' => (h23p.2.2.2.2.2.1.1 k').1) hM23i k j
      rcases hM12i.2 (j, atlasCoord C2.phi (h23.fInv (k, w)) j) hy12 with ⟨i, hiEv, hiD⟩
      have hEv : ∀ᶠ u in 𝓝 w, u ∈ h23.Vtgt k ∧ AtlasInChart C2.O (h23.fInv (k, u)) j ∧
          atlasCoord C2.phi (h23.fInv (k, u)) j ∈ h12.Vtgt j ∧
          AtlasInChart C1.O (h12.fInv (j, atlasCoord C2.phi (h23.fInv (k, u)) j)) i := by
        filter_upwards [(hA1.1.mem_nhds ⟨hw23, hj⟩),
          hD1.continuousAt.preimage_mem_nhds ((h12c.2.2.2.2.1.1 j).1.mem_nhds hy12),
          hD1.continuousAt.eventually hiEv] with u h1 h2 h3
        exact ⟨h1.1, h1.2, h2, h3⟩
      refine ⟨i, hEv.mono fun u ⟨h1, h2, h3, h4⟩ =>
          (h4hb_same_trans hC1.1.1 (hbIndep k u j h1 h2 h3) (h4hb_in_same_coord h4)).1,
        (hiD.comp w hD1).congr_of_eventuallyEq (hEv.mono fun u ⟨h1, h2, h3, h4⟩ => by
          show atlasCoord C1.phi (h13.fInv (k, u)) i = atlasCoord C1.phi (h12.fInv (j, atlasCoord C2.phi (h23.fInv (k, u)) j)) i
          exact (h4hb_same_trans hC1.1.1 (hbIndep k u j h1 h2 h3) (h4hb_in_same_coord h4)).2)⟩
  have hFw : ∀ p q, AtlasMapsTo C1.O C1.phi C3.O C3.phi h13.Vsrc h13.f p q →
      AtlasMapsTo C3.O C3.phi C1.O C1.phi h13.Vtgt h13.fInv q p := by
    rintro p q ⟨p0, hp0s, ⟨hp0V, j, hj, hw23⟩, hfp0⟩
    have hM23p : AtlasMapsTo C2.O C2.phi C3.O C3.phi h23.Vsrc h23.f
        (j, atlasCoord C2.phi (h12.f p0) j) q :=
      ⟨_, h4hb_same_refl hC2.1.1 ((h23p.2.2.2.2.1.1 j).2 hw23), hw23,
        h4hb_same_trans hC3.1.1 (h4hb_same_symm hC3.1.1 (hfIndep p0.1 p0.2 j hp0V hj hw23)) hfp0⟩
    rcases h23p.2.2.2.2.2.2.2.2.1 _ _ hM23p with ⟨q0, hq0s, hq0V, hq0f⟩
    rcases h12c.2.2.2.2.2.2.2.1 p (j, atlasCoord C2.phi (h12.f p0) j)
        ⟨p0, hp0s, hp0V, h4hb_in_same_coord hj⟩ with ⟨r0, hr0s, hr0V, hr0f⟩
    have hSr := h4hb_same_trans hC2.1.1 hq0f hr0s
    have hSrV : atlasCoord C2.phi (h23.fInv q0) r0.1 ∈ h12.Vtgt r0.1 := by
      change C2.phi (h23.fInv q0).1 r0.1 (h23.fInv q0).2 ∈ _; rw [hSr.2]; exact hr0V
    refine ⟨q0, hq0s, ⟨hq0V, r0.1, hSr.1, hSrV⟩,
      h4hb_same_trans hC1.1.1 (hbIndep q0.1 q0.2 r0.1 hq0V hSr.1 hSrV) ?_⟩
    have hEq : (r0.1, atlasCoord C2.phi (h23.fInv q0) r0.1) = r0 := Prod.ext rfl hSr.2
    rw [hEq]; exact hr0f
  have hBw : ∀ p q, AtlasMapsTo C3.O C3.phi C1.O C1.phi h13.Vtgt h13.fInv q p →
      AtlasMapsTo C1.O C1.phi C3.O C3.phi h13.Vsrc h13.f p q := by
    rintro p q ⟨q0, hq0s, ⟨hq0V, j, hj, hy12⟩, hq0f⟩
    have hM12p : AtlasMapsTo C2.O C2.phi C1.O C1.phi h12.Vtgt h12.fInv
        (j, atlasCoord C2.phi (h23.fInv q0) j) p :=
      ⟨_, h4hb_same_refl hC2.1.1 ((h12c.2.2.2.2.1.1 j).2 hy12), hy12,
        h4hb_same_trans hC1.1.1 (h4hb_same_symm hC1.1.1 (hbIndep q0.1 q0.2 j hq0V hj hy12)) hq0f⟩
    rcases h12c.2.2.2.2.2.2.2.2.1 _ _ hM12p with ⟨p0, hp0s, hp0V, hp0f⟩
    rcases h23p.2.2.2.2.2.2.2.2.2.1 (j, atlasCoord C2.phi (h23.fInv q0) j) q
        ⟨q0, hq0s, hq0V, h4hb_in_same_coord hj⟩ with ⟨r0, hr0s, hr0V, hr0f⟩
    have hSr := h4hb_same_trans hC2.1.1 hp0f hr0s
    have hSrV : atlasCoord C2.phi (h12.f p0) r0.1 ∈ h23.Vsrc r0.1 := by
      change C2.phi (h12.f p0).1 r0.1 (h12.f p0).2 ∈ _; rw [hSr.2]; exact hr0V
    refine ⟨p0, hp0s, ⟨hp0V, r0.1, hSr.1, hSrV⟩,
      h4hb_same_trans hC3.1.1 (hfIndep p0.1 p0.2 r0.1 hp0V hSr.1 hSrV) ?_⟩
    have hEq : (r0.1, atlasCoord C2.phi (h12.f p0) r0.1) = r0 := Prod.ext rfl hSr.2
    rw [hEq]; exact hr0f
  refine ⟨⟨by rw [hB13]; exact h23p.1, by rw [hB13]; exact h23p.2.1, by rw [hB13]; exact h23p.2.2.1,
    by rw [hB13]; exact h23p.2.2.2.1, hVsrc, hVtgt, hMapF, hMapI, hFw, hBw, ?_, ?_,
    h4hb_compAff_cocycle hC2 hM12.1 hCoc12 hCoc23 hU12 hU23, ?_⟩, by rw [hB13]; exact hInv13⟩
  · intro i k
    have hOp1 : ∀ j, IsOpen {y | y ∈ h12.Vsrc i ∧ AtlasInChart C2.O (h12.f (i, y)) j} :=
      fun j => (h4hb_open_atlasIn hC2.1.1 (fun i' => (h12c.2.2.2.1.1 i').1) hM12 i j).1
    have hOp2 : ∀ j, IsOpen {w | w ∈ h23.Vsrc j ∧ AtlasInChart C3.O (h23.f (j, w)) k} :=
      fun j => (h4hb_open_atlasIn hC3.1.1 (fun j' => (h23p.2.2.2.2.1.1 j').1) hM23 j k).1
    have hEvUS : ∀ y, y ∈ h13.Vsrc i → AtlasInChart C3.O (h13.f (i, y)) k →
        ∃ j, y ∈ h12.Vsrc i ∧ AtlasInChart C2.O (h12.f (i, y)) j ∧
          atlasCoord C2.phi (h12.f (i, y)) j ∈ h23.Vsrc j ∧
          AtlasInChart C3.O (h23.f (j, atlasCoord C2.phi (h12.f (i, y)) j)) k ∧
          (h13.unit i k =ᶠ[𝓝 y] fun u =>
            h23.unit j k (atlasCoord C2.phi (h12.f (i, u)) j) * h12.unit i j u) ∧
          (h13.shift i k =ᶠ[𝓝 y] fun u =>
            (h23.unit j k (atlasCoord C2.phi (h12.f (i, u)) j))⁻¹ * h12.shift i j u +
              h23.shift j k (atlasCoord C2.phi (h12.f (i, u)) j)) := by
      intro y ⟨hy12, j, hj, hw23⟩ hk
      have hk23 : AtlasInChart C3.O (h23.f (j, atlasCoord C2.phi (h12.f (i, y)) j)) k :=
        (h4hb_same_trans hC3.1.1 (h4hb_same_symm hC3.1.1 (hfIndep i y j hy12 hj hw23))
          (h4hb_in_same_coord hk)).1
      have hD1 := h4hb_diff_atlasCoord hC2.1.1 hM12 hy12 hj
      have hEv : ∀ᶠ u in 𝓝 y, u ∈ h12.Vsrc i ∧ AtlasInChart C2.O (h12.f (i, u)) j ∧
          atlasCoord C2.phi (h12.f (i, u)) j ∈ h23.Vsrc j ∧
          AtlasInChart C3.O (h23.f (j, atlasCoord C2.phi (h12.f (i, u)) j)) k := by
        filter_upwards [(hOp1 j).mem_nhds ⟨hy12, hj⟩,
          hD1.continuousAt.preimage_mem_nhds ((hOp2 j).mem_nhds ⟨hw23, hk23⟩)] with u h1 h2
        exact ⟨h1.1, h1.2, h2.1, h2.2⟩
      exact ⟨j, hy12, hj, hw23, hk23,
        hEv.mono fun u ⟨h1, h2, h3, h4⟩ =>
          (h4hb_compAff_eval hC1 hC2 hC3 hM23.1 hCoc12 hCoc23 hU23 h1 ((h12c.2.2.2.1.1 i).2 h1) h2 h3 h4).2.2.1,
        hEv.mono fun u ⟨h1, h2, h3, h4⟩ =>
          (h4hb_compAff_eval hC1 hC2 hC3 hM23.1 hCoc12 hCoc23 hU23 h1 ((h12c.2.2.2.1.1 i).2 h1) h2 h3 h4).2.2.2⟩
    refine ⟨fun y ⟨hy13, hk⟩ => ?_, fun y ⟨hy13, hk⟩ => ?_⟩
    · rcases hEvUS y hy13 hk with ⟨j, hy12, hj, hw23, hk23, hEqU, _⟩
      have hD1 := h4hb_diff_atlasCoord hC2.1.1 hM12 hy12 hj
      have hu1 := ((h12c.2.2.2.2.2.2.2.2.2.1 i j).1 y ⟨hy12, hj⟩).differentiableAt ((hOp1 j).mem_nhds ⟨hy12, hj⟩)
      have hu2 := (((h23p.2.2.2.2.2.2.2.2.2.2.1 j k).1 _ ⟨hw23, hk23⟩).differentiableAt
        ((hOp2 j).mem_nhds ⟨hw23, hk23⟩)).comp y hD1
      exact ((hu2.mul hu1).congr_of_eventuallyEq hEqU).differentiableWithinAt
    · rcases hEvUS y hy13 hk with ⟨j, hy12, hj, hw23, hk23, _, hEqS⟩
      have hD1 := h4hb_diff_atlasCoord hC2.1.1 hM12 hy12 hj
      have hs1 := ((h12c.2.2.2.2.2.2.2.2.2.1 i j).2 y ⟨hy12, hj⟩).differentiableAt ((hOp1 j).mem_nhds ⟨hy12, hj⟩)
      have hu2 := (((h23p.2.2.2.2.2.2.2.2.2.2.1 j k).1 _ ⟨hw23, hk23⟩).differentiableAt
        ((hOp2 j).mem_nhds ⟨hw23, hk23⟩)).comp y hD1
      have hs2 := (((h23p.2.2.2.2.2.2.2.2.2.2.1 j k).2 _ ⟨hw23, hk23⟩).differentiableAt
        ((hOp2 j).mem_nhds ⟨hw23, hk23⟩)).comp y hD1
      exact ((((hu2.inv (hU23 j _ k hw23 hk23)).mul hs1).add hs2).congr_of_eventuallyEq hEqS).differentiableWithinAt
  · intro i y k ⟨hy12, j, hj, hw23⟩ hk
    have hMid := hfIndep i y j hy12 hj hw23
    have hk23 := h4hb_same_trans hC3.1.1 (h4hb_same_symm hC3.1.1 hMid) (h4hb_in_same_coord hk)
    have hEv := h4hb_compAff_eval hC1 hC2 hC3 hM23.1 hCoc12 hCoc23 hU23 hy12 ((h12c.2.2.2.1.1 i).2 hy12) hj hw23 hk23.1
    rw [hEv.2.2.1]
    refine ⟨mul_ne_zero (hU23 j _ k hw23 hk23.1) (hU12 i y j hy12 hj), fun v => ?_⟩
    have hD1 := h4hb_diff_atlasCoord hC2.1.1 hM12 hy12 hj
    have hD2 := h4hb_diff_atlasCoord hC3.1.1 hM23 hw23 hk23.1
    have hOp1 := (h4hb_open_atlasIn hC2.1.1 (fun i' => (h12c.2.2.2.1.1 i').1) hM12 i j).1
    have hOp2 := (h4hb_open_atlasIn hC3.1.1 (fun j' => (h23p.2.2.2.2.1.1 j').1) hM23 j k).1
    have hEqF : (fun u => atlasCoord C3.phi (h13.f (i, u)) k) =ᶠ[𝓝 y]
        fun u => atlasCoord C3.phi (h23.f (j, atlasCoord C2.phi (h12.f (i, u)) j)) k := by
      filter_upwards [hOp1.mem_nhds ⟨hy12, hj⟩,
        hD1.continuousAt.preimage_mem_nhds (hOp2.mem_nhds ⟨hw23, hk23.1⟩)] with u h1 h2
      exact (h4hb_same_trans hC3.1.1 (hfIndep i u j h1.1 h1.2 h2.1) (h4hb_in_same_coord h2.2)).2
    have hFD := hD2.hasFDerivAt.comp y hD1.hasFDerivAt
    rw [hEqF.fderiv_eq]
    have hFD' : fderiv ℂ (fun u => atlasCoord C3.phi (h23.f (j, atlasCoord C2.phi (h12.f (i, u)) j)) k) y =
        (fderiv ℂ (fun u => atlasCoord C3.phi (h23.f (j, u)) k) (atlasCoord C2.phi (h12.f (i, y)) j)).comp
          (fderiv ℂ (fun u => atlasCoord C2.phi (h12.f (i, u)) j) y) := hFD.fderiv
    have hk23c : atlasCoord C3.phi (h23.f (j, atlasCoord C2.phi (h12.f (i, y)) j)) k =
        atlasCoord C3.phi (h13.f (i, y)) k := hk23.2
    change (C3.alpha k (atlasCoord C3.phi (h13.f (i, y)) k)) _ =
      h23.unit j k (atlasCoord C2.phi (h12.f (i, y)) j) * h12.unit i j y * C1.alpha i y v
    rw [hFD', ContinuousLinearMap.comp_apply, ← hk23c,
      (h23p.2.2.2.2.2.2.2.2.2.2.2.1 j _ k hw23 hk23.1).2,
      (h12c.2.2.2.2.2.2.2.2.2.2.1 i y j hy12 hj).2, mul_assoc]
  · filter_upwards [h12c.2.2.2.2.2.2.2.2.2.2.2.2, h23p.2.2.2.2.2.2.2.2.2.2.2.2.2] with x ⟨r1, r2, h1⟩ ⟨s1, s2, h2⟩
    rw [hB12] at h1
    refine ⟨fun a z => s1 (r1 a z).1 (r1 a z).2, fun b z => s2 (r2 b z).1 (r2 b z).2, fun a b z => ?_⟩
    set a1 := (r1 a z.1).1; set b1 := (r2 b z.2).1; set z1 := ((r1 a z.1).2, (r2 b z.2).2)
    set a2 := (s1 a1 z1.1).1; set b2 := (s2 b1 z1.2).1; set z2 := ((s1 a1 z1.1).2, (s2 b1 z1.2).2)
    rcases (h1 a b z).1 with ⟨p0, hp0s, hp0V, hfp0⟩
    rcases (h2 a1 b1 z1).1 with ⟨q0, hq0s, hq0V, hfq0⟩
    have hSq := h4hb_same_trans hC2.1.1 hfp0 hq0s
    have hSqV : atlasCoord C2.phi (h12.f p0) q0.1 ∈ h23.Vsrc q0.1 := by
      change C2.phi (h12.f p0).1 q0.1 (h12.f p0).2 ∈ _; rw [hSq.2]; exact hq0V
    have hEqQ : (q0.1, atlasCoord C2.phi (h12.f p0) q0.1) = q0 := Prod.ext rfl hSq.2
    have hB13x : (h4CompAffHom C2 h12 h23).base x = h23.base x := by simp [h4CompAffHom, hB12]
    refine ⟨⟨p0, hp0s, ⟨hp0V, q0.1, hSq.1, hSqV⟩,
      h4hb_same_trans hC3.1.1 (hfIndep p0.1 p0.2 q0.1 hp0V hSq.1 hSqV)
        (by rw [hEqQ, hB13x]; exact hfq0)⟩, fun i k hi ⟨hy12, j, hj, hw23⟩ hkF hkQ => ?_⟩
    have hMid := hfIndep i _ j hy12 hj hw23
    have hk23 := h4hb_same_trans hC3.1.1 (h4hb_same_symm hC3.1.1 hMid) (h4hb_in_same_coord hkF)
    have hEv := h4hb_compAff_eval hC1 hC2 hC3 hM23.1 hCoc12 hCoc23 hU23 hy12 ((h12c.2.2.2.1.1 i).2 hy12)
      hj hw23 hk23.1
    rw [hEv.2.2.1, hEv.2.2.2, hB13x]
    have hQ2S : AtlasSame C2.O C2.phi (h12.f (i, atlasCoord C1.phi (C1.Q x a b z) i)) (C2.Q x a1 b1 z1) :=
      h4hb_same_trans hC2.1.1 (hM12.1 _ p0 hy12 hp0V
        (h4hb_same_trans hC1.1.1 (h4hb_same_symm hC1.1.1 (h4hb_in_same_coord hi)) hp0s)) hfp0
    have hjQ2 := h4hb_same_trans hC2.1.1 (h4hb_same_symm hC2.1.1 hQ2S) (h4hb_in_same_coord hj)
    have hjQ2V : atlasCoord C2.phi (C2.Q x a1 b1 z1) j ∈ h23.Vsrc j := by
      change C2.phi (C2.Q x a1 b1 z1).1 j (C2.Q x a1 b1 z1).2 ∈ _; rw [hjQ2.2]; exact hw23
    have hT1 := (h1 a b z).2 i j hi hy12 hj hjQ2.1
    have hT2 := (h2 a1 b1 z1).2 j k hjQ2.1 hjQ2V
      (by change AtlasInChart C3.O (h23.f (j, C2.phi (C2.Q x a1 b1 z1).1 j (C2.Q x a1 b1 z1).2)) k; rw [hjQ2.2]; exact hk23.1)
      (by rwa [hB13x] at hkQ)
    change C3.tau (h23.base x) a2 b2 z2 k = _
    have hT2' := hT2
    change C3.tau (h23.base x) a2 b2 z2 k =
      (h23.unit j k (C2.phi (C2.Q x a1 b1 z1).1 j (C2.Q x a1 b1 z1).2))⁻¹ * C2.tau x a1 b1 z1 j +
        h23.shift j k (C2.phi (C2.Q x a1 b1 z1).1 j (C2.Q x a1 b1 z1).2) at hT2'
    rw [hjQ2.2] at hT2'
    dsimp only [id, a1, b1, z1] at hT1 hT2' ⊢
    rw [hT2', hT1, mul_inv]; ring

private lemma h4hb_compAff_right_congr_moving {Lam : ℂ} {ι₁ ι₂ ι₃ : Type}
    {C1 : CalibratedAffineTuple ι₁} {C2 : CalibratedAffineTuple ι₂} {C3 : CalibratedAffineTuple ι₃}
    (hC1 : IsCalibratedAffineObject Lam C1) (hC2 : IsCalibratedAffineObject Lam C2)
    (hC3 : IsCalibratedAffineObject Lam C3)
    {h12 h12' : CalibratedAffineHom ι₁ ι₂} {h23 : CalibratedAffineHom ι₂ ι₃}
    (hB23 : h23.base = id)
    (hV12 : IsAtlasNbhd C1.U C1.O C1.phi h12.Vsrc {p | ∃ a b z, p = C1.Q 0 a b z})
    (hV12' : IsAtlasNbhd C1.U C1.O C1.phi h12'.Vsrc {p | ∃ a b z, p = C1.Q 0 a b z})
    (hM12 : IsAtlasMapOn C1.O C1.phi C2.O C2.phi h12.Vsrc h12.f)
    (hM12' : IsAtlasMapOn C1.O C1.phi C2.O C2.phi h12'.Vsrc h12'.f)
    (hM23 : IsAtlasMapOn C2.O C2.phi C3.O C3.phi h23.Vsrc h23.f)
    (hV23o : ∀ j, IsOpen (h23.Vsrc j) ∧ h23.Vsrc j ⊆ C2.U j)
    (hSky12 : ∀ a b z, ∃ a' b' z', AtlasMapsTo C1.O C1.phi C2.O C2.phi h12.Vsrc h12.f
      (C1.Q 0 a b z) (C2.Q (h12.base 0) a' b' z'))
    (hCov23 : ∀ a b z j, AtlasInChart C2.O (C2.Q (h12.base 0) a b z) j →
      atlasCoord C2.phi (C2.Q (h12.base 0) a b z) j ∈ h23.Vsrc j)
    (_hU12 : ∀ i y j, y ∈ h12.Vsrc i → AtlasInChart C2.O (h12.f (i, y)) j → h12.unit i j y ≠ 0)
    (hU12' : ∀ i y j, y ∈ h12'.Vsrc i → AtlasInChart C2.O (h12'.f (i, y)) j → h12'.unit i j y ≠ 0)
    (hU23 : ∀ j w k, w ∈ h23.Vsrc j → AtlasInChart C3.O (h23.f (j, w)) k → h23.unit j k w ≠ 0)
    (hCoc12 : ∀ i i' j j' y y', y ∈ h12.Vsrc i → y' ∈ h12.Vsrc i' →
      AtlasSame C1.O C1.phi (i, y) (i', y') → AtlasInChart C2.O (h12.f (i, y)) j →
      AtlasInChart C2.O (h12.f (i', y')) j' →
      h12.unit i' j' y' * C1.c i i' y = C2.c j j' (atlasCoord C2.phi (h12.f (i, y)) j) * h12.unit i j y ∧
      (h12.unit i' j' y')⁻¹ * C1.a i i' y + h12.shift i' j' y' =
        (C2.c j j' (atlasCoord C2.phi (h12.f (i, y)) j))⁻¹ * h12.shift i j y +
          C2.a j j' (atlasCoord C2.phi (h12.f (i, y)) j))
    (hCoc12' : ∀ i i' j j' y y', y ∈ h12'.Vsrc i → y' ∈ h12'.Vsrc i' →
      AtlasSame C1.O C1.phi (i, y) (i', y') → AtlasInChart C2.O (h12'.f (i, y)) j →
      AtlasInChart C2.O (h12'.f (i', y')) j' →
      h12'.unit i' j' y' * C1.c i i' y = C2.c j j' (atlasCoord C2.phi (h12'.f (i, y)) j) * h12'.unit i j y ∧
      (h12'.unit i' j' y')⁻¹ * C1.a i i' y + h12'.shift i' j' y' =
        (C2.c j j' (atlasCoord C2.phi (h12'.f (i, y)) j))⁻¹ * h12'.shift i j y +
          C2.a j j' (atlasCoord C2.phi (h12'.f (i, y)) j))
    (hCoc23 : ∀ j j' k k' w w', w ∈ h23.Vsrc j → w' ∈ h23.Vsrc j' →
      AtlasSame C2.O C2.phi (j, w) (j', w') → AtlasInChart C3.O (h23.f (j, w)) k →
      AtlasInChart C3.O (h23.f (j', w')) k' →
      h23.unit j' k' w' * C2.c j j' w = C3.c k k' (atlasCoord C3.phi (h23.f (j, w)) k) * h23.unit j k w ∧
      (h23.unit j' k' w')⁻¹ * C2.a j j' w + h23.shift j' k' w' =
        (C3.c k k' (atlasCoord C3.phi (h23.f (j, w)) k))⁻¹ * h23.shift j k w +
          C3.a k k' (atlasCoord C3.phi (h23.f (j, w)) k))
    (hEq12 : CalibratedAffineComparisonGermEq C1 C2 h12 h12') :
    CalibratedAffineComparisonGermEq C1 C3 (h4CompAffHom C2 h12 h23) (h4CompAffHom C2 h12' h23) := by
  rcases hEq12 with ⟨hB12, W1, hW1, hIn1, hMap1, hUS1⟩
  have hBase : (h4CompAffHom C2 h12 h23).base =ᶠ[𝓝 (0 : MPt)] (h4CompAffHom C2 h12' h23).base :=
    hB12.mono fun x hx => by show h23.base (h12.base x) = h23.base (h12'.base x); rw [hB23]; exact hx
  let W : ι₁ → Set P9Pt := fun i =>
    {y ∈ h12.Vsrc i | (∃ i0, y ∈ C1.O i i0 ∧ C1.phi i i0 y ∈ W1 i0) ∧
      ∃ j, AtlasInChart C2.O (h12.f (i, y)) j ∧ atlasCoord C2.phi (h12.f (i, y)) j ∈ h23.Vsrc j}
  have hW : IsAtlasNbhd C1.U C1.O C1.phi W {p | ∃ a b z, p = C1.Q 0 a b z} := by
    refine ⟨fun i => ⟨isOpen_iff_mem_nhds.mpr fun y ⟨hy12, ⟨i0, hyO, hyW1⟩, j, hj, hw⟩ => ?_,
        fun _ hy => (hV12.1 i).2 hy.1⟩, fun p ⟨a, b, z, hp⟩ => ?_⟩
    · have hA := h4hb_open_atlasIn hC2.1.1 (fun i' => (hV12.1 i').1) hM12 i j
      have hO1 : IsOpen {z ∈ h12.Vsrc i | z ∈ C1.O i i0 ∧ C1.phi i i0 z ∈ W1 i0} :=
        (hV12.1 i).1.inter ((hC1.1.1.2.2.2.1 i i0).continuousOn.isOpen_inter_preimage
          (hC1.1.1.2.1 i i0).1 (hW1.1 i0).1)
      have hO2 : IsOpen {z ∈ h12.Vsrc i | AtlasInChart C2.O (h12.f (i, z)) j ∧
          atlasCoord C2.phi (h12.f (i, z)) j ∈ h23.Vsrc j} := by
        have hI := hA.2.isOpen_inter_preimage hA.1 (hV23o j).1
        convert hI using 1; ext z
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
      exact Filter.mem_of_superset ((hO1.inter hO2).mem_nhds ⟨⟨hy12, hyO, hyW1⟩, ⟨hy12, hj, hw⟩⟩)
        fun _ hz => ⟨hz.1.1, ⟨i0, hz.1.2⟩, j, hz.2.2⟩
    · subst hp
      rcases hW1.2 (C1.Q 0 a b z) ⟨a, b, z, rfl⟩ with ⟨p0, hp0, hp0W⟩
      rcases (hIn1 (C1.Q 0 a b z) ⟨p0, hp0, hp0W⟩).1 with ⟨p1, hp1, hp1V⟩
      rcases hSky12 a b z with ⟨a', b', z', hMp⟩
      have hFp1 : AtlasSame C2.O C2.phi (h12.f p1) (C2.Q (h12.base 0) a' b' z') :=
        h4hb_mapsTo_eval hC2.1.1 hM12.1 hp1V
          (h4hb_mapsTo_congr hC1.1.1 hC2.1.1 hp1
            (h4hb_same_refl hC2.1.1 ((hC2.1.1.2.1 _ _).2 (h4hb_same_symm hC2.1.1 hMp.choose_spec.2.2).1)) hMp)
      rcases hM12.2 p1 hp1V with ⟨j, hjEv, _⟩
      have hjIn : AtlasInChart C2.O (C2.Q (h12.base 0) a' b' z') j :=
        (h4hb_same_trans hC2.1.1 (h4hb_same_symm hC2.1.1 hFp1) (h4hb_in_same_coord hjEv.self_of_nhds)).1
      have hjEq : atlasCoord C2.phi (h12.f p1) j = atlasCoord C2.phi (C2.Q (h12.base 0) a' b' z') j :=
        (h4hb_same_trans hC2.1.1 (h4hb_same_symm hC2.1.1 hFp1) (h4hb_in_same_coord hjEv.self_of_nhds)).2.symm
      have hS10 := h4hb_same_trans hC1.1.1 (h4hb_same_symm hC1.1.1 hp1) hp0
      exact ⟨p1, hp1, hp1V, ⟨p0.1, hS10.1, by rw [hS10.2]; exact hp0W⟩,
        j, hjEv.self_of_nhds, by rw [hjEq]; exact hCov23 a' b' z' j hjIn⟩
  have hW_to1 : ∀ p, AtlasIn C1.O C1.phi W p → AtlasIn C1.O C1.phi W1 p :=
    fun _ ⟨r, hpr, _, ⟨i0, hrO, hrW⟩, _⟩ => ⟨(i0, C1.phi r.1 i0 r.2), h4hb_same_trans hC1.1.1 hpr ⟨hrO, rfl⟩, hrW⟩
  let h13 := h4CompAffHom C2 h12 h23
  let h13' := h4CompAffHom C2 h12' h23
  refine ⟨hBase, W, hW, fun p ⟨r, hpr, hr12, ⟨i0, hrO, hrW⟩, j, hj, hw⟩ => ?_,
    fun p q ⟨r, hpr, hr12, ⟨i0, hrO, hrW⟩, j, hj, hw⟩ => ?_,
    fun i i' k y y' hy hy' hpW hSame hk hk' => ?_⟩
  · have hrW1 : AtlasIn C1.O C1.phi W1 r := ⟨(i0, C1.phi r.1 i0 r.2), ⟨hrO, rfl⟩, hrW⟩
    rcases (hIn1 r hrW1).2 with ⟨r', hrr', hr'V⟩
    have hfr' : AtlasSame C2.O C2.phi (h12.f r) (h12'.f r') :=
      h4hb_same_symm hC2.1.1 <| h4hb_mapsTo_eval hC2.1.1 hM12'.1 hr'V
        ((hMap1 r' (h12.f r) (h4hb_in_same hC1.1.1 hrr' hrW1)).mp
          ⟨r, h4hb_same_symm hC1.1.1 hrr', hr12, h4hb_same_refl hC2.1.1 (h4hb_in_mem hC2.1.1 hj).1⟩)
    have hj' := h4hb_same_trans hC2.1.1 (h4hb_same_symm hC2.1.1 hfr') (h4hb_in_same_coord hj)
    have hj'c : atlasCoord C2.phi (h12'.f (r'.1, r'.2)) j = atlasCoord C2.phi (h12.f r) j := hj'.2
    exact ⟨⟨r, hpr, hr12, j, hj, hw⟩, ⟨r', h4hb_same_trans hC1.1.1 hpr hrr', hr'V, j, hj'.1, by rw [hj'c]; exact hw⟩⟩
  · have hrW1 : AtlasIn C1.O C1.phi W1 r := ⟨(i0, C1.phi r.1 i0 r.2), ⟨hrO, rfl⟩, hrW⟩
    rcases (hIn1 r hrW1).2 with ⟨r', hrr', hr'V⟩
    have hfr' : AtlasSame C2.O C2.phi (h12.f r) (h12'.f r') :=
      h4hb_same_symm hC2.1.1 <| h4hb_mapsTo_eval hC2.1.1 hM12'.1 hr'V
        ((hMap1 r' (h12.f r) (h4hb_in_same hC1.1.1 hrr' hrW1)).mp
          ⟨r, h4hb_same_symm hC1.1.1 hrr', hr12, h4hb_same_refl hC2.1.1 (h4hb_in_mem hC2.1.1 hj).1⟩)
    have hj' := h4hb_same_trans hC2.1.1 (h4hb_same_symm hC2.1.1 hfr') (h4hb_in_same_coord hj)
    have hj'1 : AtlasInChart C2.O (h12'.f (r'.1, r'.2)) j := hj'.1
    have hj'c : atlasCoord C2.phi (h12'.f (r'.1, r'.2)) j = atlasCoord C2.phi (h12.f r) j := hj'.2
    have hr13 : r.2 ∈ h13.Vsrc r.1 := ⟨hr12, j, hj, hw⟩
    have hr'13 : r'.2 ∈ h13'.Vsrc r'.1 := ⟨hr'V, j, hj'1, by rw [hj'c]; exact hw⟩
    have hk0 := (hM23.2 (j, atlasCoord C2.phi (h12.f r) j) hw).choose_spec.1.self_of_nhds
    have hE1 := h4hb_compAff_eval hC1 hC2 hC3 hM23.1 hCoc12 hCoc23 hU23 hr12 ((hV12.1 r.1).2 hr12) hj hw hk0
    have hE2 := h4hb_compAff_eval hC1 hC2 hC3 hM23.1 hCoc12' hCoc23 hU23 hr'V ((hV12'.1 r'.1).2 hr'V)
      hj'1 (by rw [hj'c]; exact hw) (by rw [hj'c]; exact hk0)
    have hE2' := hE2.2.1; rw [hj'c] at hE2'
    have hSame13 : AtlasSame C3.O C3.phi (h13.f r) (h13'.f r') :=
      h4hb_same_trans hC3.1.1 hE1.2.1 (h4hb_same_symm hC3.1.1 hE2')
    constructor
    · intro ⟨p0, hpp0, hp0V, hf0⟩
      refine ⟨r', h4hb_same_trans hC1.1.1 hpr hrr', hr'13,
        h4hb_same_trans hC3.1.1 (h4hb_same_symm hC3.1.1 hSame13)
          (h4hb_same_trans hC3.1.1 (h4hb_compAff_respects hC2 hM12.1 hM23.1 r p0 hr13 hp0V
            (h4hb_same_trans hC1.1.1 (h4hb_same_symm hC1.1.1 hpr) hpp0)) hf0)⟩
    · intro ⟨p0, hpp0, hp0V, hf0⟩
      refine ⟨r, hpr, hr13,
        h4hb_same_trans hC3.1.1 hSame13
          (h4hb_same_trans hC3.1.1 (h4hb_compAff_respects hC2 hM12'.1 hM23.1 r' p0 hr'13 hp0V
            (h4hb_same_trans hC1.1.1 (h4hb_same_symm hC1.1.1 (h4hb_same_trans hC1.1.1 hpr hrr')) hpp0)) hf0)⟩
  · simp only [h4CompAffHom, dite_eq_left hy.2, dite_eq_left hy'.2] at hk hk' ⊢
    set j := hy.2.choose; set w := atlasCoord C2.phi (h12.f (i, y)) j
    set j' := hy'.2.choose; set w' := atlasCoord C2.phi (h12'.f (i', y')) j'
    have hF12 : AtlasSame C2.O C2.phi (h12.f (i, y)) (h12'.f (i', y')) :=
      h4hb_same_symm hC2.1.1 <| h4hb_mapsTo_eval hC2.1.1 hM12'.1 hy'.1
        ((hMap1 (i', y') (h12.f (i, y)) (h4hb_in_same hC1.1.1 hSame (hW_to1 _ hpW))).mp
          ⟨(i, y), h4hb_same_symm hC1.1.1 hSame, hy.1, h4hb_same_refl hC2.1.1 (h4hb_in_mem hC2.1.1 hy.2.choose_spec.1).1⟩)
    have hSW : AtlasSame C2.O C2.phi (j, w) (j', w') :=
      h4hb_same_trans hC2.1.1 (h4hb_same_symm hC2.1.1 (h4hb_in_same_coord hy.2.choose_spec.1))
        (h4hb_same_trans hC2.1.1 hF12 (h4hb_in_same_coord hy'.2.choose_spec.1))
    have hj'1 : AtlasInChart C2.O (h12.f (i, y)) j' :=
      (h4hb_same_trans hC2.1.1 (h4hb_in_same_coord hy.2.choose_spec.1) hSW).1
    have hUS1' := hUS1 i i' j' y y' hy.1 hy'.1 (hW_to1 _ hpW) hSame hj'1 hy'.2.choose_spec.1
    have hCoc1 := hCoc12 i i j j' y y hy.1 hy.1 (h4hb_same_refl hC1.1.1 ((hV12.1 i).2 hy.1))
      hy.2.choose_spec.1 hj'1
    rw [hC1.1.2.1.1.2.1 i y ((hV12.1 i).2 hy.1), mul_one,
        hC1.2.2.2.1.2.1 i y ((hV12.1 i).2 hy.1), mul_zero, zero_add] at hCoc1
    have hCoc2 := hCoc23 j j' k k w w' hy.2.choose_spec.2 hy'.2.choose_spec.2 hSW hk hk'
    have hwkU := (h4hb_in_mem hC3.1.1 hk).2
    rw [hC3.1.2.1.1.2.1 k _ hwkU, one_mul, inv_one, one_mul, hC3.2.2.2.1.2.1 k _ hwkU, add_zero] at hCoc2
    have hu23' := hU23 j' w' k hy'.2.choose_spec.2 hk'
    have hu12' := hU12' i' y' j' hy'.1 hy'.2.choose_spec.1
    have hc2 := h4hb_c_ne hC2.1.1 hC2.1.2.1.1 hSW.1
    refine ⟨by rw [mul_assoc, hUS1'.1, hCoc1.1, ← mul_assoc, hCoc2.1], ?_⟩
    calc (h23.unit j' k w' * h12'.unit i' j' y')⁻¹ * C1.a i i' y +
          ((h23.unit j' k w')⁻¹ * h12'.shift i' j' y' + h23.shift j' k w')
        = (h23.unit j' k w')⁻¹ * ((h12'.unit i' j' y')⁻¹ * C1.a i i' y + h12'.shift i' j' y') +
          h23.shift j' k w' := by field_simp [hu23', hu12']; ring
      _ = (h23.unit j' k w')⁻¹ * h12.shift i j' y + h23.shift j' k w' := by rw [hUS1'.2]
      _ = (h23.unit j' k w')⁻¹ * ((C2.c j j' w)⁻¹ * h12.shift i j y + C2.a j j' w) +
          h23.shift j' k w' := by rw [hCoc1.2]
      _ = (h23.unit j' k w' * C2.c j j' w)⁻¹ * h12.shift i j y +
          ((h23.unit j' k w')⁻¹ * C2.a j j' w + h23.shift j' k w') := by field_simp [hu23', hc2]; ring
      _ = (h23.unit j k w)⁻¹ * h12.shift i j y + h23.shift j k w := by rw [hCoc2.1, hCoc2.2]

private lemma h4hb_affGerm_cancel_refinement {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1' : IndependentOperatorTuple α} {O2' : IndependentOperatorTuple β}
    {ref1 : α → ι} {ref2 : β → κ}
    {h_from1 : CalibratedAffineHom α ι} {h_to2 : CalibratedAffineHom κ β}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h1 h2 : CalibratedAffineHom ι κ} {s1 s2 : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1' : IsIndependentOperatorObjectV2 Lam O1') (hO2' : IsIndependentOperatorObjectV2 Lam O2')
    (hRef1 : IsOpFiniteRefinementV2 O1 O1' ref1)
    (hFromB : h_from1.base = id) (hFromV : h_from1.Vsrc = O1'.UY)
    (hFromF : h_from1.f = fun p => (ref1 p.1, p.2))
    (hFromC : IsCalibratedAffineComparison (opToCalibratedAffine O1') (opToCalibratedAffine O1) h_from1)
    (hToB : h_to2.base = id) (_hToV : h_to2.Vtgt = O2'.UY)
    (_hToI : h_to2.fInv = fun p => (ref2 p.1, p.2))
    (hToC : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2') h_to2)
    (hToCov : ∀ a b z j, AtlasInChart O2.OY (O2.Q (h1.base 0) a b z) j →
      atlasCoord O2.phiY (O2.Q (h1.base 0) a b z) j ∈ h_to2.Vsrc j)
    (hp1 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h1 s1)
    (hp2 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h2 s2)
    (hEq : CalibratedAffineComparisonGermEq (opToCalibratedAffine O1') (opToCalibratedAffine O2')
      (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1 h1) h_to2)
      (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1 h2) h_to2)) :
    CalibratedAffineComparisonGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) h1 h2 := by
  let C1 := opToCalibratedAffine O1; let C2 := opToCalibratedAffine O2
  let C1' := opToCalibratedAffine O1'; let C2' := opToCalibratedAffine O2'
  have hC1 := h4hb_cal hO1; have hC2 := h4hb_cal hO2; have hC1' := h4hb_cal hO1'; have hC2' := h4hb_cal hO2'
  let f1 := h4CompAffHom C1 h_from1 h1; let f2 := h4CompAffHom C1 h_from1 h2
  let g1 := h4CompAffHom C2 f1 h_to2; let g2 := h4CompAffHom C2 f2 h_to2
  rcases hEq with ⟨hBase', W', hW', hIn', hMap', hUS'⟩
  have hBase : h1.base =ᶠ[𝓝 (0 : MPt)] h2.base :=
    hBase'.mono fun x hx => by simpa [g1, g2, f1, f2, h4CompAffHom, hFromB, hToB] using hx
  have hBase0 : h1.base 0 = h2.base 0 := hBase.self_of_nhds
  have hM1 := hp1.2.2.2.2.2.2.1; have hM2 := hp2.2.2.2.2.2.2.1
  have hMF := hFromC.2.2.2.2.2.1; have hMT := hToC.2.2.2.2.2.1
  have hU1 : ∀ i y j, y ∈ h1.Vsrc i → AtlasInChart C2.O (h1.f (i, y)) j → h1.unit i j y ≠ 0 :=
    fun i y j a b => (hp1.2.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1
  have hU2 : ∀ i y j, y ∈ h2.Vsrc i → AtlasInChart C2.O (h2.f (i, y)) j → h2.unit i j y ≠ 0 :=
    fun i y j a b => (hp2.2.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1
  have hUF : ∀ a y i, y ∈ h_from1.Vsrc a → AtlasInChart C1.O (h_from1.f (a, y)) i → h_from1.unit a i y ≠ 0 :=
    fun a y i x1 x2 => (hFromC.2.2.2.2.2.2.2.2.2.2.1 a y i x1 x2).1
  have hUT : ∀ j w b, w ∈ h_to2.Vsrc j → AtlasInChart C2'.O (h_to2.f (j, w)) b → h_to2.unit j b w ≠ 0 :=
    fun j w b x1 x2 => (hToC.2.2.2.2.2.2.2.2.2.2.1 j w b x1 x2).1
  have hCoc1 := hp1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCoc2 := hp2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCocF := hFromC.2.2.2.2.2.2.2.2.2.2.2.1
  have hCocT := hToC.2.2.2.2.2.2.2.2.2.2.2.1
  let W : ι → Set P9Pt := fun i =>
    {y ∈ C1.U i |
      (∃ a, y ∈ C1.O i (ref1 a) ∧ C1.phi i (ref1 a) y ∈ W' a) ∧
      (∃ i1, y ∈ C1.O i i1 ∧ C1.phi i i1 y ∈ h1.Vsrc i1 ∧
        ∃ j1, AtlasInChart C2.O (h1.f (i1, C1.phi i i1 y)) j1 ∧
          atlasCoord C2.phi (h1.f (i1, C1.phi i i1 y)) j1 ∈ h_to2.Vsrc j1) ∧
      (∃ i2, y ∈ C1.O i i2 ∧ C1.phi i i2 y ∈ h2.Vsrc i2 ∧
        ∃ j2, AtlasInChart C2.O (h2.f (i2, C1.phi i i2 y)) j2 ∧
          atlasCoord C2.phi (h2.f (i2, C1.phi i i2 y)) j2 ∈ h_to2.Vsrc j2)}
  have hW : IsAtlasNbhd C1.U C1.O C1.phi W {p | ∃ a b z, p = C1.Q 0 a b z} := by
    refine ⟨fun i => ⟨isOpen_iff_mem_nhds.mpr fun y ⟨hyU, ⟨a, hOa, hWa⟩, ⟨i1, hO1y, hy1, j1, hj1, hw1⟩,
        ⟨i2, hO2y, hy2, j2, hj2, hw2⟩⟩ => ?_, fun _ hy => hy.1⟩, fun p ⟨ab1, ab2, z, hp⟩ => ?_⟩
    · have hOa' : IsOpen {u ∈ C1.U i | u ∈ C1.O i (ref1 a) ∧ C1.phi i (ref1 a) u ∈ W' a} :=
        (hC1.1.1.1 i).inter ((hC1.1.1.2.2.2.1 i (ref1 a)).continuousOn.isOpen_inter_preimage
          (hC1.1.1.2.1 i (ref1 a)).1 (hW'.1 a).1)
      have hA1 := h4hb_open_atlasIn hC2.1.1 (fun k => (hp1.2.2.2.2.1.1 k).1) hM1 i1 j1
      have hG1 : IsOpen {v ∈ h1.Vsrc i1 | AtlasInChart C2.O (h1.f (i1, v)) j1 ∧
          atlasCoord C2.phi (h1.f (i1, v)) j1 ∈ h_to2.Vsrc j1} := by
        have hI := hA1.2.isOpen_inter_preimage hA1.1 (hToC.2.2.2.1.1 j1).1
        convert hI using 1; ext v
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
      have hO1' : IsOpen {u ∈ C1.O i i1 | C1.phi i i1 u ∈ h1.Vsrc i1 ∧
          AtlasInChart C2.O (h1.f (i1, C1.phi i i1 u)) j1 ∧
          atlasCoord C2.phi (h1.f (i1, C1.phi i i1 u)) j1 ∈ h_to2.Vsrc j1} := by
        have hI := (hC1.1.1.2.2.2.1 i i1).continuousOn.isOpen_inter_preimage (hC1.1.1.2.1 i i1).1 hG1
        convert hI using 1; ext u
        exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
      have hA2 := h4hb_open_atlasIn hC2.1.1 (fun k => (hp2.2.2.2.2.1.1 k).1) hM2 i2 j2
      have hG2 : IsOpen {v ∈ h2.Vsrc i2 | AtlasInChart C2.O (h2.f (i2, v)) j2 ∧
          atlasCoord C2.phi (h2.f (i2, v)) j2 ∈ h_to2.Vsrc j2} := by
        have hI := hA2.2.isOpen_inter_preimage hA2.1 (hToC.2.2.2.1.1 j2).1
        convert hI using 1; ext v
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
      have hO2' : IsOpen {u ∈ C1.O i i2 | C1.phi i i2 u ∈ h2.Vsrc i2 ∧
          AtlasInChart C2.O (h2.f (i2, C1.phi i i2 u)) j2 ∧
          atlasCoord C2.phi (h2.f (i2, C1.phi i i2 u)) j2 ∈ h_to2.Vsrc j2} := by
        have hI := (hC1.1.1.2.2.2.1 i i2).continuousOn.isOpen_inter_preimage (hC1.1.1.2.1 i i2).1 hG2
        convert hI using 1; ext u
        exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
      exact Filter.mem_of_superset
        (((hOa'.inter hO1').inter hO2').mem_nhds ⟨⟨⟨hyU, hOa, hWa⟩, ⟨hO1y, hy1, hj1, hw1⟩⟩, ⟨hO2y, hy2, hj2, hw2⟩⟩)
        fun _ ⟨⟨⟨hU, h1⟩, h2⟩, h3⟩ => ⟨hU, ⟨a, h1⟩, ⟨i1, h2.1, h2.2.1, j1, h2.2.2⟩, ⟨i2, h3.1, h3.2.1, j2, h3.2.2⟩⟩
    · subst hp
      rcases hW'.2 (C1'.Q 0 ab1 ab2 z) ⟨ab1, ab2, z, rfl⟩ with ⟨⟨a, ya⟩, hSa, hyaW⟩
      have hRefS := (hRef1.2.2.2.2.1.self_of_nhds ab1 ab2 z).2 a hSa.1
      have hSa_c : atlasCoord O1'.phiY (O1'.Q 0 ab1 ab2 z) a = ya := hSa.2
      rw [hSa_c] at hRefS
      have hyaU : ya ∈ C1.U (ref1 a) := (hRef1.1 a).2.1 ((hW'.1 a).2 hyaW)
      rcases hp1.2.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨r1, r2, hS1⟩
      rcases (hS1 ab1 ab2 z).1 with ⟨⟨i1, y1⟩, hS1p, hy1V, hf1⟩
      rcases hM1.2 (i1, y1) hy1V with ⟨j1, hj1Ev, _⟩
      have hj1Q := h4hb_same_trans hC2.1.1 (h4hb_same_symm hC2.1.1 hf1) (h4hb_in_same_coord hj1Ev.self_of_nhds)
      rcases hp2.2.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨s1, s2, hS2⟩
      rcases (hS2 ab1 ab2 z).1 with ⟨⟨i2, y2⟩, hS2p, hy2V, hf2⟩
      rcases hM2.2 (i2, y2) hy2V with ⟨j2, hj2Ev, _⟩
      have hj2Q := h4hb_same_trans hC2.1.1 (h4hb_same_symm hC2.1.1 hf2) (h4hb_in_same_coord hj2Ev.self_of_nhds)
      have hj1Qc : atlasCoord C2.phi (C2.Q (h1.base 0) _ _ _) j1 = atlasCoord C2.phi (h1.f (i1, y1)) j1 := hj1Q.2
      have hj2Qc : atlasCoord C2.phi (C2.Q (h2.base 0) _ _ _) j2 = atlasCoord C2.phi (h2.f (i2, y2)) j2 := hj2Q.2
      have hS_a1 := h4hb_same_trans hC1.1.1 hRefS.1 hS1p
      have hS_a2 := h4hb_same_trans hC1.1.1 hRefS.1 hS2p
      refine ⟨(ref1 a, ya), h4hb_same_symm hC1.1.1 hRefS.1, hyaU,
        ⟨a, (h4hb_same_refl hC1.1.1 hyaU).1, by rw [(h4hb_same_refl hC1.1.1 hyaU).2]; exact hyaW⟩,
        ⟨i1, hS_a1.1, by rw [hS_a1.2]; exact hy1V, j1, by rw [hS_a1.2]; exact hj1Ev.self_of_nhds,
          by rw [hS_a1.2, ← hj1Qc]; exact hToCov _ _ _ j1 hj1Q.1⟩,
        ⟨i2, hS_a2.1, by rw [hS_a2.2]; exact hy2V, j2, by rw [hS_a2.2]; exact hj2Ev.self_of_nhds,
          by rw [hS_a2.2, ← hj2Qc, ← hBase0]; rw [← hBase0] at hj2Q; exact hToCov _ _ _ j2 hj2Q.1⟩⟩
  have hSameF : ∀ p, AtlasIn C1.O C1.phi W p →
      ∃ (a : α) (ya : P9Pt) (i1 i2 : ι) (y1 y2 : P9Pt) (j1 j2 : κ),
        AtlasSame C1.O C1.phi p (ref1 a, ya) ∧ ya ∈ W' a ∧
        AtlasSame C1.O C1.phi p (i1, y1) ∧ y1 ∈ h1.Vsrc i1 ∧
        AtlasInChart C2.O (h1.f (i1, y1)) j1 ∧ atlasCoord C2.phi (h1.f (i1, y1)) j1 ∈ h_to2.Vsrc j1 ∧
        AtlasSame C1.O C1.phi p (i2, y2) ∧ y2 ∈ h2.Vsrc i2 ∧
        AtlasInChart C2.O (h2.f (i2, y2)) j2 ∧ atlasCoord C2.phi (h2.f (i2, y2)) j2 ∈ h_to2.Vsrc j2 ∧
        AtlasSame C2.O C2.phi (h1.f (i1, y1)) (h2.f (i2, y2)) := by
    rintro p ⟨r, hpr, _, ⟨a, hOa, hWa⟩, ⟨i1, hO1r, hy1, j1, hj1, hw1⟩, ⟨i2, hO2r, hy2, j2, hj2, hw2⟩⟩
    set ya := C1.phi r.1 (ref1 a) r.2; set y1 := C1.phi r.1 i1 r.2; set y2 := C1.phi r.1 i2 r.2
    have hSa : AtlasSame C1.O C1.phi p (ref1 a, ya) := h4hb_same_trans hC1.1.1 hpr ⟨hOa, rfl⟩
    have hS1 : AtlasSame C1.O C1.phi p (i1, y1) := h4hb_same_trans hC1.1.1 hpr ⟨hO1r, rfl⟩
    have hS2 : AtlasSame C1.O C1.phi p (i2, y2) := h4hb_same_trans hC1.1.1 hpr ⟨hO2r, rfl⟩
    have hyaV : ya ∈ h_from1.Vsrc a := by rw [hFromV]; exact (hW'.1 a).2 hWa
    have hSa1 : AtlasSame C1.O C1.phi (h_from1.f (a, ya)) (i1, y1) := by
      rw [hFromF]; exact h4hb_same_trans hC1.1.1 (h4hb_same_symm hC1.1.1 hSa) hS1
    have hSa2 : AtlasSame C1.O C1.phi (h_from1.f (a, ya)) (i2, y2) := by
      rw [hFromF]; exact h4hb_same_trans hC1.1.1 (h4hb_same_symm hC1.1.1 hSa) hS2
    have hSa1c : atlasCoord C1.phi (h_from1.f (a, ya)) i1 = y1 := hSa1.2
    have hSa2c : atlasCoord C1.phi (h_from1.f (a, ya)) i2 = y2 := hSa2.2
    have hEf1 := h4hb_compAff_eval hC1' hC1 hC2 hM1.1 hCocF hCoc1 hU1 hyaV ((hW'.1 a).2 hWa)
      hSa1.1 (by rw [hSa1c]; exact hy1) (by rw [hSa1c]; exact hj1)
    have hEf2 := h4hb_compAff_eval hC1' hC1 hC2 hM2.1 hCocF hCoc2 hU2 hyaV ((hW'.1 a).2 hWa)
      hSa2.1 (by rw [hSa2c]; exact hy2) (by rw [hSa2c]; exact hj2)
    have hEf1s : AtlasSame C2.O C2.phi (f1.f (a, ya)) (h1.f (i1, y1)) := by
      have h := hEf1.2.1; rw [hSa1c] at h; exact h
    have hEf2s : AtlasSame C2.O C2.phi (f2.f (a, ya)) (h2.f (i2, y2)) := by
      have h := hEf2.2.1; rw [hSa2c] at h; exact h
    have hj1f := h4hb_same_trans hC2.1.1 hEf1s (h4hb_in_same_coord hj1)
    have hj2f := h4hb_same_trans hC2.1.1 hEf2s (h4hb_in_same_coord hj2)
    have hj1fc : atlasCoord C2.phi (f1.f (a, ya)) j1 = atlasCoord C2.phi (h1.f (i1, y1)) j1 := hj1f.2
    have hj2fc : atlasCoord C2.phi (f2.f (a, ya)) j2 = atlasCoord C2.phi (h2.f (i2, y2)) j2 := hj2f.2
    have hb1 := (hMT.2 (j1, atlasCoord C2.phi (h1.f (i1, y1)) j1) hw1).choose_spec.1.self_of_nhds
    have hb2 := (hMT.2 (j2, atlasCoord C2.phi (h2.f (i2, y2)) j2) hw2).choose_spec.1.self_of_nhds
    have hEg1 := h4hb_compAff_eval hC1' hC2 hC2' hMT.1
      (h4hb_compAff_cocycle hC1 hMF.1 hCocF hCoc1 hUF hU1) hCocT hUT
      hEf1.1 ((hW'.1 a).2 hWa) hj1f.1 (by rw [hj1fc]; exact hw1) (by rw [hj1fc]; exact hb1)
    have hEg2 := h4hb_compAff_eval hC1' hC2 hC2' hMT.1
      (h4hb_compAff_cocycle hC1 hMF.1 hCocF hCoc2 hUF hU2) hCocT hUT
      hEf2.1 ((hW'.1 a).2 hWa) hj2f.1 (by rw [hj2fc]; exact hw2) (by rw [hj2fc]; exact hb2)
    have hEg1s : AtlasSame C2'.O C2'.phi (g1.f (a, ya)) (h_to2.f (j1, atlasCoord C2.phi (h1.f (i1, y1)) j1)) := by
      have h := hEg1.2.1; rw [hj1fc] at h; exact h
    have hEg2s : AtlasSame C2'.O C2'.phi (g2.f (a, ya)) (h_to2.f (j2, atlasCoord C2.phi (h2.f (i2, y2)) j2)) := by
      have h := hEg2.2.1; rw [hj2fc] at h; exact h
    have hSameG : AtlasSame C2'.O C2'.phi (g1.f (a, ya)) (g2.f (a, ya)) :=
      h4hb_same_symm hC2'.1.1 <| h4hb_mapsTo_eval hC2'.1.1
        (h4hb_compAff_respects hC2 (h4hb_compAff_respects hC1 hMF.1 hM2.1) hMT.1) hEg2.1
        ((hMap' (a, ya) (g1.f (a, ya)) ⟨(a, ya), h4hb_same_refl hC1'.1.1 ((hW'.1 a).2 hWa), hWa⟩).mp
          ⟨(a, ya), h4hb_same_refl hC1'.1.1 ((hW'.1 a).2 hWa), hEg1.1,
            h4hb_same_refl hC2'.1.1 (h4hb_in_mem hC2'.1.1 (h4hb_same_trans hC2'.1.1 hEg1s
              (h4hb_in_same_coord hb1)).1).1⟩)
    have hT12 : AtlasSame C2'.O C2'.phi
        (h_to2.f (j1, atlasCoord C2.phi (h1.f (i1, y1)) j1))
        (h_to2.f (j2, atlasCoord C2.phi (h2.f (i2, y2)) j2)) :=
      h4hb_same_trans hC2'.1.1 (h4hb_same_symm hC2'.1.1 hEg1s)
        (h4hb_same_trans hC2'.1.1 hSameG hEg2s)
    have hMpT1 : AtlasMapsTo C2.O C2.phi C2'.O C2'.phi h_to2.Vsrc h_to2.f
        (h1.f (i1, y1)) (h_to2.f (j1, atlasCoord C2.phi (h1.f (i1, y1)) j1)) :=
      ⟨_, h4hb_in_same_coord hj1, hw1, h4hb_same_refl hC2'.1.1 (h4hb_in_mem hC2'.1.1 hb1).1⟩
    have hMpT2 : AtlasMapsTo C2.O C2.phi C2'.O C2'.phi h_to2.Vsrc h_to2.f
        (h2.f (i2, y2)) (h_to2.f (j1, atlasCoord C2.phi (h1.f (i1, y1)) j1)) :=
      ⟨_, h4hb_in_same_coord hj2, hw2, h4hb_same_symm hC2'.1.1 hT12⟩
    rcases hToC.2.2.2.2.2.2.2.1 _ _ hMpT1 with ⟨q1, hq1s, hq1V, hq1f⟩
    rcases hToC.2.2.2.2.2.2.2.1 _ _ hMpT2 with ⟨q2, hq2s, hq2V, hq2f⟩
    have hSame12 : AtlasSame C2.O C2.phi (h1.f (i1, y1)) (h2.f (i2, y2)) :=
      h4hb_same_trans hC2.1.1 (h4hb_same_symm hC2.1.1 hq1f)
        (h4hb_same_trans hC2.1.1 (hToC.2.2.2.2.2.2.1.1 q1 q2 hq1V hq2V
          (h4hb_same_trans hC2'.1.1 (h4hb_same_symm hC2'.1.1 hq1s) hq2s)) hq2f)
    exact ⟨a, ya, i1, i2, y1, y2, j1, j2, hSa, hWa, hS1, hy1, hj1, hw1, hS2, hy2, hj2, hw2, hSame12⟩
  refine ⟨hBase, W, hW, fun p hp => ?_, fun p q hp => ?_,
    fun i1 i2 j y1 y2 hy1 hy2 hpW hSame hj1 hj2 => ?_⟩
  · rcases hSameF p hp with ⟨_, _, i1, i2, y1, y2, _, _, _, _, hS1, hy1, _, _, hS2, hy2, _, _, _⟩
    exact ⟨⟨(i1, y1), hS1, hy1⟩, ⟨(i2, y2), hS2, hy2⟩⟩
  · rcases hSameF p hp with ⟨_, _, i1, i2, y1, y2, _, _, _, _, hS1, hy1, _, _, hS2, hy2, _, _, hS12⟩
    constructor
    · intro ⟨p0, hpp0, hp0V, hfp0⟩
      exact ⟨(i2, y2), hS2, hy2, h4hb_same_trans hC2.1.1 (h4hb_same_symm hC2.1.1 hS12)
        (h4hb_same_trans hC2.1.1 (hM1.1 (i1, y1) p0 hy1 hp0V
          (h4hb_same_trans hC1.1.1 (h4hb_same_symm hC1.1.1 hS1) hpp0)) hfp0)⟩
    · intro ⟨p0, hpp0, hp0V, hfp0⟩
      exact ⟨(i1, y1), hS1, hy1, h4hb_same_trans hC2.1.1 hS12
        (h4hb_same_trans hC2.1.1 (hM2.1 (i2, y2) p0 hy2 hp0V
          (h4hb_same_trans hC1.1.1 (h4hb_same_symm hC1.1.1 hS2) hpp0)) hfp0)⟩
  · rcases hSameF (i1, y1) hpW with
      ⟨a, ya, i1', i2', y1', y2', j1, j2, hSa, hWa, hS1', hy1', hj1', hw1', hS2', hy2', _, _, hS12'⟩
    have hyaV : ya ∈ h_from1.Vsrc a := by rw [hFromV]; exact (hW'.1 a).2 hWa
    have hSa1 : AtlasSame C1.O C1.phi (h_from1.f (a, ya)) (i1, y1) := by
      rw [hFromF]; exact h4hb_same_symm hC1.1.1 hSa
    have hSa2 : AtlasSame C1.O C1.phi (h_from1.f (a, ya)) (i2, y2) :=
      h4hb_same_trans hC1.1.1 hSa1 hSame
    have hF1eq : AtlasSame C2.O C2.phi (h1.f (i1, y1)) (h1.f (i1', y1')) := hM1.1 _ _ hy1 hy1' hS1'
    have hF2eq : AtlasSame C2.O C2.phi (h2.f (i2, y2)) (h2.f (i2', y2')) :=
      hM2.1 _ _ hy2 hy2' (h4hb_same_trans hC1.1.1 (h4hb_same_symm hC1.1.1 hSame) hS2')
    have hF12 : AtlasSame C2.O C2.phi (h1.f (i1, y1)) (h2.f (i2, y2)) :=
      h4hb_same_trans hC2.1.1 hF1eq (h4hb_same_trans hC2.1.1 hS12' (h4hb_same_symm hC2.1.1 hF2eq))
    have hj1_1 := h4hb_same_trans hC2.1.1 hF1eq (h4hb_in_same_coord hj1')
    have hj1_2 := h4hb_same_trans hC2.1.1 (h4hb_same_symm hC2.1.1 hF12) (h4hb_in_same_coord hj1_1.1)
    set w1 := atlasCoord C2.phi (h1.f (i1, y1)) j1
    have hw1 : w1 ∈ h_to2.Vsrc j1 := by rw [show w1 = atlasCoord C2.phi (h1.f (i1', y1')) j1 from hj1_1.2]; exact hw1'
    have hb := (hMT.2 (j1, w1) hw1).choose_spec.1.self_of_nhds
    set b := (hMT.2 (j1, w1) hw1).choose
    have hSa1c : atlasCoord C1.phi (h_from1.f (a, ya)) i1 = y1 := hSa1.2
    have hSa2c : atlasCoord C1.phi (h_from1.f (a, ya)) i2 = y2 := hSa2.2
    have hEf1 := h4hb_compAff_eval hC1' hC1 hC2 hM1.1 hCocF hCoc1 hU1 hyaV ((hW'.1 a).2 hWa)
      hSa1.1 (by rw [hSa1c]; exact hy1) (by rw [hSa1c]; exact hj1_1.1)
    have hEf2 := h4hb_compAff_eval hC1' hC1 hC2 hM2.1 hCocF hCoc2 hU2 hyaV ((hW'.1 a).2 hWa)
      hSa2.1 (by rw [hSa2c]; exact hy2) (by rw [hSa2c]; exact hj1_2.1)
    have hj1f1 := h4hb_same_trans hC2.1.1 hEf1.2.1 (by dsimp only; rw [hSa1c]; exact h4hb_in_same_coord hj1_1.1)
    have hj1f2 := h4hb_same_trans hC2.1.1 hEf2.2.1 (by dsimp only; rw [hSa2c]; exact h4hb_in_same_coord hj1_2.1)
    have hj1f1c : atlasCoord C2.phi (f1.f (a, ya)) j1 = w1 := hj1f1.2
    have hj1f2c : atlasCoord C2.phi (f2.f (a, ya)) j1 = atlasCoord C2.phi (h2.f (i2, y2)) j1 := hj1f2.2
    have hj1_2c : atlasCoord C2.phi (h2.f (i2, y2)) j1 = w1 := hj1_2.2
    have hEg1 := h4hb_compAff_eval hC1' hC2 hC2' hMT.1
      (h4hb_compAff_cocycle hC1 hMF.1 hCocF hCoc1 hUF hU1) hCocT hUT
      hEf1.1 ((hW'.1 a).2 hWa) hj1f1.1 (by rw [hj1f1c]; exact hw1) (by rw [hj1f1c]; exact hb)
    have hEg2 := h4hb_compAff_eval hC1' hC2 hC2' hMT.1
      (h4hb_compAff_cocycle hC1 hMF.1 hCocF hCoc2 hUF hU2) hCocT hUT
      hEf2.1 ((hW'.1 a).2 hWa) hj1f2.1 (by rw [hj1f2c, hj1_2c]; exact hw1) (by rw [hj1f2c, hj1_2c]; exact hb)
    have hEg1s_same : AtlasSame C2'.O C2'.phi (g1.f (a, ya)) (h_to2.f (j1, w1)) := by
      have h := hEg1.2.1; rw [hj1f1c] at h; exact h
    have hEg2s_same : AtlasSame C2'.O C2'.phi (g2.f (a, ya)) (h_to2.f (j1, w1)) := by
      have h := hEg2.2.1; rw [hj1f2c, hj1_2c] at h; exact h
    have hbg1 : AtlasInChart C2'.O (g1.f (a, ya)) b :=
      (h4hb_same_trans hC2'.1.1 hEg1s_same (h4hb_in_same_coord hb)).1
    have hbg2 : AtlasInChart C2'.O (g2.f (a, ya)) b :=
      (h4hb_same_trans hC2'.1.1 hEg2s_same (h4hb_in_same_coord hb)).1
    have hUSg := hUS' a a b ya ya hEg1.1 hEg2.1
      ⟨(a, ya), h4hb_same_refl hC1'.1.1 ((hW'.1 a).2 hWa), hWa⟩
      (h4hb_same_refl hC1'.1.1 ((hW'.1 a).2 hWa)) hbg1 hbg2
    rw [hC1'.1.2.1.1.2.1 a ya ((hW'.1 a).2 hWa), mul_one,
        hC1'.2.2.2.1.2.1 a ya ((hW'.1 a).2 hWa), mul_zero, zero_add] at hUSg
    have hEg1u := hEg1.2.2.1; have hEg2u := hEg2.2.2.1; have hEf1u := hEf1.2.2.1; have hEf2u := hEf2.2.2.1
    have hEg1s := hEg1.2.2.2; have hEg2s := hEg2.2.2.2; have hEf1s := hEf1.2.2.2; have hEf2s := hEf2.2.2.2
    dsimp only [f1, f2, g1, g2] at hUSg hEg1u hEg2u hEf1u hEf2u hEg1s hEg2s hEf1s hEf2s hj1f1c hj1f2c
    rw [hEg1u, hEg2u, hEf1u, hEf2u, hSa1c, hSa2c, hj1f1c, hj1f2c, hj1_2c] at hUSg
    rw [hEg1s, hEg2s, hEf1s, hEf2s, hSa1c, hSa2c, hj1f1c, hj1f2c, hj1_2c] at hUSg
    have hUT_ne := hUT j1 w1 b hw1 hb
    have hEqF_u : h2.unit i2 j1 y2 * h_from1.unit a i2 ya = h1.unit i1 j1 y1 * h_from1.unit a i1 ya :=
      mul_left_cancel₀ hUT_ne hUSg.1
    have hEqF_s : (h2.unit i2 j1 y2)⁻¹ * h_from1.shift a i2 ya + h2.shift i2 j1 y2 =
        (h1.unit i1 j1 y1)⁻¹ * h_from1.shift a i1 ya + h1.shift i1 j1 y1 :=
      mul_left_cancel₀ (inv_ne_zero hUT_ne) (by linear_combination hUSg.2)
    have hCF := hCocF a a i1 i2 ya ya hyaV hyaV (h4hb_same_refl hC1'.1.1 ((hW'.1 a).2 hWa)) hSa1.1 hSa2.1
    rw [hC1'.1.2.1.1.2.1 a ya ((hW'.1 a).2 hWa), mul_one,
        hC1'.2.2.2.1.2.1 a ya ((hW'.1 a).2 hWa), mul_zero, zero_add, hSa1c] at hCF
    have hUF1 := hUF a ya i1 hyaV hSa1.1
    have hU_j1 : h2.unit i2 j1 y2 * C1.c i1 i2 y1 = h1.unit i1 j1 y1 :=
      mul_right_cancel₀ hUF1 (by rw [mul_assoc, ← hCF.1, hEqF_u])
    have hS_j1 : (h2.unit i2 j1 y2)⁻¹ * C1.a i1 i2 y1 + h2.shift i2 j1 y2 = h1.shift i1 j1 y1 := by
      have hc1 := h4hb_c_ne hC1.1.1 hC1.1.2.1.1 hSame.1
      have h1u := hU1 i1 y1 j1 hy1 hj1_1.1; have h2u := hU2 i2 y2 j1 hy2 hj1_2.1
      have hfs : h_from1.shift a i2 ya = (C1.c i1 i2 y1)⁻¹ * h_from1.shift a i1 ya + C1.a i1 i2 y1 := hCF.2
      rw [hfs] at hEqF_s
      have hInvEq : (h2.unit i2 j1 y2)⁻¹ * (C1.c i1 i2 y1)⁻¹ = (h1.unit i1 j1 y1)⁻¹ := by
        rw [← hU_j1, mul_inv]
      linear_combination hEqF_s - h_from1.shift a i1 ya * hInvEq
    have hC1j := hCoc1 i1 i1 j1 j y1 y1 hy1 hy1 (h4hb_same_refl hC1.1.1 ((hp1.2.2.2.2.1.1 i1).2 hy1)) hj1_1.1 hj1
    have hC2j := hCoc2 i2 i2 j1 j y2 y2 hy2 hy2 (h4hb_same_refl hC1.1.1 ((hp2.2.2.2.2.1.1 i2).2 hy2)) hj1_2.1 hj2
    rw [hC1.1.2.1.1.2.1 i1 y1 ((hp1.2.2.2.2.1.1 i1).2 hy1), mul_one,
        hC1.2.2.2.1.2.1 i1 y1 ((hp1.2.2.2.2.1.1 i1).2 hy1), mul_zero, zero_add] at hC1j
    rw [hC1.1.2.1.1.2.1 i2 y2 ((hp2.2.2.2.2.1.1 i2).2 hy2), mul_one,
        hC1.2.2.2.1.2.1 i2 y2 ((hp2.2.2.2.2.1.1 i2).2 hy2), mul_zero, zero_add, hj1_2c] at hC2j
    have hcj : C2.c j1 j w1 ≠ 0 :=
      left_ne_zero_of_mul (by rw [← hC1j.1]; exact hU1 i1 y1 j hy1 hj1)
    refine ⟨by rw [hC2j.1, hC1j.1, mul_assoc, hU_j1], ?_⟩
    rw [hC2j.1, hC2j.2, hC1j.2, ← hS_j1]
    field_simp [hcj, hU2 i2 y2 j1 hy2 hj1_2.1]; ring

/-! ### 3. Rooted Germ, Refinement Restriction (`h4hb_restrict_rooted`), and Part (1a) -/

private lemma h4hb_ref_unit_eq_one_from {Lam : ℂ} {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple α}
    {ref : α → ι} {h_from : CalibratedAffineHom α ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hO' : IsIndependentOperatorObjectV2 Lam O')
    (hRef : IsOpFiniteRefinementV2 O O' ref)
    (hV : h_from.Vsrc = O'.UY) (hf : h_from.f = fun p => (ref p.1, p.2))
    (hComp : IsCalibratedAffineComparison (opToCalibratedAffine O') (opToCalibratedAffine O) h_from)
    {a : α} {y : P9Pt} (hy : y ∈ O'.UY a) :
    h_from.unit a (ref a) y = 1 := by
  have hAt := h4hb_at hO; have hAt' := h4hb_at hO'
  have hyO : y ∈ O.UY (ref a) := (hRef.1 a).2.1 hy
  have hIn : AtlasInChart O.OY (h_from.f (a, y)) (ref a) := by
    rw [hf]; exact (h4hb_same_refl hAt hyO).1
  have hCon := (hComp.2.2.2.2.2.2.2.2.2.2.1 a y (ref a) (by rwa [hV]) hIn).2 (Pi.single 0 1)
  have hEqF : (fun y' => atlasCoord O.phiY (h_from.f (a, y')) (ref a)) =ᶠ[𝓝 y] id := by
    filter_upwards [(hAt'.1 a).mem_nhds hy] with u hu
    rw [hf]; exact (hAt.2.2.1 (ref a)).2 u ((hRef.1 a).2.1 hu)
  have hCoord : atlasCoord O.phiY (h_from.f (a, y)) (ref a) = y := hEqF.self_of_nhds
  change O.alphaY (ref a) (atlasCoord O.phiY (h_from.f (a, y)) (ref a))
      (fderiv ℂ (fun y' => atlasCoord O.phiY (h_from.f (a, y')) (ref a)) y (Pi.single 0 1)) =
    h_from.unit a (ref a) y * O'.alphaY a y (Pi.single 0 1) at hCon
  rw [hEqF.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply, hCoord] at hCon
  have hD1 := hO.2.2.2.1 (ref a) y hyO (Pi.single 0 1)
  have hD2 := hO'.2.2.2.1 a y hy (Pi.single 0 1)
  rw [hD1, hD2] at hCon
  have hp1 : p81ContactForm y (Pi.single 0 1) = 1 := by simp [p81ContactForm]
  rw [hp1, mul_one] at hCon; exact hCon.symm

private lemma h4hb_ref_unit_eq_one_to {Lam : ℂ} {κ β : Type} [Fintype β]
    {O : IndependentOperatorTuple κ} {O' : IndependentOperatorTuple β}
    {ref : β → κ} {h_to : CalibratedAffineHom κ β}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hO' : IsIndependentOperatorObjectV2 Lam O')
    (hRef : IsOpFiniteRefinementV2 O O' ref)
    (hV : h_to.Vtgt = O'.UY) (hfInv : h_to.fInv = fun p => (ref p.1, p.2))
    (hComp : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O') h_to)
    {b : β} {w : P9Pt} (hw : w ∈ O'.UY b) (hwSrc : w ∈ h_to.Vsrc (ref b)) :
    AtlasSame O'.OY O'.phiY (h_to.f (ref b, w)) (b, w) ∧ h_to.unit (ref b) b w = 1 := by
  have hAt := h4hb_at hO; have hAt' := h4hb_at hO'
  have hwO : w ∈ O.UY (ref b) := (hRef.1 b).2.1 hw
  have hSame : AtlasSame O'.OY O'.phiY (h_to.f (ref b, w)) (b, w) :=
    h4hb_mapsTo_eval hAt' hComp.2.2.2.2.2.1.1 hwSrc
      (hComp.2.2.2.2.2.2.2.2.1 (ref b, w) (b, w)
        ⟨(b, w), h4hb_same_refl hAt' hw, by rwa [hV], by rw [hfInv]; exact h4hb_same_refl hAt hwO⟩)
  refine ⟨hSame, ?_⟩
  have hCon := (hComp.2.2.2.2.2.2.2.2.2.2.1 (ref b) w b hwSrc hSame.1).2 (Pi.single 0 1)
  have hEqF : (fun w' => atlasCoord O'.phiY (h_to.f (ref b, w')) b) =ᶠ[𝓝 w] id := by
    filter_upwards [((hAt'.1 b).inter (hComp.2.2.2.1.1 (ref b)).1).mem_nhds ⟨hw, hwSrc⟩] with u ⟨hu, huS⟩
    have hSu : AtlasSame O'.OY O'.phiY (h_to.f (ref b, u)) (b, u) :=
      h4hb_mapsTo_eval hAt' hComp.2.2.2.2.2.1.1 huS
        (hComp.2.2.2.2.2.2.2.2.1 (ref b, u) (b, u)
          ⟨(b, u), h4hb_same_refl hAt' hu, by rwa [hV],
            by rw [hfInv]; exact h4hb_same_refl hAt ((hRef.1 b).2.1 hu)⟩)
    exact hSu.2
  change O'.alphaY b (atlasCoord O'.phiY (h_to.f (ref b, w)) b)
      (fderiv ℂ (fun w' => atlasCoord O'.phiY (h_to.f (ref b, w')) b) w (Pi.single 0 1)) =
    h_to.unit (ref b) b w * O.alphaY (ref b) w (Pi.single 0 1) at hCon
  have hSameC : atlasCoord O'.phiY (h_to.f (ref b, w)) b = w := hSame.2
  rw [hEqF.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply, hSameC] at hCon
  have hD1 := hO.2.2.2.1 (ref b) w hwO (Pi.single 0 1)
  have hD2 := hO'.2.2.2.1 b w hw (Pi.single 0 1)
  rw [hD1, hD2] at hCon
  have hp1 : p81ContactForm w (Pi.single 0 1) = 1 := by simp [p81ContactForm]
  rw [hp1, mul_one] at hCon; exact hCon.symm

private lemma h4hb_ref_unit_to_any {Lam : ℂ} {κ β : Type} [Fintype β]
    {O : IndependentOperatorTuple κ} {O' : IndependentOperatorTuple β}
    {ref : β → κ} {h_to : CalibratedAffineHom κ β}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hO' : IsIndependentOperatorObjectV2 Lam O')
    (hRef : IsOpFiniteRefinementV2 O O' ref)
    (hV : h_to.Vtgt = O'.UY) (hfInv : h_to.fInv = fun p => (ref p.1, p.2))
    (hComp : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O') h_to)
    {b : β} {i : κ} {y : P9Pt} (hy : y ∈ O'.UY b) (hIn : AtlasInChart O.OY (ref b, y) i)
    (hyiSrc : O.phiY (ref b) i y ∈ h_to.Vsrc i) :
    let yi := O.phiY (ref b) i y
    AtlasSame O'.OY O'.phiY (h_to.f (i, yi)) (b, y) ∧ h_to.unit i b yi = O.cY i (ref b) yi := by
  intro yi
  have hAt := h4hb_at hO; have hAt' := h4hb_at hO'
  have hyO : y ∈ O.UY (ref b) := (hRef.1 b).2.1 hy
  have hS_i : AtlasSame O.OY O.phiY (ref b, y) (i, yi) := ⟨hIn, rfl⟩
  have hMp0 : AtlasMapsTo O.OY O.phiY O'.OY O'.phiY h_to.Vsrc h_to.f (ref b, y) (b, y) :=
    hComp.2.2.2.2.2.2.2.2.1 (ref b, y) (b, y)
      ⟨(b, y), h4hb_same_refl hAt' hy, by rwa [hV], by rw [hfInv]; exact h4hb_same_refl hAt hyO⟩
  have hSame : AtlasSame O'.OY O'.phiY (h_to.f (i, yi)) (b, y) :=
    h4hb_mapsTo_eval hAt' hComp.2.2.2.2.2.1.1 hyiSrc
      (h4hb_mapsTo_congr hAt hAt' hS_i (h4hb_same_refl hAt' hy) hMp0)
  refine ⟨hSame, ?_⟩
  have hyi_in : yi ∈ O.OY i (ref b) := (h4hb_same_symm hAt hS_i).1
  have hyi_phi : O.phiY i (ref b) yi = y := (h4hb_same_symm hAt hS_i).2
  have hOp := (h4hb_open_atlasIn hAt' (fun j => (hComp.2.2.2.1.1 j).1) hComp.2.2.2.2.2.1 i b).1
  have hEqF : (fun u => atlasCoord O'.phiY (h_to.f (i, u)) b) =ᶠ[𝓝 yi] O.phiY i (ref b) := by
    filter_upwards [hOp.mem_nhds ⟨hyiSrc, hSame.1⟩, (hAt.2.1 i (ref b)).1.mem_nhds hyi_in] with u ⟨huS, hub⟩ huO
    set v := atlasCoord O'.phiY (h_to.f (i, u)) b
    have hvU : v ∈ O'.UY b := (h4hb_in_mem hAt' hub).2
    have hMpI := hComp.2.2.2.2.2.2.2.1 (i, u) (b, v)
      ⟨(i, u), h4hb_same_refl hAt ((hComp.2.2.2.1.1 i).2 huS), huS, h4hb_in_same_coord hub⟩
    have hSI := h4hb_mapsTo_eval hAt hComp.2.2.2.2.2.2.1.1 (show v ∈ h_to.Vtgt b by rwa [hV]) hMpI
    rw [hfInv] at hSI
    exact (h4hb_same_symm hAt hSI).2.symm
  have hCon := (hComp.2.2.2.2.2.2.2.2.2.2.1 i yi b hyiSrc hSame.1).2 (Pi.single 0 1)
  change O'.alphaY b (atlasCoord O'.phiY (h_to.f (i, yi)) b)
      (fderiv ℂ (fun u => atlasCoord O'.phiY (h_to.f (i, u)) b) yi (Pi.single 0 1)) =
    h_to.unit i b yi * O.alphaY i yi (Pi.single 0 1) at hCon
  have hSameC : atlasCoord O'.phiY (h_to.f (i, yi)) b = y := hSame.2
  rw [hEqF.fderiv_eq, hSameC] at hCon
  have hCt := (h4hb_cal hO).1.2.1.2.2.2.2 i (ref b) yi hyi_in (Pi.single 0 1)
  change O.alphaY (ref b) (O.phiY i (ref b) yi) (fderiv ℂ (O.phiY i (ref b)) yi (Pi.single 0 1)) =
    O.cY i (ref b) yi * O.alphaY i yi (Pi.single 0 1) at hCt
  rw [hyi_phi] at hCt
  have hD1 := hO.2.2.2.1 (ref b) y hyO (fderiv ℂ (O.phiY i (ref b)) yi (Pi.single 0 1))
  have hD2 := hO'.2.2.2.1 b y hy (fderiv ℂ (O.phiY i (ref b)) yi (Pi.single 0 1))
  rw [hD2, ← hD1, hCt] at hCon
  have hD0 := hO.2.2.2.1 i yi ((hAt.2.1 i (ref b)).2 hyi_in) (Pi.single 0 1)
  have hp1 : p81ContactForm yi (Pi.single 0 1) = 1 := by simp [p81ContactForm]
  rw [hD0, hp1, mul_one, mul_one] at hCon; exact hCon.symm

private lemma h4hb_ref_shift_zero_at_sky {Lam : ℂ} {κ β : Type} [Fintype β]
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {O : IndependentOperatorTuple κ} {O' : IndependentOperatorTuple β}
    {ref : β → κ} {h_to : CalibratedAffineHom κ β} {x0 : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hO' : IsIndependentOperatorObjectV2 Lam O')
    (hRef : IsOpFiniteRefinementV2 O O' ref)
    (hSky : h4HasLocalSkyModuleDataV1 O x0) (hSky' : h4HasLocalSkyModuleDataV1 O' x0)
    (hNear : h4IsOpRefinementNear O O' ref x0)
    (hToV : h_to.Vtgt = O'.UY) (hToI : h_to.fInv = fun p => (ref p.1, p.2))
    (hToC : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O') h_to) :
    ∃ Φ : β → P9Pt → ℂ,
      (∀ b y i, y ∈ O'.UY b → AtlasInChart O.OY (ref b, y) i → O.phiY (ref b) i y ∈ h_to.Vsrc i →
        Φ b y = h_to.shift i b (O.phiY (ref b) i y) - O.u1Shift i (ref b) (O.phiY (ref b) i y)) ∧
      (∀ b, DifferentiableOn ℂ (Φ b) (O'.UY b)) ∧
      ∀ᶠ u in 𝓝 x0, ∀ (a b : Bool) (z : ℂ × ℂ) (k : β),
        AtlasInChart O'.OY (O'.Q u a b z) k →
        Φ k (atlasCoord O'.phiY (O'.Q u a b z) k) = 0 := by
  have hAt := h4hb_at hO; have hAt' := h4hb_at hO'
  have hC := h4hb_cal hO; have hC' := h4hb_cal hO'
  have hTor := hC.2.2.2.1; have hTor' := hC'.2.2.2.1
  have hExI : ∀ b y, y ∈ O'.UY b → ∃ i : κ, AtlasInChart O.OY (ref b, y) i ∧ O.phiY (ref b) i y ∈ h_to.Vsrc i := by
    intro b y hy
    have hMp : AtlasMapsTo O.OY O.phiY O'.OY O'.phiY h_to.Vsrc h_to.f (ref b, y) (b, y) :=
      hToC.2.2.2.2.2.2.2.2.1 (ref b, y) (b, y)
        ⟨(b, y), h4hb_same_refl hAt' hy, by rwa [hToV], by rw [hToI]; exact h4hb_same_refl hAt ((hRef.1 b).2.1 hy)⟩
    rcases hMp with ⟨⟨i, yi⟩, hSi, hyiV, _⟩
    exact ⟨i, hSi.1, by rwa [hSi.2]⟩
  let Φ : β → P9Pt → ℂ := fun b y =>
    if h : y ∈ O'.UY b then
      let i := (hExI b y h).choose
      h_to.shift i b (O.phiY (ref b) i y) - O.u1Shift i (ref b) (O.phiY (ref b) i y)
    else 0
  have hIndep : ∀ b y i1 i2, y ∈ O'.UY b →
      AtlasInChart O.OY (ref b, y) i1 → O.phiY (ref b) i1 y ∈ h_to.Vsrc i1 →
      AtlasInChart O.OY (ref b, y) i2 → O.phiY (ref b) i2 y ∈ h_to.Vsrc i2 →
      h_to.shift i1 b (O.phiY (ref b) i1 y) - O.u1Shift i1 (ref b) (O.phiY (ref b) i1 y) =
      h_to.shift i2 b (O.phiY (ref b) i2 y) - O.u1Shift i2 (ref b) (O.phiY (ref b) i2 y) := by
    intro b y i1 i2 hy h1 hV1 h2 hV2
    set y1 := O.phiY (ref b) i1 y; set y2 := O.phiY (ref b) i2 y
    have hU1 := h4hb_ref_unit_to_any hO hO' hRef hToV hToI hToC hy h1 hV1
    have hU2 := h4hb_ref_unit_to_any hO hO' hRef hToV hToI hToC hy h2 hV2
    have hS12 : AtlasSame O.OY O.phiY (i1, y1) (i2, y2) :=
      h4hb_same_trans hAt (h4hb_same_symm hAt ⟨h1, rfl⟩) ⟨h2, rfl⟩
    have hCoc := (hToC.2.2.2.2.2.2.2.2.2.2.2.1 i1 i2 b b y1 y2 hV1 hV2 hS12 hU1.1.1 hU2.1.1).2
    have hU1c : atlasCoord (opToCalibratedAffine O').phi (h_to.f (i1, y1)) b = y := hU1.1.2
    rw [hU1c, hU2.2, hC'.1.2.1.1.2.1 b y hy, inv_one, one_mul, hTor'.2.1 b y hy, add_zero] at hCoc
    have hS2 : AtlasSame O.OY O.phiY (ref b, y) (i2, y2) := ⟨h2, rfl⟩
    have hS12c : (opToCalibratedAffine O).phi i1 i2 y1 = y2 := hS12.2
    have hT := hTor.2.2 i1 i2 (ref b) y1 hS12.1 (by rw [hS12c]; exact (h4hb_same_symm hAt hS2).1)
    rw [hS12c] at hT
    dsimp only [opToCalibratedAffine, y1, y2] at hCoc hT ⊢
    linear_combination -hT - hCoc
  have hPhiEq : ∀ b y i, y ∈ O'.UY b → AtlasInChart O.OY (ref b, y) i → O.phiY (ref b) i y ∈ h_to.Vsrc i →
      Φ b y = h_to.shift i b (O.phiY (ref b) i y) - O.u1Shift i (ref b) (O.phiY (ref b) i y) := by
    intro b y i hy hIn hVi
    simp only [Φ, dite_eq_left hy]
    exact hIndep b y (hExI b y hy).choose i hy (hExI b y hy).choose_spec.1 (hExI b y hy).choose_spec.2 hIn hVi
  have hPhiDiff : ∀ b, DifferentiableOn ℂ (Φ b) (O'.UY b) := fun b y hy => by
    rcases hExI b y hy with ⟨i, hIn, hVi⟩
    have hDphi : DifferentiableAt ℂ (O.phiY (ref b) i) y :=
      (hAt.2.2.2.1 (ref b) i y hIn).differentiableAt ((hAt.2.1 (ref b) i).1.mem_nhds hIn)
    have hU := h4hb_ref_unit_to_any hO hO' hRef hToV hToI hToC hy hIn hVi
    have hOpS := (h4hb_open_atlasIn hAt' (fun j => (hToC.2.2.2.1.1 j).1) hToC.2.2.2.2.2.1 i b).1
    have hDs : DifferentiableAt ℂ (h_to.shift i b) (O.phiY (ref b) i y) :=
      ((hToC.2.2.2.2.2.2.2.2.2.1 i b).2 _ ⟨hVi, hU.1.1⟩).differentiableAt (hOpS.mem_nhds ⟨hVi, hU.1.1⟩)
    have hSi : AtlasSame O.OY O.phiY (ref b, y) (i, O.phiY (ref b) i y) := ⟨hIn, rfl⟩
    have hDa : DifferentiableAt ℂ (O.u1Shift i (ref b)) (O.phiY (ref b) i y) :=
      (hTor.1 i (ref b) _ (h4hb_same_symm hAt hSi).1).differentiableAt
        ((hAt.2.1 i (ref b)).1.mem_nhds (h4hb_same_symm hAt hSi).1)
    have hEq : Φ b =ᶠ[𝓝 y] fun u => h_to.shift i b (O.phiY (ref b) i u) - O.u1Shift i (ref b) (O.phiY (ref b) i u) := by
      filter_upwards [(hAt'.1 b).mem_nhds hy, (hAt.2.1 (ref b) i).1.mem_nhds hIn,
        hDphi.continuousAt.preimage_mem_nhds ((hToC.2.2.2.1.1 i).1.mem_nhds hVi)] with u huU huO huV
      exact hPhiEq b u i huU huO huV
    exact (((hDs.comp y hDphi).sub (hDa.comp y hDphi)).congr_of_eventuallyEq hEq).differentiableWithinAt
  have hPhiTrans : ∀ b1 b2 y1, y1 ∈ O'.OY b1 b2 →
      Φ b2 (O'.phiY b1 b2 y1) = (O'.cY b1 b2 y1)⁻¹ * Φ b1 y1 := by
    intro b1 b2 y1 hy1
    set y2 := O'.phiY b1 b2 y1
    have hy1U : y1 ∈ O'.UY b1 := (hAt'.2.1 b1 b2).2 hy1
    have hy2U : y2 ∈ O'.UY b2 := (hAt'.2.1 b2 b1).2 (hAt'.2.2.2.2.1 b1 b2 hy1)
    rcases hExI b1 y1 hy1U with ⟨i1, hIn1, hV1⟩
    rcases hExI b2 y2 hy2U with ⟨i2, hIn2, hV2⟩
    rw [hPhiEq b1 y1 i1 hy1U hIn1 hV1, hPhiEq b2 y2 i2 hy2U hIn2 hV2]
    set z1 := O.phiY (ref b1) i1 y1; set z2 := O.phiY (ref b2) i2 y2
    have hU1 := h4hb_ref_unit_to_any hO hO' hRef hToV hToI hToC hy1U hIn1 hV1
    have hU2 := h4hb_ref_unit_to_any hO hO' hRef hToV hToI hToC hy2U hIn2 hV2
    have hRy := hRef.2.2.2.2.2.2.1 b1 b2 y1 hy1
    have hSi1 : AtlasSame O.OY O.phiY (ref b1, y1) (i1, z1) := ⟨hIn1, rfl⟩
    have hSi2 : AtlasSame O.OY O.phiY (ref b2, y2) (i2, z2) := ⟨hIn2, rfl⟩
    have hS12 : AtlasSame O.OY O.phiY (i1, z1) (i2, z2) :=
      h4hb_same_trans hAt (h4hb_same_symm hAt hSi1)
        (h4hb_same_trans hAt ⟨(hRef.2.1 b1 b2).1 hy1, hRy.1.symm⟩ hSi2)
    have hCoc := (hToC.2.2.2.2.2.2.2.2.2.2.2.1 i1 i2 b1 b2 z1 z2 hV1 hV2 hS12 hU1.1.1 hU2.1.1).2
    have hU1c : atlasCoord (opToCalibratedAffine O').phi (h_to.f (i1, z1)) b1 = y1 := hU1.1.2
    rw [hU1c] at hCoc; dsimp only [opToCalibratedAffine] at hCoc
    rw [hU2.2, hRy.2.1, hRy.2.2] at hCoc
    have hS12c : (opToCalibratedAffine O).phi i1 i2 z1 = z2 := hS12.2
    have hSi1c : (opToCalibratedAffine O).phi i1 (ref b1) z1 = y1 := (h4hb_same_symm hAt hSi1).2
    have hT1 := hTor.2.2 i1 i2 (ref b2) z1 hS12.1 (by rw [hS12c]; exact (h4hb_same_symm hAt hSi2).1)
    rw [hS12c] at hT1
    have hT2 := hTor.2.2 i1 (ref b1) (ref b2) z1 (h4hb_same_symm hAt hSi1).1
      (by rw [hSi1c]; exact (hRef.2.1 b1 b2).1 hy1)
    rw [hSi1c] at hT2
    dsimp only [opToCalibratedAffine, z1, z2] at hCoc hT1 hT2 ⊢
    rw [hRy.2.1]; linear_combination hCoc + hT1 - hT2
  refine ⟨Φ, hPhiEq, hPhiDiff, ?_⟩
  rcases hSky with ⟨W, hWn, _, _, hSkyW⟩
  rcases hSky' with ⟨W', hW'n, _, hQ'hol, hSky'W⟩
  filter_upwards [hWn, hW'n, hNear] with u huW huW' hNu
  rcases (hSkyW u huW).1.2.2.2.1 with ⟨σ, hσSec, hσNz⟩
  have hSky'u := (hSky'W u huW').1
  let F : Bool → Bool → ℂ × ℂ → ℂ := fun a b z =>
    let k := (hNu.1 a b z).1.choose
    Φ k (atlasCoord O'.phiY (O'.Q u a b z) k) * σ a b z (ref k)
  have hF_eval : ∀ a b z k, AtlasInChart O'.OY (O'.Q u a b z) k →
      F a b z = Φ k (atlasCoord O'.phiY (O'.Q u a b z) k) * σ a b z (ref k) := by
    intro a b z k hk
    set k0 := (hNu.1 a b z).1.choose
    have hk0 : AtlasInChart O'.OY (O'.Q u a b z) k0 := (hNu.1 a b z).1.choose_spec.1
    have hS0k := h4hb_same_trans hAt' (h4hb_same_symm hAt' (h4hb_in_same_coord hk0)) (h4hb_in_same_coord hk)
    have hTrans := hPhiTrans k0 k _ hS0k.1
    rw [hS0k.2, (hRef.2.2.2.2.2.2.1 k0 k _ hS0k.1).2.1] at hTrans
    dsimp only at hTrans
    have hIn0 : AtlasInChart O.OY (O.Q u a b z) (ref k0) := (h4hb_same_symm hAt ((hNu.1 a b z).2 k0 hk0).1).1
    have hInk : AtlasInChart O.OY (O.Q u a b z) (ref k) := (h4hb_same_symm hAt ((hNu.1 a b z).2 k hk).1).1
    have hEq0 : atlasCoord O.phiY (O.Q u a b z) (ref k0) = atlasCoord O'.phiY (O'.Q u a b z) k0 :=
      (h4hb_same_symm hAt ((hNu.1 a b z).2 k0 hk0).1).2
    have hSig := hσSec.2.1 a b z (ref k0) (ref k) hIn0 hInk
    rw [hEq0] at hSig
    have hcne : O.cY (ref k0) (ref k) (atlasCoord O'.phiY (O'.Q u a b z) k0) ≠ 0 :=
      h4hb_c_ne hAt (h4hb_lb hO) ((hRef.2.1 k0 k).1 hS0k.1)
    change Φ k0 (atlasCoord O'.phiY (O'.Q u a b z) k0) * σ a b z (ref k0) =
      Φ k (atlasCoord O'.phiY (O'.Q u a b z) k) * σ a b z (ref k)
    rw [hTrans, hSig]; field_simp [hcne]
  have hF_diff : ∀ a b, Differentiable ℂ (F a b) := fun a b z => by
    rcases (hNu.1 a b z).1 with ⟨k, hk, hSk⟩
    rcases hQ'hol a b (u, z) ⟨huW', Set.mem_univ _⟩ with ⟨k1, hk1Ev, hk1D⟩
    have hSk1 := h4hb_same_trans hAt' (h4hb_same_symm hAt' (h4hb_in_same_coord hk1Ev.self_of_nhds)) (h4hb_in_same_coord hk)
    have hDq1 : DifferentiableAt ℂ (fun w => atlasCoord O'.phiY (O'.Q u a b w) k1) z :=
      hk1D.comp z ((differentiableAt_const u).prodMk differentiableAt_id)
    have hDq : DifferentiableAt ℂ (fun w => atlasCoord O'.phiY (O'.Q u a b w) k) z := by
      have hDp : DifferentiableAt ℂ (O'.phiY k1 k) (atlasCoord O'.phiY (O'.Q u a b z) k1) :=
        (hAt'.2.2.2.1 k1 k _ hSk1.1).differentiableAt ((hAt'.2.1 k1 k).1.mem_nhds hSk1.1)
      refine (hDp.comp z hDq1).congr_of_eventuallyEq ?_
      filter_upwards [((continuousAt_const.prodMk continuousAt_id).eventually hk1Ev),
        hDq1.continuousAt.preimage_mem_nhds ((hAt'.2.1 k1 k).1.mem_nhds hSk1.1)] with w hw1 hw2
      have hS : AtlasSame O'.OY O'.phiY (O'.Q u a b w)
          (k, O'.phiY k1 k (atlasCoord O'.phiY (O'.Q u a b w) k1)) :=
        h4hb_same_trans hAt' (h4hb_in_same_coord hw1)
          ⟨(hw2 : atlasCoord O'.phiY (O'.Q u a b w) k1 ∈ O'.OY k1 k), rfl⟩
      exact hS.2
    have hDphi : DifferentiableAt ℂ (Φ k) (atlasCoord O'.phiY (O'.Q u a b z) k) :=
      (hPhiDiff k _ (h4hb_in_mem hAt' hk).2).differentiableAt ((hAt'.1 k).mem_nhds (h4hb_in_mem hAt' hk).2)
    have hInOk : AtlasInChart O.OY (O.Q u a b z) (ref k) := (h4hb_same_symm hAt hSk).1
    have hMemOk : {w : ℂ × ℂ | AtlasInChart O.OY (O.Q u a b w) (ref k)} ∈ 𝓝 z := by
      filter_upwards [((continuousAt_const.prodMk continuousAt_id).eventually hk1Ev),
        hDq1.continuousAt.preimage_mem_nhds ((hAt'.2.1 k1 k).1.mem_nhds hSk1.1)] with w hw1 hw2
      have hS : AtlasSame O'.OY O'.phiY (O'.Q u a b w)
          (k, O'.phiY k1 k (atlasCoord O'.phiY (O'.Q u a b w) k1)) :=
        h4hb_same_trans hAt' (h4hb_in_same_coord hw1)
          ⟨(hw2 : atlasCoord O'.phiY (O'.Q u a b w) k1 ∈ O'.OY k1 k), rfl⟩
      exact (h4hb_same_symm hAt ((hNu.1 a b w).2 k hS.1).1).1
    have hDsig : DifferentiableAt ℂ (fun w => σ a b w (ref k)) z :=
      (hσSec.1 a b (ref k) z hInOk).differentiableAt hMemOk
    refine ((hDphi.comp z hDq).mul hDsig).congr_of_eventuallyEq ?_
    filter_upwards [((continuousAt_const.prodMk continuousAt_id).eventually hk1Ev),
      hDq1.continuousAt.preimage_mem_nhds ((hAt'.2.1 k1 k).1.mem_nhds hSk1.1)] with w hw1 hw2
    have hS : AtlasSame O'.OY O'.phiY (O'.Q u a b w)
        (k, O'.phiY k1 k (atlasCoord O'.phiY (O'.Q u a b w) k1)) :=
      h4hb_same_trans hAt' (h4hb_in_same_coord hw1)
        ⟨(hw2 : atlasCoord O'.phiY (O'.Q u a b w) k1 ∈ O'.OY k1 k), rfl⟩
    exact hF_eval a b w k hS.1
  have hF_trans : ∀ b (z : ℂ × ℂ), z.1 ≠ 0 → F false b z = z.1⁻¹ * F true b (z.1⁻¹, z.2) := by
    intro b z hz
    rcases (hNu.1 false b z).1 with ⟨k, hk, hSk⟩
    have hSt : AtlasSame O'.OY O'.phiY (O'.Q u false b z) (O'.Q u true b (z.1⁻¹, z.2)) :=
      hSky'u.1 false b z true b (z.1⁻¹, z.2) ⟨Or.inr ⟨by decide, hz, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    have hkt := h4hb_same_trans hAt' (h4hb_same_symm hAt' hSt) (h4hb_in_same_coord hk)
    have hktc : atlasCoord O'.phiY (O'.Q u true b (z.1⁻¹, z.2)) k = atlasCoord O'.phiY (O'.Q u false b z) k := hkt.2
    rw [hF_eval false b z k hk, hF_eval true b (z.1⁻¹, z.2) k hkt.1, hktc]
    have hS1 := (h4hb_same_symm hAt hSk).1
    have hS2 := (h4hb_same_symm hAt ((hNu.1 true b (z.1⁻¹, z.2)).2 k hkt.1).1).1
    rw [hσSec.2.2.1 b z (ref k) hz hS1 hS2]; simp; ring
  have hF_zero : ∀ a b z, F a b z = 0 := by
    intro a b z
    have hZeroF : ∀ w : ℂ, F false b (w, z.2) = 0 := fun w => by
      have hSq := hC2a.1.2.2 (fun t => (F false b (t, z.2)) ^ 2) (fun t => -(F true b (t, z.2)) ^ 2)
        (((hF_diff false b).comp (differentiable_id.prodMk (differentiable_const z.2))).pow 2)
        ((((hF_diff true b).comp (differentiable_id.prodMk (differentiable_const z.2))).pow 2).neg)
        (fun t ht => by rw [hF_trans b (t, z.2) ht]; field_simp [ht]) w
      exact mul_self_eq_zero.mp (by rw [← sq]; exact hSq)
    cases a
    · exact hZeroF z.1
    · have hSq := hC2a.1.2.2 (fun t => (F true b (t, z.2)) ^ 2) (fun t => -(F false b (t, z.2)) ^ 2)
        (((hF_diff true b).comp (differentiable_id.prodMk (differentiable_const z.2))).pow 2)
        ((((hF_diff false b).comp (differentiable_id.prodMk (differentiable_const z.2))).pow 2).neg)
        (fun t ht => by
          have h1 := hF_trans b (t⁻¹, z.2) (inv_ne_zero ht)
          simp only [inv_inv] at h1
          have h2 : F true b (t, z.2) = t⁻¹ * F false b (t⁻¹, z.2) := by rw [h1]; field_simp [ht]
          rw [h2]; field_simp [ht]) z.1
      exact mul_self_eq_zero.mp (by rw [← sq]; exact hSq)
  intro a b z k hk
  have h0 := hF_zero a b z
  rw [hF_eval a b z k hk] at h0
  have hInO : AtlasInChart O.OY (O.Q u a b z) (ref k) := (h4hb_same_symm hAt ((hNu.1 a b z).2 k hk).1).1
  exact (mul_eq_zero.mp h0).resolve_right (hσNz a b z (ref k) hInO)

private lemma h4hb_sky_submersion_nbhd {Lam : ℂ} {ι : Type}
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {O : IndependentOperatorTuple ι} {x0 : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hSky : h4HasLocalSkyModuleDataV1 O x0)
    {a b : Bool} {z0 : ℂ × ℂ} {i : ι} (hi : AtlasInChart O.OY (O.Q x0 a b z0) i)
    {U : Set MPt} (hU : U ∈ 𝓝 x0) :
    ∀ᶠ y in 𝓝 (atlasCoord O.phiY (O.Q x0 a b z0) i),
      ∃ x ∈ U, ∃ z : ℂ × ℂ, AtlasInChart O.OY (O.Q x a b z) i ∧ atlasCoord O.phiY (O.Q x a b z) i = y := by
  have hAt := h4hb_at hO
  rcases hSky with ⟨W, hWn, hWo, hQhol, hQat⟩
  have hSurj := (hQat x0 (mem_of_mem_nhds hWn)).1.2.2.2.2.2.2 a b z0 i hi
  let F : MPt × (ℂ × ℂ) → P9Pt := fun p => atlasCoord O.phiY (O.Q p.1 a b p.2) i
  have hOpenIn : IsOpen {p : MPt × (ℂ × ℂ) | p.1 ∈ W ∧ AtlasInChart O.OY (O.Q p.1 a b p.2) i} := by
    refine isOpen_iff_mem_nhds.mpr fun p ⟨hpW, hpi⟩ => ?_
    rcases hQhol a b p ⟨hpW, Set.mem_univ _⟩ with ⟨k, hkEv, hkD⟩
    have hki := (h4hb_same_trans hAt (h4hb_same_symm hAt (h4hb_in_same_coord hkEv.self_of_nhds)) (h4hb_in_same_coord hpi)).1
    filter_upwards [(hWo.preimage continuous_fst).mem_nhds hpW, hkEv,
      hkD.continuousAt.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki)] with q hqW hqk hqki
    have hS : AtlasSame O.OY O.phiY (O.Q q.1 a b q.2)
        (i, O.phiY k i (atlasCoord O.phiY (O.Q q.1 a b q.2) k)) :=
      h4hb_same_trans hAt (h4hb_in_same_coord hqk)
        ⟨(hqki : atlasCoord O.phiY (O.Q q.1 a b q.2) k ∈ O.OY k i), rfl⟩
    exact ⟨hqW, hS.1⟩
  have hDiffF : DifferentiableOn ℂ F {p | p.1 ∈ W ∧ AtlasInChart O.OY (O.Q p.1 a b p.2) i} := by
    intro p ⟨hpW, hpi⟩
    rcases hQhol a b p ⟨hpW, Set.mem_univ _⟩ with ⟨k, hkEv, hkD⟩
    have hki := (h4hb_same_trans hAt (h4hb_same_symm hAt (h4hb_in_same_coord hkEv.self_of_nhds)) (h4hb_in_same_coord hpi)).1
    have hDp : DifferentiableAt ℂ (O.phiY k i) (atlasCoord O.phiY (O.Q p.1 a b p.2) k) :=
      (hAt.2.2.2.1 k i _ hki).differentiableAt ((hAt.2.1 k i).1.mem_nhds hki)
    refine ((hDp.comp p hkD).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hkEv, hkD.continuousAt.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki)] with q hqk hqki
    have hS : AtlasSame O.OY O.phiY (O.Q q.1 a b q.2)
        (i, O.phiY k i (atlasCoord O.phiY (O.Q q.1 a b q.2) k)) :=
      h4hb_same_trans hAt (h4hb_in_same_coord hqk)
        ⟨(hqki : atlasCoord O.phiY (O.Q q.1 a b q.2) k ∈ O.OY k i), rfl⟩
    exact hS.2
  have hAnF : AnalyticAt ℂ F (x0, z0) :=
    hC2a.1.2.1 (MPt × (ℂ × ℂ)) 5 _ F hOpenIn hDiffF (x0, z0) ⟨mem_of_mem_nhds hWn, hi⟩
  have hStrictF : HasStrictFDerivAt F (fderiv ℂ F (x0, z0)) (x0, z0) := hAnF.hasStrictFDerivAt
  let v : Fin 5 → MPt × (ℂ × ℂ) := fun k => (hSurj (Pi.single k 1)).choose
  have hv : ∀ k : Fin 5, fderiv ℂ F (x0, z0) (v k) = Pi.single k 1 := fun k => (hSurj (Pi.single k 1)).choose_spec
  let R : P9Pt →L[ℂ] MPt × (ℂ × ℂ) :=
    ∑ k : Fin 5, (ContinuousLinearMap.proj (R := ℂ) k).smulRight (v k)
  have hLR : (fderiv ℂ F (x0, z0)).comp R = ContinuousLinearMap.id ℂ P9Pt := by
    ext w j
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, R,
      FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, map_sum, map_smul, hv, Pi.smul_apply,
      smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  let G : P9Pt → P9Pt := fun u => F ((x0, z0) + R u)
  have hStrictG : HasStrictFDerivAt G ((ContinuousLinearEquiv.refl ℂ P9Pt : P9Pt ≃L[ℂ] P9Pt) : P9Pt →L[ℂ] P9Pt) 0 := by
    have hAff : HasStrictFDerivAt (fun u : P9Pt => (x0, z0) + R u) R 0 := by
      have h1 := (hasStrictFDerivAt_const (x0, z0) (0 : P9Pt)).add R.hasStrictFDerivAt
      rw [zero_add] at h1; exact h1
    have hC := (show HasStrictFDerivAt F (fderiv ℂ F (x0, z0)) ((x0, z0) + R 0) by simpa using hStrictF).comp 0 hAff
    rwa [hLR] at hC
  have hMapN : Filter.map G (𝓝 (0 : P9Pt)) = 𝓝 (F (x0, z0)) := by
    simpa [G] using hStrictG.map_nhds_eq_of_equiv
  have hPre : {u : P9Pt | ((x0, z0) + R u).1 ∈ U ∧ ((x0, z0) + R u).1 ∈ W ∧
      AtlasInChart O.OY (O.Q ((x0, z0) + R u).1 a b ((x0, z0) + R u).2) i} ∈ 𝓝 (0 : P9Pt) := by
    have hCont : ContinuousAt (fun u : P9Pt => (x0, z0) + R u) 0 :=
      continuousAt_const.add R.continuous.continuousAt
    have hIn : (U ×ˢ Set.univ) ∩ {p | p.1 ∈ W ∧ AtlasInChart O.OY (O.Q p.1 a b p.2) i} ∈ 𝓝 ((x0, z0) + R 0) := by
      simp only [map_zero, add_zero]
      exact Filter.inter_mem (prod_mem_nhds hU Filter.univ_mem) (hOpenIn.mem_nhds ⟨mem_of_mem_nhds hWn, hi⟩)
    exact Filter.mem_of_superset (hCont.preimage_mem_nhds hIn) fun _ ⟨⟨huU, _⟩, huW, huIn⟩ => ⟨huU, huW, huIn⟩
  have hImg : G '' {u : P9Pt | ((x0, z0) + R u).1 ∈ U ∧ ((x0, z0) + R u).1 ∈ W ∧
      AtlasInChart O.OY (O.Q ((x0, z0) + R u).1 a b ((x0, z0) + R u).2) i} ∈ 𝓝 (F (x0, z0)) := by
    rw [← hMapN]; exact Filter.image_mem_map hPre
  exact Filter.mem_of_superset hImg fun y ⟨u, hu, huy⟩ => ⟨((x0, z0) + R u).1, hu.1, ((x0, z0) + R u).2, hu.2.2, huy⟩


private lemma h4hb_restrict_affHom {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    (hTwoWay : T_h_4c2c_two_way_atlas_graph_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1' : IndependentOperatorTuple α} {O2' : IndependentOperatorTuple β}
    {ref1 : α → ι} {ref2 : β → κ}
    {h_from1 : CalibratedAffineHom α ι} {h_to2 : CalibratedAffineHom κ β}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1' : IsIndependentOperatorObjectV2 Lam O1') (hO2' : IsIndependentOperatorObjectV2 Lam O2')
    (hRef1 : IsOpFiniteRefinementV2 O1 O1' ref1) (hRef2 : IsOpFiniteRefinementV2 O2 O2' ref2)
    (hSky2 : h4HasLocalSkyModuleDataV1 O2 (h.base 0))
    (hSky1' : h4HasLocalSkyModuleDataV1 O1' 0) (hSky2' : h4HasLocalSkyModuleDataV1 O2' (h.base 0))
    (_hNear1 : h4IsOpRefinementNear O1 O1' ref1 0) (hNear2 : h4IsOpRefinementNear O2 O2' ref2 (h.base 0))
    (hFromB : h_from1.base = id) (hFromV : h_from1.Vsrc = O1'.UY)
    (hFromF : h_from1.f = fun p => (ref1 p.1, p.2))
    (hFromC : IsCalibratedAffineComparison (opToCalibratedAffine O1') (opToCalibratedAffine O1) h_from1)
    (hToB : h_to2.base = id) (hToV : h_to2.Vtgt = O2'.UY)
    (hToI : h_to2.fInv = fun p => (ref2 p.1, p.2))
    (hToC : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2') h_to2)
    (hToCov : ∀ a b z j, AtlasInChart O2.OY (O2.Q (h.base 0) a b z) j →
      atlasCoord O2.phiY (O2.Q (h.base 0) a b z) j ∈ h_to2.Vsrc j)
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h A)
    (hSrcCov : ∀ a b z i, AtlasInChart O1.OY (O1.Q 0 a b z) i → atlasCoord O1.phiY (O1.Q 0 a b z) i ∈ h.Vsrc i)
    (hTgtCov : ∀ a b z j, AtlasInChart O2.OY (O2.Q (h.base 0) a b z) j →
      atlasCoord O2.phiY (O2.Q (h.base 0) a b z) j ∈ h.Vtgt j)
    (hInvSky : ∀ a b z, ∃ a' b' z', AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv
      (O2.Q (h.base 0) a b z) (O1.Q 0 a' b' z')) :
    ∃ h' : CalibratedAffineHom α β,
      h'.base = h.base ∧
      (∀ a, h'.Vsrc a ⊆ O1'.UY a ∩ h.Vsrc (ref1 a)) ∧
      (∀ b, h'.Vtgt b ⊆ O2'.UY b ∩ h.Vtgt (ref2 b)) ∧
      (∀ a y, y ∈ h'.Vsrc a → AtlasSame O2.OY O2.phiY (h.f (ref1 a, y)) (ref2 (h'.f (a, y)).1, (h'.f (a, y)).2)) ∧
      (∀ b w, w ∈ h'.Vtgt b → AtlasSame O1.OY O1.phiY (h.fInv (ref2 b, w)) (ref1 (h'.fInv (b, w)).1, (h'.fInv (b, w)).2)) ∧
      (∀ p q, AtlasMapsTo O1'.OY O1'.phiY O2'.OY O2'.phiY h'.Vsrc h'.f p q →
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f (ref1 p.1, p.2) (ref2 q.1, q.2)) ∧
      (∀ a b, h'.unit a b = h.unit (ref1 a) (ref2 b)) ∧
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1') (opToCalibratedAffine O2') rho E phi psi h' A ∧
      (∀ a b z i, AtlasInChart O1'.OY (O1'.Q 0 a b z) i → atlasCoord O1'.phiY (O1'.Q 0 a b z) i ∈ h'.Vsrc i) ∧
      (∀ a b z j, AtlasInChart O2'.OY (O2'.Q (h.base 0) a b z) j →
        atlasCoord O2'.phiY (O2'.Q (h.base 0) a b z) j ∈ h'.Vtgt j) ∧
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O1') (opToCalibratedAffine O2')
        h' (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1 h) h_to2) := by
  let C1 := opToCalibratedAffine O1; let C2 := opToCalibratedAffine O2
  let C1' := opToCalibratedAffine O1'; let C2' := opToCalibratedAffine O2'
  have hC1 := h4hb_cal hO1; have hC2 := h4hb_cal hO2; have hC1' := h4hb_cal hO1'; have hC2' := h4hb_cal hO2'
  have hAt1 := hC1.1.1; have hAt2 := hC2.1.1; have hAt1' := hC1'.1.1; have hAt2' := hC2'.1.1
  have : Nonempty α := let ⟨a, _⟩ := (hRef1.2.2.2.2.1.self_of_nhds false false (0, 0)).1; ⟨a⟩
  have : Nonempty β := let ⟨b, _⟩ := (hRef2.2.2.2.2.1.self_of_nhds false false (0, 0)).1; ⟨b⟩
  let W1 : α → Set P9Pt := fun a => O1'.UY a ∩ h.Vsrc (ref1 a)
  let W2 : β → Set P9Pt := fun b => (O2'.UY b ∩ h.Vtgt (ref2 b)) ∩ h_to2.Vsrc (ref2 b)
  have hRefSame1 : ∀ p q : α × P9Pt, AtlasSame O1'.OY O1'.phiY p q →
      AtlasSame O1.OY O1.phiY (ref1 p.1, p.2) (ref1 q.1, q.2) :=
    fun p q hs => ⟨(hRef1.2.1 p.1 q.1).1 hs.1, by rw [← (hRef1.2.2.2.2.2.2.1 p.1 q.1 p.2 hs.1).1]; exact hs.2⟩
  have hRefSame2 : ∀ p q : β × P9Pt, AtlasSame O2'.OY O2'.phiY p q →
      AtlasSame O2.OY O2.phiY (ref2 p.1, p.2) (ref2 q.1, q.2) :=
    fun p q hs => ⟨(hRef2.2.1 p.1 q.1).1 hs.1, by rw [← (hRef2.2.2.2.2.2.2.1 p.1 q.1 p.2 hs.1).1]; exact hs.2⟩
  rcases hTwoWay ι κ α β C1 C2 C1' C2' ref1 ref2 h W1 W2 hAt1 hAt2 hAt1' hAt2'
    (fun i => (hArr.2.2.2.2.1.1 i).2) (fun j => (hArr.2.2.2.2.2.1.1 j).2)
    hArr.2.2.2.2.2.2.1 hArr.2.2.2.2.2.2.2.1
    (fun p q => ⟨hArr.2.2.2.2.2.2.2.2.1 p q, hArr.2.2.2.2.2.2.2.2.2.1 p q⟩)
    (fun a => ⟨(hAt1'.1 a).inter (hArr.2.2.2.2.1.1 (ref1 a)).1, Set.inter_subset_right, Set.inter_subset_left⟩)
    (fun b => ⟨((hAt2'.1 b).inter (hArr.2.2.2.2.2.1.1 (ref2 b)).1).inter (hToC.2.2.2.1.1 (ref2 b)).1,
      fun _ hw => hw.1.2, fun _ hw => hw.1.1⟩)
    hRefSame1 hRefSame2
    (fun p q hp hq hS => h4hb_ref_same_of_fromHom hO1 hO1' hFromV hFromF hFromC hp.1 hq.1 hS)
    (fun p q hp hq hS => h4hb_ref_same_of_toHom hO2 hO2' hToV hToI hToC hp.1.1 hq.1.1 hS) with
    ⟨hV1o, hV2o, f', g', hf'Map, hg'Map, hf'Prop, hg'Prop, hfg'Bi, hfg'Proj, hfg'Refl⟩
  let V1 : α → Set P9Pt := fun a => {y ∈ W1 a | ∃ q : β × P9Pt, q.2 ∈ W2 q.1 ∧
    AtlasSame C2.O C2.phi (h.f (ref1 a, y)) (ref2 q.1, q.2)}
  let V2 : β → Set P9Pt := fun b => {y ∈ W2 b | ∃ p : α × P9Pt, p.2 ∈ W1 p.1 ∧
    AtlasSame C1.O C1.phi (h.fInv (ref2 b, y)) (ref1 p.1, p.2)}
  let hComp := h4CompAffHom C2 (h4CompAffHom C1 h_from1 h) h_to2
  let h' : CalibratedAffineHom α β :=
    { base := h.base, Vsrc := V1, Vtgt := V2, f := f', fInv := g',
      unit := fun a b => h.unit (ref1 a) (ref2 b), shift := hComp.shift }
  have hU12 : ∀ i y j, y ∈ h.Vsrc i → AtlasInChart C2.O (h.f (i, y)) j → h.unit i j y ≠ 0 :=
    fun i y j a b => (hArr.2.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1
  have hUF : ∀ a y i, y ∈ h_from1.Vsrc a → AtlasInChart C1.O (h_from1.f (a, y)) i → h_from1.unit a i y ≠ 0 :=
    fun a y i x1 x2 => (hFromC.2.2.2.2.2.2.2.2.2.2.1 a y i x1 x2).1
  have hUT : ∀ j w b, w ∈ h_to2.Vsrc j → AtlasInChart C2'.O (h_to2.f (j, w)) b → h_to2.unit j b w ≠ 0 :=
    fun j w b x1 x2 => (hToC.2.2.2.2.2.2.2.2.2.2.1 j w b x1 x2).1
  have hAllSrc : ∀ a b z i, AtlasInChart O1'.OY (O1'.Q 0 a b z) i →
      atlasCoord O1'.phiY (O1'.Q 0 a b z) i ∈ V1 i := by
    intro a b z i hi
    have hyU : atlasCoord O1'.phiY (O1'.Q 0 a b z) i ∈ O1'.UY i := (h4hb_in_mem hAt1' hi).2
    have hS1 := (hRef1.2.2.2.2.1.self_of_nhds a b z).2 i hi
    have hS1c : atlasCoord O1.phiY (O1.Q 0 a b z) (ref1 i) = atlasCoord O1'.phiY (O1'.Q 0 a b z) i :=
      (h4hb_same_symm hAt1 hS1.1).2
    have hyV : atlasCoord O1'.phiY (O1'.Q 0 a b z) i ∈ h.Vsrc (ref1 i) := by
      have := hSrcCov a b z (ref1 i) (h4hb_same_symm hAt1 hS1.1).1
      rwa [hS1c] at this
    rcases hArr.2.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨r1, r2, hSky⟩
    have hFq := h4hb_mapsTo_eval hAt2 hArr.2.2.2.2.2.2.1.1 hyV
      (h4hb_mapsTo_congr hAt1 hAt2 (h4hb_same_symm hAt1 hS1.1)
        (h4hb_same_refl hAt2 ((hAt2.2.1 _ _).2 (h4hb_same_symm hAt2 ((hSky a b z).1.choose_spec.2.2)).1))
        (hSky a b z).1)
    rcases (hNear2.self_of_nhds.1 _ _ _).1 with ⟨j, hj, hS2⟩
    set w := atlasCoord O2'.phiY (O2'.Q (h.base 0) _ _ _) j
    have hwU : w ∈ O2'.UY j := (h4hb_in_mem hAt2' hj).2
    have hS2c : atlasCoord O2.phiY (O2.Q (h.base 0) _ _ _) (ref2 j) = w := (h4hb_same_symm hAt2 hS2).2
    have hwT : w ∈ h.Vtgt (ref2 j) := by
      have := hTgtCov _ _ _ (ref2 j) (h4hb_same_symm hAt2 hS2).1
      rwa [hS2c] at this
    have hwTo : w ∈ h_to2.Vsrc (ref2 j) := by
      have := hToCov _ _ _ (ref2 j) (h4hb_same_symm hAt2 hS2).1
      rwa [hS2c] at this
    exact ⟨⟨hyU, hyV⟩, (j, w), ⟨⟨hwU, hwT⟩, hwTo⟩, h4hb_same_trans hAt2 hFq (h4hb_same_symm hAt2 hS2)⟩
  have hAllTgt : ∀ a b z j, AtlasInChart O2'.OY (O2'.Q (h.base 0) a b z) j →
      atlasCoord O2'.phiY (O2'.Q (h.base 0) a b z) j ∈ V2 j := by
    intro a b z j hj
    have hwU : atlasCoord O2'.phiY (O2'.Q (h.base 0) a b z) j ∈ O2'.UY j := (h4hb_in_mem hAt2' hj).2
    have hS2 := (hNear2.self_of_nhds.1 a b z).2 j hj
    have hS2c : atlasCoord O2.phiY (O2.Q (h.base 0) a b z) (ref2 j) = atlasCoord O2'.phiY (O2'.Q (h.base 0) a b z) j :=
      (h4hb_same_symm hAt2 hS2.1).2
    have hwT : atlasCoord O2'.phiY (O2'.Q (h.base 0) a b z) j ∈ h.Vtgt (ref2 j) := by
      have := hTgtCov a b z (ref2 j) (h4hb_same_symm hAt2 hS2.1).1
      rwa [hS2c] at this
    have hwTo : atlasCoord O2'.phiY (O2'.Q (h.base 0) a b z) j ∈ h_to2.Vsrc (ref2 j) := by
      have := hToCov a b z (ref2 j) (h4hb_same_symm hAt2 hS2.1).1
      rwa [hS2c] at this
    rcases hInvSky a b z with ⟨a', b', z', hMi⟩
    have hFi := h4hb_mapsTo_eval hAt1 hArr.2.2.2.2.2.2.2.1.1 hwT
      (h4hb_mapsTo_congr hAt2 hAt1 (h4hb_same_symm hAt2 hS2.1)
        (h4hb_same_refl hAt1 ((hAt1.2.1 _ _).2 (h4hb_same_symm hAt1 hMi.choose_spec.2.2).1)) hMi)
    rcases (hRef1.2.2.2.2.1.self_of_nhds a' b' z').1 with ⟨i, hi, hS1⟩
    set y := atlasCoord O1'.phiY (O1'.Q 0 a' b' z') i
    have hyU : y ∈ O1'.UY i := (h4hb_in_mem hAt1' hi).2
    have hS1c : atlasCoord O1.phiY (O1.Q 0 a' b' z') (ref1 i) = y := (h4hb_same_symm hAt1 hS1).2
    have hyV : y ∈ h.Vsrc (ref1 i) := by
      have := hSrcCov a' b' z' (ref1 i) (h4hb_same_symm hAt1 hS1).1
      rwa [hS1c] at this
    exact ⟨⟨⟨hwU, hwT⟩, hwTo⟩, (i, y), ⟨hyU, hyV⟩, h4hb_same_trans hAt1 hFi (h4hb_same_symm hAt1 hS1)⟩
  have hF1 := h4CompAffHom C1 h_from1 h
  have hCocF1 := h4hb_compAff_cocycle hC1 hFromC.2.2.2.2.2.1.1
    hFromC.2.2.2.2.2.2.2.2.2.2.2.1 hArr.2.2.2.2.2.2.2.2.2.2.2.2.1 hUF hU12
  have hRF1 := h4hb_compAff_respects hC1 hFromC.2.2.2.2.2.1.1 hArr.2.2.2.2.2.2.1.1
  have hUF1 := h4hb_compAff_unit_ne hUF hU12
  have hCocComp := h4hb_compAff_cocycle hC2 hRF1 hCocF1 hToC.2.2.2.2.2.2.2.2.2.2.2.1 hUF1 hUT
  have hRComp := h4hb_compAff_respects hC2 hRF1 hToC.2.2.2.2.2.1.1
  have hUComp := h4hb_compAff_unit_ne hUF1 hUT
  have hMatchesComp : ∀ (a : α) (y : P9Pt) (b : β), y ∈ V1 a → AtlasInChart C2'.O (f' (a, y)) b →
      AtlasInChart C2.O (h.f (ref1 a, y)) (ref2 b) ∧
      atlasCoord C2.phi (h.f (ref1 a, y)) (ref2 b) = atlasCoord C2'.phi (f' (a, y)) b ∧
      y ∈ hComp.Vsrc a ∧ AtlasSame C2'.O C2'.phi (hComp.f (a, y)) (f' (a, y)) ∧
      hComp.unit a b y = h'.unit a b y ∧ hComp.shift a b y = h'.shift a b y := by
    intro a y b hy hb
    have hFp := hf'Prop (a, y) hy
    set b0 := (f' (a, y)).1; set w0 := (f' (a, y)).2
    have hSameB := h4hb_same_trans hAt2 hFp.2 (hRefSame2 _ _ (h4hb_in_same_coord hb))
    have hFromU := h4hb_ref_unit_eq_one_from hO1 hO1' hRef1 hFromV hFromF hFromC hy.1.1
    have hTo1 := h4hb_ref_unit_eq_one_to hO2 hO2' hRef2 hToV hToI hToC hFp.1.1.1.1 hFp.1.1.2
    have hyO1 : y ∈ O1.UY (ref1 a) := (hRef1.1 a).2.1 hy.1.1
    have hRefl1 := h4hb_same_refl hAt1 (p := (ref1 a, y)) hyO1
    have hEf := h4hb_compAff_eval hC1' hC1 hC2 hArr.2.2.2.2.2.2.1.1
      hFromC.2.2.2.2.2.2.2.2.2.2.2.1 hArr.2.2.2.2.2.2.2.2.2.2.2.2.1 hU12
      (show y ∈ h_from1.Vsrc a by rw [hFromV]; exact hy.1.1) hy.1.1
      (by rw [hFromF]; exact hRefl1.1)
      (by rw [hFromF]; simpa [atlasCoord, hRefl1.2] using hy.1.2)
      (by rw [hFromF]; change AtlasInChart C2.O (h.f (ref1 a, C1.phi (ref1 a) (ref1 a) y)) (ref2 b0); rw [hRefl1.2]; exact hFp.2.1)
    have hF1eq : AtlasSame C2.O C2.phi ((h4CompAffHom C1 h_from1 h).f (a, y)) (ref2 b0, w0) := by
      have h1 := hEf.2.1; rw [hFromF] at h1; simp only [atlasCoord, hRefl1.2] at h1
      exact h4hb_same_trans hAt2 h1 hFp.2
    have hF1eqc : atlasCoord C2.phi ((h4CompAffHom C1 h_from1 h).f (a, y)) (ref2 b0) = w0 := hF1eq.2
    have hEg := h4hb_compAff_eval hC1' hC2 hC2' hToC.2.2.2.2.2.1.1 hCocF1
      hToC.2.2.2.2.2.2.2.2.2.2.2.1 hUT hEf.1 hy.1.1 hF1eq.1
      (by rw [hF1eqc]; exact hFp.1.1.2)
      (by rw [hF1eqc]; exact (h4hb_same_trans hAt2' hTo1.1 (h4hb_in_same_coord hb)).1)
    have hSameC : AtlasSame C2'.O C2'.phi (hComp.f (a, y)) (f' (a, y)) := by
      have h1 := hEg.2.1; rw [hF1eqc] at h1; exact h4hb_same_trans hAt2' h1 hTo1.1
    have hUnitEq : hComp.unit a b y = h.unit (ref1 a) (ref2 b) y := by
      have h1 := hEg.2.2.1; rw [hF1eqc] at h1
      have h2 := hEf.2.2.1; rw [hFromF] at h2; simp only [atlasCoord, hRefl1.2, hFromU, mul_one] at h2
      rw [h1, h2]
      have hCT := hToC.2.2.2.2.2.2.2.2.2.2.2.1 (ref2 b0) (ref2 b0) b0 b w0 w0
        hFp.1.1.2 hFp.1.1.2 (h4hb_same_refl hAt2 (p := (ref2 b0, w0)) ((hRef2.1 b0).2.1 hFp.1.1.1.1))
        hTo1.1.1 (h4hb_same_trans hAt2' hTo1.1 (h4hb_in_same_coord hb)).1
      have hTo1c : atlasCoord C2'.phi (h_to2.f (ref2 b0, w0)) b0 = w0 := hTo1.1.2
      dsimp only at hCT
      rw [hC2.1.2.1.1.2.1 (ref2 b0) w0 ((hRef2.1 b0).2.1 hFp.1.1.1.1), mul_one, hTo1.2, mul_one,
          hTo1c] at hCT
      have hCH := hArr.2.2.2.2.2.2.2.2.2.2.2.2.1 (ref1 a) (ref1 a) (ref2 b0) (ref2 b) y y
        hy.1.2 hy.1.2 hRefl1 hFp.2.1 hSameB.1
      have hFpc : atlasCoord C2.phi (h.f (ref1 a, y)) (ref2 b0) = w0 := hFp.2.2
      dsimp only at hCH
      rw [hC1.1.2.1.1.2.1 (ref1 a) y hyO1, mul_one, hFpc] at hCH
      have hcEq : C2'.c b0 b w0 = C2.c (ref2 b0) (ref2 b) w0 :=
        (hRef2.2.2.2.2.2.2.1 b0 b w0 hb).2.1
      rw [hCT.1, hcEq, ← hCH.1]
    exact ⟨hSameB.1, hSameB.2, hEg.1, hSameC, hUnitEq, rfl⟩
  have hVsrcNbhd : IsAtlasNbhd C1'.U C1'.O C1'.phi V1 {p | ∃ a b z, p = C1'.Q 0 a b z} :=
    ⟨hV1o, fun _ ⟨a, b, z, hp⟩ => by
      subst hp; rcases (hRef1.2.2.2.2.1.self_of_nhds a b z).1 with ⟨i, hi, _⟩
      exact ⟨(i, atlasCoord C1'.phi (C1'.Q 0 a b z) i), h4hb_in_same_coord hi, hAllSrc a b z i hi⟩⟩
  have hVtgtNbhd : IsAtlasNbhd C2'.U C2'.O C2'.phi V2 {q | ∃ a b z, q = C2'.Q (h.base 0) a b z} :=
    ⟨hV2o, fun _ ⟨a, b, z, hq⟩ => by
      subst hq; rcases (hNear2.self_of_nhds.1 a b z).1 with ⟨j, hj, _⟩
      exact ⟨(j, atlasCoord C2'.phi (C2'.Q (h.base 0) a b z) j), h4hb_in_same_coord hj, hAllTgt a b z j hj⟩⟩
  have hArr' : IsCalibratedAffinePhysicalArrow C1' C2' rho E phi psi h' A := by
    refine ⟨hArr.1, hArr.2.1, hArr.2.2.1, hArr.2.2.2.1, hVsrcNbhd, hVtgtNbhd, hf'Map, hg'Map,
      fun p q h1 => (hfg'Bi p q).mp h1, fun p q h1 => (hfg'Bi p q).mpr h1, ?_, ?_, ?_, ?_⟩
    · intro a b
      have hOpB := (h4hb_open_atlasIn hAt2' (fun i => (hV1o i).1) hf'Map a b).1
      have hOpH := (h4hb_open_atlasIn hAt2 (fun i => (hArr.2.2.2.2.1.1 i).1) hArr.2.2.2.2.2.2.1 (ref1 a) (ref2 b)).1
      refine ⟨(hArr.2.2.2.2.2.2.2.2.2.2.1 (ref1 a) (ref2 b)).1.mono fun y ⟨hy, hb⟩ =>
          ⟨hy.1.2, (hMatchesComp a y b hy hb).1⟩, fun y ⟨hy, hb⟩ => ?_⟩
      -- Differentiability of hComp.shift a b at y via intermediate chart b0 = (f' (a, y)).1
      have hFp := hf'Prop (a, y) hy
      set b0 := (f' (a, y)).1; set w0 := (f' (a, y)).2
      have hTo1 := h4hb_ref_unit_eq_one_to hO2 hO2' hRef2 hToV hToI hToC hFp.1.1.1.1 hFp.1.1.2
      have hb0_in : AtlasInChart C2'.O (f' (a, y)) b0 := (h4hb_same_refl hAt2' (p := f' (a, y)) hFp.1.1.1.1).1
      have hW0eq : atlasCoord C2.phi (h.f (ref1 a, y)) (ref2 b0) = w0 := hFp.2.2
      have hD_f : DifferentiableAt ℂ (fun u => atlasCoord C2.phi (h.f (ref1 a, u)) (ref2 b0)) y :=
        h4hb_diff_atlasCoord hAt2 hArr.2.2.2.2.2.2.1 hy.1.2 hFp.2.1
      have hOp_h0 := (h4hb_open_atlasIn hAt2 (fun i => (hArr.2.2.2.2.1.1 i).1) hArr.2.2.2.2.2.2.1 (ref1 a) (ref2 b0)).1
      have hOp_t0 := (h4hb_open_atlasIn hAt2' (fun i => (hToC.2.2.2.1.1 i).1) hToC.2.2.2.2.2.1 (ref2 b0) b).1
      have hOp_fr := (h4hb_open_atlasIn hAt1 (fun i => (hFromC.2.2.2.1.1 i).1) hFromC.2.2.2.2.2.1 a (ref1 a)).1
      have hb_t0 : AtlasInChart C2'.O (h_to2.f (ref2 b0, w0)) b :=
        (h4hb_same_trans hAt2' hTo1.1 (h4hb_in_same_coord hb)).1
      have hEqS : hComp.shift a b =ᶠ[𝓝 y] fun u =>
          (h_to2.unit (ref2 b0) b (atlasCoord C2.phi (h.f (ref1 a, u)) (ref2 b0)))⁻¹ *
            ((h.unit (ref1 a) (ref2 b0) u)⁻¹ * h_from1.shift a (ref1 a) u + h.shift (ref1 a) (ref2 b0) u) +
          h_to2.shift (ref2 b0) b (atlasCoord C2.phi (h.f (ref1 a, u)) (ref2 b0)) := by
        have hContW : ContinuousAt (fun u => atlasCoord C2.phi (h.f (ref1 a, u)) (ref2 b0)) y := hD_f.continuousAt
        filter_upwards [(hV1o a).1.mem_nhds hy, hOp_h0.mem_nhds ⟨hy.1.2, hFp.2.1⟩,
          hContW.preimage_mem_nhds (by rw [hW0eq]; exact hOp_t0.mem_nhds ⟨hFp.1.1.2, hb_t0⟩)] with u huV huH huT
        have huO1 : u ∈ O1.UY (ref1 a) := (hRef1.1 a).2.1 huV.1.1
        have hRu := h4hb_same_refl hAt1 (p := (ref1 a, u)) huO1
        have hEfu := h4hb_compAff_eval hC1' hC1 hC2 hArr.2.2.2.2.2.2.1.1
          hFromC.2.2.2.2.2.2.2.2.2.2.2.1 hArr.2.2.2.2.2.2.2.2.2.2.2.2.1 hU12
          (show u ∈ h_from1.Vsrc a by rw [hFromV]; exact huV.1.1) huV.1.1
          (by rw [hFromF]; exact hRu.1)
          (by rw [hFromF]; simpa [atlasCoord, hRu.2] using huH.1)
          (by rw [hFromF]; simpa [atlasCoord, hRu.2] using huH.2)
        have hF1u : AtlasSame C2.O C2.phi ((h4CompAffHom C1 h_from1 h).f (a, u))
            (ref2 b0, atlasCoord C2.phi (h.f (ref1 a, u)) (ref2 b0)) := by
          have h1 := hEfu.2.1; rw [hFromF] at h1; simp only [atlasCoord, hRu.2] at h1
          exact h4hb_same_trans hAt2 h1 (h4hb_in_same_coord huH.2)
        have hF1uc : atlasCoord C2.phi ((h4CompAffHom C1 h_from1 h).f (a, u)) (ref2 b0) =
            atlasCoord C2.phi (h.f (ref1 a, u)) (ref2 b0) := hF1u.2
        have hEgu := h4hb_compAff_eval hC1' hC2 hC2' hToC.2.2.2.2.2.1.1 hCocF1
          hToC.2.2.2.2.2.2.2.2.2.2.2.1 hUT hEfu.1 huV.1.1 hF1u.1
          (by rw [hF1uc]; exact huT.1) (by rw [hF1uc]; exact huT.2)
        have hS1 := hEgu.2.2.2; rw [hF1uc] at hS1
        have hS2 := hEfu.2.2.2; rw [hFromF] at hS2; simp only [atlasCoord, hRu.2] at hS2
        rw [hS1, hS2]
      have hd_ut : DifferentiableAt ℂ (fun u => h_to2.unit (ref2 b0) b (atlasCoord C2.phi (h.f (ref1 a, u)) (ref2 b0))) y :=
        (((hToC.2.2.2.2.2.2.2.2.2.1 (ref2 b0) b).1 _ (by rw [hW0eq]; exact ⟨hFp.1.1.2, hb_t0⟩)).differentiableAt
          (hOp_t0.mem_nhds (by rw [hW0eq]; exact ⟨hFp.1.1.2, hb_t0⟩))).comp y hD_f
      have hd_st : DifferentiableAt ℂ (fun u => h_to2.shift (ref2 b0) b (atlasCoord C2.phi (h.f (ref1 a, u)) (ref2 b0))) y :=
        (((hToC.2.2.2.2.2.2.2.2.2.1 (ref2 b0) b).2 _ (by rw [hW0eq]; exact ⟨hFp.1.1.2, hb_t0⟩)).differentiableAt
          (hOp_t0.mem_nhds (by rw [hW0eq]; exact ⟨hFp.1.1.2, hb_t0⟩))).comp y hD_f
      have hd_uh : DifferentiableAt ℂ (h.unit (ref1 a) (ref2 b0)) y :=
        ((hArr.2.2.2.2.2.2.2.2.2.2.1 (ref1 a) (ref2 b0)).1 y ⟨hy.1.2, hFp.2.1⟩).differentiableAt
          (hOp_h0.mem_nhds ⟨hy.1.2, hFp.2.1⟩)
      have hd_sh : DifferentiableAt ℂ (h.shift (ref1 a) (ref2 b0)) y :=
        ((hArr.2.2.2.2.2.2.2.2.2.2.1 (ref1 a) (ref2 b0)).2 y ⟨hy.1.2, hFp.2.1⟩).differentiableAt
          (hOp_h0.mem_nhds ⟨hy.1.2, hFp.2.1⟩)
      have hd_sf : DifferentiableAt ℂ (h_from1.shift a (ref1 a)) y :=
        ((hFromC.2.2.2.2.2.2.2.2.2.1 a (ref1 a)).2 y
          ⟨by rw [hFromV]; exact hy.1.1, by rw [hFromF]; exact (h4hb_same_refl hAt1 (p := (ref1 a, y)) ((hRef1.1 a).2.1 hy.1.1)).1⟩).differentiableAt
          (hOp_fr.mem_nhds ⟨by rw [hFromV]; exact hy.1.1,
            by rw [hFromF]; exact (h4hb_same_refl hAt1 (p := (ref1 a, y)) ((hRef1.1 a).2.1 hy.1.1)).1⟩)
      have hne_ut : h_to2.unit (ref2 b0) b (atlasCoord C2.phi (h.f (ref1 a, y)) (ref2 b0)) ≠ 0 := by
        rw [hW0eq]; exact hUT (ref2 b0) w0 b hFp.1.1.2 hb_t0
      have hne_uh : h.unit (ref1 a) (ref2 b0) y ≠ 0 := hU12 (ref1 a) y (ref2 b0) hy.1.2 hFp.2.1
      exact ((((hd_ut.inv hne_ut).mul (((hd_uh.inv hne_uh).mul hd_sf).add hd_sh)).add hd_st).congr_of_eventuallyEq
        hEqS).differentiableWithinAt
    · intro a y b hy hb
      have hMC := hMatchesComp a y b hy hb
      have hCon := hArr.2.2.2.2.2.2.2.2.2.2.2.1 (ref1 a) y (ref2 b) hy.1.2 hMC.1
      refine ⟨hCon.1, fun w => ?_⟩
      have hOpB := (h4hb_open_atlasIn hAt2' (fun i => (hV1o i).1) hf'Map a b).1
      have hEqF : (fun u => atlasCoord C2'.phi (f' (a, u)) b) =ᶠ[𝓝 y]
          fun u => atlasCoord C2.phi (h.f (ref1 a, u)) (ref2 b) :=
        Filter.mem_of_superset (hOpB.mem_nhds ⟨hy, hb⟩) fun u ⟨hu, hub⟩ => (hMatchesComp a u b hu hub).2.1.symm
      rw [hEqF.fderiv_eq, ← hMC.2.1]
      have hA1 := hRef1.2.2.2.2.2.2.2.1 a y hy.1.1
      have hA2 := hRef2.2.2.2.2.2.2.2.1 b (atlasCoord C2'.phi (f' (a, y)) b) (h4hb_in_mem hAt2' hb).2
      change O2'.alphaY b (atlasCoord C2.phi (h.f (ref1 a, y)) (ref2 b)) _ =
        h.unit (ref1 a) (ref2 b) y * O1'.alphaY a y w
      rw [hMC.2.1, hA2, hA1, ← hMC.2.1]; exact hCon.2 w
    · intro a1 a2 b1 b2 y1 y2 hy1 hy2 hS hb1 hb2
      have hMC1 := hMatchesComp a1 y1 b1 hy1 hb1
      have hMC2 := hMatchesComp a2 y2 b2 hy2 hb2
      have hb1c : AtlasInChart C2'.O (hComp.f (a1, y1)) b1 :=
        (h4hb_same_trans hAt2' hMC1.2.2.2.1 (h4hb_in_same_coord hb1)).1
      have hb2c : AtlasInChart C2'.O (hComp.f (a2, y2)) b2 :=
        (h4hb_same_trans hAt2' hMC2.2.2.2.1 (h4hb_in_same_coord hb2)).1
      have hCeq := hCocComp a1 a2 b1 b2 y1 y2 hMC1.2.2.1 hMC2.2.2.1 hS hb1c hb2c
      have hCoordEq : atlasCoord C2'.phi (hComp.f (a1, y1)) b1 = atlasCoord C2'.phi (f' (a1, y1)) b1 :=
        (h4hb_same_trans hAt2' hMC1.2.2.2.1 (h4hb_in_same_coord hb1)).2
      rw [hMC1.2.2.2.2.1, hMC2.2.2.2.2.1, hCoordEq] at hCeq
      exact hCeq
    · rcases h4hb_ref_shift_zero_at_sky hC2a hO2 hO2' hRef2 hSky2 hSky2' hNear2 hToV hToI hToC with
        ⟨Φ, hPhiEq, _, hPhiZero⟩
      have hEvPhi : ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ) (k : β),
          AtlasInChart O2'.OY (O2'.Q (h.base x) a b z) k →
          Φ k (atlasCoord O2'.phiY (O2'.Q (h.base x) a b z) k) = 0 :=
        hArr.1.continuousAt.eventually hPhiZero
      have hEvN2 : ∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z,
          (∃ b : β, AtlasInChart O2'.OY (O2'.Q (h.base x) ab1 ab2 z) b ∧
            AtlasSame O2.OY O2.phiY (ref2 b, atlasCoord O2'.phiY (O2'.Q (h.base x) ab1 ab2 z) b)
              (O2.Q (h.base x) ab1 ab2 z)) ∧
          (∀ b : β, AtlasInChart O2'.OY (O2'.Q (h.base x) ab1 ab2 z) b →
            AtlasSame O2.OY O2.phiY (ref2 b, atlasCoord O2'.phiY (O2'.Q (h.base x) ab1 ab2 z) b)
              (O2.Q (h.base x) ab1 ab2 z) ∧ O2'.tau (h.base x) ab1 ab2 z b = O2.tau (h.base x) ab1 ab2 z (ref2 b)) :=
        hArr.1.continuousAt.eventually (hNear2.mono fun _ hx => hx.1)
      -- Also near 0, O1'.Q x lands in V1 and O2'.Q (h.base x) lands in V2!
      -- Easier: h1, hFromC, hToSky give the sky map of hComp, which agrees with h' on V1!
      -- Use compact sky nbhd for V1: V1 is an IsAtlasNbhd of O1'.Q 0!
      have hEvV1 : ∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z, AtlasIn C1'.O C1'.phi V1 (C1'.Q x ab1 ab2 z) := by
        rcases hSky1' with ⟨W1s, hW1sn, _, hQ1hol, hQ1sky⟩
        let K : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
        have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
        have hAB : ∀ a b : Bool, ∀ᶠ x in 𝓝 (0 : MPt), ∀ z ∈ K, AtlasIn C1'.O C1'.phi V1 (C1'.Q x a b z) := by
          intro a b
          have hPt : ∀ z0 ∈ K, ∃ (Wx : Set MPt) (Uz : Set (ℂ × ℂ)),
              Wx ∈ 𝓝 (0 : MPt) ∧ IsOpen Uz ∧ z0 ∈ Uz ∧
              ∀ x ∈ Wx, ∀ z ∈ Uz, AtlasIn C1'.O C1'.phi V1 (C1'.Q x a b z) := fun z0 _ => by
            rcases hVsrcNbhd.2 (C1'.Q 0 a b z0) ⟨a, b, z0, rfl⟩ with ⟨⟨i, y0⟩, hSi, hy0V⟩
            rcases hQ1hol a b (0, z0) ⟨mem_of_mem_nhds hW1sn, Set.mem_univ _⟩ with ⟨k, hkEv, hkD⟩
            have hki := (h4hb_same_trans hAt1' (h4hb_same_symm hAt1' (h4hb_in_same_coord hkEv.self_of_nhds)) hSi).1
            have hContK : ContinuousAt (fun p : MPt × (ℂ × ℂ) => atlasCoord C1'.phi (C1'.Q p.1 a b p.2) k) (0, z0) :=
              hkD.continuousAt
            have hJoint : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 ((0 : MPt), z0),
                AtlasInChart C1'.O (C1'.Q p.1 a b p.2) i ∧ atlasCoord C1'.phi (C1'.Q p.1 a b p.2) i ∈ V1 i := by
              have hP1 : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 ((0 : MPt), z0),
                  atlasCoord C1'.phi (C1'.Q p.1 a b p.2) k ∈ C1'.O k i :=
                hContK.preimage_mem_nhds ((hAt1'.2.1 k i).1.mem_nhds hki)
              have hP2 : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 ((0 : MPt), z0),
                  C1'.phi k i (atlasCoord C1'.phi (C1'.Q p.1 a b p.2) k) ∈ V1 i := by
                have hCphi : ContinuousAt (C1'.phi k i) (atlasCoord C1'.phi (C1'.Q 0 a b z0) k) :=
                  (hAt1'.2.2.2.1 k i).continuousOn.continuousAt ((hAt1'.2.1 k i).1.mem_nhds hki)
                have hEq0 : C1'.phi k i (atlasCoord C1'.phi (C1'.Q 0 a b z0) k) = y0 :=
                  (h4hb_same_trans hAt1' (h4hb_same_symm hAt1' (h4hb_in_same_coord hkEv.self_of_nhds)) hSi).2
                exact (ContinuousAt.comp (g := C1'.phi k i)
                  (f := fun p : MPt × (ℂ × ℂ) => atlasCoord C1'.phi (C1'.Q p.1 a b p.2) k)
                  hCphi hContK).preimage_mem_nhds (by dsimp only [Function.comp_apply]; rw [hEq0]; exact (hV1o i).1.mem_nhds hy0V)
              filter_upwards [hkEv, hP1, hP2] with p h1 h2 h3
              have hS : AtlasSame C1'.O C1'.phi (C1'.Q p.1 a b p.2)
                  (i, C1'.phi k i (atlasCoord C1'.phi (C1'.Q p.1 a b p.2) k)) :=
                h4hb_same_trans hAt1' (h4hb_in_same_coord h1)
                  ⟨(h2 : atlasCoord C1'.phi (C1'.Q p.1 a b p.2) k ∈ C1'.O k i), rfl⟩
              have hSc : atlasCoord C1'.phi (C1'.Q p.1 a b p.2) i =
                  C1'.phi k i (atlasCoord C1'.phi (C1'.Q p.1 a b p.2) k) := hS.2
              exact ⟨hS.1, by rw [hSc]; exact h3⟩
            rw [nhds_prod_eq, Filter.eventually_prod_iff] at hJoint
            rcases hJoint with ⟨Px, hPx, Pz, hPz, hProd⟩
            rcases mem_nhds_iff.mp hPz with ⟨Uz, hUzSub, hUzO, hz0Uz⟩
            exact ⟨{x | Px x}, Uz, hPx, hUzO, hz0Uz, fun x hx z hz =>
              let h := hProd hx (hUzSub hz); ⟨(i, atlasCoord C1'.phi (C1'.Q x a b z) i), h4hb_in_same_coord h.1, h.2⟩⟩
          let WxF : ℂ × ℂ → Set MPt := fun z0 => if hz : z0 ∈ K then (hPt z0 hz).choose else Set.univ
          let UzF : ℂ × ℂ → Set (ℂ × ℂ) := fun z0 => if hz : z0 ∈ K then (hPt z0 hz).choose_spec.choose else ∅
          rcases hK.elim_finite_subcover UzF (fun z0 => by
              by_cases hz : z0 ∈ K
              · simp only [UzF, dite_eq_left hz]; exact (hPt z0 hz).choose_spec.choose_spec.2.1
              · simp only [UzF, dite_eq_right hz]; exact isOpen_empty)
            (fun z0 hz0 => Set.mem_iUnion.mpr ⟨z0, by
              simp only [UzF, dite_eq_left hz0]; exact (hPt z0 hz0).choose_spec.choose_spec.2.2.1⟩) with ⟨s, hs⟩
          have hAll : ∀ᶠ x in 𝓝 (0 : MPt), ∀ z0 ∈ s.filter (· ∈ K), x ∈ WxF z0 := by
            rw [Filter.eventually_all_finset]; intro z0 hz0
            have hK0 : z0 ∈ K := (Finset.mem_filter.mp hz0).2
            simp only [WxF, dite_eq_left hK0]; exact (hPt z0 hK0).choose_spec.choose_spec.1
          filter_upwards [hAll] with x hx z hzK
          rcases Set.mem_iUnion₂.mp (hs hzK) with ⟨z0, hz0s, hzUz⟩
          by_cases hz0K : z0 ∈ K
          · have hx0 := hx z0 (Finset.mem_filter.mpr ⟨hz0s, hz0K⟩)
            simp only [WxF, dite_eq_left hz0K] at hx0; simp only [UzF, dite_eq_left hz0K] at hzUz
            exact (hPt z0 hz0K).choose_spec.choose_spec.2.2.2 x hx0 z hzUz
          · simp only [UzF, dite_eq_right hz0K] at hzUz; exact hzUz.elim
        have h4 : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b : Bool, ∀ z ∈ K, AtlasIn C1'.O C1'.phi V1 (C1'.Q x a b z) := by
          rw [Filter.eventually_all]; intro a; rw [Filter.eventually_all]; intro b; exact hAB a b
        filter_upwards [hC1'.1.2.2.2, h4] with x hSkyx hKc a b z
        have hDisk : ∀ (c : Bool) (u : ℂ), ∃ c' w, P1Same c u c' w ∧ w ∈ Metric.closedBall (0 : ℂ) 1 := by
          intro c u; by_cases hu : ‖u‖ ≤ 1
          · exact ⟨c, u, Or.inl ⟨rfl, rfl⟩, by simpa [Metric.mem_closedBall] using hu⟩
          · push Not at hu; have hnz : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; linarith
            exact ⟨!c, u⁻¹, Or.inr ⟨by cases c <;> decide, hnz, rfl⟩,
              by rw [Metric.mem_closedBall, dist_zero_right, norm_inv]; exact inv_le_one_of_one_le₀ hu.le⟩
        rcases hDisk a z.1 with ⟨a1, w1, hp1, hw1⟩; rcases hDisk b z.2 with ⟨b1, w2, hp2, hw2⟩
        rcases hKc a1 b1 (w1, w2) ⟨hw1, hw2⟩ with ⟨p, hps, hpV⟩
        exact ⟨p, h4hb_same_trans hAt1' (hSkyx.1 a b z a1 b1 (w1, w2) ⟨hp1, hp2⟩) hps, hpV⟩
      filter_upwards [hEvV1, hFromC.2.2.2.2.2.2.2.2.2.2.2.2, hArr.2.2.2.2.2.2.2.2.2.2.2.2.2, hEvPhi, hEvN2]
        with x hV1x ⟨r1, r2, hSF⟩ ⟨s1, s2, hSH⟩ hPhix hN2x
      rw [hFromB] at hSF
      refine ⟨fun a z => s1 (r1 a z).1 (r1 a z).2,
        fun b z => s2 (r2 b z).1 (r2 b z).2, fun a b z => ?_⟩
      set a1 := (r1 a z.1).1; set b1 := (r2 b z.2).1; set z1 := ((r1 a z.1).2, (r2 b z.2).2)
      set a2 := (s1 a1 z1.1).1; set b2 := (s2 b1 z1.2).1; set z2 := ((s1 a1 z1.1).2, (s2 b1 z1.2).2)
      rcases hV1x a b z with ⟨p0, hp0s, hp0V⟩
      have hFp0 := hf'Prop p0 hp0V
      have hSf1 : AtlasSame C1.O C1.phi (ref1 p0.1, p0.2) (C1.Q x a1 b1 z1) := by
        have h := h4hb_mapsTo_eval hAt1 hFromC.2.2.2.2.2.1.1 (show p0.2 ∈ h_from1.Vsrc p0.1 by rw [hFromV]; exact hp0V.1.1)
          (h4hb_mapsTo_congr hAt1' hAt1 hp0s (h4hb_same_refl hAt1 ((hAt1.2.1 _ _).2 (h4hb_same_symm hAt1 (hSF a b z).1.choose_spec.2.2).1)) (hSF a b z).1)
        rwa [hFromF] at h
      have hSh1 : AtlasSame C2.O C2.phi (h.f (ref1 p0.1, p0.2)) (C2.Q (h.base x) a2 b2 z2) :=
        h4hb_mapsTo_eval hAt2 hArr.2.2.2.2.2.2.1.1 hp0V.1.2
          (h4hb_mapsTo_congr hAt1 hAt2 (h4hb_same_symm hAt1 hSf1)
            (h4hb_same_refl hAt2 ((hAt2.2.1 _ _).2 (h4hb_same_symm hAt2 (hSH a1 b1 z1).1.choose_spec.2.2).1)) (hSH a1 b1 z1).1)
      rcases (hN2x a2 b2 z2).1 with ⟨bq, hbqIn, hbqSame⟩
      have hMapFinal : AtlasSame C2'.O C2'.phi (f' p0) (C2'.Q (h.base x) a2 b2 z2) :=
        h4hb_same_trans hAt2'
          (h4hb_ref_same_of_toHom hO2 hO2' hToV hToI hToC hFp0.1.1.1.1 (h4hb_in_mem hAt2' hbqIn).2
            (h4hb_same_trans hAt2 (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 hFp0.2) hSh1) (h4hb_same_symm hAt2 hbqSame)))
          (h4hb_same_symm hAt2' (h4hb_in_same_coord hbqIn))
      refine ⟨⟨p0, hp0s, hp0V, hMapFinal⟩, fun i j hi hyV hjF hjQ => ?_⟩
      set y := atlasCoord C1'.phi (C1'.Q x a b z) i
      have hMC := hMatchesComp i y j hyV hjF
      have hFp := hf'Prop (i, y) hyV
      set b0 := (f' (i, y)).1; set w0 := (f' (i, y)).2
      have hS_i : AtlasSame C1.O C1.phi (h_from1.f (i, y)) (C1.Q x a1 b1 z1) :=
        h4hb_mapsTo_eval hAt1 hFromC.2.2.2.2.2.1.1 (show y ∈ h_from1.Vsrc i by rw [hFromV]; exact hyV.1.1)
          (h4hb_mapsTo_congr hAt1' hAt1 (h4hb_in_same_coord hi)
            (h4hb_same_refl hAt1 ((hAt1.2.1 _ _).2 (h4hb_same_symm hAt1 (hSF a b z).1.choose_spec.2.2).1)) (hSF a b z).1)
      have hSi_in : AtlasInChart C1.O (C1.Q x a1 b1 z1) (ref1 i) := by
        rw [hFromF] at hS_i; exact (h4hb_same_symm hAt1 hS_i).1
      have hSi_eq : atlasCoord C1.phi (C1.Q x a1 b1 z1) (ref1 i) = y := by
        rw [hFromF] at hS_i; exact (h4hb_same_symm hAt1 hS_i).2
      have hTau1 := (hSF a b z).2 i (ref1 i) hi (show y ∈ h_from1.Vsrc i by rw [hFromV]; exact hyV.1.1)
        (by rw [hFromF]; exact (h4hb_same_refl hAt1 (p := (ref1 i, y)) ((hRef1.1 i).2.1 hyV.1.1)).1) hSi_in
      rw [h4hb_ref_unit_eq_one_from hO1 hO1' hRef1 hFromV hFromF hFromC hyV.1.1, inv_one, one_mul] at hTau1
      have hS_h : AtlasSame C2.O C2.phi (h.f (ref1 i, y)) (C2.Q (h.base x) a2 b2 z2) :=
        h4hb_mapsTo_eval hAt2 hArr.2.2.2.2.2.2.1.1 hyV.1.2
          (h4hb_mapsTo_congr hAt1 hAt2 (h4hb_same_symm hAt1 (by rwa [hFromF] at hS_i))
            (h4hb_same_refl hAt2 ((hAt2.2.1 _ _).2 (h4hb_same_symm hAt2 (hSH a1 b1 z1).1.choose_spec.2.2).1)) (hSH a1 b1 z1).1)
      have hN2j := (hN2x a2 b2 z2).2 j hjQ
      have hSh_j : AtlasInChart C2.O (C2.Q (h.base x) a2 b2 z2) (ref2 j) := (h4hb_same_symm hAt2 hN2j.1).1
      have hTau2 := (hSH a1 b1 z1).2 (ref1 i) (ref2 j) hSi_in (by rw [hSi_eq]; exact hyV.1.2)
        (by rw [hSi_eq]; exact hMC.1) hSh_j
      rw [hSi_eq] at hTau2
      -- Evaluate hComp.shift i j y via ref1 i, ref2 b0 and use Φ j wj = 0!
      have hTo1_i := h4hb_ref_unit_eq_one_to hO2 hO2' hRef2 hToV hToI hToC hFp.1.1.1.1 hFp.1.1.2
      have hj_t0 : AtlasInChart C2'.O (h_to2.f (ref2 b0, w0)) j :=
        (h4hb_same_trans hAt2' hTo1_i.1 (h4hb_in_same_coord hjF)).1
      have hRu := h4hb_same_refl hAt1 (p := (ref1 i, y)) ((hRef1.1 i).2.1 hyV.1.1)
      have hEfu := h4hb_compAff_eval hC1' hC1 hC2 hArr.2.2.2.2.2.2.1.1
        hFromC.2.2.2.2.2.2.2.2.2.2.2.1 hArr.2.2.2.2.2.2.2.2.2.2.2.2.1 hU12
        (show y ∈ h_from1.Vsrc i by rw [hFromV]; exact hyV.1.1) hyV.1.1
        (by rw [hFromF]; exact hRu.1)
        (by rw [hFromF]; simpa [atlasCoord, hRu.2] using hyV.1.2)
        (by rw [hFromF]; change AtlasInChart C2.O (h.f (ref1 i, C1.phi (ref1 i) (ref1 i) y)) (ref2 b0); rw [hRu.2]; exact hFp.2.1)
      have hF1u : AtlasSame C2.O C2.phi ((h4CompAffHom C1 h_from1 h).f (i, y)) (ref2 b0, w0) := by
        have h1 := hEfu.2.1; rw [hFromF] at h1; simp only [atlasCoord, hRu.2] at h1
        exact h4hb_same_trans hAt2 h1 hFp.2
      have hF1uc : atlasCoord C2.phi ((h4CompAffHom C1 h_from1 h).f (i, y)) (ref2 b0) = w0 := hF1u.2
      have hEgu := h4hb_compAff_eval hC1' hC2 hC2' hToC.2.2.2.2.2.1.1 hCocF1
        hToC.2.2.2.2.2.2.2.2.2.2.2.1 hUT hEfu.1 hyV.1.1 hF1u.1
        (by rw [hF1uc]; exact hFp.1.1.2) (by rw [hF1uc]; exact hj_t0)
      set wj := atlasCoord O2'.phiY (O2'.Q (h.base x) a2 b2 z2) j
      have hwjU : wj ∈ O2'.UY j := (h4hb_in_mem hAt2' hjQ).2
      have hSwj : AtlasSame O2.OY O2.phiY (ref2 j, wj) (ref2 b0, w0) :=
        h4hb_same_trans hAt2 hN2j.1 (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 hS_h) hFp.2)
      have hSwjIn : AtlasInChart O2.OY (ref2 j, wj) (ref2 b0) := hSwj.1
      have hSwjc : O2.phiY (ref2 j) (ref2 b0) wj = w0 := hSwj.2
      have hUTo := h4hb_ref_unit_to_any hO2 hO2' hRef2 hToV hToI hToC hwjU hSwjIn
        (by rw [hSwjc]; exact hFp.1.1.2)
      have hPhi0 := hPhix a2 b2 z2 j hjQ
      rw [hPhiEq j wj (ref2 b0) hwjU hSwjIn (by rw [hSwjc]; exact hFp.1.1.2), hSwjc] at hPhi0
      have hShiftTo : h_to2.shift (ref2 b0) j w0 = O2.u1Shift (ref2 b0) (ref2 j) w0 := sub_eq_zero.mp hPhi0
      have hUnitTo : h_to2.unit (ref2 b0) j w0 = O2.cY (ref2 b0) (ref2 j) w0 := by
        simpa [hSwjc] using hUTo.2
      have hCocH := hArr.2.2.2.2.2.2.2.2.2.2.2.2.1 (ref1 i) (ref1 i) (ref2 b0) (ref2 j) y y
        hyV.1.2 hyV.1.2 (h4hb_same_refl hAt1 (p := (ref1 i, y)) ((hRef1.1 i).2.1 hyV.1.1)) hFp.2.1 hMC.1
      have hFpc : atlasCoord C2.phi (h.f (ref1 i, y)) (ref2 b0) = w0 := hFp.2.2
      dsimp only at hCocH
      rw [hFpc, hC1.1.2.1.1.2.1 (ref1 i) y ((hRef1.1 i).2.1 hyV.1.1), mul_one,
        hC1.2.2.2.1.2.1 (ref1 i) y ((hRef1.1 i).2.1 hyV.1.1), mul_zero, zero_add] at hCocH
      dsimp only [C2, opToCalibratedAffine] at hCocH
      have hGu := hEgu.2.2.1; have hGs := hEgu.2.2.2
      rw [hF1uc] at hGu hGs
      have hFu := hEfu.2.2.1; have hFs := hEfu.2.2.2
      rw [hFromF] at hFu hFs
      simp only [atlasCoord, hRu.2, h4hb_ref_unit_eq_one_from hO1 hO1' hRef1 hFromV hFromF hFromC hyV.1.1, mul_one] at hFu hFs
      dsimp only [C1, C2, opToCalibratedAffine, id, a1, b1, z1, a2, b2, z2] at hTau1 hTau2
      change O2'.tau (h.base x) a2 b2 z2 j = (h.unit (ref1 i) (ref2 j) y)⁻¹ * O1'.tau x a b z i + hComp.shift i j y
      rw [hN2j.2, hTau2, hGs, hFs, hShiftTo, hUnitTo, hCocH.2, hTau1]
      have hU : h.unit (ref1 i) (ref2 j) y = O2.cY (ref2 b0) (ref2 j) w0 * h.unit (ref1 i) (ref2 b0) y := hCocH.1
      rw [hU, mul_inv]; dsimp only [y, C1', opToCalibratedAffine]; ring
  have hGermEq : CalibratedAffineComparisonGermEq C1' C2' h' hComp := by
    refine h4hb_germEq_of_eval hC1' hC2'
      (Eventually.of_forall fun x => by simp [h', hComp, h4CompAffHom, hFromB, hToB])
      hVsrcNbhd hf'Map.1 hRComp hArr'.2.2.2.2.2.2.2.2.2.2.2.2.1 hCocComp hUComp fun a y hy => ?_
    rcases hf'Map.2 (a, y) hy with ⟨b0, hb0Ev, _⟩
    have hMC0 := hMatchesComp a y b0 hy hb0Ev.self_of_nhds
    refine ⟨hy, hMC0.2.2.1, h4hb_same_symm hAt2' hMC0.2.2.2.1, fun b hb => ?_⟩
    have hMC := hMatchesComp a y b hy hb
    exact ⟨hMC.2.2.2.2.1.symm, hMC.2.2.2.2.2.symm⟩
  exact ⟨h', rfl, fun _ _ hy => hy.1, fun _ _ hw => hw.1.1,
    fun a y hy => (hf'Prop (a, y) hy).2, fun b w hw => (hg'Prop (b, w) hw).2,
    hfg'Proj, fun _ _ => rfl, hArr', hAllSrc, hAllTgt, hGermEq⟩


/-! ### 4. Main Proof (Helper 1D2b-a1) -/

theorem S_h_4c2c_aff_germ_cancellation_and_restriction_v1_v1
    (hTwoWay : T_h_4c2c_two_way_atlas_graph_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1) :
    T_h_4c2c_aff_germ_cancellation_and_restriction_v1 := by
  refine ⟨fun hO hO1 hO2 h1 h2 => h4hb_ref_trans hO hO1 hO2 h1 h2,
    ⟨fun hC1 hC2 hV hCoc => h4hb_affGerm_refl hC1 hC2 hV hCoc,
     fun hC1 hU2 hEq => h4hb_affGerm_symm hC1 hU2 hEq,
     fun hC1 hC2 hR2 hU3 h12 h23 => h4hb_affGerm_trans hC1 hC2 hR2 hU3 h12 h23⟩,
    fun hC1 hC2 hC3 hB12c hB120 hV12 hV12p hV23 hV23p hM12 hM12p hM23 hM23p hSky12 hU12 hU12p hU23 hU23p
      hCoc12 hCoc12p hCoc23 hCoc23p hEq12 hEq23 =>
      h4hb_compAff_germ_congr hC1 hC2 hC3 hB12c hB120 hV12 hV12p hV23 hV23p hM12 hM12p hM23 hM23p
        hSky12 hU12 hU12p hU23 hU23p hCoc12 hCoc12p hCoc23 hCoc23p hEq12 hEq23,
    ⟨fun hC1 hC2 hC3 hC4 h12 h23 h34 => h4hb_compAff_assoc_phys hC1 hC2 hC3 hC4 h12 h23 h34,
     fun hC1 hC2 hp => h4hb_compAff_idL_phys hC1 hC2 hp,
     fun hC1 hC2 hC3 hB12 h12c h23p hInv12 hInv23 =>
       h4hb_comp_fixed_phys hC1 hC2 hC3 hB12 h12c h23p hInv12 hInv23,
     fun hC1 hC2 hC3 hB23 hV12 hV12p hM12 hM12p hM23 hV23o hSky12 hCov23 hU12 hU12p hU23
       hCoc12 hCoc12p hCoc23 hEq12 =>
       h4hb_compAff_right_congr_moving hC1 hC2 hC3 hB23 hV12 hV12p hM12 hM12p hM23 hV23o hSky12 hCov23
         hU12 hU12p hU23 hCoc12 hCoc12p hCoc23 hEq12,
     ?_⟩,
    fun hO1 hO2 hO1p hO2p hRef1 hFromB hFromV hFromF hFromC hToB hToV hToI hToC hToCov hp1 hp2 hEq =>
      h4hb_affGerm_cancel_refinement hO1 hO2 hO1p hO2p hRef1 hFromB hFromV hFromF hFromC hToB hToV hToI hToC
        hToCov hp1 hp2 hEq,
    ⟨fun hO hOp hRef hV hf hComp => h4hb_ref_unit_eq_one_from hO hOp hRef hV hf hComp,
     fun hO hOp hRef hV hfInv hComp => h4hb_ref_unit_eq_one_to hO hOp hRef hV hfInv hComp,
     fun hO hOp hRef hV hfInv hComp => h4hb_ref_unit_to_any hO hOp hRef hV hfInv hComp,
     fun hO hOp hRef hSky hSkyp hNear hToV hToI hToC =>
       h4hb_ref_shift_zero_at_sky hC2a hO hOp hRef hSky hSkyp hNear hToV hToI hToC,
     fun hO hSky => h4hb_sky_submersion_nbhd hC2a hO hSky⟩,
    fun hO1 hO2 hO1p hO2p hRef1 hRef2 hSky2 hSky1p hSky2p hNear1 hNear2 hFromB hFromV hFromF hFromC
      hToB hToV hToI hToC hToCov hArr hSrcCov hTgtCov hInvSky =>
      h4hb_restrict_affHom hTwoWay hC2a hO1 hO2 hO1p hO2p hRef1 hRef2 hSky2 hSky1p hSky2p hNear1 hNear2
        hFromB hFromV hFromF hFromC hToB hToV hToI hToC hToCov hArr hSrcCov hTgtCov hInvSky⟩
  intro Lam ι₁ ι₂ ι₃ O1 O2 O3 rho2 rho3 E2 E3 phi2 psi2 phi3 psi3 C1 C2 C3 hO1 hO2 hO3
    h12 h12p h23 h23p s12 s12p s23 s23p hp12 hp12p hp23 hp23p h12_0 hEq12 hEq23
  have hSky12 : ∀ a b z, ∃ a' b' z', AtlasMapsTo C1.O C1.phi C2.O C2.phi h12.Vsrc h12.f
      (C1.Q 0 a b z) (C2.Q 0 a' b' z') := by
    rcases hp12.2.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨r1, r2, hS⟩
    rw [h12_0] at hS
    exact fun a b z => ⟨(r1 a z.1).1, (r2 b z.2).1, ((r1 a z.1).2, (r2 b z.2).2), (hS a b z).1⟩
  refine ⟨h4hb_compAff_germ_congr (h4hb_cal hO1) (h4hb_cal hO2) (h4hb_cal hO3)
    hp12.1.continuousAt h12_0 hp12.2.2.2.2.1 hp12p.2.2.2.2.1 hp23.2.2.2.2.1 hp23p.2.2.2.2.1
    hp12.2.2.2.2.2.2.1 hp12p.2.2.2.2.2.2.1 hp23.2.2.2.2.2.2.1 hp23p.2.2.2.2.2.2.1
    hSky12
    (fun i y j a b => (hp12.2.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1)
    (fun i y j a b => (hp12p.2.2.2.2.2.2.2.2.2.2.2.1 i y j a b).1)
    (fun j w k a b => (hp23.2.2.2.2.2.2.2.2.2.2.2.1 j w k a b).1)
    (fun j w k a b => (hp23p.2.2.2.2.2.2.2.2.2.2.2.1 j w k a b).1)
    hp12.2.2.2.2.2.2.2.2.2.2.2.2.1 hp12p.2.2.2.2.2.2.2.2.2.2.2.2.1
    hp23.2.2.2.2.2.2.2.2.2.2.2.2.1 hp23p.2.2.2.2.2.2.2.2.2.2.2.2.1
    hEq12.1 hEq23.1, by show s23 * s12 = s23p * s12p; exact congrArg₂ (· * ·) hEq23.2 hEq12.2⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
