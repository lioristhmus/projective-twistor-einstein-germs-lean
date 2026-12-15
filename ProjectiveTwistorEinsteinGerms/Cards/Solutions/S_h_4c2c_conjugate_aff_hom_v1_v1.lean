module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_conjugate_aff_hom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_aff_germ_cancellation_and_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_cover_and_anchor_v1
import Mathlib.Tactic.FinCases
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

/-! ### 1. Verified Projection, Atlas, Phase, and Affine-Composition Helpers -/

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

private lemma h4hb_recovers (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4hb_c2p_p2c {q : F1PhasePt} (hq : q.2 0 ≠ 0) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i <;> rfl
  · fin_cases i
    · rfl
    · exact mul_div_cancel₀ _ hq
    · exact mul_div_cancel₀ _ hq

private lemma h4hb_symp_p2c {Φ : P9Pt → P9Pt} {c : P9Pt → ℂ} {q : F1PhasePt}
    (hc : c (f1PhaseToContact q) ≠ 0) (hq : q.2 0 ≠ 0) :
    f1PhaseToContact (f1ContactSymplect Φ c q) = Φ (f1PhaseToContact q) := by
  simpa [f1ContactSymplect] using h4hb_recovers (Φ (f1PhaseToContact q)) (mul_ne_zero (inv_ne_zero hc) hq)

private lemma h4hb_symp_inv {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) {i j : ι} {q : F1PhasePt} (hq : q ∈ O.OOp i j) :
    f1ContactSymplect (O.phiY j i) (O.cY j i) (f1ContactSymplect (O.phiY i j) (O.cY i j) q) = q := by
  have hAt := h4hb_at hO; have hLb := h4hb_lb hO
  have hq0 : q.2 0 ≠ 0 := (h4hb_uop hO i).1 ((hO.1.2.1 i j).2.2 hq)
  have hy : f1PhaseToContact q ∈ O.OY i j := (h4hb_oop hO i j).1 hq
  have hc1 := h4hb_c_ne hAt hLb hy
  have hP2C := h4hb_symp_p2c (Φ := O.phiY i j) hc1 hq0
  have hCyc : O.cY j i (O.phiY i j (f1PhaseToContact q)) * O.cY i j (f1PhaseToContact q) = 1 := by
    have h := hLb.2.2 i j i (f1PhaseToContact q) hy (hAt.2.2.2.2.1 i j hy)
    rwa [hLb.2.1 i _ ((hAt.2.1 i j).2 hy)] at h
  have hScale : (O.cY j i (O.phiY i j (f1PhaseToContact q)))⁻¹ * ((O.cY i j (f1PhaseToContact q))⁻¹ * q.2 0) = q.2 0 := by
    rw [← mul_assoc, ← mul_inv, hCyc, inv_one, one_mul]
  change f1ContactToPhase (O.phiY j i (f1PhaseToContact (f1ContactSymplect (O.phiY i j) (O.cY i j) q)))
      ((O.cY j i (f1PhaseToContact (f1ContactSymplect (O.phiY i j) (O.cY i j) q)))⁻¹ *
        ((O.cY i j (f1PhaseToContact q))⁻¹ * q.2 0)) = q
  rw [hP2C, hAt.2.2.2.2.2.1 i j _ hy, hScale]
  exact h4hb_c2p_p2c hq0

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
    have hyU : y ∈ C1.U i := (hW.1 i).2 hy
    have hc1 := hCoc1 i i j k y y hy1 hy1 (h4hb_same_refl hC1.1.1 hyU) hj1 hk1
    have hc2 := hCoc2 i i j k y y hy2 hy2 (h4hb_same_refl hC1.1.1 hyU) hj2 hk2
    rw [hC1.1.2.1.1.2.1 i y hyU, mul_one, hC1.2.2.2.1.2.1 i y hyU, mul_zero, zero_add] at hc1 hc2
    rw [hEqJ] at hc2
    exact ⟨by rw [hc1.1, hc2.1, hu], by rw [hc1.2, hc2.2, hs]⟩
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

/-! ### 2. Sub-Lemma 1: Construction & Physical Arrow Verification (`h4hb_c2_conj_arrow`) -/

private lemma h4hb_c2_conj_arrow {Lam : ℂ} {ι κ γ δ : Type} {m n : ℕ}
    [Fintype γ] [Fintype δ]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1_B : IndependentOperatorTuple γ} {O2_B : IndependentOperatorTuple δ}
    {O1_C : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {r1B : γ → ι} {r2B : δ → κ} {r1C : Fin m → ι} {r2C : Fin n → κ}
    {p1B : Fin m → γ} {p2B : Fin n → δ}
    {h_from1B : CalibratedAffineHom γ ι} {h_to2B : CalibratedAffineHom κ δ}
    {h_from1C : CalibratedAffineHom (Fin m) ι} {h_to2C : CalibratedAffineHom κ (Fin n)}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {c2 : OpPhysicalComparison γ δ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1B : IsIndependentOperatorObjectV2 Lam O1_B) (hO2B : IsIndependentOperatorObjectV2 Lam O2_B)
    (hO1C : IsIndependentOperatorObjectV2 Lam O1_C) (hO2C : IsIndependentOperatorObjectV2 Lam O2_C)
    (hRef1B : IsOpFiniteRefinementV2 O1 O1_B r1B) (hRef2B : IsOpFiniteRefinementV2 O2 O2_B r2B)
    (hRef1C : IsOpFiniteRefinementV2 O1 O1_C r1C) (hRef2C : IsOpFiniteRefinementV2 O2 O2_C r2C)
    (hNear2B : h4IsOpRefinementNear O2 O2_B r2B (c2.affHom.base 0))
    (hNear2C : h4IsOpRefinementNear O2 O2_C r2C (c2.affHom.base 0))
    (hMov2 : ∀ᶠ x in 𝓝 (c2.affHom.base 0), h4MovingAffineClockAtV1 O2 x)
    (hFrom1BV : h_from1B.Vsrc = O1_B.UY) (hFrom1BF : h_from1B.f = fun p => (r1B p.1, p.2))
    (hFrom1BC : IsCalibratedAffineComparison (opToCalibratedAffine O1_B) (opToCalibratedAffine O1) h_from1B)
    (hTo2BV : h_to2B.Vtgt = O2_B.UY) (hTo2BI : h_to2B.fInv = fun p => (r2B p.1, p.2))
    (hTo2BC : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2_B) h_to2B)
    (hFrom1CV : h_from1C.Vsrc = O1_C.UY) (hFrom1CF : h_from1C.f = fun p => (r1C p.1, p.2))
    (hFrom1CC : IsCalibratedAffineComparison (opToCalibratedAffine O1_C) (opToCalibratedAffine O1) h_from1C)
    (hTo2CV : h_to2C.Vtgt = O2_C.UY) (hTo2CI : h_to2C.fInv = fun p => (r2C p.1, p.2))
    (hTo2CC : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2_C) h_to2C)
    (hArr2 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_B) (opToCalibratedAffine O2_B) rho E phi psi c2.affHom c2.spin)
    (hInv2 : ∀ a b z, ∃ a' b' z', AtlasMapsTo O2_B.OY O2_B.phiY O1_B.OY O1_B.phiY c2.affHom.Vtgt c2.affHom.fInv
      (O2_B.Q (c2.affHom.base 0) a b z) (O1_B.Q 0 a' b' z'))
    (hO1C_sub : ∀ a, O1_C.UY a ⊆ O1.OY (r1C a) (r1B (p1B a)) ∧
      Set.MapsTo (O1.phiY (r1C a) (r1B (p1B a))) (O1_C.UY a) (O1_B.UY (p1B a) ∩ c2.affHom.Vsrc (p1B a)))
    (hO2C_sub : ∀ b, O2_C.UY b ⊆ O2.OY (r2C b) (r2B (p2B b)) ∧
      Set.MapsTo (O2.phiY (r2C b) (r2B (p2B b))) (O2_C.UY b) (O2_B.UY (p2B b)))
    (hO1C_toB : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z u, AtlasInChart O1_C.OY (O1_C.Q x a b z) u →
      AtlasInChart O1_B.OY (O1_B.Q x a b z) (p1B u))
    (hO2C_toB : ∀ᶠ x in 𝓝 (c2.affHom.base 0), ∀ a b z v, AtlasInChart O2_C.OY (O2_C.Q x a b z) v →
      AtlasInChart O2_B.OY (O2_B.Q x a b z) (p2B v))
    (hO2B_tgt : ∀ a b z j, AtlasInChart O2_B.OY (O2_B.Q (c2.affHom.base 0) a b z) j →
      atlasCoord O2_B.phiY (O2_B.Q (c2.affHom.base 0) a b z) j ∈ c2.affHom.Vtgt j) :
    let x2 := c2.affHom.base 0
    ∃ h' : CalibratedAffineHom (Fin m) (Fin n),
      h'.base = c2.affHom.base ∧
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C) rho E phi psi h' c2.spin ∧
      (∀ a b z u, AtlasInChart O1_C.OY (O1_C.Q 0 a b z) u → atlasCoord O1_C.phiY (O1_C.Q 0 a b z) u ∈ h'.Vsrc u) ∧
      (∀ a b z v, AtlasInChart O2_C.OY (O2_C.Q x2 a b z) v → atlasCoord O2_C.phiY (O2_C.Q x2 a b z) v ∈ h'.Vtgt v) ∧
      (∀ u v y, y ∈ h'.Vsrc u → AtlasInChart O2_C.OY (h'.f (u, y)) v →
        let y1B := O1.phiY (r1C u) (r1B (p1B u)) y
        AtlasInChart O2_B.OY (c2.affHom.f (p1B u, y1B)) (p2B v) ∧
        let y2B := atlasCoord O2_B.phiY (c2.affHom.f (p1B u, y1B)) (p2B v)
        atlasCoord O2_C.phiY (h'.f (u, y)) v = O2.phiY (r2B (p2B v)) (r2C v) y2B ∧
        h'.unit u v y = O2.cY (r2B (p2B v)) (r2C v) y2B * c2.affHom.unit (p1B u) (p2B v) y1B * O1.cY (r1C u) (r1B (p1B u)) y ∧
        h'.shift u v y = (O2.cY (r2B (p2B v)) (r2C v) y2B)⁻¹ *
          ((c2.affHom.unit (p1B u) (p2B v) y1B)⁻¹ * O1.u1Shift (r1C u) (r1B (p1B u)) y +
            c2.affHom.shift (p1B u) (p2B v) y1B) +
          O2.u1Shift (r2B (p2B v)) (r2C v) y2B ∧
        y2B = O2.phiY (r2C v) (r2B (p2B v)) (atlasCoord O2_C.phiY (h'.f (u, y)) v)) ∧
      (∀ u v y2, y2 ∈ h'.Vtgt v → AtlasInChart O1_C.OY (h'.fInv (v, y2)) u →
        let y2B := O2.phiY (r2C v) (r2B (p2B v)) y2
        y2B ∈ c2.affHom.Vtgt (p2B v) ∧ AtlasInChart O1_B.OY (c2.affHom.fInv (p2B v, y2B)) (p1B u) ∧
        atlasCoord O1_C.phiY (h'.fInv (v, y2)) u =
          O1.phiY (r1B (p1B u)) (r1C u) (atlasCoord O1_B.phiY (c2.affHom.fInv (p2B v, y2B)) (p1B u)) ∧
        atlasCoord O1_C.phiY (h'.fInv (v, y2)) u ∈ h'.Vsrc u ∧
        AtlasSame O1_B.OY O1_B.phiY (c2.affHom.fInv (p2B v, y2B))
          (p1B u, O1.phiY (r1C u) (r1B (p1B u)) (atlasCoord O1_C.phiY (h'.fInv (v, y2)) u))) := by
  intro x2
  have hAt1 := h4hb_at hO1; have hAt2 := h4hb_at hO2
  have hAt1B := h4hb_at hO1B; have hAt2B := h4hb_at hO2B
  have hAt1C := h4hb_at hO1C; have hAt2C := h4hb_at hO2C
  have hLb1 := h4hb_lb hO1; have hLb2 := h4hb_lb hO2
  let Φ1 : Fin m → P9Pt → P9Pt := fun u => O1.phiY (r1C u) (r1B (p1B u))
  let Φ2 : Fin n → P9Pt → P9Pt := fun v => O2.phiY (r2C v) (r2B (p2B v))
  let W1 : Fin m → Set P9Pt := O1_C.UY
  let W2 : Fin n → Set P9Pt := fun v => O2_C.UY v ∩ (Φ2 v ⁻¹' c2.affHom.Vtgt (p2B v))
  have hW1o : ∀ u, IsOpen (W1 u) := hAt1C.1
  have hW2o : ∀ v, IsOpen (W2 v) := fun v =>
    ((hAt2.2.2.2.1 (r2C v) (r2B (p2B v))).continuousOn.mono (hO2C_sub v).1).isOpen_inter_preimage
      (hAt2C.1 v) (hArr2.2.2.2.2.2.1.1 (p2B v)).1
  have hDet1C : ∀ u1 u2 y1 y2, y1 ∈ W1 u1 → y2 ∈ W1 u2 →
      AtlasSame O1_B.OY O1_B.phiY (p1B u1, Φ1 u1 y1) (p1B u2, Φ1 u2 y2) →
      AtlasSame O1_C.OY O1_C.phiY (u1, y1) (u2, y2) := by
    intro u1 u2 y1 y2 hy1 hy2 hS
    have hSO : AtlasSame O1.OY O1.phiY (r1B (p1B u1), Φ1 u1 y1) (r1B (p1B u2), Φ1 u2 y2) :=
      ⟨(hRef1B.2.1 _ _).1 hS.1, by rw [← (hRef1B.2.2.2.2.2.2.1 _ _ _ hS.1).1]; exact hS.2⟩
    have hS1 : AtlasSame O1.OY O1.phiY (r1C u1, y1) (r1B (p1B u1), Φ1 u1 y1) := ⟨(hO1C_sub u1).1 hy1, rfl⟩
    have hS2 : AtlasSame O1.OY O1.phiY (r1C u2, y2) (r1B (p1B u2), Φ1 u2 y2) := ⟨(hO1C_sub u2).1 hy2, rfl⟩
    have h1 := h4hb_same_trans hAt1 hS1 (h4hb_same_trans hAt1 hSO (h4hb_same_symm hAt1 hS2))
    exact h4hb_ref_same_of_fromHom hO1 hO1C hFrom1CV hFrom1CF hFrom1CC hy1 hy2 h1
  have hDet2C : ∀ v1 v2 y1 y2, y1 ∈ O2_C.UY v1 → y2 ∈ O2_C.UY v2 →
      AtlasSame O2_B.OY O2_B.phiY (p2B v1, Φ2 v1 y1) (p2B v2, Φ2 v2 y2) →
      AtlasSame O2_C.OY O2_C.phiY (v1, y1) (v2, y2) := by
    intro v1 v2 y1 y2 hy1 hy2 hS
    have hSO : AtlasSame O2.OY O2.phiY (r2B (p2B v1), Φ2 v1 y1) (r2B (p2B v2), Φ2 v2 y2) :=
      ⟨(hRef2B.2.1 _ _).1 hS.1, by rw [← (hRef2B.2.2.2.2.2.2.1 _ _ _ hS.1).1]; exact hS.2⟩
    have hS1 : AtlasSame O2.OY O2.phiY (r2C v1, y1) (r2B (p2B v1), Φ2 v1 y1) := ⟨(hO2C_sub v1).1 hy1, rfl⟩
    have hS2 : AtlasSame O2.OY O2.phiY (r2C v2, y2) (r2B (p2B v2), Φ2 v2 y2) := ⟨(hO2C_sub v2).1 hy2, rfl⟩
    have h1 := h4hb_same_trans hAt2 hS1 (h4hb_same_trans hAt2 hSO (h4hb_same_symm hAt2 hS2))
    exact h4hb_ref_same_of_toHom hO2 hO2C hTo2CV hTo2CI hTo2CC hy1 hy2 h1
  have hTo1B_same : ∀ u1 u2 y1 y2, AtlasSame O1_C.OY O1_C.phiY (u1, y1) (u2, y2) →
      AtlasSame O1_B.OY O1_B.phiY (p1B u1, Φ1 u1 y1) (p1B u2, Φ1 u2 y2) := by
    intro u1 u2 y1 y2 hS
    have hy1 := (hAt1C.2.1 u1 u2).2 hS.1; have hy2 := hS.2 ▸ (hAt1C.2.1 u2 u1).2 (hAt1C.2.2.2.2.1 u1 u2 hS.1)
    have hSO : AtlasSame O1.OY O1.phiY (r1C u1, y1) (r1C u2, y2) :=
      ⟨(hRef1C.2.1 _ _).1 hS.1, by rw [← (hRef1C.2.2.2.2.2.2.1 _ _ _ hS.1).1]; exact hS.2⟩
    have hS1 : AtlasSame O1.OY O1.phiY (r1C u1, y1) (r1B (p1B u1), Φ1 u1 y1) := ⟨(hO1C_sub u1).1 hy1, rfl⟩
    have hS2 : AtlasSame O1.OY O1.phiY (r1C u2, y2) (r1B (p1B u2), Φ1 u2 y2) := ⟨(hO1C_sub u2).1 hy2, rfl⟩
    have hSB := h4hb_same_trans hAt1 (h4hb_same_symm hAt1 hS1) (h4hb_same_trans hAt1 hSO hS2)
    exact h4hb_ref_same_of_fromHom hO1 hO1B hFrom1BV hFrom1BF hFrom1BC
      ((hO1C_sub u1).2 hy1).1 ((hO1C_sub u2).2 hy2).1 hSB
  have hTo2B_same : ∀ v1 v2 y1 y2, AtlasSame O2_C.OY O2_C.phiY (v1, y1) (v2, y2) →
      AtlasSame O2_B.OY O2_B.phiY (p2B v1, Φ2 v1 y1) (p2B v2, Φ2 v2 y2) := by
    intro v1 v2 y1 y2 hS
    have hy1 := (hAt2C.2.1 v1 v2).2 hS.1; have hy2 := hS.2 ▸ (hAt2C.2.1 v2 v1).2 (hAt2C.2.2.2.2.1 v1 v2 hS.1)
    have hSO : AtlasSame O2.OY O2.phiY (r2C v1, y1) (r2C v2, y2) :=
      ⟨(hRef2C.2.1 _ _).1 hS.1, by rw [← (hRef2C.2.2.2.2.2.2.1 _ _ _ hS.1).1]; exact hS.2⟩
    have hS1 : AtlasSame O2.OY O2.phiY (r2C v1, y1) (r2B (p2B v1), Φ2 v1 y1) := ⟨(hO2C_sub v1).1 hy1, rfl⟩
    have hS2 : AtlasSame O2.OY O2.phiY (r2C v2, y2) (r2B (p2B v2), Φ2 v2 y2) := ⟨(hO2C_sub v2).1 hy2, rfl⟩
    have hSB := h4hb_same_trans hAt2 (h4hb_same_symm hAt2 hS1) (h4hb_same_trans hAt2 hSO hS2)
    exact h4hb_ref_same_of_toHom hO2 hO2B hTo2BV hTo2BI hTo2BC
      ((hO2C_sub v1).2 hy1) ((hO2C_sub v2).2 hy2) hSB
  let V1 : Fin m → Set P9Pt := fun u => {y ∈ W1 u | ∃ v : Fin n, ∃ y2 ∈ W2 v,
    AtlasSame O2_B.OY O2_B.phiY (c2.affHom.f (p1B u, Φ1 u y)) (p2B v, Φ2 v y2)}
  let V2 : Fin n → Set P9Pt := fun v => {y2 ∈ W2 v | ∃ u : Fin m, ∃ y ∈ W1 u,
    AtlasSame O1_B.OY O1_B.phiY (c2.affHom.fInv (p2B v, Φ2 v y2)) (p1B u, Φ1 u y)}
  have hnPos : 0 < n := Nat.pos_of_ne_zero fun hn0 => by
    rcases (hNear2C.self_of_nhds.1 false false (0, 0)).1 with ⟨v, _, _⟩
    exact absurd v.isLt (by omega)
  have hmPos : 0 < m := Nat.pos_of_ne_zero fun hm0 => by
    rcases (hRef1C.2.2.2.2.1.self_of_nhds false false (0, 0)).1 with ⟨u, _, _⟩
    exact absurd u.isLt (by omega)
  let f' : Fin m × P9Pt → Fin n × P9Pt := fun p =>
    if h : p.2 ∈ V1 p.1 then (h.2.choose, h.2.choose_spec.choose) else (⟨0, hnPos⟩, 0)
  let g' : Fin n × P9Pt → Fin m × P9Pt := fun q =>
    if h : q.2 ∈ V2 q.1 then (h.2.choose, h.2.choose_spec.choose) else (⟨0, hmPos⟩, 0)
  have hf'Spec : ∀ u y (hy : y ∈ V1 u), (f' (u, y)).2 ∈ W2 (f' (u, y)).1 ∧
      AtlasSame O2_B.OY O2_B.phiY (c2.affHom.f (p1B u, Φ1 u y)) (p2B (f' (u, y)).1, Φ2 (f' (u, y)).1 (f' (u, y)).2) := by
    intro u y hy; simp only [f', dite_eq_left hy]; exact hy.2.choose_spec.choose_spec
  have hg'Spec : ∀ v y2 (hy2 : y2 ∈ V2 v), (g' (v, y2)).2 ∈ W1 (g' (v, y2)).1 ∧
      AtlasSame O1_B.OY O1_B.phiY (c2.affHom.fInv (p2B v, Φ2 v y2)) (p1B (g' (v, y2)).1, Φ1 (g' (v, y2)).1 (g' (v, y2)).2) := by
    intro v y2 hy2; simp only [g', dite_eq_left hy2]; exact hy2.2.choose_spec.choose_spec
  have hf'Coord : ∀ u y v, y ∈ V1 u → AtlasInChart O2_C.OY (f' (u, y)) v →
      AtlasInChart O2_B.OY (c2.affHom.f (p1B u, Φ1 u y)) (p2B v) ∧
      atlasCoord O2_C.phiY (f' (u, y)) v = O2.phiY (r2B (p2B v)) (r2C v) (atlasCoord O2_B.phiY (c2.affHom.f (p1B u, Φ1 u y)) (p2B v)) := by
    intro u y v hy hv
    have hS3 := h4hb_same_trans hAt2B (hf'Spec u y hy).2 (hTo2B_same _ _ _ _ (h4hb_in_same_coord hv))
    have hvU : atlasCoord O2_C.phiY (f' (u, y)) v ∈ O2_C.UY v := (h4hb_in_mem hAt2C hv).2
    have hInv := hAt2.2.2.2.2.2.1 (r2C v) (r2B (p2B v)) _ ((hO2C_sub v).1 hvU)
    have hEq : atlasCoord O2_B.phiY (c2.affHom.f (p1B u, Φ1 u y)) (p2B v) =
        O2.phiY (r2C v) (r2B (p2B v)) (atlasCoord O2_C.phiY (f' (u, y)) v) := hS3.2
    exact ⟨hS3.1, by rw [hEq]; exact hInv.symm⟩
  have hg'Coord : ∀ v y2 u, y2 ∈ V2 v → AtlasInChart O1_C.OY (g' (v, y2)) u →
      AtlasInChart O1_B.OY (c2.affHom.fInv (p2B v, Φ2 v y2)) (p1B u) ∧
      atlasCoord O1_C.phiY (g' (v, y2)) u = O1.phiY (r1B (p1B u)) (r1C u) (atlasCoord O1_B.phiY (c2.affHom.fInv (p2B v, Φ2 v y2)) (p1B u)) := by
    intro v y2 u hy2 hu
    have hS3 := h4hb_same_trans hAt1B (hg'Spec v y2 hy2).2 (hTo1B_same _ _ _ _ (h4hb_in_same_coord hu))
    have huU : atlasCoord O1_C.phiY (g' (v, y2)) u ∈ O1_C.UY u := (h4hb_in_mem hAt1C hu).2
    have hInv := hAt1.2.2.2.2.2.1 (r1C u) (r1B (p1B u)) _ ((hO1C_sub u).1 huU)
    have hEq : atlasCoord O1_B.phiY (c2.affHom.fInv (p2B v, Φ2 v y2)) (p1B u) =
        O1.phiY (r1C u) (r1B (p1B u)) (atlasCoord O1_C.phiY (g' (v, y2)) u) := hS3.2
    exact ⟨hS3.1, by rw [hEq]; exact hInv.symm⟩
  have hV1o : ∀ u, IsOpen (V1 u) := fun u => isOpen_iff_mem_nhds.mpr fun y0 hy0 => by
    rcases hy0 with ⟨hy0W1, v, y20, hy20W2, hS0⟩
    have hOp1 := (h4hb_open_atlasIn hAt2B (fun i => (hArr2.2.2.2.2.1.1 i).1) hArr2.2.2.2.2.2.2.1 (p1B u) (p2B v)).1
    have hPhi1C : ContinuousAt (Φ1 u) y0 :=
      (hAt1.2.2.2.1 (r1C u) (r1B (p1B u))).continuousOn.continuousAt ((hAt1.2.1 _ _).1.mem_nhds ((hO1C_sub u).1 hy0W1))
    have hF2C : ContinuousAt (fun y => atlasCoord O2_B.phiY (c2.affHom.f (p1B u, Φ1 u y)) (p2B v)) y0 :=
      (h4hb_diff_atlasCoord hAt2B hArr2.2.2.2.2.2.2.1 ((hO1C_sub u).2 hy0W1).2 hS0.1).continuousAt.comp hPhi1C
    have hIn20 : Φ2 v y20 ∈ O2.OY (r2B (p2B v)) (r2C v) := hAt2.2.2.2.2.1 (r2C v) (r2B (p2B v)) ((hO2C_sub v).1 hy20W2.1)
    have hS0eq : atlasCoord O2_B.phiY (c2.affHom.f (p1B u, Φ1 u y0)) (p2B v) = Φ2 v y20 := hS0.2
    have hPhi2InvC : ContinuousAt (O2.phiY (r2B (p2B v)) (r2C v)) (atlasCoord O2_B.phiY (c2.affHom.f (p1B u, Φ1 u y0)) (p2B v)) := by
      rw [hS0eq]; exact (hAt2.2.2.2.1 (r2B (p2B v)) (r2C v)).continuousOn.continuousAt ((hAt2.2.1 _ _).1.mem_nhds hIn20)
    have hComp2 : ContinuousAt (fun y => O2.phiY (r2B (p2B v)) (r2C v)
        (atlasCoord O2_B.phiY (c2.affHom.f (p1B u, Φ1 u y)) (p2B v))) y0 :=
      ContinuousAt.comp (g := O2.phiY (r2B (p2B v)) (r2C v))
        (f := fun y => atlasCoord O2_B.phiY (c2.affHom.f (p1B u, Φ1 u y)) (p2B v)) hPhi2InvC hF2C
    have hInv0 : O2.phiY (r2B (p2B v)) (r2C v) (atlasCoord O2_B.phiY (c2.affHom.f (p1B u, Φ1 u y0)) (p2B v)) = y20 := by
      rw [hS0eq]; exact hAt2.2.2.2.2.2.1 (r2C v) (r2B (p2B v)) y20 ((hO2C_sub v).1 hy20W2.1)
    filter_upwards [(hW1o u).mem_nhds hy0W1,
      hPhi1C.preimage_mem_nhds (hOp1.mem_nhds ⟨((hO1C_sub u).2 hy0W1).2, hS0.1⟩),
      hF2C.preimage_mem_nhds (by rw [hS0eq]; exact (hAt2.2.1 _ _).1.mem_nhds hIn20),
      hComp2.preimage_mem_nhds (by rw [hInv0]; exact (hW2o v).mem_nhds hy20W2)]
      with y hy1 hyOp hyIn hyW2
    set z2 := atlasCoord O2_B.phiY (c2.affHom.f (p1B u, Φ1 u y)) (p2B v)
    set y2 := O2.phiY (r2B (p2B v)) (r2C v) z2
    have hEqZ : Φ2 v y2 = z2 := hAt2.2.2.2.2.2.1 (r2B (p2B v)) (r2C v) z2 hyIn
    exact ⟨hy1, v, y2, hyW2, by rw [hEqZ]; exact h4hb_in_same_coord hyOp.2⟩
  have hV2o : ∀ v, IsOpen (V2 v) := fun v => isOpen_iff_mem_nhds.mpr fun y20 hy20 => by
    rcases hy20 with ⟨hy20W2, u, y0, hy0W1, hS0⟩
    have hOp1 := (h4hb_open_atlasIn hAt1B (fun j => (hArr2.2.2.2.2.2.1.1 j).1) hArr2.2.2.2.2.2.2.2.1 (p2B v) (p1B u)).1
    have hPhi2C : ContinuousAt (Φ2 v) y20 :=
      (hAt2.2.2.2.1 (r2C v) (r2B (p2B v))).continuousOn.continuousAt ((hAt2.2.1 _ _).1.mem_nhds ((hO2C_sub v).1 hy20W2.1))
    have hG1C : ContinuousAt (fun y2 => atlasCoord O1_B.phiY (c2.affHom.fInv (p2B v, Φ2 v y2)) (p1B u)) y20 :=
      (h4hb_diff_atlasCoord hAt1B hArr2.2.2.2.2.2.2.2.1 hy20W2.2 hS0.1).continuousAt.comp hPhi2C
    have hIn10 : Φ1 u y0 ∈ O1.OY (r1B (p1B u)) (r1C u) := hAt1.2.2.2.2.1 (r1C u) (r1B (p1B u)) ((hO1C_sub u).1 hy0W1)
    have hS0eq : atlasCoord O1_B.phiY (c2.affHom.fInv (p2B v, Φ2 v y20)) (p1B u) = Φ1 u y0 := hS0.2
    have hPhi1InvC : ContinuousAt (O1.phiY (r1B (p1B u)) (r1C u)) (atlasCoord O1_B.phiY (c2.affHom.fInv (p2B v, Φ2 v y20)) (p1B u)) := by
      rw [hS0eq]; exact (hAt1.2.2.2.1 (r1B (p1B u)) (r1C u)).continuousOn.continuousAt ((hAt1.2.1 _ _).1.mem_nhds hIn10)
    have hComp1 : ContinuousAt (fun y2 => O1.phiY (r1B (p1B u)) (r1C u)
        (atlasCoord O1_B.phiY (c2.affHom.fInv (p2B v, Φ2 v y2)) (p1B u))) y20 :=
      ContinuousAt.comp (g := O1.phiY (r1B (p1B u)) (r1C u))
        (f := fun y2 => atlasCoord O1_B.phiY (c2.affHom.fInv (p2B v, Φ2 v y2)) (p1B u)) hPhi1InvC hG1C
    have hInv0 : O1.phiY (r1B (p1B u)) (r1C u) (atlasCoord O1_B.phiY (c2.affHom.fInv (p2B v, Φ2 v y20)) (p1B u)) = y0 := by
      rw [hS0eq]; exact hAt1.2.2.2.2.2.1 (r1C u) (r1B (p1B u)) y0 ((hO1C_sub u).1 hy0W1)
    filter_upwards [(hW2o v).mem_nhds hy20W2,
      hPhi2C.preimage_mem_nhds (hOp1.mem_nhds ⟨hy20W2.2, hS0.1⟩),
      hG1C.preimage_mem_nhds (by rw [hS0eq]; exact (hAt1.2.1 _ _).1.mem_nhds hIn10),
      hComp1.preimage_mem_nhds (by rw [hInv0]; exact (hW1o u).mem_nhds hy0W1)]
      with y2 hy2 hyOp hyIn hyW1
    set z1 := atlasCoord O1_B.phiY (c2.affHom.fInv (p2B v, Φ2 v y2)) (p1B u)
    set y1 := O1.phiY (r1B (p1B u)) (r1C u) z1
    have hEqZ : Φ1 u y1 = z1 := hAt1.2.2.2.2.2.1 (r1B (p1B u)) (r1C u) z1 hyIn
    exact ⟨hy2, u, y1, hyW1, by rw [hEqZ]; exact h4hb_in_same_coord hyOp.2⟩
  let unit' : Fin m → Fin n → P9Pt → ℂ := fun u v y =>
    let y1B := Φ1 u y
    let y2B := atlasCoord O2_B.phiY (c2.affHom.f (p1B u, y1B)) (p2B v)
    O2.cY (r2B (p2B v)) (r2C v) y2B * c2.affHom.unit (p1B u) (p2B v) y1B * O1.cY (r1C u) (r1B (p1B u)) y
  let shift' : Fin m → Fin n → P9Pt → ℂ := fun u v y =>
    let y1B := Φ1 u y
    let y2B := atlasCoord O2_B.phiY (c2.affHom.f (p1B u, y1B)) (p2B v)
    (O2.cY (r2B (p2B v)) (r2C v) y2B)⁻¹ *
      ((c2.affHom.unit (p1B u) (p2B v) y1B)⁻¹ * O1.u1Shift (r1C u) (r1B (p1B u)) y +
        c2.affHom.shift (p1B u) (p2B v) y1B) +
      O2.u1Shift (r2B (p2B v)) (r2C v) y2B
  let h' : CalibratedAffineHom (Fin m) (Fin n) := ⟨c2.affHom.base, V1, V2, f', g', unit', shift'⟩
  have hAllSrc : ∀ a b z u, AtlasInChart O1_C.OY (O1_C.Q 0 a b z) u →
      atlasCoord O1_C.phiY (O1_C.Q 0 a b z) u ∈ V1 u := by
    intro a b z u hu
    set y := atlasCoord O1_C.phiY (O1_C.Q 0 a b z) u
    have hyW1 : y ∈ W1 u := (h4hb_in_mem hAt1C hu).2
    have huB : AtlasInChart O1_B.OY (O1_B.Q 0 a b z) (p1B u) := hO1C_toB.self_of_nhds a b z u hu
    have hCoordB : atlasCoord O1_B.phiY (O1_B.Q 0 a b z) (p1B u) = Φ1 u y := by
      have hS1 := ((hRef1C.2.2.2.2.1.self_of_nhds a b z).2 u hu).1
      have hS2 := ((hRef1B.2.2.2.2.1.self_of_nhds a b z).2 (p1B u) huB).1
      exact (h4hb_same_trans hAt1 hS1 (h4hb_same_symm hAt1 hS2)).2.symm
    rcases hArr2.2.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨r1, r2, hSkyB⟩
    set a' := (r1 a z.1).1; set b' := (r2 b z.2).1; set z' := ((r1 a z.1).2, (r2 b z.2).2)
    have hMf := h4hb_mapsTo_eval hAt2B hArr2.2.2.2.2.2.2.1.1 (show Φ1 u y ∈ c2.affHom.Vsrc (p1B u) from ((hO1C_sub u).2 hyW1).2)
      (h4hb_mapsTo_congr hAt1B hAt2B (show AtlasSame O1_B.OY O1_B.phiY (O1_B.Q 0 a b z) (p1B u, Φ1 u y) by rw [← hCoordB]; exact h4hb_in_same_coord huB)
        (h4hb_same_refl hAt2B ((hAt2B.2.1 _ _).2 (h4hb_same_symm hAt2B (hSkyB a b z).1.choose_spec.2.2).1)) (hSkyB a b z).1)
    rcases (hNear2C.self_of_nhds.1 a' b' z').1 with ⟨v, hv, hSv⟩
    have hvB : AtlasInChart O2_B.OY (O2_B.Q x2 a' b' z') (p2B v) := hO2C_toB.self_of_nhds a' b' z' v hv
    set y2 := atlasCoord O2_C.phiY (O2_C.Q x2 a' b' z') v
    have hCoord2B : atlasCoord O2_B.phiY (O2_B.Q x2 a' b' z') (p2B v) = Φ2 v y2 := by
      have hS2 := ((hNear2B.self_of_nhds.1 a' b' z').2 (p2B v) hvB).1
      exact (h4hb_same_trans hAt2 hSv (h4hb_same_symm hAt2 hS2)).2.symm
    refine ⟨hyW1, v, y2, ⟨(h4hb_in_mem hAt2C hv).2, by change Φ2 v y2 ∈ c2.affHom.Vtgt (p2B v); rw [← hCoord2B]; exact hO2B_tgt a' b' z' (p2B v) hvB⟩,
      h4hb_same_trans hAt2B hMf (by rw [← hCoord2B]; exact h4hb_in_same_coord hvB)⟩
  have hAllTgt : ∀ a b z v, AtlasInChart O2_C.OY (O2_C.Q x2 a b z) v →
      atlasCoord O2_C.phiY (O2_C.Q x2 a b z) v ∈ V2 v := by
    intro a b z v hv
    set y2 := atlasCoord O2_C.phiY (O2_C.Q x2 a b z) v
    have hvB : AtlasInChart O2_B.OY (O2_B.Q x2 a b z) (p2B v) := hO2C_toB.self_of_nhds a b z v hv
    have hCoord2B : atlasCoord O2_B.phiY (O2_B.Q x2 a b z) (p2B v) = Φ2 v y2 := by
      have hS1 := ((hNear2C.self_of_nhds.1 a b z).2 v hv).1
      have hS2 := ((hNear2B.self_of_nhds.1 a b z).2 (p2B v) hvB).1
      exact (h4hb_same_trans hAt2 hS1 (h4hb_same_symm hAt2 hS2)).2.symm
    have hy2W2 : y2 ∈ W2 v := ⟨(h4hb_in_mem hAt2C hv).2, by change Φ2 v y2 ∈ c2.affHom.Vtgt (p2B v); rw [← hCoord2B]; exact hO2B_tgt a b z (p2B v) hvB⟩
    rcases hInv2 a b z with ⟨a', b', z', hMi⟩
    have hMg := h4hb_mapsTo_eval hAt1B hArr2.2.2.2.2.2.2.2.1.1 (show Φ2 v y2 ∈ c2.affHom.Vtgt (p2B v) from hy2W2.2)
      (h4hb_mapsTo_congr hAt2B hAt1B (show AtlasSame O2_B.OY O2_B.phiY (O2_B.Q x2 a b z) (p2B v, Φ2 v y2) by rw [← hCoord2B]; exact h4hb_in_same_coord hvB)
        (h4hb_same_refl hAt1B ((hAt1B.2.1 _ _).2 (h4hb_same_symm hAt1B hMi.choose_spec.2.2).1)) hMi)
    rcases (hRef1C.2.2.2.2.1.self_of_nhds a' b' z').1 with ⟨u, hu, hSu⟩
    have huB : AtlasInChart O1_B.OY (O1_B.Q 0 a' b' z') (p1B u) := hO1C_toB.self_of_nhds a' b' z' u hu
    set y := atlasCoord O1_C.phiY (O1_C.Q 0 a' b' z') u
    have hCoord1B : atlasCoord O1_B.phiY (O1_B.Q 0 a' b' z') (p1B u) = Φ1 u y := by
      have hS2 := ((hRef1B.2.2.2.2.1.self_of_nhds a' b' z').2 (p1B u) huB).1
      exact (h4hb_same_trans hAt1 hSu (h4hb_same_symm hAt1 hS2)).2.symm
    exact ⟨hy2W2, u, y, (h4hb_in_mem hAt1C hu).2, h4hb_same_trans hAt1B hMg (by rw [← hCoord1B]; exact h4hb_in_same_coord huB)⟩
  have hf'Map : IsAtlasMapOn O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY V1 f' := by
    refine ⟨fun p q hp hq hS => ?_, fun ⟨u, y⟩ hyV => ?_⟩
    · have hSB := hArr2.2.2.2.2.2.2.1.1 _ _ ((hO1C_sub p.1).2 hp.1).2 ((hO1C_sub q.1).2 hq.1).2 (hTo1B_same _ _ _ _ hS)
      exact hDet2C _ _ _ _ (hf'Spec p.1 p.2 hp).1.1 (hf'Spec q.1 q.2 hq).1.1
        (h4hb_same_trans hAt2B (h4hb_same_symm hAt2B (hf'Spec p.1 p.2 hp).2)
          (h4hb_same_trans hAt2B hSB (hf'Spec q.1 q.2 hq).2))
    · let v := (f' (u, y)).1
      have hv : AtlasInChart O2_C.OY (f' (u, y)) v := (h4hb_same_refl hAt2C (hf'Spec u y hyV).1.1).1
      have hC := hf'Coord u y v hyV hv
      have hDphi1 : DifferentiableAt ℂ (Φ1 u) y :=
        (hAt1.2.2.2.1 (r1C u) (r1B (p1B u)) y ((hO1C_sub u).1 hyV.1)).differentiableAt
          ((hAt1.2.1 _ _).1.mem_nhds ((hO1C_sub u).1 hyV.1))
      have hDf2B : DifferentiableAt ℂ (fun w => atlasCoord O2_B.phiY (c2.affHom.f (p1B u, w)) (p2B v)) (Φ1 u y) :=
        h4hb_diff_atlasCoord hAt2B hArr2.2.2.2.2.2.2.1 ((hO1C_sub u).2 hyV.1).2 hC.1
      set z20 := atlasCoord O2_B.phiY (c2.affHom.f (p1B u, Φ1 u y)) (p2B v)
      have hvU : atlasCoord O2_C.phiY (f' (u, y)) v ∈ O2_C.UY v := (h4hb_in_mem hAt2C hv).2
      have hz20In : z20 ∈ O2.OY (r2B (p2B v)) (r2C v) := by
        have hEq : z20 = Φ2 v (atlasCoord O2_C.phiY (f' (u, y)) v) :=
          (h4hb_same_trans hAt2B (hf'Spec u y hyV).2 (hTo2B_same _ _ _ _ (h4hb_in_same_coord hv))).2
        rw [hEq]; exact hAt2.2.2.2.2.1 (r2C v) (r2B (p2B v)) ((hO2C_sub v).1 hvU)
      have hDphi2I : DifferentiableAt ℂ (O2.phiY (r2B (p2B v)) (r2C v)) z20 :=
        (hAt2.2.2.2.1 (r2B (p2B v)) (r2C v) z20 hz20In).differentiableAt ((hAt2.2.1 _ _).1.mem_nhds hz20In)
      have hCompD : DifferentiableAt ℂ (fun w => O2.phiY (r2B (p2B v)) (r2C v)
          (atlasCoord O2_B.phiY (c2.affHom.f (p1B u, Φ1 u w)) (p2B v))) y :=
        hDphi2I.comp y (hDf2B.comp y hDphi1)
      have hOpB := (h4hb_open_atlasIn hAt2B (fun i => (hArr2.2.2.2.2.1.1 i).1) hArr2.2.2.2.2.2.2.1 (p1B u) (p2B v)).1
      have hEvBoth : ∀ᶠ w in 𝓝 y, AtlasInChart O2_C.OY (f' (u, w)) v ∧
          atlasCoord O2_C.phiY (f' (u, w)) v =
            O2.phiY (r2B (p2B v)) (r2C v) (atlasCoord O2_B.phiY (c2.affHom.f (p1B u, Φ1 u w)) (p2B v)) := by
        filter_upwards [(hV1o u).mem_nhds hyV,
          hDphi1.continuousAt.preimage_mem_nhds (hOpB.mem_nhds ⟨((hO1C_sub u).2 hyV.1).2, hC.1⟩),
          (hDf2B.comp y hDphi1).continuousAt.preimage_mem_nhds ((hAt2.2.1 _ _).1.mem_nhds hz20In),
          hCompD.continuousAt.preimage_mem_nhds (by rw [← hC.2]; exact (hAt2C.1 v).mem_nhds hvU)]
          with w hwV hwOp hwIn hwU
        have hS := hDet2C _ v _ _ (hf'Spec u w hwV).1.1 hwU
          (h4hb_same_trans hAt2B (h4hb_same_symm hAt2B (hf'Spec u w hwV).2)
            (by dsimp only; rw [show Φ2 v (O2.phiY (r2B (p2B v)) (r2C v) (atlasCoord O2_B.phiY (c2.affHom.f (p1B u, Φ1 u w)) (p2B v))) =
                    atlasCoord O2_B.phiY (c2.affHom.f (p1B u, Φ1 u w)) (p2B v) from hAt2.2.2.2.2.2.1 (r2B (p2B v)) (r2C v) _ hwIn]
                exact h4hb_in_same_coord hwOp.2))
        exact ⟨hS.1, hS.2⟩
      exact ⟨v, hEvBoth.mono fun _ h => h.1, hCompD.congr_of_eventuallyEq (hEvBoth.mono fun _ h => h.2)⟩
  have hg'Map : IsAtlasMapOn O2_C.OY O2_C.phiY O1_C.OY O1_C.phiY V2 g' := by
    refine ⟨fun p q hp hq hS => ?_, fun ⟨v, y2⟩ hy2V => ?_⟩
    · have hSB := hArr2.2.2.2.2.2.2.2.1.1 (p2B p.1, Φ2 p.1 p.2) (p2B q.1, Φ2 q.1 q.2) hp.1.2 hq.1.2 (hTo2B_same _ _ _ _ hS)
      exact hDet1C _ _ _ _ (hg'Spec p.1 p.2 hp).1 (hg'Spec q.1 q.2 hq).1
        (h4hb_same_trans hAt1B (h4hb_same_symm hAt1B (hg'Spec p.1 p.2 hp).2)
          (h4hb_same_trans hAt1B hSB (hg'Spec q.1 q.2 hq).2))
    · let u := (g' (v, y2)).1
      have hu : AtlasInChart O1_C.OY (g' (v, y2)) u := (h4hb_same_refl hAt1C (hg'Spec v y2 hy2V).1).1
      have hC := hg'Coord v y2 u hy2V hu
      have hDphi2 : DifferentiableAt ℂ (Φ2 v) y2 :=
        (hAt2.2.2.2.1 (r2C v) (r2B (p2B v)) y2 ((hO2C_sub v).1 hy2V.1.1)).differentiableAt
          ((hAt2.2.1 _ _).1.mem_nhds ((hO2C_sub v).1 hy2V.1.1))
      have hDg1B : DifferentiableAt ℂ (fun w => atlasCoord O1_B.phiY (c2.affHom.fInv (p2B v, w)) (p1B u)) (Φ2 v y2) :=
        h4hb_diff_atlasCoord hAt1B hArr2.2.2.2.2.2.2.2.1 hy2V.1.2 hC.1
      set z10 := atlasCoord O1_B.phiY (c2.affHom.fInv (p2B v, Φ2 v y2)) (p1B u)
      have huU : atlasCoord O1_C.phiY (g' (v, y2)) u ∈ O1_C.UY u := (h4hb_in_mem hAt1C hu).2
      have hz10In : z10 ∈ O1.OY (r1B (p1B u)) (r1C u) := by
        have hEq : z10 = Φ1 u (atlasCoord O1_C.phiY (g' (v, y2)) u) :=
          (h4hb_same_trans hAt1B (hg'Spec v y2 hy2V).2 (hTo1B_same _ _ _ _ (h4hb_in_same_coord hu))).2
        rw [hEq]; exact hAt1.2.2.2.2.1 (r1C u) (r1B (p1B u)) ((hO1C_sub u).1 huU)
      have hDphi1I : DifferentiableAt ℂ (O1.phiY (r1B (p1B u)) (r1C u)) z10 :=
        (hAt1.2.2.2.1 (r1B (p1B u)) (r1C u) z10 hz10In).differentiableAt ((hAt1.2.1 _ _).1.mem_nhds hz10In)
      have hCompD : DifferentiableAt ℂ (fun w => O1.phiY (r1B (p1B u)) (r1C u)
          (atlasCoord O1_B.phiY (c2.affHom.fInv (p2B v, Φ2 v w)) (p1B u))) y2 :=
        hDphi1I.comp y2 (hDg1B.comp y2 hDphi2)
      have hOpB := (h4hb_open_atlasIn hAt1B (fun j => (hArr2.2.2.2.2.2.1.1 j).1) hArr2.2.2.2.2.2.2.2.1 (p2B v) (p1B u)).1
      have hEvBoth : ∀ᶠ w in 𝓝 y2, AtlasInChart O1_C.OY (g' (v, w)) u ∧
          atlasCoord O1_C.phiY (g' (v, w)) u =
            O1.phiY (r1B (p1B u)) (r1C u) (atlasCoord O1_B.phiY (c2.affHom.fInv (p2B v, Φ2 v w)) (p1B u)) := by
        filter_upwards [(hV2o v).mem_nhds hy2V,
          hDphi2.continuousAt.preimage_mem_nhds (hOpB.mem_nhds ⟨hy2V.1.2, hC.1⟩),
          (hDg1B.comp y2 hDphi2).continuousAt.preimage_mem_nhds ((hAt1.2.1 _ _).1.mem_nhds hz10In),
          hCompD.continuousAt.preimage_mem_nhds (by rw [← hC.2]; exact (hAt1C.1 u).mem_nhds huU)]
          with w hwV hwOp hwIn hwU
        have hS := hDet1C _ u _ _ (hg'Spec v w hwV).1 hwU
          (h4hb_same_trans hAt1B (h4hb_same_symm hAt1B (hg'Spec v w hwV).2)
            (by dsimp only; rw [show Φ1 u (O1.phiY (r1B (p1B u)) (r1C u) (atlasCoord O1_B.phiY (c2.affHom.fInv (p2B v, Φ2 v w)) (p1B u))) =
                    atlasCoord O1_B.phiY (c2.affHom.fInv (p2B v, Φ2 v w)) (p1B u) from hAt1.2.2.2.2.2.1 (r1B (p1B u)) (r1C u) _ hwIn]
                exact h4hb_in_same_coord hwOp.2))
        exact ⟨hS.1, hS.2⟩
      exact ⟨u, hEvBoth.mono fun _ h => h.1, hCompD.congr_of_eventuallyEq (hEvBoth.mono fun _ h => h.2)⟩
  have hFgInv : ∀ p q, AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY V1 f' p q ↔
      AtlasMapsTo O2_C.OY O2_C.phiY O1_C.OY O1_C.phiY V2 g' q p := by
    intro p q; constructor
    · rintro ⟨⟨u, y⟩, hpu, hyV, hfq⟩
      have hW2 := (hf'Spec u y hyV).1
      have hMpB : AtlasMapsTo O1_B.OY O1_B.phiY O2_B.OY O2_B.phiY c2.affHom.Vsrc c2.affHom.f
          (p1B u, Φ1 u y) (p2B (f' (u, y)).1, Φ2 (f' (u, y)).1 (f' (u, y)).2) :=
        ⟨(p1B u, Φ1 u y), h4hb_same_refl hAt1B ((hO1C_sub u).2 hyV.1).1, ((hO1C_sub u).2 hyV.1).2, (hf'Spec u y hyV).2⟩
      have hMiB := hArr2.2.2.2.2.2.2.2.2.1 _ _ hMpB
      have hEvG := h4hb_mapsTo_eval hAt1B hArr2.2.2.2.2.2.2.2.1.1 (show Φ2 (f' (u, y)).1 (f' (u, y)).2 ∈ c2.affHom.Vtgt (p2B (f' (u, y)).1) from hW2.2) hMiB
      have hV2m : (f' (u, y)).2 ∈ V2 (f' (u, y)).1 := ⟨hW2, u, y, hyV.1, hEvG⟩
      have hSg : AtlasSame O1_C.OY O1_C.phiY (g' (f' (u, y))) (u, y) :=
        hDet1C _ u _ y (hg'Spec _ _ hV2m).1 hyV.1
          (h4hb_same_trans hAt1B (h4hb_same_symm hAt1B (hg'Spec _ _ hV2m).2) hEvG)
      exact ⟨f' (u, y), h4hb_same_symm hAt2C hfq, hV2m, h4hb_same_trans hAt1C hSg (h4hb_same_symm hAt1C hpu)⟩
    · rintro ⟨⟨v, y2⟩, hqv, hy2V, hgp⟩
      have hW1 := (hg'Spec v y2 hy2V).1
      have hMiB : AtlasMapsTo O2_B.OY O2_B.phiY O1_B.OY O1_B.phiY c2.affHom.Vtgt c2.affHom.fInv
          (p2B v, Φ2 v y2) (p1B (g' (v, y2)).1, Φ1 (g' (v, y2)).1 (g' (v, y2)).2) :=
        ⟨(p2B v, Φ2 v y2), h4hb_same_refl hAt2B ((hO2C_sub v).2 hy2V.1.1), hy2V.1.2, (hg'Spec v y2 hy2V).2⟩
      have hMpB := hArr2.2.2.2.2.2.2.2.2.2.1 _ _ hMiB
      have hEvF := h4hb_mapsTo_eval hAt2B hArr2.2.2.2.2.2.2.1.1 ((hO1C_sub _).2 hW1).2 hMpB
      have hV1m : (g' (v, y2)).2 ∈ V1 (g' (v, y2)).1 := ⟨hW1, v, y2, hy2V.1, hEvF⟩
      have hSf : AtlasSame O2_C.OY O2_C.phiY (f' (g' (v, y2))) (v, y2) :=
        hDet2C _ v _ y2 (hf'Spec _ _ hV1m).1.1 hy2V.1.1
          (h4hb_same_trans hAt2B (h4hb_same_symm hAt2B (hf'Spec _ _ hV1m).2) hEvF)
      exact ⟨g' (v, y2), h4hb_same_symm hAt1C hgp, hV1m, h4hb_same_trans hAt2C hSf (h4hb_same_symm hAt2C hqv)⟩
  have hArr' : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
      rho E phi psi h' c2.spin := by
    refine ⟨hArr2.1, hArr2.2.1, hArr2.2.2.1, hArr2.2.2.2.1,
      ⟨fun u => ⟨hV1o u, fun y hy => hy.1⟩, fun p ⟨a, b, z, hp⟩ => by
        subst hp; rcases (hRef1C.2.2.2.2.1.self_of_nhds a b z).1 with ⟨u, hu, _⟩
        exact ⟨(u, atlasCoord O1_C.phiY (O1_C.Q 0 a b z) u), h4hb_in_same_coord hu, hAllSrc a b z u hu⟩⟩,
      ⟨fun v => ⟨hV2o v, fun y2 hy2 => hy2.1.1⟩, fun q ⟨a, b, z, hq⟩ => by
        subst hq; rcases (hNear2C.self_of_nhds.1 a b z).1 with ⟨v, hv, _⟩
        exact ⟨(v, atlasCoord O2_C.phiY (O2_C.Q x2 a b z) v), h4hb_in_same_coord hv, hAllTgt a b z v hv⟩⟩,
      hf'Map, hg'Map, fun p q => (hFgInv p q).mp, fun p q => (hFgInv p q).mpr,
      ?_, ?_, ?_, ?_⟩
    · intro u v
      have hD_phi1 : ∀ y, y ∈ V1 u → DifferentiableAt ℂ (Φ1 u) y := fun y hy =>
        (hAt1.2.2.2.1 (r1C u) (r1B (p1B u)) y ((hO1C_sub u).1 hy.1)).differentiableAt
          ((hAt1.2.1 _ _).1.mem_nhds ((hO1C_sub u).1 hy.1))
      have hD_y2B : ∀ y, y ∈ V1 u → AtlasInChart O2_C.OY (f' (u, y)) v →
          DifferentiableAt ℂ (fun w => atlasCoord O2_B.phiY (c2.affHom.f (p1B u, Φ1 u w)) (p2B v)) y := fun y hy hv =>
        (h4hb_diff_atlasCoord hAt2B hArr2.2.2.2.2.2.2.1 ((hO1C_sub u).2 hy.1).2 (hf'Coord u y v hy hv).1).comp y (hD_phi1 y hy)
      have hIn2B : ∀ y, y ∈ V1 u → AtlasInChart O2_C.OY (f' (u, y)) v →
          atlasCoord O2_B.phiY (c2.affHom.f (p1B u, Φ1 u y)) (p2B v) ∈ O2.OY (r2B (p2B v)) (r2C v) := fun y hy hv => by
        have hvU := (h4hb_in_mem hAt2C hv).2
        have hEq : atlasCoord O2_B.phiY (c2.affHom.f (p1B u, Φ1 u y)) (p2B v) =
            Φ2 v (atlasCoord O2_C.phiY (f' (u, y)) v) :=
          (h4hb_same_trans hAt2B (hf'Spec u y hy).2 (hTo2B_same _ _ _ _ (h4hb_in_same_coord hv))).2
        rw [hEq]; exact hAt2.2.2.2.2.1 (r2C v) (r2B (p2B v)) ((hO2C_sub v).1 hvU)
      have hOpB := (h4hb_open_atlasIn hAt2B (fun i => (hArr2.2.2.2.2.1.1 i).1) hArr2.2.2.2.2.2.2.1 (p1B u) (p2B v)).1
      constructor
      · intro y ⟨hy, hv⟩
        have hD1 : DifferentiableAt ℂ (fun w => O2.cY (r2B (p2B v)) (r2C v)
            (atlasCoord O2_B.phiY (c2.affHom.f (p1B u, Φ1 u w)) (p2B v))) y :=
          ((hLb2.1 (r2B (p2B v)) (r2C v) _ (hIn2B y hy hv)).differentiableAt
            ((hAt2.2.1 _ _).1.mem_nhds (hIn2B y hy hv))).comp y (hD_y2B y hy hv)
        have hD2 : DifferentiableAt ℂ (fun w => c2.affHom.unit (p1B u) (p2B v) (Φ1 u w)) y :=
          ((hArr2.2.2.2.2.2.2.2.2.2.2.1 (p1B u) (p2B v)).1 (Φ1 u y) ⟨((hO1C_sub u).2 hy.1).2, (hf'Coord u y v hy hv).1⟩ |>.differentiableAt
            (hOpB.mem_nhds ⟨((hO1C_sub u).2 hy.1).2, (hf'Coord u y v hy hv).1⟩)).comp y (hD_phi1 y hy)
        have hD3 : DifferentiableAt ℂ (O1.cY (r1C u) (r1B (p1B u))) y :=
          (hLb1.1 (r1C u) (r1B (p1B u)) y ((hO1C_sub u).1 hy.1)).differentiableAt ((hAt1.2.1 _ _).1.mem_nhds ((hO1C_sub u).1 hy.1))
        exact ((hD1.mul hD2).mul hD3).differentiableWithinAt
      · intro y ⟨hy, hv⟩
        have hD1 : DifferentiableAt ℂ (fun w => O2.cY (r2B (p2B v)) (r2C v)
            (atlasCoord O2_B.phiY (c2.affHom.f (p1B u, Φ1 u w)) (p2B v))) y :=
          ((hLb2.1 (r2B (p2B v)) (r2C v) _ (hIn2B y hy hv)).differentiableAt
            ((hAt2.2.1 _ _).1.mem_nhds (hIn2B y hy hv))).comp y (hD_y2B y hy hv)
        have hD2 : DifferentiableAt ℂ (fun w => c2.affHom.unit (p1B u) (p2B v) (Φ1 u w)) y :=
          ((hArr2.2.2.2.2.2.2.2.2.2.2.1 (p1B u) (p2B v)).1 (Φ1 u y) ⟨((hO1C_sub u).2 hy.1).2, (hf'Coord u y v hy hv).1⟩ |>.differentiableAt
            (hOpB.mem_nhds ⟨((hO1C_sub u).2 hy.1).2, (hf'Coord u y v hy hv).1⟩)).comp y (hD_phi1 y hy)
        have hDs1 : DifferentiableAt ℂ (O1.u1Shift (r1C u) (r1B (p1B u))) y :=
          ((h4hb_cal hO1).2.2.2.1.1 (r1C u) (r1B (p1B u)) y ((hO1C_sub u).1 hy.1)).differentiableAt
            ((hAt1.2.1 _ _).1.mem_nhds ((hO1C_sub u).1 hy.1))
        have hDs2 : DifferentiableAt ℂ (fun w => c2.affHom.shift (p1B u) (p2B v) (Φ1 u w)) y :=
          ((hArr2.2.2.2.2.2.2.2.2.2.2.1 (p1B u) (p2B v)).2 (Φ1 u y) ⟨((hO1C_sub u).2 hy.1).2, (hf'Coord u y v hy hv).1⟩ |>.differentiableAt
            (hOpB.mem_nhds ⟨((hO1C_sub u).2 hy.1).2, (hf'Coord u y v hy hv).1⟩)).comp y (hD_phi1 y hy)
        have hDs3 : DifferentiableAt ℂ (fun w => O2.u1Shift (r2B (p2B v)) (r2C v)
            (atlasCoord O2_B.phiY (c2.affHom.f (p1B u, Φ1 u w)) (p2B v))) y :=
          (((h4hb_cal hO2).2.2.2.1.1 (r2B (p2B v)) (r2C v) _ (hIn2B y hy hv)).differentiableAt
            ((hAt2.2.1 _ _).1.mem_nhds (hIn2B y hy hv))).comp y (hD_y2B y hy hv)
        have hne1 : O2.cY (r2B (p2B v)) (r2C v) (atlasCoord O2_B.phiY (c2.affHom.f (p1B u, Φ1 u y)) (p2B v)) ≠ 0 :=
          h4hb_c_ne hAt2 hLb2 (hIn2B y hy hv)
        have hne2 : c2.affHom.unit (p1B u) (p2B v) (Φ1 u y) ≠ 0 :=
          (hArr2.2.2.2.2.2.2.2.2.2.2.2.1 (p1B u) (Φ1 u y) (p2B v) ((hO1C_sub u).2 hy.1).2 (hf'Coord u y v hy hv).1).1
        exact (((hD1.inv hne1).mul (((hD2.inv hne2).mul hDs1).add hDs2)).add hDs3).differentiableWithinAt
    · intro u y v hy hv
      have hC := hf'Coord u y v hy hv
      set y1B := Φ1 u y
      set y2B := atlasCoord O2_B.phiY (c2.affHom.f (p1B u, y1B)) (p2B v)
      have hvU := (h4hb_in_mem hAt2C hv).2
      have hy2B_in : y2B ∈ O2.OY (r2B (p2B v)) (r2C v) := by
        have hEq : y2B = Φ2 v (atlasCoord O2_C.phiY (f' (u, y)) v) :=
          (h4hb_same_trans hAt2B (hf'Spec u y hy).2 (hTo2B_same _ _ _ _ (h4hb_in_same_coord hv))).2
        rw [hEq]; exact hAt2.2.2.2.2.1 (r2C v) (r2B (p2B v)) ((hO2C_sub v).1 hvU)
      have hne1 := h4hb_c_ne hAt1 hLb1 ((hO1C_sub u).1 hy.1)
      have hne2 := (hArr2.2.2.2.2.2.2.2.2.2.2.2.1 (p1B u) y1B (p2B v) ((hO1C_sub u).2 hy.1).2 hC.1).1
      have hne3 := h4hb_c_ne hAt2 hLb2 hy2B_in
      refine ⟨mul_ne_zero (mul_ne_zero hne3 hne2) hne1, fun w => ?_⟩
      have hOpC := (h4hb_open_atlasIn hAt2C hV1o hf'Map u v).1
      have hEqF : (fun y' => atlasCoord O2_C.phiY (f' (u, y')) v) =ᶠ[𝓝 y]
          fun y' => O2.phiY (r2B (p2B v)) (r2C v) (atlasCoord O2_B.phiY (c2.affHom.f (p1B u, Φ1 u y')) (p2B v)) :=
        Filter.mem_of_superset (hOpC.mem_nhds ⟨hy, hv⟩) fun y' ⟨hy', hv'⟩ => (hf'Coord u y' v hy' hv').2
      have hD1 : DifferentiableAt ℂ (Φ1 u) y :=
        (hAt1.2.2.2.1 (r1C u) (r1B (p1B u)) y ((hO1C_sub u).1 hy.1)).differentiableAt ((hAt1.2.1 _ _).1.mem_nhds ((hO1C_sub u).1 hy.1))
      have hD2 : DifferentiableAt ℂ (fun z => atlasCoord O2_B.phiY (c2.affHom.f (p1B u, z)) (p2B v)) y1B :=
        h4hb_diff_atlasCoord hAt2B hArr2.2.2.2.2.2.2.1 ((hO1C_sub u).2 hy.1).2 hC.1
      have hD3 : DifferentiableAt ℂ (O2.phiY (r2B (p2B v)) (r2C v)) y2B :=
        (hAt2.2.2.2.1 (r2B (p2B v)) (r2C v) y2B hy2B_in).differentiableAt ((hAt2.2.1 _ _).1.mem_nhds hy2B_in)
      have hCompF : fderiv ℂ (fun y' => O2.phiY (r2B (p2B v)) (r2C v) (atlasCoord O2_B.phiY (c2.affHom.f (p1B u, Φ1 u y')) (p2B v))) y =
          (fderiv ℂ (O2.phiY (r2B (p2B v)) (r2C v)) y2B).comp
            ((fderiv ℂ (fun z => atlasCoord O2_B.phiY (c2.affHom.f (p1B u, z)) (p2B v)) y1B).comp
              (fderiv ℂ (Φ1 u) y)) := by
        change fderiv ℂ (O2.phiY (r2B (p2B v)) (r2C v) ∘
          ((fun z => atlasCoord O2_B.phiY (c2.affHom.f (p1B u, z)) (p2B v)) ∘ Φ1 u)) y = _
        rw [fderiv_comp y hD3 (hD2.comp y hD1), fderiv_comp y hD2 hD1]; rfl
      change O2_C.alphaY v (atlasCoord O2_C.phiY (f' (u, y)) v) (fderiv ℂ (fun y' => atlasCoord O2_C.phiY (f' (u, y')) v) y w) = unit' u v y * O1_C.alphaY u y w
      rw [hEqF.fderiv_eq, hCompF, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      have hA2 : O2.alphaY (r2C v) (O2.phiY (r2B (p2B v)) (r2C v) y2B)
          (fderiv ℂ (O2.phiY (r2B (p2B v)) (r2C v)) y2B
            ((fderiv ℂ (fun z => atlasCoord O2_B.phiY (c2.affHom.f (p1B u, z)) (p2B v)) y1B) ((fderiv ℂ (Φ1 u) y) w))) =
          O2.cY (r2B (p2B v)) (r2C v) y2B * O2.alphaY (r2B (p2B v)) y2B
            ((fderiv ℂ (fun z => atlasCoord O2_B.phiY (c2.affHom.f (p1B u, z)) (p2B v)) y1B) ((fderiv ℂ (Φ1 u) y) w)) :=
        (h4hb_cal hO2).1.2.1.2.2.2.2 (r2B (p2B v)) (r2C v) y2B hy2B_in _
      have hAB : O2_B.alphaY (p2B v) y2B
          ((fderiv ℂ (fun z => atlasCoord O2_B.phiY (c2.affHom.f (p1B u, z)) (p2B v)) y1B) ((fderiv ℂ (Φ1 u) y) w)) =
          c2.affHom.unit (p1B u) (p2B v) y1B * O1_B.alphaY (p1B u) y1B ((fderiv ℂ (Φ1 u) y) w) :=
        (hArr2.2.2.2.2.2.2.2.2.2.2.2.1 (p1B u) y1B (p2B v) ((hO1C_sub u).2 hy.1).2 hC.1).2 _
      have hA1 : O1.alphaY (r1B (p1B u)) y1B ((fderiv ℂ (Φ1 u) y) w) =
          O1.cY (r1C u) (r1B (p1B u)) y * O1.alphaY (r1C u) y w :=
        (h4hb_cal hO1).1.2.1.2.2.2.2 (r1C u) (r1B (p1B u)) y ((hO1C_sub u).1 hy.1) w
      rw [hRef2C.2.2.2.2.2.2.2.1 v _ hvU, hC.2, hA2,
        ← hRef2B.2.2.2.2.2.2.2.1 (p2B v) y2B (h4hb_in_mem hAt2B hC.1).2, hAB,
        hRef1B.2.2.2.2.2.2.2.1 (p1B u) y1B ((hO1C_sub u).2 hy.1).1, hA1,
        ← hRef1C.2.2.2.2.2.2.2.1 u y hy.1]
      dsimp [unit']; ring
    · intro u1 u2 v1 v2 y1 y2 hy1 hy2 hS hv1 hv2
      have hC1 := hf'Coord u1 y1 v1 hy1 hv1; have hC2 := hf'Coord u2 y2 v2 hy2 hv2
      have hSB := hTo1B_same u1 u2 y1 y2 hS
      have hCocB := hArr2.2.2.2.2.2.2.2.2.2.2.2.2.1 (p1B u1) (p1B u2) (p2B v1) (p2B v2) (Φ1 u1 y1) (Φ1 u2 y2)
        ((hO1C_sub u1).2 hy1.1).2 ((hO1C_sub u2).2 hy2.1).2 hSB hC1.1 hC2.1
      set y1B := Φ1 u1 y1; set y2B := Φ1 u2 y2
      set z1B := atlasCoord O2_B.phiY (c2.affHom.f (p1B u1, y1B)) (p2B v1)
      set z2B := atlasCoord O2_B.phiY (c2.affHom.f (p1B u2, y2B)) (p2B v2)
      set z1C := atlasCoord O2_C.phiY (f' (u1, y1)) v1
      set z2C := atlasCoord O2_C.phiY (f' (u2, y2)) v2
      have hS1_C : AtlasSame O1.OY O1.phiY (r1C u1, y1) (r1C u2, y2) :=
        ⟨(hRef1C.2.1 _ _).1 hS.1, by rw [← (hRef1C.2.2.2.2.2.2.1 _ _ _ hS.1).1]; exact hS.2⟩
      have hS2_C_0 : AtlasSame O2_C.OY O2_C.phiY (v1, z1C) (v2, z2C) :=
        h4hb_same_trans hAt2C (h4hb_same_symm hAt2C (h4hb_in_same_coord hv1))
          (h4hb_same_trans hAt2C (hf'Map.1 _ _ hy1 hy2 hS) (h4hb_in_same_coord hv2))
      have hS2_C : AtlasSame O2.OY O2.phiY (r2C v1, z1C) (r2C v2, z2C) :=
        ⟨(hRef2C.2.1 _ _).1 hS2_C_0.1, by rw [← (hRef2C.2.2.2.2.2.2.1 _ _ _ hS2_C_0.1).1]; exact hS2_C_0.2⟩
      have hS2_B : AtlasSame O2.OY O2.phiY (r2B (p2B v1), z1B) (r2B (p2B v2), z2B) := by
        have h := hTo2B_same v1 v2 z1C z2C hS2_C_0
        have hEq1 : z1B = Φ2 v1 z1C := (h4hb_same_trans hAt2B (hf'Spec u1 y1 hy1).2 (hTo2B_same _ _ _ _ (h4hb_in_same_coord hv1))).2
        have hEq2 : z2B = Φ2 v2 z2C := (h4hb_same_trans hAt2B (hf'Spec u2 y2 hy2).2 (hTo2B_same _ _ _ _ (h4hb_in_same_coord hv2))).2
        rw [← hEq1, ← hEq2] at h
        exact ⟨(hRef2B.2.1 _ _).1 h.1, by rw [← (hRef2B.2.2.2.2.2.2.1 _ _ _ h.1).1]; exact h.2⟩
      have hz1B_in : z1B ∈ O2.OY (r2B (p2B v1)) (r2C v1) := by
        have hEq : z1B = Φ2 v1 z1C := (h4hb_same_trans hAt2B (hf'Spec u1 y1 hy1).2 (hTo2B_same _ _ _ _ (h4hb_in_same_coord hv1))).2
        rw [hEq]; exact hAt2.2.2.2.2.1 (r2C v1) (r2B (p2B v1)) ((hO2C_sub v1).1 (h4hb_in_mem hAt2C hv1).2)
      have hz2B_in : z2B ∈ O2.OY (r2B (p2B v2)) (r2C v2) := by
        have hEq : z2B = Φ2 v2 z2C := (h4hb_same_trans hAt2B (hf'Spec u2 y2 hy2).2 (hTo2B_same _ _ _ _ (h4hb_in_same_coord hv2))).2
        rw [hEq]; exact hAt2.2.2.2.2.1 (r2C v2) (r2B (p2B v2)) ((hO2C_sub v2).1 (h4hb_in_mem hAt2C hv2).2)
      have hC1_sq : O1.cY (r1B (p1B u1)) (r1B (p1B u2)) y1B * O1.cY (r1C u1) (r1B (p1B u1)) y1 =
          O1.cY (r1C u2) (r1B (p1B u2)) y2 * O1.cY (r1C u1) (r1C u2) y1 := by
        have h1 := hLb1.2.2 (r1C u1) (r1B (p1B u1)) (r1B (p1B u2)) y1 ((hO1C_sub u1).1 hy1.1) ((hRef1B.2.1 _ _).1 hSB.1)
        have h2 := hLb1.2.2 (r1C u1) (r1C u2) (r1B (p1B u2)) y1 hS1_C.1 (by rw [hS1_C.2]; exact (hO1C_sub u2).1 hy2.1)
        rw [hS1_C.2] at h2; rw [h1, h2]
      have hC2_sq : O2.cY (r2C v1) (r2C v2) z1C * O2.cY (r2B (p2B v1)) (r2C v1) z1B =
          O2.cY (r2B (p2B v2)) (r2C v2) z2B * O2.cY (r2B (p2B v1)) (r2B (p2B v2)) z1B := by
        have h1 := hLb2.2.2 (r2B (p2B v1)) (r2C v1) (r2C v2) z1B hz1B_in (by rw [← hC1.2]; exact hS2_C.1)
        have h2 := hLb2.2.2 (r2B (p2B v1)) (r2B (p2B v2)) (r2C v2) z1B hS2_B.1 (by rw [hS2_B.2]; exact hz2B_in)
        rw [← hC1.2] at h1; rw [hS2_B.2] at h2; rw [h1, h2]
      have hRef1_eq := hRef1C.2.2.2.2.2.2.1 u1 u2 y1 hS.1
      have hRef2_eq := hRef2C.2.2.2.2.2.2.1 v1 v2 z1C hS2_C_0.1
      have hRef1B_eq := hRef1B.2.2.2.2.2.2.1 (p1B u1) (p1B u2) y1B hSB.1
      have hS2B_ov : z1B ∈ O2_B.OY (p2B v1) (p2B v2) := by
        have h := hTo2B_same v1 v2 z1C z2C hS2_C_0
        have hEq1 : z1B = Φ2 v1 z1C := (h4hb_same_trans hAt2B (hf'Spec u1 y1 hy1).2 (hTo2B_same _ _ _ _ (h4hb_in_same_coord hv1))).2
        rw [hEq1]; exact h.1
      have hRef2B_eq := hRef2B.2.2.2.2.2.2.1 (p2B v1) (p2B v2) z1B hS2B_ov
      dsimp only [opToCalibratedAffine] at hCocB
      rw [hRef1B_eq.2.1, hRef1B_eq.2.2, hRef2B_eq.2.1, hRef2B_eq.2.2] at hCocB
      have hu1_ne : c2.affHom.unit (p1B u1) (p2B v1) y1B ≠ 0 :=
        (hArr2.2.2.2.2.2.2.2.2.2.2.2.1 (p1B u1) y1B (p2B v1) ((hO1C_sub u1).2 hy1.1).2 hC1.1).1
      have hu2_ne : c2.affHom.unit (p1B u2) (p2B v2) y2B ≠ 0 :=
        (hArr2.2.2.2.2.2.2.2.2.2.2.2.1 (p1B u2) y2B (p2B v2) ((hO1C_sub u2).2 hy2.1).2 hC2.1).1
      have hc2_12 := h4hb_c_ne hAt2 hLb2 hS2_C.1
      have hc1B_12 := h4hb_c_ne hAt1 hLb1 ((hRef1B.2.1 _ _).1 hSB.1)
      have hc2B_12 := h4hb_c_ne hAt2 hLb2 hS2_B.1
      have hc1_2 := h4hb_c_ne hAt1 hLb1 ((hO1C_sub u2).1 hy2.1)
      have hc2_1 := h4hb_c_ne hAt2 hLb2 hz1B_in
      have hc2_2 := h4hb_c_ne hAt2 hLb2 hz2B_in
      constructor
      · change unit' u2 v2 y2 * O1_C.cY u1 u2 y1 = O2_C.cY v1 v2 z1C * unit' u1 v1 y1
        rw [hRef1_eq.2.1, hRef2_eq.2.1]; dsimp [unit']
        calc O2.cY (r2B (p2B v2)) (r2C v2) z2B * c2.affHom.unit (p1B u2) (p2B v2) y2B *
              O1.cY (r1C u2) (r1B (p1B u2)) y2 * O1.cY (r1C u1) (r1C u2) y1
            = O2.cY (r2B (p2B v2)) (r2C v2) z2B * c2.affHom.unit (p1B u2) (p2B v2) y2B *
              (O1.cY (r1C u2) (r1B (p1B u2)) y2 * O1.cY (r1C u1) (r1C u2) y1) := by ring
          _ = O2.cY (r2B (p2B v2)) (r2C v2) z2B *
              (c2.affHom.unit (p1B u2) (p2B v2) y2B * O1.cY (r1B (p1B u1)) (r1B (p1B u2)) y1B) *
              O1.cY (r1C u1) (r1B (p1B u1)) y1 := by rw [← hC1_sq]; ring
          _ = (O2.cY (r2B (p2B v2)) (r2C v2) z2B * O2.cY (r2B (p2B v1)) (r2B (p2B v2)) z1B) *
              c2.affHom.unit (p1B u1) (p2B v1) y1B * O1.cY (r1C u1) (r1B (p1B u1)) y1 := by rw [hCocB.1]; ring
          _ = O2.cY (r2C v1) (r2C v2) z1C *
              (O2.cY (r2B (p2B v1)) (r2C v1) z1B * c2.affHom.unit (p1B u1) (p2B v1) y1B *
                O1.cY (r1C u1) (r1B (p1B u1)) y1) := by rw [← hC2_sq]; ring
      · change (unit' u2 v2 y2)⁻¹ * O1_C.u1Shift u1 u2 y1 + shift' u2 v2 y2 =
          (O2_C.cY v1 v2 z1C)⁻¹ * shift' u1 v1 y1 + O2_C.u1Shift v1 v2 z1C
        rw [hRef1_eq.2.2, hRef2_eq.2.1, hRef2_eq.2.2]
        have hS1_C2 : O1.phiY (r1C u1) (r1C u2) y1 = y2 := hS1_C.2
        have hS2_B2 : O2.phiY (r2B (p2B v1)) (r2B (p2B v2)) z1B = z2B := hS2_B.2
        have hT1a := (h4hb_cal hO1).2.2.2.1.2.2 (r1C u1) (r1C u2) (r1B (p1B u2)) y1 hS1_C.1 (by dsimp only [opToCalibratedAffine]; rw [hS1_C2]; exact (hO1C_sub u2).1 hy2.1)
        dsimp only [opToCalibratedAffine] at hT1a; rw [hS1_C2] at hT1a
        have hT1b := (h4hb_cal hO1).2.2.2.1.2.2 (r1C u1) (r1B (p1B u1)) (r1B (p1B u2)) y1 ((hO1C_sub u1).1 hy1.1) ((hRef1B.2.1 _ _).1 hSB.1)
        dsimp only [opToCalibratedAffine] at hT1b
        have hT2a := (h4hb_cal hO2).2.2.2.1.2.2 (r2B (p2B v1)) (r2C v1) (r2C v2) z1B hz1B_in (by dsimp only [opToCalibratedAffine]; rw [← hC1.2]; exact hS2_C.1)
        dsimp only [opToCalibratedAffine] at hT2a; rw [← hC1.2] at hT2a
        have hT2b := (h4hb_cal hO2).2.2.2.1.2.2 (r2B (p2B v1)) (r2B (p2B v2)) (r2C v2) z1B hS2_B.1 (by dsimp only [opToCalibratedAffine]; rw [hS2_B2]; exact hz2B_in)
        dsimp only [opToCalibratedAffine] at hT2b; rw [hS2_B2] at hT2b
        have hS1_sq : (O1.cY (r1C u2) (r1B (p1B u2)) y2)⁻¹ * O1.u1Shift (r1C u1) (r1C u2) y1 +
            O1.u1Shift (r1C u2) (r1B (p1B u2)) y2 =
            (O1.cY (r1B (p1B u1)) (r1B (p1B u2)) y1B)⁻¹ * O1.u1Shift (r1C u1) (r1B (p1B u1)) y1 +
            O1.u1Shift (r1B (p1B u1)) (r1B (p1B u2)) y1B := by linear_combination hT1b - hT1a
        have hS2_sq : (O2.cY (r2B (p2B v2)) (r2C v2) z2B)⁻¹ * O2.u1Shift (r2B (p2B v1)) (r2B (p2B v2)) z1B +
            O2.u1Shift (r2B (p2B v2)) (r2C v2) z2B =
            (O2.cY (r2C v1) (r2C v2) z1C)⁻¹ * O2.u1Shift (r2B (p2B v1)) (r2C v1) z1B +
            O2.u1Shift (r2C v1) (r2C v2) z1C := by linear_combination hT2a - hT2b
        dsimp [unit', shift']
        have hStep1 : (O2.cY (r2B (p2B v2)) (r2C v2) z2B * c2.affHom.unit (p1B u2) (p2B v2) y2B *
              O1.cY (r1C u2) (r1B (p1B u2)) y2)⁻¹ * O1.u1Shift (r1C u1) (r1C u2) y1 +
            ((O2.cY (r2B (p2B v2)) (r2C v2) z2B)⁻¹ *
              ((c2.affHom.unit (p1B u2) (p2B v2) y2B)⁻¹ * O1.u1Shift (r1C u2) (r1B (p1B u2)) y2 +
                c2.affHom.shift (p1B u2) (p2B v2) y2B) +
              O2.u1Shift (r2B (p2B v2)) (r2C v2) z2B) =
            (O2.cY (r2B (p2B v2)) (r2C v2) z2B)⁻¹ *
              ((c2.affHom.unit (p1B u2) (p2B v2) y2B)⁻¹ *
                ((O1.cY (r1C u2) (r1B (p1B u2)) y2)⁻¹ * O1.u1Shift (r1C u1) (r1C u2) y1 +
                  O1.u1Shift (r1C u2) (r1B (p1B u2)) y2) +
                c2.affHom.shift (p1B u2) (p2B v2) y2B) +
              O2.u1Shift (r2B (p2B v2)) (r2C v2) z2B := by
          field_simp [hc2_2, hu2_ne, hc1_2]; ring
        rw [hStep1, hS1_sq]
        have hStep2 : (c2.affHom.unit (p1B u2) (p2B v2) y2B)⁻¹ *
              ((O1.cY (r1B (p1B u1)) (r1B (p1B u2)) y1B)⁻¹ * O1.u1Shift (r1C u1) (r1B (p1B u1)) y1 +
                O1.u1Shift (r1B (p1B u1)) (r1B (p1B u2)) y1B) +
            c2.affHom.shift (p1B u2) (p2B v2) y2B =
            (O2.cY (r2B (p2B v1)) (r2B (p2B v2)) z1B)⁻¹ *
              ((c2.affHom.unit (p1B u1) (p2B v1) y1B)⁻¹ * O1.u1Shift (r1C u1) (r1B (p1B u1)) y1 +
                c2.affHom.shift (p1B u1) (p2B v1) y1B) +
            O2.u1Shift (r2B (p2B v1)) (r2B (p2B v2)) z1B := by
          have hInvU : (c2.affHom.unit (p1B u2) (p2B v2) y2B)⁻¹ * (O1.cY (r1B (p1B u1)) (r1B (p1B u2)) y1B)⁻¹ =
              (O2.cY (r2B (p2B v1)) (r2B (p2B v2)) z1B)⁻¹ * (c2.affHom.unit (p1B u1) (p2B v1) y1B)⁻¹ := by
            field_simp [hu1_ne, hu2_ne, hc1B_12, hc2B_12]; linear_combination -hCocB.1
          linear_combination O1.u1Shift (r1C u1) (r1B (p1B u1)) y1 * hInvU + hCocB.2
        rw [hStep2]
        have hInvC2 : (O2.cY (r2B (p2B v2)) (r2C v2) z2B)⁻¹ * (O2.cY (r2B (p2B v1)) (r2B (p2B v2)) z1B)⁻¹ =
            (O2.cY (r2C v1) (r2C v2) z1C)⁻¹ * (O2.cY (r2B (p2B v1)) (r2C v1) z1B)⁻¹ := by
          field_simp [hc2_1, hc2_2, hc2_12, hc2B_12]; linear_combination hC2_sq
        linear_combination ((c2.affHom.unit (p1B u1) (p2B v1) y1B)⁻¹ * O1.u1Shift (r1C u1) (r1B (p1B u1)) y1 +
          c2.affHom.shift (p1B u1) (p2B v1) y1B) * hInvC2 + hS2_sq
    · have hEvN2C : ∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z,
          (∃ v, AtlasInChart O2_C.OY (O2_C.Q (c2.affHom.base x) ab1 ab2 z) v ∧
            AtlasSame O2.OY O2.phiY (r2C v, atlasCoord O2_C.phiY (O2_C.Q (c2.affHom.base x) ab1 ab2 z) v)
              (O2.Q (c2.affHom.base x) ab1 ab2 z)) ∧
          (∀ v, AtlasInChart O2_C.OY (O2_C.Q (c2.affHom.base x) ab1 ab2 z) v →
            AtlasSame O2.OY O2.phiY (r2C v, atlasCoord O2_C.phiY (O2_C.Q (c2.affHom.base x) ab1 ab2 z) v)
              (O2.Q (c2.affHom.base x) ab1 ab2 z) ∧
            O2_C.tau (c2.affHom.base x) ab1 ab2 z v = O2.tau (c2.affHom.base x) ab1 ab2 z (r2C v)) :=
        hArr2.1.continuousAt.eventually (hNear2C.mono fun _ h => h.1)
      have hEvN2B : ∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z,
          (∃ j, AtlasInChart O2_B.OY (O2_B.Q (c2.affHom.base x) ab1 ab2 z) j ∧
            AtlasSame O2.OY O2.phiY (r2B j, atlasCoord O2_B.phiY (O2_B.Q (c2.affHom.base x) ab1 ab2 z) j)
              (O2.Q (c2.affHom.base x) ab1 ab2 z)) ∧
          (∀ j, AtlasInChart O2_B.OY (O2_B.Q (c2.affHom.base x) ab1 ab2 z) j →
            AtlasSame O2.OY O2.phiY (r2B j, atlasCoord O2_B.phiY (O2_B.Q (c2.affHom.base x) ab1 ab2 z) j)
              (O2.Q (c2.affHom.base x) ab1 ab2 z) ∧
            O2_B.tau (c2.affHom.base x) ab1 ab2 z j = O2.tau (c2.affHom.base x) ab1 ab2 z (r2B j)) :=
        hArr2.1.continuousAt.eventually (hNear2B.mono fun _ h => h.1)
      have hEvTo2B : ∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z v,
          AtlasInChart O2_C.OY (O2_C.Q (c2.affHom.base x) ab1 ab2 z) v →
          AtlasInChart O2_B.OY (O2_B.Q (c2.affHom.base x) ab1 ab2 z) (p2B v) :=
        hArr2.1.continuousAt.eventually hO2C_toB
      have hEvMov2 : ∀ᶠ x in 𝓝 (0 : MPt), h4MovingAffineClockAtV1 O2 (c2.affHom.base x) :=
        hArr2.1.continuousAt.eventually hMov2
      have hEvV1 : ∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z, AtlasIn O1_C.OY O1_C.phiY V1 (O1_C.Q x ab1 ab2 z) := by
        rcases (h4hb_cal hO1C).1.2.2.1 with ⟨W1s, hW1sn, hQ1hol⟩
        let K : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
        have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
        have hAB : ∀ a b : Bool, ∀ᶠ x in 𝓝 (0 : MPt), ∀ z ∈ K, AtlasIn O1_C.OY O1_C.phiY V1 (O1_C.Q x a b z) := by
          intro a b
          have hPt : ∀ z0 ∈ K, ∃ (Wx : Set MPt) (Uz : Set (ℂ × ℂ)), Wx ∈ 𝓝 (0 : MPt) ∧ IsOpen Uz ∧ z0 ∈ Uz ∧
              ∀ x ∈ Wx, ∀ z ∈ Uz, AtlasIn O1_C.OY O1_C.phiY V1 (O1_C.Q x a b z) := fun z0 _ => by
            rcases (hRef1C.2.2.2.2.1.self_of_nhds a b z0).1 with ⟨i, hi, _⟩
            rcases hQ1hol a b (0, z0) ⟨mem_of_mem_nhds hW1sn, Set.mem_univ _⟩ with ⟨k, hkEv, hkD⟩
            have hki := (h4hb_same_trans hAt1C (h4hb_same_symm hAt1C (h4hb_in_same_coord hkEv.self_of_nhds)) (h4hb_in_same_coord hi)).1
            have hEq0 : O1_C.phiY k i (atlasCoord O1_C.phiY (O1_C.Q 0 a b z0) k) =
                atlasCoord O1_C.phiY (O1_C.Q 0 a b z0) i :=
              (h4hb_same_trans hAt1C (h4hb_same_symm hAt1C (h4hb_in_same_coord hkEv.self_of_nhds)) (h4hb_in_same_coord hi)).2
            have hCp : ContinuousAt (O1_C.phiY k i) (atlasCoord O1_C.phiY (O1_C.Q 0 a b z0) k) :=
              (hAt1C.2.2.2.1 k i).continuousOn.continuousAt ((hAt1C.2.1 k i).1.mem_nhds hki)
            have hCompQ : ContinuousAt (fun p : MPt × (ℂ × ℂ) =>
                O1_C.phiY k i (atlasCoord O1_C.phiY (O1_C.Q p.1 a b p.2) k)) ((0 : MPt), z0) :=
              ContinuousAt.comp (g := O1_C.phiY k i)
                (f := fun p : MPt × (ℂ × ℂ) => atlasCoord O1_C.phiY (O1_C.Q p.1 a b p.2) k) hCp hkD.continuousAt
            have hJoint : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 ((0 : MPt), z0),
                AtlasInChart O1_C.OY (O1_C.Q p.1 a b p.2) i ∧ atlasCoord O1_C.phiY (O1_C.Q p.1 a b p.2) i ∈ V1 i := by
              filter_upwards [hkEv, hkD.continuousAt.preimage_mem_nhds ((hAt1C.2.1 k i).1.mem_nhds hki),
                hCompQ.preimage_mem_nhds (by dsimp only; rw [hEq0]; exact (hV1o i).mem_nhds (hAllSrc a b z0 i hi))]
                with p hp1 hp2 hp3
              have hS1 : AtlasSame O1_C.OY O1_C.phiY (k, atlasCoord O1_C.phiY (O1_C.Q p.1 a b p.2) k)
                  (i, O1_C.phiY k i (atlasCoord O1_C.phiY (O1_C.Q p.1 a b p.2) k)) := ⟨hp2, rfl⟩
              have hS := h4hb_same_trans hAt1C (h4hb_in_same_coord hp1) hS1
              have hSeq : atlasCoord O1_C.phiY (O1_C.Q p.1 a b p.2) i = O1_C.phiY k i (atlasCoord O1_C.phiY (O1_C.Q p.1 a b p.2) k) := hS.2
              exact ⟨hS.1, by rw [hSeq]; exact hp3⟩
            rw [nhds_prod_eq, Filter.eventually_prod_iff] at hJoint
            rcases hJoint with ⟨Px, hPx, Pz, hPz, hProd⟩
            rcases mem_nhds_iff.mp hPz with ⟨Uz, hUzS, hUzo, hz0U⟩
            exact ⟨{x | Px x}, Uz, hPx, hUzo, hz0U, fun x hx z hz =>
              let h := hProd hx (hUzS hz); ⟨(i, atlasCoord O1_C.phiY (O1_C.Q x a b z) i), h4hb_in_same_coord h.1, h.2⟩⟩
          let WxF : ℂ × ℂ → Set MPt := fun z0 => if hz : z0 ∈ K then (hPt z0 hz).choose else Set.univ
          let UzF : ℂ × ℂ → Set (ℂ × ℂ) := fun z0 => if hz : z0 ∈ K then (hPt z0 hz).choose_spec.choose else ∅
          rcases hK.elim_finite_subcover UzF (fun z0 => by
              by_cases hz : z0 ∈ K
              · simp only [UzF, dite_eq_left hz]; exact (hPt z0 hz).choose_spec.choose_spec.2.1
              · simp only [UzF, dite_eq_right hz]; exact isOpen_empty)
            (fun z0 hz0 => Set.mem_iUnion.mpr ⟨z0, by simp only [UzF, dite_eq_left hz0]; exact (hPt z0 hz0).choose_spec.choose_spec.2.2.1⟩)
            with ⟨s, hs⟩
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
        have h4 : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b : Bool, ∀ z ∈ K, AtlasIn O1_C.OY O1_C.phiY V1 (O1_C.Q x a b z) := by
          rw [Filter.eventually_all]; intro a; rw [Filter.eventually_all]; intro b; exact hAB a b
        filter_upwards [(h4hb_cal hO1C).1.2.2.2, h4] with x hSkyx hKc a b z
        have hDisk : ∀ (c : Bool) (u : ℂ), ∃ c' w, P1Same c u c' w ∧ w ∈ Metric.closedBall (0 : ℂ) 1 := by
          intro c u; by_cases hu : ‖u‖ ≤ 1
          · exact ⟨c, u, Or.inl ⟨rfl, rfl⟩, by simpa [Metric.mem_closedBall] using hu⟩
          · have hlt : 1 < ‖u‖ := lt_of_not_ge hu
            have hnz : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hlt; linarith
            exact ⟨!c, u⁻¹, Or.inr ⟨by cases c <;> decide, hnz, rfl⟩,
              by rw [Metric.mem_closedBall, dist_zero_right, norm_inv]; exact inv_le_one_of_one_le₀ hlt.le⟩
        rcases hDisk a z.1 with ⟨a1, w1, hp1, hw1⟩; rcases hDisk b z.2 with ⟨b1, w2, hp2, hw2⟩
        rcases hKc a1 b1 (w1, w2) ⟨hw1, hw2⟩ with ⟨p, hps, hpV⟩
        exact ⟨p, h4hb_same_trans hAt1C (hSkyx.1 a b z a1 b1 (w1, w2) ⟨hp1, hp2⟩) hps, hpV⟩
      filter_upwards [hEvV1, hRef1C.2.2.2.2.1, hRef1B.2.2.2.2.1, hO1C_toB, hEvN2C, hEvN2B, hEvTo2B,
        hEvMov2, (h4hb_cal hO1).2.2.2.2.1, hArr2.2.2.2.2.2.2.2.2.2.2.2.2.2]
        with x hV1x hN1C hN1B h1CtoB hN2C hN2B h2CtoB hMov2x hTau1x ⟨r1, r2, hSkyB⟩
      refine ⟨r1, r2, fun a b z => ?_⟩
      set a' := (r1 a z.1).1; set b' := (r2 b z.2).1; set z' := ((r1 a z.1).2, (r2 b z.2).2)
      rcases hV1x a b z with ⟨⟨u0, y0⟩, hu0s, hy0V⟩
      have hu0In : AtlasInChart O1_C.OY (O1_C.Q x a b z) u0 := hu0s.1
      have hy0Eq : y0 = atlasCoord O1_C.phiY (O1_C.Q x a b z) u0 := hu0s.2.symm
      have hu0B : AtlasInChart O1_B.OY (O1_B.Q x a b z) (p1B u0) := h1CtoB a b z u0 hu0In
      have hCoord0B : atlasCoord O1_B.phiY (O1_B.Q x a b z) (p1B u0) = Φ1 u0 y0 := by
        have h1 := (hN1C a b z).2 u0 hu0In |>.1; rw [← hy0Eq] at h1
        have h2 := (hN1B a b z).2 (p1B u0) hu0B |>.1
        exact (h4hb_same_trans hAt1 h1 (h4hb_same_symm hAt1 h2)).2.symm
      have hy0V' : y0 ∈ V1 u0 := hy0V
      have hS0B : AtlasSame O1_B.OY O1_B.phiY (O1_B.Q x a b z) (p1B u0, Φ1 u0 y0) := by
        rw [← hCoord0B]; exact h4hb_in_same_coord hu0B
      have hMf0 := h4hb_mapsTo_eval hAt2B hArr2.2.2.2.2.2.2.1.1 (p := (p1B u0, Φ1 u0 y0))
        ((hO1C_sub u0).2 hy0V'.1).2
        (h4hb_mapsTo_congr hAt1B hAt2B hS0B
          (h4hb_same_refl hAt2B ((hAt2B.2.1 _ _).2 (h4hb_same_symm hAt2B (hSkyB a b z).1.choose_spec.2.2).1)) (hSkyB a b z).1)
      rcases (hN2C a' b' z').1 with ⟨v0, hv0, hSv0⟩
      have hv0B : AtlasInChart O2_B.OY (O2_B.Q (c2.affHom.base x) a' b' z') (p2B v0) := h2CtoB a' b' z' v0 hv0
      set y20 := atlasCoord O2_C.phiY (O2_C.Q (c2.affHom.base x) a' b' z') v0
      have hCoord20 : atlasCoord O2_B.phiY (O2_B.Q (c2.affHom.base x) a' b' z') (p2B v0) = Φ2 v0 y20 := by
        have h2 := (hN2B a' b' z').2 (p2B v0) hv0B |>.1
        exact (h4hb_same_trans hAt2 hSv0 (h4hb_same_symm hAt2 h2)).2.symm
      have hSf0 : AtlasSame O2_C.OY O2_C.phiY (f' (u0, y0)) (O2_C.Q (c2.affHom.base x) a' b' z') :=
        h4hb_same_trans hAt2C
          (hDet2C _ v0 _ y20 (hf'Spec u0 y0 hy0V).1.1 (h4hb_in_mem hAt2C hv0).2
            (h4hb_same_trans hAt2B (h4hb_same_symm hAt2B (hf'Spec u0 y0 hy0V).2)
              (h4hb_same_trans hAt2B hMf0 (by rw [← hCoord20]; exact h4hb_in_same_coord hv0B))))
          (h4hb_same_symm hAt2C (h4hb_in_same_coord hv0))
      refine ⟨⟨(u0, y0), hu0s, hy0V, hSf0⟩, fun u v hu hyV hfv hvQ => ?_⟩
      set y := atlasCoord O1_C.phiY (O1_C.Q x a b z) u
      have huB : AtlasInChart O1_B.OY (O1_B.Q x a b z) (p1B u) := h1CtoB a b z u hu
      have hvB : AtlasInChart O2_B.OY (O2_B.Q (c2.affHom.base x) a' b' z') (p2B v) := h2CtoB a' b' z' v hvQ
      have hS1C := (hN1C a b z).2 u hu
      have hS1B := (hN1B a b z).2 (p1B u) huB
      have hS2C := (hN2C a' b' z').2 v hvQ
      have hS2B := (hN2B a' b' z').2 (p2B v) hvB
      have hEq1B : atlasCoord O1_B.phiY (O1_B.Q x a b z) (p1B u) = Φ1 u y :=
        (h4hb_same_trans hAt1 hS1C.1 (h4hb_same_symm hAt1 hS1B.1)).2.symm
      have hEq2B : atlasCoord O2_B.phiY (O2_B.Q (c2.affHom.base x) a' b' z') (p2B v) =
          atlasCoord O2_B.phiY (c2.affHom.f (p1B u, Φ1 u y)) (p2B v) := by
        have hS1B_eq : AtlasSame O1_B.OY O1_B.phiY (O1_B.Q x a b z) (p1B u, Φ1 u y) := by
          rw [← hEq1B]; exact h4hb_in_same_coord huB
        have hMf := h4hb_mapsTo_eval hAt2B hArr2.2.2.2.2.2.2.1.1 (p := (p1B u, Φ1 u y))
          ((hO1C_sub u).2 hyV.1).2
          (h4hb_mapsTo_congr hAt1B hAt2B hS1B_eq
            (h4hb_same_refl hAt2B ((hAt2B.2.1 _ _).2 (h4hb_same_symm hAt2B (hSkyB a b z).1.choose_spec.2.2).1)) (hSkyB a b z).1)
        exact (h4hb_same_trans hAt2B hMf (h4hb_in_same_coord hvB)).2.symm
      have hT1 : O1_B.tau x a b z (p1B u) = (O1.cY (r1C u) (r1B (p1B u)) y)⁻¹ * O1_C.tau x a b z u +
          O1.u1Shift (r1C u) (r1B (p1B u)) y := by
        rw [hS1C.2, hS1B.2]
        have hIn1 := (h4hb_same_symm hAt1 hS1C.1).1
        have hIn2 := (h4hb_same_symm hAt1 hS1B.1).1
        have hEqy : atlasCoord O1.phiY (O1.Q x a b z) (r1C u) = y := (h4hb_same_symm hAt1 hS1C.1).2
        have h := hTau1x.2.2.2.1 a b z (r1C u) (r1B (p1B u)) hIn1 hIn2
        dsimp only [opToCalibratedAffine] at h; rwa [hEqy] at h
      have hTB : O2_B.tau (c2.affHom.base x) a' b' z' (p2B v) =
          (c2.affHom.unit (p1B u) (p2B v) (Φ1 u y))⁻¹ * O1_B.tau x a b z (p1B u) +
          c2.affHom.shift (p1B u) (p2B v) (Φ1 u y) := by
        have h := (hSkyB a b z).2 (p1B u) (p2B v) huB
          (by dsimp only [opToCalibratedAffine]; rw [hEq1B]; exact ((hO1C_sub u).2 hyV.1).2)
          (by dsimp only [opToCalibratedAffine]; rw [hEq1B]; exact (hf'Coord u y v hyV hfv).1) hvB
        dsimp only [opToCalibratedAffine] at h; rwa [hEq1B] at h
      have hT2 : O2_C.tau (c2.affHom.base x) a' b' z' v =
          (O2.cY (r2B (p2B v)) (r2C v) (atlasCoord O2_B.phiY (c2.affHom.f (p1B u, Φ1 u y)) (p2B v)))⁻¹ *
            O2_B.tau (c2.affHom.base x) a' b' z' (p2B v) +
          O2.u1Shift (r2B (p2B v)) (r2C v) (atlasCoord O2_B.phiY (c2.affHom.f (p1B u, Φ1 u y)) (p2B v)) := by
        rw [hS2C.2, hS2B.2]
        have hIn1 := (h4hb_same_symm hAt2 hS2B.1).1
        have hIn2 := (h4hb_same_symm hAt2 hS2C.1).1
        have hEq2 : atlasCoord O2.phiY (O2.Q (c2.affHom.base x) a' b' z') (r2B (p2B v)) =
            atlasCoord O2_B.phiY (O2_B.Q (c2.affHom.base x) a' b' z') (p2B v) := (h4hb_same_symm hAt2 hS2B.1).2
        have h := hMov2x a' b' z' (r2B (p2B v)) (r2C v) hIn1 hIn2
        dsimp only [opToCalibratedAffine] at h; rwa [hEq2, hEq2B] at h
      change O2_C.tau (c2.affHom.base x) a' b' z' v = (unit' u v y)⁻¹ * O1_C.tau x a b z u + shift' u v y
      have hne1 := h4hb_c_ne hAt1 hLb1 ((hO1C_sub u).1 hyV.1)
      have hne2 := (hArr2.2.2.2.2.2.2.2.2.2.2.2.1 (p1B u) (Φ1 u y) (p2B v) ((hO1C_sub u).2 hyV.1).2 (hf'Coord u y v hyV hfv).1).1
      have hIn2B : atlasCoord O2_B.phiY (c2.affHom.f (p1B u, Φ1 u y)) (p2B v) ∈ O2.OY (r2B (p2B v)) (r2C v) := by
        rw [← hEq2B]
        exact (h4hb_same_trans hAt2 hS2B.1 (h4hb_same_symm hAt2 hS2C.1)).1
      have hne3 := h4hb_c_ne hAt2 hLb2 hIn2B
      rw [hT2, hTB, hT1]; dsimp [unit', shift']; field_simp [hne1, hne2, hne3]; ring
  refine ⟨h', rfl, hArr', hAllSrc, hAllTgt,
    fun u v y hy hv => ⟨(hf'Coord u y v hy hv).1, (hf'Coord u y v hy hv).2, rfl, rfl,
      (h4hb_same_trans hAt2B (hf'Spec u y hy).2 (hTo2B_same _ _ _ _ (h4hb_in_same_coord hv))).2⟩,
    fun u v y2 hy2 hu => ?_⟩
  have hS_inv : AtlasSame O1_B.OY O1_B.phiY (c2.affHom.fInv (p2B v, Φ2 v y2))
      (p1B u, Φ1 u (atlasCoord O1_C.phiY (g' (v, y2)) u)) :=
    h4hb_same_trans hAt1B (hg'Spec v y2 hy2).2 (hTo1B_same _ _ _ _ (h4hb_in_same_coord hu))
  have hMpB : AtlasMapsTo O2_B.OY O2_B.phiY O1_B.OY O1_B.phiY c2.affHom.Vtgt c2.affHom.fInv
      (p2B v, Φ2 v y2) (p1B u, Φ1 u (atlasCoord O1_C.phiY (g' (v, y2)) u)) :=
    ⟨(p2B v, Φ2 v y2), h4hb_same_refl hAt2B ((hO2C_sub v).2 hy2.1.1), hy2.1.2, hS_inv⟩
  have huU : atlasCoord O1_C.phiY (g' (v, y2)) u ∈ O1_C.UY u := (h4hb_in_mem hAt1C hu).2
  have hMfB := h4hb_mapsTo_eval hAt2B hArr2.2.2.2.2.2.2.1.1 ((hO1C_sub u).2 huU).2 (hArr2.2.2.2.2.2.2.2.2.2.1 _ _ hMpB)
  exact ⟨hy2.1.2, (hg'Coord v y2 u hy2 hu).1, (hg'Coord v y2 u hy2 hu).2, ⟨huU, v, y2, hy2.1, hMfB⟩, hS_inv⟩

/-! ### 3. Sub-Lemma 2: Three-Fold Phase-Space Factorization (`h4hb_c2_conj_phase3`) -/

private lemma h4hb_c2_conj_phase3 {Lam : ℂ} {ι κ γ δ : Type} {m n : ℕ}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1_B : IndependentOperatorTuple γ} {O2_B : IndependentOperatorTuple δ}
    {O1_C : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {r1B : γ → ι} {r2B : δ → κ} {r1C : Fin m → ι} {r2C : Fin n → κ}
    {p1B : Fin m → γ} {p2B : Fin n → δ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {c2 : OpPhysicalComparison γ δ} {h' : CalibratedAffineHom (Fin m) (Fin n)}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1B : IsIndependentOperatorObjectV2 Lam O1_B) (hO2B : IsIndependentOperatorObjectV2 Lam O2_B)
    (hO1C : IsIndependentOperatorObjectV2 Lam O1_C) (hO2C : IsIndependentOperatorObjectV2 Lam O2_C)
    (hRef2C : IsOpFiniteRefinementV2 O2 O2_C r2C)
    (hArr2 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_B) (opToCalibratedAffine O2_B) rho E phi psi c2.affHom c2.spin)
    (hArr' : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C) rho E phi psi h' c2.spin)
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
    (hf'Unit : ∀ u v y, y ∈ h'.Vsrc u → AtlasInChart O2_C.OY (h'.f (u, y)) v →
      let y1B := O1.phiY (r1C u) (r1B (p1B u)) y
      AtlasInChart O2_B.OY (c2.affHom.f (p1B u, y1B)) (p2B v) ∧
      let y2B := atlasCoord O2_B.phiY (c2.affHom.f (p1B u, y1B)) (p2B v)
      atlasCoord O2_C.phiY (h'.f (u, y)) v = O2.phiY (r2B (p2B v)) (r2C v) y2B ∧
      h'.unit u v y = O2.cY (r2B (p2B v)) (r2C v) y2B * c2.affHom.unit (p1B u) (p2B v) y1B * O1.cY (r1C u) (r1B (p1B u)) y)
    (hg'Spec : ∀ u v y2, y2 ∈ h'.Vtgt v → AtlasInChart O1_C.OY (h'.fInv (v, y2)) u →
      let y2B := O2.phiY (r2C v) (r2B (p2B v)) y2
      y2B ∈ c2.affHom.Vtgt (p2B v) ∧ AtlasInChart O1_B.OY (c2.affHom.fInv (p2B v, y2B)) (p1B u) ∧
      atlasCoord O1_C.phiY (h'.fInv (v, y2)) u =
        O1.phiY (r1B (p1B u)) (r1C u) (atlasCoord O1_B.phiY (c2.affHom.fInv (p2B v, y2B)) (p1B u)) ∧
      atlasCoord O1_C.phiY (h'.fInv (v, y2)) u ∈ h'.Vsrc u ∧
      AtlasSame O1_B.OY O1_B.phiY (c2.affHom.fInv (p2B v, y2B))
        (p1B u, O1.phiY (r1C u) (r1B (p1B u)) (atlasCoord O1_C.phiY (h'.fInv (v, y2)) u))) :
    ∀ u v, Set.MapsTo (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))))
        (opCompDtgt O1_C O2_C h' u v) (opCompDtgt O1_B O2_B c2.affHom (p1B u) (p2B v)) ∧
      ∀ q ∈ opCompDtgt O1_C O2_C h' u v,
        opCompPhaseMap O1_B c2.affHom (p1B u) (p2B v)
          (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))) q) =
          f1ContactSymplect (O1.phiY (r1C u) (r1B (p1B u))) (O1.cY (r1C u) (r1B (p1B u)))
            (opCompPhaseMap O1_C h' u v q) ∧
        opCompPhaseMap O1_C h' u v q =
          f1ContactSymplect (O1.phiY (r1B (p1B u)) (r1C u)) (O1.cY (r1B (p1B u)) (r1C u))
            (opCompPhaseMap O1_B c2.affHom (p1B u) (p2B v)
              (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))) q)) := by
  have hAt1 := h4hb_at hO1; have hAt2 := h4hb_at hO2
  have hAt1B := h4hb_at hO1B; have hAt2B := h4hb_at hO2B
  have hAt1C := h4hb_at hO1C; have hAt2C := h4hb_at hO2C
  have hLb1 := h4hb_lb hO1; have hLb2 := h4hb_lb hO2
  intro u v
  have hSub : ∀ q ∈ opCompDtgt O1_C O2_C h' u v,
      let q2B := f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))) q
      q2B ∈ opCompDtgt O1_B O2_B c2.affHom (p1B u) (p2B v) ∧
      opCompPhaseMap O1_B c2.affHom (p1B u) (p2B v) q2B =
        f1ContactSymplect (O1.phiY (r1C u) (r1B (p1B u))) (O1.cY (r1C u) (r1B (p1B u)))
          (opCompPhaseMap O1_C h' u v q) ∧
      opCompPhaseMap O1_C h' u v q =
        f1ContactSymplect (O1.phiY (r1B (p1B u)) (r1C u)) (O1.cY (r1B (p1B u)) (r1C u))
          (opCompPhaseMap O1_B c2.affHom (p1B u) (p2B v) q2B) := by
    intro q ⟨hqU, hy2V, hgIn, hPh1C⟩
    set y2C := f1PhaseToContact q
    set y1C := atlasCoord O1_C.phiY (h'.fInv (v, y2C)) u
    set y2B := O2.phiY (r2C v) (r2B (p2B v)) y2C
    set y1B := O1.phiY (r1C u) (r1B (p1B u)) y1C
    set q2B := f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))) q
    have hq0 : q.2 0 ≠ 0 := (h4hb_uop hO2C v).1 hqU
    have hy2U : y2C ∈ O2_C.UY v := (hArr'.2.2.2.2.2.1.1 v).2 hy2V
    have hG := hg'Spec u v y2C hy2V hgIn
    have hy1V : y1C ∈ h'.Vsrc u := hG.2.2.2.1
    have hy1U : y1C ∈ O1_C.UY u := (hArr'.2.2.2.2.1.1 u).2 hy1V
    have hS_inv : AtlasSame O1_B.OY O1_B.phiY (c2.affHom.fInv (p2B v, y2B)) (p1B u, y1B) := hG.2.2.2.2
    have hMpB : AtlasMapsTo O2_B.OY O2_B.phiY O1_B.OY O1_B.phiY c2.affHom.Vtgt c2.affHom.fInv (p2B v, y2B) (p1B u, y1B) :=
      ⟨(p2B v, y2B), h4hb_same_refl hAt2B ((hO2C_sub v).2 hy2U), hG.1, hS_inv⟩
    have hMfB := h4hb_mapsTo_eval hAt2B hArr2.2.2.2.2.2.2.1.1 ((hO1C_sub u).2 hy1U).2 (hArr2.2.2.2.2.2.2.2.2.2.1 _ _ hMpB)
    have hMpC : AtlasMapsTo O2_C.OY O2_C.phiY O1_C.OY O1_C.phiY h'.Vtgt h'.fInv (v, y2C) (u, y1C) :=
      ⟨(v, y2C), h4hb_same_refl hAt2C hy2U, hy2V, h4hb_in_same_coord hgIn⟩
    have hSfC : AtlasSame O2_C.OY O2_C.phiY (h'.f (u, y1C)) (v, y2C) :=
      h4hb_mapsTo_eval hAt2C hArr'.2.2.2.2.2.2.1.1 hy1V (hArr'.2.2.2.2.2.2.2.2.2.1 _ _ hMpC)
    have hq2B_p2c : f1PhaseToContact q2B = y2B :=
      h4hb_symp_p2c (Φ := O2.phiY (r2C v) (r2B (p2B v))) (h4hb_c_ne hAt2 hLb2 ((hO2C_sub v).1 hy2U)) hq0
    have hq2B_0 : q2B.2 0 = (O2.cY (r2C v) (r2B (p2B v)) y2C)⁻¹ * q.2 0 := by
      simp [q2B, y2C, f1ContactSymplect, f1ContactToPhase]
    have hC2inv : (O2.cY (r2C v) (r2B (p2B v)) y2C)⁻¹ = O2.cY (r2B (p2B v)) (r2C v) y2B := by
      have h := hLb2.2.2 (r2C v) (r2B (p2B v)) (r2C v) y2C ((hO2C_sub v).1 hy2U)
        (hAt2.2.2.2.2.1 (r2C v) (r2B (p2B v)) ((hO2C_sub v).1 hy2U))
      rw [hLb2.2.1 (r2C v) y2C ((hRef2C.1 v).2.1 hy2U)] at h
      exact inv_eq_of_mul_eq_one_left h
    have hS_inv_eq : atlasCoord O1_B.phiY (c2.affHom.fInv (p2B v, y2B)) (p1B u) = y1B := hS_inv.2
    have hMfB_eq : atlasCoord O2_B.phiY (c2.affHom.f (p1B u, y1B)) (p2B v) = y2B := hMfB.2
    have hPh1B_eq : opCompPhaseMap O1_B c2.affHom (p1B u) (p2B v) q2B =
        f1ContactSymplect (O1.phiY (r1C u) (r1B (p1B u))) (O1.cY (r1C u) (r1B (p1B u))) (opCompPhaseMap O1_C h' u v q) := by
      simp only [opCompPhaseMap, hq2B_p2c, hq2B_0, hS_inv_eq, f1ContactSymplect]
      have hu1_ne : h'.unit u v y1C ≠ 0 := (hArr'.2.2.2.2.2.2.2.2.2.2.2.1 u y1C v hy1V hSfC.1).1
      have hP1 : f1PhaseToContact (f1ContactToPhase y1C (h'.unit u v y1C * q.2 0)) = y1C :=
        h4hb_recovers y1C (mul_ne_zero hu1_ne hq0)
      have hUnitEq := (hf'Unit u v y1C hy1V hSfC.1).2.2
      rw [hP1]
      have hXi : c2.affHom.unit (p1B u) (p2B v) y1B * ((O2.cY (r2C v) (r2B (p2B v)) y2C)⁻¹ * q.2 0) =
          (O1.cY (r1C u) (r1B (p1B u)) y1C)⁻¹ * (h'.unit u v y1C * q.2 0) := by
        rw [hUnitEq, hMfB_eq, hC2inv]
        field_simp [h4hb_c_ne hAt1 hLb1 ((hO1C_sub u).1 hy1U)]
        ring
      change f1ContactToPhase y1B (c2.affHom.unit (p1B u) (p2B v) y1B * ((O2.cY (r2C v) (r2B (p2B v)) y2C)⁻¹ * q.2 0)) =
          f1ContactToPhase y1B ((O1.cY (r1C u) (r1B (p1B u)) y1C)⁻¹ * (h'.unit u v y1C * q.2 0))
      rw [hXi]
    refine ⟨⟨(hO2C_ph v).2 hqU, by rw [hq2B_p2c]; exact hG.1,
        by rw [hq2B_p2c]; exact hS_inv.1,
        by rw [hPh1B_eq]; exact (hO1C_ph u).2 hPh1C⟩, hPh1B_eq, ?_⟩
    rw [hPh1B_eq, h4hb_symp_inv hO1 ((hO1C_ph u).1 hPh1C)]
  exact ⟨fun q hq => (hSub q hq).1, fun q hq => (hSub q hq).2⟩

/-! ### 4. Sub-Lemma 3: Germ Equivalence with Conjugated Composition (`h4hb_c2_conj_germ`) -/

private lemma h4hb_c2_conj_germ {Lam : ℂ} {ι κ γ δ : Type} {m n : ℕ}
    [Fintype γ] [Fintype δ]
    (hA1 : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hB1 : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1_B : IndependentOperatorTuple γ} {O2_B : IndependentOperatorTuple δ}
    {O1_C : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {r1B : γ → ι} {r2B : δ → κ} {r1C : Fin m → ι} {r2C : Fin n → κ}
    {p1B : Fin m → γ} {p2B : Fin n → δ}
    {h_from1B : CalibratedAffineHom γ ι} {h_to2B : CalibratedAffineHom κ δ}
    {h_from1C : CalibratedAffineHom (Fin m) ι} {h_to2C : CalibratedAffineHom κ (Fin n)}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h2_O : CalibratedAffineHom ι κ} {c2 : OpPhysicalComparison γ δ}
    {h' : CalibratedAffineHom (Fin m) (Fin n)}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1B : IsIndependentOperatorObjectV2 Lam O1_B) (hO2B : IsIndependentOperatorObjectV2 Lam O2_B)
    (hO1C : IsIndependentOperatorObjectV2 Lam O1_C) (hO2C : IsIndependentOperatorObjectV2 Lam O2_C)
    (hRef1B : IsOpFiniteRefinementV2 O1 O1_B r1B) (hRef2B : IsOpFiniteRefinementV2 O2 O2_B r2B)
    (hRef1C : IsOpFiniteRefinementV2 O1 O1_C r1C) (hRef2C : IsOpFiniteRefinementV2 O2 O2_C r2C)
    (hSky2 : h4HasLocalSkyModuleDataV1 O2 (c2.affHom.base 0))
    (hSky2B : h4HasLocalSkyModuleDataV1 O2_B (c2.affHom.base 0))
    (hSky2C : h4HasLocalSkyModuleDataV1 O2_C (c2.affHom.base 0))
    (hNear2B : h4IsOpRefinementNear O2 O2_B r2B (c2.affHom.base 0))
    (hNear2C : h4IsOpRefinementNear O2 O2_C r2C (c2.affHom.base 0))
    (hFrom1BB : h_from1B.base = id) (hFrom1BV : h_from1B.Vsrc = O1_B.UY)
    (hFrom1BF : h_from1B.f = fun p => (r1B p.1, p.2))
    (hFrom1BC : IsCalibratedAffineComparison (opToCalibratedAffine O1_B) (opToCalibratedAffine O1) h_from1B)
    (hTo2BB : h_to2B.base = id) (hTo2BV : h_to2B.Vtgt = O2_B.UY)
    (hTo2BI : h_to2B.fInv = fun p => (r2B p.1, p.2))
    (hTo2BC : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2_B) h_to2B)
    (hTo2BCov : ∀ a b z j, AtlasInChart O2.OY (O2.Q (c2.affHom.base 0) a b z) j →
      atlasCoord O2.phiY (O2.Q (c2.affHom.base 0) a b z) j ∈ h_to2B.Vsrc j)
    (hFrom1CB : h_from1C.base = id) (hFrom1CV : h_from1C.Vsrc = O1_C.UY)
    (hFrom1CF : h_from1C.f = fun p => (r1C p.1, p.2))
    (hFrom1CC : IsCalibratedAffineComparison (opToCalibratedAffine O1_C) (opToCalibratedAffine O1) h_from1C)
    (hTo2CB : h_to2C.base = id) (hTo2CV : h_to2C.Vtgt = O2_C.UY)
    (hTo2CI : h_to2C.fInv = fun p => (r2C p.1, p.2))
    (hTo2CC : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2_C) h_to2C)
    (hTo2CCov : ∀ a b z j, AtlasInChart O2.OY (O2.Q (c2.affHom.base 0) a b z) j →
      atlasCoord O2.phiY (O2.Q (c2.affHom.base 0) a b z) j ∈ h_to2C.Vsrc j)
    (hArr2O : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h2_O c2.spin)
    (hArr2 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_B) (opToCalibratedAffine O2_B) rho E phi psi c2.affHom c2.spin)
    (hG2 : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_B) (opToCalibratedAffine O2_B)
      (c2.affHom, c2.spin)
      (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1B h2_O) h_to2B, c2.spin))
    (hO1C_sub : ∀ a, O1_C.UY a ⊆ O1.OY (r1C a) (r1B (p1B a)) ∧
      Set.MapsTo (O1.phiY (r1C a) (r1B (p1B a))) (O1_C.UY a) (O1_B.UY (p1B a) ∩ c2.affHom.Vsrc (p1B a)))
    (hO2C_sub : ∀ b, O2_C.UY b ⊆ O2.OY (r2C b) (r2B (p2B b)) ∧
      Set.MapsTo (O2.phiY (r2C b) (r2B (p2B b))) (O2_C.UY b) (O2_B.UY (p2B b)))
    (hO1C_toB : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z u, AtlasInChart O1_C.OY (O1_C.Q x a b z) u →
      AtlasInChart O1_B.OY (O1_B.Q x a b z) (p1B u))
    (hO2C_toB : ∀ᶠ x in 𝓝 (c2.affHom.base 0), ∀ a b z v, AtlasInChart O2_C.OY (O2_C.Q x a b z) v →
      AtlasInChart O2_B.OY (O2_B.Q x a b z) (p2B v))
    (hBaseEq0 : h'.base = c2.affHom.base)
    (hArr' : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C) rho E phi psi h' c2.spin)
    (hAllSrc : ∀ a b z u, AtlasInChart O1_C.OY (O1_C.Q 0 a b z) u → atlasCoord O1_C.phiY (O1_C.Q 0 a b z) u ∈ h'.Vsrc u)
    (hf'Spec : ∀ u v y, y ∈ h'.Vsrc u → AtlasInChart O2_C.OY (h'.f (u, y)) v →
      let y1B := O1.phiY (r1C u) (r1B (p1B u)) y
      AtlasInChart O2_B.OY (c2.affHom.f (p1B u, y1B)) (p2B v) ∧
      let y2B := atlasCoord O2_B.phiY (c2.affHom.f (p1B u, y1B)) (p2B v)
      atlasCoord O2_C.phiY (h'.f (u, y)) v = O2.phiY (r2B (p2B v)) (r2C v) y2B ∧
      h'.unit u v y = O2.cY (r2B (p2B v)) (r2C v) y2B * c2.affHom.unit (p1B u) (p2B v) y1B * O1.cY (r1C u) (r1B (p1B u)) y ∧
      h'.shift u v y = (O2.cY (r2B (p2B v)) (r2C v) y2B)⁻¹ *
        ((c2.affHom.unit (p1B u) (p2B v) y1B)⁻¹ * O1.u1Shift (r1C u) (r1B (p1B u)) y +
          c2.affHom.shift (p1B u) (p2B v) y1B) +
        O2.u1Shift (r2B (p2B v)) (r2C v) y2B ∧
      y2B = O2.phiY (r2C v) (r2B (p2B v)) (atlasCoord O2_C.phiY (h'.f (u, y)) v)) :
    CalibratedAffineComparisonGermEq (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
      h' (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1C h2_O) h_to2C) := by
  let x2 : MPt := c2.affHom.base 0
  let C1 := opToCalibratedAffine O1; let C2 := opToCalibratedAffine O2
  let C1B := opToCalibratedAffine O1_B; let C2B := opToCalibratedAffine O2_B
  let C1C := opToCalibratedAffine O1_C; let C2C := opToCalibratedAffine O2_C
  have hAt1 := h4hb_at hO1; have hAt2 := h4hb_at hO2
  have hAt1B := h4hb_at hO1B; have hAt2B := h4hb_at hO2B
  have hAt1C := h4hb_at hO1C; have hAt2C := h4hb_at hO2C
  have hLb1 := h4hb_lb hO1; have hLb2 := h4hb_lb hO2
  let Φ1 : Fin m → P9Pt → P9Pt := fun u => O1.phiY (r1C u) (r1B (p1B u))
  let hM1 := h4CompAffHom C1 h_from1C h2_O
  let hM1B := h4CompAffHom C1 h_from1B h2_O
  let hComp := h4CompAffHom C2 hM1 h_to2C
  let hCompB := h4CompAffHom C2 hM1B h_to2B
  rcases hG2.1 with ⟨hB_G2, VG2, hVG2_nb, hVG2_in, hVG2_map, hVG2_us⟩
  have hBaseEq : h'.base =ᶠ[𝓝 (0 : MPt)] hComp.base := by
    have h1 : hComp.base = h2_O.base := by funext x; simp [hComp, hM1, h4CompAffHom, hFrom1CB, hTo2CB]
    have h2 : hCompB.base = h2_O.base := by funext x; simp [hCompB, hM1B, h4CompAffHom, hFrom1BB, hTo2BB]
    rw [hBaseEq0, h1]; exact hB_G2.trans (Filter.EventuallyEq.of_eq h2)
  rcases hB1.2.2.2.2.1.2.2 hO1 hO1C hRef1C hFrom1CV hFrom1CF hFrom1CC with ⟨W1C_s, hW1C_nb, hW1C_all, hW1C_eq⟩
  rcases hB1.2.2.2.2.1.2.2 hO1 hO1B hRef1B hFrom1BV hFrom1BF hFrom1BC with ⟨W1B_s, hW1B_nb, hW1B_all, hW1B_eq⟩
  rcases hA1.2.2.2.2.2.1.2.2.2.1 hO2 hO2B hRef2B hSky2 hSky2B hNear2B hTo2BV hTo2BI hTo2BC with
    ⟨Φ2B, hPhi2B_eq, _, hPhi2B_0⟩
  rcases hA1.2.2.2.2.2.1.2.2.2.1 hO2 hO2C hRef2C hSky2 hSky2C hNear2C hTo2CV hTo2CI hTo2CC with
    ⟨Φ2C, hPhi2C_eq, _, hPhi2C_0⟩
  let W_2B_0 : δ → Set P9Pt := fun j => interior {w ∈ O2_B.UY j | Φ2B j w = 0}
  let W_2C_0 : Fin n → Set P9Pt := fun v => interior {w ∈ O2_C.UY v | Φ2C v w = 0}
  have hW2B_all : ∀ a b z j, AtlasInChart O2_B.OY (O2_B.Q x2 a b z) j → atlasCoord O2_B.phiY (O2_B.Q x2 a b z) j ∈ W_2B_0 j := by
    intro a b z j hj; rw [mem_interior_iff_mem_nhds]
    filter_upwards [(hAt2B.1 j).mem_nhds (h4hb_in_mem hAt2B hj).2,
      hA1.2.2.2.2.2.1.2.2.2.2 hO2B hSky2B hj hPhi2B_0] with w hw ⟨u, hu0, z', hj', hEq⟩
    exact ⟨hw, hEq ▸ hu0 a b z' j hj'⟩
  have hW2C_all : ∀ a b z v, AtlasInChart O2_C.OY (O2_C.Q x2 a b z) v → atlasCoord O2_C.phiY (O2_C.Q x2 a b z) v ∈ W_2C_0 v := by
    intro a b z v hv; rw [mem_interior_iff_mem_nhds]
    filter_upwards [(hAt2C.1 v).mem_nhds (h4hb_in_mem hAt2C hv).2,
      hA1.2.2.2.2.2.1.2.2.2.2 hO2C hSky2C hv hPhi2C_0] with w hw ⟨u, hu0, z', hv', hEq⟩
    exact ⟨hw, hEq ▸ hu0 a b z' v hv'⟩
  have hM1B_resp := h4hb_compAff_respects (h4hb_cal hO1) hFrom1BC.2.2.2.2.2.1.1 hArr2O.2.2.2.2.2.2.1.1
  have hCompB_resp := h4hb_compAff_respects (h4hb_cal hO2) hM1B_resp hTo2BC.2.2.2.2.2.1.1
  have hM1_resp := h4hb_compAff_respects (h4hb_cal hO1) hFrom1CC.2.2.2.2.2.1.1 hArr2O.2.2.2.2.2.2.1.1
  have hComp_resp := h4hb_compAff_respects (h4hb_cal hO2) hM1_resp hTo2CC.2.2.2.2.2.1.1
  have hM1B_coc := h4hb_compAff_cocycle (h4hb_cal hO1) hFrom1BC.2.2.2.2.2.1.1
    hFrom1BC.2.2.2.2.2.2.2.2.2.2.2.1 hArr2O.2.2.2.2.2.2.2.2.2.2.2.2.1
    (fun j w k a b => (hFrom1BC.2.2.2.2.2.2.2.2.2.2.1 j w k a b).1)
    (fun j w k a b => (hArr2O.2.2.2.2.2.2.2.2.2.2.2.1 j w k a b).1)
  have hM1_coc := h4hb_compAff_cocycle (h4hb_cal hO1) hFrom1CC.2.2.2.2.2.1.1
    hFrom1CC.2.2.2.2.2.2.2.2.2.2.2.1 hArr2O.2.2.2.2.2.2.2.2.2.2.2.2.1
    (fun j w k a b => (hFrom1CC.2.2.2.2.2.2.2.2.2.2.1 j w k a b).1)
    (fun j w k a b => (hArr2O.2.2.2.2.2.2.2.2.2.2.2.1 j w k a b).1)
  have hComp_coc := h4hb_compAff_cocycle (h4hb_cal hO2) hM1_resp hM1_coc
    hTo2CC.2.2.2.2.2.2.2.2.2.2.2.1
    (h4hb_compAff_unit_ne (fun j w k a b => (hFrom1CC.2.2.2.2.2.2.2.2.2.2.1 j w k a b).1)
      (fun j w k a b => (hArr2O.2.2.2.2.2.2.2.2.2.2.2.1 j w k a b).1))
    (fun j w k a b => (hTo2CC.2.2.2.2.2.2.2.2.2.2.1 j w k a b).1)
  have hComp_uNe := h4hb_compAff_unit_ne
    (h4hb_compAff_unit_ne (fun j w k a b => (hFrom1CC.2.2.2.2.2.2.2.2.2.2.1 j w k a b).1)
      (fun j w k a b => (hArr2O.2.2.2.2.2.2.2.2.2.2.2.1 j w k a b).1))
    (fun j w k a b => (hTo2CC.2.2.2.2.2.2.2.2.2.2.1 j w k a b).1)
  have hComp_eval : ∀ (u : Fin m) (y : P9Pt) (b0 : γ) (i : ι) (v : Fin n),
      y ∈ h'.Vsrc u → y ∈ W1C_s u →
      AtlasInChart O1_B.OY (p1B u, Φ1 u y) b0 →
      O1_B.phiY (p1B u) b0 (Φ1 u y) ∈ VG2 b0 →
      O1_B.phiY (p1B u) b0 (Φ1 u y) ∈ W1B_s b0 →
      AtlasInChart O1.OY (r1C u, y) i →
      O1.phiY (r1C u) i y ∈ h2_O.Vsrc i →
      AtlasInChart O2_C.OY (h'.f (u, y)) v →
      atlasCoord O2_C.phiY (h'.f (u, y)) v ∈ W_2C_0 v →
      atlasCoord O2_B.phiY (c2.affHom.f (p1B u, Φ1 u y)) (p2B v) ∈ W_2B_0 (p2B v) →
      atlasCoord O2_C.phiY (h'.f (u, y)) v ∈ h_to2C.Vsrc (r2C v) →
      atlasCoord O2_B.phiY (c2.affHom.f (p1B u, Φ1 u y)) (p2B v) ∈ h_to2B.Vsrc (r2B (p2B v)) →
      y ∈ hComp.Vsrc u ∧ AtlasSame O2_C.OY O2_C.phiY (h'.f (u, y)) (hComp.f (u, y)) ∧
      h'.unit u v y = hComp.unit u v y ∧ h'.shift u v y = hComp.shift u v y := by
    intro u y b0 i v hyV hyW1C hb0In hb0VG2 hb0W1B hiIn hyi2O hfv hz2CW hz2BW hz2CS hz2BS
    have hyU : y ∈ O1_C.UY u := (hArr'.2.2.2.2.1.1 u).2 hyV
    let y1B := Φ1 u y
    let yb0 := O1_B.phiY (p1B u) b0 y1B
    let yi := O1.phiY (r1C u) i y
    let z2C := atlasCoord O2_C.phiY (h'.f (u, y)) v
    let z2B := atlasCoord O2_B.phiY (c2.affHom.f (p1B u, y1B)) (p2B v)
    have hF := hf'Spec u v y hyV hfv
    have hSb0 : AtlasSame O1_B.OY O1_B.phiY (p1B u, y1B) (b0, yb0) := ⟨hb0In, rfl⟩
    have hSb0_O : AtlasSame O1.OY O1.phiY (r1B (p1B u), y1B) (r1B b0, yb0) :=
      ⟨(hRef1B.2.1 _ _).1 hb0In, by rw [← (hRef1B.2.2.2.2.2.2.1 _ _ _ hb0In).1]⟩
    have hSb0_i : AtlasSame O1.OY O1.phiY (r1B b0, yb0) (i, yi) :=
      h4hb_same_trans hAt1 (h4hb_same_symm hAt1 hSb0_O)
        (h4hb_same_trans hAt1 (h4hb_same_symm hAt1 ⟨(hO1C_sub u).1 hyU, rfl⟩) ⟨hiIn, rfl⟩)
    have hyb0_U : yb0 ∈ O1_B.UY b0 := (h4hb_in_mem hAt1B hb0In).2
    have hE_M1B := h4hb_compAff_eval (h4hb_cal hO1B) (h4hb_cal hO1) (h4hb_cal hO2)
      hArr2O.2.2.2.2.2.2.1.1 hFrom1BC.2.2.2.2.2.2.2.2.2.2.2.1 hArr2O.2.2.2.2.2.2.2.2.2.2.2.2.1
      (fun j w k a b => (hArr2O.2.2.2.2.2.2.2.2.2.2.2.1 j w k a b).1)
      (by rw [hFrom1BV]; exact hyb0_U) hyb0_U (by rw [hFrom1BF]; exact hSb0_i.1)
      (by dsimp only [opToCalibratedAffine, atlasCoord]; rw [hFrom1BF]; dsimp only; rw [hSb0_i.2]; exact hyi2O)
      (by dsimp only [opToCalibratedAffine, atlasCoord]; rw [hFrom1BF]; dsimp only; rw [hSb0_i.2]; exact (hArr2O.2.2.2.2.2.2.1.2 (i, yi) hyi2O).choose_spec.1.self_of_nhds)
    have hM1B_f : AtlasSame O2.OY O2.phiY (hM1B.f (b0, yb0)) (h2_O.f (i, yi)) := by
      have h := hE_M1B.2.1; dsimp only [opToCalibratedAffine, atlasCoord] at h; rw [hFrom1BF] at h; dsimp only at h; rw [hSb0_i.2] at h; exact h
    have hInVG2 : AtlasIn O1_B.OY O1_B.phiY VG2 (p1B u, y1B) := ⟨(b0, yb0), hSb0, hb0VG2⟩
    have hMpC2 : AtlasMapsTo O1_B.OY O1_B.phiY O2_B.OY O2_B.phiY c2.affHom.Vsrc c2.affHom.f (p1B u, y1B) (p2B v, z2B) :=
      ⟨(p1B u, y1B), h4hb_same_refl hAt1B ((hO1C_sub u).2 hyU).1, ((hO1C_sub u).2 hyU).2, h4hb_in_same_coord hF.1⟩
    have hMpCompB := (hVG2_map (p1B u, y1B) (p2B v, z2B) hInVG2).mp hMpC2
    have h2O_B : AtlasSame O2.OY O2.phiY (h2_O.f (i, yi)) (r2B (p2B v), z2B) := by
      rcases hMpCompB with ⟨r0, hSr0, hr0V, hfr0⟩
      rcases hr0V.2 with ⟨j0, hj0In, hj0V⟩
      have hr0U : r0.2 ∈ O1_B.UY r0.1 := (hFrom1BC.2.2.2.1.1 r0.1).2 hr0V.1.1
      have hEv2B := h4hb_compAff_eval (h4hb_cal hO1B) (h4hb_cal hO2) (h4hb_cal hO2B)
        hTo2BC.2.2.2.2.2.1.1 hM1B_coc hTo2BC.2.2.2.2.2.2.2.2.2.2.2.1
        (fun j w k a b => (hTo2BC.2.2.2.2.2.2.2.2.2.2.1 j w k a b).1)
        hr0V.1 hr0U hj0In hj0V
        (hTo2BC.2.2.2.2.2.1.2 (j0, atlasCoord O2.phiY (hM1B.f r0) j0) hj0V).choose_spec.1.self_of_nhds
      have hS_t := h4hb_same_trans hAt2B (h4hb_same_symm hAt2B hEv2B.2.1) hfr0
      have hMpF : AtlasMapsTo O2.OY O2.phiY O2_B.OY O2_B.phiY h_to2B.Vsrc h_to2B.f
          (j0, atlasCoord O2.phiY (hM1B.f r0) j0) (p2B v, z2B) :=
        ⟨_, h4hb_same_refl hAt2 ((hTo2BC.2.2.2.1.1 j0).2 hj0V), hj0V, hS_t⟩
      have hMi := hTo2BC.2.2.2.2.2.2.2.1 _ _ hMpF
      have hEvI := h4hb_mapsTo_eval hAt2 hTo2BC.2.2.2.2.2.2.1.1 (by rw [hTo2BV]; exact (h4hb_in_mem hAt2B hF.1).2) hMi
      rw [hTo2BI] at hEvI
      have hSr0_b0 : AtlasSame O1_B.OY O1_B.phiY r0 (b0, yb0) :=
        h4hb_same_trans hAt1B (h4hb_same_symm hAt1B hSr0) hSb0
      have hM1r0 := hM1B_resp r0 (b0, yb0) hr0V.1 hE_M1B.1 hSr0_b0
      exact h4hb_same_trans hAt2 (h4hb_same_symm hAt2 (h4hb_same_trans hAt2 hM1r0 hM1B_f))
        (h4hb_same_trans hAt2 (h4hb_in_same_coord hj0In) (h4hb_same_symm hAt2 hEvI))
    have hvU : z2C ∈ O2_C.UY v := (h4hb_in_mem hAt2C hfv).2
    have hS2_BC : AtlasSame O2.OY O2.phiY (r2B (p2B v), z2B) (r2C v, z2C) :=
      h4hb_same_symm hAt2 ⟨(hO2C_sub v).1 hvU, hF.2.2.2.2.symm⟩
    have h2O_C : AtlasSame O2.OY O2.phiY (h2_O.f (i, yi)) (r2C v, z2C) := h4hb_same_trans hAt2 h2O_B hS2_BC
    have hE_M1B2 := h4hb_compAff_eval (h4hb_cal hO1B) (h4hb_cal hO1) (h4hb_cal hO2)
      hArr2O.2.2.2.2.2.2.1.1 hFrom1BC.2.2.2.2.2.2.2.2.2.2.2.1 hArr2O.2.2.2.2.2.2.2.2.2.2.2.2.1
      (fun j w k a b => (hArr2O.2.2.2.2.2.2.2.2.2.2.2.1 j w k a b).1)
      (by rw [hFrom1BV]; exact hyb0_U) hyb0_U (by rw [hFrom1BF]; exact hSb0_i.1)
      (by dsimp only [opToCalibratedAffine, atlasCoord]; rw [hFrom1BF]; dsimp only; rw [hSb0_i.2]; exact hyi2O)
      (by dsimp only [opToCalibratedAffine, atlasCoord]; rw [hFrom1BF]; dsimp only; rw [hSb0_i.2]; exact h2O_B.1)
    have hE_M1 := h4hb_compAff_eval (h4hb_cal hO1C) (h4hb_cal hO1) (h4hb_cal hO2)
      hArr2O.2.2.2.2.2.2.1.1 hFrom1CC.2.2.2.2.2.2.2.2.2.2.2.1 hArr2O.2.2.2.2.2.2.2.2.2.2.2.2.1
      (fun j w k a b => (hArr2O.2.2.2.2.2.2.2.2.2.2.2.1 j w k a b).1)
      (by rw [hFrom1CV]; exact hyU) hyU (by rw [hFrom1CF]; exact hiIn)
      (by dsimp only [opToCalibratedAffine, atlasCoord]; rw [hFrom1CF]; exact hyi2O)
      (by dsimp only [opToCalibratedAffine, atlasCoord]; rw [hFrom1CF]; exact h2O_C.1)
    have hM1_f : AtlasSame O2.OY O2.phiY (hM1.f (u, y)) (r2C v, z2C) := by
      have h := hE_M1.2.1; dsimp only [opToCalibratedAffine, atlasCoord] at h; rw [hFrom1CF] at h; exact h4hb_same_trans hAt2 h h2O_C
    have hEqM1 : atlasCoord (opToCalibratedAffine O2).phi (hM1.f (u, y)) (r2C v) = z2C := hM1_f.2
    have hU2C := hA1.2.2.2.2.2.1.2.1 hO2 hO2C hRef2C hTo2CV hTo2CI hTo2CC hvU hz2CS
    have hU2B := hA1.2.2.2.2.2.1.2.1 hO2 hO2B hRef2B hTo2BV hTo2BI hTo2BC (h4hb_in_mem hAt2B hF.1).2 hz2BS
    have hE_Comp := h4hb_compAff_eval (h4hb_cal hO1C) (h4hb_cal hO2) (h4hb_cal hO2C)
      hTo2CC.2.2.2.2.2.1.1 hM1_coc hTo2CC.2.2.2.2.2.2.2.2.2.2.2.1
      (fun j w k a b => (hTo2CC.2.2.2.2.2.2.2.2.2.2.1 j w k a b).1)
      hE_M1.1 hyU hM1_f.1 (by rw [hEqM1]; exact hz2CS)
      (by rw [hEqM1]; exact hU2C.1.1)
    have hS_Comp : AtlasSame O2_C.OY O2_C.phiY (hComp.f (u, y)) (v, z2C) := by
      have h := hE_Comp.2.1; rw [hEqM1] at h; exact h4hb_same_trans hAt2C h hU2C.1
    have hM1B_fB := h4hb_same_trans hAt2 hM1B_f h2O_B
    have hEqM1B : atlasCoord (opToCalibratedAffine O2).phi (hM1B.f (b0, yb0)) (r2B (p2B v)) = z2B := hM1B_fB.2
    have hE_CompB := h4hb_compAff_eval (h4hb_cal hO1B) (h4hb_cal hO2) (h4hb_cal hO2B)
      hTo2BC.2.2.2.2.2.1.1 hM1B_coc hTo2BC.2.2.2.2.2.2.2.2.2.2.2.1
      (fun j w k a b => (hTo2BC.2.2.2.2.2.2.2.2.2.2.1 j w k a b).1)
      hE_M1B.1 hyb0_U hM1B_fB.1 (by rw [hEqM1B]; exact hz2BS)
      (by rw [hEqM1B]; exact hU2B.1.1)
    have hS_CompB : AtlasSame O2_B.OY O2_B.phiY (hCompB.f (b0, yb0)) (p2B v, z2B) := by
      have h := hE_CompB.2.1; rw [hEqM1B] at h; exact h4hb_same_trans hAt2B h hU2B.1
    have hUS_B := hVG2_us (p1B u) b0 (p2B v) y1B yb0 ((hO1C_sub u).2 hyU).2 hE_CompB.1 hInVG2 hSb0 hF.1 hS_CompB.1
    have hRef1B_b0 := hRef1B.2.2.2.2.2.2.1 (p1B u) b0 y1B hb0In
    change hCompB.unit b0 (p2B v) yb0 * O1_B.cY (p1B u) b0 y1B = c2.affHom.unit (p1B u) (p2B v) y1B ∧
      (hCompB.unit b0 (p2B v) yb0)⁻¹ * O1_B.u1Shift (p1B u) b0 y1B + hCompB.shift b0 (p2B v) yb0 =
        c2.affHom.shift (p1B u) (p2B v) y1B at hUS_B
    rw [hRef1B_b0.2.1, hRef1B_b0.2.2] at hUS_B
    have hFr1C_us := hW1C_eq u y i hyW1C hiIn
    have hFr1B_us := hW1B_eq b0 yb0 i hb0W1B hSb0_i.1
    have h1C_u : hComp.unit u v y = hM1.unit u (r2C v) y := by
      have h := hE_Comp.2.2.1; rw [hEqM1, hU2C.2, one_mul] at h; exact h
    have hM1_u : hM1.unit u (r2C v) y = h2_O.unit i (r2C v) yi * O1.cY (r1C u) i y := by
      have h := hE_M1.2.2.1; dsimp only [opToCalibratedAffine, atlasCoord] at h
      rw [hFrom1CF] at h; dsimp only at h; rw [hFr1C_us.1] at h; exact h
    have h1B_u : hCompB.unit b0 (p2B v) yb0 = hM1B.unit b0 (r2B (p2B v)) yb0 := by
      have h := hE_CompB.2.2.1; rw [hEqM1B, hU2B.2, one_mul] at h; exact h
    have hM1B_u : hM1B.unit b0 (r2B (p2B v)) yb0 = h2_O.unit i (r2B (p2B v)) yi * O1.cY (r1B b0) i yb0 := by
      have h := hE_M1B2.2.2.1; dsimp only [opToCalibratedAffine, atlasCoord] at h
      rw [hFrom1BF] at h; dsimp only at h; rw [hSb0_i.2, hFr1B_us.1] at h; exact h
    -- Relate h2_O at (i, yi) between charts r2B (p2B v) and r2C v
    have hCoc_2O := hArr2O.2.2.2.2.2.2.2.2.2.2.2.2.1 i i (r2B (p2B v)) (r2C v) yi yi hyi2O hyi2O
      (h4hb_same_refl hAt1 ((hArr2O.2.2.2.2.1.1 i).2 hyi2O)) h2O_B.1 h2O_C.1
    change h2_O.unit i (r2C v) yi * O1.cY i i yi =
        O2.cY (r2B (p2B v)) (r2C v) (atlasCoord O2.phiY (h2_O.f (i, yi)) (r2B (p2B v))) * h2_O.unit i (r2B (p2B v)) yi ∧
      (h2_O.unit i (r2C v) yi)⁻¹ * O1.u1Shift i i yi + h2_O.shift i (r2C v) yi =
        (O2.cY (r2B (p2B v)) (r2C v) (atlasCoord O2.phiY (h2_O.f (i, yi)) (r2B (p2B v))))⁻¹ * h2_O.shift i (r2B (p2B v)) yi +
          O2.u1Shift (r2B (p2B v)) (r2C v) (atlasCoord O2.phiY (h2_O.f (i, yi)) (r2B (p2B v))) at hCoc_2O
    have h2O_B_eq : atlasCoord O2.phiY (h2_O.f (i, yi)) (r2B (p2B v)) = z2B := h2O_B.2
    have hTor1_z : O1.u1Shift i i yi = 0 := (h4hb_cal hO1).2.2.2.1.2.1 i yi ((hArr2O.2.2.2.2.1.1 i).2 hyi2O)
    rw [h2O_B_eq, hLb1.2.1 i yi ((hArr2O.2.2.2.2.1.1 i).2 hyi2O), hTor1_z, mul_one, mul_zero, zero_add] at hCoc_2O
    have hC1_tr1 := hLb1.2.2 (r1C u) (r1B (p1B u)) i y ((hO1C_sub u).1 hyU)
      (h4hb_same_trans hAt1 hSb0_O hSb0_i).1
    have hC1_tr2 := hLb1.2.2 (r1B (p1B u)) (r1B b0) i y1B hSb0_O.1 (by rw [hSb0_O.2]; exact hSb0_i.1)
    rw [hSb0_O.2] at hC1_tr2
    refine ⟨hE_Comp.1, h4hb_same_trans hAt2C (h4hb_in_same_coord hfv) (h4hb_same_symm hAt2C hS_Comp), ?_, ?_⟩
    · rw [hF.2.2.1, h1C_u, hM1_u, ← hUS_B.1, h1B_u, hM1B_u]
      calc O2.cY (r2B (p2B v)) (r2C v) z2B *
            (h2_O.unit i (r2B (p2B v)) yi * O1.cY (r1B b0) i yb0 * O1.cY (r1B (p1B u)) (r1B b0) y1B) *
            O1.cY (r1C u) (r1B (p1B u)) y
          = (O2.cY (r2B (p2B v)) (r2C v) z2B * h2_O.unit i (r2B (p2B v)) yi) *
            ((O1.cY (r1B b0) i yb0 * O1.cY (r1B (p1B u)) (r1B b0) y1B) * O1.cY (r1C u) (r1B (p1B u)) y) := by ring
        _ = h2_O.unit i (r2C v) yi * (O1.cY (r1B (p1B u)) i y1B * O1.cY (r1C u) (r1B (p1B u)) y) := by rw [← hCoc_2O.1, hC1_tr2]
        _ = h2_O.unit i (r2C v) yi * O1.cY (r1C u) i y := by rw [hC1_tr1]
    · have hPhi2C_v : h_to2C.shift (r2C v) v z2C = 0 := by
        have h := hPhi2C_eq v z2C (r2C v) hvU (h4hb_same_refl hAt2 ((hRef2C.1 v).2.1 hvU)).1
          (by rw [(hAt2.2.2.1 (r2C v)).2 z2C ((hRef2C.1 v).2.1 hvU)]; exact hz2CS)
        have hT2z : O2.u1Shift (r2C v) (r2C v) z2C = 0 := (h4hb_cal hO2).2.2.2.1.2.1 (r2C v) z2C ((hRef2C.1 v).2.1 hvU)
        rw [(hAt2.2.2.1 (r2C v)).2 z2C ((hRef2C.1 v).2.1 hvU), hT2z, sub_zero, (interior_subset hz2CW).2] at h
        exact h.symm
      have hPhi2B_v : h_to2B.shift (r2B (p2B v)) (p2B v) z2B = 0 := by
        have h := hPhi2B_eq (p2B v) z2B (r2B (p2B v)) (h4hb_in_mem hAt2B hF.1).2
          (h4hb_same_refl hAt2 ((hRef2B.1 _).2.1 (h4hb_in_mem hAt2B hF.1).2)).1
          (by rw [(hAt2.2.2.1 _).2 z2B ((hRef2B.1 _).2.1 (h4hb_in_mem hAt2B hF.1).2)]; exact hz2BS)
        have hT2z : O2.u1Shift (r2B (p2B v)) (r2B (p2B v)) z2B = 0 :=
          (h4hb_cal hO2).2.2.2.1.2.1 _ z2B ((hRef2B.1 _).2.1 (h4hb_in_mem hAt2B hF.1).2)
        rw [(hAt2.2.2.1 _).2 z2B ((hRef2B.1 _).2.1 (h4hb_in_mem hAt2B hF.1).2), hT2z, sub_zero, (interior_subset hz2BW).2] at h
        exact h.symm
      have h1C_s : hComp.shift u v y = hM1.shift u (r2C v) y := by
        have h := hE_Comp.2.2.2; rw [hEqM1, hU2C.2, hPhi2C_v, inv_one, one_mul, add_zero] at h; exact h
      have hM1_s : hM1.shift u (r2C v) y = (h2_O.unit i (r2C v) yi)⁻¹ * O1.u1Shift (r1C u) i y + h2_O.shift i (r2C v) yi := by
        have h := hE_M1.2.2.2; dsimp only [opToCalibratedAffine, atlasCoord] at h
        rw [hFrom1CF] at h; dsimp only at h; rw [hFr1C_us.2] at h; exact h
      have h1B_s : hCompB.shift b0 (p2B v) yb0 = hM1B.shift b0 (r2B (p2B v)) yb0 := by
        have h := hE_CompB.2.2.2; rw [hEqM1B, hU2B.2, hPhi2B_v, inv_one, one_mul, add_zero] at h; exact h
      have hM1B_s : hM1B.shift b0 (r2B (p2B v)) yb0 =
          (h2_O.unit i (r2B (p2B v)) yi)⁻¹ * O1.u1Shift (r1B b0) i yb0 + h2_O.shift i (r2B (p2B v)) yi := by
        have h := hE_M1B2.2.2.2; dsimp only [opToCalibratedAffine, atlasCoord] at h
        rw [hFrom1BF] at h; dsimp only at h; rw [hSb0_i.2, hFr1B_us.2] at h; exact h
      have hT1_tr1 : O1.u1Shift (r1C u) i y =
          (O1.cY (r1B (p1B u)) i y1B)⁻¹ * O1.u1Shift (r1C u) (r1B (p1B u)) y + O1.u1Shift (r1B (p1B u)) i y1B := by
        rw [add_comm]
        exact (h4hb_cal hO1).2.2.2.1.2.2 (r1C u) (r1B (p1B u)) i y ((hO1C_sub u).1 hyU)
          (h4hb_same_trans hAt1 hSb0_O hSb0_i).1
      have hT1_tr2 : O1.u1Shift (r1B (p1B u)) i y1B =
          (O1.cY (r1B b0) i yb0)⁻¹ * O1.u1Shift (r1B (p1B u)) (r1B b0) y1B + O1.u1Shift (r1B b0) i yb0 := by
        have hSb0_O2 : O1.phiY (r1B (p1B u)) (r1B b0) y1B = yb0 := hSb0_O.2
        have h := (h4hb_cal hO1).2.2.2.1.2.2 (r1B (p1B u)) (r1B b0) i y1B hSb0_O.1
          (by dsimp only [opToCalibratedAffine]; rw [hSb0_O2]; exact hSb0_i.1)
        dsimp only [opToCalibratedAffine] at h; rw [hSb0_O2, add_comm] at h; exact h
      have hu2O_B_ne : h2_O.unit i (r2B (p2B v)) yi ≠ 0 := (hArr2O.2.2.2.2.2.2.2.2.2.2.2.1 i yi (r2B (p2B v)) hyi2O h2O_B.1).1
      have hu2O_C_ne : h2_O.unit i (r2C v) yi ≠ 0 := (hArr2O.2.2.2.2.2.2.2.2.2.2.2.1 i yi (r2C v) hyi2O h2O_C.1).1
      have hc1_b0_i := h4hb_c_ne hAt1 hLb1 hSb0_i.1
      have hc1_1B_b0 := h4hb_c_ne hAt1 hLb1 hSb0_O.1
      have hc1_1B_i := h4hb_c_ne hAt1 hLb1 (h4hb_same_trans hAt1 hSb0_O hSb0_i).1
      have hc2_BC := h4hb_c_ne hAt2 hLb2 hS2_BC.1
      rw [hF.2.2.2.1, h1C_s, hM1_s, ← hUS_B.1, ← hUS_B.2, h1B_u, hM1B_u, h1B_s, hM1B_s]
      have hEqU : (h2_O.unit i (r2B (p2B v)) yi * O1.cY (r1B b0) i yb0 * O1.cY (r1B (p1B u)) (r1B b0) y1B)⁻¹ =
          (h2_O.unit i (r2B (p2B v)) yi)⁻¹ * (O1.cY (r1B (p1B u)) i y1B)⁻¹ := by
        field_simp [hu2O_B_ne, hc1_b0_i, hc1_1B_b0, hc1_1B_i]; linear_combination -hC1_tr2
      have hEqU2 : (O2.cY (r2B (p2B v)) (r2C v) z2B)⁻¹ * (h2_O.unit i (r2B (p2B v)) yi)⁻¹ =
          (h2_O.unit i (r2C v) yi)⁻¹ := by
        field_simp [hc2_BC, hu2O_B_ne, hu2O_C_ne]; linear_combination hCoc_2O.1
      have hStepA : (h2_O.unit i (r2B (p2B v)) yi * O1.cY (r1B b0) i yb0 * O1.cY (r1B (p1B u)) (r1B b0) y1B)⁻¹ *
            O1.u1Shift (r1C u) (r1B (p1B u)) y +
          ((h2_O.unit i (r2B (p2B v)) yi * O1.cY (r1B b0) i yb0)⁻¹ * O1.u1Shift (r1B (p1B u)) (r1B b0) y1B +
            ((h2_O.unit i (r2B (p2B v)) yi)⁻¹ * O1.u1Shift (r1B b0) i yb0 + h2_O.shift i (r2B (p2B v)) yi)) =
          (h2_O.unit i (r2B (p2B v)) yi)⁻¹ * O1.u1Shift (r1C u) i y + h2_O.shift i (r2B (p2B v)) yi := by
        rw [hEqU]
        have h1 : (h2_O.unit i (r2B (p2B v)) yi * O1.cY (r1B b0) i yb0)⁻¹ =
            (h2_O.unit i (r2B (p2B v)) yi)⁻¹ * (O1.cY (r1B b0) i yb0)⁻¹ := by field_simp [hu2O_B_ne, hc1_b0_i]
        rw [h1]
        linear_combination (h2_O.unit i (r2B (p2B v)) yi)⁻¹ * (-hT1_tr1 - hT1_tr2)
      rw [hStepA]
      linear_combination O1.u1Shift (r1C u) i y * hEqU2 - hCoc_2O.2
  let W_eq0 : Fin m → Set P9Pt := fun u =>
    interior {y ∈ h'.Vsrc u ∩ W1C_s u |
      ∃ (b0 : γ) (i : ι) (v : Fin n),
        AtlasInChart O1_B.OY (p1B u, Φ1 u y) b0 ∧
        O1_B.phiY (p1B u) b0 (Φ1 u y) ∈ VG2 b0 ∧ O1_B.phiY (p1B u) b0 (Φ1 u y) ∈ W1B_s b0 ∧
        AtlasInChart O1.OY (r1C u, y) i ∧ O1.phiY (r1C u) i y ∈ h2_O.Vsrc i ∧
        AtlasInChart O2_C.OY (h'.f (u, y)) v ∧
        atlasCoord O2_C.phiY (h'.f (u, y)) v ∈ W_2C_0 v ∧
        atlasCoord O2_B.phiY (c2.affHom.f (p1B u, Φ1 u y)) (p2B v) ∈ W_2B_0 (p2B v) ∧
        atlasCoord O2_C.phiY (h'.f (u, y)) v ∈ h_to2C.Vsrc (r2C v) ∧
        atlasCoord O2_B.phiY (c2.affHom.f (p1B u, Φ1 u y)) (p2B v) ∈ h_to2B.Vsrc (r2B (p2B v))}
  refine h4hb_germEq_of_eval (h4hb_cal hO1C) (h4hb_cal hO2C) (W := W_eq0) hBaseEq
    ⟨fun u => ⟨isOpen_interior, interior_subset.trans fun _ h => (hArr'.2.2.2.2.1.1 u).2 h.1.1⟩, fun p ⟨a, b, z, hp⟩ => by
      subst hp
      rcases (hRef1C.2.2.2.2.1.self_of_nhds a b z).1 with ⟨u, hu, hSu⟩
      let y0 := atlasCoord O1_C.phiY (O1_C.Q 0 a b z) u
      have huB : AtlasInChart O1_B.OY (O1_B.Q 0 a b z) (p1B u) := hO1C_toB.self_of_nhds a b z u hu
      have hEq1B : atlasCoord O1_B.phiY (O1_B.Q 0 a b z) (p1B u) = Φ1 u y0 :=
        (h4hb_same_trans hAt1 hSu (h4hb_same_symm hAt1 ((hRef1B.2.2.2.2.1.self_of_nhds a b z).2 (p1B u) huB).1)).2.symm
      rcases hVG2_nb.2 (O1_B.Q 0 a b z) ⟨a, b, z, rfl⟩ with ⟨⟨b0, yb0⟩, hb0S, hyb0V⟩
      rcases hArr2O.2.2.2.2.1.2 (O1.Q 0 a b z) ⟨a, b, z, rfl⟩ with ⟨⟨i, yi0⟩, hiS, hyi0V⟩
      rcases hArr'.2.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨r1, r2, hSky'⟩
      let a' := (r1 a z.1).1; let b' := (r2 b z.2).1; let z' := ((r1 a z.1).2, (r2 b z.2).2)
      have hMf' : AtlasSame O2_C.OY O2_C.phiY (h'.f (u, y0)) (O2_C.Q x2 a' b' z') := by
        have h := h4hb_mapsTo_eval hAt2C hArr'.2.2.2.2.2.2.1.1 (hAllSrc a b z u hu)
          (h4hb_mapsTo_congr hAt1C hAt2C (h4hb_in_same_coord hu)
            (h4hb_same_refl hAt2C ((hAt2C.2.1 _ _).2 (h4hb_same_symm hAt2C (hSky' a b z).1.choose_spec.2.2).1)) (hSky' a b z).1)
        rwa [hBaseEq0] at h
      rcases (hNear2C.self_of_nhds.1 a' b' z').1 with ⟨v, hv, hSv⟩
      have hfv0 : AtlasInChart O2_C.OY (h'.f (u, y0)) v := (h4hb_same_trans hAt2C hMf' (h4hb_in_same_coord hv)).1
      have hEqz2C : atlasCoord O2_C.phiY (h'.f (u, y0)) v = atlasCoord O2_C.phiY (O2_C.Q x2 a' b' z') v :=
        (h4hb_same_trans hAt2C hMf' (h4hb_in_same_coord hv)).2
      have hvB : AtlasInChart O2_B.OY (O2_B.Q x2 a' b' z') (p2B v) := hO2C_toB.self_of_nhds a' b' z' v hv
      have hEqz2B : atlasCoord O2_B.phiY (c2.affHom.f (p1B u, Φ1 u y0)) (p2B v) =
          atlasCoord O2_B.phiY (O2_B.Q x2 a' b' z') (p2B v) := by
        have h1 := (hf'Spec u v y0 (hAllSrc a b z u hu) hfv0).2.2.2.2
        have h2 := (h4hb_same_trans hAt2 hSv (h4hb_same_symm hAt2 ((hNear2B.self_of_nhds.1 a' b' z').2 (p2B v) hvB).1)).2
        rw [h1, hEqz2C, h2]
      refine ⟨(u, y0), h4hb_in_same_coord hu, ?_⟩
      rw [mem_interior_iff_mem_nhds]
      have hS1B_b0 := h4hb_same_trans hAt1B (h4hb_same_symm hAt1B (h4hb_in_same_coord huB)) hb0S
      rw [hEq1B] at hS1B_b0
      have hS1_i := h4hb_same_trans hAt1 hSu hiS
      have hPhi1C : ContinuousAt (Φ1 u) y0 :=
        (hAt1.2.2.2.1 (r1C u) (r1B (p1B u))).continuousOn.continuousAt ((hAt1.2.1 _ _).1.mem_nhds ((hO1C_sub u).1 (h4hb_in_mem hAt1C hu).2))
      have hPhiB0C : ContinuousAt (fun y => O1_B.phiY (p1B u) b0 (Φ1 u y)) y0 :=
        ContinuousAt.comp (g := O1_B.phiY (p1B u) b0) (f := Φ1 u)
          ((hAt1B.2.2.2.1 (p1B u) b0).continuousOn.continuousAt ((hAt1B.2.1 _ _).1.mem_nhds hS1B_b0.1)) hPhi1C
      have hPhi1iC : ContinuousAt (O1.phiY (r1C u) i) y0 :=
        (hAt1.2.2.2.1 (r1C u) i).continuousOn.continuousAt ((hAt1.2.1 _ _).1.mem_nhds hS1_i.1)
      have hOpC := (h4hb_open_atlasIn hAt2C (fun k => (hArr'.2.2.2.2.1.1 k).1) hArr'.2.2.2.2.2.2.1 u v).1
      have hDfC : ContinuousAt (fun y => atlasCoord O2_C.phiY (h'.f (u, y)) v) y0 :=
        (h4hb_diff_atlasCoord hAt2C hArr'.2.2.2.2.2.2.1 (hAllSrc a b z u hu) hfv0).continuousAt
      have hDfB : ContinuousAt (fun y => atlasCoord O2_B.phiY (c2.affHom.f (p1B u, Φ1 u y)) (p2B v)) y0 :=
        ContinuousAt.comp (g := fun w => atlasCoord O2_B.phiY (c2.affHom.f (p1B u, w)) (p2B v)) (f := Φ1 u)
          (h4hb_diff_atlasCoord hAt2B hArr2.2.2.2.2.2.2.1 ((hO1C_sub u).2 (h4hb_in_mem hAt1C hu).2).2
            (hf'Spec u v y0 (hAllSrc a b z u hu) hfv0).1).continuousAt hPhi1C
      filter_upwards [(hArr'.2.2.2.2.1.1 u).1.mem_nhds (hAllSrc a b z u hu),
        (hW1C_nb.1 u).1.mem_nhds (hW1C_all a b z u hu),
        hPhi1C.preimage_mem_nhds ((hAt1B.2.1 (p1B u) b0).1.mem_nhds hS1B_b0.1),
        hPhiB0C.preimage_mem_nhds (by rw [hS1B_b0.2]; exact (hVG2_nb.1 b0).1.mem_nhds hyb0V),
        hPhiB0C.preimage_mem_nhds (by
          have hEqb0 : O1_B.phiY (p1B u) b0 (Φ1 u y0) = atlasCoord O1_B.phiY (O1_B.Q 0 a b z) b0 := by
            rw [hS1B_b0.2, ← hb0S.2]; rfl
          rw [hEqb0]; exact (hW1B_nb.1 b0).1.mem_nhds (hW1B_all a b z b0 hb0S.1)),
        (hAt1.2.1 (r1C u) i).1.mem_nhds hS1_i.1,
        hPhi1iC.preimage_mem_nhds (by rw [hS1_i.2]; exact (hArr2O.2.2.2.2.1.1 i).1.mem_nhds hyi0V),
        hOpC.mem_nhds ⟨hAllSrc a b z u hu, hfv0⟩,
        hDfC.preimage_mem_nhds (by rw [hEqz2C]; exact isOpen_interior.mem_nhds (hW2C_all a' b' z' v hv)),
        hDfB.preimage_mem_nhds (by rw [hEqz2B]; exact isOpen_interior.mem_nhds (hW2B_all a' b' z' (p2B v) hvB)),
        hDfC.preimage_mem_nhds (by
          rw [hEqz2C]; have hS := h4hb_same_symm hAt2 hSv
          have hEq : atlasCoord O2_C.phiY (O2_C.Q x2 a' b' z') v = atlasCoord O2.phiY (O2.Q x2 a' b' z') (r2C v) := hS.2.symm
          rw [hEq]; exact (hTo2CC.2.2.2.1.1 (r2C v)).1.mem_nhds (hTo2CCov a' b' z' (r2C v) hS.1)),
        hDfB.preimage_mem_nhds (by
          rw [hEqz2B]; have hS := h4hb_same_symm hAt2 ((hNear2B.self_of_nhds.1 a' b' z').2 (p2B v) hvB).1
          have hEq : atlasCoord O2_B.phiY (O2_B.Q x2 a' b' z') (p2B v) = atlasCoord O2.phiY (O2.Q x2 a' b' z') (r2B (p2B v)) := hS.2.symm
          rw [hEq]; exact (hTo2BC.2.2.2.1.1 (r2B (p2B v))).1.mem_nhds (hTo2BCov a' b' z' (r2B (p2B v)) hS.1))]
        with y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
      exact ⟨⟨h1, h2⟩, b0, i, v, h3, h4, h5, h6, h7, h8.2, h9, h10, h11, h12⟩⟩
    hArr'.2.2.2.2.2.2.1.1 hComp_resp hArr'.2.2.2.2.2.2.2.2.2.2.2.2.1 hComp_coc hComp_uNe
    (fun u y hy => by
      have h := interior_subset hy
      rcases h.2 with ⟨b0, i, v, hb0In, hb0V, hb0W, hiIn, hiV, hfv, h1, h2, h3, h4⟩
      have hEv := hComp_eval u y b0 i v h.1.1 h.1.2 hb0In hb0V hb0W hiIn hiV hfv h1 h2 h3 h4
      exact ⟨h.1.1, hEv.1, hEv.2.1, v, hfv, hEv.2.2.1, hEv.2.2.2⟩)

/-! ### 5. Main Proof (Helper 1D2b-b2a) -/

theorem S_h_4c2c_conjugate_aff_hom_v1_v1
    (hA1 : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hB1 : T_h_4c2c_common_refinement_cover_and_anchor_v1) :
    T_h_4c2c_conjugate_aff_hom_v1 := by
  intro Lam ι κ γ δ m n _ _ O1 O2 O1_B O2_B O1_C O2_C r1B r2B r1C r2C p1B p2B
    h_from1B h_to2B h_from1C h_to2C rho E phi psi h2_O c2
    hO1 hO2 hO1B hO2B hO1C hO2C hRef1B hRef2B hRef1C hRef2C
    hSky2 hSky2B hSky2C hNear2B hNear2C hClk2
    hFrom1BB hFrom1BV hFrom1BF hFrom1BC hTo2BB hTo2BV hTo2BI hTo2BC hTo2BCov
    hFrom1CB hFrom1CV hFrom1CF hFrom1CC hTo2CB hTo2CV hTo2CI hTo2CC hTo2CCov
    hArr2O hArr2 hG2 hInv2 hO1C_sub hO2C_sub hO1C_toB hO2C_toB hO2B_tgt hO1C_ph hO2C_ph
  rcases h4hb_c2_conj_arrow hO1 hO2 hO1B hO2B hO1C hO2C hRef1B hRef2B hRef1C hRef2C
    hNear2B hNear2C hClk2 hFrom1BV hFrom1BF hFrom1BC hTo2BV hTo2BI hTo2BC
    hFrom1CV hFrom1CF hFrom1CC hTo2CV hTo2CI hTo2CC hArr2 hInv2 hO1C_sub hO2C_sub
    hO1C_toB hO2C_toB hO2B_tgt with
    ⟨h', hBaseEq0, hArr', hAllSrc, hAllTgt, hf'Spec, hg'Spec⟩
  have hPhase3 := h4hb_c2_conj_phase3 hO1 hO2 hO1B hO2B hO1C hO2C hRef2C hArr2 hArr'
    hO1C_sub hO2C_sub hO1C_ph hO2C_ph
    (fun u v y hy hv => let h := hf'Spec u v y hy hv; ⟨h.1, h.2.1, h.2.2.1⟩) hg'Spec
  have hGerm' := h4hb_c2_conj_germ hA1 hB1 hO1 hO2 hO1B hO2B hO1C hO2C hRef1B hRef2B hRef1C hRef2C
    hSky2 hSky2B hSky2C hNear2B hNear2C hFrom1BB hFrom1BV hFrom1BF hFrom1BC hTo2BB hTo2BV hTo2BI hTo2BC hTo2BCov
    hFrom1CB hFrom1CV hFrom1CF hFrom1CC hTo2CB hTo2CV hTo2CI hTo2CC hTo2CCov
    hArr2O hArr2 hG2 hO1C_sub hO2C_sub hO1C_toB hO2C_toB hBaseEq0 hArr' hAllSrc hf'Spec
  exact ⟨h', hBaseEq0, hArr', hAllSrc, hAllTgt,
    fun u v y hy hv => let h := hf'Spec u v y hy hv; ⟨h.1, h.2.1, h.2.2.1⟩,
    fun u v y2 hy2 hu => let h := hg'Spec u v y2 hy2 hu; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩,
    hPhase3, hGerm'⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
