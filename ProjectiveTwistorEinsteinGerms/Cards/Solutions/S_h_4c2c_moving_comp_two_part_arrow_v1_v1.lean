module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_comp_two_part_arrow_v1
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Proof of S2 Helper H3b (`T_h_4c2c_moving_comp_two_part_arrow_v1`)

Standalone proof (0 theorem seeds) of:
1. Exact-shift upgrade `(h_to, h_from)` of any `H4C2cChosenRefinement` and its overlap
   characterization `Q.object.OY`.
2. Direct moving-target two-part calibrated-affine restriction `g` with `g.Vtgt b = ∅` on the
   zero-sky block `¬ b.val < n_tgt`, proving `IsCalibratedAffinePhysicalArrow`, source/target
   saturation at `(0, h3.base 0)`, and germ equivalence with `h_to3 ∘ h3 ∘ h_from1`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix Classical

private lemma h3b_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h3b_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloAtlas 5 O.UY O.OY O.phiY :=
  (h3b_cal hO).1.1

private lemma h3b_lb {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloLineBundle O.UY O.OY O.phiY O.cY :=
  (h3b_cal hO).1.2.1.1

private lemma h3b_in_same_coord {ι : Type} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    {p : ι × P9Pt} {j : ι} (h : AtlasInChart O p j) : AtlasSame O phi p (j, atlasCoord phi p j) :=
  ⟨h, rfl⟩

private lemma h3b_same_coord {ι : Type} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : atlasCoord phi p q.1 = q.2 := h.2

private lemma h3b_in_mem {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi) {p : ι × P9Pt} {j : ι}
    (h : AtlasInChart O p j) : p.2 ∈ U p.1 ∧ atlasCoord phi p j ∈ U j :=
  ⟨(hAt.2.1 p.1 j).2 h, (hAt.2.1 j p.1).2 (hAt.2.2.2.2.1 p.1 j h)⟩

private lemma h3b_same_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi) {p : ι × P9Pt}
    (hp : p.2 ∈ U p.1) : AtlasSame O phi p p :=
  ⟨by rw [(hAt.2.2.1 p.1).1]; exact hp, (hAt.2.2.1 p.1).2 p.2 hp⟩

private lemma h3b_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi) {p q : ι × P9Pt}
    (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
   by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h3b_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi) {p q r : ι × P9Pt}
    (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) : AtlasSame O phi p r :=
  let h3 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩

private lemma h3b_mapsTo_congr {ι κ : Type} {U1 : ι → Set P9Pt} {O1 : ι → ι → Set P9Pt}
    {phi1 : ι → ι → P9Pt → P9Pt} {U2 : κ → Set P9Pt} {O2 : κ → κ → Set P9Pt}
    {phi2 : κ → κ → P9Pt → P9Pt} (hAt1 : IsHoloAtlas 5 U1 O1 phi1)
    (hAt2 : IsHoloAtlas 5 U2 O2 phi2) {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    {p p' : ι × P9Pt} {q q' : κ × P9Pt} (hp : AtlasSame O1 phi1 p p')
    (hq : AtlasSame O2 phi2 q q') (h : AtlasMapsTo O1 phi1 O2 phi2 V f p q) :
    AtlasMapsTo O1 phi1 O2 phi2 V f p' q' :=
  let ⟨p0, hpp0, hp0V, hfp0q⟩ := h
  ⟨p0, h3b_same_trans hAt1 (h3b_same_symm hAt1 hp) hpp0, hp0V, h3b_same_trans hAt2 hfp0q hq⟩

private lemma h3b_mapsTo_eval {ι κ : Type} {O1 : ι → ι → Set P9Pt} {phi1 : ι → ι → P9Pt → P9Pt}
    {U2 : κ → Set P9Pt} {O2 : κ → κ → Set P9Pt} {phi2 : κ → κ → P9Pt → P9Pt}
    (hAt2 : IsHoloAtlas 5 U2 O2 phi2) {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hResp : ∀ p q : ι × P9Pt, p.2 ∈ V p.1 → q.2 ∈ V q.1 →
      AtlasSame O1 phi1 p q → AtlasSame O2 phi2 (f p) (f q))
    {p : ι × P9Pt} {q : κ × P9Pt} (hpV : p.2 ∈ V p.1)
    (h : AtlasMapsTo O1 phi1 O2 phi2 V f p q) : AtlasSame O2 phi2 (f p) q :=
  let ⟨p0, hpp0, hp0V, hfp0q⟩ := h
  h3b_same_trans hAt2 (hResp p p0 hpV hp0V hpp0) hfp0q

private lemma h3b_c_ne {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {c : ι → ι → P9Pt → ℂ} (hAt : IsHoloAtlas 5 U O phi)
    (hLB : IsHoloLineBundle U O phi c) {i j : ι} {y : P9Pt} (hy : y ∈ O i j) : c i j y ≠ 0 := by
  have h1 := hLB.2.2 i j i y hy (hAt.2.2.2.2.1 i j hy)
  rw [hLB.2.1 i y ((hAt.2.1 i j).2 hy)] at h1
  exact right_ne_zero_of_mul_eq_one h1

private lemma h3b_open_atlasIn {ι κ : Type} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    {U' : κ → Set P9Pt} {O' : κ → κ → Set P9Pt} {phi' : κ → κ → P9Pt → P9Pt}
    {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hAt' : IsHoloAtlas 5 U' O' phi') (hVo : ∀ i, IsOpen (V i))
    (hMap : IsAtlasMapOn O phi O' phi' V f) (i : ι) (j : κ) :
    IsOpen {y ∈ V i | AtlasInChart O' (f (i, y)) j} ∧
    ContinuousOn (fun y => atlasCoord phi' (f (i, y)) j)
      {y ∈ V i | AtlasInChart O' (f (i, y)) j} := by
  have hAux : ∀ y ∈ {y ∈ V i | AtlasInChart O' (f (i, y)) j}, ∃ W, IsOpen W ∧ y ∈ W ∧
      W ⊆ {y ∈ V i | AtlasInChart O' (f (i, y)) j} ∧
      ContinuousOn (fun z => atlasCoord phi' (f (i, z)) j) W := fun y ⟨hyV, hyJ⟩ => by
    rcases hMap.2 (i, y) hyV with ⟨k, hEvIn, hDiff⟩
    have hjk : atlasCoord phi' (f (i, y)) k ∈ O' k j :=
      (h3b_same_trans hAt' (h3b_same_symm hAt' (h3b_in_same_coord hEvIn.self_of_nhds))
        (h3b_in_same_coord hyJ)).1
    rcases mem_nhds_iff.mp hEvIn with ⟨W0, hW0sub, hW0o, hyW0⟩
    rcases mem_nhds_iff.mp (Filter.inter_mem ((hW0o.inter (hVo i)).mem_nhds ⟨hyW0, hyV⟩)
        (hDiff.continuousAt.preimage_mem_nhds ((hAt'.2.1 k j).1.mem_nhds hjk))) with
      ⟨W, hWsub, hWo, hyW⟩
    refine ⟨W, hWo, hyW, fun z hz => ⟨(hWsub hz).1.2, (h3b_same_trans hAt'
      (h3b_in_same_coord (hW0sub (hWsub hz).1.1)) (h3b_in_same_coord (hWsub hz).2)).1⟩, ?_⟩
    have hContK : ContinuousOn (fun z => atlasCoord phi' (f (i, z)) k) W := fun z hz => by
      rcases hMap.2 (i, z) (hWsub hz).1.2 with ⟨k', hEv', hDiff'⟩
      have hkk : atlasCoord phi' (f (i, z)) k' ∈ O' k' k :=
        (h3b_same_trans hAt' (h3b_same_symm hAt' (h3b_in_same_coord hEv'.self_of_nhds))
          (h3b_in_same_coord (hW0sub (hWsub hz).1.1))).1
      have hC1 : ContinuousAt (phi' k' k) (atlasCoord phi' (f (i, z)) k') :=
        (hAt'.2.2.2.1 k' k).continuousOn.continuousAt ((hAt'.2.1 k' k).1.mem_nhds hkk)
      have hC2 : ContinuousAt (fun y' => phi' k' k (atlasCoord phi' (f (i, y')) k')) z :=
        ContinuousAt.comp (f := fun y' => atlasCoord phi' (f (i, y')) k')
          (g := phi' k' k) hC1 hDiff'.continuousAt
      refine (hC2.congr ?_).continuousWithinAt
      filter_upwards [hEv',
        hDiff'.continuousAt.preimage_mem_nhds ((hAt'.2.1 k' k).1.mem_nhds hkk)] with w hw' hwO
      exact (h3b_same_trans hAt' (h3b_in_same_coord hw') (h3b_in_same_coord hwO)).2.symm
    exact ((hAt'.2.2.2.1 k j).continuousOn.comp hContK fun z hz => (hWsub hz).2).congr fun z hz =>
      (h3b_same_trans hAt' (h3b_in_same_coord (hW0sub (hWsub hz).1.1))
        (h3b_in_same_coord (hWsub hz).2)).2
  exact ⟨isOpen_iff_mem_nhds.mpr fun y hy =>
    let ⟨W, hWo, hyW, hS, _⟩ := hAux y hy; Filter.mem_of_superset (hWo.mem_nhds hyW) hS,
    fun y hy => let ⟨W, hWo, hyW, _, hC⟩ := hAux y hy
      (hC.continuousAt (hWo.mem_nhds hyW)).continuousWithinAt⟩

private lemma h3b_alg_eval {u2 u2' c2 a2 s1 s1' s2 s2' : ℂ} (hu2' : u2' ≠ 0) (hc2 : c2 ≠ 0)
    (hu : u2' * c2 = u2) (h1 : s1' = c2⁻¹ * s1 + a2) (h2 : u2'⁻¹ * a2 + s2' = s2) :
    u2'⁻¹ * s1' + s2' = u2⁻¹ * s1 + s2 := by
  rw [h1, ← h2, ← hu, mul_inv]; field_simp [hu2', hc2]; ring

private lemma h3b_alg_coc {u1' u2 u2' c2 c3 a1 a2 a3 s1 s1' s2 s2' : ℂ}
    (hu1' : u1' ≠ 0) (hu2 : u2 ≠ 0) (hu2' : u2' ≠ 0) (hc2 : c2 ≠ 0) (hc3 : c3 ≠ 0)
    (h1s : u1'⁻¹ * a1 + s1' = c2⁻¹ * s1 + a2) (h2u : u2' * c2 = c3 * u2)
    (h2s : u2'⁻¹ * a2 + s2' = c3⁻¹ * s2 + a3) :
    (u2' * u1')⁻¹ * a1 + (u2'⁻¹ * s1' + s2') = c3⁻¹ * (u2⁻¹ * s1 + s2) + a3 := by
  calc (u2' * u1')⁻¹ * a1 + (u2'⁻¹ * s1' + s2')
      = u2'⁻¹ * (u1'⁻¹ * a1 + s1') + s2' := by field_simp [hu2', hu1']; ring
    _ = (u2' * c2)⁻¹ * s1 + (u2'⁻¹ * a2 + s2') := by rw [h1s]; field_simp [hu2', hc2]; ring
    _ = c3⁻¹ * (u2⁻¹ * s1 + s2) + a3 := by rw [h2u, h2s]; field_simp [hu2, hc3]; ring

private lemma h3b_alg_germ {u1 u2 c12 ar1 ar2 a12 s0 s1 s2 : ℂ} (hu2 : u2 ≠ 0) (hc12 : c12 ≠ 0)
    (ha : a12 + c12⁻¹ * ar1 = ar2) (hu : u2 * c12 = u1) (hs1 : u1⁻¹ * ar1 + s1 = s0)
    (hs2 : u2⁻¹ * ar2 + s2 = s0) : u2⁻¹ * a12 + s2 = s1 := by
  have h1 : s1 = s0 - u1⁻¹ * ar1 := eq_sub_of_add_eq' hs1
  have h2 : s2 = s0 - u2⁻¹ * ar2 := eq_sub_of_add_eq' hs2
  rw [h1, h2, ← ha, ← hu]; field_simp [hu2, hc12]; ring

private lemma h3b_alg_shift_diff {x1 x2 y1 y2 z : ℂ} (h1 : z = x1 + y1) (h2 : z = x2 + y2) :
    y1 + x1 = y2 + x2 := by rw [add_comm y1, add_comm y2, ← h1, h2]

private lemma h3b_compAff_eval {Lam : ℂ} {ι₁ ι₂ ι₃ : Type}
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
    (hj : AtlasInChart C2.O (h12.f (i, y)) j)
    (hw : atlasCoord C2.phi (h12.f (i, y)) j ∈ h23.Vsrc j)
    (hk : AtlasInChart C3.O (h23.f (j, atlasCoord C2.phi (h12.f (i, y)) j)) k) :
    let w := atlasCoord C2.phi (h12.f (i, y)) j
    let h13 := h4CompAffHom C2 h12 h23
    y ∈ h13.Vsrc i ∧ AtlasSame C3.O C3.phi (h13.f (i, y)) (h23.f (j, w)) ∧
    h13.unit i k y = h23.unit j k w * h12.unit i j y ∧
    h13.shift i k y = (h23.unit j k w)⁻¹ * h12.shift i j y + h23.shift j k w := by
  intro w h13
  have hex : ∃ j', AtlasInChart C2.O (h12.f (i, y)) j' ∧
      atlasCoord C2.phi (h12.f (i, y)) j' ∈ h23.Vsrc j' := ⟨j, hj, hw⟩
  set j' := hex.choose; set w' := atlasCoord C2.phi (h12.f (i, y)) j'
  have hSW := h3b_same_trans hC2.1.1 (h3b_same_symm hC2.1.1 (h3b_in_same_coord hj))
    (h3b_in_same_coord hex.choose_spec.1)
  have hSF := hM23 (j', w') (j, w) hex.choose_spec.2 hw (h3b_same_symm hC2.1.1 hSW)
  have hk' : AtlasInChart C3.O (h23.f (j', w')) k :=
    (h3b_same_trans hC3.1.1 hSF (h3b_in_same_coord hk)).1
  have h1 := hCoc12 i i j j' y y hy1 hy1 (h3b_same_refl hC1.1.1 hV1) hj hex.choose_spec.1
  rw [hC1.1.2.1.1.2.1 i y hV1, mul_one, hC1.2.2.2.1.2.1 i y hV1, mul_zero, zero_add] at h1
  have h2 := hCoc23 j j' k k w w' hw hex.choose_spec.2 hSW hk hk'
  have hwkU := (h3b_in_mem hC3.1.1 hk).2
  rw [hC3.1.2.1.1.2.1 k _ hwkU, one_mul, inv_one, one_mul, hC3.2.2.2.1.2.1 k _ hwkU, add_zero] at h2
  refine ⟨⟨hy1, hex⟩, by dsimp only [h13, h4CompAffHom]; rw [dite_eq_left hex]; exact hSF,
    by simp only [h13, h4CompAffHom, dite_eq_left hex]
       change h23.unit j' k w' * h12.unit i j' y = _; rw [h1.1, ← mul_assoc, h2.1], ?_⟩
  simp only [h13, h4CompAffHom, dite_eq_left hex]
  change (h23.unit j' k w')⁻¹ * h12.shift i j' y + h23.shift j' k w' = _
  exact h3b_alg_eval (hU23 j' w' k hex.choose_spec.2 hk')
    (h3b_c_ne hC2.1.1 hC2.1.2.1.1 hSW.1) h2.1 h1.2 h2.2

private lemma h3b_compAff_respects {Lam : ℂ} {ι₁ ι₂ ι₃ : Type}
    {C1 : CalibratedAffineTuple ι₁} {C2 : CalibratedAffineTuple ι₂} {C3 : CalibratedAffineTuple ι₃}
    (hC2 : IsCalibratedAffineObject Lam C2) {h12 : CalibratedAffineHom ι₁ ι₂}
    {h23 : CalibratedAffineHom ι₂ ι₃}
    (hR12 : ∀ p q : ι₁ × P9Pt, p.2 ∈ h12.Vsrc p.1 → q.2 ∈ h12.Vsrc q.1 →
      AtlasSame C1.O C1.phi p q → AtlasSame C2.O C2.phi (h12.f p) (h12.f q))
    (hR23 : ∀ p q : ι₂ × P9Pt, p.2 ∈ h23.Vsrc p.1 → q.2 ∈ h23.Vsrc q.1 →
      AtlasSame C2.O C2.phi p q → AtlasSame C3.O C3.phi (h23.f p) (h23.f q)) :
    ∀ p q : ι₁ × P9Pt, p.2 ∈ (h4CompAffHom C2 h12 h23).Vsrc p.1 →
      q.2 ∈ (h4CompAffHom C2 h12 h23).Vsrc q.1 → AtlasSame C1.O C1.phi p q →
      AtlasSame C3.O C3.phi ((h4CompAffHom C2 h12 h23).f p) ((h4CompAffHom C2 h12 h23).f q) := by
  intro p q hp hq hsp; simp only [h4CompAffHom, dite_eq_left hp.2, dite_eq_left hq.2]
  exact hR23 _ _ hp.2.choose_spec.2 hq.2.choose_spec.2
    (h3b_same_trans hC2.1.1 (h3b_same_symm hC2.1.1 (h3b_in_same_coord hp.2.choose_spec.1))
      (h3b_same_trans hC2.1.1 (hR12 p q hp.1 hq.1 hsp) (h3b_in_same_coord hq.2.choose_spec.1)))

private lemma h3b_compAff_unit_ne {ι₁ ι₂ ι₃ : Type}
    {C2 : CalibratedAffineTuple ι₂} {C3 : CalibratedAffineTuple ι₃}
    {h12 : CalibratedAffineHom ι₁ ι₂} {h23 : CalibratedAffineHom ι₂ ι₃}
    (hU12 : ∀ i y j, y ∈ h12.Vsrc i → AtlasInChart C2.O (h12.f (i, y)) j → h12.unit i j y ≠ 0)
    (hU23 : ∀ j w k, w ∈ h23.Vsrc j → AtlasInChart C3.O (h23.f (j, w)) k → h23.unit j k w ≠ 0) :
    ∀ i y k, y ∈ (h4CompAffHom C2 h12 h23).Vsrc i →
      AtlasInChart C3.O ((h4CompAffHom C2 h12 h23).f (i, y)) k →
      (h4CompAffHom C2 h12 h23).unit i k y ≠ 0 := by
  intro i y k hy hk; simp only [h4CompAffHom, dite_eq_left hy.2] at hk ⊢
  exact mul_ne_zero (hU23 _ _ k hy.2.choose_spec.2 hk) (hU12 i y _ hy.1 hy.2.choose_spec.1)

private lemma h3b_compAff_cocycle {Lam : ℂ} {ι₁ ι₂ ι₃ : Type}
    {C1 : CalibratedAffineTuple ι₁} {C2 : CalibratedAffineTuple ι₂} {C3 : CalibratedAffineTuple ι₃}
    (hC2 : IsCalibratedAffineObject Lam C2) {h12 : CalibratedAffineHom ι₁ ι₂}
    {h23 : CalibratedAffineHom ι₂ ι₃}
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
  have hSW := h3b_same_trans hC2.1.1 (h3b_same_symm hC2.1.1 (h3b_in_same_coord hy.2.choose_spec.1))
    (h3b_same_trans hC2.1.1 (hR12 (i, y) (i', y') hy.1 hy'.1 hS)
      (h3b_in_same_coord hy'.2.choose_spec.1))
  have h1 := hCoc12 i i' j j' y y' hy.1 hy'.1 hS hy.2.choose_spec.1 hy'.2.choose_spec.1
  have h2 := hCoc23 j j' k k' w w' hy.2.choose_spec.2 hy'.2.choose_spec.2 hSW hk hk'
  have hu23 := hU23 j' w' k' hy'.2.choose_spec.2 hk'
  have hc2 := h3b_c_ne hC2.1.1 hC2.1.2.1.1 hSW.1
  have hc3 : C3.c k k' (atlasCoord C3.phi (h23.f (j, w)) k) ≠ 0 :=
    left_ne_zero_of_mul (by rw [← h2.1]; exact mul_ne_zero hu23 hc2)
  exact ⟨by rw [mul_assoc, h1.1, ← mul_assoc, h2.1, mul_assoc],
    h3b_alg_coc (hU12 i' y' j' hy'.1 hy'.2.choose_spec.1) (hU23 j w k hy.2.choose_spec.2 hk)
      hu23 hc2 hc3 h1.2 h2.1 h2.2⟩

private lemma h3b_idAff_cocycle {Lam : ℂ} {ι : Type} {C : CalibratedAffineTuple ι}
    (hC : IsCalibratedAffineObject Lam C) :
    ∀ j j' k k' w w', w ∈ (idCalibratedAffineHom C).Vsrc j →
      w' ∈ (idCalibratedAffineHom C).Vsrc j' → AtlasSame C.O C.phi (j, w) (j', w') →
      AtlasInChart C.O ((idCalibratedAffineHom C).f (j, w)) k →
      AtlasInChart C.O ((idCalibratedAffineHom C).f (j', w')) k' →
      (idCalibratedAffineHom C).unit j' k' w' * C.c j j' w =
        C.c k k' (atlasCoord C.phi ((idCalibratedAffineHom C).f (j, w)) k) *
        (idCalibratedAffineHom C).unit j k w ∧
      ((idCalibratedAffineHom C).unit j' k' w')⁻¹ * C.a j j' w +
          (idCalibratedAffineHom C).shift j' k' w' =
        (C.c k k' (atlasCoord C.phi ((idCalibratedAffineHom C).f (j, w)) k))⁻¹ *
          (idCalibratedAffineHom C).shift j k w +
        C.a k k' (atlasCoord C.phi ((idCalibratedAffineHom C).f (j, w)) k) :=
  fun j j' k k' w w' _ _ hS hk hk' => by
    have h1 := hC.1.2.1.1.2.2 j j' k' w hS.1 (by rw [hS.2]; exact hk')
    have h2 := hC.1.2.1.1.2.2 j k k' w hk
      (h3b_same_trans hC.1.1 (h3b_same_symm hC.1.1 (h3b_in_same_coord hk))
        (h3b_same_trans hC.1.1 hS (h3b_in_same_coord hk'))).1
    have h3 := hC.2.2.2.1.2.2 j j' k' w hS.1 (by rw [hS.2]; exact hk')
    have h4 := hC.2.2.2.1.2.2 j k k' w hk
      (h3b_same_trans hC.1.1 (h3b_same_symm hC.1.1 (h3b_in_same_coord hk))
        (h3b_same_trans hC.1.1 hS (h3b_in_same_coord hk'))).1
    have hSeq : C.phi j j' w = w' := hS.2; rw [hSeq] at h1 h3
    dsimp only [idCalibratedAffineHom, atlasCoord, id]
    exact ⟨by rw [h1, h2], h3b_alg_shift_diff h3 h4⟩

private lemma h3b_germEq_of_eval {Lam : ℂ} {ι κ : Type}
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
      ∀ j, AtlasInChart C2.O (h1.f (i, y)) j →
        h1.unit i j y = h2.unit i j y ∧ h1.shift i j y = h2.shift i j y) :
    CalibratedAffineComparisonGermEq C1 C2 h1 h2 := by
  refine ⟨hBase, W, hW,
    fun _ ⟨q, hpq, hq⟩ => ⟨⟨q, hpq, (hEval q.1 q.2 hq).1⟩, ⟨q, hpq, (hEval q.1 q.2 hq).2.1⟩⟩,
    fun p q ⟨r, hpr, hr⟩ => let he := hEval r.1 r.2 hr
      ⟨fun ⟨p0, hpp0, hp01, hf⟩ => ⟨r, hpr, he.2.1, h3b_same_trans hC2.1.1
        (h3b_same_symm hC2.1.1 he.2.2.1) (h3b_same_trans hC2.1.1
          (hR1 r p0 he.1 hp01 (h3b_same_trans hC1.1.1 (h3b_same_symm hC1.1.1 hpr) hpp0)) hf)⟩,
       fun ⟨p0, hpp0, hp02, hf⟩ => ⟨r, hpr, he.1, h3b_same_trans hC2.1.1 he.2.2.1
        (h3b_same_trans hC2.1.1
          (hR2 r p0 he.2.1 hp02 (h3b_same_trans hC1.1.1 (h3b_same_symm hC1.1.1 hpr) hpp0)) hf)⟩⟩,
    fun a1 a2 b y1 y2 hy1 hy2 ⟨r, hpr, hr⟩ hSame hb1 hb2 => ?_⟩
  have hEr := hEval r.1 r.2 hr
  have hbr : AtlasInChart C2.O (h1.f r) b :=
    (h3b_same_trans hC2.1.1 (hR1 r (a1, y1) hEr.1 hy1 (h3b_same_symm hC1.1.1 hpr))
      (h3b_in_same_coord hb1)).1
  have hC1c := hCoc1 r.1 a1 b b r.2 y1 hEr.1 hy1 (h3b_same_symm hC1.1.1 hpr) hbr hb1
  have hbr2 : AtlasInChart C2.O (h2.f r) b :=
    (h3b_same_trans hC2.1.1 (h3b_same_symm hC2.1.1 hEr.2.2.1) (h3b_in_same_coord hbr)).1
  have hC2c := hCoc2 r.1 a2 b b r.2 y2 hEr.2.1 hy2
    (h3b_same_trans hC1.1.1 (h3b_same_symm hC1.1.1 hpr) hSame) hbr2 hb2
  have hu1 := (h3b_in_mem hC2.1.1 hbr).2; have hu2 := (h3b_in_mem hC2.1.1 hbr2).2
  rw [hC2.1.2.1.1.2.1 b _ hu1, one_mul, inv_one, one_mul, hC2.2.2.2.1.2.1 b _ hu1, add_zero] at hC1c
  rw [hC2.1.2.1.1.2.1 b _ hu2, one_mul, inv_one, one_mul, hC2.2.2.2.1.2.1 b _ hu2, add_zero,
    ← (hEr.2.2.2 b hbr).1, ← (hEr.2.2.2 b hbr).2] at hC2c
  have hSra1 := h3b_same_symm hC1.1.1 hpr
  have hc_coc : C1.c a1 a2 y1 * C1.c r.1 a1 r.2 = C1.c r.1 a2 r.2 := by
    have := hC1.1.2.1.1.2.2 r.1 a1 a2 r.2 hSra1.1 (by rw [hSra1.2]; exact hSame.1)
    rwa [hSra1.2] at this
  have ha_coc : C1.a a1 a2 y1 + (C1.c a1 a2 y1)⁻¹ * C1.a r.1 a1 r.2 = C1.a r.1 a2 r.2 := by
    have := (hC1.2.2.2.1.2.2 r.1 a1 a2 r.2 hSra1.1 (by rw [hSra1.2]; exact hSame.1)).symm
    rwa [hSra1.2] at this
  have hc_r := h3b_c_ne hC1.1.1 hC1.1.2.1.1 hSra1.1
  have hEqU : h2.unit a2 b y2 * C1.c a1 a2 y1 = h1.unit a1 b y1 :=
    mul_right_cancel₀ hc_r (by rw [mul_assoc, hc_coc, hC2c.1, ← hC1c.1])
  exact ⟨hEqU, h3b_alg_germ (hU2 a2 y2 b hy2 hb2) (h3b_c_ne hC1.1.1 hC1.1.2.1.1 hSame.1)
    ha_coc hEqU hC1c.2 hC2c.2⟩

private lemma h3b_clause1_upgrade {Lam : ℂ} {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} {ref : α → ι} {U : α → Set P9Pt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hUsub : ∀ a, U a ⊆ O.UY (ref a))
    (Q : H4C2cChosenRefinement Lam O ref U) :
    ∃ (h_to : CalibratedAffineHom ι α) (h_from : CalibratedAffineHom α ι),
      (∀ a b, Q.object.OY a b =
        {y ∈ O.OY (ref a) (ref b) | y ∈ U a ∧ O.phiY (ref a) (ref b) y ∈ U b}) ∧
      h_to.base = id ∧ h_from.base = id ∧
      h_from.Vsrc = U ∧ h_from.f = (fun p => (ref p.1, p.2)) ∧
      (∀ a i y, h_from.unit a i y = O.cY (ref a) i y ∧
        h_from.shift a i y = O.u1Shift (ref a) i y) ∧
      (∀ i, h_to.Vsrc i = Q.toHom.Vsrc i) ∧
      h_to.Vtgt = U ∧ h_to.fInv = (fun p => (ref p.1, p.2)) ∧
      (∀ i a y, h_to.unit i a y = O.cY i (ref a) y ∧
        h_to.shift i a y = O.u1Shift i (ref a) y) ∧
      IsCalibratedAffineComparison
        (opToCalibratedAffine O) (opToCalibratedAffine Q.object) h_to ∧
      IsCalibratedAffineComparison
        (opToCalibratedAffine Q.object) (opToCalibratedAffine O) h_from ∧
      CalibratedAffineComparisonGermEq
        (opToCalibratedAffine Q.object) (opToCalibratedAffine Q.object)
        (h4CompAffHom (opToCalibratedAffine O) h_from h_to)
        (idCalibratedAffineHom (opToCalibratedAffine Q.object)) := by
  set R := Q.object
  have hC := h3b_cal hO; have hAt := h3b_at hO
  have hAtR := h3b_at Q.independent; have hCR := h3b_cal Q.independent
  have hOY : ∀ a b, R.OY a b =
      {y ∈ O.OY (ref a) (ref b) | y ∈ U a ∧ O.phiY (ref a) (ref b) y ∈ U b} := fun a b => by
    ext y; constructor
    · intro hy
      refine ⟨(Q.finite.2.1 a b).1 hy, by
        have h := (hAtR.2.1 a b).2 hy; rwa [Q.chart] at h, ?_⟩
      have h := (hAtR.2.1 b a).2 (hAtR.2.2.2.2.1 a b hy)
      rw [Q.phi a b, Q.chart] at h; exact h
    · rintro ⟨hyO, hyU, hphiU⟩
      set w := O.phiY (ref a) (ref b) y
      have hyO_U : y ∈ O.UY (ref a) := (hAt.2.1 (ref a) (ref b)).2 hyO
      have hwO_U : w ∈ O.UY (ref b) :=
        (hAt.2.1 (ref b) (ref a)).2 (hAt.2.2.2.2.1 (ref a) (ref b) hyO)
      have hyR : y ∈ R.UY a := by rw [Q.chart]; exact hyU
      have hwR : w ∈ R.UY b := by rw [Q.chart]; exact hphiU
      have hyTo : y ∈ Q.toHom.Vsrc (ref a) := by
        rw [Q.toSrc]; exact ⟨hyO_U, a, by rw [(hAt.2.2.1 _).1]; exact hyO_U,
          by rw [(hAt.2.2.1 _).2 y hyO_U]; exact hyU⟩
      have hwTo : w ∈ Q.toHom.Vsrc (ref b) := by
        rw [Q.toSrc]; exact ⟨hwO_U, b, by rw [(hAt.2.2.1 _).1]; exact hwO_U,
          by rw [(hAt.2.2.1 _).2 w hwO_U]; exact hphiU⟩
      have hFa := h3b_mapsTo_eval hAtR Q.forward.2.2.2.2.2.1.1 hyTo
        (Q.forward.2.2.2.2.2.2.2.2.1 (ref a, y) (a, y)
          ⟨(a, y), h3b_same_refl hAtR hyR, by show y ∈ Q.toHom.Vtgt a; rw [Q.toTgt]; exact hyU,
            by dsimp only [opToCalibratedAffine]; rw [Q.toInv]; exact h3b_same_refl hAt hyO_U⟩)
      have hFb := h3b_mapsTo_eval hAtR Q.forward.2.2.2.2.2.1.1 hwTo
        (Q.forward.2.2.2.2.2.2.2.2.1 (ref b, w) (b, w)
          ⟨(b, w), h3b_same_refl hAtR hwR, by show w ∈ Q.toHom.Vtgt b; rw [Q.toTgt]; exact hphiU,
            by dsimp only [opToCalibratedAffine]; rw [Q.toInv]; exact h3b_same_refl hAt hwO_U⟩)
      have hFab := Q.forward.2.2.2.2.2.1.1 (ref a, y) (ref b, w) hyTo hwTo ⟨hyO, rfl⟩
      exact (h3b_same_trans hAtR (h3b_same_symm hAtR hFa) (h3b_same_trans hAtR hFab hFb)).1
  let h_from : CalibratedAffineHom α ι :=
    ⟨Q.fromHom.base, Q.fromHom.Vsrc, Q.fromHom.Vtgt, Q.fromHom.f, Q.fromHom.fInv, Q.fromHom.unit,
      fun a i y => O.u1Shift (ref a) i y⟩
  let h_to : CalibratedAffineHom ι α :=
    ⟨Q.toHom.base, Q.toHom.Vsrc, Q.toHom.Vtgt, Q.toHom.f, Q.toHom.fInv, Q.toHom.unit,
      fun i a y => O.u1Shift i (ref a) y⟩
  have hToSame : ∀ i a y, y ∈ h_to.Vsrc i → AtlasInChart R.OY (h_to.f (i, y)) a →
      AtlasSame O.OY O.phiY (i, y) (ref a, atlasCoord R.phiY (h_to.f (i, y)) a) := fun i a y hy ha => by
    have hM := Q.forward.2.2.2.2.2.2.2.1 (i, y) (a, atlasCoord R.phiY (Q.toHom.f (i, y)) a)
      ⟨(i, y), h3b_same_refl hAt ((Q.forward.2.2.2.1.1 i).2 hy), hy, h3b_in_same_coord ha⟩
    have haU : atlasCoord R.phiY (Q.toHom.f (i, y)) a ∈ U a := by
      have := (h3b_in_mem hAtR ha).2; rwa [Q.chart] at this
    have hE := h3b_mapsTo_eval hAt Q.forward.2.2.2.2.2.2.1.1
      (by show atlasCoord R.phiY (Q.toHom.f (i, y)) a ∈ Q.toHom.Vtgt a; rw [Q.toTgt]; exact haU) hM
    rw [Q.toInv] at hE; exact h3b_same_symm hAt hE
  have ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, _⟩ := Q.backward
  have ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, _⟩ := Q.forward
  have hFromC : IsCalibratedAffineComparison (opToCalibratedAffine R) (opToCalibratedAffine O) h_from :=
    ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9,
     fun a i => ⟨(b10 a i).1, (hC.2.2.2.1.1 (ref a) i).mono fun y hy => by
       have := hy.2; dsimp only [AtlasInChart, opToCalibratedAffine, h_from] at this ⊢
       rw [Q.fromMap] at this; exact this⟩,
     b11,
     fun a1 a2 i1 i2 y1 y2 hy1 hy2 hS hi1 hi2 => ⟨(b12 a1 a2 i1 i2 y1 y2 hy1 hy2 hS hi1 hi2).1, by
       have hCU := (Q.finite.2.2.2.2.2.2.1 a1 a2 y1 hS.1).2
       dsimp only [opToCalibratedAffine, h_from] at hS hi1 hi2 ⊢; rw [Q.fromMap] at hi1 hi2 ⊢
       have h1 : y1 ∈ O.OY (ref a1) (ref a2) := (Q.finite.2.1 a1 a2).1 hS.1
       have h2 : O.phiY (ref a1) (ref a2) y1 = y2 := by rw [← Q.phi]; exact hS.2
       have hA1 := hC.2.2.2.1.2.2 (ref a1) (ref a2) i2 y1 h1
         (by dsimp only [opToCalibratedAffine]; rw [h2]; exact hi2)
       have hS12 := h3b_same_trans hAt (h3b_same_symm hAt (h3b_in_same_coord hi1))
         (h3b_same_trans hAt ⟨h1, h2⟩ (h3b_in_same_coord hi2))
       have hA2 := hC.2.2.2.1.2.2 (ref a1) i1 i2 y1 hi1 hS12.1
       dsimp only [opToCalibratedAffine, atlasCoord] at hA1 hA2 ⊢
       rw [Q.fromUnit, hCU.2, ← h2]; exact h3b_alg_shift_diff hA1 hA2⟩,
     by filter_upwards [Q.finite.2.2.2.2.1, hC.2.2.2.2.1] with x hRx hOtau
        refine ⟨fun a z => (a, z), fun b z => (b, z), fun ab1 ab2 z => ⟨?_, fun a i ha _ _ hiQ => ?_⟩⟩
        · rcases (hRx ab1 ab2 z).1 with ⟨a0, ha0, hSa0⟩
          have ha0U : atlasCoord R.phiY (R.Q x ab1 ab2 z) a0 ∈ U a0 := by
            have := (h3b_in_mem hAtR ha0).2; rwa [Q.chart] at this
          exact ⟨(a0, _), h3b_in_same_coord ha0,
            by show _ ∈ Q.fromHom.Vsrc a0; rw [Q.fromSrc]; exact ha0U,
            by dsimp only [opToCalibratedAffine, h_from]; rw [Q.fromMap, Q.fromBase]; exact hSa0⟩
        · have hSa := (hRx ab1 ab2 z).2 a ha; have hSym := h3b_same_symm hAt hSa.1
          dsimp only [opToCalibratedAffine, h_from] at hiQ ⊢; rw [Q.fromBase] at hiQ ⊢; rw [Q.fromUnit]
          change O.tau x ab1 ab2 z i =
            (O.cY (ref a) i (atlasCoord R.phiY (R.Q x ab1 ab2 z) a))⁻¹ * R.tau x ab1 ab2 z a +
            O.u1Shift (ref a) i (atlasCoord R.phiY (R.Q x ab1 ab2 z) a)
          rw [hSa.2, show atlasCoord R.phiY (R.Q x ab1 ab2 z) a =
            atlasCoord O.phiY (O.Q x ab1 ab2 z) (ref a) from hSym.2.symm]
          exact hOtau.2.2.2.1 ab1 ab2 z (ref a) i hSym.1 hiQ⟩
  have hToC : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine R) h_to :=
    ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9,
     fun i a => ⟨(f10 i a).1, (hC.2.2.2.1.1 i (ref a)).mono fun y hy => (hToSame i a y hy.1 hy.2).1⟩,
     f11,
     fun i1 i2 a1 a2 y1 y2 hy1 hy2 hS ha1 ha2 => ⟨(f12 i1 i2 a1 a2 y1 y2 hy1 hy2 hS ha1 ha2).1, by
       have hSameR := h3b_same_trans hAtR (h3b_same_symm hAtR (h3b_in_same_coord ha1))
         (h3b_same_trans hAtR (Q.forward.2.2.2.2.2.1.1 (i1, y1) (i2, y2) hy1 hy2 hS)
           (h3b_in_same_coord ha2))
       have hCU := (Q.finite.2.2.2.2.2.2.1 a1 a2 _ hSameR.1).2
       dsimp only [opToCalibratedAffine, h_to] at hS ha1 ha2 hCU ⊢
       have hS1 := hToSame i1 a1 y1 hy1 ha1; have hS2 := hToSame i2 a2 y2 hy2 ha2
       have hA1 := hC.2.2.2.1.2.2 i1 i2 (ref a2) y1 hS.1
         (by dsimp only [opToCalibratedAffine]; rw [show O.phiY i1 i2 y1 = y2 from hS.2]; exact hS2.1)
       have hS12 := h3b_same_trans hAt (h3b_same_symm hAt hS1) (h3b_same_trans hAt hS hS2)
       have hA2 := hC.2.2.2.1.2.2 i1 (ref a1) (ref a2) y1 hS1.1
         (by dsimp only [opToCalibratedAffine]
             rw [show O.phiY i1 (ref a1) y1 = atlasCoord R.phiY (Q.toHom.f (i1, y1)) a1 from hS1.2]
             exact hS12.1)
       dsimp only [opToCalibratedAffine] at hA1 hA2
       rw [Q.toUnit, hCU.1, hCU.2, ← show O.phiY i1 i2 y1 = y2 from hS.2,
         ← show O.phiY i1 (ref a1) y1 = atlasCoord R.phiY (Q.toHom.f (i1, y1)) a1 from hS1.2]
       exact h3b_alg_shift_diff hA1 hA2⟩,
     by filter_upwards [Q.finite.2.2.2.2.1, hC.2.2.2.2.1] with x hRx hOtau
        refine ⟨fun a z => (a, z), fun b z => (b, z), fun ab1 ab2 z => ⟨?_, fun i a hi hy ha haQ => ?_⟩⟩
        · dsimp only [opToCalibratedAffine, h_to]; rw [Q.toBase]
          rcases (hRx ab1 ab2 z).1 with ⟨a0, ha0, hSa0⟩
          have ha0U : atlasCoord R.phiY (R.Q x ab1 ab2 z) a0 ∈ U a0 := by
            have := (h3b_in_mem hAtR ha0).2; rwa [Q.chart] at this
          have hy0 : atlasCoord R.phiY (R.Q x ab1 ab2 z) a0 ∈ O.UY (ref a0) := hUsub a0 ha0U
          have hyTo : atlasCoord R.phiY (R.Q x ab1 ab2 z) a0 ∈ Q.toHom.Vsrc (ref a0) := by
            rw [Q.toSrc]; exact ⟨hy0, a0, by rw [(hAt.2.2.1 _).1]; exact hy0,
              by rw [(hAt.2.2.1 _).2 _ hy0]; exact ha0U⟩
          exact ⟨(ref a0, _), h3b_same_symm hAt hSa0, hyTo, h3b_same_trans hAtR
            (h3b_mapsTo_eval hAtR Q.forward.2.2.2.2.2.1.1 hyTo
              (Q.forward.2.2.2.2.2.2.2.2.1 _ _ ⟨(a0, _), h3b_same_refl hAtR (h3b_in_mem hAtR ha0).2,
                by show _ ∈ Q.toHom.Vtgt a0; rw [Q.toTgt]; exact ha0U,
                by dsimp only [opToCalibratedAffine]; rw [Q.toInv]; exact h3b_same_refl hAt hy0⟩))
            (h3b_same_symm hAtR (h3b_in_same_coord ha0))⟩
        · dsimp only [opToCalibratedAffine, h_to] at hi hy ha haQ ⊢; rw [Q.toBase] at haQ ⊢
          have hSa := (hRx ab1 ab2 z).2 a haQ
          change R.tau x ab1 ab2 z a =
            (Q.toHom.unit i a (atlasCoord O.phiY (O.Q x ab1 ab2 z) i))⁻¹ * O.tau x ab1 ab2 z i +
            O.u1Shift i (ref a) (atlasCoord O.phiY (O.Q x ab1 ab2 z) i)
          rw [Q.toUnit, hSa.2]
          exact hOtau.2.2.2.1 ab1 ab2 z i (ref a) hi (h3b_same_symm hAt hSa.1).1⟩
  have hG2 : CalibratedAffineComparisonGermEq (opToCalibratedAffine R) (opToCalibratedAffine R)
      (h4CompAffHom (opToCalibratedAffine O) h_from h_to)
      (idCalibratedAffineHom (opToCalibratedAffine R)) := by
    have hUfrom : ∀ a y i, y ∈ h_from.Vsrc a → AtlasInChart O.OY (h_from.f (a, y)) i →
        h_from.unit a i y ≠ 0 := fun a y i hy hi => (hFromC.2.2.2.2.2.2.2.2.2.2.1 a y i hy hi).1
    have hUto : ∀ i w b, w ∈ h_to.Vsrc i → AtlasInChart R.OY (h_to.f (i, w)) b →
        h_to.unit i b w ≠ 0 := fun i w b hw hb => (hToC.2.2.2.2.2.2.2.2.2.2.1 i w b hw hb).1
    refine h3b_germEq_of_eval hCR hCR
      (Filter.EventuallyEq.of_eq (funext fun _ => by
        simp only [h4CompAffHom, h_from, h_to, idCalibratedAffineHom, Q.fromBase, Q.toBase, id_eq]))
      hFromC.2.2.2.1 (h3b_compAff_respects hC hFromC.2.2.2.2.2.1.1 hToC.2.2.2.2.2.1.1)
      (fun _ _ _ _ h => h)
      (h3b_compAff_cocycle hC hFromC.2.2.2.2.2.1.1 hFromC.2.2.2.2.2.2.2.2.2.2.2.1
        hToC.2.2.2.2.2.2.2.2.2.2.2.1 hUfrom hUto)
      (h3b_idAff_cocycle hCR) (fun _ _ _ _ hk => h3b_c_ne hAtR (h3b_lb Q.independent) hk)
      fun a y hy => ?_
    have hyU : y ∈ U a := by change y ∈ Q.fromHom.Vsrc a at hy; rwa [Q.fromSrc] at hy
    have hyR : y ∈ R.UY a := by rw [Q.chart]; exact hyU
    have hyO : y ∈ O.UY (ref a) := hUsub a hyU
    have hi : AtlasInChart O.OY (h_from.f (a, y)) (ref a) := by
      show (h_from.f (a, y)).2 ∈ O.OY (h_from.f (a, y)).1 (ref a)
      dsimp only [h_from]; rw [Q.fromMap, (hAt.2.2.1 (ref a)).1]; exact hyO
    have hyeq : atlasCoord O.phiY (h_from.f (a, y)) (ref a) = y := by
      show O.phiY (h_from.f (a, y)).1 (ref a) (h_from.f (a, y)).2 = y
      dsimp only [h_from]; rw [Q.fromMap]; exact (hAt.2.2.1 (ref a)).2 y hyO
    have hyTo : atlasCoord O.phiY (h_from.f (a, y)) (ref a) ∈ h_to.Vsrc (ref a) := by
      rw [hyeq]; show y ∈ Q.toHom.Vsrc (ref a); rw [Q.toSrc]
      exact ⟨hyO, a, by rw [(hAt.2.2.1 _).1]; exact hyO,
        by rw [(hAt.2.2.1 _).2 y hyO]; exact hyU⟩
    have hFto : AtlasSame R.OY R.phiY
        (h_to.f (ref a, atlasCoord O.phiY (h_from.f (a, y)) (ref a))) (a, y) := by
      rw [hyeq]; exact h3b_mapsTo_eval hAtR hToC.2.2.2.2.2.1.1 (by rwa [← hyeq])
        (hToC.2.2.2.2.2.2.2.2.1 _ _ ⟨(a, y), h3b_same_refl hAtR hyR,
          by show y ∈ Q.toHom.Vtgt a; rw [Q.toTgt]; exact hyU,
          by dsimp only [opToCalibratedAffine, h_to]; rw [Q.toInv]; exact h3b_same_refl hAt hyO⟩)
    have hEv := h3b_compAff_eval hCR hC hCR hToC.2.2.2.2.2.1.1 hFromC.2.2.2.2.2.2.2.2.2.2.2.1
      hToC.2.2.2.2.2.2.2.2.2.2.2.1 hUto hy hyR hi hyTo hFto.1
    refine ⟨hEv.1, hyR, h3b_same_trans hAtR hEv.2.1 hFto, fun b hb => ?_⟩
    have hb2 : AtlasInChart R.OY (a, y) b :=
      (h3b_same_trans hAtR (h3b_same_symm hAtR hFto)
        (h3b_same_trans hAtR (h3b_same_symm hAtR hEv.2.1) (h3b_in_same_coord hb))).1
    have hCU := (Q.finite.2.2.2.2.2.2.1 a b y hb2).2
    have hEb := h3b_compAff_eval hCR hC hCR hToC.2.2.2.2.2.1.1 hFromC.2.2.2.2.2.2.2.2.2.2.2.1
      hToC.2.2.2.2.2.2.2.2.2.2.2.1 hUto hy hyR hi hyTo
      (h3b_same_trans hAtR hFto (h3b_in_same_coord hb2)).1
    rw [hEb.2.2.1, hEb.2.2.2]; dsimp only [opToCalibratedAffine, h_from, h_to, idCalibratedAffineHom]
    have ha0 : O.u1Shift (ref a) (ref a) y = 0 := hC.2.2.2.1.2.1 (ref a) y hyO
    rw [hyeq, Q.fromUnit, Q.toUnit, hCU.1, hCU.2, (h3b_lb hO).2.1 (ref a) y hyO, ha0]
    exact ⟨mul_one _, by rw [mul_zero, zero_add]⟩
  exact ⟨h_to, h_from, hOY, Q.toBase, Q.fromBase, Q.fromSrc, Q.fromMap,
    fun a i y => ⟨Q.fromUnit a i y, rfl⟩, fun _ => rfl, Q.toTgt, Q.toInv,
    fun i a y => ⟨Q.toUnit i a y, rfl⟩, hToC, hFromC, hG2⟩

private lemma h3b_clause2_pullback_arrow {Lam : ℂ} {ι₁ ι₃ : Type} {m n n_tgt : ℕ}
    {O1 : IndependentOperatorTuple ι₁} {O3 : IndependentOperatorTuple ι₃}
    {O1' : IndependentOperatorTuple (Fin m)} {O3' : IndependentOperatorTuple (Fin n)}
    {p1 : Fin m → ι₁} {p3 : Fin n → ι₃}
    {U1 : Fin m → Set P9Pt} {U3 : Fin n → Set P9Pt}
    {h_from1 : CalibratedAffineHom (Fin m) ι₁} {h_to3 : CalibratedAffineHom ι₃ (Fin n)}
    {rho3 : ℝ} {E3 : Point → Matrix Index Index ℂ} {phi3 psi3 : Point → Point}
    {h3 : CalibratedAffineHom ι₁ ι₃} {s : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO3 : IsIndependentOperatorObjectV2 Lam O3)
    (hO1' : IsIndependentOperatorObjectV2 Lam O1') (hO3' : IsIndependentOperatorObjectV2 Lam O3')
    (hRef1 : IsOpFiniteRefinementV2 O1 O1' p1) (hRef3 : IsOpFiniteRefinementV2 O3 O3' p3)
    (hRef3Near : h4IsOpRefinementNear O3 O3' p3 (h3.base 0))
    (h1U : O1'.UY = U1) (h3U : O3'.UY = U3)
    (h1OY : ∀ a b, O1'.OY a b =
      {y ∈ O1.OY (p1 a) (p1 b) | y ∈ U1 a ∧ O1.phiY (p1 a) (p1 b) y ∈ U1 b})
    (h3OY : ∀ a b, O3'.OY a b =
      {y ∈ O3.OY (p3 a) (p3 b) | y ∈ U3 a ∧ O3.phiY (p3 a) (p3 b) y ∈ U3 b})
    (h1Phi : ∀ a b, O1'.phiY a b = O1.phiY (p1 a) (p1 b))
    (h3Phi : ∀ a b, O3'.phiY a b = O3.phiY (p3 a) (p3 b))
    (hFrom1B : h_from1.base = id) (hFrom1V : h_from1.Vsrc = U1)
    (hFrom1f : h_from1.f = (fun p => (p1 p.1, p.2)))
    (hFrom1US : ∀ a i y, h_from1.unit a i y = O1.cY (p1 a) i y ∧
      h_from1.shift a i y = O1.u1Shift (p1 a) i y)
    (hFrom1C : IsCalibratedAffineComparison
      (opToCalibratedAffine O1') (opToCalibratedAffine O1) h_from1)
    (hTo3B : h_to3.base = id)
    (hTo3V : ∀ k, h_to3.Vsrc k =
      {y ∈ O3.UY k | ∃ b, y ∈ O3.OY k (p3 b) ∧ O3.phiY k (p3 b) y ∈ U3 b})
    (hTo3Tgt : h_to3.Vtgt = U3) (hTo3Inv : h_to3.fInv = (fun p => (p3 p.1, p.2)))
    (hTo3US : ∀ k b y, h_to3.unit k b y = O3.cY k (p3 b) y ∧
      h_to3.shift k b y = O3.u1Shift k (p3 b) y)
    (hTo3C : IsCalibratedAffineComparison
      (opToCalibratedAffine O3) (opToCalibratedAffine O3') h_to3)
    (hU1sub : ∀ a, U1 a ⊆ h3.Vsrc (p1 a))
    (hU3tgtSub : ∀ b, b.val < n_tgt → U3 b ⊆ h3.Vtgt (p3 b))
    (hZeroDisj : ∀ b, ¬ b.val < n_tgt → ∀ ab1 ab2 z,
      ¬ AtlasInChart O3'.OY (O3'.Q (h3.base 0) ab1 ab2 z) b)
    (hWTgt : ∀ᶠ u in 𝓝 (h3.base 0), ∀ ab1 ab2 z,
      ∃ b : Fin n, b.val < n_tgt ∧ AtlasInChart O3'.OY (O3'.Q u ab1 ab2 z) b)
    (hSkySurj : ∀ ab1 ab2 z, ∃ a1 b1 z1,
      AtlasMapsTo O1.OY O1.phiY O3.OY O3.phiY h3.Vsrc h3.f
        (O1.Q 0 a1 b1 z1) (O3.Q (h3.base 0) ab1 ab2 z))
    (h3Arr : IsCalibratedAffinePhysicalArrow
      (opToCalibratedAffine O1) (opToCalibratedAffine O3) rho3 E3 phi3 psi3 h3 s) :
    ∃ g : CalibratedAffineHom (Fin m) (Fin n),
      g.base = h3.base ∧
      (∀ a, g.Vsrc a ⊆ U1 a) ∧
      (∀ b, g.Vtgt b ⊆ U3 b) ∧
      (∀ b, ¬ b.val < n_tgt → g.Vtgt b = ∅) ∧
      (∀ a b y, g.unit a b y = h3.unit (p1 a) (p3 b) y) ∧
      (∀ p, p.2 ∈ g.Vsrc p.1 →
        AtlasSame O3.OY O3.phiY (h3.f (p1 p.1, p.2)) (p3 (g.f p).1, (g.f p).2)) ∧
      (∀ p q, AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY g.Vsrc g.f p q →
        AtlasMapsTo O1.OY O1.phiY O3.OY O3.phiY h3.Vsrc h3.f (p1 p.1, p.2) (p3 q.1, q.2)) ∧
      (∀ a b y, y ∈ g.Vtgt b → AtlasInChart O1'.OY (g.fInv (b, y)) a →
        atlasCoord O1'.phiY (g.fInv (b, y)) a ∈ g.Vsrc a) ∧
      IsCalibratedAffinePhysicalArrow
        (opToCalibratedAffine O1') (opToCalibratedAffine O3') rho3 E3 phi3 psi3 g s ∧
      (∀ ab1 ab2 z a, AtlasInChart O1'.OY (O1'.Q 0 ab1 ab2 z) a →
        atlasCoord O1'.phiY (O1'.Q 0 ab1 ab2 z) a ∈ g.Vsrc a) ∧
      (∀ ab1 ab2 z b, AtlasInChart O3'.OY (O3'.Q (h3.base 0) ab1 ab2 z) b →
        atlasCoord O3'.phiY (O3'.Q (h3.base 0) ab1 ab2 z) b ∈ g.Vtgt b) ∧
      CalibratedAffineComparisonGermEq
        (opToCalibratedAffine O1') (opToCalibratedAffine O3')
        g (h4CompAffHom (opToCalibratedAffine O3)
            (h4CompAffHom (opToCalibratedAffine O1) h_from1 h3) h_to3) := by
  subst h1U; subst h3U
  have hC1 := h3b_cal hO1; have hC3 := h3b_cal hO3
  have hC1' := h3b_cal hO1'; have hC3' := h3b_cal hO3'
  have hAt1 := h3b_at hO1; have hAt3 := h3b_at hO3
  have hAt1' := h3b_at hO1'; have hAt3' := h3b_at hO3'
  have hLift1 : ∀ p q : Fin m × P9Pt, AtlasSame O1'.OY O1'.phiY p q →
      AtlasSame O1.OY O1.phiY (p1 p.1, p.2) (p1 q.1, q.2) :=
    fun p q h => ⟨(hRef1.2.1 p.1 q.1).1 h.1, by rw [← h1Phi p.1 q.1]; exact h.2⟩
  have hLift3 : ∀ p q : Fin n × P9Pt, AtlasSame O3'.OY O3'.phiY p q →
      AtlasSame O3.OY O3.phiY (p3 p.1, p.2) (p3 q.1, q.2) :=
    fun p q h => ⟨(hRef3.2.1 p.1 q.1).1 h.1, by rw [← h3Phi p.1 q.1]; exact h.2⟩
  have hDrop1 : ∀ p q : Fin m × P9Pt, p.2 ∈ O1'.UY p.1 → q.2 ∈ O1'.UY q.1 →
      AtlasSame O1.OY O1.phiY (p1 p.1, p.2) (p1 q.1, q.2) → AtlasSame O1'.OY O1'.phiY p q :=
    fun p q hp hq h => ⟨by rw [h1OY]; exact ⟨h.1, hp, by rw [h.2]; exact hq⟩,
      by rw [h1Phi p.1 q.1]; exact h.2⟩
  have hDrop3 : ∀ p q : Fin n × P9Pt, p.2 ∈ O3'.UY p.1 → q.2 ∈ O3'.UY q.1 →
      AtlasSame O3.OY O3.phiY (p3 p.1, p.2) (p3 q.1, q.2) → AtlasSame O3'.OY O3'.phiY p q :=
    fun p q hp hq h => ⟨by rw [h3OY]; exact ⟨h.1, hp, by rw [h.2]; exact hq⟩,
      by rw [h3Phi p.1 q.1]; exact h.2⟩
  have h0m : Fin m := (hRef1.2.2.2.2.1.self_of_nhds false false (0, 0)).1.choose
  have h0n : Fin n := (hRef3.2.2.2.2.1.self_of_nhds false false (0, 0)).1.choose
  let Vsrc : Fin m → Set P9Pt := fun a =>
    {y ∈ O1'.UY a | ∃ b : Fin n, b.val < n_tgt ∧
      AtlasInChart O3.OY (h3.f (p1 a, y)) (p3 b) ∧
      atlasCoord O3.phiY (h3.f (p1 a, y)) (p3 b) ∈ O3'.UY b}
  let Vtgt : Fin n → Set P9Pt := fun b =>
    if b.val < n_tgt then
      {y ∈ O3'.UY b | ∃ a : Fin m, AtlasInChart O1.OY (h3.fInv (p3 b, y)) (p1 a) ∧
        atlasCoord O1.phiY (h3.fInv (p3 b, y)) (p1 a) ∈ O1'.UY a}
    else ∅
  let f : Fin m × P9Pt → Fin n × P9Pt := fun p =>
    if h : ∃ b : Fin n, b.val < n_tgt ∧ AtlasInChart O3.OY (h3.f (p1 p.1, p.2)) (p3 b) ∧
        atlasCoord O3.phiY (h3.f (p1 p.1, p.2)) (p3 b) ∈ O3'.UY b then
      (h.choose, atlasCoord O3.phiY (h3.f (p1 p.1, p.2)) (p3 h.choose))
    else (h0n, 0)
  let fInv : Fin n × P9Pt → Fin m × P9Pt := fun q =>
    if h : ∃ a : Fin m, AtlasInChart O1.OY (h3.fInv (p3 q.1, q.2)) (p1 a) ∧
        atlasCoord O1.phiY (h3.fInv (p3 q.1, q.2)) (p1 a) ∈ O1'.UY a then
      (h.choose, atlasCoord O1.phiY (h3.fInv (p3 q.1, q.2)) (p1 h.choose))
    else (h0m, 0)
  let g : CalibratedAffineHom (Fin m) (Fin n) :=
    ⟨h3.base, Vsrc, Vtgt, f, fInv, fun a b y => h3.unit (p1 a) (p3 b) y,
      fun a b y => h3.shift (p1 a) (p3 b) y⟩
  have hVtgt_pos : ∀ {b : Fin n}, b.val < n_tgt → Vtgt b =
      {y ∈ O3'.UY b | ∃ a : Fin m, AtlasInChart O1.OY (h3.fInv (p3 b, y)) (p1 a) ∧
        atlasCoord O1.phiY (h3.fInv (p3 b, y)) (p1 a) ∈ O1'.UY a} := fun hlt => by
    simp only [Vtgt, eq_true hlt, ite_true]
  have hVtgt_neg : ∀ {b : Fin n}, ¬ b.val < n_tgt → Vtgt b = ∅ := fun hn => by
    simp only [Vtgt, eq_false hn, ite_false]
  have hVtgt_lt : ∀ {b y}, y ∈ Vtgt b → b.val < n_tgt := fun {b y} hy => by
    by_contra hn; rw [hVtgt_neg hn] at hy; exact hy
  have hVtgt_mem : ∀ {b y}, y ∈ Vtgt b →
      y ∈ O3'.UY b ∧ ∃ a : Fin m, AtlasInChart O1.OY (h3.fInv (p3 b, y)) (p1 a) ∧
        atlasCoord O1.phiY (h3.fInv (p3 b, y)) (p1 a) ∈ O1'.UY a := fun {b y} hy => by
    have hlt := hVtgt_lt hy; rw [hVtgt_pos hlt] at hy; exact hy
  have hV1o : ∀ a, IsOpen (Vsrc a) ∧ Vsrc a ⊆ O1'.UY a := fun a =>
    ⟨isOpen_iff_mem_nhds.mpr fun y ⟨hyU, b, hlt, hb, hw⟩ => by
      have hA := h3b_open_atlasIn hAt3 (fun i => (h3Arr.2.2.2.2.1.1 i).1)
        h3Arr.2.2.2.2.2.2.1 (p1 a) (p3 b)
      exact Filter.mem_of_superset
        (((hAt1'.1 a).inter (hA.2.isOpen_inter_preimage hA.1 (hAt3'.1 b))).mem_nhds
          ⟨hyU, ⟨hU1sub a hyU, hb⟩, hw⟩)
        fun _ hz => ⟨hz.1, b, hlt, hz.2.1.2, hz.2.2⟩,
     fun _ h => h.1⟩
  have hV2o : ∀ b, IsOpen (Vtgt b) ∧ Vtgt b ⊆ O3'.UY b := fun b => by
    by_cases hlt : b.val < n_tgt
    · rw [hVtgt_pos hlt]
      refine ⟨isOpen_iff_mem_nhds.mpr fun y ⟨hyU, a, ha, hw⟩ => ?_, fun _ h => h.1⟩
      have hA := h3b_open_atlasIn hAt1 (fun k => (h3Arr.2.2.2.2.2.1.1 k).1)
        h3Arr.2.2.2.2.2.2.2.1 (p3 b) (p1 a)
      exact Filter.mem_of_superset
        (((hAt3'.1 b).inter (hA.2.isOpen_inter_preimage hA.1 (hAt1'.1 a))).mem_nhds
          ⟨hyU, ⟨hU3tgtSub b hlt hyU, ha⟩, hw⟩)
        fun _ hz => ⟨hz.1, a, hz.2.1.2, hz.2.2⟩
    · rw [hVtgt_neg hlt]; exact ⟨isOpen_empty, Set.empty_subset _⟩
  have hfSame : ∀ p, p.2 ∈ Vsrc p.1 →
      (f p).1.val < n_tgt ∧ (f p).2 ∈ O3'.UY (f p).1 ∧
      AtlasSame O3.OY O3.phiY (h3.f (p1 p.1, p.2)) (p3 (f p).1, (f p).2) := fun p hp => by
    simp only [f, dite_eq_left hp.2]
    exact ⟨hp.2.choose_spec.1, hp.2.choose_spec.2.2, h3b_in_same_coord hp.2.choose_spec.2.1⟩
  have hInvSame : ∀ q, q.2 ∈ Vtgt q.1 →
      (fInv q).2 ∈ O1'.UY (fInv q).1 ∧
      AtlasSame O1.OY O1.phiY (h3.fInv (p3 q.1, q.2)) (p1 (fInv q).1, (fInv q).2) := fun q hq => by
    have hm := hVtgt_mem hq
    simp only [fInv, dite_eq_left hm.2]
    exact ⟨hm.2.choose_spec.2, h3b_in_same_coord hm.2.choose_spec.1⟩
  have hfMap : IsAtlasMapOn O1'.OY O1'.phiY O3'.OY O3'.phiY Vsrc f :=
    ⟨fun p q hp hq hS => hDrop3 _ _ (hfSame p hp).2.1 (hfSame q hq).2.1
      (h3b_same_trans hAt3 (h3b_same_symm hAt3 (hfSame p hp).2.2)
        (h3b_same_trans hAt3
          (h3Arr.2.2.2.2.2.2.1.1 _ _ (hU1sub p.1 hp.1) (hU1sub q.1 hq.1) (hLift1 p q hS))
          (hfSame q hq).2.2)),
     fun ⟨a, y⟩ hy => by
       rcases hy.2 with ⟨b, _, hb, hw⟩
       rcases h3Arr.2.2.2.2.2.2.1.2 (p1 a, y) (hU1sub a hy.1) with ⟨k, hEvk, hDf⟩
       have hkb := (h3b_same_trans hAt3 (h3b_same_symm hAt3 (h3b_in_same_coord hEvk.self_of_nhds))
         (h3b_in_same_coord hb)).1
       have hA := h3b_open_atlasIn hAt3 (fun i => (h3Arr.2.2.2.2.1.1 i).1)
         h3Arr.2.2.2.2.2.2.1 (p1 a) (p3 b)
       have hNh : ∀ᶠ y' in 𝓝 y, y' ∈ Vsrc a ∧ AtlasInChart O3.OY (h3.f (p1 a, y')) (p3 b) ∧
           atlasCoord O3.phiY (h3.f (p1 a, y')) (p3 b) ∈ O3'.UY b ∧
           AtlasInChart O3.OY (h3.f (p1 a, y')) k ∧
           atlasCoord O3.phiY (h3.f (p1 a, y')) k ∈ O3.OY k (p3 b) := by
         filter_upwards [(hV1o a).1.mem_nhds hy,
           (hA.2.isOpen_inter_preimage hA.1 (hAt3'.1 b)).mem_nhds ⟨⟨hU1sub a hy.1, hb⟩, hw⟩,
           hEvk, hDf.continuousAt.preimage_mem_nhds ((hAt3.2.1 k (p3 b)).1.mem_nhds hkb)]
           with y' h1 h2 h3' h4; exact ⟨h1, h2.1.2, h2.2, h3', h4⟩
       refine ⟨b, hNh.mono fun y' h =>
         (hDrop3 (f (a, y')) (b, atlasCoord O3.phiY (h3.f (p1 a, y')) (p3 b)) (hfSame _ h.1).2.1
           h.2.2.1 (h3b_same_trans hAt3 (h3b_same_symm hAt3 (hfSame _ h.1).2.2)
             (h3b_in_same_coord h.2.1))).1, ?_⟩
       dsimp only [opToCalibratedAffine] at hDf
       exact (((hAt3.2.2.2.1 k (p3 b)).differentiableAt
         ((hAt3.2.1 k (p3 b)).1.mem_nhds hkb)).comp y hDf).congr_of_eventuallyEq
         (hNh.mono fun y' h => by
           have h1 := (hDrop3 (f (a, y')) (b, atlasCoord O3.phiY (h3.f (p1 a, y')) (p3 b))
             (hfSame _ h.1).2.1 h.2.2.1 (h3b_same_trans hAt3 (h3b_same_symm hAt3 (hfSame _ h.1).2.2)
               (h3b_in_same_coord h.2.1))).2
           have h2 := (h3b_same_trans hAt3 (h3b_in_same_coord h.2.2.2.1)
             (h3b_in_same_coord h.2.2.2.2)).2
           exact h1.trans h2)⟩
  have hInvMap : IsAtlasMapOn O3'.OY O3'.phiY O1'.OY O1'.phiY Vtgt fInv :=
    ⟨fun p q hp hq hS => hDrop1 _ _ (hInvSame p hp).1 (hInvSame q hq).1
      (h3b_same_trans hAt1 (h3b_same_symm hAt1 (hInvSame p hp).2)
        (h3b_same_trans hAt1
          (h3Arr.2.2.2.2.2.2.2.1.1 _ _ (hU3tgtSub p.1 (hVtgt_lt hp) (hVtgt_mem hp).1)
            (hU3tgtSub q.1 (hVtgt_lt hq) (hVtgt_mem hq).1) (hLift3 p q hS))
          (hInvSame q hq).2)),
     fun ⟨b, y⟩ hy => by
       have hlt := hVtgt_lt hy; have hm := hVtgt_mem hy
       rcases hm.2 with ⟨a, ha, hw⟩
       rcases h3Arr.2.2.2.2.2.2.2.1.2 (p3 b, y) (hU3tgtSub b hlt hm.1) with ⟨i, hEvi, hDf⟩
       have hia := (h3b_same_trans hAt1 (h3b_same_symm hAt1 (h3b_in_same_coord hEvi.self_of_nhds))
         (h3b_in_same_coord ha)).1
       have hA := h3b_open_atlasIn hAt1 (fun k => (h3Arr.2.2.2.2.2.1.1 k).1)
         h3Arr.2.2.2.2.2.2.2.1 (p3 b) (p1 a)
       have hNh : ∀ᶠ y' in 𝓝 y, y' ∈ Vtgt b ∧ AtlasInChart O1.OY (h3.fInv (p3 b, y')) (p1 a) ∧
           atlasCoord O1.phiY (h3.fInv (p3 b, y')) (p1 a) ∈ O1'.UY a ∧
           AtlasInChart O1.OY (h3.fInv (p3 b, y')) i ∧
           atlasCoord O1.phiY (h3.fInv (p3 b, y')) i ∈ O1.OY i (p1 a) := by
         filter_upwards [(hV2o b).1.mem_nhds hy,
           (hA.2.isOpen_inter_preimage hA.1 (hAt1'.1 a)).mem_nhds
             ⟨⟨hU3tgtSub b hlt hm.1, ha⟩, hw⟩,
           hEvi, hDf.continuousAt.preimage_mem_nhds ((hAt1.2.1 i (p1 a)).1.mem_nhds hia)]
           with y' h1 h2 h3' h4; exact ⟨h1, h2.1.2, h2.2, h3', h4⟩
       refine ⟨a, hNh.mono fun y' h =>
         (hDrop1 (fInv (b, y')) (a, atlasCoord O1.phiY (h3.fInv (p3 b, y')) (p1 a))
           (hInvSame _ h.1).1 h.2.2.1 (h3b_same_trans hAt1 (h3b_same_symm hAt1 (hInvSame _ h.1).2)
             (h3b_in_same_coord h.2.1))).1, ?_⟩
       dsimp only [opToCalibratedAffine] at hDf
       exact (((hAt1.2.2.2.1 i (p1 a)).differentiableAt
         ((hAt1.2.1 i (p1 a)).1.mem_nhds hia)).comp y hDf).congr_of_eventuallyEq
         (hNh.mono fun y' h => by
           have h1 := (hDrop1 (fInv (b, y')) (a, atlasCoord O1.phiY (h3.fInv (p3 b, y')) (p1 a))
             (hInvSame _ h.1).1 h.2.2.1 (h3b_same_trans hAt1 (h3b_same_symm hAt1 (hInvSame _ h.1).2)
               (h3b_in_same_coord h.2.1))).2
           have h2 := (h3b_same_trans hAt1 (h3b_in_same_coord h.2.2.2.1)
             (h3b_in_same_coord h.2.2.2.2)).2
           exact h1.trans h2)⟩
  have hDown : ∀ p q, AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY Vsrc f p q →
      AtlasMapsTo O1.OY O1.phiY O3.OY O3.phiY h3.Vsrc h3.f (p1 p.1, p.2) (p3 q.1, q.2) :=
    fun p q ⟨p0, hpS, hp0V, hfp0⟩ =>
      ⟨(p1 p0.1, p0.2), hLift1 p p0 hpS, hU1sub p0.1 hp0V.1,
        h3b_same_trans hAt3 (hfSame p0 hp0V).2.2 (hLift3 _ q hfp0)⟩
  have hUp : ∀ p q, p.2 ∈ O1'.UY p.1 → q.1.val < n_tgt → q.2 ∈ O3'.UY q.1 →
      AtlasMapsTo O1.OY O1.phiY O3.OY O3.phiY h3.Vsrc h3.f (p1 p.1, p.2) (p3 q.1, q.2) →
      AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY Vsrc f p q := fun p q hp hqlt hq hM =>
    have hE := h3b_mapsTo_eval hAt3 h3Arr.2.2.2.2.2.2.1.1 (hU1sub p.1 hp) hM
    have hpV : p.2 ∈ Vsrc p.1 := ⟨hp, q.1, hqlt, hE.1, by rw [h3b_same_coord hE]; exact hq⟩
    ⟨p, h3b_same_refl hAt1' hp, hpV,
      hDrop3 _ q (hfSame p hpV).2.1 hq (h3b_same_trans hAt3 (h3b_same_symm hAt3 (hfSame p hpV).2.2) hE)⟩
  have hBi : ∀ p q, AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY Vsrc f p q ↔
      AtlasMapsTo O3'.OY O3'.phiY O1'.OY O1'.phiY Vtgt fInv q p := fun p q =>
    ⟨fun ⟨p0, hpS, hp0V, hfp0⟩ =>
      let q0 := f p0; have hq0lt := (hfSame p0 hp0V).1; have hq0U := (hfSame p0 hp0V).2.1
      have hInvE := h3b_mapsTo_eval hAt1 h3Arr.2.2.2.2.2.2.2.1.1 (hU3tgtSub q0.1 hq0lt hq0U)
        (h3Arr.2.2.2.2.2.2.2.2.1 _ _
          ⟨(p1 p0.1, p0.2), h3b_same_refl hAt1 ((h3Arr.2.2.2.2.1.1 _).2 (hU1sub p0.1 hp0V.1)),
            hU1sub p0.1 hp0V.1, (hfSame p0 hp0V).2.2⟩)
      have hq0V : q0.2 ∈ Vtgt q0.1 := by
        rw [hVtgt_pos hq0lt]
        exact ⟨hq0U, p0.1, hInvE.1, by rw [h3b_same_coord hInvE]; exact hp0V.1⟩
      ⟨q0, h3b_same_symm hAt3' hfp0, hq0V,
        h3b_same_trans hAt1' (hDrop1 _ p0 (hInvSame q0 hq0V).1 hp0V.1
          (h3b_same_trans hAt1 (h3b_same_symm hAt1 (hInvSame q0 hq0V).2) hInvE))
          (h3b_same_symm hAt1' hpS)⟩,
     fun ⟨q0, hqS, hq0V, hfq0⟩ =>
      let p0 := fInv q0; have hq0lt := hVtgt_lt hq0V; have hq0m := hVtgt_mem hq0V
      have hp0U := (hInvSame q0 hq0V).1
      have hFE := h3b_mapsTo_eval hAt3 h3Arr.2.2.2.2.2.2.1.1 (hU1sub p0.1 hp0U)
        (h3Arr.2.2.2.2.2.2.2.2.2.1 _ _
          ⟨(p3 q0.1, q0.2), h3b_same_refl hAt3
              ((h3Arr.2.2.2.2.2.1.1 _).2 (hU3tgtSub q0.1 hq0lt hq0m.1)),
            hU3tgtSub q0.1 hq0lt hq0m.1, (hInvSame q0 hq0V).2⟩)
      have hp0V : p0.2 ∈ Vsrc p0.1 :=
        ⟨hp0U, q0.1, hq0lt, hFE.1, by rw [h3b_same_coord hFE]; exact hq0m.1⟩
      ⟨p0, h3b_same_symm hAt1' hfq0, hp0V,
        h3b_same_trans hAt3' (hDrop3 _ q0 (hfSame p0 hp0V).2.1 hq0m.1
          (h3b_same_trans hAt3 (h3b_same_symm hAt3 (hfSame p0 hp0V).2.2) hFE))
          (h3b_same_symm hAt3' hqS)⟩⟩
  have hQ3cov := h3Arr.1.continuousAt.tendsto.eventually hRef3Near
  have hWTgt_pb := h3Arr.1.continuousAt.tendsto.eventually hWTgt
  have hSky : ∀ᶠ x in 𝓝 (0 : MPt), ∃ r1 r2 : Bool → ℂ → Bool × ℂ, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      let a' := (r1 ab1 z.1).1; let b' := (r2 ab2 z.2).1; let z' := ((r1 ab1 z.1).2, (r2 ab2 z.2).2)
      AtlasMapsTo O1'.OY O1'.phiY O3'.OY O3'.phiY g.Vsrc g.f
        (O1'.Q x ab1 ab2 z) (O3'.Q (g.base x) a' b' z') ∧
      ∀ a b, AtlasInChart O1'.OY (O1'.Q x ab1 ab2 z) a →
        let y := atlasCoord O1'.phiY (O1'.Q x ab1 ab2 z) a
        y ∈ g.Vsrc a → AtlasInChart O3'.OY (g.f (a, y)) b →
        AtlasInChart O3'.OY (O3'.Q (g.base x) a' b' z') b →
        O3'.tau (g.base x) a' b' z' b = (g.unit a b y)⁻¹ * O1'.tau x ab1 ab2 z a + g.shift a b y := by
    filter_upwards [h3Arr.2.2.2.2.2.2.2.2.2.2.2.2.2, hRef1.2.2.2.2.1, hQ3cov, hWTgt_pb]
      with x ⟨r1, r2, hr⟩ h1x h3x hTgtX
    refine ⟨r1, r2, fun ab1 ab2 z => ?_⟩
    rcases (h1x ab1 ab2 z).1 with ⟨a0, ha0, hSa0⟩
    rcases hTgtX (r1 ab1 z.1).1 (r2 ab2 z.2).1 ((r1 ab1 z.1).2, (r2 ab2 z.2).2) with ⟨b0, hb0lt, hb0⟩
    have hSb0 := ((h3x.1 (r1 ab1 z.1).1 (r2 ab2 z.2).1 ((r1 ab1 z.1).2, (r2 ab2 z.2).2)).2 b0 hb0).1
    refine ⟨h3b_mapsTo_congr hAt1' hAt3' (h3b_same_symm hAt1' (h3b_in_same_coord ha0))
      (h3b_same_symm hAt3' (h3b_in_same_coord hb0))
      (hUp (a0, _) (b0, _) (h3b_in_mem hAt1' ha0).2 hb0lt (h3b_in_mem hAt3' hb0).2
        (h3b_mapsTo_congr hAt1 hAt3 (h3b_same_symm hAt1 hSa0) (h3b_same_symm hAt3 hSb0)
          (hr ab1 ab2 z).1)), fun a b ha hy hb hbQ => ?_⟩
    have hSa := (h1x ab1 ab2 z).2 a ha; have hSb := (h3x.1 _ _ _).2 b hbQ
    have hEqY : atlasCoord O1.phiY (O1.Q x ab1 ab2 z) (p1 a) =
        atlasCoord O1'.phiY (O1'.Q x ab1 ab2 z) a := (h3b_same_symm hAt1 hSa.1).2
    rw [hSb.2, hSa.2]
    have hT := (hr ab1 ab2 z).2 (p1 a) (p3 b) (h3b_same_symm hAt1 hSa.1).1
      (by dsimp only [opToCalibratedAffine]; rw [hEqY]; exact hU1sub a hy.1)
      (by dsimp only [opToCalibratedAffine]; rw [hEqY]
          exact (h3b_same_trans hAt3 (hfSame (a, _) hy).2.2 (hLift3 _ (b, _) (h3b_in_same_coord hb))).1)
      (h3b_same_symm hAt3 hSb.1).1
    dsimp only [opToCalibratedAffine, g] at hT ⊢; rwa [hEqY] at hT
  have hSrc0 : ∀ ab1 ab2 z a, AtlasInChart O1'.OY (O1'.Q 0 ab1 ab2 z) a →
      atlasCoord O1'.phiY (O1'.Q 0 ab1 ab2 z) a ∈ g.Vsrc a := fun ab1 ab2 z a ha => by
    rcases hSky.self_of_nhds with ⟨r1, r2, hr⟩
    have hya : atlasCoord O1'.phiY (O1'.Q 0 ab1 ab2 z) a ∈ O1'.UY a := (h3b_in_mem hAt1' ha).2
    rcases hWTgt.self_of_nhds (r1 ab1 z.1).1 (r2 ab2 z.2).1 ((r1 ab1 z.1).2, (r2 ab2 z.2).2) with
      ⟨b0, hb0lt, hb0⟩
    have hD := hDown (a, atlasCoord O1'.phiY (O1'.Q 0 ab1 ab2 z) a)
      (b0, atlasCoord O3'.phiY (O3'.Q (g.base 0) _ _ _) b0)
      (h3b_mapsTo_congr hAt1' hAt3' (h3b_in_same_coord ha) (h3b_in_same_coord hb0) (hr ab1 ab2 z).1)
    have hE := h3b_mapsTo_eval hAt3 h3Arr.2.2.2.2.2.2.1.1 (hU1sub a hya) hD
    exact ⟨hya, b0, hb0lt, hE.1, by rw [h3b_same_coord hE]; exact (h3b_in_mem hAt3' hb0).2⟩
  have hTgt0 : ∀ ab1 ab2 z b, AtlasInChart O3'.OY (O3'.Q (h3.base 0) ab1 ab2 z) b →
      atlasCoord O3'.phiY (O3'.Q (h3.base 0) ab1 ab2 z) b ∈ g.Vtgt b := fun ab1 ab2 z b hb => by
    have hblt : b.val < n_tgt := by
      by_contra hn; exact hZeroDisj b hn ab1 ab2 z hb
    have hwb : atlasCoord O3'.phiY (O3'.Q (h3.base 0) ab1 ab2 z) b ∈ O3'.UY b :=
      (h3b_in_mem hAt3' hb).2
    rcases hSkySurj ab1 ab2 z with ⟨a1, b1, z1, hM⟩
    rcases (hRef1.2.2.2.2.1.self_of_nhds a1 b1 z1).1 with ⟨a0, ha0, hSa0⟩
    have hE := h3b_mapsTo_eval hAt1 h3Arr.2.2.2.2.2.2.2.1.1 (hU3tgtSub b hblt hwb)
      (h3Arr.2.2.2.2.2.2.2.2.1 _ _ (h3b_mapsTo_congr hAt1 hAt3 (h3b_same_symm hAt1 hSa0)
        (h3b_same_symm hAt3 ((hRef3Near.self_of_nhds.1 ab1 ab2 z).2 b hb).1) hM))
    change _ ∈ Vtgt b; rw [hVtgt_pos hblt]
    exact ⟨hwb, a0, hE.1, by rw [h3b_same_coord hE]; exact (h3b_in_mem hAt1' ha0).2⟩
  have hInvVsrc : ∀ a b y, y ∈ g.Vtgt b → AtlasInChart O1'.OY (g.fInv (b, y)) a →
      atlasCoord O1'.phiY (g.fInv (b, y)) a ∈ g.Vsrc a := fun a b y hy ha =>
    have hblt := hVtgt_lt hy; have hbm := hVtgt_mem hy
    have hya : atlasCoord O1'.phiY (g.fInv (b, y)) a ∈ O1'.UY a := (h3b_in_mem hAt1' ha).2
    have hE := h3b_mapsTo_eval hAt3 h3Arr.2.2.2.2.2.2.1.1 (hU1sub a hya)
      (hDown (a, atlasCoord O1'.phiY (g.fInv (b, y)) a) (b, y)
        ((hBi _ _).mpr ⟨(b, y), h3b_same_refl hAt3' ((hV2o b).2 hy), hy, h3b_in_same_coord ha⟩))
    ⟨hya, b, hblt, hE.1, by rw [h3b_same_coord hE]; exact hbm.1⟩
  have hGarr : IsCalibratedAffinePhysicalArrow
      (opToCalibratedAffine O1') (opToCalibratedAffine O3') rho3 E3 phi3 psi3 g s := by
    refine ⟨h3Arr.1, h3Arr.2.1, h3Arr.2.2.1, h3Arr.2.2.2.1,
      ⟨hV1o, fun p ⟨a1, b1, z1, hp⟩ => by
        subst hp; rcases (hRef1.2.2.2.2.1.self_of_nhds a1 b1 z1).1 with ⟨a0, ha0, _⟩
        exact ⟨(a0, _), h3b_in_same_coord ha0, hSrc0 a1 b1 z1 a0 ha0⟩⟩,
      ⟨hV2o, fun q ⟨a1, b1, z1, hq⟩ => by
        subst hq; rcases (hRef3Near.self_of_nhds.1 a1 b1 z1).1 with ⟨b0, hb0, _⟩
        exact ⟨(b0, _), h3b_in_same_coord hb0, hTgt0 a1 b1 z1 b0 hb0⟩⟩,
      hfMap, hInvMap, fun p q => (hBi p q).mp, fun p q => (hBi p q).mpr,
      fun a b =>
        ⟨(h3Arr.2.2.2.2.2.2.2.2.2.2.1 (p1 a) (p3 b)).1.mono fun y ⟨hy, hb⟩ =>
          ⟨hU1sub a hy.1, (h3b_same_trans hAt3 (hfSame (a, y) hy).2.2
            (hLift3 _ (b, _) (h3b_in_same_coord hb))).1⟩,
         (h3Arr.2.2.2.2.2.2.2.2.2.2.1 (p1 a) (p3 b)).2.mono fun y ⟨hy, hb⟩ =>
          ⟨hU1sub a hy.1, (h3b_same_trans hAt3 (hfSame (a, y) hy).2.2
            (hLift3 _ (b, _) (h3b_in_same_coord hb))).1⟩⟩,
      fun a y b hy hb => ?_, fun a1 a2 b1 b2 y1 y2 hy1 hy2 hS hb1 hb2 => ?_, hSky⟩
    · have hS3 := h3b_same_trans hAt3 (hfSame (a, y) hy).2.2 (hLift3 _ (b, _) (h3b_in_same_coord hb))
      have hPb := h3Arr.2.2.2.2.2.2.2.2.2.2.2.1 (p1 a) y (p3 b) (hU1sub a hy.1) hS3.1
      have hEvEq : (fun y' => atlasCoord O3'.phiY (g.f (a, y')) b) =ᶠ[𝓝 y]
          (fun y' => atlasCoord O3.phiY (h3.f (p1 a, y')) (p3 b)) := by
        filter_upwards [(h3b_open_atlasIn hAt3' (fun a' => (hV1o a').1) hfMap a b).1.mem_nhds
          ⟨hy, hb⟩] with y' ⟨hy', hb'⟩
        exact (h3b_same_trans hAt3 (hfSame (a, y') hy').2.2
          (hLift3 _ (b, _) (h3b_in_same_coord hb'))).2.symm
      exact ⟨hPb.1, fun w => by
        dsimp only [opToCalibratedAffine, g]
        rw [hEvEq.fderiv_eq, hRef3.2.2.2.2.2.2.2.1 b _ (h3b_in_mem hAt3' hb).2,
          hRef1.2.2.2.2.2.2.2.1 a y hy.1,
          show atlasCoord O3'.phiY (f (a, y)) b = atlasCoord O3.phiY (h3.f (p1 a, y)) (p3 b)
            from hS3.2.symm]
        exact hPb.2 w⟩
    · have hS31 := h3b_same_trans hAt3 (hfSame (a1, y1) hy1).2.2
        (hLift3 _ (b1, _) (h3b_in_same_coord hb1))
      have hS32 := h3b_same_trans hAt3 (hfSame (a2, y2) hy2).2.2
        (hLift3 _ (b2, _) (h3b_in_same_coord hb2))
      have hC1s := (hRef1.2.2.2.2.2.2.1 a1 a2 y1 hS.1).2
      have hC3s := (hRef3.2.2.2.2.2.2.1 b1 b2 _
        (h3b_same_trans hAt3' (h3b_same_symm hAt3' (h3b_in_same_coord hb1))
          (h3b_same_trans hAt3' (hfMap.1 _ _ hy1 hy2 hS) (h3b_in_same_coord hb2))).1).2
      dsimp only [opToCalibratedAffine, g]
      rw [hC1s.1, hC1s.2, hC3s.1, hC3s.2,
        show atlasCoord O3'.phiY (f (a1, y1)) b1 = atlasCoord O3.phiY (h3.f (p1 a1, y1)) (p3 b1)
          from hS31.2.symm]
      exact h3Arr.2.2.2.2.2.2.2.2.2.2.2.2.1 (p1 a1) (p1 a2) (p3 b1) (p3 b2) y1 y2
        (hU1sub a1 hy1.1) (hU1sub a2 hy2.1) (hLift1 _ _ hS) hS31.1 hS32.1
  have hGerm : CalibratedAffineComparisonGermEq
      (opToCalibratedAffine O1') (opToCalibratedAffine O3')
      g (h4CompAffHom (opToCalibratedAffine O3)
          (h4CompAffHom (opToCalibratedAffine O1) h_from1 h3) h_to3) := by
    have hUfrom : ∀ a y i, y ∈ h_from1.Vsrc a → AtlasInChart O1.OY (h_from1.f (a, y)) i →
        h_from1.unit a i y ≠ 0 := fun a y i hy hi => (hFrom1C.2.2.2.2.2.2.2.2.2.2.1 a y i hy hi).1
    have hU3 : ∀ i y k, y ∈ h3.Vsrc i → AtlasInChart O3.OY (h3.f (i, y)) k →
        h3.unit i k y ≠ 0 := fun i y k hy hk => (h3Arr.2.2.2.2.2.2.2.2.2.2.2.1 i y k hy hk).1
    have hUto3 : ∀ k w b, w ∈ h_to3.Vsrc k → AtlasInChart O3'.OY (h_to3.f (k, w)) b →
        h_to3.unit k b w ≠ 0 := fun k w b hw hb => (hTo3C.2.2.2.2.2.2.2.2.2.2.1 k w b hw hb).1
    have hCoc1 := h3b_compAff_cocycle hC1 hFrom1C.2.2.2.2.2.1.1 hFrom1C.2.2.2.2.2.2.2.2.2.2.2.1
      h3Arr.2.2.2.2.2.2.2.2.2.2.2.2.1 hUfrom hU3
    refine h3b_germEq_of_eval hC1' hC3'
      (Filter.EventuallyEq.of_eq (funext fun _ => by
        simp only [g, h4CompAffHom, hFrom1B, hTo3B, id_eq]))
      hGarr.2.2.2.2.1 hfMap.1
      (h3b_compAff_respects hC3 (h3b_compAff_respects hC1 hFrom1C.2.2.2.2.2.1.1 h3Arr.2.2.2.2.2.2.1.1)
        hTo3C.2.2.2.2.2.1.1)
      hGarr.2.2.2.2.2.2.2.2.2.2.2.2.1
      (h3b_compAff_cocycle hC3 (h3b_compAff_respects hC1 hFrom1C.2.2.2.2.2.1.1 h3Arr.2.2.2.2.2.2.1.1)
        hCoc1 hTo3C.2.2.2.2.2.2.2.2.2.2.2.1 (h3b_compAff_unit_ne hUfrom hU3) hUto3)
      (h3b_compAff_unit_ne (h3b_compAff_unit_ne hUfrom hU3) hUto3) fun a y hy => ?_
    have hyU : y ∈ O1'.UY a := (hV1o a).2 hy
    have hyO1 : y ∈ O1.UY (p1 a) := (hRef1.1 a).2.1 hyU
    have hSF : AtlasSame O1.OY O1.phiY (h_from1.f (a, y)) (p1 a, y) := by
      rw [hFrom1f]; exact h3b_same_refl hAt1 hyO1
    have hF := hfSame (a, y) hy; set b0 := (f (a, y)).1; set w0 := (f (a, y)).2
    have hw0O3 : w0 ∈ O3.UY (p3 b0) := (hRef3.1 b0).2.1 hF.2.1
    have hw0To3 : w0 ∈ h_to3.Vsrc (p3 b0) := by
      rw [hTo3V]; exact ⟨hw0O3, b0, by rw [(hAt3.2.2.1 _).1]; exact hw0O3,
        by rw [(hAt3.2.2.1 _).2 w0 hw0O3]; exact hF.2.1⟩
    have hSFeq : atlasCoord (opToCalibratedAffine O1).phi (h_from1.f (a, y)) (p1 a) = y := hSF.2
    have hM1e := h3b_compAff_eval hC1' hC1 hC3 h3Arr.2.2.2.2.2.2.1.1
      hFrom1C.2.2.2.2.2.2.2.2.2.2.2.1 h3Arr.2.2.2.2.2.2.2.2.2.2.2.2.1 hU3
      (by rw [hFrom1V]; exact hy.1) hyU hSF.1
      (by rw [hSFeq]; exact hU1sub a hy.1) (by rw [hSFeq]; exact hF.2.2.1)
    have hM1k := h3b_same_trans hAt3 hM1e.2.1 (by rw [hSFeq]; exact hF.2.2)
    have hM1keq : atlasCoord (opToCalibratedAffine O3).phi
        ((h4CompAffHom (opToCalibratedAffine O1) h_from1 h3).f (a, y)) (p3 b0) = w0 := hM1k.2
    have hFto3 := h3b_mapsTo_eval hAt3' hTo3C.2.2.2.2.2.1.1 hw0To3
      (hTo3C.2.2.2.2.2.2.2.2.1 _ _ ⟨(b0, w0), h3b_same_refl hAt3' hF.2.1,
        by rw [hTo3Tgt]; exact hF.2.1,
        by dsimp only [opToCalibratedAffine]; rw [hTo3Inv]; exact h3b_same_refl hAt3 hw0O3⟩)
    have hM2e := h3b_compAff_eval hC1' hC3 hC3' hTo3C.2.2.2.2.2.1.1 hCoc1
      hTo3C.2.2.2.2.2.2.2.2.2.2.2.1 hUto3 hM1e.1 hyU hM1k.1
      (by rw [hM1keq]; exact hw0To3) (by rw [hM1keq]; exact hFto3.1)
    refine ⟨hy, hM2e.1,
      h3b_same_symm hAt3' (h3b_same_trans hAt3' hM2e.2.1 (by rw [hM1keq]; exact hFto3)),
      fun b hb => ?_⟩
    have hM2b := h3b_compAff_eval hC1' hC3 hC3' hTo3C.2.2.2.2.2.1.1 hCoc1
      hTo3C.2.2.2.2.2.2.2.2.2.2.2.1 hUto3 hM1e.1 hyU hM1k.1
      (by rw [hM1keq]; exact hw0To3)
      (by rw [hM1keq]; exact (h3b_same_trans hAt3' hFto3 (h3b_in_same_coord hb)).1)
    have h3c := h3Arr.2.2.2.2.2.2.2.2.2.2.2.2.1 (p1 a) (p1 a) (p3 b0) (p3 b) y y
      (hU1sub a hy.1) (hU1sub a hy.1) (h3b_same_refl hAt1 hyO1) hF.2.2.1
      (h3b_same_trans hAt3 hF.2.2 (hLift3 _ _ (h3b_in_same_coord hb))).1
    have h1a0 : O1.u1Shift (p1 a) (p1 a) y = 0 := hC1.2.2.2.1.2.1 (p1 a) y hyO1
    dsimp only [opToCalibratedAffine] at h3c
    rw [show atlasCoord O3.phiY (h3.f (p1 a, y)) (p3 b0) = w0 from hF.2.2.2,
      (h3b_lb hO1).2.1 (p1 a) y hyO1, mul_one, h1a0, mul_zero, zero_add] at h3c
    rw [hM2b.2.2.1, hM2b.2.2.2, hM1keq, hM1e.2.2.1, hM1e.2.2.2, hSFeq,
      (hFrom1US a (p1 a) y).1, (hFrom1US a (p1 a) y).2,
      (hTo3US (p3 b0) b w0).1, (hTo3US (p3 b0) b w0).2, (h3b_lb hO1).2.1 (p1 a) y hyO1, h1a0]
    exact ⟨by rw [mul_one, ← h3c.1], by rw [mul_zero, zero_add, ← h3c.2]⟩
  exact ⟨g, rfl, fun a => (hV1o a).2, fun b => (hV2o b).2, fun b hn => hVtgt_neg hn,
    fun _ _ _ => rfl, fun p hp => (hfSame p hp).2.2, hDown, hInvVsrc, hGarr, hSrc0, hTgt0, hGerm⟩

/-- Proof of S2 Helper H3b (`T_h_4c2c_moving_comp_two_part_arrow_v1`). -/
theorem S_h_4c2c_moving_comp_two_part_arrow_v1_v1 :
    T_h_4c2c_moving_comp_two_part_arrow_v1 :=
  ⟨fun hO hUsub Q => h3b_clause1_upgrade hO hUsub Q,
   fun hO1 hO3 hO1' hO3' hRef1 hRef3 hRef3Near h1U h3U h1OY h3OY h1Phi h3Phi
       hFrom1B hFrom1V hFrom1f hFrom1US hFrom1C hTo3B hTo3V hTo3Tgt hTo3Inv hTo3US hTo3C
       hU1sub hU3tgtSub hZeroDisj hWTgt hSkySurj h3Arr =>
     h3b_clause2_pullback_arrow hO1 hO3 hO1' hO3' hRef1 hRef3 hRef3Near h1U h3U h1OY h3OY
       h1Phi h3Phi hFrom1B hFrom1V hFrom1f hFrom1US hFrom1C hTo3B hTo3V hTo3Tgt hTo3Inv
       hTo3US hTo3C hU1sub hU3tgtSub hZeroDisj hWTgt hSkySurj h3Arr⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
