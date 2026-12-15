module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_comp_two_part_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_chosen_moving_sky_clock_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_exact_fixed_sky_closed_star_cover_v1
import Mathlib.Tactic.FinCases

/-!
# Proof of S2 Helper H3a (`T_h_4c2c_moving_comp_two_part_cover_v1`)

Constructs:
1. The moving zero-sky saturation neighborhood `W_sat ∈ 𝓝 y3` via a finite polydisc cover of
   `O3.Q 0` and compactness + Hausdorff avoidance of `Metric.closedBall y0 r \ Vtgt k` on `O3.Q x3`.
2. The finite source refinement `Q1` on `O1` and two-part `U₃_tgt ⊔ U₃_zero` target refinement
   `Q3` on `O3` (pulling back a fixed-sky closed-star cover from `O2_pb` at `0` onto
   `Fin n2 × ι₃`, and pairing it with `U₃_zero` on `ι₃` disjoint from `O3.Q x3`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix Classical

private lemma h3a_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h3a_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloAtlas 5 O.UY O.OY O.phiY :=
  (h3a_cal hO).1.1

private lemma h3a_mod {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleV2 O :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h3a_mod0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleAtV2 O 0 :=
  let ⟨_, hWn, _, hM, _⟩ := h3a_mod hO; hM 0 (mem_of_mem_nhds hWn)

private lemma h3a_ph {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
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

private lemma h3a_isOpen_iff {α : Type*} [TopologicalSpace α] {S T : Set α}
    (hT : IsOpen T) (h : ∀ x, x ∈ S ↔ x ∈ T) : IsOpen S :=
  (Set.ext h).symm ▸ hT

private lemma h3a_in_same_coord {ι : Type} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    {p : ι × P9Pt} {j : ι} (h : AtlasInChart O p j) : AtlasSame O phi p (j, atlasCoord phi p j) :=
  ⟨h, rfl⟩

private lemma h3a_in_mem {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi) {p : ι × P9Pt} {j : ι}
    (h : AtlasInChart O p j) : p.2 ∈ U p.1 ∧ atlasCoord phi p j ∈ U j :=
  ⟨(hAt.2.1 p.1 j).2 h, (hAt.2.1 j p.1).2 (hAt.2.2.2.2.1 p.1 j h)⟩

private lemma h3a_same_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi) {p : ι × P9Pt}
    (hp : p.2 ∈ U p.1) : AtlasSame O phi p p :=
  ⟨by rw [(hAt.2.2.1 p.1).1]; exact hp, (hAt.2.2.1 p.1).2 p.2 hp⟩

private lemma h3a_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi) {p q : ι × P9Pt}
    (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
   by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h3a_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi) {p q r : ι × P9Pt}
    (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) : AtlasSame O phi p r :=
  let h3 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩

private lemma h3a_mapsTo_congr {ι κ : Type} {U1 : ι → Set P9Pt} {O1 : ι → ι → Set P9Pt}
    {phi1 : ι → ι → P9Pt → P9Pt} {U2 : κ → Set P9Pt} {O2 : κ → κ → Set P9Pt}
    {phi2 : κ → κ → P9Pt → P9Pt} (hAt1 : IsHoloAtlas 5 U1 O1 phi1)
    (hAt2 : IsHoloAtlas 5 U2 O2 phi2) {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    {p p' : ι × P9Pt} {q q' : κ × P9Pt} (hp : AtlasSame O1 phi1 p p')
    (hq : AtlasSame O2 phi2 q q') (h : AtlasMapsTo O1 phi1 O2 phi2 V f p q) :
    AtlasMapsTo O1 phi1 O2 phi2 V f p' q' :=
  let ⟨p0, hpp0, hp0V, hfp0q⟩ := h
  ⟨p0, h3a_same_trans hAt1 (h3a_same_symm hAt1 hp) hpp0, hp0V, h3a_same_trans hAt2 hfp0q hq⟩

private lemma h3a_mapsTo_eval {ι κ : Type} {O1 : ι → ι → Set P9Pt} {phi1 : ι → ι → P9Pt → P9Pt}
    {U2 : κ → Set P9Pt} {O2 : κ → κ → Set P9Pt} {phi2 : κ → κ → P9Pt → P9Pt}
    (hAt2 : IsHoloAtlas 5 U2 O2 phi2) {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hResp : ∀ p q : ι × P9Pt, p.2 ∈ V p.1 → q.2 ∈ V q.1 →
      AtlasSame O1 phi1 p q → AtlasSame O2 phi2 (f p) (f q))
    {p : ι × P9Pt} {q : κ × P9Pt} (hpV : p.2 ∈ V p.1)
    (h : AtlasMapsTo O1 phi1 O2 phi2 V f p q) : AtlasSame O2 phi2 (f p) q :=
  let ⟨p0, hpp0, hp0V, hfp0q⟩ := h
  h3a_same_trans hAt2 (hResp p p0 hpV hp0V hpp0) hfp0q

private lemma h3a_open_atlasIn {ι κ : Type} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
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
      (h3a_same_trans hAt' (h3a_same_symm hAt' (h3a_in_same_coord hEvIn.self_of_nhds))
        (h3a_in_same_coord hyJ)).1
    rcases mem_nhds_iff.mp hEvIn with ⟨W0, hW0sub, hW0o, hyW0⟩
    rcases mem_nhds_iff.mp (Filter.inter_mem ((hW0o.inter (hVo i)).mem_nhds ⟨hyW0, hyV⟩)
        (hDiff.continuousAt.preimage_mem_nhds ((hAt'.2.1 k j).1.mem_nhds hjk))) with
      ⟨W, hWsub, hWo, hyW⟩
    refine ⟨W, hWo, hyW, fun z hz => ⟨(hWsub hz).1.2, (h3a_same_trans hAt'
      (h3a_in_same_coord (hW0sub (hWsub hz).1.1)) (h3a_in_same_coord (hWsub hz).2)).1⟩, ?_⟩
    have hContK : ContinuousOn (fun z => atlasCoord phi' (f (i, z)) k) W := fun z hz => by
      rcases hMap.2 (i, z) (hWsub hz).1.2 with ⟨k', hEv', hDiff'⟩
      have hkk : atlasCoord phi' (f (i, z)) k' ∈ O' k' k :=
        (h3a_same_trans hAt' (h3a_same_symm hAt' (h3a_in_same_coord hEv'.self_of_nhds))
          (h3a_in_same_coord (hW0sub (hWsub hz).1.1))).1
      have hC1 : ContinuousAt (phi' k' k) (atlasCoord phi' (f (i, z)) k') :=
        (hAt'.2.2.2.1 k' k).continuousOn.continuousAt ((hAt'.2.1 k' k).1.mem_nhds hkk)
      have hC2 : ContinuousAt (fun y' => phi' k' k (atlasCoord phi' (f (i, y')) k')) z :=
        ContinuousAt.comp (f := fun y' => atlasCoord phi' (f (i, y')) k')
          (g := phi' k' k) hC1 hDiff'.continuousAt
      refine (hC2.congr ?_).continuousWithinAt
      filter_upwards [hEv',
        hDiff'.continuousAt.preimage_mem_nhds ((hAt'.2.1 k' k).1.mem_nhds hkk)] with w hw' hwO
      exact (h3a_same_trans hAt' (h3a_in_same_coord hw') (h3a_in_same_coord hwO)).2.symm
    exact ((hAt'.2.2.2.1 k j).continuousOn.comp hContK fun z hz => (hWsub hz).2).congr fun z hz =>
      (h3a_same_trans hAt' (h3a_in_same_coord (hW0sub (hWsub hz).1.1))
        (h3a_in_same_coord (hWsub hz).2)).2
  exact ⟨isOpen_iff_mem_nhds.mpr fun y hy =>
    let ⟨W, hWo, hyW, hS, _⟩ := hAux y hy; Filter.mem_of_superset (hWo.mem_nhds hyW) hS,
    fun y hy => let ⟨W, hWo, hyW, _, hC⟩ := hAux y hy
      (hC.continuousAt (hWo.mem_nhds hyW)).continuousWithinAt⟩

private lemma h3a_c2p_cont : Continuous (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
  · fin_cases i
    · change Continuous fun p : P9Pt × ℂ => p.1 0; exact (continuous_apply 0).comp continuous_fst
    · change Continuous fun p : P9Pt × ℂ => p.1 1; exact (continuous_apply 1).comp continuous_fst
    · change Continuous fun p : P9Pt × ℂ => p.1 4; exact (continuous_apply 4).comp continuous_fst
  · fin_cases i
    · change Continuous fun p : P9Pt × ℂ => p.2; exact continuous_snd
    · change Continuous fun p : P9Pt × ℂ => p.2 * p.1 2
      exact continuous_snd.mul ((continuous_apply 2).comp continuous_fst)
    · change Continuous fun p : P9Pt × ℂ => p.2 * p.1 3
      exact continuous_snd.mul ((continuous_apply 3).comp continuous_fst)

private lemma h3a_p1tr (u1 u2 u3 : Bool) (x1 x2 x3 : ℂ)
    (h1 : P1Same u1 x1 u2 x2) (h2 : P1Same u2 x2 u3 x3) : P1Same u1 x1 u3 x3 :=
  h1.elim (fun ⟨rfl, rfl⟩ => h2) fun ⟨hn1, hx1, h1e⟩ =>
    h2.elim (fun ⟨rfl, rfl⟩ => Or.inr ⟨hn1, hx1, h1e⟩) fun ⟨hn2, _, h2e⟩ =>
      Or.inl ⟨by cases u1 <;> cases u2 <;> cases u3 <;> simp_all, by rw [h2e, h1e, inv_inv]⟩

private lemma h3a_p1p1Same_coord {σ τ : P1P1Chart} {q : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) :=
  ⟨if he : σ.1 = τ.1 then Or.inl ⟨he, by simp only [p1p1Coord, p1FactorCoord, eq_true he, ite_true]⟩
   else Or.inr ⟨he, h1 he, by simp only [p1p1Coord, p1FactorCoord, eq_false he, ite_false]⟩,
   if he : σ.2 = τ.2 then Or.inl ⟨he, by simp only [p1p1Coord, p1FactorCoord, eq_true he, ite_true]⟩
   else Or.inr ⟨he, h2 he, by simp only [p1p1Coord, p1FactorCoord, eq_false he, ite_false]⟩⟩

private lemma h3a_p1p1Same_eq_coord {a b s t : Bool} {z w : ℂ × ℂ} (h : P1P1Same a b z s t w) :
    (a ≠ s → z.1 ≠ 0) ∧ (b ≠ t → z.2 ≠ 0) ∧ w = p1p1Coord (a, b) (s, t) z :=
  ⟨fun hne => h.1.elim (fun h1 => (hne h1.1).elim) fun h1 => h1.2.1,
   fun hne => h.2.elim (fun h2 => (hne h2.1).elim) fun h2 => h2.2.1,
   Prod.ext
     (h.1.elim (fun ⟨he, hw⟩ => by simp only [p1p1Coord, p1FactorCoord, eq_true he, ite_true, hw])
       fun ⟨hn, _, hw⟩ => by simp only [p1p1Coord, p1FactorCoord, eq_false hn, ite_false, hw])
     (h.2.elim (fun ⟨he, hw⟩ => by simp only [p1p1Coord, p1FactorCoord, eq_true he, ite_true, hw])
       fun ⟨hn, _, hw⟩ => by simp only [p1p1Coord, p1FactorCoord, eq_false hn, ite_false, hw])⟩

private lemma h3a_p1_unit (u : Bool) (ζ : ℂ) :
    ∃ (u' : Bool) (ξ : ℂ), ‖ξ‖ ≤ 1 ∧ P1Same u ζ u' ξ :=
  if h : ‖ζ‖ ≤ 1 then ⟨u, ζ, h, Or.inl ⟨rfl, rfl⟩⟩
  else ⟨!u, ζ⁻¹, by rw [norm_inv, inv_le_one_iff₀]; exact Or.inr (le_of_not_ge h),
    Or.inr ⟨by cases u <;> decide, fun h0 => h (by simp [h0]), rfl⟩⟩

private lemma h3a_p1p1_contAt (σ τ : P1P1Chart) (z : ℂ × ℂ)
    (h1 : σ.1 ≠ τ.1 → z.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → z.2 ≠ 0) :
    ContinuousAt (p1p1Coord σ τ) z := by
  have hc1 : ContinuousAt (fun w : ℂ × ℂ => p1FactorCoord σ.1 τ.1 w.1) z := by
    by_cases he : σ.1 = τ.1
    · simpa only [p1FactorCoord, eq_true he, ite_true] using continuousAt_fst
    · have h : ContinuousAt (fun w : ℂ × ℂ => w.1⁻¹) z := ContinuousAt.inv₀ continuousAt_fst (h1 he)
      simpa only [p1FactorCoord, eq_false he, ite_false] using h
  have hc2 : ContinuousAt (fun w : ℂ × ℂ => p1FactorCoord σ.2 τ.2 w.2) z := by
    by_cases he : σ.2 = τ.2
    · simpa only [p1FactorCoord, eq_true he, ite_true] using continuousAt_snd
    · have h : ContinuousAt (fun w : ℂ × ℂ => w.2⁻¹) z := ContinuousAt.inv₀ continuousAt_snd (h2 he)
      simpa only [p1FactorCoord, eq_false he, ite_false] using h
  exact hc1.prodMk hc2

private lemma h3a_chosen_OY {Lam : ℂ} {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} {ref : α → ι} {U : α → Set P9Pt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (Q : H4C2cChosenRefinement Lam O ref U) (a b : α) :
    Q.object.OY a b = {y ∈ O.OY (ref a) (ref b) | y ∈ U a ∧ O.phiY (ref a) (ref b) y ∈ U b} := by
  have hAt := h3a_at hO; have hAtR := h3a_at Q.independent
  ext y; constructor
  · intro hy
    refine ⟨(Q.finite.2.1 a b).1 hy, by
      have h := (hAtR.2.1 a b).2 hy; rwa [Q.chart] at h, ?_⟩
    have h := (hAtR.2.1 b a).2 (hAtR.2.2.2.2.1 a b hy)
    rw [Q.phi a b, Q.chart] at h; exact h
  · rintro ⟨hyO, hyU, hphiU⟩
    set w := O.phiY (ref a) (ref b) y
    have hyO_U : y ∈ O.UY (ref a) := (hAt.2.1 (ref a) (ref b)).2 hyO
    have hwO_U : w ∈ O.UY (ref b) := (hAt.2.1 (ref b) (ref a)).2 (hAt.2.2.2.2.1 (ref a) (ref b) hyO)
    have hyR : y ∈ Q.object.UY a := by rw [Q.chart]; exact hyU
    have hwR : w ∈ Q.object.UY b := by rw [Q.chart]; exact hphiU
    have hyTo : y ∈ Q.toHom.Vsrc (ref a) := by
      rw [Q.toSrc]; exact ⟨hyO_U, a, by rw [(hAt.2.2.1 _).1]; exact hyO_U,
        by rw [(hAt.2.2.1 _).2 y hyO_U]; exact hyU⟩
    have hwTo : w ∈ Q.toHom.Vsrc (ref b) := by
      rw [Q.toSrc]; exact ⟨hwO_U, b, by rw [(hAt.2.2.1 _).1]; exact hwO_U,
        by rw [(hAt.2.2.1 _).2 w hwO_U]; exact hphiU⟩
    have hFa := h3a_mapsTo_eval hAtR Q.forward.2.2.2.2.2.1.1 hyTo
      (Q.forward.2.2.2.2.2.2.2.2.1 (ref a, y) (a, y)
        ⟨(a, y), h3a_same_refl hAtR hyR, by show y ∈ Q.toHom.Vtgt a; rw [Q.toTgt]; exact hyU,
          by dsimp only [opToCalibratedAffine]; rw [Q.toInv]; exact h3a_same_refl hAt hyO_U⟩)
    have hFb := h3a_mapsTo_eval hAtR Q.forward.2.2.2.2.2.1.1 hwTo
      (Q.forward.2.2.2.2.2.2.2.2.1 (ref b, w) (b, w)
        ⟨(b, w), h3a_same_refl hAtR hwR, by show w ∈ Q.toHom.Vtgt b; rw [Q.toTgt]; exact hphiU,
          by dsimp only [opToCalibratedAffine]; rw [Q.toInv]; exact h3a_same_refl hAt hwO_U⟩)
    have hFab := Q.forward.2.2.2.2.2.1.1 (ref a, y) (ref b, w) hyTo hwTo ⟨hyO, rfl⟩
    exact (h3a_same_trans hAtR (h3a_same_symm hAtR hFa) (h3a_same_trans hAtR hFab hFb)).1

private lemma h3a_sky_patch_parent {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (j : ι) :
    ∃ V : Set P9Pt, IsOpen V ∧ V ⊆ O.UY j ∧ ∀ (s t : Bool) (z : ℂ × ℂ),
      AtlasInChart O.OY (O.Q 0 s t z) j →
      (atlasCoord O.phiY (O.Q 0 s t z) j ∈ V ↔
        (s ≠ (O.modPatch j).1 → z.1 ≠ 0) ∧ (t ≠ (O.modPatch j).2 → z.2 ≠ 0)) := by
  set τ := O.modPatch j; have hC := h3a_cal hO; have hAt := h3a_at hO
  have hSky := hC.1.2.2.2.self_of_nhds; rcases hC.1.2.2.1 with ⟨Wh, hWhn, hQh⟩
  let ok : Bool → Bool → ℂ × ℂ → Prop := fun s t z => (s ≠ τ.1 → z.1 ≠ 0) ∧ (t ≠ τ.2 → z.2 ≠ 0)
  have hOk_same : ∀ {a b s t : Bool} {z w : ℂ × ℂ}, P1P1Same a b z s t w → ok s t w → ok a b z :=
    fun {a b s t z w} hs hw =>
      let hc := h3a_p1p1Same_coord (σ := (s, t)) (τ := τ) (q := w) hw.1 hw.2
      let hr := h3a_p1p1Same_eq_coord ⟨h3a_p1tr a s τ.1 z.1 w.1 _ hs.1 hc.1,
        h3a_p1tr b t τ.2 z.2 w.2 _ hs.2 hc.2⟩
      ⟨hr.1, hr.2.1⟩
  let V : Set P9Pt :=
    {y ∈ O.UY j | ∀ s t z, AtlasSame O.OY O.phiY (O.Q 0 s t z) (j, y) → ok s t z}
  have hVo : IsOpen V := isOpen_iff_mem_nhds.mpr fun y hy => by
    let K : Bool → Bool → Set (ℂ × ℂ) :=
      fun a b => (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1) ∩ {w | ok a b w}ᶜ
    have hKo : ∀ a b, IsOpen {w : ℂ × ℂ | ok a b w} := fun a b =>
      IsOpen.inter
        (by by_cases h : a = τ.1
            · exact h3a_isOpen_iff isOpen_univ fun _ => ⟨fun _ => trivial, fun _ hn => (hn h).elim⟩
            · exact h3a_isOpen_iff (isClosed_singleton.preimage continuous_fst).isOpen_compl
                fun _ => ⟨fun f h0 => f h h0, fun f _ => f⟩)
        (by by_cases h : b = τ.2
            · exact h3a_isOpen_iff isOpen_univ fun _ => ⟨fun _ => trivial, fun _ hn => (hn h).elim⟩
            · exact h3a_isOpen_iff (isClosed_singleton.preimage continuous_snd).isOpen_compl
                fun _ => ⟨fun f h0 => f h h0, fun f _ => f⟩)
    have hAvoid : ∀ a b, ∀ᶠ y' in 𝓝 y, ∀ w ∈ K a b,
        ¬ AtlasSame O.OY O.phiY (O.Q 0 a b w) (j, y') := fun a b => by
      by_contra hNot; rw [Metric.eventually_nhds_iff] at hNot; push Not at hNot
      choose ym hym wm hwm hSm using fun m : ℕ =>
        hNot (1 / ((m : ℝ) + 1)) (one_div_pos.mpr (Nat.cast_add_one_pos m))
      rcases (((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1)).inter_right
        (hKo a b).isClosed_compl).tendsto_subseq hwm with ⟨w0, hw0, φ, hφm, hφt⟩
      rcases hQh a b (0, w0) ⟨mem_of_mem_nhds hWhn, trivial⟩ with ⟨k, hEv, hDf⟩
      have hEvY : Tendsto (fun m => ym (φ m)) atTop (𝓝 y) :=
        Metric.tendsto_atTop.mpr fun ε hε =>
          let ⟨N, hN⟩ := exists_nat_one_div_lt hε
          ⟨N, fun m hm => (hym (φ m)).trans_le (le_trans
            (one_div_le_one_div_of_le (Nat.cast_add_one_pos N)
              (by have hle : N + 1 ≤ φ m + 1 := Nat.add_le_add_right (hm.trans (hφm.id_le m)) 1
                  exact_mod_cast hle)) hN.le)⟩
      rcases Filter.eventually_atTop.mp ((tendsto_const_nhds.prodMk_nhds hφt).eventually hEv) with
        ⟨N, hN⟩
      let s : ℕ → P9Pt := fun m => atlasCoord O.phiY (O.Q 0 a b (wm (φ (m + N)))) k
      have hS1 : ∀ m, AtlasSame O.OY O.phiY (k, s m) (j, ym (φ (m + N))) := fun m =>
        h3a_same_trans hAt (h3a_same_symm hAt (h3a_in_same_coord (hN (m + N) (Nat.le_add_left _ _))))
          (hSm (φ (m + N)))
      have hEvY' : Tendsto (fun m => ym (φ (m + N))) atTop (𝓝 y) :=
        hEvY.comp (tendsto_add_atTop_nat N)
      have hSame0 := hAt.2.2.2.2.2.2.2 k j _ (h3a_in_mem hAt hEv.self_of_nhds).2 y hy.1
        ⟨s, fun m => (hS1 m).1,
          hDf.continuousAt.tendsto.comp
            (tendsto_const_nhds.prodMk_nhds (hφt.comp (tendsto_add_atTop_nat N))),
          by simpa only [fun m => (hS1 m).2] using hEvY'⟩
      exact hw0.2 (hy.2 a b w0 (h3a_same_trans hAt (h3a_in_same_coord hEv.self_of_nhds) hSame0))
    filter_upwards [(hAt.1 j).mem_nhds hy.1, hAvoid false false, hAvoid false true,
      hAvoid true false, hAvoid true true] with y' hyU h00 h01 h10 h11
    refine ⟨hyU, fun s t z hz => ?_⟩
    rcases h3a_p1_unit s z.1 with ⟨a, w1, hw1, hs1⟩
    rcases h3a_p1_unit t z.2 with ⟨b, w2, hw2, hs2⟩
    apply hOk_same (s := a) (t := b) (w := (w1, w2)) ⟨hs1, hs2⟩; by_contra hbad
    have hwK : (w1, w2) ∈ K a b :=
      ⟨⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hw1,
        by rw [Metric.mem_closedBall, dist_zero_right]; exact hw2⟩, hbad⟩
    have hE := h3a_same_trans hAt (h3a_same_symm hAt (hSky.1 s t z a b (w1, w2) ⟨hs1, hs2⟩)) hz
    match a, b with
    | false, false => exact h00 _ hwK hE
    | false, true => exact h01 _ hwK hE
    | true, false => exact h10 _ hwK hE
    | true, true => exact h11 _ hwK hE
  exact ⟨V, hVo, fun _ h => h.1, fun s t z hz => ⟨fun h => h.2 s t z (h3a_in_same_coord hz),
    fun hok => ⟨(h3a_in_mem hAt hz).2, fun a b w hw =>
      hOk_same (hSky.2.1.1 _ _ _ _ _ _
        (h3a_same_trans hAt hw (h3a_same_symm hAt (h3a_in_same_coord hz)))) hok⟩⟩⟩

private lemma h3a_compact_avoid_moving_sky {Lam : ℂ} {ι₃ : Type} {O3 : IndependentOperatorTuple ι₃}
    {y3 : MPt} {Vtgt : ι₃ → Set P9Pt}
    (hO3 : IsIndependentOperatorObjectV2 Lam O3) (hLocY3 : h4HasLocalSkyModuleDataV1 O3 y3)
    (hVsat : ∀ ab1 ab2 z k, AtlasInChart O3.OY (O3.Q y3 ab1 ab2 z) k →
      atlasCoord O3.phiY (O3.Q y3 ab1 ab2 z) k ∈ Vtgt k)
    (k : ι₃) (K : Set P9Pt) (hKc : IsCompact K) (hKsub : K ⊆ O3.UY k)
    (hKdisj : ∀ y ∈ K, y ∉ Vtgt k) :
    ∀ᶠ x3 in 𝓝 y3, ∀ (s' t' : Bool) (z' : ℂ × ℂ), ∀ y ∈ K,
      ¬ AtlasSame O3.OY O3.phiY (O3.Q x3 s' t' z') (k, y) := by
  have hAt3 := h3a_at hO3
  rcases hLocY3 with ⟨Wloc, hWlocN, hWlocO, hQhol, hLocAt⟩
  let D1 : Set (ℂ × ℂ) := Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1
  have hD1c : IsCompact D1 := (isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1)
  have hAvoid : ∀ a b : Bool, ∀ᶠ x3 in 𝓝 y3, ∀ w ∈ D1, ∀ y ∈ K,
      ¬ AtlasSame O3.OY O3.phiY (O3.Q x3 a b w) (k, y) := fun a b => by
    by_contra hNot; rw [Metric.eventually_nhds_iff] at hNot; push Not at hNot
    choose xm hxm wm hwm ym hym hSm using fun m : ℕ =>
      hNot (1 / ((m : ℝ) + 1)) (one_div_pos.mpr (Nat.cast_add_one_pos m))
    have hPair : ∀ m, (wm m, ym m) ∈ D1 ×ˢ K := fun m => ⟨hwm m, hym m⟩
    rcases (hD1c.prod hKc).tendsto_subseq hPair with ⟨⟨w0, y0⟩, ⟨hw0, hy0⟩, φ, hφm, hφt⟩
    have hφw : Tendsto (fun m => wm (φ m)) atTop (𝓝 w0) :=
      continuous_fst.continuousAt.tendsto.comp hφt
    have hφy : Tendsto (fun m => ym (φ m)) atTop (𝓝 y0) :=
      continuous_snd.continuousAt.tendsto.comp hφt
    have hφx : Tendsto (fun m => xm (φ m)) atTop (𝓝 y3) :=
      Metric.tendsto_atTop.mpr fun ε hε =>
        let ⟨N, hN⟩ := exists_nat_one_div_lt hε
        ⟨N, fun m hm => (hxm (φ m)).trans_le (le_trans
          (one_div_le_one_div_of_le (Nat.cast_add_one_pos N)
            (by have hle : N + 1 ≤ φ m + 1 := Nat.add_le_add_right (hm.trans (hφm.id_le m)) 1
                exact_mod_cast hle)) hN.le)⟩
    rcases hQhol a b (y3, w0) ⟨mem_of_mem_nhds hWlocN, trivial⟩ with ⟨j, hEv, hDf⟩
    rcases Filter.eventually_atTop.mp ((hφx.prodMk_nhds hφw).eventually hEv) with ⟨N, hN⟩
    let s : ℕ → P9Pt := fun m => atlasCoord O3.phiY (O3.Q (xm (φ (m + N))) a b (wm (φ (m + N)))) j
    have hS1 : ∀ m, AtlasSame O3.OY O3.phiY (j, s m) (k, ym (φ (m + N))) := fun m =>
      h3a_same_trans hAt3
        (h3a_same_symm hAt3 (h3a_in_same_coord (hN (m + N) (Nat.le_add_left _ _))))
        (hSm (φ (m + N)))
    have hφy' : Tendsto (fun m => ym (φ (m + N))) atTop (𝓝 y0) :=
      hφy.comp (tendsto_add_atTop_nat N)
    have hSame0 : AtlasSame O3.OY O3.phiY
        (j, atlasCoord O3.phiY (O3.Q y3 a b w0) j) (k, y0) :=
      hAt3.2.2.2.2.2.2.2 j k _ (h3a_in_mem hAt3 hEv.self_of_nhds).2 y0 (hKsub hy0)
        ⟨s, fun m => (hS1 m).1,
          hDf.continuousAt.tendsto.comp
            ((hφx.comp (tendsto_add_atTop_nat N)).prodMk_nhds (hφw.comp (tendsto_add_atTop_nat N))),
          by simpa only [fun m => (hS1 m).2] using hφy'⟩
    have hAtY3 := h3a_same_trans hAt3 (h3a_in_same_coord hEv.self_of_nhds) hSame0
    have hInV := hVsat a b w0 k hAtY3.1
    have hEqY : atlasCoord O3.phiY (O3.Q y3 a b w0) k = y0 := hAtY3.2
    rw [hEqY] at hInV
    exact hKdisj y0 hy0 hInV
  filter_upwards [hWlocO.mem_nhds (mem_of_mem_nhds hWlocN),
    hAvoid false false, hAvoid false true, hAvoid true false, hAvoid true true]
    with x3 hx3 h00 h01 h10 h11 s' t' z' y hy hS
  rcases h3a_p1_unit s' z'.1 with ⟨a, w1, hw1, hs1⟩
  rcases h3a_p1_unit t' z'.2 with ⟨b, w2, hw2, hs2⟩
  have hwD : (w1, w2) ∈ D1 :=
    ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hw1,
     by rw [Metric.mem_closedBall, dist_zero_right]; exact hw2⟩
  have hE := h3a_same_trans hAt3
    (h3a_same_symm hAt3 ((hLocAt x3 hx3).1.1 s' t' z' a b (w1, w2) ⟨hs1, hs2⟩)) hS
  match a, b with
  | false, false => exact h00 _ hwD y hy hE
  | false, true => exact h01 _ hwD y hy hE
  | true, false => exact h10 _ hwD y hy hE
  | true, true => exact h11 _ hwD y hy hE

private lemma h3a_clause1_W_sat {Lam : ℂ} {ι₃ : Type} {O3 : IndependentOperatorTuple ι₃} {y3 : MPt}
    {Vtgt : ι₃ → Set P9Pt}
    (hO3 : IsIndependentOperatorObjectV2 Lam O3) (hLocY3 : h4HasLocalSkyModuleDataV1 O3 y3)
    (hVopen : ∀ k, IsOpen (Vtgt k))
    (hVsat : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (k : ι₃),
      AtlasInChart O3.OY (O3.Q y3 ab1 ab2 z) k →
      atlasCoord O3.phiY (O3.Q y3 ab1 ab2 z) k ∈ Vtgt k) :
    ∃ W_sat ∈ 𝓝 y3, ∀ x3 ∈ W_sat, ∀ (s t : Bool) (z : ℂ × ℂ),
      ∃ k : ι₃,
        let τ := O3.modPatch k
        let p := O3.Q 0 τ.1 τ.2 (p1p1Coord (s, t) τ z)
        (s ≠ τ.1 → z.1 ≠ 0) ∧ (t ≠ τ.2 → z.2 ≠ 0) ∧
        AtlasInChart O3.OY p k ∧
        ((∃ s' t' z', AtlasSame O3.OY O3.phiY (O3.Q x3 s' t' z') p) →
          atlasCoord O3.phiY p k ∈ Vtgt k) := by
  have hC3 := h3a_cal hO3; have hAt3 := h3a_at hO3; have hMod3 := h3a_mod0 hO3
  rcases hC3.1.2.2.1 with ⟨W0, hW0n, hQ0hol⟩
  let D1 : Set (ℂ × ℂ) := Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1
  have hD1c : IsCompact D1 := (isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1)
  have hPatch : ∀ a b : Bool, ∃ W ∈ 𝓝 y3, ∀ x3 ∈ W, ∀ w ∈ D1, ∃ k : ι₃,
      let τ := O3.modPatch k
      let p := O3.Q 0 τ.1 τ.2 (p1p1Coord (a, b) τ w)
      (a ≠ τ.1 → w.1 ≠ 0) ∧ (b ≠ τ.2 → w.2 ≠ 0) ∧
      AtlasInChart O3.OY p k ∧
      ((∃ s' t' z', AtlasSame O3.OY O3.phiY (O3.Q x3 s' t' z') p) →
        atlasCoord O3.phiY p k ∈ Vtgt k) := fun a b => by
    have hLoc : ∀ w : ℂ × ℂ, ∃ (U : Set (ℂ × ℂ)) (W : Set MPt) (k : ι₃),
        IsOpen U ∧ w ∈ U ∧ W ∈ 𝓝 y3 ∧ ∀ x3 ∈ W, ∀ w' ∈ U,
          let τ := O3.modPatch k
          let p := O3.Q 0 τ.1 τ.2 (p1p1Coord (a, b) τ w')
          (a ≠ τ.1 → w'.1 ≠ 0) ∧ (b ≠ τ.2 → w'.2 ≠ 0) ∧
          AtlasInChart O3.OY p k ∧
          ((∃ s' t' z', AtlasSame O3.OY O3.phiY (O3.Q x3 s' t' z') p) →
            atlasCoord O3.phiY p k ∈ Vtgt k) := fun w => by
      rcases hMod3.2.2.2.1 a b w with ⟨k, hn1, hn2, hk⟩
      set τ := O3.modPatch k
      set y0 := atlasCoord O3.phiY (O3.Q 0 τ.1 τ.2 (p1p1Coord (a, b) τ w)) k
      have hy0U : y0 ∈ O3.UY k := (h3a_in_mem hAt3 hk).2
      rcases Metric.isOpen_iff.mp (hAt3.1 k) y0 hy0U with ⟨ε, hε, hBall⟩
      let r := ε / 2
      have hr : 0 < r := half_pos hε
      have hCBsub : Metric.closedBall y0 r ⊆ O3.UY k := fun y hy =>
        hBall (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (half_lt_self hε))
      rcases hQ0hol τ.1 τ.2 (0, p1p1Coord (a, b) τ w) ⟨mem_of_mem_nhds hW0n, trivial⟩ with
        ⟨j, hEv, hDf⟩
      have hjk : atlasCoord O3.phiY (O3.Q 0 τ.1 τ.2 (p1p1Coord (a, b) τ w)) j ∈ O3.OY j k :=
        (h3a_same_trans hAt3 (h3a_same_symm hAt3 (h3a_in_same_coord hEv.self_of_nhds))
          (h3a_in_same_coord hk)).1
      have hP1c : ContinuousAt (fun w' : ℂ × ℂ => ((0 : MPt), p1p1Coord (a, b) τ w')) w :=
        continuousAt_const.prodMk (h3a_p1p1_contAt (a, b) τ w hn1 hn2)
      have hDfC : ContinuousAt
          (fun w' : ℂ × ℂ =>
            atlasCoord O3.phiY (O3.Q 0 τ.1 τ.2 (p1p1Coord (a, b) τ w')) j) w :=
        ContinuousAt.comp (f := fun w' : ℂ × ℂ => ((0 : MPt), p1p1Coord (a, b) τ w'))
          (g := fun y' : MPt × (ℂ × ℂ) => atlasCoord O3.phiY (O3.Q y'.1 τ.1 τ.2 y'.2) j)
          hDf.continuousAt hP1c
      have hCompC : ContinuousAt
          (fun w' : ℂ × ℂ =>
            O3.phiY j k (atlasCoord O3.phiY (O3.Q 0 τ.1 τ.2 (p1p1Coord (a, b) τ w')) j)) w :=
        ContinuousAt.comp
          (f := fun w' : ℂ × ℂ => atlasCoord O3.phiY (O3.Q 0 τ.1 τ.2 (p1p1Coord (a, b) τ w')) j)
          (g := O3.phiY j k)
          ((hAt3.2.2.2.1 j k).continuousOn.continuousAt ((hAt3.2.1 j k).1.mem_nhds hjk)) hDfC
      have hEv1 : ∀ᶠ w' in 𝓝 w, a ≠ τ.1 → w'.1 ≠ 0 := by
        by_cases h : a = τ.1
        · exact Filter.Eventually.of_forall fun _ hne => (hne h).elim
        · exact (continuousAt_fst.eventually_ne (hn1 h)).mono fun _ hne _ => hne
      have hEv2 : ∀ᶠ w' in 𝓝 w, b ≠ τ.2 → w'.2 ≠ 0 := by
        by_cases h : b = τ.2
        · exact Filter.Eventually.of_forall fun _ hne => (hne h).elim
        · exact (continuousAt_snd.eventually_ne (hn2 h)).mono fun _ hne _ => hne
      have hEv3 : ∀ᶠ w' in 𝓝 w,
          AtlasInChart O3.OY (O3.Q 0 τ.1 τ.2 (p1p1Coord (a, b) τ w')) j := hP1c.eventually hEv
      have hEv4 : ∀ᶠ w' in 𝓝 w,
          atlasCoord O3.phiY (O3.Q 0 τ.1 τ.2 (p1p1Coord (a, b) τ w')) j ∈ O3.OY j k :=
        hDfC.eventually ((hAt3.2.1 j k).1.mem_nhds hjk)
      have hEqY0 : O3.phiY j k
          (atlasCoord O3.phiY (O3.Q 0 τ.1 τ.2 (p1p1Coord (a, b) τ w)) j) = y0 :=
        (h3a_same_trans hAt3 (h3a_same_symm hAt3 (h3a_in_same_coord hEv.self_of_nhds))
          (h3a_in_same_coord hk)).2
      have hEv5 : ∀ᶠ w' in 𝓝 w,
          O3.phiY j k (atlasCoord O3.phiY (O3.Q 0 τ.1 τ.2 (p1p1Coord (a, b) τ w')) j) ∈
            Metric.ball y0 r :=
        hCompC.eventually (Metric.isOpen_ball.mem_nhds (by dsimp only; rw [hEqY0]; exact Metric.mem_ball_self hr))
      rcases mem_nhds_iff.mp (hEv1.and (hEv2.and (hEv3.and (hEv4.and hEv5)))) with
        ⟨U, hUsub, hUo, hwU⟩
      have hAvoidK := h3a_compact_avoid_moving_sky hO3 hLocY3 hVsat k
        (Metric.closedBall y0 r \ Vtgt k)
        ((isCompact_closedBall y0 r).inter_right (hVopen k).isClosed_compl)
        (fun y hy => hCBsub hy.1) (fun _ hy => hy.2)
      refine ⟨U, {x3 | ∀ (s' t' : Bool) (z' : ℂ × ℂ), ∀ y ∈ Metric.closedBall y0 r \ Vtgt k,
          ¬ AtlasSame O3.OY O3.phiY (O3.Q x3 s' t' z') (k, y)}, k, hUo, hwU, hAvoidK,
        fun x3 hx3 w' hw' => ?_⟩
      rcases hUsub hw' with ⟨hw1, hw2, hj', hjk', hBall'⟩
      have hSk := h3a_same_trans hAt3 (h3a_in_same_coord hj') (h3a_in_same_coord hjk')
      refine ⟨hw1, hw2, hSk.1, fun ⟨s', t', z', hMeet⟩ => ?_⟩
      by_contra hNotV
      have hInK : atlasCoord O3.phiY (O3.Q 0 τ.1 τ.2 (p1p1Coord (a, b) τ w')) k ∈
          Metric.closedBall y0 r \ Vtgt k :=
        ⟨Metric.ball_subset_closedBall (by rw [show atlasCoord O3.phiY (O3.Q 0 τ.1 τ.2 (p1p1Coord (a, b) τ w')) k = O3.phiY j k (atlasCoord O3.phiY (O3.Q 0 τ.1 τ.2 (p1p1Coord (a, b) τ w')) j) from hSk.2]; exact hBall'), hNotV⟩
      exact hx3 s' t' z' _ hInK (h3a_same_trans hAt3 hMeet (h3a_in_same_coord hSk.1))
    choose U W k hUo hwU hWn hSpec using hLoc
    rcases hD1c.elim_finite_subcover U hUo (fun w _ => mem_iUnion.mpr ⟨w, hwU w⟩) with ⟨S, hScov⟩
    refine ⟨⋂ w ∈ S, W w, (Filter.biInter_finset_mem S).mpr fun w _ => hWn w,
      fun x3 hx3 w hw => ?_⟩
    rcases mem_iUnion₂.mp (hScov hw) with ⟨w0, hw0S, hwU0⟩
    exact ⟨k w0, hSpec w0 x3 (mem_iInter₂.mp hx3 w0 hw0S) w hwU0⟩
  choose W hWn hWspec using hPatch
  refine ⟨(W false false ∩ W false true) ∩ (W true false ∩ W true true),
    Filter.inter_mem (Filter.inter_mem (hWn false false) (hWn false true))
      (Filter.inter_mem (hWn true false) (hWn true true)),
    fun x3 hx3 s t z => ?_⟩
  rcases h3a_p1_unit s z.1 with ⟨a, w1, hw1, hs1⟩
  rcases h3a_p1_unit t z.2 with ⟨b, w2, hw2, hs2⟩
  have hwD : (w1, w2) ∈ D1 :=
    ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hw1,
     by rw [Metric.mem_closedBall, dist_zero_right]; exact hw2⟩
  have hEx : ∃ k : ι₃,
      let τ := O3.modPatch k
      let p := O3.Q 0 τ.1 τ.2 (p1p1Coord (a, b) τ (w1, w2))
      (a ≠ τ.1 → w1 ≠ 0) ∧ (b ≠ τ.2 → w2 ≠ 0) ∧
      AtlasInChart O3.OY p k ∧
      ((∃ s' t' z', AtlasSame O3.OY O3.phiY (O3.Q x3 s' t' z') p) →
        atlasCoord O3.phiY p k ∈ Vtgt k) := by
    match a, b with
    | false, false => exact hWspec false false x3 hx3.1.1 (w1, w2) hwD
    | false, true => exact hWspec false true x3 hx3.1.2 (w1, w2) hwD
    | true, false => exact hWspec true false x3 hx3.2.1 (w1, w2) hwD
    | true, true => exact hWspec true true x3 hx3.2.2 (w1, w2) hwD
  rcases hEx with ⟨k, ha1, hb1, hk, hSat⟩
  set τ := O3.modPatch k
  have hP1c := h3a_p1p1Same_coord (σ := (a, b)) (τ := τ) (q := (w1, w2)) ha1 hb1
  have hEq := h3a_p1p1Same_eq_coord ⟨h3a_p1tr s a τ.1 z.1 w1 _ hs1 hP1c.1,
    h3a_p1tr t b τ.2 z.2 w2 _ hs2 hP1c.2⟩
  exact ⟨k, hEq.1, hEq.2.1, by rw [← hEq.2.2]; exact hk,
    by rw [← hEq.2.2]; exact hSat⟩

private lemma h3a_open_disj_sky {Lam : ℂ} {ι₃ : Type} {O3 : IndependentOperatorTuple ι₃}
    {x3 : MPt} (hO3 : IsIndependentOperatorObjectV2 Lam O3)
    (hLoc3 : h4HasLocalSkyModuleDataV1 O3 x3) (k : ι₃) :
    IsOpen {w ∈ O3.UY k | ∀ s t z, ¬ AtlasSame O3.OY O3.phiY (O3.Q x3 s t z) (k, w)} := by
  have hAt3 := h3a_at hO3
  rcases hLoc3 with ⟨Wloc, hWlocN, _, hQhol, hLocAt⟩
  have hSky := (hLocAt x3 (mem_of_mem_nhds hWlocN)).1
  let D1 : Set (ℂ × ℂ) := Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1
  have hD1c : IsCompact D1 := (isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1)
  refine isOpen_iff_mem_nhds.mpr fun w hw => ?_
  have hAvoid : ∀ a b : Bool, ∀ᶠ w' in 𝓝 w, ∀ z ∈ D1,
      ¬ AtlasSame O3.OY O3.phiY (O3.Q x3 a b z) (k, w') := fun a b => by
    by_contra hNot; rw [Metric.eventually_nhds_iff] at hNot; push Not at hNot
    choose wm hwm zm hzm hSm using fun m : ℕ =>
      hNot (1 / ((m : ℝ) + 1)) (one_div_pos.mpr (Nat.cast_add_one_pos m))
    rcases hD1c.tendsto_subseq hzm with ⟨z0, _, φ, hφm, hφt⟩
    rcases hQhol a b (x3, z0) ⟨mem_of_mem_nhds hWlocN, trivial⟩ with ⟨j, hEv, hDf⟩
    have hEvW : Tendsto (fun m => wm (φ m)) atTop (𝓝 w) :=
      Metric.tendsto_atTop.mpr fun ε hε =>
        let ⟨N, hN⟩ := exists_nat_one_div_lt hε
        ⟨N, fun m hm => (hwm (φ m)).trans_le (le_trans
          (one_div_le_one_div_of_le (Nat.cast_add_one_pos N)
            (by have hle : N + 1 ≤ φ m + 1 := Nat.add_le_add_right (hm.trans (hφm.id_le m)) 1
                exact_mod_cast hle)) hN.le)⟩
    rcases Filter.eventually_atTop.mp ((tendsto_const_nhds.prodMk_nhds hφt).eventually hEv) with
      ⟨N, hN⟩
    let s : ℕ → P9Pt := fun m => atlasCoord O3.phiY (O3.Q x3 a b (zm (φ (m + N)))) j
    have hS1 : ∀ m, AtlasSame O3.OY O3.phiY (j, s m) (k, wm (φ (m + N))) := fun m =>
      h3a_same_trans hAt3
        (h3a_same_symm hAt3 (h3a_in_same_coord (hN (m + N) (Nat.le_add_left _ _))))
        (hSm (φ (m + N)))
    have hEvW' : Tendsto (fun m => wm (φ (m + N))) atTop (𝓝 w) :=
      hEvW.comp (tendsto_add_atTop_nat N)
    have hSame0 := hAt3.2.2.2.2.2.2.2 j k _ (h3a_in_mem hAt3 hEv.self_of_nhds).2 w hw.1
      ⟨s, fun m => (hS1 m).1,
        hDf.continuousAt.tendsto.comp
          (tendsto_const_nhds.prodMk_nhds (hφt.comp (tendsto_add_atTop_nat N))),
        by simpa only [fun m => (hS1 m).2] using hEvW'⟩
    exact hw.2 a b z0 (h3a_same_trans hAt3 (h3a_in_same_coord hEv.self_of_nhds) hSame0)
  filter_upwards [(hAt3.1 k).mem_nhds hw.1, hAvoid false false, hAvoid false true,
    hAvoid true false, hAvoid true true] with w' hwU h00 h01 h10 h11
  refine ⟨hwU, fun s t z hS => ?_⟩
  rcases h3a_p1_unit s z.1 with ⟨a, w1, hw1, hs1⟩
  rcases h3a_p1_unit t z.2 with ⟨b, w2, hw2, hs2⟩
  have hwD : (w1, w2) ∈ D1 :=
    ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hw1,
     by rw [Metric.mem_closedBall, dist_zero_right]; exact hw2⟩
  have hE := h3a_same_trans hAt3 (h3a_same_symm hAt3 (hSky.1 s t z a b (w1, w2) ⟨hs1, hs2⟩)) hS
  match a, b with
  | false, false => exact h00 _ hwD hE
  | false, true => exact h01 _ hwD hE
  | true, false => exact h10 _ hwD hE
  | true, true => exact h11 _ hwD hE

private lemma h3a_tgt_cover_near {Lam : ℂ} {n n_tgt : ℕ}
    {O3' : IndependentOperatorTuple (Fin n)} {x3 : MPt}
    (hO3' : IsIndependentOperatorObjectV2 Lam O3')
    (hLoc3' : h4HasLocalSkyModuleDataV1 O3' x3)
    (hAtX3 : ∀ s t z, ∃ b : Fin n, b.val < n_tgt ∧ AtlasInChart O3'.OY (O3'.Q x3 s t z) b) :
    ∀ᶠ u in 𝓝 x3, ∀ s t z, ∃ b : Fin n, b.val < n_tgt ∧ AtlasInChart O3'.OY (O3'.Q u s t z) b := by
  have hAt3' := h3a_at hO3'
  rcases hLoc3' with ⟨Wloc, hWlocN, hWlocO, hQhol, hLocAt⟩
  let D1 : Set (ℂ × ℂ) := Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1
  have hD1c : IsCompact D1 := (isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1)
  have hPatch : ∀ a b : Bool, ∃ W ∈ 𝓝 x3, ∀ u ∈ W, ∀ w ∈ D1,
      ∃ idx : Fin n, idx.val < n_tgt ∧ AtlasInChart O3'.OY (O3'.Q u a b w) idx := fun a b => by
    have hLoc : ∀ w : ℂ × ℂ, ∃ (Wu : Set MPt) (Uw : Set (ℂ × ℂ)) (idx : Fin n),
        Wu ∈ 𝓝 x3 ∧ IsOpen Uw ∧ w ∈ Uw ∧ idx.val < n_tgt ∧
        ∀ u ∈ Wu, ∀ w' ∈ Uw, AtlasInChart O3'.OY (O3'.Q u a b w') idx := fun w => by
      rcases hAtX3 a b w with ⟨idx, hlt, hidx⟩
      rcases hQhol a b (x3, w) ⟨mem_of_mem_nhds hWlocN, trivial⟩ with ⟨j, hEv, hDf⟩
      have hji : atlasCoord O3'.phiY (O3'.Q x3 a b w) j ∈ O3'.OY j idx :=
        (h3a_same_trans hAt3' (h3a_same_symm hAt3' (h3a_in_same_coord hEv.self_of_nhds))
          (h3a_in_same_coord hidx)).1
      have hEvBoth : ∀ᶠ p in 𝓝 (x3, w),
          AtlasInChart O3'.OY (O3'.Q p.1 a b p.2) j ∧
          atlasCoord O3'.phiY (O3'.Q p.1 a b p.2) j ∈ O3'.OY j idx :=
        hEv.and (hDf.continuousAt.eventually ((hAt3'.2.1 j idx).1.mem_nhds hji))
      rw [nhds_prod_eq, Filter.eventually_prod_iff] at hEvBoth
      rcases hEvBoth with ⟨pu, hpu, pw, hpw, hImp⟩
      rcases mem_nhds_iff.mp hpw with ⟨Uw, hUwSub, hUwo, hwUw⟩
      exact ⟨{u | pu u}, Uw, idx, hpu, hUwo, hwUw, hlt, fun u hu w' hw' =>
        let h := hImp hu (hUwSub hw')
        (h3a_same_trans hAt3' (h3a_in_same_coord h.1) (h3a_in_same_coord h.2)).1⟩
    choose Wu Uw idx hWun hUwo hwUw hlt hSpec using hLoc
    rcases hD1c.elim_finite_subcover Uw hUwo (fun w _ => mem_iUnion.mpr ⟨w, hwUw w⟩) with ⟨S, hScov⟩
    refine ⟨⋂ w ∈ S, Wu w, (Filter.biInter_finset_mem S).mpr fun w _ => hWun w, fun u hu w hw => ?_⟩
    rcases mem_iUnion₂.mp (hScov hw) with ⟨w0, hw0S, hwU0⟩
    exact ⟨idx w0, hlt w0, hSpec w0 u (mem_iInter₂.mp hu w0 hw0S) w hwU0⟩
  choose W hWn hWspec using hPatch
  filter_upwards [hWlocO.mem_nhds (mem_of_mem_nhds hWlocN),
    hWn false false, hWn false true, hWn true false, hWn true true]
    with u hu h00 h01 h10 h11 s t z
  rcases h3a_p1_unit s z.1 with ⟨a, w1, hw1, hs1⟩
  rcases h3a_p1_unit t z.2 with ⟨b, w2, hw2, hs2⟩
  have hwD : (w1, w2) ∈ D1 :=
    ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hw1,
     by rw [Metric.mem_closedBall, dist_zero_right]; exact hw2⟩
  have hEx : ∃ idx : Fin n, idx.val < n_tgt ∧ AtlasInChart O3'.OY (O3'.Q u a b (w1, w2)) idx := by
    match a, b with
    | false, false => exact hWspec false false u h00 (w1, w2) hwD
    | false, true => exact hWspec false true u h01 (w1, w2) hwD
    | true, false => exact hWspec true false u h10 (w1, w2) hwD
    | true, true => exact hWspec true true u h11 (w1, w2) hwD
  rcases hEx with ⟨idx, hlt, hidx⟩
  exact ⟨idx, hlt, (h3a_same_trans hAt3' ((hLocAt u hu).1.1 s t z a b (w1, w2) ⟨hs1, hs2⟩)
    (h3a_in_same_coord hidx)).1⟩

private lemma h3a_o2_closed_star
    (hMovingClock : T_h_4c2c_chosen_moving_sky_clock_v1)
    (hClosedStar : T_h_4c2c_exact_fixed_sky_closed_star_cover_v1)
    {Lam : ℂ} {ι₁ ι₂ ι₃ : Type} [Fintype ι₂]
    {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂}
    {O3 : IndependentOperatorTuple ι₃}
    {rho2 rho3 : ℝ} {E2 E3 : Point → Matrix Index Index ℂ} {phi2 psi2 phi3 psi3 : Point → Point}
    {h1 : CalibratedAffineHom ι₁ ι₂} {s1 : FullSpinGroup.Spin}
    {h2 : CalibratedAffineHom ι₂ ι₃} {s2 : FullSpinGroup.Spin}
    (hO2_pb : IsIndependentOperatorObjectV2 Lam (h4ReindexPointV1 O2 h1.base))
    (h1Arr : IsCalibratedAffinePhysicalArrow
      (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho2 E2 phi2 psi2 h1 s1)
    (h1Tgt : ∀ ab1 ab2 z j, AtlasInChart O2.OY (O2.Q (h1.base 0) ab1 ab2 z) j →
      atlasCoord O2.phiY (O2.Q (h1.base 0) ab1 ab2 z) j ∈ h1.Vtgt j)
    (h2Arr : IsCalibratedAffinePhysicalArrow
      (opToCalibratedAffine (h4ReindexPointV1 O2 h1.base)) (opToCalibratedAffine O3)
      rho3 E3 phi3 psi3 h2 s2)
    (h2SrcCov : h4c2c_chartsCoverSky (h4ReindexPointV1 O2 h1.base) 0 id h2.Vsrc) :
    let O2_pb := h4ReindexPointV1 O2 h1.base
    ∃ (n2 : ℕ) (mid2 : Fin n2 → ι₂) (B2 : Fin n2 → Set P9Pt) (Vp2 : ι₂ → Set P9Pt),
      0 < n2 ∧ (∀ a, IsOpen (B2 a)) ∧
      (∀ j s t z, AtlasInChart O2_pb.OY (O2_pb.Q 0 s t z) j →
        (atlasCoord O2_pb.phiY (O2_pb.Q 0 s t z) j ∈ Vp2 j ↔
          ((s ≠ (O2_pb.modPatch j).1 → z.1 ≠ 0) ∧ (t ≠ (O2_pb.modPatch j).2 → z.2 ≠ 0)))) ∧
      (∀ a v, v ∈ B2 a → v ∈ O2_pb.UY (mid2 a) ∧ v ∈ h2.Vsrc (mid2 a) ∧ v ∈ h1.Vtgt (mid2 a) ∧
        v ∈ Vp2 (mid2 a) ∧ f1ContactToPhase v 1 ∈ O2_pb.UOp (mid2 a)) ∧
      (∀ s t z, ∃ a, AtlasInChart O2_pb.OY (O2_pb.Q 0 s t z) (mid2 a) ∧
        atlasCoord O2_pb.phiY (O2_pb.Q 0 s t z) (mid2 a) ∈ B2 a) ∧
      (∀ a1 a2 a3,
        ({v ∈ B2 a1 | v ∈ O2_pb.OY (mid2 a1) (mid2 a2) ∧
          O2_pb.phiY (mid2 a1) (mid2 a2) v ∈ B2 a2}).Nonempty →
        ({v ∈ B2 a1 | v ∈ O2_pb.OY (mid2 a1) (mid2 a3) ∧
          O2_pb.phiY (mid2 a1) (mid2 a3) v ∈ B2 a3}).Nonempty →
        ∀ v ∈ B2 a1,
          f1ContactToPhase v 1 ∈ O2_pb.OOp (mid2 a1) (mid2 a2) ∧
          f1ContactToPhase v 1 ∈ O2_pb.O3Op (mid2 a1) (mid2 a2) (mid2 a3)) := by
  intro O2_pb
  have hAt2 := h3a_at hO2_pb
  choose Vp2 hVp2o _ hVp2iff using fun j => h3a_sky_patch_parent hO2_pb j
  let N2 := Fintype.card ι₂
  let e2 : Fin N2 ≃ ι₂ := (Fintype.equivFin ι₂).symm
  let V2_0 : Fin N2 → Set P9Pt := fun r =>
    {v ∈ O2_pb.UY (e2 r) | v ∈ h2.Vsrc (e2 r) ∧ v ∈ h1.Vtgt (e2 r) ∧
      v ∈ Vp2 (e2 r) ∧ f1ContactToPhase v 1 ∈ O2_pb.UOp (e2 r)}
  have hV2o : ∀ r, IsOpen (V2_0 r) := fun r =>
    h3a_isOpen_iff
      ((((hAt2.1 (e2 r)).inter (h2Arr.2.2.2.2.1.1 (e2 r)).1).inter
          ((h1Arr.2.2.2.2.2.1.1 (e2 r)).1.inter (hVp2o (e2 r)))).inter
        ((hO2_pb.1.1 (e2 r)).1.preimage (h3a_c2p_cont.comp (continuous_id.prodMk continuous_const))))
      fun _ => ⟨fun ⟨h1', h2', h3', h4', h5'⟩ => ⟨⟨⟨h1', h2'⟩, h3', h4'⟩, h5'⟩,
        fun ⟨⟨⟨h1', h2'⟩, h3', h4'⟩, h5'⟩ => ⟨h1', h2', h3', h4', h5'⟩⟩
  have hCov2_0 : h4c2c_chartsCoverSky O2_pb 0 e2 V2_0 := fun s t z => by
    rcases h2SrcCov s t z with ⟨j, hn1, hn2, hj, hjV⟩
    refine ⟨Fintype.equivFin ι₂ j,
      by simp only [e2, Equiv.symm_apply_apply]; exact hn1,
      by simp only [e2, Equiv.symm_apply_apply]; exact hn2,
      by simp only [e2, Equiv.symm_apply_apply]; exact hj, ?_⟩
    simp only [V2_0, e2, Equiv.symm_apply_apply]
    exact ⟨(h3a_in_mem hAt2 hj).2, hjV, h1Tgt _ _ _ j hj,
      (hVp2iff j _ _ _ hj).mpr ⟨fun h => (h rfl).elim, fun h => (h rfl).elim⟩,
      (h3a_ph hO2_pb _ _ _ 1 one_ne_zero).1 j hj⟩
  rcases hMovingClock Lam ι₂ N2 O2_pb e2 V2_0 hO2_pb hV2o (fun _ _ h => h.1) hCov2_0 with
    ⟨Q2_0, _⟩
  set O2_0 := Q2_0.object
  have hO2_0 := Q2_0.independent
  have h2_0OY : ∀ r1 r2, O2_0.OY r1 r2 =
      {v ∈ O2_pb.OY (e2 r1) (e2 r2) | v ∈ V2_0 r1 ∧ O2_pb.phiY (e2 r1) (e2 r2) v ∈ V2_0 r2} :=
    h3a_chosen_OY hO2_pb Q2_0
  have hRhoEx : ∀ (r1 : Fin N2) (v0 : P9Pt), v0 ∈ O2_0.UY r1 →
      ∃ ρ > 0, Metric.ball v0 ρ ⊆ O2_0.UY r1 ∧
        (∀ r2 : Fin N2, f1ContactToPhase v0 1 ∈ O2_pb.OOp (e2 r1) (e2 r2) →
          ∀ v ∈ Metric.ball v0 ρ, f1ContactToPhase v 1 ∈ O2_pb.OOp (e2 r1) (e2 r2)) ∧
        (∀ r2 r3 : Fin N2, f1ContactToPhase v0 1 ∈ O2_pb.O3Op (e2 r1) (e2 r2) (e2 r3) →
          ∀ v ∈ Metric.ball v0 ρ, f1ContactToPhase v 1 ∈ O2_pb.O3Op (e2 r1) (e2 r2) (e2 r3)) :=
    fun r1 v0 hv0 => by
      have hCont : ContinuousAt (fun v : P9Pt => f1ContactToPhase v 1) v0 :=
        (h3a_c2p_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
      have hEv2 : ∀ r2 : Fin N2, ∀ᶠ v in 𝓝 v0,
          f1ContactToPhase v0 1 ∈ O2_pb.OOp (e2 r1) (e2 r2) →
          f1ContactToPhase v 1 ∈ O2_pb.OOp (e2 r1) (e2 r2) := fun r2 =>
        if h : f1ContactToPhase v0 1 ∈ O2_pb.OOp (e2 r1) (e2 r2) then
          (hCont.eventually ((hO2_pb.1.2.1 _ _).1.mem_nhds h)).mono fun _ hv _ => hv
        else Filter.Eventually.of_forall fun _ h' => (h h').elim
      have hEv3 : ∀ p : Fin N2 × Fin N2, ∀ᶠ v in 𝓝 v0,
          f1ContactToPhase v0 1 ∈ O2_pb.O3Op (e2 r1) (e2 p.1) (e2 p.2) →
          f1ContactToPhase v 1 ∈ O2_pb.O3Op (e2 r1) (e2 p.1) (e2 p.2) := fun p =>
        if h : f1ContactToPhase v0 1 ∈ O2_pb.O3Op (e2 r1) (e2 p.1) (e2 p.2) then
          (hCont.eventually ((hO2_pb.1.2.2.1 _ _ _).1.mem_nhds h)).mono fun _ hv _ => hv
        else Filter.Eventually.of_forall fun _ h' => (h h').elim
      rcases Metric.eventually_nhds_iff.mp (Filter.inter_mem ((h3a_at hO2_0).1 r1 |>.mem_nhds hv0)
          (Filter.inter_mem (Filter.eventually_all.mpr hEv2)
            (Filter.eventually_all.mpr hEv3))) with ⟨ρ, hρ, hSub⟩
      exact ⟨ρ, hρ, fun v hv => (hSub hv).1, fun r2 h v hv => (hSub hv).2.1 r2 h,
        fun r2 r3 h v hv => (hSub hv).2.2 (r2, r3) h⟩
  let ρ : Fin N2 → P9Pt → ℝ := fun r1 v0 =>
    if h : v0 ∈ O2_0.UY r1 then (hRhoEx r1 v0 h).choose else 1
  rcases h3a_mod hO2_0 with ⟨W20, hW20n, _, hM20, _⟩
  rcases hClosedStar Lam N2 (opToCalibratedAffine O2_0) O2_0.modPatch W20 ρ (h3a_cal hO2_0) hW20n
      (fun x hx s t z => (hM20 x hx).2.2.2.1 s t z)
      (fun r1 s t z _ => by
        dsimp only [ρ]; split_ifs with h'
        · exact (hRhoEx r1 _ h').choose_spec.1
        · exact one_pos) with
    ⟨n2, ref2, center2, rad2, hRad2, hCov2', _, hStar2⟩
  let mid2 : Fin n2 → ι₂ := fun a => e2 (ref2 a)
  let B2 : Fin n2 → Set P9Pt := fun a => Metric.ball (center2 a) (rad2 a)
  have hB2sub : ∀ a, B2 a ⊆ V2_0 (ref2 a) := fun a _ hv => by
    rw [← Q2_0.chart]; exact (hRad2 a).2 (Metric.ball_subset_closedBall hv)
  have hn2pos : 0 < n2 := by
    rcases hCov2' false false (0, 0) with ⟨a, _⟩; exact Fin.pos a
  refine ⟨n2, mid2, B2, Vp2, hn2pos, fun _ => Metric.isOpen_ball, hVp2iff,
    fun a v hv => hB2sub a hv, fun s t z => ?_, fun a1 a2 a3 h12 h13 v hv => ?_⟩
  · rcases hCov2' s t z with ⟨a, ha, haB⟩
    have hS0 := (Q2_0.finite.2.2.2.2.1.self_of_nhds s t z).2 (ref2 a) ha
    have hSym := h3a_same_symm hAt2 hS0.1
    exact ⟨a, hSym.1, by
      have hEq : atlasCoord O2_pb.phiY (O2_pb.Q 0 s t z) (mid2 a) =
          atlasCoord Q2_0.object.phiY (Q2_0.object.Q 0 s t z) (ref2 a) := hSym.2
      rw [hEq]; exact haB⟩
  · have hOn : ∀ b,
        ({v ∈ B2 a1 | v ∈ O2_pb.OY (mid2 a1) (mid2 b) ∧
          O2_pb.phiY (mid2 a1) (mid2 b) v ∈ B2 b}).Nonempty →
        ({v ∈ B2 a1 | v ∈ O2_0.OY (ref2 a1) (ref2 b) ∧
          O2_0.phiY (ref2 a1) (ref2 b) v ∈ B2 b}).Nonempty := fun b ⟨v', hv1, hvO, hv2⟩ =>
      ⟨v', hv1, by rw [h2_0OY]; exact ⟨hvO, hB2sub a1 hv1, hB2sub b hv2⟩,
        by rw [Q2_0.phi]; exact hv2⟩
    have h11 : ({v ∈ B2 a1 | v ∈ O2_pb.OY (mid2 a1) (mid2 a1) ∧
        O2_pb.phiY (mid2 a1) (mid2 a1) v ∈ B2 a1}).Nonempty := by
      have hc : center2 a1 ∈ B2 a1 := Metric.mem_ball_self (hRad2 a1).1
      have hcU := (hB2sub a1 hc).1
      exact ⟨center2 a1, hc, by rw [(hAt2.2.2.1 _).1]; exact hcU,
        by rw [(hAt2.2.2.1 _).2 _ hcU]; exact hc⟩
    rcases hStar2 a1 with ⟨s, t, z, hSt⟩
    have hS1 := hSt a1 (hOn a1 h11); have hS2 := hSt a2 (hOn a2 h12); have hS3 := hSt a3 (hOn a3 h13)
    have hv0U := (h3a_in_mem (h3a_at hO2_0) hS1.1).2
    have hvB := hS1.2 (Metric.ball_subset_closedBall hv)
    have hInPb : ∀ b (hb : AtlasInChart O2_0.OY (O2_0.Q 0 s t z) (ref2 b)),
        AtlasInChart O2_pb.OY (O2_pb.Q 0 s t z) (mid2 b) ∧
        atlasCoord O2_pb.phiY (O2_pb.Q 0 s t z) (mid2 b) =
          atlasCoord O2_0.phiY (O2_0.Q 0 s t z) (ref2 b) := fun b hb =>
      let hSym := h3a_same_symm hAt2 ((Q2_0.finite.2.2.2.2.1.self_of_nhds s t z).2 (ref2 b) hb).1
      ⟨hSym.1, hSym.2⟩
    have h1 := hInPb a1 hS1.1; have h2 := hInPb a2 hS2.1; have h3 := hInPb a3 hS3.1
    set v0 : P9Pt := atlasCoord O2_0.phiY (O2_0.Q 0 s t z) (ref2 a1)
    have hO2p : f1ContactToPhase v0 1 ∈ O2_pb.OOp (mid2 a1) (mid2 a2) := by
      rw [← h1.2]; exact (h3a_ph hO2_pb s t z 1 one_ne_zero).2.1 _ _ h1.1 h2.1
    have hO3p : f1ContactToPhase v0 1 ∈ O2_pb.O3Op (mid2 a1) (mid2 a2) (mid2 a3) := by
      rw [← h1.2]; exact (h3a_ph hO2_pb s t z 1 one_ne_zero).2.2.1 _ _ _ h1.1 h2.1 h3.1
    have hvB' : v ∈ Metric.ball v0 (hRhoEx (ref2 a1) v0 hv0U).choose := by
      dsimp only [ρ, opToCalibratedAffine] at hvB hv0U; rwa [dite_eq_left hv0U] at hvB
    exact ⟨(hRhoEx (ref2 a1) v0 hv0U).choose_spec.2.2.1 (ref2 a2) hO2p v hvB',
      (hRhoEx (ref2 a1) v0 hv0U).choose_spec.2.2.2 (ref2 a2) (ref2 a3) hO3p v hvB'⟩

/-- Proof of S2 Helper H3a (`T_h_4c2c_moving_comp_two_part_cover_v1`). -/
theorem S_h_4c2c_moving_comp_two_part_cover_v1_v1
    (hMovingClock : T_h_4c2c_chosen_moving_sky_clock_v1)
    (hClosedStar : T_h_4c2c_exact_fixed_sky_closed_star_cover_v1) :
    T_h_4c2c_moving_comp_two_part_cover_v1 := by
  refine ⟨fun hO3 hLocY3 hVopen hVsat => h3a_clause1_W_sat hO3 hLocY3 hVopen hVsat, ?_⟩
  intro Lam ι₁ ι₂ ι₃ _ _ _ O1 O2 O3 rho2 rho3 E2 E3 phi2 psi2 phi3 psi3 h1 s1 h2 s2
    O2_pb h1_pb h_comp x3
    hO1 hO2_pb hO3 hLoc3 hClockX3 h1Arr h1Src0 h1Tgt h2Arr h2SrcCov h2TgtCov h2SkySurj h0Sat hCompArr
  have hAt1 := h3a_at hO1; have hAt2 := h3a_at hO2_pb; have hAt3 := h3a_at hO3
  have hC2 := h3a_cal hO2_pb; have hMod1 := h3a_mod0 hO1
  -- Step 1: Build source refinement Q1 on O1 with U1 a = h_comp.Vsrc (p1 a).
  let m := Fintype.card ι₁
  let p1 : Fin m → ι₁ := (Fintype.equivFin ι₁).symm
  let U1 : Fin m → Set P9Pt := fun a => h_comp.Vsrc (p1 a)
  have hCov1 : h4c2c_chartsCoverSky O1 0 p1 U1 := fun s t z => by
    rcases hMod1.2.2.2.1 s t z with ⟨i, hn1, hn2, hi⟩
    refine ⟨Fintype.equivFin ι₁ i,
      by simp only [p1, Equiv.symm_apply_apply]; exact hn1,
      by simp only [p1, Equiv.symm_apply_apply]; exact hn2,
      by simp only [p1, Equiv.symm_apply_apply]; exact hi, ?_⟩
    simp only [U1, p1, Equiv.symm_apply_apply]
    have hy1 := h1Src0 _ _ _ i hi
    rcases h1Arr.2.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨r1', r2', hr⟩
    set z1 := p1p1Coord (s, t) (O1.modPatch i) z
    rcases h2SrcCov (r1' (O1.modPatch i).1 z1.1).1 (r2' (O1.modPatch i).2 z1.2).1
        ((r1' (O1.modPatch i).1 z1.1).2, (r2' (O1.modPatch i).2 z1.2).2) with
      ⟨j, h2n1, h2n2, hj, hjV⟩
    dsimp only [id] at h2n1 h2n2 hj hjV
    have hQ2j := h3a_same_trans hAt2
      (hC2.1.2.2.2.self_of_nhds.1 _ _ _ _ _ _
        (h3a_p1p1Same_coord (σ := (_, _)) (τ := O2_pb.modPatch j) h2n1 h2n2))
      (h3a_in_same_coord hj)
    have hQ2s := h3a_mapsTo_eval hAt2 h1Arr.2.2.2.2.2.2.1.1 hy1
      (h3a_mapsTo_congr hAt1 hAt2 (h3a_in_same_coord hi) hQ2j (hr (O1.modPatch i).1 (O1.modPatch i).2 z1).1)
    exact ⟨hy1, j, hQ2s.1, by
      have hEq : atlasCoord O2_pb.phiY (h1.f (i, atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 z1) i)) j =
          atlasCoord O2_pb.phiY (O2_pb.Q 0 (O2_pb.modPatch j).1 (O2_pb.modPatch j).2
            (p1p1Coord ((r1' (O1.modPatch i).1 z1.1).1, (r2' (O1.modPatch i).2 z1.2).1)
              (O2_pb.modPatch j) ((r1' (O1.modPatch i).1 z1.1).2, (r2' (O1.modPatch i).2 z1.2).2))) j := hQ2s.2
      change atlasCoord O2_pb.phiY (h1.f _) j ∈ h2.Vsrc j; rw [hEq]; exact hjV⟩
  rcases hMovingClock Lam ι₁ m O1 p1 U1 hO1
      (fun a => (hCompArr.2.2.2.2.1.1 (p1 a)).1)
      (fun a => (hCompArr.2.2.2.2.1.1 (p1 a)).2) hCov1 with ⟨Q1, hClock1⟩
  -- Step 2: Fixed-sky closed-star cover on O2_pb at 0.
  rcases h3a_o2_closed_star hMovingClock hClosedStar hO2_pb h1Arr h1Tgt h2Arr h2SrcCov with
    ⟨n2, mid2, B2, Vp2, hn2pos, hB2o, hVp2iff, hB2prop, hCov2, hStar2⟩
  -- Step 3: Two-part cover U3 = U3_tgt ⊔ U3_zero on O3.
  let n_tgt := Fintype.card (Fin n2 × ι₃)
  let eTgt : Fin n_tgt ≃ Fin n2 × ι₃ := (Fintype.equivFin (Fin n2 × ι₃)).symm
  let n_zero := Fintype.card ι₃
  let eZero : Fin n_zero ≃ ι₃ := (Fintype.equivFin ι₃).symm
  let n := n_tgt + n_zero
  let p3 : Fin n → ι₃ := fun b =>
    if h : b.val < n_tgt then (eTgt ⟨b.val, h⟩).2
    else eZero ⟨b.val - n_tgt, by omega⟩
  let mid : Fin n → ι₂ := fun b =>
    if h : b.val < n_tgt then mid2 (eTgt ⟨b.val, h⟩).1
    else mid2 ⟨0, hn2pos⟩
  let U3 : Fin n → Set P9Pt := fun b =>
    if h : b.val < n_tgt then
      let a := (eTgt ⟨b.val, h⟩).1
      let k := (eTgt ⟨b.val, h⟩).2
      {w ∈ O3.UY k | w ∈ h2.Vtgt k ∧ AtlasInChart O2_pb.OY (h2.fInv (k, w)) (mid2 a) ∧
        atlasCoord O2_pb.phiY (h2.fInv (k, w)) (mid2 a) ∈ B2 a}
    else
      let k := eZero ⟨b.val - n_tgt, by omega⟩
      {w ∈ O3.UY k | ∀ s t z, ¬ AtlasSame O3.OY O3.phiY (O3.Q x3 s t z) (k, w)}
  have hU3o : ∀ b, IsOpen (U3 b) := fun b => by
    dsimp only [U3]; split_ifs with h
    · set a := (eTgt ⟨b.val, h⟩).1; set k := (eTgt ⟨b.val, h⟩).2
      have hA := h3a_open_atlasIn hAt2 (fun k' => (h2Arr.2.2.2.2.2.1.1 k').1)
        h2Arr.2.2.2.2.2.2.2.1 k (mid2 a)
      exact h3a_isOpen_iff ((hAt3.1 k).inter (hA.2.isOpen_inter_preimage hA.1 (hB2o a)))
        fun _ => ⟨fun ⟨h1', h2', h3', h4'⟩ => ⟨h1', ⟨h2', h3'⟩, h4'⟩,
          fun ⟨h1', ⟨h2', h3'⟩, h4'⟩ => ⟨h1', h2', h3', h4'⟩⟩
    · exact h3a_open_disj_sky hO3 hLoc3 _
  have hU3sub : ∀ b, U3 b ⊆ O3.UY (p3 b) := fun b w hw => by
    dsimp only [U3, p3] at hw ⊢; split_ifs at hw ⊢ <;> exact hw.1
  have hLiftTgt : ∀ (k : ι₃) (w : P9Pt), w ∈ O3.UY k → w ∈ h2.Vtgt k →
      (∃ s' t' z', AtlasSame O3.OY O3.phiY (O3.Q x3 s' t' z') (k, w)) →
      ∃ b : Fin n, b.val < n_tgt ∧ p3 b = k ∧ w ∈ U3 b := fun k w hwU hw2 ⟨s', t', z', hMeet⟩ => by
    rcases h2SkySurj s' t' z' with ⟨a2, b2, z2, hM2⟩
    rcases hCov2 a2 b2 z2 with ⟨a, ha2, haB⟩
    have hInv := h3a_mapsTo_eval hAt2 h2Arr.2.2.2.2.2.2.2.1.1 hw2
      (h2Arr.2.2.2.2.2.2.2.2.1 _ _
        (h3a_mapsTo_congr hAt2 hAt3 (h3a_in_same_coord ha2) hMeet hM2))
    let idx := Fintype.equivFin (Fin n2 × ι₃) (a, k)
    let b : Fin n := ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt (Nat.le_add_right n_tgt n_zero)⟩
    have hlt : b.val < n_tgt := idx.isLt
    have heq : eTgt ⟨b.val, hlt⟩ = (a, k) := Equiv.symm_apply_apply _ (a, k)
    refine ⟨b, hlt, by simp only [p3, dite_eq_left hlt, heq], ?_⟩
    have hUeq : U3 b = {w ∈ O3.UY k | w ∈ h2.Vtgt k ∧
        AtlasInChart O2_pb.OY (h2.fInv (k, w)) (mid2 a) ∧
        atlasCoord O2_pb.phiY (h2.fInv (k, w)) (mid2 a) ∈ B2 a} := by
      simp only [U3, dite_eq_left hlt, heq]
    rw [hUeq]
    exact ⟨hwU, hw2, hInv.1, by dsimp only [atlasCoord]; rw [hInv.2]; exact haB⟩
  have hCovX3 : h4c2c_chartsCoverSky O3 x3 p3 U3 := fun s t z => by
    rcases h2TgtCov s t z with ⟨k, hn1, hn2, hk, hw2⟩
    rcases hLiftTgt k _ (h3a_in_mem hAt3 hk).2 hw2 ⟨_, _, _, h3a_in_same_coord hk⟩ with
      ⟨b, _, hpb, hwb⟩
    exact ⟨b, by rw [hpb]; exact hn1, by rw [hpb]; exact hn2, by rw [hpb]; exact hk,
      by rw [hpb]; exact hwb⟩
  have hCov0 : h4c2c_chartsCoverSky O3 0 p3 U3 := fun s t z => by
    rcases h0Sat s t z with ⟨k, hn1, hn2, hk, hSat⟩
    set τ := O3.modPatch k; set p := O3.Q 0 τ.1 τ.2 (p1p1Coord (s, t) τ z)
    by_cases hMeet : ∃ s' t' z', AtlasSame O3.OY O3.phiY (O3.Q x3 s' t' z') p
    · rcases hMeet with ⟨s', t', z', hM⟩
      rcases hLiftTgt k _ (h3a_in_mem hAt3 hk).2 (hSat ⟨s', t', z', hM⟩)
        ⟨s', t', z', h3a_same_trans hAt3 hM (h3a_in_same_coord hk)⟩ with ⟨b, _, hpb, hwb⟩
      exact ⟨b, by rw [hpb]; exact hn1, by rw [hpb]; exact hn2, by rw [hpb]; exact hk,
        by rw [hpb]; exact hwb⟩
    · let idx := Fintype.equivFin ι₃ k
      let b : Fin n := ⟨n_tgt + idx.val, Nat.add_lt_add_left idx.isLt n_tgt⟩
      have hnlt : ¬ b.val < n_tgt := Nat.not_lt.mpr (Nat.le_add_right n_tgt idx.val)
      have heq : eZero ⟨b.val - n_tgt, by omega⟩ = k := by
        have hsub : (⟨b.val - n_tgt, by omega⟩ : Fin n_zero) = idx :=
          Fin.ext (Nat.add_sub_cancel_left n_tgt idx.val)
        rw [hsub]; exact Equiv.symm_apply_apply _ k
      have hpb : p3 b = k := by simp only [p3, dite_eq_right hnlt, heq]
      refine ⟨b, by rw [hpb]; exact hn1, by rw [hpb]; exact hn2, by rw [hpb]; exact hk, ?_⟩
      simp only [U3, dite_eq_right hnlt, heq, hpb]
      exact ⟨(h3a_in_mem hAt3 hk).2, fun s' t' z' hS =>
        hMeet ⟨s', t', z', h3a_same_trans hAt3 hS (h3a_same_symm hAt3 (h3a_in_same_coord hk))⟩⟩
  rcases hMovingClock Lam ι₃ n O3 p3 U3 hO3 hU3o hU3sub hCov0 with ⟨Q3, hClock3⟩
  have hAt3' := h3a_at Q3.independent
  have hMovX3 := hClock3.2 x3 hLoc3 hClockX3 hCovX3
  have hLoc3' : h4HasLocalSkyModuleDataV1 Q3.object x3 := hMovX3.1
  have hRef3Near : h4IsOpRefinementNear O3 Q3.object p3 x3 := hMovX3.2.1
  have h3OY := h3a_chosen_OY hO3 Q3
  have hU3prop : ∀ b, b.val < n_tgt → ∀ w ∈ U3 b,
      w ∈ O3.UY (p3 b) ∧ w ∈ h2.Vtgt (p3 b) ∧ w ∈ h_comp.Vtgt (p3 b) ∧
      AtlasInChart O2_pb.OY (h2.fInv (p3 b, w)) (mid b) ∧
      atlasCoord O2_pb.phiY (h2.fInv (p3 b, w)) (mid b) ∈ h2.Vsrc (mid b) ∩ h1.Vtgt (mid b) ∧
      atlasCoord O2_pb.phiY (h2.fInv (p3 b, w)) (mid b) ∈ Vp2 (mid b) ∧
      f1ContactToPhase (atlasCoord O2_pb.phiY (h2.fInv (p3 b, w)) (mid b)) 1 ∈
        O2_pb.UOp (mid b) := fun b hlt w hw => by
    simp only [U3, p3, mid, dite_eq_left hlt] at hw ⊢
    rcases hw with ⟨hwU, hw2, hIn2, hInB⟩
    have hv := hB2prop _ _ hInB
    exact ⟨hwU, hw2, ⟨hw2, mid2 _, hIn2, hv.2.2.1⟩, hIn2, ⟨hv.2.1, hv.2.2.1⟩, hv.2.2.2.1, hv.2.2.2.2⟩
  have hStar23 : ∀ b1 b2 b3, b1.val < n_tgt → b2.val < n_tgt → b3.val < n_tgt →
      (Q3.object.OY b1 b2).Nonempty → (Q3.object.OY b1 b3).Nonempty → ∀ w ∈ U3 b1,
      f1ContactToPhase (atlasCoord O2_pb.phiY (h2.fInv (p3 b1, w)) (mid b1)) 1 ∈
        O2_pb.OOp (mid b1) (mid b2) ∧
      f1ContactToPhase (atlasCoord O2_pb.phiY (h2.fInv (p3 b1, w)) (mid b1)) 1 ∈
        O2_pb.O3Op (mid b1) (mid b2) (mid b3) :=
    fun b1 b2 b3 hlt1 hlt2 hlt3 h12 h13 w hw => by
      have hOn : ∀ b (hlt : b.val < n_tgt), (Q3.object.OY b1 b).Nonempty →
          ({v ∈ B2 (eTgt ⟨b1.val, hlt1⟩).1 |
            v ∈ O2_pb.OY (mid2 (eTgt ⟨b1.val, hlt1⟩).1) (mid2 (eTgt ⟨b.val, hlt⟩).1) ∧
            O2_pb.phiY (mid2 (eTgt ⟨b1.val, hlt1⟩).1) (mid2 (eTgt ⟨b.val, hlt⟩).1) v ∈
              B2 (eTgt ⟨b.val, hlt⟩).1}).Nonempty := fun b hlt ⟨w', hw'⟩ => by
        rw [h3OY b1 b] at hw'
        rcases hw' with ⟨hwO, hw1, hw2⟩
        simp only [U3, p3, dite_eq_left hlt1, dite_eq_left hlt] at hwO hw1 hw2
        have hS2 := h3a_same_trans hAt2 (h3a_same_symm hAt2 (h3a_in_same_coord hw1.2.2.1))
          (h3a_same_trans hAt2
            (h2Arr.2.2.2.2.2.2.2.1.1 ((eTgt ⟨b1.val, hlt1⟩).2, w')
              ((eTgt ⟨b.val, hlt⟩).2, O3.phiY _ _ w') hw1.2.1 hw2.2.1 ⟨hwO, rfl⟩)
            (h3a_in_same_coord hw2.2.2.1))
        exact ⟨atlasCoord O2_pb.phiY (h2.fInv ((eTgt ⟨b1.val, hlt1⟩).2, w'))
            (mid2 (eTgt ⟨b1.val, hlt1⟩).1),
          hw1.2.2.2, hS2.1, by rw [hS2.2]; exact hw2.2.2.2⟩
      simp only [U3, p3, mid, dite_eq_left hlt1, dite_eq_left hlt2, dite_eq_left hlt3] at hw ⊢
      exact hStar2 (eTgt ⟨b1.val, hlt1⟩).1 (eTgt ⟨b2.val, hlt2⟩).1 (eTgt ⟨b3.val, hlt3⟩).1
        (hOn b2 hlt2 h12) (hOn b3 hlt3 h13) _ hw.2.2.2
  have hU2ne : ∀ b, b.val < n_tgt → ∀ w ∈ U3 b,
      h2.unit (mid b) (p3 b) (atlasCoord O2_pb.phiY (h2.fInv (p3 b, w)) (mid b)) ≠ 0 :=
    fun b hlt w hw => by
      have hp := hU3prop b hlt w hw
      have hF := h3a_mapsTo_eval hAt3 h2Arr.2.2.2.2.2.2.1.1 hp.2.2.2.2.1.1
        (h2Arr.2.2.2.2.2.2.2.2.2.1 _ _
          ⟨(p3 b, w), h3a_same_refl hAt3 hp.1, hp.2.1, h3a_in_same_coord hp.2.2.2.1⟩)
      exact (h2Arr.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ hp.2.2.2.2.1.1 hF.1).1
  have hZeroDisj : ∀ b, ¬ b.val < n_tgt → ∀ s t z,
      ¬ AtlasInChart Q3.object.OY (Q3.object.Q x3 s t z) b := fun b hnlt s t z hb => by
    have hS := ((hRef3Near.self_of_nhds.1 s t z).2 b hb).1
    have hwU : atlasCoord Q3.object.phiY (Q3.object.Q x3 s t z) b ∈ U3 b := by
      have h := (h3a_in_mem hAt3' hb).2; rwa [Q3.chart] at h
    simp only [U3, p3, dite_eq_right hnlt] at hS hwU
    exact hwU.2 s t z (h3a_same_symm hAt3 hS)
  have hWTgt : ∀ᶠ u in 𝓝 x3, ∀ s t z, ∃ b : Fin n, b.val < n_tgt ∧
      AtlasInChart Q3.object.OY (Q3.object.Q u s t z) b :=
    h3a_tgt_cover_near Q3.independent hLoc3' fun s t z => by
      rcases (hRef3Near.self_of_nhds.1 s t z).1 with ⟨b, hb, _⟩
      by_cases hlt : b.val < n_tgt
      · exact ⟨b, hlt, hb⟩
      · exact (hZeroDisj b hlt s t z hb).elim
  exact ⟨m, n, n_tgt, p1, U1, p3, mid, U3, Vp2, Q1, Q3,
    hClock1, hClock3, hCovX3, fun _ => Set.Subset.rfl, fun b hlt _ hw => (hU3prop b hlt _ hw).2.2.1,
    hVp2iff, hU3prop, hStar23, hU2ne, hZeroDisj, hWTgt⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
