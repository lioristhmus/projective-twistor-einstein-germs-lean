module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_cover_and_anchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_canonical_affine_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_normal_metric_and_aff_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_paired_restriction_bridge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_refinement_rigidity_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Section 1: Atlas & Sky Continuity Primitives -/

private lemma s34a1a1_atlas_refl {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {i : ι} {y : Fin n → ℂ} (hy : y ∈ U i) :
    AtlasSame O φ (i, y) (i, y) :=
  ⟨(hA.2.2.1 i).1.symm ▸ hy, (hA.2.2.1 i).2 y hy⟩

private lemma s34a1a1_atlas_symm {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} (h : AtlasSame O φ p q) :
    AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma s34a1a1_atlas_trans {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q r : ι × (Fin n → ℂ)}
    (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have htr := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (h1.2.symm ▸ h2.1)
  exact ⟨htr.1, htr.2.symm.trans (by rw [h1.2]; exact h2.2)⟩

private lemma s34a1a1_atlasSame_inChart {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} {j : ι}
    (h : AtlasSame O φ p q) (hj : AtlasInChart O q j) :
    AtlasInChart O p j ∧ atlasCoord φ p j = atlasCoord φ q j := by
  have htr := hA.2.2.2.2.2.2.1 p.1 q.1 j p.2 h.1 (h.2.symm ▸ hj)
  exact ⟨htr.1, htr.2.symm.trans (by rw [h.2]; rfl)⟩

private lemma s34a1a1_sky_inChart_open_cont {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (ab1 ab2 : Bool) (a : ι) :
    IsOpen {w : ℂ × ℂ | AtlasInChart O.OY (O.Q 0 ab1 ab2 w) a} ∧
    ContinuousOn (fun w : ℂ × ℂ => atlasCoord O.phiY (O.Q 0 ab1 ab2 w) a)
      {w : ℂ × ℂ | AtlasInChart O.OY (O.Q 0 ab1 ab2 w) a} := by
  have hA : IsHoloAtlas 5 O.UY O.OY O.phiY := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  obtain ⟨W_Q, hW_Q, hHolQ⟩ := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.1
  have hLoc : ∀ w0 : ℂ × ℂ, AtlasInChart O.OY (O.Q 0 ab1 ab2 w0) a →
      (∀ᶠ w in 𝓝 w0, AtlasInChart O.OY (O.Q 0 ab1 ab2 w) a) ∧
      ContinuousAt (fun w : ℂ × ℂ => atlasCoord O.phiY (O.Q 0 ab1 ab2 w) a) w0 := fun w0 hw0 => by
    obtain ⟨j, hj_in, hj_diff⟩ := hHolQ ab1 ab2 (0, w0) ⟨mem_of_mem_nhds hW_Q, Set.mem_univ _⟩
    have hj_in0 : ∀ᶠ w in 𝓝 w0, AtlasInChart O.OY (O.Q 0 ab1 ab2 w) j :=
      (continuousAt_const.prodMk continuousAt_id).eventually hj_in
    have hj_cont0 : ContinuousAt (fun w : ℂ × ℂ => atlasCoord O.phiY (O.Q 0 ab1 ab2 w) j) w0 :=
      hj_diff.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    have hO_ja : atlasCoord O.phiY (O.Q 0 ab1 ab2 w0) j ∈ O.OY j a :=
      (s34a1a1_atlasSame_inChart hA
        (s34a1a1_atlas_symm hA (q := (j, atlasCoord O.phiY (O.Q 0 ab1 ab2 w0) j))
          ⟨hj_in0.self_of_nhds, rfl⟩) hw0).1
    have hEv_ja : ∀ᶠ w in 𝓝 w0, atlasCoord O.phiY (O.Q 0 ab1 ab2 w) j ∈ O.OY j a :=
      hj_cont0.eventually ((hA.2.1 j a).1.mem_nhds hO_ja)
    refine ⟨?_, ?_⟩
    · filter_upwards [hj_in0, hEv_ja] with w hwin hja
      exact (hA.2.2.2.2.2.2.1 _ j a _ hwin hja).1
    · have hphi : ContinuousAt (fun w : ℂ × ℂ => O.phiY j a (atlasCoord O.phiY (O.Q 0 ab1 ab2 w) j)) w0 :=
        ContinuousAt.comp (g := O.phiY j a) (f := fun w : ℂ × ℂ => atlasCoord O.phiY (O.Q 0 ab1 ab2 w) j)
          ((hA.2.2.2.1 j a).continuousOn.continuousAt ((hA.2.1 j a).1.mem_nhds hO_ja)) hj_cont0
      refine hphi.congr ?_
      filter_upwards [hj_in0, hEv_ja] with w hwin hja
      exact (hA.2.2.2.2.2.2.1 _ j a _ hwin hja).2
  exact ⟨isOpen_iff_mem_nhds.mpr fun w0 hw0 => (hLoc w0 hw0).1,
    fun w0 hw0 => (hLoc w0 hw0).2.continuousWithinAt⟩

/-! ### Section 2: Clause (1a) — Scalar Conjugation Identity -/

private lemma s34a1a1_scalar_conj (h57 : T_5_7_calibrated_affine_equivalence_v1)
    {Lam1 Lam2 : ℂ} {ι : Type} {O_bar_src : IndependentOperatorTuple ι}
    (hO2 : IsIndependentOperatorObjectV2 Lam2 O_bar_src)
    (hO1 : IsIndependentOperatorObjectV2 Lam1 (conjOpTuple O_bar_src)) :
    Lam2 = star Lam1 := by
  have hC2 : IsCalibratedAffineObject Lam2 (opToCalibratedAffine O_bar_src) :=
    hO2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hC1 : IsCalibratedAffineObject Lam1 (conjCalibratedAffineTuple (opToCalibratedAffine O_bar_src)) :=
    hO1.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨g, _, _, _, _, _, _, _, _, hRec, _, _, _, _⟩ :=
    h57.1.2.1 Lam2 ι (opToCalibratedAffine O_bar_src) hC2
  have hRecBar : CalibratedAffineRecovers (conjCalibratedAffineTuple (opToCalibratedAffine O_bar_src))
      (conjMetric g) := h57.2.2.2.2.2.1 ι (opToCalibratedAffine O_bar_src) g hRec
  have hC2Bar : IsCalibratedAffineObject (star Lam2)
      (conjCalibratedAffineTuple (opToCalibratedAffine O_bar_src)) :=
    h57.2.2.2.2.1 Lam2 ι (opToCalibratedAffine O_bar_src) hC2
  have hEq1 : normalProlongationLambda (conjMetric g) (fun _ => 1) 0 = Lam1 :=
    hC1.2.2.2.2.2.2.2.2.2.2 (conjMetric g) hRecBar
  have hEq2 : normalProlongationLambda (conjMetric g) (fun _ => 1) 0 = star Lam2 :=
    hC2Bar.2.2.2.2.2.2.2.2.2.2 (conjMetric g) hRecBar
  have hStar : star Lam2 = Lam1 := hEq2.symm.trans hEq1
  rw [← star_star Lam2, hStar]

/-! ### Section 3: Clause (1b) — Refinement Inclusion Rigidity near `R.Q 0` -/

private lemma s34a1a1_p1p1Coord_cont {σ τ : P1P1Chart} {z : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → z.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → z.2 ≠ 0) :
    ContinuousAt (p1p1Coord σ τ) z := by
  have hc1 : ContinuousAt (fun w : ℂ × ℂ => p1FactorCoord σ.1 τ.1 w.1) z := by
    by_cases h : σ.1 = τ.1
    · simp only [p1FactorCoord, h, ↓reduceIte]; exact continuousAt_fst
    · simp only [p1FactorCoord, h, ↓reduceIte]; exact continuousAt_fst.inv₀ (h1 h)
  have hc2 : ContinuousAt (fun w : ℂ × ℂ => p1FactorCoord σ.2 τ.2 w.2) z := by
    by_cases h : σ.2 = τ.2
    · simp only [p1FactorCoord, h, ↓reduceIte]; exact continuousAt_snd
    · simp only [p1FactorCoord, h, ↓reduceIte]; exact continuousAt_snd.inv₀ (h2 h)
  exact hc1.prodMk hc2

private lemma s34a1a1_p1_same_unit (a : Bool) (z : ℂ) :
    ∃ (a' : Bool) (z' : ℂ), ‖z'‖ ≤ 1 ∧ P1Same a z a' z' ∧
      ∀ b : Bool, (a' ≠ b → z' ≠ 0) →
        (a ≠ b → z ≠ 0) ∧ p1FactorCoord a b z = p1FactorCoord a' b z' := by
  by_cases hz : ‖z‖ ≤ 1
  · exact ⟨a, z, hz, Or.inl ⟨rfl, rfl⟩, fun _ h => ⟨h, rfl⟩⟩
  · have hne : z ≠ 0 := by intro h0; apply hz; simp [h0]
    have hinv : ‖z⁻¹‖ ≤ 1 := by
      rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_not_ge hz)
    refine ⟨!a, z⁻¹, hinv, Or.inr ⟨by cases a <;> decide, hne, rfl⟩, fun b _ => ⟨fun _ => hne, ?_⟩⟩
    cases a <;> cases b <;> simp [p1FactorCoord]

private lemma s34a1a1_refinement_h_from_eq_incl
    (hC5a : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hS31 : T_h_4c2d_lorentz_family_normal_metric_and_aff_v1)
    (hRestr : T_h_4c2d_lorentz_family_paired_restriction_bridge_v1)
    {Lam : ℂ} {ι : Type} {n : ℕ}
    {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple (Fin n)}
    {ref : Fin n → ι} {h_from : CalibratedAffineHom (Fin n) ι}
    (hO : IsIndependentOperatorObjectV2 Lam O)
    (hR : IsIndependentOperatorObjectV2 Lam R)
    (href : IsOpFiniteRefinementV2 O R ref)
    (hh : IsCalibratedAffineComparison (opToCalibratedAffine R) (opToCalibratedAffine O) h_from) :
    ∃ W_inc : Fin n → Set P9Pt,
      (∀ a : Fin n, IsOpen (W_inc a) ∧ W_inc a ⊆ R.UY a) ∧
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (a : Fin n),
        AtlasInChart R.OY (R.Q 0 ab1 ab2 z) a →
        atlasCoord R.phiY (R.Q 0 ab1 ab2 z) a ∈ W_inc a) ∧
      (∀ (a : Fin n) (y : P9Pt), y ∈ W_inc a → y ∈ h_from.Vsrc a →
        AtlasInChart O.OY (h_from.f (a, y)) (ref a) ∧
        atlasCoord O.phiY (h_from.f (a, y)) (ref a) = y ∧
        h_from.unit a (ref a) y = 1 ∧
        ∀ i : ι, AtlasInChart O.OY (ref a, y) i →
          AtlasInChart O.OY (h_from.f (a, y)) i ∧
          atlasCoord O.phiY (h_from.f (a, y)) i = O.phiY (ref a) i y ∧
          h_from.unit a i y = O.cY (ref a) i y) := by
  have hAO : IsHoloAtlas 5 O.UY O.OY O.phiY := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hLO : IsHoloLineBundle O.UY O.OY O.phiY O.cY := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1.1
  have hAR : IsHoloAtlas 5 R.UY R.OY R.phiY := hR.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hLR : IsHoloLineBundle R.UY R.OY R.phiY R.cY := hR.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1.1
  have hSkyO0 := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds
  have hSkyR0 := hR.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds
  obtain ⟨W_modR, hW_modR, _, hModR_all, _⟩ := hR.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hModR0 := hModR_all 0 (mem_of_mem_nhds hW_modR)
  have hrefQ0 := href.2.2.2.2.1.self_of_nhds
  -- Step 1: Compact sky-covering pieces `K_m ⊆ R.UY (idx m)` over `Bool × Bool × Sq`.
  let Sq : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  have hSq_comp : IsCompact Sq := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  have hLoc : ∀ (ab : Bool × Bool) (z : ℂ × ℂ), ∃ (a : Fin n) (δ : ℝ), 0 < δ ∧
      let τ := R.modPatch a
      (∀ w ∈ Metric.closedBall z δ, (ab.1 ≠ τ.1 → w.1 ≠ 0) ∧ (ab.2 ≠ τ.2 → w.2 ≠ 0) ∧
        AtlasInChart R.OY (R.Q 0 τ.1 τ.2 (p1p1Coord ab τ w)) a) ∧
      ContinuousOn (fun w => atlasCoord R.phiY (R.Q 0 τ.1 τ.2 (p1p1Coord ab τ w)) a)
        (Metric.closedBall z δ) := fun ab z => by
    obtain ⟨a, h1, h2, hin⟩ := hModR0.2.2.2.1 ab.1 ab.2 z
    set τ := R.modPatch a
    have hOpenCont := s34a1a1_sky_inChart_open_cont hR τ.1 τ.2 a
    have hContP := s34a1a1_p1p1Coord_cont h1 h2
    have hEv1 : ∀ᶠ w in 𝓝 z, ab.1 ≠ τ.1 → w.1 ≠ 0 := by
      by_cases hne : ab.1 = τ.1
      · exact Filter.Eventually.of_forall fun _ hc => absurd hne hc
      · exact (continuousAt_fst.eventually (isOpen_ne.mem_nhds (h1 hne))).mono fun _ hw _ => hw
    have hEv2 : ∀ᶠ w in 𝓝 z, ab.2 ≠ τ.2 → w.2 ≠ 0 := by
      by_cases hne : ab.2 = τ.2
      · exact Filter.Eventually.of_forall fun _ hc => absurd hne hc
      · exact (continuousAt_snd.eventually (isOpen_ne.mem_nhds (h2 hne))).mono fun _ hw _ => hw
    have hEv3 : ∀ᶠ w in 𝓝 z, AtlasInChart R.OY (R.Q 0 τ.1 τ.2 (p1p1Coord ab τ w)) a :=
      hContP.eventually (hOpenCont.1.mem_nhds hin)
    obtain ⟨ε, hε, hBall⟩ := Metric.eventually_nhds_iff.mp (hEv1.and (hEv2.and hEv3))
    refine ⟨a, ε / 2, half_pos hε, fun w hw => hBall (lt_of_le_of_lt hw (half_lt_self hε)), ?_⟩
    intro w hw
    have hw' := hBall (lt_of_le_of_lt hw (half_lt_self hε))
    exact ((hOpenCont.2 (p1p1Coord ab τ w) hw'.2.2).continuousAt
      (hOpenCont.1.mem_nhds hw'.2.2)).comp (s34a1a1_p1p1Coord_cont hw'.1 hw'.2.1) |>.continuousWithinAt
  choose aLoc δLoc hδLoc hBallLoc hContLoc using hLoc
  let prodSet : Set ((Bool × Bool) × (ℂ × ℂ)) := Set.univ ×ˢ Sq
  have hProdComp : IsCompact prodSet := isCompact_univ.prod hSq_comp
  have hCov : prodSet ⊆ ⋃ p : (Bool × Bool) × (ℂ × ℂ),
      ({p.1} : Set (Bool × Bool)) ×ˢ Metric.ball p.2 (δLoc p.1 p.2) := fun p _ =>
    Set.mem_iUnion.mpr ⟨p, Set.mem_singleton p.1, Metric.mem_ball_self (hδLoc p.1 p.2)⟩
  obtain ⟨S_fin, hS_cov⟩ := hProdComp.elim_finite_subcover
    (fun p : (Bool × Bool) × (ℂ × ℂ) => ({p.1} : Set (Bool × Bool)) ×ˢ Metric.ball p.2 (δLoc p.1 p.2))
    (fun p => (isOpen_discrete _).prod Metric.isOpen_ball) hCov
  let N : ℕ := S_fin.card
  have hCard : Fintype.card S_fin = N := Fintype.card_coe S_fin
  let eS : Fin N ≃ S_fin := (Fintype.equivFinOfCardEq hCard).symm
  let pS : Fin N → (Bool × Bool) × (ℂ × ℂ) := fun m => (eS m).1
  let idx : Fin N → Fin n := fun m => aLoc (pS m).1 (pS m).2
  let C_m : Fin N → Set (ℂ × ℂ) := fun m => Metric.closedBall (pS m).2 (δLoc (pS m).1 (pS m).2)
  let f_m : Fin N → (ℂ × ℂ) → P9Pt := fun m w =>
    let τ := R.modPatch (idx m)
    atlasCoord R.phiY (R.Q 0 τ.1 τ.2 (p1p1Coord (pS m).1 τ w)) (idx m)
  let K_m : Fin N → Set P9Pt := fun m => f_m m '' C_m m
  have hK_comp : ∀ m : Fin N, IsCompact (K_m m) := fun m =>
    (isCompact_closedBall _ _).image_of_continuousOn (hContLoc (pS m).1 (pS m).2)
  have hK_sub : ∀ m : Fin N, K_m m ⊆ R.UY (idx m) := fun m y hy => by
    rcases hy with ⟨w, hw, rfl⟩
    have hin := (hBallLoc (pS m).1 (pS m).2 w hw).2.2
    exact (hAR.2.1 (idx m) _).2 (hAR.2.2.2.2.1 _ _ hin)
  -- Step 2: Uniform radius `r0 > 0` for `B m = ⋃ y ∈ K_m m, Metric.ball y r0` with overlap alignment.
  have hRad_in : ∀ m : Fin N, ∃ r > 0, (⋃ y ∈ K_m m, Metric.ball y r) ⊆ R.UY (idx m) := fun m => by
    by_cases hE : (K_m m).Nonempty
    · obtain ⟨r, hr, hsub⟩ := (hK_comp m).exists_thickening_subset_open (hAR.1 (idx m)) (hK_sub m)
      refine ⟨r, hr, fun x hx => ?_⟩
      rcases Set.mem_iUnion₂.mp hx with ⟨y, hy, hxy⟩
      exact hsub (Metric.mem_thickening_iff.mpr ⟨y, hy, hxy⟩)
    · refine ⟨1, zero_lt_one, fun x hx => ?_⟩
      rcases Set.mem_iUnion₂.mp hx with ⟨y, hy, _⟩
      exact absurd ⟨y, hy⟩ hE
  have hSky_align : ∀ (m1 m2 : Fin N) (y1 : P9Pt), y1 ∈ K_m m1 →
      ∀ (y2 : P9Pt), y2 ∈ K_m m2 →
      y1 ∈ O.OY (ref (idx m1)) (ref (idx m2)) →
      O.phiY (ref (idx m1)) (ref (idx m2)) y1 = y2 →
      y1 ∈ R.OY (idx m1) (idx m2) := fun m1 m2 y1 hy1 y2 hy2 hOin hOeq => by
    rcases hy1 with ⟨w1, hw1, rfl⟩; rcases hy2 with ⟨w2, hw2, rfl⟩
    set τ1 := R.modPatch (idx m1); set τ2 := R.modPatch (idx m2)
    set z1 := p1p1Coord (pS m1).1 τ1 w1; set z2 := p1p1Coord (pS m2).1 τ2 w2
    have hin1 := (hBallLoc (pS m1).1 (pS m1).2 w1 hw1).2.2
    have hin2 := (hBallLoc (pS m2).1 (pS m2).2 w2 hw2).2.2
    have hO1 := ((hrefQ0 τ1.1 τ1.2 z1).2 (idx m1) hin1).1
    have hO2 := ((hrefQ0 τ2.1 τ2.2 z2).2 (idx m2) hin2).1
    have hSameO : AtlasSame O.OY O.phiY (O.Q 0 τ1.1 τ1.2 z1) (O.Q 0 τ2.1 τ2.2 z2) :=
      s34a1a1_atlas_trans hAO (s34a1a1_atlas_symm hAO hO1)
        (s34a1a1_atlas_trans hAO ⟨hOin, hOeq⟩ hO2)
    have hP1 : P1P1Same τ1.1 τ1.2 z1 τ2.1 τ2.2 z2 := hSkyO0.2.1.1 _ _ _ _ _ _ hSameO
    have hSameR : AtlasSame R.OY R.phiY (R.Q 0 τ1.1 τ1.2 z1) (R.Q 0 τ2.1 τ2.2 z2) :=
      hSkyR0.1 _ _ _ _ _ _ hP1
    have hR1 : AtlasSame R.OY R.phiY (idx m1, f_m m1 w1) (R.Q 0 τ1.1 τ1.2 z1) :=
      s34a1a1_atlas_symm hAR ⟨hin1, rfl⟩
    have hR2 : AtlasSame R.OY R.phiY (R.Q 0 τ2.1 τ2.2 z2) (idx m2, f_m m2 w2) := ⟨hin2, rfl⟩
    exact (s34a1a1_atlas_trans hAR hR1 (s34a1a1_atlas_trans hAR hSameR hR2)).1
  have hRad_ov : ∀ m1 m2 : Fin N, ∃ r > 0,
      ∀ x ∈ (⋃ y ∈ K_m m1, Metric.ball y r),
        x ∈ O.OY (ref (idx m1)) (ref (idx m2)) →
        O.phiY (ref (idx m1)) (ref (idx m2)) x ∈ (⋃ y ∈ K_m m2, Metric.ball y r) →
        x ∈ R.OY (idx m1) (idx m2) := fun m1 m2 => by
    by_contra hNo
    push Not at hNo
    have hSeq : ∀ k : ℕ, ∃ x : P9Pt, ∃ y1 ∈ K_m m1, ∃ y2 ∈ K_m m2,
        dist x y1 < (1 : ℝ) / ((k : ℝ) + 1) ∧
        x ∈ O.OY (ref (idx m1)) (ref (idx m2)) ∧
        dist (O.phiY (ref (idx m1)) (ref (idx m2)) x) y2 < (1 : ℝ) / ((k : ℝ) + 1) ∧
        x ∉ R.OY (idx m1) (idx m2) := fun k => by
      obtain ⟨x, hx1, hxO, hx2, hxnot⟩ := hNo (1 / ((k : ℝ) + 1)) (by positivity)
      rcases Set.mem_iUnion₂.mp hx1 with ⟨y1, hy1, hd1⟩
      rcases Set.mem_iUnion₂.mp hx2 with ⟨y2, hy2, hd2⟩
      exact ⟨x, y1, hy1, y2, hy2, hd1, hxO, hd2, hxnot⟩
    choose xs y1s hy1s y2s hy2s hd1s hOs hd2s hNots using hSeq
    obtain ⟨⟨y10, y20⟩, ⟨hy10, hy20⟩, φ, hφ_mono, hφ_lim⟩ :=
      ((hK_comp m1).prod (hK_comp m2)).tendsto_subseq (x := fun k => (y1s k, y2s k))
        (fun k => ⟨hy1s k, hy2s k⟩)
    have hLim1 : Filter.Tendsto (fun k => y1s (φ k)) Filter.atTop (𝓝 y10) :=
      (continuous_fst.tendsto _).comp hφ_lim
    have hLim2 : Filter.Tendsto (fun k => y2s (φ k)) Filter.atTop (𝓝 y20) :=
      (continuous_snd.tendsto _).comp hφ_lim
    have hZero : Filter.Tendsto (fun k => (1 : ℝ) / (((φ k : ℕ) : ℝ) + 1)) Filter.atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop
    have hLimX : Filter.Tendsto (fun k => xs (φ k)) Filter.atTop (𝓝 y10) := by
      rw [Metric.tendsto_nhds] at hLim1 ⊢
      intro ε hε
      have h1 := hLim1 (ε / 2) (half_pos hε)
      have h2 := hZero.eventually (Iio_mem_nhds (half_pos hε))
      filter_upwards [h1, h2] with k hk1 hk2
      calc dist (xs (φ k)) y10 ≤ dist (xs (φ k)) (y1s (φ k)) + dist (y1s (φ k)) y10 := dist_triangle _ _ _
        _ < 1 / (((φ k : ℕ) : ℝ) + 1) + ε / 2 := add_lt_add (hd1s (φ k)) hk1
        _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hk2 le_rfl
        _ = ε := add_halves ε
    have hLimFX : Filter.Tendsto (fun k => O.phiY (ref (idx m1)) (ref (idx m2)) (xs (φ k)))
        Filter.atTop (𝓝 y20) := by
      rw [Metric.tendsto_nhds] at hLim2 ⊢
      intro ε hε
      have h1 := hLim2 (ε / 2) (half_pos hε)
      have h2 := hZero.eventually (Iio_mem_nhds (half_pos hε))
      filter_upwards [h1, h2] with k hk1 hk2
      calc dist (O.phiY (ref (idx m1)) (ref (idx m2)) (xs (φ k))) y20
          ≤ dist (O.phiY (ref (idx m1)) (ref (idx m2)) (xs (φ k))) (y2s (φ k)) + dist (y2s (φ k)) y20 :=
            dist_triangle _ _ _
        _ < 1 / (((φ k : ℕ) : ℝ) + 1) + ε / 2 := add_lt_add (hd2s (φ k)) hk1
        _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hk2 le_rfl
        _ = ε := add_halves ε
    have hHaus := hAO.2.2.2.2.2.2.2 (ref (idx m1)) (ref (idx m2))
      y10 ((href.1 (idx m1)).2.1 (hK_sub m1 hy10))
      y20 ((href.1 (idx m2)).2.1 (hK_sub m2 hy20))
      ⟨fun k => xs (φ k), fun k => hOs (φ k), hLimX, hLimFX⟩
    have hInR : y10 ∈ R.OY (idx m1) (idx m2) := hSky_align m1 m2 y10 hy10 y20 hy20 hHaus.1 hHaus.2
    obtain ⟨k, hk⟩ := (hLimX.eventually ((hAR.2.1 (idx m1) (idx m2)).1.mem_nhds hInR)).exists
    exact hNots (φ k) hk
  choose rIn hrIn hSubIn using hRad_in
  choose rOv hrOv hSubOv using hRad_ov
  have hR0_ex : ∃ r0 : ℝ, 0 < r0 ∧ (∀ m : Fin N, r0 ≤ rIn m) ∧ (∀ m1 m2 : Fin N, r0 ≤ rOv m1 m2) := by
    let S1 : Finset ℝ := Finset.univ.image rIn
    let S2 : Finset ℝ := (Finset.univ ×ˢ Finset.univ).image (fun p : Fin N × Fin N => rOv p.1 p.2)
    let S : Finset ℝ := insert 1 (S1 ∪ S2)
    refine ⟨S.min' (Finset.insert_nonempty _ _), ?_, ?_, ?_⟩
    · rw [Finset.lt_min'_iff]; intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx12
      · exact zero_lt_one
      · rcases Finset.mem_union.mp hx12 with hx1 | hx2
        · rcases Finset.mem_image.mp hx1 with ⟨m, _, rfl⟩; exact hrIn m
        · rcases Finset.mem_image.mp hx2 with ⟨p, _, rfl⟩; exact hrOv p.1 p.2
    · intro m; exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ m))))
    · intro m1 m2
      have hProd : (m1, m2) ∈ (Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N)) :=
        Finset.mem_product.mpr ⟨Finset.mem_univ m1, Finset.mem_univ m2⟩
      exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun p : Fin N × Fin N => rOv p.1 p.2) hProd)))
  obtain ⟨r0, hr0, hr0_in, hr0_ov⟩ := hR0_ex
  let B : Fin N → Set P9Pt := fun m => ⋃ y ∈ K_m m, Metric.ball y r0
  have hB_open : ∀ m : Fin N, IsOpen (B m) := fun m => isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hB_subR : ∀ m : Fin N, B m ⊆ R.UY (idx m) := fun m x hx => by
    rcases Set.mem_iUnion₂.mp hx with ⟨y, hy, hd⟩
    exact hSubIn m (Set.mem_iUnion₂.mpr ⟨y, hy, Metric.ball_subset_ball (hr0_in m) hd⟩)
  have hB_subO : ∀ m : Fin N, B m ⊆ O.UY (ref (idx m)) := fun m =>
    (hB_subR m).trans (href.1 (idx m)).2.1
  have hB_ov : ∀ m1 m2 : Fin N, ∀ x ∈ B m1,
      x ∈ O.OY (ref (idx m1)) (ref (idx m2)) →
      O.phiY (ref (idx m1)) (ref (idx m2)) x ∈ B m2 →
      x ∈ R.OY (idx m1) (idx m2) := fun m1 m2 x hx1 hxO hx2 => by
    rcases Set.mem_iUnion₂.mp hx1 with ⟨y1, hy1, hd1⟩
    rcases Set.mem_iUnion₂.mp hx2 with ⟨y2, hy2, hd2⟩
    exact hSubOv m1 m2 x
      (Set.mem_iUnion₂.mpr ⟨y1, hy1, Metric.ball_subset_ball (hr0_ov m1 m2) hd1⟩) hxO
      (Set.mem_iUnion₂.mpr ⟨y2, hy2, Metric.ball_subset_ball (hr0_ov m1 m2) hd2⟩)
  have hCovR : h4c2c_chartsCoverSky R 0 idx B := fun a b z => by
    obtain ⟨a', z1', hz1', _, hEq1⟩ := s34a1a1_p1_same_unit a z.1
    obtain ⟨b', z2', hz2', _, hEq2⟩ := s34a1a1_p1_same_unit b z.2
    have hMem : ((a', b'), (z1', z2')) ∈ prodSet :=
      ⟨Set.mem_univ _, by simp [Sq, Metric.mem_closedBall, hz1', hz2']⟩
    obtain ⟨p, hpS, hpIn⟩ := Set.mem_iUnion₂.mp (hS_cov hMem)
    let m : Fin N := eS.symm ⟨p, hpS⟩
    have hpEq : pS m = p := congrArg Subtype.val (eS.apply_symm_apply ⟨p, hpS⟩)
    have hAbEq : (a', b') = (pS m).1 := by rw [hpEq]; exact hpIn.1
    have hZIn : (z1', z2') ∈ C_m m := by
      dsimp only [C_m]; rw [hpEq]; exact Metric.ball_subset_closedBall hpIn.2
    have hB_at := hBallLoc (pS m).1 (pS m).2 (z1', z2') hZIn
    set τ := R.modPatch (idx m)
    have h1' : a' ≠ τ.1 → z1' ≠ 0 := by
      rw [show a' = (pS m).1.1 from congrArg Prod.fst hAbEq]; exact hB_at.1
    have h2' : b' ≠ τ.2 → z2' ≠ 0 := by
      rw [show b' = (pS m).1.2 from congrArg Prod.snd hAbEq]; exact hB_at.2.1
    have hc1 := hEq1 τ.1 h1'
    have hc2 := hEq2 τ.2 h2'
    have hCoordEq : p1p1Coord (a, b) τ z = p1p1Coord (pS m).1 τ (z1', z2') := by
      rw [← hAbEq]; exact Prod.ext hc1.2 hc2.2
    refine ⟨m, hc1.1, hc2.1, ?_, ?_⟩
    · rw [hCoordEq]; exact hB_at.2.2
    · rw [hCoordEq]
      exact Set.mem_iUnion₂.mpr ⟨f_m m (z1', z2'), ⟨(z1', z2'), hZIn, rfl⟩, Metric.mem_ball_self hr0⟩
  have hCovO : h4c2c_chartsCoverSky O 0 (ref ∘ idx) B := fun a b z => by
    obtain ⟨m, h1, h2, hin, hmem⟩ := hCovR a b z
    have hPatch : O.modPatch (ref (idx m)) = R.modPatch (idx m) := (href.1 (idx m)).1.symm
    refine ⟨m, ?_, ?_, ?_, ?_⟩
    · simp only [Function.comp_apply]; rw [hPatch]; exact h1
    · simp only [Function.comp_apply]; rw [hPatch]; exact h2
    · simp only [Function.comp_apply]; rw [hPatch]
      have hS := ((hrefQ0 (R.modPatch (idx m)).1 (R.modPatch (idx m)).2
        (p1p1Coord (a, b) (R.modPatch (idx m)) z)).2 (idx m) hin).1
      exact (s34a1a1_atlas_symm hAO hS).1
    · simp only [Function.comp_apply]; rw [hPatch]
      have hS := ((hrefQ0 (R.modPatch (idx m)).1 (R.modPatch (idx m)).2
        (p1p1Coord (a, b) (R.modPatch (idx m)) z)).2 (idx m) hin).1
      have hEq : atlasCoord O.phiY (O.Q 0 (R.modPatch (idx m)).1 (R.modPatch (idx m)).2
          (p1p1Coord (a, b) (R.modPatch (idx m)) z)) (ref (idx m)) =
          atlasCoord R.phiY (R.Q 0 (R.modPatch (idx m)).1 (R.modPatch (idx m)).2
          (p1p1Coord (a, b) (R.modPatch (idx m)) z)) (idx m) :=
        (s34a1a1_atlas_symm hAO hS).2
      rw [hEq]; exact hmem
  -- Step 3: Exact restriction on `B` for BOTH `R` and `O`, transfer & apply S3.1 Clause (3).
  obtain ⟨Q_R, hQR_OY, _, hQR_cY, _, _, _, _⟩ :=
    hRestr.1 Lam (Fin n) N R idx B hR hB_open hB_subR hCovR
  obtain ⟨Q_O, hQO_OY, _, hQO_cY, _, _, _, _⟩ :=
    hRestr.1 Lam ι N O (ref ∘ idx) B hO hB_open hB_subO hCovO
  have hOY_eq : Q_R.object.OY = Q_O.object.OY := by
    funext m1 m2; ext y
    rw [hQR_OY m1 m2, hQO_OY m1 m2]
    constructor
    · rintro ⟨hyR, hy1, hy2⟩
      refine ⟨(href.2.1 _ _).1 hyR, hy1, ?_⟩
      simp only [Function.comp_apply]
      rw [← (href.2.2.2.2.2.2.1 _ _ y hyR).1]; exact hy2
    · rintro ⟨hyO, hy1, hy2⟩
      have hyR : y ∈ R.OY (idx m1) (idx m2) := hB_ov m1 m2 y hy1 hyO hy2
      refine ⟨hyR, hy1, ?_⟩
      rw [(href.2.2.2.2.2.2.1 _ _ y hyR).1]; exact hy2
  have hQ_agree : ∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z,
      AtlasSame Q_O.object.OY Q_O.object.phiY (Q_R.object.Q x ab1 ab2 z) (Q_O.object.Q x ab1 ab2 z) ∧
      ∀ m, AtlasInChart Q_O.object.OY (Q_O.object.Q x ab1 ab2 z) m →
        Q_R.object.tau x ab1 ab2 z m = Q_O.object.tau x ab1 ab2 z m := by
    have hAQO : IsHoloAtlas 5 Q_O.object.UY Q_O.object.OY Q_O.object.phiY :=
      Q_O.independent.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hAQR0 : IsHoloAtlas 5 Q_R.object.UY Q_R.object.OY Q_R.object.phiY :=
      Q_R.independent.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    filter_upwards [href.2.2.2.2.1, Q_R.finite.2.2.2.2.1, Q_O.finite.2.2.2.2.1] with x hRx hQRx hQOx
    intro ab1 ab2 z
    obtain ⟨m1, hm1_in, hm1_R⟩ := (hQRx ab1 ab2 z).1
    obtain ⟨m2, hm2_in, hm2_O⟩ := (hQOx ab1 ab2 z).1
    set y1 := atlasCoord Q_R.object.phiY (Q_R.object.Q x ab1 ab2 z) m1
    set y2 := atlasCoord Q_O.object.phiY (Q_O.object.Q x ab1 ab2 z) m2
    have hm1_B : y1 ∈ B m1 := by
      have h := (hAQR0.2.1 m1 _).2 (hAQR0.2.2.2.2.1 _ _ hm1_in)
      rwa [Q_R.chart] at h
    have hm2_B : y2 ∈ B m2 := by
      have h := (hAQO.2.1 m2 _).2 (hAQO.2.2.2.2.1 _ _ hm2_in)
      rwa [Q_O.chart] at h
    have hR_in : AtlasInChart R.OY (R.Q x ab1 ab2 z) (idx m1) := (s34a1a1_atlas_symm hAR hm1_R).1
    have hR_coord : atlasCoord R.phiY (R.Q x ab1 ab2 z) (idx m1) = y1 := (s34a1a1_atlas_symm hAR hm1_R).2
    have hO_1 : AtlasSame O.OY O.phiY (ref (idx m1), y1) (O.Q x ab1 ab2 z) := by
      rw [← hR_coord]; exact ((hRx ab1 ab2 z).2 (idx m1) hR_in).1
    have hO_12 : AtlasSame O.OY O.phiY (ref (idx m1), y1) (ref (idx m2), y2) :=
      s34a1a1_atlas_trans hAO hO_1 (s34a1a1_atlas_symm hAO hm2_O)
    have hQO_12 : AtlasSame Q_O.object.OY Q_O.object.phiY (m1, y1) (m2, y2) := by
      refine ⟨?_, ?_⟩
      · rw [hQO_OY m1 m2]; exact ⟨hO_12.1, hm1_B, hO_12.2.symm ▸ hm2_B⟩
      · rw [Q_O.phi m1 m2]; exact hO_12.2
    have hQR_in_QO : AtlasSame Q_O.object.OY Q_O.object.phiY (Q_R.object.Q x ab1 ab2 z) (m1, y1) := by
      refine ⟨hOY_eq ▸ hm1_in, ?_⟩
      have h1 : (Q_R.object.Q x ab1 ab2 z).2 ∈ R.OY (idx (Q_R.object.Q x ab1 ab2 z).1) (idx m1) := by
        have hm' : (Q_R.object.Q x ab1 ab2 z).2 ∈ Q_R.object.OY (Q_R.object.Q x ab1 ab2 z).1 m1 := hm1_in
        rw [hQR_OY] at hm'; exact hm'.1
      change Q_O.object.phiY _ m1 _ = Q_R.object.phiY _ m1 _
      rw [Q_O.phi, Q_R.phi]
      exact (href.2.2.2.2.2.2.1 _ _ _ h1).1.symm
    have hSameQ : AtlasSame Q_O.object.OY Q_O.object.phiY (Q_R.object.Q x ab1 ab2 z) (Q_O.object.Q x ab1 ab2 z) :=
      s34a1a1_atlas_trans hAQO hQR_in_QO
        (s34a1a1_atlas_trans hAQO hQO_12 (s34a1a1_atlas_symm hAQO ⟨hm2_in, rfl⟩))
    refine ⟨hSameQ, fun m hm => ?_⟩
    have hmR : AtlasInChart Q_R.object.OY (Q_R.object.Q x ab1 ab2 z) m :=
      hOY_eq.symm ▸ (s34a1a1_atlasSame_inChart hAQO hSameQ hm).1
    have hR_m : AtlasInChart R.OY (R.Q x ab1 ab2 z) (idx m) :=
      (s34a1a1_atlas_symm hAR ((hQRx ab1 ab2 z).2 m hmR).1).1
    calc Q_R.object.tau x ab1 ab2 z m
        = R.tau x ab1 ab2 z (idx m) := ((hQRx ab1 ab2 z).2 m hmR).2
      _ = O.tau x ab1 ab2 z (ref (idx m)) := ((hRx ab1 ab2 z).2 (idx m) hR_m).2
      _ = Q_O.object.tau x ab1 ab2 z m := (((hQOx ab1 ab2 z).2 m hm).2).symm
  have hFromO_on_QR : IsCalibratedAffineComparison (opToCalibratedAffine Q_R.object)
      (opToCalibratedAffine O) Q_O.fromHom :=
    hC5a.2.2.2.2.1.1 Q_O.independent Q_R.independent hO
      (Q_R.chart.trans Q_O.chart.symm) hOY_eq
      (fun a b y hy => by
        have hyR : y ∈ R.OY (idx a) (idx b) := (hQR_OY a b ▸ (hOY_eq.symm ▸ hy)).1
        rw [Q_R.phi a b, Q_O.phi a b]; exact (href.2.2.2.2.2.2.1 _ _ y hyR).1)
      (fun a b y hy => by
        have hyR : y ∈ R.OY (idx a) (idx b) := (hQR_OY a b ▸ (hOY_eq.symm ▸ hy)).1
        rw [(hQR_cY a b).1, (hQO_cY a b).1]; exact (href.2.2.2.2.2.2.1 _ _ y hyR).2.1)
      (fun a b y hy => by
        have hyR : y ∈ R.OY (idx a) (idx b) := (hQR_OY a b ▸ (hOY_eq.symm ▸ hy)).1
        rw [(hQR_cY a b).2, (hQO_cY a b).2]; exact (href.2.2.2.2.2.2.1 _ _ y hyR).2.2)
      (fun a y hy => by
        have hyR : y ∈ R.UY (idx a) := hB_subR a (Q_O.chart ▸ hy)
        have hyQR : y ∈ Q_R.object.UY a := Q_R.chart.symm ▸ (Q_O.chart ▸ hy)
        rw [Q_R.finite.2.2.2.2.2.2.2.1 a y hyQR, Q_O.finite.2.2.2.2.2.2.2.1 a y hy]
        exact href.2.2.2.2.2.2.2.1 (idx a) y hyR)
      hQ_agree Q_O.backward
  let h_comp : CalibratedAffineHom (Fin N) ι :=
    h4CompAffHom (opToCalibratedAffine R) Q_R.fromHom h_from
  have hComp_ok : IsCalibratedAffineComparison (opToCalibratedAffine Q_R.object)
      (opToCalibratedAffine O) h_comp :=
    hComp Lam (Fin N) (Fin n) ι (opToCalibratedAffine Q_R.object) (opToCalibratedAffine R)
      (opToCalibratedAffine O) Q_R.fromHom h_from
      Q_R.independent.2.2.2.2.2.2.2.2.2.2.2.2.1
      hR.2.2.2.2.2.2.2.2.2.2.2.2.1
      hO.2.2.2.2.2.2.2.2.2.2.2.2.1 Q_R.backward hh
  obtain ⟨_, W_Q, hWQ_nbhd, _, hWQ_maps, hWQ_unit⟩ :=
    hS31.2.2 Lam (opToCalibratedAffine Q_R.object) (opToCalibratedAffine O)
      h_comp Q_O.fromHom Q_R.independent.2.2.2.2.2.2.2.2.2.2.2.2.1
      hO.2.2.2.2.2.2.2.2.2.2.2.2.1 hComp_ok hFromO_on_QR
  -- Step 4: Build `W_inc` on `R` covering `R.Q 0` in every chart.
  let W_inc : Fin n → Set P9Pt := fun a =>
    ⋃ m : Fin N, {y ∈ R.OY a (idx m) | R.phiY a (idx m) y ∈ W_Q m}
  have hAQR : IsHoloAtlas 5 Q_R.object.UY Q_R.object.OY Q_R.object.phiY :=
    Q_R.independent.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hLQR : IsHoloLineBundle Q_R.object.UY Q_R.object.OY Q_R.object.phiY Q_R.object.cY :=
    Q_R.independent.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1.1
  refine ⟨W_inc, ?_, ?_, ?_⟩
  · intro a
    refine ⟨isOpen_iUnion fun m => ?_, fun y hy => by
      rcases Set.mem_iUnion.mp hy with ⟨m, hm1, _⟩; exact (hAR.2.1 a (idx m)).2 hm1⟩
    exact (hAR.2.2.2.1 a (idx m)).continuousOn.isOpen_inter_preimage (hAR.2.1 a (idx m)).1
      (hWQ_nbhd.1 m).1
  · intro ab1 ab2 z a ha
    have hWQ_in := hWQ_nbhd.2 (Q_R.object.Q 0 ab1 ab2 z) ⟨ab1, ab2, z, rfl⟩
    rcases hWQ_in with ⟨⟨m, w⟩, hSameQR, hwWQ⟩
    have hR_m := (Q_R.finite.2.2.2.2.1.self_of_nhds ab1 ab2 z).2 m hSameQR.1
    have hSame_am : AtlasSame R.OY R.phiY (a, atlasCoord R.phiY (R.Q 0 ab1 ab2 z) a) (idx m, w) := by
      have h1 : AtlasSame R.OY R.phiY (a, atlasCoord R.phiY (R.Q 0 ab1 ab2 z) a) (R.Q 0 ab1 ab2 z) :=
        s34a1a1_atlas_symm hAR ⟨ha, rfl⟩
      have h2 : AtlasSame R.OY R.phiY (idx m, w) (R.Q 0 ab1 ab2 z) := by
        have hw_eq : atlasCoord Q_R.object.phiY (Q_R.object.Q 0 ab1 ab2 z) m = w := hSameQR.2
        rw [← hw_eq]; exact hR_m.1
      exact s34a1a1_atlas_trans hAR h1 (s34a1a1_atlas_symm hAR h2)
    exact Set.mem_iUnion.mpr ⟨m, hSame_am.1, hSame_am.2.symm ▸ hwWQ⟩
  · intro a y hyW hySrc
    rcases Set.mem_iUnion.mp hyW with ⟨m, hyO_am, hwWQ⟩
    set w := R.phiY a (idx m) y
    have hw_UY : w ∈ Q_R.object.UY m := (hWQ_nbhd.1 m).2 hwWQ
    have hw_B : w ∈ B m := Q_R.chart ▸ hw_UY
    have hSame_am : AtlasSame R.OY R.phiY (a, y) (idx m, w) := ⟨hyO_am, rfl⟩
    have hSame_ma : AtlasSame R.OY R.phiY (idx m, w) (a, y) := s34a1a1_atlas_symm hAR hSame_am
    have hEx_comp : ∃ j : Fin n, AtlasInChart (opToCalibratedAffine R).O (Q_R.fromHom.f (m, w)) j ∧
        atlasCoord (opToCalibratedAffine R).phi (Q_R.fromHom.f (m, w)) j ∈ h_from.Vsrc j := by
      refine ⟨a, ?_, ?_⟩
      · change AtlasInChart R.OY (Q_R.fromHom.f (m, w)) a; rw [Q_R.fromMap]; exact hSame_ma.1
      · change atlasCoord R.phiY (Q_R.fromHom.f (m, w)) a ∈ h_from.Vsrc a
        rw [Q_R.fromMap]; change R.phiY (idx m) a w ∈ h_from.Vsrc a; rw [hSame_ma.2]; exact hySrc
    have hw_comp_src : w ∈ h_comp.Vsrc m := ⟨Q_R.fromSrc.symm ▸ hw_B, hEx_comp⟩
    set j_ch : Fin n := hEx_comp.choose
    have hj_ch_in : AtlasInChart R.OY (Q_R.fromHom.f (m, w)) j_ch := hEx_comp.choose_spec.1
    have hj_ch_src : atlasCoord R.phiY (Q_R.fromHom.f (m, w)) j_ch ∈ h_from.Vsrc j_ch :=
      hEx_comp.choose_spec.2
    set y_ch : P9Pt := atlasCoord R.phiY (Q_R.fromHom.f (m, w)) j_ch
    have hComp_f_eq : h_comp.f (m, w) = h_from.f (j_ch, y_ch) := by
      simp only [h_comp, h4CompAffHom, hEx_comp, ↓reduceDIte]; rfl
    have hComp_unit_eq : ∀ i : ι, h_comp.unit m i w = h_from.unit j_ch i y_ch * Q_R.fromHom.unit m j_ch w :=
      fun i => by simp only [h_comp, h4CompAffHom, hEx_comp, ↓reduceDIte]; rfl
    have hSame_ch_a : AtlasSame R.OY R.phiY (j_ch, y_ch) (a, y) := by
      have h1 : AtlasSame R.OY R.phiY (idx m, w) (j_ch, y_ch) := by
        refine ⟨?_, ?_⟩
        · have := hj_ch_in; rwa [Q_R.fromMap] at this
        · change R.phiY (idx m) j_ch w = y_ch; dsimp only [y_ch]; rw [Q_R.fromMap]; rfl
      exact s34a1a1_atlas_trans hAR (s34a1a1_atlas_symm hAR h1) hSame_ma
    have hSame_f : AtlasSame O.OY O.phiY (h_comp.f (m, w)) (h_from.f (a, y)) := by
      rw [hComp_f_eq]; exact hh.2.2.2.2.2.1.1 (j_ch, y_ch) (a, y) hj_ch_src hySrc hSame_ch_a
    have hWQ_in_mw : AtlasIn Q_R.object.OY Q_R.object.phiY W_Q (m, w) :=
      ⟨(m, w), s34a1a1_atlas_refl hAQR hw_UY, hwWQ⟩
    have hQO_maps : AtlasMapsTo Q_R.object.OY Q_R.object.phiY O.OY O.phiY
        Q_O.fromHom.Vsrc Q_O.fromHom.f (m, w) (ref (idx m), w) := by
      refine ⟨(m, w), s34a1a1_atlas_refl hAQR hw_UY, Q_O.fromSrc.symm ▸ hw_B, ?_⟩
      rw [Q_O.fromMap]; exact s34a1a1_atlas_refl hAO (hB_subO m hw_B)
    have hComp_maps := (hWQ_maps (m, w) (ref (idx m), w) hWQ_in_mw).mpr hQO_maps
    rcases hComp_maps with ⟨r0_pt, hmr0, hr0_src, hfr0⟩
    have hComp_f_m : AtlasSame O.OY O.phiY (h_comp.f (m, w)) (ref (idx m), w) :=
      s34a1a1_atlas_trans hAO (hComp_ok.2.2.2.2.2.1.1 (m, w) r0_pt hw_comp_src hr0_src hmr0) hfr0
    have hRef_am : AtlasSame O.OY O.phiY (ref a, y) (ref (idx m), w) :=
      ⟨(href.2.1 a (idx m)).1 hyO_am, (href.2.2.2.2.2.2.1 a (idx m) y hyO_am).1.symm⟩
    have hMain_same : AtlasSame O.OY O.phiY (h_from.f (a, y)) (ref a, y) :=
      s34a1a1_atlas_trans hAO (s34a1a1_atlas_symm hAO hSame_f)
        (s34a1a1_atlas_trans hAO hComp_f_m (s34a1a1_atlas_symm hAO hRef_am))
    have hForAll : ∀ i : ι, AtlasInChart O.OY (ref a, y) i →
        AtlasInChart O.OY (h_from.f (a, y)) i ∧
        atlasCoord O.phiY (h_from.f (a, y)) i = O.phiY (ref a) i y ∧
        h_from.unit a i y = O.cY (ref a) i y := fun i hi => by
      have hIn_i := s34a1a1_atlasSame_inChart hAO hMain_same hi
      have hComp_in_i : AtlasInChart O.OY (h_comp.f (m, w)) i :=
        (s34a1a1_atlasSame_inChart hAO hSame_f hIn_i.1).1
      have hQO_in_i : AtlasInChart O.OY (Q_O.fromHom.f (m, w)) i := by
        rw [Q_O.fromMap]
        exact (s34a1a1_atlasSame_inChart hAO (s34a1a1_atlas_symm hAO hRef_am) hi).1
      have hU_eq : Q_O.fromHom.unit m i w * Q_R.object.cY m m w = h_comp.unit m i w :=
        (hWQ_unit m m i w w hw_comp_src (Q_O.fromSrc.symm ▸ hw_B) hWQ_in_mw
          (s34a1a1_atlas_refl hAQR hw_UY) hComp_in_i hQO_in_i).1
      rw [hLQR.2.1 m w hw_UY, mul_one, Q_O.fromUnit] at hU_eq
      have hCoc_h : h_from.unit j_ch i y_ch * R.cY a j_ch y =
          O.cY i i (atlasCoord O.phiY (h_from.f (a, y)) i) * h_from.unit a i y :=
        (hh.2.2.2.2.2.2.2.2.2.2.2.1 a j_ch i i y y_ch hySrc hj_ch_src
          (s34a1a1_atlas_symm hAR hSame_ch_a) hIn_i.1 (hComp_f_eq ▸ hComp_in_i)).1
      have hi_U : atlasCoord O.phiY (h_from.f (a, y)) i ∈ O.UY i :=
        (hAO.2.1 i _).2 (hAO.2.2.2.2.1 _ _ hIn_i.1)
      rw [hLO.2.1 i _ hi_U, one_mul] at hCoc_h
      have hIn_mj : w ∈ R.OY (idx m) j_ch := by
        have := hj_ch_in; rwa [Q_R.fromMap] at this
      have hRc_split : R.cY a j_ch y = R.cY (idx m) j_ch w * R.cY a (idx m) y :=
        (hLR.2.2 a (idx m) j_ch y hyO_am hIn_mj).symm
      have hUnit_eq : h_from.unit a i y = O.cY (ref a) i y := by
        calc h_from.unit a i y
            = h_from.unit j_ch i y_ch * R.cY a j_ch y := hCoc_h.symm
          _ = (h_from.unit j_ch i y_ch * R.cY (idx m) j_ch w) * R.cY a (idx m) y := by
              rw [hRc_split]; ring
          _ = h_comp.unit m i w * R.cY a (idx m) y := by
              rw [hComp_unit_eq i, Q_R.fromUnit]
          _ = O.cY (ref (idx m)) i w * O.cY (ref a) (ref (idx m)) y := by
              change O.cY (ref (idx m)) i w = h_comp.unit m i w at hU_eq
              rw [← hU_eq, (href.2.2.2.2.2.2.1 a (idx m) y hyO_am).2.1]
          _ = O.cY (ref a) i y := by
              have hRef_eq : O.phiY (ref a) (ref (idx m)) y = w := hRef_am.2
              rw [← hRef_eq]
              exact hLO.2.2 (ref a) (ref (idx m)) i y ((href.2.1 a (idx m)).1 hyO_am)
                (hRef_eq.symm ▸ (s34a1a1_atlasSame_inChart hAO (s34a1a1_atlas_symm hAO hRef_am) hi).1)
      exact ⟨hIn_i.1, hIn_i.2, hUnit_eq⟩
    have hyO_U : y ∈ O.UY (ref a) := (href.1 a).2.1 ((hAR.2.1 a (idx m)).2 hyO_am)
    have hyO_self : AtlasInChart O.OY (ref a, y) (ref a) := by
      change y ∈ O.OY (ref a) (ref a); rw [(hAO.2.2.1 (ref a)).1]; exact hyO_U
    have hSelf := hForAll (ref a) hyO_self
    refine ⟨hSelf.1, hSelf.2.1.trans ((hAO.2.2.1 (ref a)).2 y hyO_U),
      hSelf.2.2.trans (hLO.2.1 (ref a) y hyO_U), hForAll⟩

/-! ### Section 4: Top-Level Theorem Assembly -/

theorem S_h_4c2d_lorentz_family_refinement_rigidity_v1_v1
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (hC5a : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hS31 : T_h_4c2d_lorentz_family_normal_metric_and_aff_v1)
    (hRestr : T_h_4c2d_lorentz_family_paired_restriction_bridge_v1) :
    T_h_4c2d_lorentz_family_refinement_rigidity_v1 :=
  ⟨fun h2 h1 => s34a1a1_scalar_conj h57 h2 h1,
   fun hO hR href hh => s34a1a1_refinement_h_from_eq_incl hC5a hComp hS31 hRestr hO hR href hh⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
