module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_chosen_chart_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_canonical_affine_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_aff_germ_cancellation_and_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_conjugate_aff_hom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_and_arrow_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2a1_root_reanchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2b1_id_restr_and_shadow_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2b2_comm_lift_and_shrink_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Compact Atlas, Refinement, Continuity, and Reindexing Utilities -/

private lemma h2b_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h2b_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloAtlas 5 O.UY O.OY O.phiY := (h2b_cal hO).1.1
private lemma h2b_locMod {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleV2 O := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h2b_mod0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleAtV2 O 0 := let ⟨_, hWn, _, hMod, _⟩ := h2b_locMod hO; hMod 0 (mem_of_mem_nhds hWn)
private lemma h2b_clock0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    ∀ᶠ x in 𝓝 (0 : MPt), h4MovingAffineClockAtV1 O x := (h2b_cal hO).2.2.2.2.1.mono fun _ hx => hx.2.2.2.1
private lemma h2b_sky0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W1, hW1n, hW1o, hW1cov⟩
  rcases (h2b_cal hO).1.2.2.1 with ⟨W2, hW2n, hW2hol⟩
  rcases h2b_locMod hO with ⟨W3, hW3n, hW3o, hW3mod, _⟩
  rcases _root_.mem_nhds_iff.mp (Filter.inter_mem hW2n (h2b_cal hO).1.2.2.2) with ⟨W4, hW4s, hW4o, h04⟩
  exact ⟨W1 ∩ W3 ∩ W4, Filter.inter_mem (Filter.inter_mem hW1n hW3n) (hW4o.mem_nhds h04),
    (hW1o.inter hW3o).inter hW4o, fun ab1 ab2 y hy => hW2hol ab1 ab2 y ⟨(hW4s hy.1.2).1, hy.2⟩,
    fun x hx => ⟨(hW4s hx.2).2, hW1cov x hx.1.1, hW3mod x hx.1.2⟩⟩
private lemma h2b_ref_Q {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      (∃ a : κ, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a ∧ AtlasSame O.OY O.phiY (ref a, atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) (O.Q x ab1 ab2 z)) ∧
      (∀ a : κ, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a → AtlasSame O.OY O.phiY (ref a, atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) (O.Q x ab1 ab2 z) ∧ O'.tau x ab1 ab2 z a = O.tau x ab1 ab2 z (ref a)) :=
  hRef.2.2.2.2.1
private lemma h2b_ref_phiY {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) (a b : κ) (y : P9Pt) (hy : y ∈ O'.OY a b) :
    O'.phiY a b y = O.phiY (ref a) (ref b) y ∧ O'.cY a b y = O.cY (ref a) (ref b) y ∧ O'.u1Shift a b y = O.u1Shift (ref a) (ref b) y :=
  hRef.2.2.2.2.2.2.1 a b y hy
private lemma h2b_ref_mod {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) :
    ∀ᶠ x in 𝓝 (0 : MPt), (∀ a, O'.modDom x a ⊆ O.modDom x (ref a)) ∧
      (∀ a U W m d P v, OpModDomLiftsInto O' x a U W → f1ZIsAnalytic m U P → opModIsAnalytic d W v → opModEqOn W (O'.modAct x a P v) (O.modAct x (ref a) P v)) ∧
      (∀ a b W_src W_tgt d v, OpModOvPair O' x a b W_src W_tgt → opModIsAnalytic d W_src v → opModEqOn W_tgt (O'.tauMod x a b v) (O.tauMod x (ref a) (ref b) v)) ∧
      (∀ a q, O'.skyFrame x a q = O.skyFrame x (ref a) q) :=
  hRef.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h2b_ref_coneFrame {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) : O'.coneFrame = O.coneFrame :=
  hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private lemma h2b_near0 {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) : h4IsOpRefinementNear O O' ref 0 := by
  filter_upwards [h2b_ref_Q hRef, hRef.2.2.2.2.2.1, h2b_ref_mod hRef] with x h1 h2 h3
  exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩
private lemma h2b_same_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ) {p : ι × P9Pt} (hp : p.2 ∈ U p.1) : AtlasSame O φ p p :=
  ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩
private lemma h2b_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩
private lemma h2b_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt} (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1); exact ⟨h.1, by rw [← h.2, h1.2, h2.2]⟩
private lemma h2b_in_coord {ι : Type} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt} {p : ι × P9Pt} {i : ι}
    (h : AtlasInChart O p i) : AtlasSame O φ p (i, atlasCoord φ p i) := ⟨h, rfl⟩
private lemma h2b_cY_ne_zero {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) (y : P9Pt) (hy : y ∈ O.OY i j) : O.cY i j y ≠ 0 := by
  intro h0
  have h := (h2b_cal hO).1.2.1.1.2.2 i j i y hy ((h2b_at hO).2.2.2.2.1 i j hy)
  have h1 : O.cY i i y = 1 := (h2b_cal hO).1.2.1.1.2.1 i y (((h2b_at hO).2.1 i j).2 hy)
  dsimp only [opToCalibratedAffine] at h; rw [h0, mul_zero, h1] at h; exact one_ne_zero h.symm
private lemma h2b_jac_id (x : Point) : ActualNonlinearMetricPullback.jacobian id x = 1 := by
  ext a b; simp [ActualNonlinearMetricPullback.jacobian, Matrix.one_apply, Pi.single_apply]
private lemma h2b_aff_to_phys {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {h : CalibratedAffineHom ι κ} (hc : IsCalibratedAffineComparison C1 C2 h) :
    IsCalibratedAffinePhysicalArrow C1 C2 1 (fun _ => 1) id id h 1 := by
  have hL : (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian id (h.base 0) * 1) *
      FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap = ContinuousLinearMap.id ℂ MPt := by
    rw [h2b_jac_id, mul_one, one_mul, FullSpinGroup.vectorMatrix_one]; ext v; simp
  exact ⟨hc.1, by simp [hc.2.1], by simp, hL.symm ▸ hc.2.2.1, hc.2.2.2.1, by rw [hc.2.1]; exact hc.2.2.2.2.1, hc.2.2.2.2.2⟩
private lemma h2b_cast_symm {α : Type} {P : α → Type} {a b : α} (h : a = b) (x : P a) :
    h.symm ▸ (h ▸ x) = x := by subst h; rfl
private lemma h2b_phys_to_aff {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {h : CalibratedAffineHom ι κ} (hb0 : h.base 0 = 0)
    (hp : IsCalibratedAffinePhysicalArrow C1 C2 1 (fun _ => 1) id id h 1) :
    IsCalibratedAffineComparison C1 C2 h := by
  have hL : (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian id (h.base 0) * 1) *
      FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap = ContinuousLinearMap.id ℂ MPt := by
    rw [h2b_jac_id, mul_one, one_mul, FullSpinGroup.vectorMatrix_one]; ext v; simp
  exact ⟨hp.1, hb0, hL ▸ hp.2.2.2.1, hp.2.2.2.2.1, by rw [← hb0]; exact hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩
private lemma h2b_germ_eq_of_base (h57aff : T_5_7_affine_recognition_v1) (h57cal : T_5_7_calibrated_affine_equivalence_v1)
    {Lam : ℂ} {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    (hC1 : IsCalibratedAffineObject Lam C1) (hC2 : IsCalibratedAffineObject Lam C2)
    {h1 h2 : CalibratedAffineHom ι κ} (hc1 : IsCalibratedAffineComparison C1 C2 h1)
    (hc2 : IsCalibratedAffineComparison C1 C2 h2) (hb : h1.base =ᶠ[𝓝 (0 : MPt)] h2.base) :
    CalibratedAffineComparisonGermEq C1 C2 h1 h2 := by
  obtain ⟨g1, _, _, _, _, _, _, _, _, hg1, _⟩ := h57cal.1.2.1 Lam ι C1 hC1
  obtain ⟨g2, _, _, _, _, _, _, _, _, hg2, _⟩ := h57cal.1.2.1 Lam κ C2 hC2
  exact (h57aff.2.2.1 Lam ι κ C1 C2 hC1 hC2 g1 g2 hg1 hg2).2.2 h1 h2 hc1 hc2 hb
private lemma h2b_finv_sky (h57aff : T_5_7_affine_recognition_v1)
    {Lam : ℂ} {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    (hC1 : IsCalibratedAffineObject Lam C1) (hC2 : IsCalibratedAffineObject Lam C2)
    {h : CalibratedAffineHom ι κ} (hh : IsCalibratedAffineComparison C1 C2 h) :
    ∀ a b z, ∃ a' b' z', AtlasMapsTo C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv (C2.Q 0 a b z) (C1.Q 0 a' b' z') := by
  obtain ⟨hInv, hhInv, _, _, _, hV, _, hf, _, _⟩ := h57aff.2.1.2.2 Lam ι κ C1 C2 hC1 hC2 h hh
  rcases hhInv.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨r1, r2, hr⟩
  intro a b z; refine ⟨(r1 a z.1).1, (r2 b z.2).1, ((r1 a z.1).2, (r2 b z.2).2), ?_⟩
  have h1 := (hr a b z).1; rwa [hV, hf, hhInv.2.1] at h1
private lemma h2b_oy_full_of_from {Lam : ℂ} {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hO' : IsIndependentOperatorObjectV2 Lam O')
    {h_from : CalibratedAffineHom κ ι} (hV : h_from.Vsrc = O'.UY) (hf : h_from.f = fun p => (ref p.1, p.2))
    (hC : IsCalibratedAffineComparison (opToCalibratedAffine O') (opToCalibratedAffine O) h_from) :
    ∀ a b, O.OY (ref a) (ref b) ∩ O'.UY a ∩ (O.phiY (ref a) (ref b)) ⁻¹' O'.UY b ⊆ O'.OY a b := by
  have hA := h2b_at hO; have hA' := h2b_at hO'
  intro a b y ⟨⟨hyO, hyUa⟩, hyUb⟩
  have hMA : AtlasMapsTo O'.OY O'.phiY O.OY O.phiY h_from.Vsrc h_from.f (a, y) (ref a, y) :=
    ⟨(a, y), h2b_same_refl hA' hyUa, by rw [hV]; exact hyUa, by rw [hf]; exact h2b_same_refl hA ((hA.2.1 (ref a) (ref b)).2 hyO)⟩
  have hMB : AtlasMapsTo O'.OY O'.phiY O.OY O.phiY h_from.Vsrc h_from.f (b, O.phiY (ref a) (ref b) y) (ref a, y) :=
    ⟨(b, O.phiY (ref a) (ref b) y), h2b_same_refl hA' hyUb, by rw [hV]; exact hyUb, by rw [hf]; exact h2b_same_symm hA ⟨hyO, rfl⟩⟩
  rcases hC.2.2.2.2.2.2.2.1 _ _ hMA with ⟨q1, hq1S, hq1V, hq1F⟩
  rcases hC.2.2.2.2.2.2.2.1 _ _ hMB with ⟨q2, hq2S, hq2V, hq2F⟩
  have hF := hC.2.2.2.2.2.2.1.1 q1 q2 hq1V hq2V (h2b_same_trans hA (h2b_same_symm hA hq1S) hq2S)
  exact (h2b_same_trans hA' (h2b_same_symm hA' hq1F) (h2b_same_trans hA' hF hq2F)).1
private lemma h2b_oy_full_of_to {Lam : ℂ} {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hO' : IsIndependentOperatorObjectV2 Lam O')
    {h_to : CalibratedAffineHom ι κ} (hV : h_to.Vtgt = O'.UY) (hf : h_to.fInv = fun p => (ref p.1, p.2))
    (hC : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O') h_to) :
    ∀ a b, O.OY (ref a) (ref b) ∩ O'.UY a ∩ (O.phiY (ref a) (ref b)) ⁻¹' O'.UY b ⊆ O'.OY a b := by
  have hA := h2b_at hO; have hA' := h2b_at hO'
  intro a b y ⟨⟨hyO, hyUa⟩, hyUb⟩
  have hMA : AtlasMapsTo O'.OY O'.phiY O.OY O.phiY h_to.Vtgt h_to.fInv (a, y) (ref a, y) :=
    ⟨(a, y), h2b_same_refl hA' hyUa, by rw [hV]; exact hyUa, by rw [hf]; exact h2b_same_refl hA ((hA.2.1 (ref a) (ref b)).2 hyO)⟩
  have hMB : AtlasMapsTo O'.OY O'.phiY O.OY O.phiY h_to.Vtgt h_to.fInv (b, O.phiY (ref a) (ref b) y) (ref a, y) :=
    ⟨(b, O.phiY (ref a) (ref b) y), h2b_same_refl hA' hyUb, by rw [hV]; exact hyUb, by rw [hf]; exact h2b_same_symm hA ⟨hyO, rfl⟩⟩
  rcases hC.2.2.2.2.2.2.2.2.1 _ _ hMA with ⟨q1, hq1S, hq1V, hq1F⟩
  rcases hC.2.2.2.2.2.2.2.2.1 _ _ hMB with ⟨q2, hq2S, hq2V, hq2F⟩
  have hF := hC.2.2.2.2.2.1.1 q1 q2 hq1V hq2V (h2b_same_trans hA (h2b_same_symm hA hq1S) hq2S)
  exact (h2b_same_trans hA' (h2b_same_symm hA' hq1F) (h2b_same_trans hA' hF hq2F)).1
private lemma h2b_oy_full_comp {ι α β : Type} [Fintype α] [Fintype β]
    {O : IndependentOperatorTuple ι} {O1 : IndependentOperatorTuple α} {O2 : IndependentOperatorTuple β}
    {r1 : α → ι} {r2 : β → α} (hRef1 : IsOpFiniteRefinementV2 O O1 r1) (hRef2 : IsOpFiniteRefinementV2 O1 O2 r2)
    (hF1 : ∀ a b, O.OY (r1 a) (r1 b) ∩ O1.UY a ∩ (O.phiY (r1 a) (r1 b)) ⁻¹' O1.UY b ⊆ O1.OY a b)
    (hF2 : ∀ a b, O1.OY (r2 a) (r2 b) ∩ O2.UY a ∩ (O1.phiY (r2 a) (r2 b)) ⁻¹' O2.UY b ⊆ O2.OY a b) :
    ∀ a b, O.OY (r1 (r2 a)) (r1 (r2 b)) ∩ O2.UY a ∩ (O.phiY (r1 (r2 a)) (r1 (r2 b))) ⁻¹' O2.UY b ⊆ O2.OY a b := by
  intro a b y ⟨⟨hyO, hyUa⟩, hyUb⟩
  have h1 := hF1 (r2 a) (r2 b) ⟨⟨hyO, (hRef2.1 a).2.1 hyUa⟩, (hRef2.1 b).2.1 hyUb⟩
  exact hF2 a b ⟨⟨h1, hyUa⟩, by show O1.phiY (r2 a) (r2 b) y ∈ O2.UY b; rw [(h2b_ref_phiY hRef1 (r2 a) (r2 b) y h1).1]; exact hyUb⟩
private lemma h2b_oy_full_mid {ι α β : Type} [Fintype α] [Fintype β]
    {O : IndependentOperatorTuple ι} {O1 : IndependentOperatorTuple α} {O2 : IndependentOperatorTuple β}
    {r1 : α → ι} {r2 : β → α} (hRef1 : IsOpFiniteRefinementV2 O O1 r1)
    (hF : ∀ a b, O.OY (r1 (r2 a)) (r1 (r2 b)) ∩ O2.UY a ∩ (O.phiY (r1 (r2 a)) (r1 (r2 b))) ⁻¹' O2.UY b ⊆ O2.OY a b) :
    ∀ a b, O1.OY (r2 a) (r2 b) ∩ O2.UY a ∩ (O1.phiY (r2 a) (r2 b)) ⁻¹' O2.UY b ⊆ O2.OY a b := by
  intro a b y ⟨⟨hyO, hyUa⟩, hyUb⟩
  exact hF a b ⟨⟨(hRef1.2.1 (r2 a) (r2 b)).1 hyO, hyUa⟩,
    by show O.phiY (r1 (r2 a)) (r1 (r2 b)) y ∈ O2.UY b; rw [← (h2b_ref_phiY hRef1 (r2 a) (r2 b) y hyO).1]; exact hyUb⟩
private lemma h2b_to_vsrc_cov {Lam : ℂ} {ι : Type} {m : ℕ}
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple (Fin m)} {ref : Fin m → ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hO' : IsIndependentOperatorObjectV2 Lam O')
    (hRef : IsOpFiniteRefinementV2 O O' ref)
    {V : ι → Set P9Pt} (hV : ∀ i, V i = {y ∈ O.UY i | ∃ a : Fin m, y ∈ O.OY i (ref a) ∧ O.phiY i (ref a) y ∈ O'.UY a}) :
    ∀ a b z j, AtlasInChart O.OY (O.Q 0 a b z) j → atlasCoord O.phiY (O.Q 0 a b z) j ∈ V j := by
  have hA := h2b_at hO; have hA' := h2b_at hO'; intro a b z j hj; rw [hV j]
  rcases ((h2b_ref_Q hRef).self_of_nhds a b z).1 with ⟨k, hk, hkS⟩
  have hS := h2b_same_trans hA (h2b_same_symm hA (h2b_in_coord hj)) (h2b_same_symm hA hkS)
  exact ⟨(hA.2.1 j _).2 (hA.2.2.2.2.1 _ j hj), k, hS.1, hS.2 ▸ (hA'.2.1 k _).2 (hA'.2.2.2.2.1 _ k hk)⟩
private lemma h2b_id_cover {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O)
    {V : ι → Set P9Pt} (hV : ∀ a b z i, AtlasInChart O.OY (O.Q 0 a b z) i → atlasCoord O.phiY (O.Q 0 a b z) i ∈ V i) :
    h4c2c_chartsCoverSky O 0 id V := fun a b z => by
  rcases (h2b_mod0 hO).2.2.2.1 a b z with ⟨j, h1, h2, hIn⟩; exact ⟨j, h1, h2, hIn, hV _ _ _ j hIn⟩
private lemma h2b_cont_c2p : Continuous (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2) := by
  unfold f1ContactToPhase; refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun k => ?_; fin_cases k <;> dsimp
    · exact (continuous_apply 0).comp continuous_fst
    · exact (continuous_apply 1).comp continuous_fst
    · exact (continuous_apply 4).comp continuous_fst
  · refine continuous_pi fun k => ?_; fin_cases k <;> dsimp
    · exact continuous_snd
    · exact continuous_snd.mul ((continuous_apply 2).comp continuous_fst)
    · exact continuous_snd.mul ((continuous_apply 3).comp continuous_fst)
private lemma h2b_cont_c2p1 : Continuous (fun y : P9Pt => f1ContactToPhase y 1) :=
  h2b_cont_c2p.comp (continuous_id.prodMk continuous_const)
private lemma h2b_p2c_c2p (y : P9Pt) {t : ℂ} (ht : t ≠ 0) : f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext k; fin_cases k <;> simp [f1PhaseToContact, f1ContactToPhase, ht]
private lemma h2b_symp_one_cont {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) :
    ContinuousOn (fun y => f1ContactSymplect (O.phiY i j) (O.cY i j) (f1ContactToPhase y 1)) (O.OY i j) := by
  have hEq : ∀ y, f1ContactSymplect (O.phiY i j) (O.cY i j) (f1ContactToPhase y 1) =
      f1ContactToPhase (O.phiY i j y) (O.cY i j y)⁻¹ := fun y => by
    unfold f1ContactSymplect; rw [h2b_p2c_c2p y one_ne_zero]; simp [f1ContactToPhase]
  simp_rw [hEq]
  exact h2b_cont_c2p.comp_continuousOn
    (((h2b_at hO).2.2.2.1 i j).continuousOn.prodMk
      (((h2b_cal hO).1.2.1.1.1 i j).continuousOn.inv₀ fun y hy => h2b_cY_ne_zero hO i j y hy))
private lemma h2b_c2p_p2c (q : F1PhasePt) (hq : q.2 0 ≠ 0) :
    q = ((f1ContactToPhase (f1PhaseToContact q) 1).1, (q.2 0) • (f1ContactToPhase (f1PhaseToContact q) 1).2) := by
  ext k <;> (fin_cases k <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])
private lemma h2b_conic_lift {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O)
    (i : ι) {S : Set F1PhasePt} (hSC : f1IsConic S) (q : F1PhasePt) (hq : q ∈ O.UOp i)
    (h1 : f1ContactToPhase (f1PhaseToContact q) 1 ∈ S) : q ∈ S := by
  have hnz : q.2 0 ≠ 0 := (hO.2.2.2.2.1 i).1 hq
  rw [h2b_c2p_p2c q hnz]; exact hSC _ h1 (q.2 0) hnz
private lemma h2b_symp_scale (φ : P9Pt → P9Pt) (c : P9Pt → ℂ) (q : F1PhasePt) {s : ℂ} (hs : s ≠ 0) :
    f1ContactSymplect φ c (q.1, s • q.2) = ((f1ContactSymplect φ c q).1, s • (f1ContactSymplect φ c q).2) := by
  have hP2cS : f1PhaseToContact (q.1, s • q.2) = f1PhaseToContact q := by
    funext k; fin_cases k <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hs]
  ext k <;> (fin_cases k <;> simp [f1ContactSymplect, f1ContactToPhase, hP2cS] <;> ring)
private lemma h2b_in_B_of_C {Lam : ℂ} {ι : Type} {mC mB : ℕ}
    {O : IndependentOperatorTuple ι} {O_B : IndependentOperatorTuple (Fin mB)} {O_C : IndependentOperatorTuple (Fin mC)}
    {rB : Fin mB → ι} {rC : Fin mC → ι} {pB : Fin mC → Fin mB}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hOB : IsIndependentOperatorObjectV2 Lam O_B)
    (hOC : IsIndependentOperatorObjectV2 Lam O_C) (hRefB : IsOpFiniteRefinementV2 O O_B rB)
    (hRefC : IsOpFiniteRefinementV2 O O_C rC)
    (hFullB : ∀ a b, O.OY (rB a) (rB b) ∩ O_B.UY a ∩ (O.phiY (rB a) (rB b)) ⁻¹' O_B.UY b ⊆ O_B.OY a b)
    (hCB : ∀ a, O_C.UY a ⊆ O.OY (rC a) (rB (pB a)) ∧ MapsTo (O.phiY (rC a) (rB (pB a))) (O_C.UY a) (O_B.UY (pB a))) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z u, AtlasInChart O_C.OY (O_C.Q x a b z) u →
      AtlasInChart O_B.OY (O_B.Q x a b z) (pB u) ∧
      atlasCoord O_B.phiY (O_B.Q x a b z) (pB u) = O.phiY (rC u) (rB (pB u)) (atlasCoord O_C.phiY (O_C.Q x a b z) u) := by
  have hA := h2b_at hO; have hAB := h2b_at hOB; have hAC := h2b_at hOC
  filter_upwards [h2b_ref_Q hRefB, h2b_ref_Q hRefC] with x hQB hQC a b z u hu
  rcases (hQB a b z).1 with ⟨v, hv, hvS⟩
  have huS := ((hQC a b z).2 u hu).1
  have huU : atlasCoord O_C.phiY (O_C.Q x a b z) u ∈ O_C.UY u := (hAC.2.1 u _).2 (hAC.2.2.2.2.1 _ u hu)
  have hvU : atlasCoord O_B.phiY (O_B.Q x a b z) v ∈ O_B.UY v := (hAB.2.1 v _).2 (hAB.2.2.2.2.1 _ v hv)
  have hSame := h2b_same_trans hA hvS (h2b_same_trans hA (h2b_same_symm hA huS)
    (⟨(hCB u).1 huU, rfl⟩ : AtlasSame O.OY O.phiY (rC u, atlasCoord O_C.phiY (O_C.Q x a b z) u)
      (rB (pB u), O.phiY (rC u) (rB (pB u)) (atlasCoord O_C.phiY (O_C.Q x a b z) u))))
  have hOvB : atlasCoord O_B.phiY (O_B.Q x a b z) v ∈ O_B.OY v (pB u) :=
    hFullB v (pB u) ⟨⟨hSame.1, hvU⟩, show O.phiY (rB v) (rB (pB u)) _ ∈ O_B.UY (pB u) from hSame.2 ▸ (hCB u).2 huU⟩
  have hT := hAB.2.2.2.2.2.2.1 (O_B.Q x a b z).1 v (pB u) (O_B.Q x a b z).2 hv hOvB
  exact ⟨hT.1, by show O_B.phiY _ (pB u) _ = _; rw [← hT.2]; exact (h2b_ref_phiY hRefB v (pB u) _ hOvB).1.trans hSame.2⟩
private lemma h2b_flat_of_anc {ι α₀ γ : Type} [Fintype α₀] [Fintype γ] {m : ℕ}
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple (Fin m)} {r : Fin m → ι}
    {old : H4OriginalRootAtEndpointV1 (α := α₀) O 0} {rs : MPt → Fin m → H3ModQ → Prop}
    {C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O') (fun _ => (0 : MPt)) rs}
    (hRef : IsOpFiniteRefinementV2 O O' r) (hAnc : j6eRefRootSliceAnchoredTo r old C) :
    C.flat 0 ((false, false), false) f1CalibratedConePt = O'.coneFrame 0 := by
  rcases hAnc with ⟨_, CsA, _, hA, _, hFl, _⟩
  rw [hFl 0, hA.2.2.2.1 0, h2b_ref_coneFrame hRef]; exact old.reference
private def h2b_reindex_atlas {ι α β : Type} [Fintype α] [Fintype β] {O : IndependentOperatorTuple ι} {x : MPt}
    {r : MPt → ι → H3ModQ → Prop} (N : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O) (fun _ : MPt => x) r)
    (e : β ≃ α) : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ : MPt => O) (fun _ : MPt => x) r where
  index := fun b => N.index (e b); X := fun b => N.X (e b); V := fun b => N.V (e b)
  open_base := fun b => N.open_base (e b); open_angle := fun b => N.open_angle (e b)
  standard := fun b => N.standard (e b); line := fun b => N.line (e b); lift := fun b => N.lift (e b)
  cover := fun s i q h => let ⟨a, ha⟩ := N.cover s i q h; ⟨e.symm a, by simpa using ha⟩
  flat := N.flat; flat_iso := fun s ⟨b, hb⟩ => N.flat_iso s ⟨e b, hb⟩
  square := fun b1 b2 => N.square (e b1) (e b2); angular := fun b1 b2 => N.angular (e b1) (e b2)
private lemma h2b_slit_reindex {ι α₁ α₂ : Type} [Fintype α₁] [Fintype α₂] {O : IndependentOperatorTuple ι} {x : MPt}
    {r : MPt → ι → H3ModQ → Prop} (N : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ : MPt => O) (fun _ : MPt => x) r)
    (e : α₂ ≃ α₁) (a : α₁) {i : ι} (hx : x ∈ N.X a) (hIdx : N.index a = i)
    (hx' : x ∈ (h2b_reindex_atlas N e).X (e.symm a)) (hIdx' : (h2b_reindex_atlas N e).index (e.symm a) = i)
    (I : F1ConeCoverIdx) (z : F1QuadricPt) (hp : h1RootOpMarkV1 I z ∈ h1SymbolCone (N.V a))
    (hp' : h1RootOpMarkV1 I z ∈ h1SymbolCone ((h2b_reindex_atlas N e).V (e.symm a)))
    (v : H1RootGermV1 O x i (h1RootOpMarkV1 I z)) :
    h1GermSlitReadV1 (h4SingleRootSliceLineV1 (h2b_reindex_atlas N e) hx' hIdx') x (Set.mem_singleton _)
      ((h2b_reindex_atlas N e).flat x) I z hp' v =
    h1GermSlitReadV1 (h4SingleRootSliceLineV1 N hx hIdx) x (Set.mem_singleton _) (N.flat x) I z hp v := by
  have hEq : e (e.symm a) = a := e.apply_symm_apply a
  cases hIdx; unfold h1GermSlitReadV1; congr 1
  have hGen : ∀ (b : α₁) (hb : b = a) (h1 : x ∈ N.X b) (h2 : N.index b = N.index a)
      (hp1 : h1RootOpMarkV1 I z ∈ h1SymbolCone (N.V b)),
      h1GermAngularReadV1 (h4SingleRootSliceLineV1 N h1 h2) x (Set.mem_singleton _) _ hp1 v =
      h1GermAngularReadV1 (h4SingleRootSliceLineV1 N hx rfl) x (Set.mem_singleton _) _ hp v := by rintro _ rfl _ _ _; rfl
  exact hGen (e (e.symm a)) hEq hx' hIdx' hp'
private lemma h2b_reindex_rooted {ι' κ' α₁ β₁ α₂ β₂ : Type} [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
    {Oa : IndependentOperatorTuple ι'} {Ob : IndependentOperatorTuple κ'} {c : OpPhysicalComparison ι' κ'}
    (hc0 : c.affHom.base 0 = 0) {ra : MPt → ι' → H3ModQ → Prop} {rb : MPt → MPt → κ' → H3ModQ → Prop}
    (Na : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ : MPt => Oa) (fun _ : MPt => (0 : MPt)) ra)
    (Nb : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ : MPt => Ob) (fun _ : MPt => (0 : MPt)) (rb 0))
    (ea : α₂ ≃ α₁) (eb : β₂ ≃ β₁)
    (hRoot : IsRootedOpPhysicalComparisonV1 Oa Ob 1 (fun _ => 1) id id c Na (hc0.symm ▸ Nb)) :
    IsRootedOpPhysicalComparisonV1 Oa Ob 1 (fun _ => 1) id id c
      (h2b_reindex_atlas Na ea) (hc0.symm ▸ h2b_reindex_atlas Nb eb) := by
  have hWin : ∀ (W : H4RootedPhysicalSliceWindowV1 (h := c.affHom) (k := c.kOp) Na (hc0.symm ▸ Nb)),
      ∃ W1 : H4RootedPhysicalSliceWindowV1 (h := c.affHom) (k := c.kOp)
          (h2b_reindex_atlas Na ea) (hc0.symm ▸ h2b_reindex_atlas Nb eb),
        W1.P = W.P ∧ W1.center = W.center ∧ W1.radius = W.radius ∧
        (h4GluedSliceWindowSlitMarkComparisonV1 W c.FMod → h4GluedSliceWindowSlitMarkComparisonV1 W1 c.FMod) := by
    intro W
    have hTProps : ∀ (z : MPt) (hz : z = 0) (t0 : β₁),
        let M1 : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => Ob) (fun _ => z) (rb z) := hz.symm ▸ Nb
        let M2 : H1SlitProjectiveCalibrationAtlasV1 (α := β₂) (fun _ => Ob) (fun _ => z) (rb z) := hz.symm ▸ h2b_reindex_atlas Nb eb
        M2.index (eb.symm t0) = M1.index t0 ∧ (z ∈ M2.X (eb.symm t0) ↔ z ∈ M1.X t0) ∧
        M2.V (eb.symm t0) = M1.V t0 ∧ M2.flat z = M1.flat z ∧
        ∀ (ht1 : z ∈ M1.X t0) (ht2 : z ∈ M2.X (eb.symm t0)) (j : κ') (hI1 : M1.index t0 = j) (hI2 : M2.index (eb.symm t0) = j)
          (I : F1ConeCoverIdx) (z0 : F1QuadricPt) (hp1 : h1RootOpMarkV1 I z0 ∈ h1SymbolCone (M1.V t0))
          (hp2 : h1RootOpMarkV1 I z0 ∈ h1SymbolCone (M2.V (eb.symm t0))) (v : H1RootGermV1 Ob z j (h1RootOpMarkV1 I z0)),
          h1GermSlitReadV1 (h4SingleRootSliceLineV1 M2 ht2 hI2) z (Set.mem_singleton _) (M2.flat z) I z0 hp2 v =
          h1GermSlitReadV1 (h4SingleRootSliceLineV1 M1 ht1 hI1) z (Set.mem_singleton _) (M1.flat z) I z0 hp1 v := by
      rintro _ rfl t0
      exact ⟨by show Nb.index (eb (eb.symm t0)) = _; rw [eb.apply_symm_apply],
        by show 0 ∈ Nb.X (eb (eb.symm t0)) ↔ _; rw [eb.apply_symm_apply],
        by show Nb.V (eb (eb.symm t0)) = _; rw [eb.apply_symm_apply], rfl,
        fun ht1 ht2 j hI1 hI2 I z0 hp1 hp2 v => h2b_slit_reindex Nb eb t0 ht1 hI1 ht2 hI2 I z0 hp1 hp2 v⟩
    rcases hTProps _ hc0 W.t with ⟨hTI, hTX, hTV, hTFl, hTSlit⟩
    let W1 : H4RootedPhysicalSliceWindowV1 (h := c.affHom) (k := c.kOp)
        (h2b_reindex_atlas Na ea) (hc0.symm ▸ h2b_reindex_atlas Nb eb) :=
      { P := W.P, s := ea.symm W.s, t := eb.symm W.t,
        source_index := by show Na.index (ea (ea.symm W.s)) = _; rw [ea.apply_symm_apply]; exact W.source_index,
        target_index := hTI.trans W.target_index,
        source_base := by show 0 ∈ Na.X (ea (ea.symm W.s)); rw [ea.apply_symm_apply]; exact W.source_base,
        target_base := hTX.mpr W.target_base, center := W.center, radius := W.radius,
        positive_radius := W.positive_radius, in_parent := W.in_parent, in_target := hTV.symm ▸ W.in_target,
        in_source := by show MapsTo _ _ (Na.V (ea (ea.symm W.s))); rw [ea.apply_symm_apply]; exact W.in_source }
    refine ⟨W1, rfl, rfl, rfl, fun hWs => ⟨fun q hq => ?_,
        fun q hq Vs Vt hVsO hVs hVtO hVt hM hMI Us Ut Ls Lt Is It zs zt hzs hzt hps hpt hs ht v => ?_⟩⟩
    · rcases hWs.1 q hq with ⟨Vs, Vt, Us, Ut, h1', h2', h3', h4', h5', h6', h7', h8', h9', h10'⟩
      exact ⟨Vs, Vt, Us, Ut, h1', h2', h3', h4',
        by show Vs ⊆ W.P.source ∩ Na.V (ea (ea.symm W.s)); rw [ea.apply_symm_apply]; exact h5',
        h6', h7', h8', h9', h10'⟩
    · have hVeq : (h2b_reindex_atlas Na ea).V (ea.symm W.s) = Na.V W.s := by show Na.V (ea (ea.symm W.s)) = _; rw [ea.apply_symm_apply]
      have hVs' : Vs ⊆ W.P.source ∩ Na.V W.s := hVeq ▸ hVs
      rcases hWs.2 q hq Vs Vt hVsO hVs' hVtO hVt hM hMI Us Ut Ls Lt Is It zs zt hzs hzt hps hpt hs ht v with ⟨hf', hE1, hE2⟩
      have hS_eq := h2b_slit_reindex Na ea W.s W.source_base W.source_index W1.source_base W1.source_index Is zs
        ⟨(hVs' hs.1).2, hs.2⟩ ⟨(hVs hs.1).2, hs.2⟩ (Quot.mk _ ⟨Us, _, Ls, hs, v⟩)
      have hT_eq := hTSlit W.target_base W1.target_base W.P.j W.target_index W1.target_index It zt
        ⟨W.in_target (hVt ht.1), ht.2⟩ ⟨W1.in_target (hVt ht.1), ht.2⟩
        (Quot.mk _ ⟨Ut, _, Lt, ht, ⟨c.FMod W.P.i W.P.j v.val, hf'⟩⟩)
      exact ⟨hf', by rw [hS_eq, hT_eq, hTFl]; exact hE1, by rw [hS_eq, hT_eq, hTFl]; exact hE2⟩
  rcases hRoot.2.2.2.2.2.2.2.2.2.2 with ⟨cov, hCov, hSl⟩
  let mapW := fun W => Classical.choose (hWin W)
  refine ⟨hRoot.1, hRoot.2.1, hRoot.2.2.1, hRoot.2.2.2.1, hRoot.2.2.2.2.1, hRoot.2.2.2.2.2.1,
    hRoot.2.2.2.2.2.2.1, hRoot.2.2.2.2.2.2.2.1, hRoot.2.2.2.2.2.2.2.2.1, hRoot.2.2.2.2.2.2.2.2.2.1,
    cov.image mapW, fun a b z => ?_, fun R hR => ?_⟩
  · rcases hCov a b z with ⟨W, hW, w, hw1, hw2⟩
    have hSp := Classical.choose_spec (hWin W)
    refine ⟨mapW W, Finset.mem_image_of_mem _ hW, w, hSp.1.symm ▸ hw1, ?_⟩
    change (![w.1, w.2] : H3ModQ) ∈ Metric.ball (mapW W).center (mapW W).radius
    rw [hSp.2.1, hSp.2.2.1]; exact hw2
  · rcases Finset.mem_image.mp hR with ⟨W, hW, rfl⟩
    exact (Classical.choose_spec (hWin W)).2.2.2 (hSl W hW)

/-! ### Section 2: Step 1 — Run `hCommLift.1` and Reindex `(Cs_C, Ct_C)` onto `Fin` -/

private lemma h2b_comm_lift_step
    (h57aff : T_5_7_affine_recognition_v1) (h57cal : T_5_7_calibrated_affine_equivalence_v1)
    (hAffComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hCommLift : T_h_4c2c_common_refinement_and_arrow_lift_v1)
    (hh2a1 : T_j_6e_h2a1_root_reanchor_v1)
    (Lam : ℂ) {ι κ α₀ β₀ γ₁ δ₁ γ₂ δ₂ : Type}
    [Fintype α₀] [Fintype β₀] [Fintype γ₁] [Fintype δ₁] [Fintype γ₂] [Fintype δ₂] {mA nA mB nB : ℕ}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (O1_A : IndependentOperatorTuple (Fin mA)) (O2_A : IndependentOperatorTuple (Fin nA))
    (O1_B : IndependentOperatorTuple (Fin mB)) (O2_B : IndependentOperatorTuple (Fin nB))
    (r1A : Fin mA → ι) (r2A : Fin nA → κ) (r1B : Fin mB → ι) (r2B : Fin nB → κ)
    (h_from1A : CalibratedAffineHom (Fin mA) ι) (h_to2A : CalibratedAffineHom κ (Fin nA))
    (h_from1B : CalibratedAffineHom (Fin mB) ι) (h_to2B : CalibratedAffineHom κ (Fin nB))
    (h1_O h2_O : CalibratedAffineHom ι κ)
    (c1 : OpPhysicalComparison (Fin mA) (Fin nA)) (c2 : OpPhysicalComparison (Fin mB) (Fin nB))
    (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0) (oldT : H4OriginalRootAtEndpointV1 (α := β₀) O2 0)
    {asrc : MPt → Fin mA → H3ModQ → Prop} {atgt : MPt → Fin nA → H3ModQ → Prop}
    {bsrc : MPt → Fin mB → H3ModQ → Prop} {btgt : MPt → Fin nB → H3ModQ → Prop}
    (A1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ => O1_A) (fun _ => (0 : MPt)) asrc)
    (A2 : H1SlitProjectiveCalibrationAtlasV1 (α := δ₁) (fun _ => O2_A) (fun _ => c1.affHom.base 0) atgt)
    (B1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ₂) (fun _ => O1_B) (fun _ => (0 : MPt)) bsrc)
    (B2 : H1SlitProjectiveCalibrationAtlasV1 (α := δ₂) (fun _ => O2_B) (fun _ => c2.affHom.base 0) btgt)
    (hc10 : c1.affHom.base 0 = 0) (hc20 : c2.affHom.base 0 = 0)
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1A : IsIndependentOperatorObjectV2 Lam O1_A) (hO2A : IsIndependentOperatorObjectV2 Lam O2_A)
    (hO1B : IsIndependentOperatorObjectV2 Lam O1_B) (hO2B : IsIndependentOperatorObjectV2 Lam O2_B)
    (hR1A : IsOpFiniteRefinementV2 O1 O1_A r1A) (hR2A : IsOpFiniteRefinementV2 O2 O2_A r2A)
    (hR1B : IsOpFiniteRefinementV2 O1 O1_B r1B) (hR2B : IsOpFiniteRefinementV2 O2 O2_B r2B)
    (hf1Ab : h_from1A.base = id) (hf1Av : h_from1A.Vsrc = O1_A.UY) (hf1Af : h_from1A.f = fun p => (r1A p.1, p.2))
    (hf1Ac : IsCalibratedAffineComparison (opToCalibratedAffine O1_A) (opToCalibratedAffine O1) h_from1A)
    (ht2Ab : h_to2A.base = id) (ht2Av : h_to2A.Vtgt = O2_A.UY) (ht2Af : h_to2A.fInv = fun p => (r2A p.1, p.2))
    (ht2Ac : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2_A) h_to2A)
    (hf1Bb : h_from1B.base = id) (hf1Bv : h_from1B.Vsrc = O1_B.UY) (hf1Bf : h_from1B.f = fun p => (r1B p.1, p.2))
    (hf1Bc : IsCalibratedAffineComparison (opToCalibratedAffine O1_B) (opToCalibratedAffine O1) h_from1B)
    (ht2Bb : h_to2B.base = id) (ht2Bv : h_to2B.Vtgt = O2_B.UY) (ht2Bf : h_to2B.fInv = fun p => (r2B p.1, p.2))
    (ht2Bc : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2_B) h_to2B)
    (hh1O : IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h1_O)
    (hh2O : IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h2_O)
    (hBaseEq : h1_O.base =ᶠ[𝓝 (0 : MPt)] h2_O.base)
    (hs1 : c1.spin = 1) (hs2 : c2.spin = 1)
    (hG1 : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_A) (opToCalibratedAffine O2_A)
      (c1.affHom, 1) (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1A h1_O) h_to2A, 1))
    (hG2 : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_B) (opToCalibratedAffine O2_B)
      (c2.affHom, 1) (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1B h2_O) h_to2B, 1))
    (hAncA1 : j6eRefRootSliceAnchoredTo r1A oldS A1) (hAncA2 : j6eRefRootSliceAnchoredTo r2A oldT (hc10 ▸ A2))
    (hAncB1 : j6eRefRootSliceAnchoredTo r1B oldS B1) (hAncB2 : j6eRefRootSliceAnchoredTo r2B oldT (hc20 ▸ B2))
    (hc1 : IsRootedOpPhysicalComparisonV1 O1_A O2_A 1 (fun _ => 1) id id c1 A1 A2)
    (hc2 : IsRootedOpPhysicalComparisonV1 O1_B O2_B 1 (fun _ => 1) id id c2 B1 B2) :
    ∃ (mC nC : ℕ)
      (O1_C : IndependentOperatorTuple (Fin mC)) (O2_C : IndependentOperatorTuple (Fin nC))
      (p1A : Fin mC → Fin mA) (p2A : Fin nC → Fin nA) (p1B : Fin mC → Fin mB) (p2B : Fin nC → Fin nB)
      (h_from1C : CalibratedAffineHom (Fin mC) ι) (h_to2C : CalibratedAffineHom κ (Fin nC))
      (c1_C c2_C : OpPhysicalComparison (Fin mC) (Fin nC))
      (h_to2B' : CalibratedAffineHom κ (Fin nB))
      (kSC kTC : ℕ)
      (Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kSC) (fun _ => O1_C) (fun _ => (0 : MPt))
        (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1_C.modDom 0 a))
      (Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kTC) (fun _ => O2_C) (fun _ => (0 : MPt))
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom 0 b))
      (h1C0 : c1_C.affHom.base 0 = 0) (h2C0 : c2_C.affHom.base 0 = 0),
      IsIndependentOperatorObjectV2 Lam O1_C ∧ IsIndependentOperatorObjectV2 Lam O2_C ∧
      IsOpFiniteRefinementV2 O1 O1_C (r1A ∘ p1A) ∧ IsOpFiniteRefinementV2 O2 O2_C (r2A ∘ p2A) ∧
      IsOpFiniteRefinementV2 O1_A O1_C p1A ∧ IsOpFiniteRefinementV2 O2_A O2_C p2A ∧
      (∀ a, O1_C.UY a ⊆ O1.OY (r1A (p1A a)) (r1B (p1B a)) ∧
        MapsTo (O1.phiY (r1A (p1A a)) (r1B (p1B a))) (O1_C.UY a) (O1_B.UY (p1B a))) ∧
      (∀ b, O2_C.UY b ⊆ O2.OY (r2A (p2A b)) (r2B (p2B b)) ∧
        MapsTo (O2.phiY (r2A (p2A b)) (r2B (p2B b))) (O2_C.UY b) (O2_B.UY (p2B b))) ∧
      h_from1C.base = id ∧ h_from1C.Vsrc = O1_C.UY ∧ h_from1C.f = (fun p => ((r1A ∘ p1A) p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O1_C) (opToCalibratedAffine O1) h_from1C ∧
      h_to2C.base = id ∧ h_to2C.Vtgt = O2_C.UY ∧ h_to2C.fInv = (fun p => ((r2A ∘ p2A) p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2_C) h_to2C ∧
      h_to2B'.base = id ∧ h_to2B'.Vtgt = O2_B.UY ∧ h_to2B'.fInv = (fun p => (r2B p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2_B) h_to2B' ∧
      (∀ a b z j, AtlasInChart O2.OY (O2.Q 0 a b z) j → atlasCoord O2.phiY (O2.Q 0 a b z) j ∈ h_to2B'.Vsrc j) ∧
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_B) (opToCalibratedAffine O2_B)
        (c2.affHom, 1) (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1B h2_O) h_to2B', 1) ∧
      c1_C.spin = 1 ∧ c2_C.spin = 1 ∧
      c1_C.affHom.base = c1.affHom.base ∧ c2_C.affHom.base = c2.affHom.base ∧
      (∀ a b, c1_C.kOp a b = c1.kOp (p1A a) (p2A b)) ∧
      (∀ a1 a2 b1 b2, c1_C.TOp a1 a2 b1 b2 = c1.TOp (p1A a1) (p1A a2) (p2A b1) (p2A b2)) ∧
      (∀ a b, c1_C.FMod a b = c1.FMod (p1A a) (p2A b)) ∧
      (∀ a b, c2_C.kOp a b = O2.phiOp (r2A (p2A b)) (r2B (p2B b)) ∘ c2.kOp (p1B a) (p2B b) ∘ O1.phiOp (r1B (p1B a)) (r1A (p1A a))) ∧
      (∀ a1 a2 b1 b2, c2_C.TOp a1 a2 b1 b2 = j6eChartChangeTOp O1 O2 c2
        (r1A (p1A a1)) (r1A (p1A a2)) (r1B (p1B a1)) (r1B (p1B a2))
        (r2A (p2A b1)) (r2A (p2A b2)) (r2B (p2B b1)) (r2B (p2B b2)) (p1B a1) (p1B a2) (p2B b1) (p2B b2)) ∧
      (∀ a b, c2_C.FMod a b = O2.tauMod 0 (r2A (p2A b)) (r2B (p2B b)) ∘ c2.FMod (p1B a) (p2B b) ∘ O1.tauMod 0 (r1B (p1B a)) (r1A (p1A a))) ∧
      IsRootedOpPhysicalComparisonV1 O1_C O2_C 1 (fun _ => 1) id id c1_C Cs_C (h1C0.symm ▸ Ct_C) ∧
      IsRootedOpPhysicalComparisonV1 O1_C O2_C 1 (fun _ => 1) id id c2_C Cs_C (h2C0.symm ▸ Ct_C) ∧
      OpPhysicalHomEquivV2 O1_C O2_C c1_C c2_C := by
  let C1 := opToCalibratedAffine O1; let C2 := opToCalibratedAffine O2
  rcases hh2a1.1 Lam O2 O2_A r2A hO2 hO2A hR2A (h2b_oy_full_of_to hO2 hO2A ht2Av ht2Af ht2Ac) with
    ⟨_, h_to2A', _, _, _, _, ht2A'b, ht2A'v, ht2A'f, ht2A'c, ht2A's⟩
  rcases hh2a1.1 Lam O2 O2_B r2B hO2 hO2B hR2B (h2b_oy_full_of_to hO2 hO2B ht2Bv ht2Bf ht2Bc) with
    ⟨_, h_to2B', _, _, _, _, ht2B'b, ht2B'v, ht2B'f, ht2B'c, ht2B's⟩
  have hCov2A' := h2b_to_vsrc_cov hO2 hO2A hR2A ht2A's
  have hCov2B' := h2b_to_vsrc_cov hO2 hO2B hR2B ht2B's
  have hCmp1A : IsCalibratedAffineComparison (opToCalibratedAffine O1_A) (opToCalibratedAffine O2_A)
      (h4CompAffHom C2 (h4CompAffHom C1 h_from1A h1_O) h_to2A) :=
    hAffComp Lam _ _ _ _ C2 _ _ h_to2A (h2b_cal hO1A) (h2b_cal hO2) (h2b_cal hO2A)
      (hAffComp Lam _ _ _ _ C1 C2 h_from1A h1_O (h2b_cal hO1A) (h2b_cal hO1) (h2b_cal hO2) hf1Ac hh1O) ht2Ac
  have hCmp1A' : IsCalibratedAffineComparison (opToCalibratedAffine O1_A) (opToCalibratedAffine O2_A)
      (h4CompAffHom C2 (h4CompAffHom C1 h_from1A h1_O) h_to2A') :=
    hAffComp Lam _ _ _ _ C2 _ _ h_to2A' (h2b_cal hO1A) (h2b_cal hO2) (h2b_cal hO2A)
      (hAffComp Lam _ _ _ _ C1 C2 h_from1A h1_O (h2b_cal hO1A) (h2b_cal hO1) (h2b_cal hO2) hf1Ac hh1O) ht2A'c
  have hCmp2B : IsCalibratedAffineComparison (opToCalibratedAffine O1_B) (opToCalibratedAffine O2_B)
      (h4CompAffHom C2 (h4CompAffHom C1 h_from1B h2_O) h_to2B) :=
    hAffComp Lam _ _ _ _ C2 _ _ h_to2B (h2b_cal hO1B) (h2b_cal hO2) (h2b_cal hO2B)
      (hAffComp Lam _ _ _ _ C1 C2 h_from1B h2_O (h2b_cal hO1B) (h2b_cal hO1) (h2b_cal hO2) hf1Bc hh2O) ht2Bc
  have hCmp2B' : IsCalibratedAffineComparison (opToCalibratedAffine O1_B) (opToCalibratedAffine O2_B)
      (h4CompAffHom C2 (h4CompAffHom C1 h_from1B h2_O) h_to2B') :=
    hAffComp Lam _ _ _ _ C2 _ _ h_to2B' (h2b_cal hO1B) (h2b_cal hO2) (h2b_cal hO2B)
      (hAffComp Lam _ _ _ _ C1 C2 h_from1B h2_O (h2b_cal hO1B) (h2b_cal hO1) (h2b_cal hO2) hf1Bc hh2O) ht2B'c
  have hG1' : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_A) (opToCalibratedAffine O2_A)
      (c1.affHom, 1) (h4CompAffHom C2 (h4CompAffHom C1 h_from1A h1_O) h_to2A', 1) :=
    ⟨hAffGerm.2.1.2.2 (h2b_cal hO1A) (h2b_cal hO2A) hCmp1A.2.2.2.2.2.1.1
      (fun i y j hy hIn => (hCmp1A'.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1) hG1.1
      (h2b_germ_eq_of_base h57aff h57cal (h2b_cal hO1A) (h2b_cal hO2A) hCmp1A hCmp1A'
        (Eventually.of_forall fun x => by change h_to2A.base _ = h_to2A'.base _; rw [ht2Ab, ht2A'b])), rfl⟩
  have hG2' : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_B) (opToCalibratedAffine O2_B)
      (c2.affHom, 1) (h4CompAffHom C2 (h4CompAffHom C1 h_from1B h2_O) h_to2B', 1) :=
    ⟨hAffGerm.2.1.2.2 (h2b_cal hO1B) (h2b_cal hO2B) hCmp2B.2.2.2.2.2.1.1
      (fun i y j hy hIn => (hCmp2B'.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1) hG2.1
      (h2b_germ_eq_of_base h57aff h57cal (h2b_cal hO1B) (h2b_cal hO2B) hCmp2B hCmp2B'
        (Eventually.of_forall fun x => by change h_to2B.base _ = h_to2B'.base _; rw [ht2Bb, ht2B'b])), rfl⟩
  rcases hAncA1 with ⟨hAs1, CsA, oldAS, hAncCsA, hIdxAS, hFlAS, hSameAS⟩
  rcases hAncA2 with ⟨hAt2, CtA0, oldAT, hAncCtA0, hIdxAT0, hFlAT0, hSameAT0⟩
  rcases hAncB1 with ⟨_, CsB, oldBS, hAncCsB, hIdxBS, hFlBS, hSameBS⟩
  rcases hAncB2 with ⟨_, CtB0, oldBT, hAncCtB0, hIdxBT0, hFlBT0, hSameBT0⟩
  have hEqO : CalibratedAffinePhysicalArrowGermEq C1 C2 (h1_O, c1.spin) (h2_O, c2.spin) :=
    ⟨h2b_germ_eq_of_base h57aff h57cal (h2b_cal hO1) (h2b_cal hO2) hh1O hh2O hBaseEq, hs1.trans hs2.symm⟩
  have hx10 : h1_O.base 0 = 0 := hh1O.2.1
  have hLift := by
    have hGen : ∀ (x2 : MPt) (hx : x2 = 0) (y1 y2 : MPt) (hy1 : y1 = 0) (hy2 : y2 = 0)
        (A2' : H1SlitProjectiveCalibrationAtlasV1 (α := δ₁) (fun _ => O2_A) (fun _ => y1) atgt)
        (B2' : H1SlitProjectiveCalibrationAtlasV1 (α := δ₂) (fun _ => O2_B) (fun _ => y2) btgt),
        h4AnchoredEndpointRootV1 (C := hx.symm ▸ oldT) r2A (hx.symm ▸ CtA0) ∧
        h4AnchoredEndpointRootV1 (C := hx.symm ▸ oldT) r2B (hx.symm ▸ CtB0) ∧
        ((∀ a, CtA0.index (oldAT a) = r2A ((hy1 ▸ A2').index a)) → ∀ a, (hx.symm ▸ CtA0).index (oldAT a) = r2A (A2'.index a)) ∧
        ((∀ a, CtB0.index (oldBT a) = r2B ((hy2 ▸ B2').index a)) → ∀ a, (hx.symm ▸ CtB0).index (oldBT a) = r2B (B2'.index a)) ∧
        ((∀ s, (hy1 ▸ A2').flat s = CtA0.flat 0) → ∀ s, A2'.flat s = (hx.symm ▸ CtA0).flat 0) ∧
        ((∀ s, (hy2 ▸ B2').flat s = CtB0.flat 0) → ∀ s, B2'.flat s = (hx.symm ▸ CtB0).flat 0) ∧
        (h4SameOriginalRootSliceV1 CtA0 (hy1 ▸ A2') oldAT → h4SameOriginalRootSliceV1 (hx.symm ▸ CtA0) A2' oldAT) ∧
        (h4SameOriginalRootSliceV1 CtB0 (hy2 ▸ B2') oldBT → h4SameOriginalRootSliceV1 (hx.symm ▸ CtB0) B2' oldBT) := by
      rintro _ rfl _ _ rfl rfl _ _
      exact ⟨hAncCtA0, hAncCtB0, id, id, id, id, id, id⟩
    have hP := hGen _ hx10 _ _ hc10 hc20 A2 B2
    exact hCommLift.1 (O1 := O1) (O2 := O2) (O1_A := O1_A) (O2_A := O2_A) (O1_B := O1_B) (O2_B := O2_B)
      (r1A := r1A) (r2A := r2A) (r1B := r1B) (r2B := r2B)
      (h_from1A := h_from1A) (h_to2A := h_to2A') (h_from1B := h_from1B) (h_to2B := h_to2B')
      (h1_O := h1_O) (h2_O := h2_O) (c1 := c1) (c2 := c2)
      oldS (hx10.symm ▸ oldT) CsA (hx10.symm ▸ CtA0) CsB (hx10.symm ▸ CtB0) A1 A2 B1 B2 oldAS oldAT oldBS oldBT
      hO1 hO2 hO1A hO2A hO1B hO2B (by rw [hx10]; exact h2b_sky0 hO2) (by rw [hx10]; exact h2b_clock0 hO2)
      hR1A hR2A hR1B hR2B (by rw [hx10]; exact h2b_sky0 hO2A) (by rw [hx10]; exact h2b_sky0 hO2B)
      (by rw [hx10]; exact h2b_near0 hR2A) (by rw [hx10]; exact h2b_near0 hR2B)
      hf1Ab hf1Av hf1Af hf1Ac ht2A'b ht2A'v ht2A'f ht2A'c (by rw [hx10]; exact hCov2A')
      hf1Bb hf1Bv hf1Bf hf1Bc ht2B'b ht2B'v ht2B'f ht2B'c (by rw [hx10]; exact hCov2B')
      (hs1.symm ▸ h2b_aff_to_phys hh1O) (hs2.symm ▸ h2b_aff_to_phys hh2O)
      (hs1.symm ▸ hG1') (hs2.symm ▸ hG2')
      hAncCsA hP.1 hAncCsB hP.2.1 hIdxAS (hP.2.2.1 hIdxAT0) hIdxBS (hP.2.2.2.1 hIdxBT0)
      hFlAS (hP.2.2.2.2.1 hFlAT0) hFlBS (hP.2.2.2.2.2.1 hFlBT0)
      hAs1 (by rw [hc10]; exact hAt2) hSameAS (hP.2.2.2.2.2.2.1 hSameAT0) hSameBS (hP.2.2.2.2.2.2.2 hSameBT0)
      hc1 hc2 hEqO
  rcases hLift with ⟨mC, nC, O1_C, O2_C, p1A, p2A, p1B, p2B, h_from1C, h_to2C, c1_C, c2_C, γC, δC, fγC, fδC, hL1⟩
  let _ : Fintype γC := fγC; let _ : Fintype δC := fδC
  rcases hL1 with ⟨Cs_C_raw, Ct_C_x2, _, _, h1C0_x2, h2C0_x2, hL2⟩
  have hL2b := hL2.2.2.2.2.2.2.2.2.2.2
  have hL3 := hL2b.2.2
  have hL4 := hL3.2.2.2.2.2.2.2.2.2
  have hL5 := hL4.2.2.2.2.2.2.2.2.2.2.2
  have h1C0 : c1_C.affHom.base 0 = 0 := h1C0_x2.trans hx10
  have h2C0 : c2_C.affHom.base 0 = 0 := h2C0_x2.trans hx10
  let Ct_C_0 : H1SlitProjectiveCalibrationAtlasV1 (α := δC) (fun _ => O2_C) (fun _ => (0 : MPt))
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom 0 b) := hx10 ▸ Ct_C_x2
  have hMk0 : ∀ (y : MPt) (hy : y = 0) (hyx : y = h1_O.base 0)
      (P : ∀ r : MPt → Fin nC → H3ModQ → Prop,
        H1SlitProjectiveCalibrationAtlasV1 (α := δC) (fun _ => O2_C) (fun _ => y) r → Prop),
      P (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom (h1_O.base 0) b) (hyx.symm ▸ Ct_C_x2) →
      P (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom y b) (hy.symm ▸ Ct_C_0) := by
    intro y hy hyx P
    have hGen : ∀ (x : MPt) (hx : x = 0) (hy' : y = x)
        (C : H1SlitProjectiveCalibrationAtlasV1 (α := δC) (fun _ => O2_C) (fun _ => x)
          (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom x b)),
        P (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom x b) (hy'.symm ▸ C) →
        P (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom y b) (hy.symm ▸ (hx ▸ C)) := by
      rintro _ rfl hy' C; subst hy'; exact id
    exact hGen _ hx10 hyx Ct_C_x2
  have hR1raw : IsRootedOpPhysicalComparisonV1 O1_C O2_C 1 (fun _ => 1) id id c1_C Cs_C_raw (h1C0.symm ▸ Ct_C_0) :=
    hMk0 _ h1C0 h1C0_x2 (fun _ C => IsRootedOpPhysicalComparisonV1 O1_C O2_C 1 (fun _ => 1) id id c1_C Cs_C_raw C) hL5.2.2.2.2.2.2.1
  have hR2raw : IsRootedOpPhysicalComparisonV1 O1_C O2_C 1 (fun _ => 1) id id c2_C Cs_C_raw (h2C0.symm ▸ Ct_C_0) :=
    hMk0 _ h2C0 h2C0_x2 (fun _ C => IsRootedOpPhysicalComparisonV1 O1_C O2_C 1 (fun _ => 1) id id c2_C Cs_C_raw C) hL5.2.2.2.2.2.2.2.1
  let eS : Fin (Fintype.card γC) ≃ γC := (Fintype.equivFin γC).symm
  let eT : Fin (Fintype.card δC) ≃ δC := (Fintype.equivFin δC).symm
  let Cs_C := h2b_reindex_atlas Cs_C_raw eS; let Ct_C := h2b_reindex_atlas Ct_C_0 eT
  have hR1 := h2b_reindex_rooted (rb := fun z _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom z b) h1C0 Cs_C_raw Ct_C_0 eS eT hR1raw
  have hR2 := h2b_reindex_rooted (rb := fun z _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom z b) h2C0 Cs_C_raw Ct_C_0 eS eT hR2raw
  refine ⟨mC, nC, O1_C, O2_C, p1A, p2A, p1B, p2B, h_from1C, h_to2C, c1_C, c2_C, h_to2B',
    Fintype.card γC, Fintype.card δC, Cs_C, Ct_C, h1C0, h2C0,
    hL2.1, hL2.2.1, hL2.2.2.1, hL2.2.2.2.1, hL2.2.2.2.2.1, hL2.2.2.2.2.2.1,
    hL2b.1, hL2b.2.1,
    hL3.1, hL3.2.1, hL3.2.2.1, hL3.2.2.2.1, hL3.2.2.2.2.1, hL3.2.2.2.2.2.1, hL3.2.2.2.2.2.2.1, hL3.2.2.2.2.2.2.2.1,
    ht2B'b, ht2B'v, ht2B'f, ht2B'c, hCov2B', hG2',
    hL4.2.2.2.2.2.1.trans hs1, hL5.1.trans hs2, hL4.2.2.2.2.2.2.1, hL5.2.1,
    hL4.2.2.2.2.2.2.2.1, hL4.2.2.2.2.2.2.2.2.1, hL4.2.2.2.2.2.2.2.2.2.1,
    hL5.2.2.1, hL5.2.2.2.1, ?_, hR1, hR2, hL5.2.2.2.2.2.2.2.2⟩
  intro a b; have h := hL5.2.2.2.2.1 a b; rwa [hx10] at h

/-! ### Section 3: Step 2 — Shrink `(O1_C, O2_C)` to `(O1_D, O2_D)` and Build Guarded Arrows + `W_tgt` -/

private lemma h2b_shrink_to_D
    (h57aff : T_5_7_affine_recognition_v1) (h57cal : T_5_7_calibrated_affine_equivalence_v1)
    (hChosen : T_h_4c2c_chosen_chart_restriction_v1)
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hConjAff : T_h_4c2c_conjugate_aff_hom_v1)
    (hh2a1 : T_j_6e_h2a1_root_reanchor_v1) (hh2b1 : T_j_6e_h2b1_id_restr_and_shadow_v1)
    {Lam : ℂ} {ι κ : Type} {mA nA mB nB mC nC kSC kTC γ₁ δ₁ γ₂ δ₂ : ℕ}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1_A : IndependentOperatorTuple (Fin mA)} {O2_A : IndependentOperatorTuple (Fin nA)}
    {O1_B : IndependentOperatorTuple (Fin mB)} {O2_B : IndependentOperatorTuple (Fin nB)}
    {O1_C : IndependentOperatorTuple (Fin mC)} {O2_C : IndependentOperatorTuple (Fin nC)}
    {r1A : Fin mA → ι} {r2A : Fin nA → κ} {r1B : Fin mB → ι} {r2B : Fin nB → κ}
    {p1A : Fin mC → Fin mA} {p2A : Fin nC → Fin nA} {p1B : Fin mC → Fin mB} {p2B : Fin nC → Fin nB}
    {h_from1B : CalibratedAffineHom (Fin mB) ι} {h_to2B' : CalibratedAffineHom κ (Fin nB)}
    {h_from1C : CalibratedAffineHom (Fin mC) ι} {h_to2C : CalibratedAffineHom κ (Fin nC)}
    {h2_O : CalibratedAffineHom ι κ}
    {c1 : OpPhysicalComparison (Fin mA) (Fin nA)} {c2 : OpPhysicalComparison (Fin mB) (Fin nB)}
    {c1_C c2_C : OpPhysicalComparison (Fin mC) (Fin nC)}
    {asrc : MPt → Fin mA → H3ModQ → Prop} {atgt : MPt → Fin nA → H3ModQ → Prop}
    {bsrc : MPt → Fin mB → H3ModQ → Prop} {btgt : MPt → Fin nB → H3ModQ → Prop}
    {A1 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin γ₁) (fun _ => O1_A) (fun _ => (0 : MPt)) asrc}
    {A2 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin δ₁) (fun _ => O2_A) (fun _ => c1.affHom.base 0) atgt}
    {B1 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin γ₂) (fun _ => O1_B) (fun _ => (0 : MPt)) bsrc}
    {B2 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin δ₂) (fun _ => O2_B) (fun _ => c2.affHom.base 0) btgt}
    {Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kSC) (fun _ => O1_C) (fun _ => (0 : MPt))
      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1_C.modDom 0 a)}
    {Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kTC) (fun _ => O2_C) (fun _ => (0 : MPt))
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom 0 b)}
    (hc10 : c1.affHom.base 0 = 0) (hc20 : c2.affHom.base 0 = 0)
    (h1C0 : c1_C.affHom.base 0 = 0) (h2C0 : c2_C.affHom.base 0 = 0)
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1A : IsIndependentOperatorObjectV2 Lam O1_A) (hO2A : IsIndependentOperatorObjectV2 Lam O2_A)
    (hO1B : IsIndependentOperatorObjectV2 Lam O1_B) (hO2B : IsIndependentOperatorObjectV2 Lam O2_B)
    (hO1C : IsIndependentOperatorObjectV2 Lam O1_C) (hO2C : IsIndependentOperatorObjectV2 Lam O2_C)
    (hR1A : IsOpFiniteRefinementV2 O1 O1_A r1A) (hR2A : IsOpFiniteRefinementV2 O2 O2_A r2A)
    (hR1B : IsOpFiniteRefinementV2 O1 O1_B r1B) (hR2B : IsOpFiniteRefinementV2 O2 O2_B r2B)
    (hR1C : IsOpFiniteRefinementV2 O1 O1_C (r1A ∘ p1A)) (hR2C : IsOpFiniteRefinementV2 O2 O2_C (r2A ∘ p2A))
    (hR1AC : IsOpFiniteRefinementV2 O1_A O1_C p1A) (hR2AC : IsOpFiniteRefinementV2 O2_A O2_C p2A)
    (hCB1 : ∀ a, O1_C.UY a ⊆ O1.OY (r1A (p1A a)) (r1B (p1B a)) ∧ MapsTo (O1.phiY (r1A (p1A a)) (r1B (p1B a))) (O1_C.UY a) (O1_B.UY (p1B a)))
    (hCB2 : ∀ b, O2_C.UY b ⊆ O2.OY (r2A (p2A b)) (r2B (p2B b)) ∧ MapsTo (O2.phiY (r2A (p2A b)) (r2B (p2B b))) (O2_C.UY b) (O2_B.UY (p2B b)))
    (hf1Bb : h_from1B.base = id) (hf1Bv : h_from1B.Vsrc = O1_B.UY) (hf1Bf : h_from1B.f = fun p => (r1B p.1, p.2))
    (hf1Bc : IsCalibratedAffineComparison (opToCalibratedAffine O1_B) (opToCalibratedAffine O1) h_from1B)
    (ht2B'b : h_to2B'.base = id) (ht2B'v : h_to2B'.Vtgt = O2_B.UY) (ht2B'f : h_to2B'.fInv = fun p => (r2B p.1, p.2))
    (ht2B'c : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2_B) h_to2B')
    (hCov2B' : ∀ a b z j, AtlasInChart O2.OY (O2.Q 0 a b z) j → atlasCoord O2.phiY (O2.Q 0 a b z) j ∈ h_to2B'.Vsrc j)
    (hf1Cv : h_from1C.Vsrc = O1_C.UY) (hf1Cf : h_from1C.f = fun p => ((r1A ∘ p1A) p.1, p.2))
    (hf1Cc : IsCalibratedAffineComparison (opToCalibratedAffine O1_C) (opToCalibratedAffine O1) h_from1C)
    (ht2Cv : h_to2C.Vtgt = O2_C.UY) (ht2Cf : h_to2C.fInv = fun p => ((r2A ∘ p2A) p.1, p.2))
    (ht2Cc : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2_C) h_to2C)
    (hh2O : IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h2_O)
    (hs1 : c1.spin = 1) (hs2 : c2.spin = 1) (hs1C : c1_C.spin = 1) (hs2C : c2_C.spin = 1)
    (hb1C : c1_C.affHom.base = c1.affHom.base) (hb2C : c2_C.affHom.base = c2.affHom.base)
    (hG2' : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_B) (opToCalibratedAffine O2_B)
      (c2.affHom, 1) (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1B h2_O) h_to2B', 1))
    (hc1 : IsRootedOpPhysicalComparisonV1 O1_A O2_A 1 (fun _ => 1) id id c1 A1 A2)
    (hc2 : IsRootedOpPhysicalComparisonV1 O1_B O2_B 1 (fun _ => 1) id id c2 B1 B2)
    (hc1C : IsRootedOpPhysicalComparisonV1 O1_C O2_C 1 (fun _ => 1) id id c1_C Cs_C (h1C0.symm ▸ Ct_C))
    (hc2C : IsRootedOpPhysicalComparisonV1 O1_C O2_C 1 (fun _ => 1) id id c2_C Cs_C (h2C0.symm ▸ Ct_C)) :
    ∃ (U1_D : Fin mC → Set P9Pt) (U2_D : Fin nC → Set P9Pt)
      (R1_D : H4C2cChosenRefinement Lam O1_C id U1_D) (R2_D : H4C2cChosenRefinement Lam O2_C id U2_D)
      (h1_good h2_good h1_C_D h2_C_D : CalibratedAffineHom (Fin mC) (Fin nC))
      (W_tgt1 W_tgt2 : Fin nC → Set P9Pt),
      let O1_D := R1_D.object; let O2_D := R2_D.object
      (∀ a, O1_D.UY a ⊆ c1_C.affHom.Vsrc a ∧ O1_D.UY a ⊆ c2_C.affHom.Vsrc a ∧ O1_D.UY a ⊆ c1.affHom.Vsrc (p1A a)) ∧
      (∀ a, O1_D.UY a ⊆ O1.OY (r1A (p1A a)) (r1B (p1B a)) ∧
        MapsTo (O1.phiY (r1A (p1A a)) (r1B (p1B a))) (O1_D.UY a) (O1_B.UY (p1B a))) ∧
      (∀ b, O2_D.UY b ⊆ O2.OY (r2A (p2A b)) (r2B (p2B b)) ∧
        MapsTo (O2.phiY (r2A (p2A b)) (r2B (p2B b))) (O2_D.UY b) (O2_B.UY (p2B b))) ∧
      (∀ a, O1_D.UOp a ⊆ O1.OOp (r1A (p1A a)) (r1B (p1B a))) ∧
      (∀ b, O2_D.UOp b ⊆ O2.OOp (r2A (p2A b)) (r2B (p2B b))) ∧
      (∀ a, IsOpen (h1_good.Vsrc a) ∧ IsOpen (h1_C_D.Vsrc a) ∧ IsOpen (h2_good.Vsrc a) ∧ IsOpen (h2_C_D.Vsrc a)) ∧
      (∀ a b z i, AtlasInChart O1_D.OY (O1_D.Q 0 a b z) i →
        atlasCoord O1_D.phiY (O1_D.Q 0 a b z) i ∈ h1_good.Vsrc i ∩ h1_C_D.Vsrc i ∩ h2_good.Vsrc i ∩ h2_C_D.Vsrc i) ∧
      (∀ b, IsOpen (W_tgt1 b) ∧ W_tgt1 b ⊆ h1_good.Vtgt b ∩ h1_C_D.Vtgt b) ∧
      (∀ b, IsOpen (W_tgt2 b) ∧ W_tgt2 b ⊆ h2_good.Vtgt b ∩ h2_C_D.Vtgt b) ∧
      (∀ a b z j, AtlasInChart O2_D.OY (O2_D.Q 0 a b z) j →
        atlasCoord O2_D.phiY (O2_D.Q 0 a b z) j ∈ W_tgt1 j ∩ W_tgt2 j) ∧
      (∀ a b, opCompDtgt O1_D O2_D h1_good a b ⊆ opCompDtgt O1_A O2_A c1.affHom (p1A a) (p2A b)) ∧
      (∀ a b, MapsTo (f1ContactSymplect (O2.phiY (r2A (p2A b)) (r2B (p2B b))) (O2.cY (r2A (p2A b)) (r2B (p2B b))))
          (opCompDtgt O1_D O2_D h2_good a b) (opCompDtgt O1_B O2_B c2.affHom (p1B a) (p2B b)) ∧
        MapsTo (opCompPhaseMap O1_B c2.affHom (p1B a) (p2B b) ∘
            f1ContactSymplect (O2.phiY (r2A (p2A b)) (r2B (p2B b))) (O2.cY (r2A (p2A b)) (r2B (p2B b))))
          (opCompDtgt O1_D O2_D h2_good a b) (O1.OOp (r1B (p1B a)) (r1A (p1A a)))) ∧
      (h1_C_D.base = c1_C.affHom.base ∧ (∀ a, h1_C_D.Vsrc a ⊆ O1_D.UY a ∩ c1_C.affHom.Vsrc a) ∧
        (∀ b, h1_C_D.Vtgt b ⊆ O2_D.UY b ∩ c1_C.affHom.Vtgt b) ∧
        (∀ b w, w ∈ h1_C_D.Vtgt b → AtlasSame O1_C.OY O1_C.phiY (c1_C.affHom.fInv (b, w)) (h1_C_D.fInv (b, w))) ∧
        (∀ p q, AtlasMapsTo O1_D.OY O1_D.phiY O2_D.OY O2_D.phiY h1_C_D.Vsrc h1_C_D.f p q →
          AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY c1_C.affHom.Vsrc c1_C.affHom.f p q) ∧
        (∀ a b, h1_C_D.unit a b = c1_C.affHom.unit a b) ∧
        IsCalibratedAffineComparison (opToCalibratedAffine O1_D) (opToCalibratedAffine O2_D) h1_C_D ∧
        (∀ a b z j, AtlasInChart O2_D.OY (O2_D.Q 0 a b z) j → atlasCoord O2_D.phiY (O2_D.Q 0 a b z) j ∈ h1_C_D.Vtgt j)) ∧
      (h2_C_D.base = c2_C.affHom.base ∧ (∀ a, h2_C_D.Vsrc a ⊆ O1_D.UY a ∩ c2_C.affHom.Vsrc a) ∧
        (∀ b, h2_C_D.Vtgt b ⊆ O2_D.UY b ∩ c2_C.affHom.Vtgt b) ∧
        (∀ b w, w ∈ h2_C_D.Vtgt b → AtlasSame O1_C.OY O1_C.phiY (c2_C.affHom.fInv (b, w)) (h2_C_D.fInv (b, w))) ∧
        (∀ p q, AtlasMapsTo O1_D.OY O1_D.phiY O2_D.OY O2_D.phiY h2_C_D.Vsrc h2_C_D.f p q →
          AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY c2_C.affHom.Vsrc c2_C.affHom.f p q) ∧
        (∀ a b, h2_C_D.unit a b = c2_C.affHom.unit a b) ∧
        IsCalibratedAffineComparison (opToCalibratedAffine O1_D) (opToCalibratedAffine O2_D) h2_C_D ∧
        (∀ a b z j, AtlasInChart O2_D.OY (O2_D.Q 0 a b z) j → atlasCoord O2_D.phiY (O2_D.Q 0 a b z) j ∈ h2_C_D.Vtgt j)) ∧
      (∀ i j w, w ∈ W_tgt1 j → AtlasInChart O1_D.OY (h1_C_D.fInv (j, w)) i →
        let y := atlasCoord O1_D.phiY (h1_C_D.fInv (j, w)) i
        y ∈ h1_good.Vsrc i → y ∈ h1_C_D.Vsrc i →
        AtlasInChart O1_D.OY (h1_good.fInv (j, w)) i ∧ atlasCoord O1_D.phiY (h1_good.fInv (j, w)) i = y ∧
        h1_good.unit i j y = h1_C_D.unit i j y) ∧
      (∀ i j w, w ∈ W_tgt2 j → AtlasInChart O1_D.OY (h2_C_D.fInv (j, w)) i →
        let y := atlasCoord O1_D.phiY (h2_C_D.fInv (j, w)) i
        y ∈ h2_good.Vsrc i → y ∈ h2_C_D.Vsrc i →
        AtlasInChart O1_D.OY (h2_good.fInv (j, w)) i ∧ atlasCoord O1_D.phiY (h2_good.fInv (j, w)) i = y ∧
        h2_good.unit i j y = h2_C_D.unit i j y) := by
  let r1C := r1A ∘ p1A; let r2C := r2A ∘ p2A
  have hAff1 := h2b_phys_to_aff hc10 (hs1 ▸ hc1.1); have hAff2 := h2b_phys_to_aff hc20 (hs2 ▸ hc2.1)
  have hAff1C := h2b_phys_to_aff h1C0 (hs1C ▸ hc1C.1); have hAff2C := h2b_phys_to_aff h2C0 (hs2C ▸ hc2C.1)
  have hFull1B := h2b_oy_full_of_from hO1 hO1B hf1Bv hf1Bf hf1Bc
  have hFull2B := h2b_oy_full_of_to hO2 hO2B ht2B'v ht2B'f ht2B'c
  have hIn1B := h2b_in_B_of_C hO1 hO1B hO1C hR1B hR1C hFull1B hCB1
  have hIn2B := h2b_in_B_of_C hO2 hO2B hO2C hR2B hR2C hFull2B hCB2
  let U1_D : Fin mC → Set P9Pt := fun a =>
    O1_C.UY a ∩ c1.affHom.Vsrc (p1A a) ∩ c1_C.affHom.Vsrc a ∩ c2_C.affHom.Vsrc a ∩
      (O1.phiY (r1C a) (r1B (p1B a))) ⁻¹' c2.affHom.Vsrc (p1B a) ∩
      (fun y => f1ContactToPhase y 1) ⁻¹' O1.OOp (r1C a) (r1B (p1B a)) ∩
      (fun y => f1ContactSymplect (O1.phiY (r1C a) (r1B (p1B a))) (O1.cY (r1C a) (r1B (p1B a))) (f1ContactToPhase y 1)) ⁻¹'
        O1_B.UOp (p1B a)
  let U2_D : Fin nC → Set P9Pt := fun b =>
    O2_C.UY b ∩
      (fun y => f1ContactToPhase y 1) ⁻¹' O2.OOp (r2C b) (r2B (p2B b)) ∩
      (fun y => f1ContactSymplect (O2.phiY (r2C b) (r2B (p2B b))) (O2.cY (r2C b) (r2B (p2B b))) (f1ContactToPhase y 1)) ⁻¹'
        O2_B.UOp (p2B b)
  have hU1O : ∀ a, IsOpen (U1_D a) := fun a => by
    have hO0 := ((((h2b_at hO1C).1 a).inter (hAff1.2.2.2.1.1 (p1A a)).1).inter (hAff1C.2.2.2.1.1 a).1).inter (hAff2C.2.2.2.1.1 a).1
    have hSub : O1_C.UY a ∩ c1.affHom.Vsrc (p1A a) ∩ c1_C.affHom.Vsrc a ∩ c2_C.affHom.Vsrc a ⊆ O1.OY (r1C a) (r1B (p1B a)) :=
      fun _ hy => (hCB1 a).1 hy.1.1.1
    have hO1' := (((h2b_at hO1).2.2.2.1 (r1C a) (r1B (p1B a))).continuousOn.mono hSub).isOpen_inter_preimage hO0 (hAff2.2.2.2.1.1 (p1B a)).1
    have hO2' := hO1'.inter ((hO1.1.2.1 (r1C a) (r1B (p1B a))).1.preimage h2b_cont_c2p1)
    exact ((h2b_symp_one_cont hO1 (r1C a) (r1B (p1B a))).mono (fun _ hy => hSub hy.1.1)).isOpen_inter_preimage hO2' (hO1B.1.1 (p1B a)).1
  have hU2O : ∀ b, IsOpen (U2_D b) := fun b => by
    have hO1' := ((h2b_at hO2C).1 b).inter ((hO2.1.2.1 (r2C b) (r2B (p2B b))).1.preimage h2b_cont_c2p1)
    exact ((h2b_symp_one_cont hO2 (r2C b) (r2B (p2B b))).mono (fun _ hy => (hCB2 b).1 hy.1)).isOpen_inter_preimage hO1' (hO2B.1.1 (p2B b)).1
  have hSky1 := (h2b_sky0 hO1).choose_spec.2.2.2 0 (mem_of_mem_nhds (h2b_sky0 hO1).choose_spec.1)
  have hSky1B := (h2b_sky0 hO1B).choose_spec.2.2.2 0 (mem_of_mem_nhds (h2b_sky0 hO1B).choose_spec.1)
  have hSky2 := (h2b_sky0 hO2).choose_spec.2.2.2 0 (mem_of_mem_nhds (h2b_sky0 hO2).choose_spec.1)
  have hSky2B := (h2b_sky0 hO2B).choose_spec.2.2.2 0 (mem_of_mem_nhds (h2b_sky0 hO2B).choose_spec.1)
  have hU1Cov : h4c2c_chartsCoverSky O1_C 0 id U1_D := h2b_id_cover hO1C fun a b z i hi => by
    have hAC := h2b_at hO1C; have hA1 := h2b_at hO1
    have hyU : atlasCoord O1_C.phiY (O1_C.Q 0 a b z) i ∈ O1_C.UY i := (hAC.2.1 i _).2 (hAC.2.2.2.2.1 _ i hi)
    have hSymA := h2b_same_symm (h2b_at hO1A) (((h2b_ref_Q hR1AC).self_of_nhds a b z).2 i hi).1
    have hSym1 := h2b_same_symm hA1 (((h2b_ref_Q hR1C).self_of_nhds a b z).2 i hi).1
    have hInB := hIn1B.self_of_nhds a b z i hi
    have hSymA_eq : atlasCoord O1_A.phiY (O1_A.Q 0 a b z) (p1A i) = atlasCoord O1_C.phiY (O1_C.Q 0 a b z) i := hSymA.2
    have hSym1_eq : atlasCoord O1.phiY (O1.Q 0 a b z) (r1C i) = atlasCoord O1_C.phiY (O1_C.Q 0 a b z) i := hSym1.2
    have hIn1B' : AtlasInChart O1.OY (O1.Q 0 a b z) (r1B (p1B i)) :=
      (h2b_same_trans hA1 hSym1 (⟨(hCB1 i).1 hyU, rfl⟩ : AtlasSame O1.OY O1.phiY (r1C i, atlasCoord O1_C.phiY (O1_C.Q 0 a b z) i)
        (r1B (p1B i), O1.phiY (r1C i) (r1B (p1B i)) (atlasCoord O1_C.phiY (O1_C.Q 0 a b z) i)))).1
    have hSympEq : f1ContactSymplect (O1.phiY (r1C i) (r1B (p1B i))) (O1.cY (r1C i) (r1B (p1B i)))
        (f1ContactToPhase (atlasCoord O1_C.phiY (O1_C.Q 0 a b z) i) 1) =
        f1ContactToPhase (atlasCoord O1_B.phiY (O1_B.Q 0 a b z) (p1B i))
          (O1.cY (r1C i) (r1B (p1B i)) (atlasCoord O1_C.phiY (O1_C.Q 0 a b z) i))⁻¹ := by
      unfold f1ContactSymplect; rw [h2b_p2c_c2p _ one_ne_zero, ← hInB.2]; simp [f1ContactToPhase]
    refine ⟨⟨⟨⟨⟨⟨hyU, hSymA_eq ▸ hc1.2.2.1 a b z (p1A i) hSymA.1⟩, hc1C.2.2.1 a b z i hi⟩,
      hc2C.2.2.1 a b z i hi⟩, ?_⟩, ?_⟩, ?_⟩
    · show O1.phiY (r1C i) (r1B (p1B i)) _ ∈ c2.affHom.Vsrc (p1B i); rw [← hInB.2]; exact hc2.2.2.1 a b z (p1B i) hInB.1
    · show f1ContactToPhase _ 1 ∈ O1.OOp (r1C i) (r1B (p1B i))
      rw [← hSym1_eq]; exact (hSky1.2.1 a b z 1 one_ne_zero).2.1 (r1C i) (r1B (p1B i)) hSym1.1 hIn1B'
    · show f1ContactSymplect _ _ (f1ContactToPhase _ 1) ∈ O1_B.UOp (p1B i)
      rw [hSympEq]; exact (hSky1B.2.1 a b z _ (inv_ne_zero (h2b_cY_ne_zero hO1 _ _ _ ((hCB1 i).1 hyU)))).1 (p1B i) hInB.1
  have hU2Cov : h4c2c_chartsCoverSky O2_C 0 id U2_D := h2b_id_cover hO2C fun a b z j hj => by
    have hAC := h2b_at hO2C; have hA2 := h2b_at hO2
    have hyU : atlasCoord O2_C.phiY (O2_C.Q 0 a b z) j ∈ O2_C.UY j := (hAC.2.1 j _).2 (hAC.2.2.2.2.1 _ j hj)
    have hSym2 := h2b_same_symm hA2 (((h2b_ref_Q hR2C).self_of_nhds a b z).2 j hj).1
    have hInB := hIn2B.self_of_nhds a b z j hj
    have hSym2_eq : atlasCoord O2.phiY (O2.Q 0 a b z) (r2C j) = atlasCoord O2_C.phiY (O2_C.Q 0 a b z) j := hSym2.2
    have hIn2B' : AtlasInChart O2.OY (O2.Q 0 a b z) (r2B (p2B j)) :=
      (h2b_same_trans hA2 hSym2 (⟨(hCB2 j).1 hyU, rfl⟩ : AtlasSame O2.OY O2.phiY (r2C j, atlasCoord O2_C.phiY (O2_C.Q 0 a b z) j)
        (r2B (p2B j), O2.phiY (r2C j) (r2B (p2B j)) (atlasCoord O2_C.phiY (O2_C.Q 0 a b z) j)))).1
    have hSympEq : f1ContactSymplect (O2.phiY (r2C j) (r2B (p2B j))) (O2.cY (r2C j) (r2B (p2B j)))
        (f1ContactToPhase (atlasCoord O2_C.phiY (O2_C.Q 0 a b z) j) 1) =
        f1ContactToPhase (atlasCoord O2_B.phiY (O2_B.Q 0 a b z) (p2B j))
          (O2.cY (r2C j) (r2B (p2B j)) (atlasCoord O2_C.phiY (O2_C.Q 0 a b z) j))⁻¹ := by
      unfold f1ContactSymplect; rw [h2b_p2c_c2p _ one_ne_zero, ← hInB.2]; simp [f1ContactToPhase]
    refine ⟨⟨hyU, ?_⟩, ?_⟩
    · show f1ContactToPhase _ 1 ∈ O2.OOp (r2C j) (r2B (p2B j))
      rw [← hSym2_eq]; exact (hSky2.2.1 a b z 1 one_ne_zero).2.1 (r2C j) (r2B (p2B j)) hSym2.1 hIn2B'
    · show f1ContactSymplect _ _ (f1ContactToPhase _ 1) ∈ O2_B.UOp (p2B j)
      rw [hSympEq]; exact (hSky2B.2.1 a b z _ (inv_ne_zero (h2b_cY_ne_zero hO2 _ _ _ ((hCB2 j).1 hyU)))).1 (p2B j) hInB.1
  let R1_D := Classical.choice (hChosen Lam (Fin mC) mC O1_C id U1_D hO1C hU1O (fun a _ hy => hy.1.1.1.1.1.1) hU1Cov)
  let R2_D := Classical.choice (hChosen Lam (Fin nC) nC O2_C id U2_D hO2C hU2O (fun b _ hy => hy.1.1) hU2Cov)
  let O1_D := R1_D.object; let O2_D := R2_D.object
  have hR1D_O : IsOpFiniteRefinementV2 O1 O1_D r1C := hAffGerm.1 (r2 := id) hO1 hO1C R1_D.independent hR1C R1_D.finite
  have hR2D_O : IsOpFiniteRefinementV2 O2 O2_D r2C := hAffGerm.1 (r2 := id) hO2 hO2C R2_D.independent hR2C R2_D.finite
  have hR1D_A : IsOpFiniteRefinementV2 O1_A O1_D p1A := hAffGerm.1 (r2 := id) hO1A hO1C R1_D.independent hR1AC R1_D.finite
  have hR2D_A : IsOpFiniteRefinementV2 O2_A O2_D p2A := hAffGerm.1 (r2 := id) hO2A hO2C R2_D.independent hR2AC R2_D.finite
  have hFull1D_C := h2b_oy_full_of_from hO1C R1_D.independent (R1_D.fromSrc.trans R1_D.chart.symm) R1_D.fromMap R1_D.backward
  have hFull2D_C := h2b_oy_full_of_from hO2C R2_D.independent (R2_D.fromSrc.trans R2_D.chart.symm) R2_D.fromMap R2_D.backward
  have hFull1D_O := h2b_oy_full_comp hR1C R1_D.finite (h2b_oy_full_of_from hO1 hO1C hf1Cv hf1Cf hf1Cc) hFull1D_C
  have hFull2D_O := h2b_oy_full_comp hR2C R2_D.finite (h2b_oy_full_of_to hO2 hO2C ht2Cv ht2Cf ht2Cc) hFull2D_C
  rcases hh2a1.1 Lam O1 O1_D r1C hO1 R1_D.independent hR1D_O hFull1D_O with ⟨hf1DO, _, hf1DOb, hf1DOv, hf1DOf, hf1DOc, _, _, _, _, _⟩
  rcases hh2a1.1 Lam O2 O2_D r2C hO2 R2_D.independent hR2D_O hFull2D_O with ⟨_, ht2DO, _, _, _, _, ht2DOb, ht2DOv, ht2DOf, ht2DOc, ht2DOs⟩
  rcases hh2a1.1 Lam O1_A O1_D p1A hO1A R1_D.independent hR1D_A (h2b_oy_full_mid hR1A hFull1D_O) with ⟨hf1DA, _, hf1DAb, hf1DAv, hf1DAf, hf1DAc, _, _, _, _, _⟩
  rcases hh2a1.1 Lam O2_A O2_D p2A hO2A R2_D.independent hR2D_A (h2b_oy_full_mid hR2A hFull2D_O) with ⟨_, ht2DA, _, _, _, _, ht2DAb, ht2DAv, ht2DAf, ht2DAc, ht2DAs⟩
  have hCov2DC := h2b_to_vsrc_cov (V := R2_D.toHom.Vsrc) hO2C R2_D.independent R2_D.finite (by intro j; rw [R2_D.toSrc, R2_D.chart])
  have hCov2DA := h2b_to_vsrc_cov hO2A R2_D.independent hR2D_A ht2DAs
  have hCov2DO := h2b_to_vsrc_cov hO2 R2_D.independent hR2D_O ht2DOs
  have h1_good_ex := hAffGerm.2.2.2.2.2.2 hO1A hO2A R1_D.independent R2_D.independent hR1D_A hR2D_A
    (by rw [hc10]; exact h2b_sky0 hO2A) (h2b_sky0 R1_D.independent) (by rw [hc10]; exact h2b_sky0 R2_D.independent)
    (h2b_near0 hR1D_A) (by rw [hc10]; exact h2b_near0 hR2D_A)
    hf1DAb hf1DAv hf1DAf hf1DAc ht2DAb ht2DAv ht2DAf ht2DAc (by rw [hc10]; exact hCov2DA)
    (hs1 ▸ hc1.1) hc1.2.2.1 (fun a b z j hj => (hc1.2.2.2.1 a b z j hj).1)
    (by rw [hc10]; exact h2b_finv_sky h57aff (h2b_cal hO1A) (h2b_cal hO2A) hAff1)
  rcases h1_good_ex with ⟨h1_good, h1gb, h1gVs, h1gVt, _, h1gfI, _, h1gU, h1gArr, h1gCS, h1gCT, _⟩
  have h1CD_ex := hAffGerm.2.2.2.2.2.2 hO1C hO2C R1_D.independent R2_D.independent R1_D.finite R2_D.finite
    (by rw [h1C0]; exact h2b_sky0 hO2C) (h2b_sky0 R1_D.independent) (by rw [h1C0]; exact h2b_sky0 R2_D.independent)
    (h2b_near0 R1_D.finite) (by rw [h1C0]; exact h2b_near0 R2_D.finite)
    R1_D.fromBase (R1_D.fromSrc.trans R1_D.chart.symm) R1_D.fromMap R1_D.backward
    R2_D.toBase (R2_D.toTgt.trans R2_D.chart.symm) R2_D.toInv R2_D.forward (by rw [h1C0]; exact hCov2DC)
    (hs1C ▸ hc1C.1) hc1C.2.2.1 (fun a b z j hj => (hc1C.2.2.2.1 a b z j hj).1)
    (by rw [h1C0]; exact h2b_finv_sky h57aff (h2b_cal hO1C) (h2b_cal hO2C) hAff1C)
  rcases h1CD_ex with ⟨h1_C_D, h1CDb, h1CDVs, h1CDVt, _, h1CDfI, h1CDMp, h1CDU, h1CDArr, h1CDCS, h1CDCT, _⟩
  have h2CD_ex := hAffGerm.2.2.2.2.2.2 hO1C hO2C R1_D.independent R2_D.independent R1_D.finite R2_D.finite
    (by rw [h2C0]; exact h2b_sky0 hO2C) (h2b_sky0 R1_D.independent) (by rw [h2C0]; exact h2b_sky0 R2_D.independent)
    (h2b_near0 R1_D.finite) (by rw [h2C0]; exact h2b_near0 R2_D.finite)
    R1_D.fromBase (R1_D.fromSrc.trans R1_D.chart.symm) R1_D.fromMap R1_D.backward
    R2_D.toBase (R2_D.toTgt.trans R2_D.chart.symm) R2_D.toInv R2_D.forward (by rw [h2C0]; exact hCov2DC)
    (hs2C ▸ hc2C.1) hc2C.2.2.1 (fun a b z j hj => (hc2C.2.2.2.1 a b z j hj).1)
    (by rw [h2C0]; exact h2b_finv_sky h57aff (h2b_cal hO1C) (h2b_cal hO2C) hAff2C)
  rcases h2CD_ex with ⟨h2_C_D, h2CDb, h2CDVs, h2CDVt, _, h2CDfI, h2CDMp, h2CDU, h2CDArr, h2CDCS, h2CDCT, _⟩
  have hU1D_OOp : ∀ a, O1_D.UOp a ⊆ O1.OOp (r1C a) (r1B (p1B a)) ∧
      MapsTo (f1ContactSymplect (O1.phiY (r1C a) (r1B (p1B a))) (O1.cY (r1C a) (r1B (p1B a)))) (O1_D.UOp a) (O1_B.UOp (p1B a)) := by
    intro a; refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · have hqD : f1PhaseToContact q ∈ U1_D a := (R1_D.phase a ▸ hq).2
      exact h2b_conic_lift R1_D.independent a (hO1.1.2.1 _ _).2.1 q hq hqD.1.2
    · have hqD : f1PhaseToContact q ∈ U1_D a := (R1_D.phase a ▸ hq).2
      have hnz : q.2 0 ≠ 0 := (R1_D.independent.2.2.2.2.1 a).1 hq
      rw [h2b_c2p_p2c q hnz, h2b_symp_scale _ _ _ hnz]; exact (hO1B.1.1 (p1B a)).2 _ hqD.2 (q.2 0) hnz
  have hU2D_OOp : ∀ b, O2_D.UOp b ⊆ O2.OOp (r2C b) (r2B (p2B b)) ∧
      MapsTo (f1ContactSymplect (O2.phiY (r2C b) (r2B (p2B b))) (O2.cY (r2C b) (r2B (p2B b)))) (O2_D.UOp b) (O2_B.UOp (p2B b)) := by
    intro b; refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · have hqD : f1PhaseToContact q ∈ U2_D b := (R2_D.phase b ▸ hq).2
      exact h2b_conic_lift R2_D.independent b (hO2.1.2.1 _ _).2.1 q hq hqD.1.2
    · have hqD : f1PhaseToContact q ∈ U2_D b := (R2_D.phase b ▸ hq).2
      have hnz : q.2 0 ≠ 0 := (R2_D.independent.2.2.2.2.1 b).1 hq
      rw [h2b_c2p_p2c q hnz, h2b_symp_scale _ _ _ hnz]; exact (hO2B.1.1 (p2B b)).2 _ hqD.2 (q.2 0) hnz
  have hCB1D : ∀ a, O1_D.UY a ⊆ O1.OY (r1C a) (r1B (p1B a)) ∧
      MapsTo (O1.phiY (r1C a) (r1B (p1B a))) (O1_D.UY a) (O1_B.UY (p1B a) ∩ c2.affHom.Vsrc (p1B a)) := fun a =>
    ⟨fun _ hy => (hCB1 a).1 ((R1_D.finite.1 a).2.1 hy),
     fun _ hy => ⟨(hCB1 a).2 ((R1_D.finite.1 a).2.1 hy), (R1_D.chart ▸ hy).1.1.2⟩⟩
  have hCB2D : ∀ b, O2_D.UY b ⊆ O2.OY (r2C b) (r2B (p2B b)) ∧
      MapsTo (O2.phiY (r2C b) (r2B (p2B b))) (O2_D.UY b) (O2_B.UY (p2B b)) := fun b =>
    ⟨fun _ hy => (hCB2 b).1 ((R2_D.finite.1 b).2.1 hy), fun _ hy => (hCB2 b).2 ((R2_D.finite.1 b).2.1 hy)⟩
  have h2_good_ex := hConjAff hO1 hO2 hO1B hO2B R1_D.independent R2_D.independent hR1B hR2B hR1D_O hR2D_O
    (by rw [hc20]; exact h2b_sky0 hO2) (by rw [hc20]; exact h2b_sky0 hO2B) (by rw [hc20]; exact h2b_sky0 R2_D.independent)
    (by rw [hc20]; exact h2b_near0 hR2B) (by rw [hc20]; exact h2b_near0 hR2D_O) (by rw [hc20]; exact h2b_clock0 hO2)
    hf1Bb hf1Bv hf1Bf hf1Bc ht2B'b ht2B'v ht2B'f ht2B'c (by rw [hc20]; exact hCov2B')
    hf1DOb hf1DOv hf1DOf hf1DOc ht2DOb ht2DOv ht2DOf ht2DOc (by rw [hc20]; exact hCov2DO)
    (hs2.symm ▸ h2b_aff_to_phys hh2O) hc2.1 (hs2.symm ▸ hG2')
    (by rw [hc20]; exact h2b_finv_sky h57aff (h2b_cal hO1B) (h2b_cal hO2B) hAff2)
    hCB1D hCB2D
    ((h2b_in_B_of_C hO1 hO1B R1_D.independent hR1B hR1D_O hFull1B (fun a => ⟨(hCB1D a).1, fun _ hy => ((hCB1D a).2 hy).1⟩)).mono
      fun _ hx a b z u hu => (hx a b z u hu).1)
    (by rw [hc20]; exact (h2b_in_B_of_C hO2 hO2B R2_D.independent hR2B hR2D_O hFull2B hCB2D).mono fun _ hx a b z v hv => (hx a b z v hv).1)
    (fun a b z j hj => (hc2.2.2.2.1 a b z j hj).1) hU1D_OOp hU2D_OOp
  rcases h2_good_ex with ⟨h2_good, h2gb, h2gArr, h2gCS, h2gCT, _, _, h2gPh, _⟩
  have h1gAff := h2b_phys_to_aff ((congrFun h1gb 0).trans hc10) h1gArr
  have h2gAff := h2b_phys_to_aff ((congrFun h2gb 0).trans hc20) (hs2 ▸ h2gArr)
  have h1CDAff := h2b_phys_to_aff ((congrFun h1CDb 0).trans h1C0) h1CDArr
  have h2CDAff := h2b_phys_to_aff ((congrFun h2CDb 0).trans h2C0) h2CDArr
  have h1CT0 : ∀ a b z j, AtlasInChart O2_D.OY (O2_D.Q 0 a b z) j → atlasCoord O2_D.phiY (O2_D.Q 0 a b z) j ∈ h1_good.Vtgt j :=
    fun a b z j hj => by have h := h1gCT a b z j (by rwa [hc10]); rwa [hc10] at h
  have h2CT0 : ∀ a b z j, AtlasInChart O2_D.OY (O2_D.Q 0 a b z) j → atlasCoord O2_D.phiY (O2_D.Q 0 a b z) j ∈ h2_good.Vtgt j :=
    fun a b z j hj => by have h := h2gCT a b z j (by rwa [hc20]); rwa [hc20] at h
  have h1CDCT0 : ∀ a b z j, AtlasInChart O2_D.OY (O2_D.Q 0 a b z) j → atlasCoord O2_D.phiY (O2_D.Q 0 a b z) j ∈ h1_C_D.Vtgt j :=
    fun a b z j hj => by have h := h1CDCT a b z j (by rwa [h1C0]); rwa [h1C0] at h
  have h2CDCT0 : ∀ a b z j, AtlasInChart O2_D.OY (O2_D.Q 0 a b z) j → atlasCoord O2_D.phiY (O2_D.Q 0 a b z) j ∈ h2_C_D.Vtgt j :=
    fun a b z j hj => by have h := h2CDCT a b z j (by rwa [h2C0]); rwa [h2C0] at h
  rcases hh2b1.1 R1_D.independent R2_D.independent h1gAff h1CDAff h1CT0 h1CDCT0
      (h2b_germ_eq_of_base h57aff h57cal (h2b_cal R1_D.independent) (h2b_cal R2_D.independent) h1gAff h1CDAff
        (Eventually.of_forall fun x => by rw [h1gb, h1CDb, hb1C])) with ⟨W_tgt1, hWt1O, hWt1Cov, hWt1Eq⟩
  rcases hh2b1.1 R1_D.independent R2_D.independent h2gAff h2CDAff h2CT0 h2CDCT0
      (h2b_germ_eq_of_base h57aff h57cal (h2b_cal R1_D.independent) (h2b_cal R2_D.independent) h2gAff h2CDAff
        (Eventually.of_forall fun x => by rw [h2gb, h2CDb, hb2C])) with ⟨W_tgt2, hWt2O, hWt2Cov, hWt2Eq⟩
  refine ⟨U1_D, U2_D, R1_D, R2_D, h1_good, h2_good, h1_C_D, h2_C_D, W_tgt1, W_tgt2,
    fun a => ⟨fun _ hy => (R1_D.chart ▸ hy).1.1.1.1.2, fun _ hy => (R1_D.chart ▸ hy).1.1.1.2, fun _ hy => (R1_D.chart ▸ hy).1.1.1.1.1.2⟩,
    fun a => ⟨(hCB1D a).1, fun _ hy => ((hCB1D a).2 hy).1⟩, hCB2D,
    fun a => (hU1D_OOp a).1, fun b => (hU2D_OOp b).1,
    fun a => ⟨(h1gAff.2.2.2.1.1 a).1, (h1CDAff.2.2.2.1.1 a).1, (h2gAff.2.2.2.1.1 a).1, (h2CDAff.2.2.2.1.1 a).1⟩,
    fun a b z i hi => ⟨⟨⟨h1gCS a b z i hi, h1CDCS a b z i hi⟩, h2gCS a b z i hi⟩, h2CDCS a b z i hi⟩,
    hWt1O, hWt2O, fun a b z j hj => ⟨hWt1Cov a b z j hj, hWt2Cov a b z j hj⟩, ?_, ?_,
    ⟨h1CDb, h1CDVs, h1CDVt, fun b w hw => h1CDfI b w hw, fun p q hM => h1CDMp p q hM, h1CDU, h1CDAff, h1CDCT0⟩,
    ⟨h2CDb, h2CDVs, h2CDVt, fun b w hw => h2CDfI b w hw, fun p q hM => h2CDMp p q hM, h2CDU, h2CDAff, h2CDCT0⟩,
    hWt1Eq, hWt2Eq⟩
  · intro a b q hq
    have hA1A := h2b_at hO1A
    have hInA : AtlasInChart O1_A.OY (p1A (h1_good.fInv (b, f1PhaseToContact q)).1, (h1_good.fInv (b, f1PhaseToContact q)).2) (p1A a) :=
      (hR1D_A.2.1 _ a).1 hq.2.2.1
    have hCoordA : atlasCoord O1_D.phiY (h1_good.fInv (b, f1PhaseToContact q)) a =
        atlasCoord O1_A.phiY (p1A (h1_good.fInv (b, f1PhaseToContact q)).1, (h1_good.fInv (b, f1PhaseToContact q)).2) (p1A a) :=
      (h2b_ref_phiY hR1D_A _ a _ hq.2.2.1).1
    have hSame := h2b_same_trans hA1A (h1gfI b _ hq.2.1) (h2b_in_coord hInA)
    have hSameEq : atlasCoord O1_A.phiY (c1.affHom.fInv (p2A b, f1PhaseToContact q)) (p1A a) =
        atlasCoord O1_A.phiY (p1A (h1_good.fInv (b, f1PhaseToContact q)).1, (h1_good.fInv (b, f1PhaseToContact q)).2) (p1A a) := hSame.2
    have hPhEq : opCompPhaseMap O1_A c1.affHom (p1A a) (p2A b) q = opCompPhaseMap O1_D h1_good a b q := by
      unfold opCompPhaseMap; dsimp only; rw [hSameEq, ← hCoordA, h1gU]
    exact ⟨(hR2D_A.1 b).2.2 hq.1, (h1gVt b hq.2.1).2, hSame.1, hPhEq.symm ▸ (hR1D_A.1 a).2.2 hq.2.2.2⟩
  · intro a b; refine ⟨(h2gPh a b).1, fun q hq => ?_⟩
    show opCompPhaseMap O1_B c2.affHom (p1B a) (p2B b)
      (f1ContactSymplect (O2.phiY (r2C b) (r2B (p2B b))) (O2.cY (r2C b) (r2B (p2B b))) q) ∈ O1.OOp (r1B (p1B a)) (r1C a)
    rw [((h2gPh a b).2 q hq).1]
    exact (hO1.2.2.2.2.2.1 (r1C a) (r1B (p1B a))).2 ((hU1D_OOp a).1 hq.2.2.2)


/-! ### Section 4: Main Theorem -/

theorem S_j_6e_h2b2_comm_lift_and_shrink_v1_v1
    (h57aff : T_5_7_affine_recognition_v1)
    (h57cal : T_5_7_calibrated_affine_equivalence_v1)
    (hChosen : T_h_4c2c_chosen_chart_restriction_v1)
    (hAffComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hConjAff : T_h_4c2c_conjugate_aff_hom_v1)
    (hCommLift : T_h_4c2c_common_refinement_and_arrow_lift_v1)
    (hh2a1 : T_j_6e_h2a1_root_reanchor_v1)
    (hh2b1 : T_j_6e_h2b1_id_restr_and_shadow_v1) :
    T_j_6e_h2b2_comm_lift_and_shrink_v1 := by
  intro Lam ι κ α₀ β₀ γ₁ δ₁ γ₂ δ₂ _ _ _ _ _ _ mA nA mB nB O1 O2 O1_A O2_A O1_B O2_B
    r1A r2A r1B r2B h_from1A h_to2A h_from1B h_to2B h1_O h2_O c1 c2 oldS oldT asrc atgt bsrc btgt
    A1 A2 B1 B2 hc10 hc20
  dsimp only
  intro hO1 hO2 hO1A hO2A hO1B hO2B hR1A hR2A hR1B hR2B hf1Ab hf1Av hf1Af hf1Ac ht2Ab ht2Av ht2Af ht2Ac
    hf1Bb hf1Bv hf1Bf hf1Bc ht2Bb ht2Bv ht2Bf ht2Bc hh1O hh2O hBaseEq hs1 hs2 hG1 hG2
    hAncA1 hAncA2 hAncB1 hAncB2 hc1 hc2
  rcases h2b_comm_lift_step h57aff h57cal hAffComp hAffGerm hCommLift hh2a1 Lam O1 O2 O1_A O2_A O1_B O2_B
      r1A r2A r1B r2B h_from1A h_to2A h_from1B h_to2B h1_O h2_O c1 c2 oldS oldT A1 A2 B1 B2 hc10 hc20
      hO1 hO2 hO1A hO2A hO1B hO2B hR1A hR2A hR1B hR2B hf1Ab hf1Av hf1Af hf1Ac ht2Ab ht2Av ht2Af ht2Ac
      hf1Bb hf1Bv hf1Bf hf1Bc ht2Bb ht2Bv ht2Bf ht2Bc hh1O hh2O hBaseEq hs1 hs2 hG1 hG2
      hAncA1 hAncA2 hAncB1 hAncB2 hc1 hc2 with
    ⟨mC, nC, O1_C, O2_C, p1A, p2A, p1B, p2B, h_from1C, h_to2C, c1_C, c2_C, h_to2B', kSC, kTC, Cs_C, Ct_C, h1C0, h2C0, hS1⟩
  have hO1C := hS1.1; have hO2C := hS1.2.1; have hR1C := hS1.2.2.1; have hR2C := hS1.2.2.2.1
  have hR1AC := hS1.2.2.2.2.1; have hR2AC := hS1.2.2.2.2.2.1
  have hCB1 := hS1.2.2.2.2.2.2.1; have hCB2 := hS1.2.2.2.2.2.2.2.1
  have hS1b := hS1.2.2.2.2.2.2.2.2
  have hS1c := hS1b.2.2.2.2.2.2.2.2
  have hS1d := hS1c.2.2.2.2.2.2
  have hS1e := hS1d.2.2.2.2.2.2.2
  let eA1 : Fin (Fintype.card γ₁) ≃ γ₁ := (Fintype.equivFin γ₁).symm
  let eA2 : Fin (Fintype.card δ₁) ≃ δ₁ := (Fintype.equivFin δ₁).symm
  let eB1 : Fin (Fintype.card γ₂) ≃ γ₂ := (Fintype.equivFin γ₂).symm
  let eB2 : Fin (Fintype.card δ₂) ≃ δ₂ := (Fintype.equivFin δ₂).symm
  have hEqA : (hc10.symm ▸ (hc10 ▸ A2) :
      H1SlitProjectiveCalibrationAtlasV1 (α := δ₁) (fun _ => O2_A) (fun _ => c1.affHom.base 0) atgt) = A2 := by
    have hG : ∀ (y : MPt) (hy : y = 0) (A : H1SlitProjectiveCalibrationAtlasV1 (α := δ₁) (fun _ => O2_A) (fun _ => y) atgt),
        (hy.symm ▸ (hy ▸ A) : H1SlitProjectiveCalibrationAtlasV1 (α := δ₁) (fun _ => O2_A) (fun _ => y) atgt) = A := by
      rintro _ rfl _; rfl
    exact hG _ hc10 A2
  have hEqB : (hc20.symm ▸ (hc20 ▸ B2) :
      H1SlitProjectiveCalibrationAtlasV1 (α := δ₂) (fun _ => O2_B) (fun _ => c2.affHom.base 0) btgt) = B2 := by
    have hG : ∀ (y : MPt) (hy : y = 0) (B : H1SlitProjectiveCalibrationAtlasV1 (α := δ₂) (fun _ => O2_B) (fun _ => y) btgt),
        (hy.symm ▸ (hy ▸ B) : H1SlitProjectiveCalibrationAtlasV1 (α := δ₂) (fun _ => O2_B) (fun _ => y) btgt) = B := by
      rintro _ rfl _; rfl
    exact hG _ hc20 B2
  have hc1F := h2b_reindex_rooted (rb := fun _ => atgt) hc10 A1 (hc10 ▸ A2) eA1 eA2 (hEqA.symm ▸ hc1)
  have hc2F := h2b_reindex_rooted (rb := fun _ => btgt) hc20 B1 (hc20 ▸ B2) eB1 eB2 (hEqB.symm ▸ hc2)
  rcases h2b_shrink_to_D h57aff h57cal hChosen hAffGerm hConjAff hh2a1 hh2b1
      hc10 hc20 h1C0 h2C0 hO1 hO2 hO1A hO2A hO1B hO2B hO1C hO2C hR1A hR2A hR1B hR2B hR1C hR2C hR1AC hR2AC
      hCB1 hCB2 hf1Bb hf1Bv hf1Bf hf1Bc hS1c.1 hS1c.2.1 hS1c.2.2.1 hS1c.2.2.2.1 hS1c.2.2.2.2.1
      hS1b.2.1 hS1b.2.2.1 hS1b.2.2.2.1 hS1b.2.2.2.2.2.1 hS1b.2.2.2.2.2.2.1 hS1b.2.2.2.2.2.2.2.1
      hh2O hs1 hs2 hS1d.1 hS1d.2.1 hS1d.2.2.1 hS1d.2.2.2.1 hS1c.2.2.2.2.2.1 hc1F hc2F hS1e.2.2.2.1 hS1e.2.2.2.2.1 with
    ⟨U1_D, U2_D, R1_D, R2_D, h1_good, h2_good, h1_C_D, h2_C_D, W_tgt1, W_tgt2, hD1⟩
  exact ⟨mC, nC, O1_C, O2_C, p1A, p2A, p1B, p2B, c1_C, c2_C, kSC, kTC, Cs_C, Ct_C, h1C0, h2C0,
    U1_D, U2_D, R1_D, R2_D, h1_good, h2_good, h1_C_D, h2_C_D, W_tgt1, W_tgt2,
    ⟨hO1C, hO2C, hR1C, hR2C, hR1AC, hR2AC,
     h2b_oy_full_of_from hO1 hO1C hS1b.2.1 hS1b.2.2.1 hS1b.2.2.2.1,
     h2b_oy_full_of_to hO2 hO2C hS1b.2.2.2.2.2.1 hS1b.2.2.2.2.2.2.1 hS1b.2.2.2.2.2.2.2.1,
     hS1d.1, hS1d.2.1, hS1d.2.2.1, hS1d.2.2.2.1,
     hS1d.2.2.2.2.1, hS1d.2.2.2.2.2.1, hS1d.2.2.2.2.2.2.1,
     hS1e.1, hS1e.2.1, hS1e.2.2.1, hS1e.2.2.2.1, hS1e.2.2.2.2.1, hS1e.2.2.2.2.2⟩,
    hD1⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
