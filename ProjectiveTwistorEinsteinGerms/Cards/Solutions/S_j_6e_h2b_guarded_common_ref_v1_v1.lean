module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_chosen_chart_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_aff_germ_cancellation_and_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_refinement_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_cover_and_anchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2a1_root_reanchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2b1_id_restr_and_shadow_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2b2_comm_lift_and_shrink_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2b_guarded_common_ref_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Compact Atlas and Refinement Utilities -/

private lemma h2b_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h2b_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloAtlas 5 O.UY O.OY O.phiY := (h2b_cal hO).1.1
private lemma h2b_locMod {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleV2 O := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h2b_mod0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleAtV2 O 0 := let ⟨_, hWn, _, hMod, _⟩ := h2b_locMod hO; hMod 0 (mem_of_mem_nhds hWn)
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
private lemma h2b_p2c_c2p (y : P9Pt) {t : ℂ} (ht : t ≠ 0) : f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext k; fin_cases k <;> simp [f1PhaseToContact, f1ContactToPhase, ht]
private lemma h2b_flat_of_anc {ι α₀ γ : Type} [Fintype α₀] [Fintype γ] {m : ℕ}
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple (Fin m)} {r : Fin m → ι}
    {old : H4OriginalRootAtEndpointV1 (α := α₀) O 0} {rs : MPt → Fin m → H3ModQ → Prop}
    {C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O') (fun _ => (0 : MPt)) rs}
    (hRef : IsOpFiniteRefinementV2 O O' r) (hAnc : j6eRefRootSliceAnchoredTo r old C) :
    C.flat 0 ((false, false), false) f1CalibratedConePt = O'.coneFrame 0 := by
  rcases hAnc with ⟨_, CsA, _, hA, _, hFl, _⟩
  rw [hFl 0, hA.2.2.2.1 0, h2b_ref_coneFrame hRef]; exact old.reference

/-! ### Section 2: Identity-Refinement Domain/Module Restriction Helper -/

private lemma h2b_id_restr_facts {Lam : ℂ} {mC nC kSC kTC : ℕ}
    {O1_C O1_E : IndependentOperatorTuple (Fin mC)} {O2_C O2_E : IndependentOperatorTuple (Fin nC)}
    {Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kSC) (fun _ => O1_C) (fun _ => (0 : MPt))
      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1_C.modDom 0 a)}
    {Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kTC) (fun _ => O2_C) (fun _ => (0 : MPt))
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom 0 b)}
    (hO1C : IsIndependentOperatorObjectV2 Lam O1_C) (hO2C : IsIndependentOperatorObjectV2 Lam O2_C)
    (hO1E : IsIndependentOperatorObjectV2 Lam O1_E) (hO2E : IsIndependentOperatorObjectV2 Lam O2_E)
    (hR1CE : IsOpFiniteRefinementV2 O1_C O1_E id) (hR2CE : IsOpFiniteRefinementV2 O2_C O2_E id)
    (cC : OpPhysicalComparison (Fin mC) (Fin nC)) (hE : CalibratedAffineHom (Fin mC) (Fin nC))
    (hC0 : cC.affHom.base 0 = 0) (hE0 : hE.base 0 = 0) (hSc : cC.spin = 1)
    (hcC : IsRootedOpPhysicalComparisonV1 O1_C O2_C 1 (fun _ => 1) id id cC Cs_C (hC0.symm ▸ Ct_C))
    (hVs : ∀ a, hE.Vsrc a ⊆ O1_E.UY a ∩ cC.affHom.Vsrc a) (hVt : ∀ b, hE.Vtgt b ⊆ O2_E.UY b ∩ cC.affHom.Vtgt b)
    (hFI : ∀ b w, w ∈ hE.Vtgt b → AtlasSame O1_C.OY O1_C.phiY (cC.affHom.fInv (b, w)) (hE.fInv (b, w)))
    (hMp : ∀ p q, AtlasMapsTo O1_E.OY O1_E.phiY O2_E.OY O2_E.phiY hE.Vsrc hE.f p q →
      AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY cC.affHom.Vsrc cC.affHom.f p q)
    (hU : ∀ a b, hE.unit a b = cC.affHom.unit a b) :
    (∀ a b q, q ∈ opCompDtgt O1_E O2_E hE a b → q ∈ opCompDtgt O1_C O2_C cC.affHom a b ∧ opCompPhaseMap O1_E hE a b q = opCompPhaseMap O1_C cC.affHom a b q) ∧
    (∀ a1 a2 b1 b2 q, q ∈ opCompDov O1_E O2_E hE a1 a2 b1 b2 → q ∈ opCompDov O1_C O2_C cC.affHom a1 a2 b1 b2) ∧
    (∀ a b Ws Wt, OpCompModPair O1_E O2_E hE a b Ws Wt → OpCompModPair O1_C O2_C cC.affHom a b Ws Wt) := by
  have hA1C := h2b_at hO1C; have hA2C := h2b_at hO2C; have hAffC := h2b_phys_to_aff hC0 (hSc ▸ hcC.1)
  have hDt : ∀ a b q, q ∈ opCompDtgt O1_E O2_E hE a b →
      q ∈ opCompDtgt O1_C O2_C cC.affHom a b ∧ opCompPhaseMap O1_E hE a b q = opCompPhaseMap O1_C cC.affHom a b q := by
    intro a b q hq
    have hInE : AtlasInChart O1_C.OY (hE.fInv (b, f1PhaseToContact q)) a := (hR1CE.2.1 _ a).1 hq.2.2.1
    have hCoordE : atlasCoord O1_E.phiY (hE.fInv (b, f1PhaseToContact q)) a = atlasCoord O1_C.phiY (hE.fInv (b, f1PhaseToContact q)) a :=
      (h2b_ref_phiY hR1CE _ a _ hq.2.2.1).1
    have hInC := h2b_same_trans hA1C (hFI b _ hq.2.1) (h2b_in_coord hInE)
    have hInCEq : atlasCoord O1_C.phiY (cC.affHom.fInv (b, f1PhaseToContact q)) a = atlasCoord O1_C.phiY (hE.fInv (b, f1PhaseToContact q)) a := hInC.2
    have hPhEq : opCompPhaseMap O1_E hE a b q = opCompPhaseMap O1_C cC.affHom a b q := by
      unfold opCompPhaseMap; dsimp only; rw [hCoordE, ← hInCEq, hU]
    exact ⟨⟨(hR2CE.1 b).2.2 hq.1, (hVt b hq.2.1).2, hInC.1, hPhEq ▸ (hR1CE.1 a).2.2 hq.2.2.2⟩, hPhEq⟩
  refine ⟨hDt, fun a1 a2 b1 b2 q hq => ?_, fun a b Ws Wt hP => ?_⟩
  · have hY12 := (hO2E.2.2.2.2.2.1 b1 b2).1 hq.1
    have hPhi2 : O2_E.phiY b1 b2 (f1PhaseToContact q) = O2_C.phiY b1 b2 (f1PhaseToContact q) := (h2b_ref_phiY hR2CE b1 b2 _ hY12).1
    have hc2 : O2_E.cY b1 b2 (f1PhaseToContact q) = O2_C.cY b1 b2 (f1PhaseToContact q) := (h2b_ref_phiY hR2CE b1 b2 _ hY12).2.1
    have hS : f1ContactSymplect (O2_E.phiY b1 b2) (O2_E.cY b1 b2) q = f1ContactSymplect (O2_C.phiY b1 b2) (O2_C.cY b1 b2) q := by
      simp only [f1ContactSymplect, hPhi2, hc2]
    have hD1 := hDt a1 b1 q ⟨(hO2E.1.2.1 b1 b2).2.2 hq.1, hq.2.1, hq.2.2.2.1, (hO1E.1.2.1 a1 a2).2.2 hq.2.2.2.2.2.1⟩
    have hP2cS : f1PhaseToContact (f1ContactSymplect (O2_E.phiY b1 b2) (O2_E.cY b1 b2) q) = O2_E.phiY b1 b2 (f1PhaseToContact q) :=
      h2b_p2c_c2p _ (mul_ne_zero (inv_ne_zero (h2b_cY_ne_zero hO2E b1 b2 _ hY12))
        ((hO2E.2.2.2.2.1 b1).1 ((hO2E.1.2.1 b1 b2).2.2 hq.1)))
    have hD2 := hDt a2 b2 (f1ContactSymplect (O2_E.phiY b1 b2) (O2_E.cY b1 b2) q)
      ⟨(hO2E.1.2.1 b2 b1).2.2 ((hO2E.2.2.2.2.2.1 b1 b2).2 hq.1),
        by rw [hP2cS]; exact hq.2.2.1, by rw [hP2cS]; exact hq.2.2.2.2.1, hq.2.2.2.2.2.2⟩
    exact ⟨(hR2CE.2.1 b1 b2).2 hq.1, hD1.1.2.1, by rw [← hPhi2]; exact (hVt b2 hq.2.2.1).2,
      hD1.1.2.2.1, by rw [← hPhi2, ← hP2cS]; exact hD2.1.2.2.1,
      hD1.2 ▸ (hR1CE.2.1 a1 a2).2 hq.2.2.2.2.2.1, by rw [← hS]; exact hD2.1.2.2.2⟩
  · have hMP1 : O1_E.modPatch a = O1_C.modPatch a := (hR1CE.1 a).1; have hMP2 : O2_E.modPatch b = O2_C.modPatch b := (hR2CE.1 b).1
    have hSub1 : O1_E.modDom 0 a ⊆ O1_C.modDom 0 a := ((h2b_ref_mod hR1CE).self_of_nhds).1 a
    have hSub2 : O2_E.modDom 0 b ⊆ O2_C.modDom 0 b := ((h2b_ref_mod hR2CE).self_of_nhds).1 b
    have hMapsQ : ∀ q1 q2, AtlasMapsTo O1_E.OY O1_E.phiY O2_E.OY O2_E.phiY hE.Vsrc hE.f
        (O1_E.Q 0 (O1_E.modPatch a).1 (O1_E.modPatch a).2 q1) (O2_E.Q (hE.base 0) (O2_E.modPatch b).1 (O2_E.modPatch b).2 q2) →
        AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY cC.affHom.Vsrc cC.affHom.f
        (O1_C.Q 0 (O1_C.modPatch a).1 (O1_C.modPatch a).2 q1) (O2_C.Q (cC.affHom.base 0) (O2_C.modPatch b).1 (O2_C.modPatch b).2 q2) := by
      intro q1 q2 hM
      rcases ((h2b_ref_Q hR1CE).self_of_nhds (O1_E.modPatch a).1 (O1_E.modPatch a).2 q1).1 with ⟨a', ha', ha'S⟩
      rcases ((h2b_ref_Q hR2CE).self_of_nhds (O2_E.modPatch b).1 (O2_E.modPatch b).2 q2).1 with ⟨b', hb', hb'S⟩
      have hS1 : AtlasSame O1_C.OY O1_C.phiY (O1_C.Q 0 (O1_C.modPatch a).1 (O1_C.modPatch a).2 q1) (O1_E.Q 0 (O1_E.modPatch a).1 (O1_E.modPatch a).2 q1) := by
        rw [← hMP1]; exact h2b_same_trans hA1C (h2b_same_symm hA1C ha'S)
          (h2b_same_symm hA1C (⟨(hR1CE.2.1 _ a').1 ha', (h2b_ref_phiY hR1CE _ a' _ ha').1.symm⟩ : AtlasSame O1_C.OY O1_C.phiY _ (a', _)))
      have hS2 : AtlasSame O2_C.OY O2_C.phiY (O2_E.Q (hE.base 0) (O2_E.modPatch b).1 (O2_E.modPatch b).2 q2) (O2_C.Q (cC.affHom.base 0) (O2_C.modPatch b).1 (O2_C.modPatch b).2 q2) := by
        rw [hE0, hC0, ← hMP2]; exact h2b_same_trans hA2C (⟨(hR2CE.2.1 _ b').1 hb', (h2b_ref_phiY hR2CE _ b' _ hb').1.symm⟩ : AtlasSame O2_C.OY O2_C.phiY _ (b', _)) hb'S
      rcases hMp _ _ hM with ⟨p0, hp0S, hp0V, hp0F⟩
      exact ⟨p0, h2b_same_trans hA1C hS1 hp0S, hp0V, h2b_same_trans hA2C hp0F hS2⟩
    have hDsrc : opCompModDsrc O1_E O2_E hE a b ⊆ opCompModDsrc O1_C O2_C cC.affHom a b := by
      intro pt hpt
      have hSym : AtlasSame O1_C.OY O1_C.phiY (O1_C.Q 0 (O1_E.modPatch a).1 (O1_E.modPatch a).2 pt.1)
          (a, atlasCoord O1_E.phiY (O1_E.Q 0 (O1_E.modPatch a).1 (O1_E.modPatch a).2 pt.1) a) :=
        h2b_same_symm hA1C (((h2b_ref_Q hR1CE).self_of_nhds (O1_E.modPatch a).1 (O1_E.modPatch a).2 pt.1).2 a hpt.2.1).1
      set yE := atlasCoord O1_E.phiY (O1_E.Q 0 (O1_E.modPatch a).1 (O1_E.modPatch a).2 pt.1) a
      have hSymEq : atlasCoord O1_C.phiY (O1_C.Q 0 (O1_E.modPatch a).1 (O1_E.modPatch a).2 pt.1) a = yE := hSym.2
      have hMF : AtlasMapsTo O1_E.OY O1_E.phiY O2_E.OY O2_E.phiY hE.Vsrc hE.f (a, yE) (b, atlasCoord O2_E.phiY (hE.f (a, yE)) b) :=
        ⟨(a, yE), h2b_same_refl (h2b_at hO1E) (hVs a hpt.2.2.1).1, hpt.2.2.1, h2b_in_coord hpt.2.2.2.1⟩
      rcases hMp _ _ hMF with ⟨p0, hp0S, hp0V, hp0F⟩
      have hSF := h2b_same_trans hA2C (hAffC.2.2.2.2.2.1.1 (a, yE) p0 (hVs a hpt.2.2.1).2 hp0V hp0S) hp0F
      have hSFEq : atlasCoord O2_C.phiY (cC.affHom.f (a, yE)) b = atlasCoord O2_E.phiY (hE.f (a, yE)) b := hSF.2
      exact ⟨hSub1 hpt.1, by rw [← hMP1]; exact hSym.1, by rw [← hMP1, hSymEq]; exact (hVs a hpt.2.2.1).2,
        by rw [← hMP1, hSymEq]; exact hSF.1, by rw [← hMP1, hSymEq, hSFEq, ← hU]; exact (hDt a b _ hpt.2.2.2.2).1⟩
    have hDtgt : opCompModDtgt O1_E O2_E hE a b ⊆ opCompModDtgt O1_C O2_C cC.affHom a b := by
      intro pt' hpt'
      have hInE0 : AtlasInChart O2_E.OY (O2_E.Q 0 (O2_E.modPatch b).1 (O2_E.modPatch b).2 pt'.1) b := by have h := hpt'.2.1; rwa [hE0] at h
      have hSym : AtlasSame O2_C.OY O2_C.phiY (O2_C.Q 0 (O2_E.modPatch b).1 (O2_E.modPatch b).2 pt'.1)
          (b, atlasCoord O2_E.phiY (O2_E.Q 0 (O2_E.modPatch b).1 (O2_E.modPatch b).2 pt'.1) b) :=
        h2b_same_symm hA2C (((h2b_ref_Q hR2CE).self_of_nhds (O2_E.modPatch b).1 (O2_E.modPatch b).2 pt'.1).2 b hInE0).1
      have hSymEq : atlasCoord O2_C.phiY (O2_C.Q 0 (O2_E.modPatch b).1 (O2_E.modPatch b).2 pt'.1) b =
          atlasCoord O2_E.phiY (O2_E.Q 0 (O2_E.modPatch b).1 (O2_E.modPatch b).2 pt'.1) b := hSym.2
      exact ⟨by rw [hC0]; exact hSub2 (by rw [← hE0]; exact hpt'.1), by rw [hC0, ← hMP2]; exact hSym.1,
        by rw [hC0, ← hMP2, hSymEq]; exact (hDt a b _ (by have h := hpt'.2.2; rwa [hE0] at h)).1⟩
    exact ⟨hP.1, hP.2.1, fun pt hpt => let ⟨h1', q2, hq2, hM⟩ := hP.2.2.1 hpt; ⟨hDsrc h1', q2, hDtgt hq2, hMapsQ pt.1 q2 hM⟩,
      hP.2.2.2.1, hP.2.2.2.2.1, fun pt' hpt' => let ⟨h1', q1, hq1, hM⟩ := hP.2.2.2.2.2.1 hpt'; ⟨hDtgt h1', q1, hDsrc hq1, hMapsQ q1 pt'.1 hM⟩,
      fun pt' hpt' => let ⟨q1, hq1, hM⟩ := hP.2.2.2.2.2.2 pt' hpt'; ⟨q1, hq1, hMapsQ q1 pt'.1 hM⟩⟩

/-! ### Section 3: Main Theorem — Shrink to `(O1_E, O2_E)`, Transfer Rooted Comparisons, and Shadow -/

private def h2b_cast_mod_atlas {n : ℕ} {δ : Type} [Fintype δ] {O : IndependentOperatorTuple (Fin n)}
    {y₁ y₂ : MPt} (h : y₁ = y₂)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O) (fun _ => y₁)
      (fun (_ : MPt) (b : Fin n) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom y₁ b)) :
    H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O) (fun _ => y₂)
      (fun (_ : MPt) (b : Fin n) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom y₂ b) := h ▸ C
private def h2b_cast_pt_atlas {n : ℕ} {δ : Type} [Fintype δ] {O : IndependentOperatorTuple (Fin n)}
    {r : MPt → Fin n → H3ModQ → Prop} {y₁ y₂ : MPt} (h : y₁ = y₂)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O) (fun _ => y₁) r) :
    H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O) (fun _ => y₂) r := h ▸ C
private lemma h2b_mod_to_pt_rooted {m n : ℕ} {γ δ : Type} [Fintype γ] [Fintype δ]
    {O1 : IndependentOperatorTuple (Fin m)} {O2 : IndependentOperatorTuple (Fin n)}
    {rS : MPt → Fin m → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O1) (fun _ => (0 : MPt)) rS}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2) (fun _ => (0 : MPt))
      (fun (_ : MPt) (b : Fin n) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom 0 b)}
    {c : OpPhysicalComparison (Fin m) (Fin n)} (h0 : c.affHom.base 0 = 0)
    (hR : IsRootedOpPhysicalComparisonV1 O1 O2 1 (fun _ => 1) id id c Cs (h2b_cast_mod_atlas h0.symm Ct)) :
    IsRootedOpPhysicalComparisonV1 O1 O2 1 (fun _ => 1) id id c Cs (h2b_cast_pt_atlas h0.symm Ct) := by
  have hCastR : ∀ {r1 r2 : MPt → Fin n → H3ModQ → Prop} (hr : r1 = r2)
      (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2) (fun _ => c.affHom.base 0) r1),
      IsRootedOpPhysicalComparisonV1 O1 O2 1 (fun _ => 1) id id c Cs C1 →
      IsRootedOpPhysicalComparisonV1 O1 O2 1 (fun _ => 1) id id c Cs (hr ▸ C1) := by rintro _ _ rfl _ h; exact h
  have hrEq : (fun (_ : MPt) (b : Fin n) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom (c.affHom.base 0) b) =
      (fun (_ : MPt) (b : Fin n) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom 0 b) := by funext _ b q; rw [h0]
  have hEq : ∀ (z : MPt) (hz : z = 0)
      (hr : (fun (_ : MPt) (b : Fin n) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom z b) =
            (fun (_ : MPt) (b : Fin n) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom 0 b)),
      (hr ▸ h2b_cast_mod_atlas hz.symm Ct) = h2b_cast_pt_atlas hz.symm Ct := by rintro _ rfl _; rfl
  exact (hEq _ h0 hrEq) ▸ hCastR hrEq _ hR
theorem S_j_6e_h2b_guarded_common_ref_v1_v1
    (h57aff : T_5_7_affine_recognition_v1)
    (h57cal : T_5_7_calibrated_affine_equivalence_v1)
    (hChosen : T_h_4c2c_chosen_chart_restriction_v1)
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hRefRestr : T_h_4c2c_refinement_restriction_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hh2a1 : T_j_6e_h2a1_root_reanchor_v1)
    (hh2b1 : T_j_6e_h2b1_id_restr_and_shadow_v1)
    (hh2b2 : T_j_6e_h2b2_comm_lift_and_shrink_v1) :
    T_j_6e_h2b_guarded_common_ref_v1 := by
  intro Lam ι κ α₀ β₀ γ₁ δ₁ γ₂ δ₂ _ _ _ _ _ _ mA nA mB nB O1 O2 O1_A O2_A O1_B O2_B
    r1A r2A r1B r2B h_from1A h_to2A h_from1B h_to2B h1_O h2_O c1 c2 oldS oldT asrc atgt bsrc btgt
    A1 A2 B1 B2 hc10 hc20
  dsimp only
  intro hO1 hO2 hO1A hO2A hO1B hO2B hR1A hR2A hR1B hR2B hf1Ab hf1Av hf1Af hf1Ac ht2Ab ht2Av ht2Af ht2Ac
    hf1Bb hf1Bv hf1Bf hf1Bc ht2Bb ht2Bv ht2Bf ht2Bc hh1O hh2O hBaseEq hs1 hs2 hG1 hG2
    hAncA1 hAncA2 hAncB1 hAncB2 hc1 hc2
  rcases hh2b2 Lam O1 O2 O1_A O2_A O1_B O2_B r1A r2A r1B r2B h_from1A h_to2A h_from1B h_to2B h1_O h2_O c1 c2
      oldS oldT A1 A2 B1 B2 hc10 hc20 hO1 hO2 hO1A hO2A hO1B hO2B hR1A hR2A hR1B hR2B
      hf1Ab hf1Av hf1Af hf1Ac ht2Ab ht2Av ht2Af ht2Ac hf1Bb hf1Bv hf1Bf hf1Bc ht2Bb ht2Bv ht2Bf ht2Bc
      hh1O hh2O hBaseEq hs1 hs2 hG1 hG2 hAncA1 hAncA2 hAncB1 hAncB2 hc1 hc2 with
    ⟨mC, nC, O1_C, O2_C, p1A, p2A, p1B, p2B, c1_C, c2_C, kSC, kTC, Cs_C, Ct_C, h1C0, h2C0,
     U1_D, U2_D, R1_D, R2_D, h1_good, h2_good, h1_C_D, h2_C_D, W_tgt1, W_tgt2, hC, hD1⟩
  have hO1C := hC.1; have hO2C := hC.2.1; have hR1C := hC.2.2.1; have hR2C := hC.2.2.2.1
  have hR1AC := hC.2.2.2.2.1; have hR2AC := hC.2.2.2.2.2.1
  have hFull1C := hC.2.2.2.2.2.2.1; have hFull2C := hC.2.2.2.2.2.2.2.1
  have hCb := hC.2.2.2.2.2.2.2.2
  have hCc := hCb.2.2.2.2.2.2.2
  let O1_D := R1_D.object; let O2_D := R2_D.object
  have hD2 := hD1.2.2.2.2.2.2.2.2.2.2
  have h1CD := hD2.2.2.1; have h2CD := hD2.2.2.2.1
  let U1_E : Fin mC → Set P9Pt := fun a => O1_D.UY a ∩ h1_good.Vsrc a ∩ h1_C_D.Vsrc a ∩ h2_good.Vsrc a ∩ h2_C_D.Vsrc a
  let U2_E : Fin nC → Set P9Pt := fun b => O2_D.UY b ∩ W_tgt1 b ∩ W_tgt2 b
  have hU1EO : ∀ a, IsOpen (U1_E a) := fun a =>
    (((((h2b_at R1_D.independent).1 a).inter (hD1.2.2.2.2.2.1 a).1).inter (hD1.2.2.2.2.2.1 a).2.1).inter
      (hD1.2.2.2.2.2.1 a).2.2.1).inter (hD1.2.2.2.2.2.1 a).2.2.2
  have hU2EO : ∀ b, IsOpen (U2_E b) := fun b =>
    (((h2b_at R2_D.independent).1 b).inter (hD1.2.2.2.2.2.2.2.1 b).1).inter (hD1.2.2.2.2.2.2.2.2.1 b).1
  have hU1ECov := h2b_id_cover (V := U1_E) R1_D.independent fun a b z i hi => by
    have h := hD1.2.2.2.2.2.2.1 a b z i hi
    exact ⟨⟨⟨⟨((h2b_at R1_D.independent).2.1 i _).2 ((h2b_at R1_D.independent).2.2.2.2.1 _ i hi), h.1.1.1⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
  have hU2ECov := h2b_id_cover (V := U2_E) R2_D.independent fun a b z j hj => by
    have h := hD1.2.2.2.2.2.2.2.2.2.1 a b z j hj
    exact ⟨⟨((h2b_at R2_D.independent).2.1 j _).2 ((h2b_at R2_D.independent).2.2.2.2.1 _ j hj), h.1⟩, h.2⟩
  let R1_E := Classical.choice (hChosen Lam (Fin mC) mC O1_D id U1_E R1_D.independent hU1EO (fun a _ hy => hy.1.1.1.1) hU1ECov)
  let R2_E := Classical.choice (hChosen Lam (Fin nC) nC O2_D id U2_E R2_D.independent hU2EO (fun b _ hy => hy.1.1) hU2ECov)
  let O1_E := R1_E.object; let O2_E := R2_E.object
  have hR1CE : IsOpFiniteRefinementV2 O1_C O1_E id := hAffGerm.1 (r2 := id) hO1C R1_D.independent R1_E.independent R1_D.finite R1_E.finite
  have hR2CE : IsOpFiniteRefinementV2 O2_C O2_E id := hAffGerm.1 (r2 := id) hO2C R2_D.independent R2_E.independent R2_D.finite R2_E.finite
  have hR1AE : IsOpFiniteRefinementV2 O1_A O1_E p1A := hAffGerm.1 (r2 := id) hO1A hO1C R1_E.independent hR1AC hR1CE
  have hR2AE : IsOpFiniteRefinementV2 O2_A O2_E p2A := hAffGerm.1 (r2 := id) hO2A hO2C R2_E.independent hR2AC hR2CE
  have hR1OE : IsOpFiniteRefinementV2 O1 O1_E (r1A ∘ p1A) := hAffGerm.1 (r2 := id) hO1 hO1C R1_E.independent hR1C hR1CE
  have hR2OE : IsOpFiniteRefinementV2 O2 O2_E (r2A ∘ p2A) := hAffGerm.1 (r2 := id) hO2 hO2C R2_E.independent hR2C hR2CE
  have hCov2DE := h2b_to_vsrc_cov (V := R2_E.toHom.Vsrc) R2_D.independent R2_E.independent R2_E.finite (by intro j; rw [R2_E.toSrc, R2_E.chart])
  have h1CD0 : h1_C_D.base 0 = 0 := (congrFun h1CD.1 0).trans h1C0
  have h2CD0 : h2_C_D.base 0 = 0 := (congrFun h2CD.1 0).trans h2C0
  have h1E_ex := hAffGerm.2.2.2.2.2.2 R1_D.independent R2_D.independent R1_E.independent R2_E.independent R1_E.finite R2_E.finite
    (by rw [h1CD0]; exact h2b_sky0 R2_D.independent) (h2b_sky0 R1_E.independent) (by rw [h1CD0]; exact h2b_sky0 R2_E.independent)
    (h2b_near0 R1_E.finite) (by rw [h1CD0]; exact h2b_near0 R2_E.finite)
    R1_E.fromBase (R1_E.fromSrc.trans R1_E.chart.symm) R1_E.fromMap R1_E.backward
    R2_E.toBase (R2_E.toTgt.trans R2_E.chart.symm) R2_E.toInv R2_E.forward (by rw [h1CD0]; exact hCov2DE)
    (h2b_aff_to_phys h1CD.2.2.2.2.2.2.1) (fun a b z i hi => (hD1.2.2.2.2.2.2.1 a b z i hi).1.1.2)
    (by rw [h1CD0]; exact h1CD.2.2.2.2.2.2.2) (by rw [h1CD0]; exact h2b_finv_sky h57aff (h2b_cal R1_D.independent) (h2b_cal R2_D.independent) h1CD.2.2.2.2.2.2.1)
  rcases h1E_ex with ⟨h1_E, h1Eb, h1EVs, h1EVt, _, h1EfI, h1EMp, h1EU, h1EArr, h1ECS, h1ECT, _⟩
  have h2E_ex := hAffGerm.2.2.2.2.2.2 R1_D.independent R2_D.independent R1_E.independent R2_E.independent R1_E.finite R2_E.finite
    (by rw [h2CD0]; exact h2b_sky0 R2_D.independent) (h2b_sky0 R1_E.independent) (by rw [h2CD0]; exact h2b_sky0 R2_E.independent)
    (h2b_near0 R1_E.finite) (by rw [h2CD0]; exact h2b_near0 R2_E.finite)
    R1_E.fromBase (R1_E.fromSrc.trans R1_E.chart.symm) R1_E.fromMap R1_E.backward
    R2_E.toBase (R2_E.toTgt.trans R2_E.chart.symm) R2_E.toInv R2_E.forward (by rw [h2CD0]; exact hCov2DE)
    (h2b_aff_to_phys h2CD.2.2.2.2.2.2.1) (fun a b z i hi => (hD1.2.2.2.2.2.2.1 a b z i hi).2)
    (by rw [h2CD0]; exact h2CD.2.2.2.2.2.2.2) (by rw [h2CD0]; exact h2b_finv_sky h57aff (h2b_cal R1_D.independent) (h2b_cal R2_D.independent) h2CD.2.2.2.2.2.2.1)
  rcases h2E_ex with ⟨h2_E, h2Eb, h2EVs, h2EVt, _, h2EfI, h2EMp, h2EU, h2EArr, h2ECS, h2ECT, _⟩
  have h1E0 : h1_E.base 0 = 0 := (congrFun h1Eb 0).trans h1CD0
  have h2E0 : h2_E.base 0 = 0 := (congrFun h2Eb 0).trans h2CD0
  have h1EfIC : ∀ b w, w ∈ h1_E.Vtgt b → AtlasSame O1_C.OY O1_C.phiY (c1_C.affHom.fInv (b, w)) (h1_E.fInv (b, w)) := fun b w hw => by
    have hD := h1CD.2.2.2.1 b w (h1EVt b hw).2; have hE := h1EfI b w hw
    exact h2b_same_trans (h2b_at hO1C) hD ⟨(R1_D.finite.2.1 _ _).1 hE.1, (h2b_ref_phiY R1_D.finite _ _ _ hE.1).1.symm.trans hE.2⟩
  have h2EfIC : ∀ b w, w ∈ h2_E.Vtgt b → AtlasSame O1_C.OY O1_C.phiY (c2_C.affHom.fInv (b, w)) (h2_E.fInv (b, w)) := fun b w hw => by
    have hD := h2CD.2.2.2.1 b w (h2EVt b hw).2; have hE := h2EfI b w hw
    exact h2b_same_trans (h2b_at hO1C) hD ⟨(R1_D.finite.2.1 _ _).1 hE.1, (h2b_ref_phiY R1_D.finite _ _ _ hE.1).1.symm.trans hE.2⟩
  have hDtgt1_good : ∀ a b, opCompDtgt O1_E O2_E h1_E a b ⊆ opCompDtgt O1_D O2_D h1_good a b := fun a b q hq => by
    have hwW : f1PhaseToContact q ∈ W_tgt1 b := (R2_E.chart ▸ (h1EVt b hq.2.1).1).1.2
    have hInD : AtlasInChart O1_D.OY (h1_E.fInv (b, f1PhaseToContact q)) a := (R1_E.finite.2.1 _ a).1 hq.2.2.1
    have hCoordD : atlasCoord O1_E.phiY (h1_E.fInv (b, f1PhaseToContact q)) a =
        atlasCoord O1_D.phiY (h1_E.fInv (b, f1PhaseToContact q)) a := (h2b_ref_phiY R1_E.finite _ a _ hq.2.2.1).1
    have hSameD := h2b_same_trans (h2b_at R1_D.independent) (h1EfI b _ hq.2.1) (h2b_in_coord hInD)
    have hSameDEq : atlasCoord O1_D.phiY (h1_C_D.fInv (b, f1PhaseToContact q)) a =
        atlasCoord O1_E.phiY (h1_E.fInv (b, f1PhaseToContact q)) a := hSameD.2.trans hCoordD.symm
    have hyU : atlasCoord O1_E.phiY (h1_E.fInv (b, f1PhaseToContact q)) a ∈ U1_E a :=
      R1_E.chart ▸ ((h2b_at R1_E.independent).2.1 a _).2 ((h2b_at R1_E.independent).2.2.2.2.1 _ a hq.2.2.1)
    rcases hD2.2.2.2.2.1 a b _ hwW hSameD.1 (hSameDEq.symm ▸ hyU.1.1.1.2) (hSameDEq.symm ▸ hyU.1.1.2) with ⟨hInG, hCG, hUG⟩
    have hPh : opCompPhaseMap O1_D h1_good a b q = opCompPhaseMap O1_E h1_E a b q := by
      unfold opCompPhaseMap; dsimp only; rw [hCG, hUG, hSameDEq, h1EU]; rfl
    exact ⟨(R2_E.finite.1 b).2.2 hq.1, ((hD1.2.2.2.2.2.2.2.1 b).2 hwW).1, hInG, hPh.symm ▸ (R1_E.finite.1 a).2.2 hq.2.2.2⟩
  have hDtgt2_good : ∀ a b, opCompDtgt O1_E O2_E h2_E a b ⊆ opCompDtgt O1_D O2_D h2_good a b := fun a b q hq => by
    have hwW : f1PhaseToContact q ∈ W_tgt2 b := (R2_E.chart ▸ (h2EVt b hq.2.1).1).2
    have hInD : AtlasInChart O1_D.OY (h2_E.fInv (b, f1PhaseToContact q)) a := (R1_E.finite.2.1 _ a).1 hq.2.2.1
    have hCoordD : atlasCoord O1_E.phiY (h2_E.fInv (b, f1PhaseToContact q)) a =
        atlasCoord O1_D.phiY (h2_E.fInv (b, f1PhaseToContact q)) a := (h2b_ref_phiY R1_E.finite _ a _ hq.2.2.1).1
    have hSameD := h2b_same_trans (h2b_at R1_D.independent) (h2EfI b _ hq.2.1) (h2b_in_coord hInD)
    have hSameDEq : atlasCoord O1_D.phiY (h2_C_D.fInv (b, f1PhaseToContact q)) a =
        atlasCoord O1_E.phiY (h2_E.fInv (b, f1PhaseToContact q)) a := hSameD.2.trans hCoordD.symm
    have hyU : atlasCoord O1_E.phiY (h2_E.fInv (b, f1PhaseToContact q)) a ∈ U1_E a :=
      R1_E.chart ▸ ((h2b_at R1_E.independent).2.1 a _).2 ((h2b_at R1_E.independent).2.2.2.2.1 _ a hq.2.2.1)
    rcases hD2.2.2.2.2.2 a b _ hwW hSameD.1 (hSameDEq.symm ▸ hyU.1.2) (hSameDEq.symm ▸ hyU.2) with ⟨hInG, hCG, hUG⟩
    have hPh : opCompPhaseMap O1_D h2_good a b q = opCompPhaseMap O1_E h2_E a b q := by
      unfold opCompPhaseMap; dsimp only; rw [hCG, hUG, hSameDEq, h2EU]; rfl
    exact ⟨(R2_E.finite.1 b).2.2 hq.1, ((hD1.2.2.2.2.2.2.2.2.1 b).2 hwW).1, hInG, hPh.symm ▸ (R1_E.finite.1 a).2.2 hq.2.2.2⟩
  let c1_E : OpPhysicalComparison (Fin mC) (Fin nC) := ⟨h1_E, 1, c1_C.kOp, c1_C.TOp, c1_C.FMod⟩
  let c2_E : OpPhysicalComparison (Fin mC) (Fin nC) := ⟨h2_E, 1, c2_C.kOp, c2_C.TOp, c2_C.FMod⟩
  have hFull1E_O := h2b_oy_full_comp hR1C hR1CE hFull1C
    (h2b_oy_full_comp R1_D.finite R1_E.finite (h2b_oy_full_of_from hO1C R1_D.independent (R1_D.fromSrc.trans R1_D.chart.symm) R1_D.fromMap R1_D.backward)
      (h2b_oy_full_of_from R1_D.independent R1_E.independent (R1_E.fromSrc.trans R1_E.chart.symm) R1_E.fromMap R1_E.backward))
  have hFull2E_O := h2b_oy_full_comp hR2C hR2CE hFull2C
    (h2b_oy_full_comp R2_D.finite R2_E.finite (h2b_oy_full_of_from hO2C R2_D.independent (R2_D.fromSrc.trans R2_D.chart.symm) R2_D.fromMap R2_D.backward)
      (h2b_oy_full_of_from R2_D.independent R2_E.independent (R2_E.fromSrc.trans R2_E.chart.symm) R2_E.fromMap R2_E.backward))
  rcases hh2a1.1 Lam O1_A O1_E p1A hO1A R1_E.independent hR1AE (h2b_oy_full_mid hR1A hFull1E_O) with
    ⟨hf1AE, _, hf1AEb, hf1AEv, hf1AEf, hf1AEc, _, _, _, _, _⟩
  rcases hh2a1.1 Lam O2_A O2_E p2A hO2A R2_E.independent hR2AE (h2b_oy_full_mid hR2A hFull2E_O) with
    ⟨_, ht2AE, _, _, _, _, ht2AEb, ht2AEv, ht2AEf, ht2AEc, ht2AEs⟩
  rcases hAncA1 with ⟨hAs1, CsA, oldAS, hAncCsA, hIdxAS, hFlAS, hSameAS⟩
  rcases hAncA2 with ⟨hAt2, CtA, oldAT, hAncCtA, hIdxAT, hFlAT, hSameAT⟩
  have hStdA1 := hCoverAnc.2.2.2.2.2.1 hO1 (h2b_sky0 hO1) oldS CsA hAncCsA A1 oldAS hSameAS
  have hStdA2_0 := hCoverAnc.2.2.2.2.2.1 hO2 (h2b_sky0 hO2) oldT CtA hAncCtA (hc10 ▸ A2) oldAT hSameAT
  have hFlA1 := h2b_flat_of_anc hR1A ⟨hAs1, CsA, oldAS, hAncCsA, hIdxAS, hFlAS, hSameAS⟩
  have hFlA2_0 := h2b_flat_of_anc hR2A ⟨hAt2, CtA, oldAT, hAncCtA, hIdxAT, hFlAT, hSameAT⟩
  have hStdA2 : h4RootSliceStandardAtV1 A2 := by
    have hG : ∀ (y : MPt) (hy : y = 0) (A : H1SlitProjectiveCalibrationAtlasV1 (α := δ₁) (fun _ => O2_A) (fun _ => y) atgt),
        h4RootSliceStandardAtV1 (hy ▸ A) → h4RootSliceStandardAtV1 A := by rintro _ rfl _ h; exact h
    exact hG _ hc10 A2 hStdA2_0
  have hFlA2 : A2.flat (c1.affHom.base 0) ((false, false), false) f1CalibratedConePt = O2_A.coneFrame (c1.affHom.base 0) := by
    have hG : ∀ (y : MPt) (hy : y = 0) (A : H1SlitProjectiveCalibrationAtlasV1 (α := δ₁) (fun _ => O2_A) (fun _ => y) atgt),
        (hy ▸ A).flat 0 ((false, false), false) f1CalibratedConePt = O2_A.coneFrame 0 →
        A.flat y ((false, false), false) f1CalibratedConePt = O2_A.coneFrame y := by rintro _ rfl _ h; exact h
    exact hG _ hc10 A2 hFlA2_0
  rcases hRefRestr.2.1 A1 A2 hO1A hO2A R1_E.independent R2_E.independent hR1AE hR2AE
      (h2b_sky0 hO1A) (by rw [hc10]; exact h2b_sky0 hO2A) (h2b_sky0 R1_E.independent) (by rw [hc10]; exact h2b_sky0 R2_E.independent)
      (h2b_near0 hR1AE) (by rw [hc10]; exact h2b_near0 hR2AE)
      hf1AEb hf1AEv hf1AEf hf1AEc ht2AEb ht2AEv ht2AEf ht2AEc (by rw [hc10]; exact h2b_to_vsrc_cov hO2A R2_E.independent hR2AE ht2AEs)
      (fun a _ hy => (hD1.1 a).2.2 ((R1_E.finite.1 a).2.1 hy))
      hStdA1 hStdA2
      (fun a q hq => hAs1 (p1A a) q (((h2b_ref_mod hR1AE).self_of_nhds).1 a hq))
      (fun b q hq => by rw [hc10] at hq ⊢; exact hAt2 (p2A b) q (((h2b_ref_mod hR2AE).self_of_nhds).1 b hq))
      hFlA1 hFlA2 hc1 with
    ⟨c1_aux, γE, δE, fγE, fδE, Cs_E_raw, Ct_E_x, old1E, old2E, hAux0_x, hAux⟩
  let _ : Fintype γE := fγE; let _ : Fintype δE := fδE
  have hAux0 : c1_aux.affHom.base 0 = 0 := hAux0_x.trans hc10
  have hAuxRest := hAux.2.2.2.2.2.2.2.2.2
  let Ct_E_0 : H1SlitProjectiveCalibrationAtlasV1 (α := δE) (fun _ => O2_E) (fun _ => (0 : MPt))
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_E.modDom 0 b) := h2b_cast_mod_atlas hc10 Ct_E_x
  have hSameE1 : h4SameOriginalRootSliceV1 CsA Cs_E_raw (oldAS ∘ old1E) :=
    hCoverAnc.2.2.2.2.2.2.1 hR1AE (h2b_near0 hR1AE) hAux.2.2.2.2.2.2.2.1 hSameAS hAux.2.2.2.2.2.2.1
  have hAuxE2Props : (∀ b, (hc10 ▸ A2).index (old2E b) = p2A (Ct_E_0.index b)) ∧
      (∀ s, Ct_E_0.flat s = (hc10 ▸ A2).flat 0) ∧
      h4SameOriginalRootSliceV1 (hc10 ▸ A2) Ct_E_0 old2E := by
    have hG : ∀ (y : MPt) (hy : y = 0)
        (A : H1SlitProjectiveCalibrationAtlasV1 (α := δ₁) (fun _ => O2_A) (fun _ => y) atgt)
        (C : H1SlitProjectiveCalibrationAtlasV1 (α := δE) (fun _ => O2_E) (fun _ => y)
          (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_E.modDom y b)),
        (∀ b, A.index (old2E b) = p2A (C.index b)) →
        (∀ b, y ∈ A.X (old2E b) ∧ C.V b ⊆ A.V (old2E b)) →
        (∀ b s, C.standard b s = A.standard (old2E b) y) →
        (∀ s, C.flat s = A.flat y) →
        (∀ b s q, (C.line b).frame.relativeSquare (s, q) = (A.line (old2E b)).frame.relativeSquare (y, q)) →
        (∀ b s, (C.line b).frame.baseFrame s = (A.line (old2E b)).frame.baseFrame y) →
        (∀ b s (hs : s ∈ C.X b) p (hp : p ∈ h1SymbolCone (C.V b)),
          ∃ (hs₀ : y ∈ A.X (old2E b)) (hp₀ : p ∈ h1SymbolCone (A.V (old2E b)))
            (e : H1RootGermV1 O2_E y (C.index b) p ≃ H1RootGermV1 O2_A y (A.index (old2E b)) p),
            (∀ v, h1GermAngularReadV1 (C.line b) s hs p hp v = h1GermAngularReadV1 (A.line (old2E b)) y hs₀ p hp₀ (e v)) ∧
            (∀ v : H1RootGermRepV1 O2_E y (C.index b) p, ∃ L : OpModDomLiftsInto O2_A y (A.index (old2E b)) v.U v.W,
              e (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, L, v.at_point, v.rep⟩) ∧
            ∀ v : H1RootGermRepV1 O2_A y (A.index (old2E b)) p,
              let U := v.U ∩ O2_E.UOp (C.index b); let W := v.W ∩ O2_E.modDom y (C.index b)
              ∃ (L : OpModDomLiftsInto O2_E y (C.index b) U W) (hW : p ∈ W) (hv : opModIsAnalytic 0 W v.rep.val),
                e.symm (Quot.mk _ v) = Quot.mk _ ⟨U, W, L, hW, ⟨v.rep.val, hv⟩⟩) →
        (∀ b, (hy ▸ A).index (old2E b) = p2A ((h2b_cast_mod_atlas hy C).index b)) ∧
        (∀ s, (h2b_cast_mod_atlas hy C).flat s = (hy ▸ A).flat 0) ∧
        h4SameOriginalRootSliceV1 (hy ▸ A) (h2b_cast_mod_atlas hy C) old2E := by
      rintro _ rfl A C h1 h2 h3 h4 h5 h6 h7
      exact ⟨h1, h4, ⟨h2, h3, h5, h6, h7⟩⟩
    exact hG _ hc10 A2 Ct_E_x hAuxRest.1 hAuxRest.2.1 hAuxRest.2.2.1 hAuxRest.2.2.2.1
      hAuxRest.2.2.2.2.1 hAuxRest.2.2.2.2.2.1 hAuxRest.2.2.2.2.2.2.1
  have hAuxE2Root : IsRootedOpPhysicalComparisonV1 O1_E O2_E 1 (fun _ => 1) id id c1_aux Cs_E_raw
      (h2b_cast_pt_atlas hAux0.symm Ct_E_0) := by
    have hEqM : ∀ (y z : MPt) (hy : y = 0) (hz : z = y) (hz0 : z = 0)
        (C : H1SlitProjectiveCalibrationAtlasV1 (α := δE) (fun _ => O2_E) (fun _ => y)
          (fun (_ : MPt) (b : Fin nC) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O2_E.modDom y b)),
        h2b_cast_mod_atlas hz.symm C = h2b_cast_mod_atlas hz0.symm (h2b_cast_mod_atlas hy C) := by
      rintro _ _ rfl rfl _ _; rfl
    exact h2b_mod_to_pt_rooted hAux0 ((hEqM _ _ hc10 hAux0_x hAux0 Ct_E_x) ▸ hAuxRest.2.2.2.2.2.2.2)
  have hSameE2 : h4SameOriginalRootSliceV1 CtA Ct_E_0 (oldAT ∘ old2E) :=
    hCoverAnc.2.2.2.2.2.2.1 hR2AE (h2b_near0 hR2AE) hAuxE2Props.1 hSameAT hAuxE2Props.2.2
  rcases hh2a1.2 Lam O1 O2 O1_E O2_E (r1A ∘ p1A) (r2A ∘ p2A) r1A r2A c1_aux oldS oldT CsA CtA Cs_E_raw Ct_E_0
      (oldAS ∘ old1E) (oldAT ∘ old2E) hAux0 hO1 hO2 R1_E.independent R2_E.independent hR1OE hR2OE hAncCsA hAncCtA
      (fun a => by dsimp only [Function.comp]; rw [hIdxAS, hAux.2.2.2.2.2.2.2.1])
      (fun b => by dsimp only [Function.comp]; rw [hIdxAT, hAuxE2Props.1])
      (fun s => by rw [hAux.2.2.2.2.2.2.2.2.1 s, hFlAS 0])
      (fun s => by rw [hAuxE2Props.2.1 s, hFlAT 0])
      (fun _ _ h => h) (fun _ _ h => h) hSameE1 hSameE2 hAuxE2Root with
    ⟨kSE, kTE, Cs_E, Ct_E, hAncSE, hAncTE, hStdSE, hStdTE, hRAuxE⟩
  have h1ECT0 : ∀ a b z j, AtlasInChart O2_E.OY (O2_E.Q 0 a b z) j → atlasCoord O2_E.phiY (O2_E.Q 0 a b z) j ∈ h1_E.Vtgt j :=
    fun a b z j hj => by have h := h1ECT a b z j (by rwa [h1CD0]); rwa [h1CD0] at h
  have h2ECT0 : ∀ a b z j, AtlasInChart O2_E.OY (O2_E.Q 0 a b z) j → atlasCoord O2_E.phiY (O2_E.Q 0 a b z) j ∈ h2_E.Vtgt j :=
    fun a b z j hj => by have h := h2ECT a b z j (by rwa [h2CD0]); rwa [h2CD0] at h
  have h1EAff := h2b_phys_to_aff h1E0 h1EArr; have h2EAff := h2b_phys_to_aff h2E0 h2EArr
  have hAuxAff := h2b_phys_to_aff hAux0 ((hAux.2.1.trans hs1) ▸ hRAuxE.1)
  have hIsoAux1 : OpPhysicalHomEquivV2 O1_E O2_E c1_aux c1_E :=
    ⟨fun _ _ => f1ZOne, hh2b1.2.1 Cs_E (hAux0.symm ▸ Ct_E) R1_E.independent R2_E.independent hAux0 h1E0
      (hAux.2.1.trans hs1) rfl (funext fun a => funext fun b => (hCb.2.2.2.2.1 a b).trans (hAux.2.2.1 a b).symm)
      (funext fun a1 => funext fun a2 => funext fun b1 => funext fun b2 => (hCb.2.2.2.2.2.1 a1 a2 b1 b2).trans (hAux.2.2.2.1 a1 a2 b1 b2).symm)
      (funext fun a => funext fun b => (hCb.2.2.2.2.2.2.1 a b).trans (hAux.2.2.2.2.1 a b).symm)
      hRAuxE h1EArr h1ECT0
      (h2b_germ_eq_of_base h57aff h57cal (h2b_cal R1_E.independent) (h2b_cal R2_E.independent) hAuxAff h1EAff
        (Eventually.of_forall fun x => by rw [hAux.1, h1Eb, h1CD.1, hCb.2.2.1]))⟩
  have hEMp1C : ∀ p q, AtlasMapsTo O1_E.OY O1_E.phiY O2_E.OY O2_E.phiY h1_E.Vsrc h1_E.f p q →
      AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY c1_C.affHom.Vsrc c1_C.affHom.f p q :=
    fun p q hM => h1CD.2.2.2.2.1 p q (h1EMp p q hM)
  have hEMp2C : ∀ p q, AtlasMapsTo O1_E.OY O1_E.phiY O2_E.OY O2_E.phiY h2_E.Vsrc h2_E.f p q →
      AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY c2_C.affHom.Vsrc c2_C.affHom.f p q :=
    fun p q hM => h2CD.2.2.2.2.1 p q (h2EMp p q hM)
  have hR1E : IsRootedOpPhysicalComparisonV1 O1_E O2_E 1 (fun _ => 1) id id c1_E Cs_E (h1E0.symm ▸ Ct_E) :=
    hh2b1.2.2.1 (Cs_C := Cs_C) (Ct_C := Ct_C) Cs_E Ct_E hO1C hO2C R1_E.independent R2_E.independent hR1CE hR2CE h1C0 h1E0 hAux0 hCb.1
      (h2b_mod_to_pt_rooted h1C0 hCc.2.2.2.1)
      hStdSE hStdTE (h2b_flat_of_anc hR1OE hAncSE) (h2b_flat_of_anc hR2OE hAncTE)
      (fun a _ hy => (hD1.1 a).1 ((R1_E.finite.1 a).2.1 hy)) (h1Eb.trans h1CD.1)
      (fun a _ hy => ⟨(h1EVs a hy).1, (h1CD.2.1 a (h1EVs a hy).2).2⟩)
      (fun b _ hy => ⟨(h1EVt b hy).1, (h1CD.2.2.1 b (h1EVt b hy).2).2⟩)
      h1EfIC hEMp1C (fun a b => (h1EU a b).trans (h1CD.2.2.2.2.2.1 a b)) h1EArr h1ECS h1ECT0 hRAuxE hIsoAux1
  have hF1 := h2b_id_restr_facts hO1C hO2C R1_E.independent R2_E.independent hR1CE hR2CE c1_C h1_E h1C0 h1E0 hCb.1 hCc.2.2.2.1
    (fun a _ hy => ⟨(h1EVs a hy).1, (h1CD.2.1 a (h1EVs a hy).2).2⟩) (fun b _ hy => ⟨(h1EVt b hy).1, (h1CD.2.2.1 b (h1EVt b hy).2).2⟩)
    h1EfIC hEMp1C (fun a b => (h1EU a b).trans (h1CD.2.2.2.2.2.1 a b))
  have hF2 := h2b_id_restr_facts hO1C hO2C R1_E.independent R2_E.independent hR1CE hR2CE c2_C h2_E h2C0 h2E0 hCb.2.1 hCc.2.2.2.2.1
    (fun a _ hy => ⟨(h2EVs a hy).1, (h2CD.2.1 a (h2EVs a hy).2).2⟩) (fun b _ hy => ⟨(h2EVt b hy).1, (h2CD.2.2.1 b (h2EVt b hy).2).2⟩)
    h2EfIC hEMp2C (fun a b => (h2EU a b).trans (h2CD.2.2.2.2.2.1 a b))
  have hIsoE : OpPhysicalHomEquivV2 O1_E O2_E c1_E c2_E :=
    hh2b1.2.2.2.1 (Cs_C := Cs_C) (Ct_C := Ct_C) (c2C := c2_C) hO1C hO2C R1_E.independent R2_E.independent hR1CE hR2CE h1C0 h1E0 h2E0
      (h2b_mod_to_pt_rooted h1C0 hCc.2.2.2.1) h1EArr h2EArr rfl rfl rfl rfl rfl rfl rfl rfl
      hF1.1 hF2.1 hF1.2.1 hF2.2.1 hF1.2.2 hF2.2.2 hEMp1C hEMp2C
      (fun a _ hy => (h1CD.2.1 a (h1EVs a hy).2).2) (fun b _ hy => (h1CD.2.2.1 b (h1EVt b hy).2).2)
      (fun a _ hy => (h2CD.2.1 a (h2EVs a hy).2).2) (fun b _ hy => (h2CD.2.2.1 b (h2EVt b hy).2).2)
      (h2b_germ_eq_of_base h57aff h57cal (h2b_cal R1_E.independent) (h2b_cal R2_E.independent) h1EAff h2EAff
        (by
          have hB := hCc.2.2.2.2.2.choose_spec.1.1.1
          filter_upwards [hB] with x hx; show h1_E.base x = h2_E.base x; rw [h1Eb, h1CD.1, h2Eb, h2CD.1]; exact hx))
      hCc.2.2.2.2.2
  have hR2E : IsRootedOpPhysicalComparisonV1 O1_E O2_E 1 (fun _ => 1) id id c2_E Cs_E (h2E0.symm ▸ Ct_E) :=
    hh2b1.2.2.1 (Cs_C := Cs_C) (Ct_C := Ct_C) Cs_E Ct_E hO1C hO2C R1_E.independent R2_E.independent hR1CE hR2CE h2C0 h2E0 h1E0 hCb.2.1
      (h2b_mod_to_pt_rooted h2C0 hCc.2.2.2.2.1)
      hStdSE hStdTE (h2b_flat_of_anc hR1OE hAncSE) (h2b_flat_of_anc hR2OE hAncTE)
      (fun a _ hy => (hD1.1 a).2.1 ((R1_E.finite.1 a).2.1 hy)) (h2Eb.trans h2CD.1)
      (fun a _ hy => ⟨(h2EVs a hy).1, (h2CD.2.1 a (h2EVs a hy).2).2⟩)
      (fun b _ hy => ⟨(h2EVt b hy).1, (h2CD.2.2.1 b (h2EVt b hy).2).2⟩)
      h2EfIC hEMp2C (fun a b => (h2EU a b).trans (h2CD.2.2.2.2.2.1 a b)) h2EArr h2ECS h2ECT0 hR1E hIsoE
  have hShad := hh2b1.2.2.2.2 Cs_E (h1E0.symm ▸ Ct_E) (h2E0.symm ▸ Ct_E) R1_E.independent R2_E.independent h1E0 h2E0 rfl rfl hR1E hR2E hIsoE
  refine ⟨mC, nC, O1_E, O2_E, p1A, p2A, p1B, p2B, c1_E, c2_E, kSE, kTE, Cs_E, Ct_E, h1E0, h2E0,
    R1_E.independent, R2_E.independent, hR1AE, hR2AE, hR1OE, hR2OE, rfl, rfl,
    h1Eb.trans (h1CD.1.trans hCb.2.2.1), h2Eb.trans (h2CD.1.trans hCb.2.2.2.1),
    fun a b => (hDtgt1_good a b).trans (hD2.1 a b),
    hCb.2.2.2.2.1, hCb.2.2.2.2.2.1, hCb.2.2.2.2.2.2.1, ?_,
    hCc.1, hCc.2.1, hCc.2.2.1, hAncSE, hAncTE, hR1E, hR2E, hShad⟩
  exact ⟨fun a => ⟨fun _ hy => (hD1.2.1 a).1 ((R1_E.finite.1 a).2.1 hy), fun _ hy => (hD1.2.1 a).2 ((R1_E.finite.1 a).2.1 hy)⟩,
    fun b => ⟨fun _ hy => (hD1.2.2.1 b).1 ((R2_E.finite.1 b).2.1 hy), fun _ hy => (hD1.2.2.1 b).2 ((R2_E.finite.1 b).2.1 hy)⟩,
    fun a b => ⟨fun _ hq => hD1.2.2.2.2.1 b ((R2_E.finite.1 b).2.2 hq.1),
      fun _ hq => (hD2.2.1 a b).1 (hDtgt2_good a b hq),
      fun _ hq => (hD2.2.1 a b).2 (hDtgt2_good a b hq)⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
