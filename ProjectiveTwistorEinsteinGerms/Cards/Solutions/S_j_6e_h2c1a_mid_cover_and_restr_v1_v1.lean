module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_chosen_chart_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_canonical_affine_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_aff_germ_cancellation_and_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_refinement_op_module_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_refinement_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_faithfulness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_cover_and_anchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2a1_root_reanchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2b1_id_restr_and_shadow_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2c1a_mid_cover_and_restr_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Compact Atlas, Refinement, Phase, and `ℙ¹ × ℙ¹` Utilities -/

private lemma h2c1a_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h2c1a_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloAtlas 5 O.UY O.OY O.phiY := (h2c1a_cal hO).1.1
private lemma h2c1a_locMod {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleV2 O := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h2c1a_mod0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleAtV2 O 0 := let ⟨_, hWn, _, hMod, _⟩ := h2c1a_locMod hO; hMod 0 (mem_of_mem_nhds hWn)
private lemma h2c1a_sky0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W1, hW1n, hW1o, hW1cov⟩
  rcases (h2c1a_cal hO).1.2.2.1 with ⟨W2, hW2n, hW2hol⟩
  rcases h2c1a_locMod hO with ⟨W3, hW3n, hW3o, hW3mod, _⟩
  rcases _root_.mem_nhds_iff.mp (Filter.inter_mem hW2n (h2c1a_cal hO).1.2.2.2) with ⟨W4, hW4s, hW4o, h04⟩
  exact ⟨W1 ∩ W3 ∩ W4, Filter.inter_mem (Filter.inter_mem hW1n hW3n) (hW4o.mem_nhds h04),
    (hW1o.inter hW3o).inter hW4o, fun ab1 ab2 y hy => hW2hol ab1 ab2 y ⟨(hW4s hy.1.2).1, hy.2⟩,
    fun x hx => ⟨(hW4s hx.2).2, hW1cov x hx.1.1, hW3mod x hx.1.2⟩⟩
private lemma h2c1a_ref_Q {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      (∃ a : κ, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a ∧ AtlasSame O.OY O.phiY (ref a, atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) (O.Q x ab1 ab2 z)) ∧
      (∀ a : κ, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a → AtlasSame O.OY O.phiY (ref a, atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) (O.Q x ab1 ab2 z) ∧ O'.tau x ab1 ab2 z a = O.tau x ab1 ab2 z (ref a)) :=
  hRef.2.2.2.2.1
private lemma h2c1a_ref_phiY {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) (a b : κ) (y : P9Pt) (hy : y ∈ O'.OY a b) :
    O'.phiY a b y = O.phiY (ref a) (ref b) y ∧ O'.cY a b y = O.cY (ref a) (ref b) y ∧ O'.u1Shift a b y = O.u1Shift (ref a) (ref b) y :=
  hRef.2.2.2.2.2.2.1 a b y hy
private lemma h2c1a_ref_mod {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) :
    ∀ᶠ x in 𝓝 (0 : MPt), (∀ a, O'.modDom x a ⊆ O.modDom x (ref a)) ∧
      (∀ a U W m d P v, OpModDomLiftsInto O' x a U W → f1ZIsAnalytic m U P → opModIsAnalytic d W v → opModEqOn W (O'.modAct x a P v) (O.modAct x (ref a) P v)) ∧
      (∀ a b W_src W_tgt d v, OpModOvPair O' x a b W_src W_tgt → opModIsAnalytic d W_src v → opModEqOn W_tgt (O'.tauMod x a b v) (O.tauMod x (ref a) (ref b) v)) ∧
      (∀ a q, O'.skyFrame x a q = O.skyFrame x (ref a) q) :=
  hRef.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h2c1a_near0 {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) : h4IsOpRefinementNear O O' ref 0 := by
  filter_upwards [h2c1a_ref_Q hRef, hRef.2.2.2.2.2.1, h2c1a_ref_mod hRef] with x h1 h2 h3
  exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩
private lemma h2c1a_same_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ) {p : ι × P9Pt} (hp : p.2 ∈ U p.1) : AtlasSame O φ p p :=
  ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩
private lemma h2c1a_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩
private lemma h2c1a_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt} (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1); exact ⟨h.1, by rw [← h.2, h1.2, h2.2]⟩
private lemma h2c1a_in_coord {ι : Type} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt} {p : ι × P9Pt} {i : ι}
    (h : AtlasInChart O p i) : AtlasSame O φ p (i, atlasCoord φ p i) := ⟨h, rfl⟩
private lemma h2c1a_cY_ne_zero {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) (y : P9Pt) (hy : y ∈ O.OY i j) : O.cY i j y ≠ 0 := by
  intro h0
  have h := (h2c1a_cal hO).1.2.1.1.2.2 i j i y hy ((h2c1a_at hO).2.2.2.2.1 i j hy)
  have h1 : O.cY i i y = 1 := (h2c1a_cal hO).1.2.1.1.2.1 i y (((h2c1a_at hO).2.1 i j).2 hy)
  dsimp only [opToCalibratedAffine] at h; rw [h0, mul_zero, h1] at h; exact one_ne_zero h.symm
private lemma h2c1a_ref_id {Lam : ℂ} {α : Type} [Fintype α] {O : IndependentOperatorTuple α}
    (hO : IsIndependentOperatorObjectV2 Lam O) : IsOpFiniteRefinementV2 O O id := by
  have hA := h2c1a_at hO; rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W1, hW1n, _, hW1c⟩
  refine ⟨fun _ => ⟨rfl, Subset.rfl, Subset.rfl⟩, fun _ _ => ⟨Subset.rfl, Subset.rfl⟩, fun _ _ _ => Subset.rfl, fun _ _ _ _ => Subset.rfl,
    ?_, ?_, fun _ _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl,
    Eventually.of_forall fun _ => ⟨fun _ => Subset.rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩,
    fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, rfl, rfl, rfl, rfl⟩
  · filter_upwards [(h2c1a_cal hO).1.2.2.2] with x hx a b z
    have hIn : AtlasInChart O.OY (O.Q x a b z) (O.Q x a b z).1 := (hx.1 a b z a b z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
    exact ⟨⟨_, hIn, h2c1a_same_symm hA (h2c1a_in_coord hIn)⟩, fun j hj => ⟨h2c1a_same_symm hA (h2c1a_in_coord hj), rfl⟩⟩
  · filter_upwards [hW1n] with x hx a b z t ht
    exact ⟨(hW1c x hx a b z t ht).1, (hW1c x hx a b z t ht).2.1⟩
private lemma h2c1a_jac_id (x : Point) : ActualNonlinearMetricPullback.jacobian id x = 1 := by
  ext a b; simp [ActualNonlinearMetricPullback.jacobian, Matrix.one_apply, Pi.single_apply]
private lemma h2c1a_aff_to_phys {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {h : CalibratedAffineHom ι κ} (hc : IsCalibratedAffineComparison C1 C2 h) :
    IsCalibratedAffinePhysicalArrow C1 C2 1 (fun _ => 1) id id h 1 := by
  have hL : (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian id (h.base 0) * 1) *
      FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap = ContinuousLinearMap.id ℂ MPt := by
    rw [h2c1a_jac_id, mul_one, one_mul, FullSpinGroup.vectorMatrix_one]; ext v; simp
  exact ⟨hc.1, by simp [hc.2.1], by simp, hL.symm ▸ hc.2.2.1, hc.2.2.2.1, by rw [hc.2.1]; exact hc.2.2.2.2.1, hc.2.2.2.2.2⟩
private lemma h2c1a_phys_to_aff {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {h : CalibratedAffineHom ι κ} (hb0 : h.base 0 = 0)
    (hp : IsCalibratedAffinePhysicalArrow C1 C2 1 (fun _ => 1) id id h 1) :
    IsCalibratedAffineComparison C1 C2 h := by
  have hL : (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian id (h.base 0) * 1) *
      FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap = ContinuousLinearMap.id ℂ MPt := by
    rw [h2c1a_jac_id, mul_one, one_mul, FullSpinGroup.vectorMatrix_one]; ext v; simp
  exact ⟨hp.1, hb0, hL ▸ hp.2.2.2.1, hp.2.2.2.2.1, by rw [← hb0]; exact hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩
private lemma h2c1a_germ_eq_of_base (h57aff : T_5_7_affine_recognition_v1) (h57cal : T_5_7_calibrated_affine_equivalence_v1)
    {Lam : ℂ} {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    (hC1 : IsCalibratedAffineObject Lam C1) (hC2 : IsCalibratedAffineObject Lam C2)
    {h1 h2 : CalibratedAffineHom ι κ} (hc1 : IsCalibratedAffineComparison C1 C2 h1)
    (hc2 : IsCalibratedAffineComparison C1 C2 h2) (hb : h1.base =ᶠ[𝓝 (0 : MPt)] h2.base) :
    CalibratedAffineComparisonGermEq C1 C2 h1 h2 := by
  obtain ⟨g1, _, _, _, _, _, _, _, _, hg1, _⟩ := h57cal.1.2.1 Lam ι C1 hC1
  obtain ⟨g2, _, _, _, _, _, _, _, _, hg2, _⟩ := h57cal.1.2.1 Lam κ C2 hC2
  exact (h57aff.2.2.1 Lam ι κ C1 C2 hC1 hC2 g1 g2 hg1 hg2).2.2 h1 h2 hc1 hc2 hb
private lemma h2c1a_finv_sky (h57aff : T_5_7_affine_recognition_v1)
    {Lam : ℂ} {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    (hC1 : IsCalibratedAffineObject Lam C1) (hC2 : IsCalibratedAffineObject Lam C2)
    {h : CalibratedAffineHom ι κ} (hh : IsCalibratedAffineComparison C1 C2 h) :
    ∀ a b z, ∃ a' b' z', AtlasMapsTo C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv (C2.Q 0 a b z) (C1.Q 0 a' b' z') := by
  obtain ⟨hInv, hhInv, _, _, _, hV, _, hf, _, _⟩ := h57aff.2.1.2.2 Lam ι κ C1 C2 hC1 hC2 h hh
  rcases hhInv.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨r1, r2, hr⟩
  intro a b z; refine ⟨(r1 a z.1).1, (r2 b z.2).1, ((r1 a z.1).2, (r2 b z.2).2), ?_⟩
  have h1 := (hr a b z).1; rwa [hV, hf, hhInv.2.1] at h1
private lemma h2c1a_oy_full_of_from {Lam : ℂ} {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hO' : IsIndependentOperatorObjectV2 Lam O')
    {h_from : CalibratedAffineHom κ ι} (hV : h_from.Vsrc = O'.UY) (hf : h_from.f = fun p => (ref p.1, p.2))
    (hC : IsCalibratedAffineComparison (opToCalibratedAffine O') (opToCalibratedAffine O) h_from) :
    ∀ a b, O.OY (ref a) (ref b) ∩ O'.UY a ∩ (O.phiY (ref a) (ref b)) ⁻¹' O'.UY b ⊆ O'.OY a b := by
  have hA := h2c1a_at hO; have hA' := h2c1a_at hO'
  intro a b y ⟨⟨hyO, hyUa⟩, hyUb⟩
  have hMA : AtlasMapsTo O'.OY O'.phiY O.OY O.phiY h_from.Vsrc h_from.f (a, y) (ref a, y) :=
    ⟨(a, y), h2c1a_same_refl hA' hyUa, by rw [hV]; exact hyUa, by rw [hf]; exact h2c1a_same_refl hA ((hA.2.1 (ref a) (ref b)).2 hyO)⟩
  have hMB : AtlasMapsTo O'.OY O'.phiY O.OY O.phiY h_from.Vsrc h_from.f (b, O.phiY (ref a) (ref b) y) (ref a, y) :=
    ⟨(b, O.phiY (ref a) (ref b) y), h2c1a_same_refl hA' hyUb, by rw [hV]; exact hyUb, by rw [hf]; exact h2c1a_same_symm hA ⟨hyO, rfl⟩⟩
  rcases hC.2.2.2.2.2.2.2.1 _ _ hMA with ⟨q1, hq1S, hq1V, hq1F⟩
  rcases hC.2.2.2.2.2.2.2.1 _ _ hMB with ⟨q2, hq2S, hq2V, hq2F⟩
  have hF := hC.2.2.2.2.2.2.1.1 q1 q2 hq1V hq2V (h2c1a_same_trans hA (h2c1a_same_symm hA hq1S) hq2S)
  exact (h2c1a_same_trans hA' (h2c1a_same_symm hA' hq1F) (h2c1a_same_trans hA' hF hq2F)).1
private lemma h2c1a_oy_full_comp {ι α β : Type} [Fintype α] [Fintype β]
    {O : IndependentOperatorTuple ι} {O1 : IndependentOperatorTuple α} {O2 : IndependentOperatorTuple β}
    {r1 : α → ι} {r2 : β → α} (hRef1 : IsOpFiniteRefinementV2 O O1 r1) (hRef2 : IsOpFiniteRefinementV2 O1 O2 r2)
    (hF1 : ∀ a b, O.OY (r1 a) (r1 b) ∩ O1.UY a ∩ (O.phiY (r1 a) (r1 b)) ⁻¹' O1.UY b ⊆ O1.OY a b)
    (hF2 : ∀ a b, O1.OY (r2 a) (r2 b) ∩ O2.UY a ∩ (O1.phiY (r2 a) (r2 b)) ⁻¹' O2.UY b ⊆ O2.OY a b) :
    ∀ a b, O.OY (r1 (r2 a)) (r1 (r2 b)) ∩ O2.UY a ∩ (O.phiY (r1 (r2 a)) (r1 (r2 b))) ⁻¹' O2.UY b ⊆ O2.OY a b := by
  intro a b y ⟨⟨hyO, hyUa⟩, hyUb⟩
  have h1 := hF1 (r2 a) (r2 b) ⟨⟨hyO, (hRef2.1 a).2.1 hyUa⟩, (hRef2.1 b).2.1 hyUb⟩
  exact hF2 a b ⟨⟨h1, hyUa⟩, by show O1.phiY (r2 a) (r2 b) y ∈ O2.UY b; rw [(h2c1a_ref_phiY hRef1 (r2 a) (r2 b) y h1).1]; exact hyUb⟩
private lemma h2c1a_to_vsrc_cov {Lam : ℂ} {ι : Type} {m : ℕ}
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple (Fin m)} {ref : Fin m → ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hO' : IsIndependentOperatorObjectV2 Lam O')
    (hRef : IsOpFiniteRefinementV2 O O' ref)
    {V : ι → Set P9Pt} (hV : ∀ i, V i = {y ∈ O.UY i | ∃ a : Fin m, y ∈ O.OY i (ref a) ∧ O.phiY i (ref a) y ∈ O'.UY a}) :
    ∀ a b z j, AtlasInChart O.OY (O.Q 0 a b z) j → atlasCoord O.phiY (O.Q 0 a b z) j ∈ V j := by
  have hA := h2c1a_at hO; have hA' := h2c1a_at hO'; intro a b z j hj; rw [hV j]
  rcases ((h2c1a_ref_Q hRef).self_of_nhds a b z).1 with ⟨k, hk, hkS⟩
  have hS := h2c1a_same_trans hA (h2c1a_same_symm hA (h2c1a_in_coord hj)) (h2c1a_same_symm hA hkS)
  exact ⟨(hA.2.1 j _).2 (hA.2.2.2.2.1 _ j hj), k, hS.1, hS.2 ▸ (hA'.2.1 k _).2 (hA'.2.2.2.2.1 _ k hk)⟩
private lemma h2c1a_id_cover {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O)
    {V : ι → Set P9Pt} (hV : ∀ a b z i, AtlasInChart O.OY (O.Q 0 a b z) i → atlasCoord O.phiY (O.Q 0 a b z) i ∈ V i) :
    h4c2c_chartsCoverSky O 0 id V := fun a b z => by
  rcases (h2c1a_mod0 hO).2.2.2.1 a b z with ⟨j, h1, h2, hIn⟩; exact ⟨j, h1, h2, hIn, hV _ _ _ j hIn⟩
private lemma h2c1a_cont_c2p : Continuous (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2) := by
  unfold f1ContactToPhase; refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun k => ?_; fin_cases k <;> dsimp
    · exact (continuous_apply 0).comp continuous_fst
    · exact (continuous_apply 1).comp continuous_fst
    · exact (continuous_apply 4).comp continuous_fst
  · refine continuous_pi fun k => ?_; fin_cases k <;> dsimp
    · exact continuous_snd
    · exact continuous_snd.mul ((continuous_apply 2).comp continuous_fst)
    · exact continuous_snd.mul ((continuous_apply 3).comp continuous_fst)
private lemma h2c1a_cont_c2p1 : Continuous (fun y : P9Pt => f1ContactToPhase y 1) :=
  h2c1a_cont_c2p.comp (continuous_id.prodMk continuous_const)
private lemma h2c1a_p2c_c2p (y : P9Pt) {t : ℂ} (ht : t ≠ 0) : f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext k; fin_cases k <;> simp [f1PhaseToContact, f1ContactToPhase, ht]
private lemma h2c1a_c2p_p2c (q : F1PhasePt) (hq : q.2 0 ≠ 0) :
    q = ((f1ContactToPhase (f1PhaseToContact q) 1).1, (q.2 0) • (f1ContactToPhase (f1PhaseToContact q) 1).2) := by
  ext k <;> (fin_cases k <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])
private lemma h2c1a_symp_scale (φ : P9Pt → P9Pt) (c : P9Pt → ℂ) (q : F1PhasePt) {s : ℂ} (hs : s ≠ 0) :
    f1ContactSymplect φ c (q.1, s • q.2) = ((f1ContactSymplect φ c q).1, s • (f1ContactSymplect φ c q).2) := by
  have hP2cS : f1PhaseToContact (q.1, s • q.2) = f1PhaseToContact q := by
    funext k; fin_cases k <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hs]
  ext k <;> (fin_cases k <;> simp [f1ContactSymplect, f1ContactToPhase, hP2cS] <;> ring)
private lemma h2c1a_symp_one_cont {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) :
    ContinuousOn (fun y => f1ContactSymplect (O.phiY i j) (O.cY i j) (f1ContactToPhase y 1)) (O.OY i j) := by
  have hEq : ∀ y, f1ContactSymplect (O.phiY i j) (O.cY i j) (f1ContactToPhase y 1) =
      f1ContactToPhase (O.phiY i j y) (O.cY i j y)⁻¹ := fun y => by
    unfold f1ContactSymplect; rw [h2c1a_p2c_c2p y one_ne_zero]; simp [f1ContactToPhase]
  simp_rw [hEq]
  exact h2c1a_cont_c2p.comp_continuousOn
    (((h2c1a_at hO).2.2.2.1 i j).continuousOn.prodMk
      (((h2c1a_cal hO).1.2.1.1.1 i j).continuousOn.inv₀ fun y hy => h2c1a_cY_ne_zero hO i j y hy))
private lemma h2c1a_symp_cont {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) :
    ContinuousOn (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.OOp i j) := by
  have hP2c : ContinuousOn f1PhaseToContact (O.OOp i j) := by
    refine continuousOn_pi.mpr fun k => ?_; fin_cases k <;> dsimp [f1PhaseToContact]
    · exact ((continuous_apply 0).comp continuous_fst).continuousOn
    · exact ((continuous_apply 1).comp continuous_fst).continuousOn
    · exact ((continuous_apply 1).comp continuous_snd).continuousOn.div
        ((continuous_apply 0).comp continuous_snd).continuousOn fun q hq => (hO.2.2.2.2.1 i).1 ((hO.1.2.1 i j).2.2 hq)
    · exact ((continuous_apply 2).comp continuous_snd).continuousOn.div
        ((continuous_apply 0).comp continuous_snd).continuousOn fun q hq => (hO.2.2.2.2.1 i).1 ((hO.1.2.1 i j).2.2 hq)
    · exact ((continuous_apply 2).comp continuous_fst).continuousOn
  have hM := (hO.2.2.2.2.2.1 i j).1
  exact h2c1a_cont_c2p.comp_continuousOn
    ((((h2c1a_at hO).2.2.2.1 i j).continuousOn.comp hP2c hM).prodMk
      ((((h2c1a_cal hO).1.2.1.1.1 i j).continuousOn.comp hP2c hM).inv₀ (fun q hq => h2c1a_cY_ne_zero hO i j _ (hM hq)) |>.mul
        ((continuous_apply 0).comp continuous_snd).continuousOn))
private lemma h2c1a_p1_disk (a : Bool) (z : ℂ) :
    ∃ (b : Bool) (w : ℂ), ((a = b ∧ z = w) ∨ (a ≠ b ∧ z ≠ 0 ∧ w = z⁻¹)) ∧ w ∈ Metric.closedBall (0 : ℂ) 1 := by
  by_cases h : ‖z‖ ≤ 1
  · exact ⟨a, z, Or.inl ⟨rfl, rfl⟩, by simpa [Metric.mem_closedBall] using h⟩
  · push Not at h
    have hnz : z ≠ 0 := by intro hz; rw [hz, norm_zero] at h; linarith
    refine ⟨!a, z⁻¹, Or.inr ⟨by cases a <;> decide, hnz, rfl⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_inv]
    exact inv_le_one_of_one_le₀ h.le
private lemma h2c1a_p1p1Same_coord {σ τ : P1P1Chart} {q : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := by
  constructor
  · by_cases h : σ.1 = τ.1
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩
  · by_cases h : σ.2 = τ.2
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h2 h, by simp [p1p1Coord, p1FactorCoord, h]⟩
private lemma h2c1a_p1p1Coord_contAt {σ τ : P1P1Chart} {z : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → z.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → z.2 ≠ 0) :
    ContinuousAt (p1p1Coord σ τ) z := by
  refine ContinuousAt.prodMk ?_ ?_
  · by_cases h : σ.1 = τ.1
    · simpa [p1p1Coord, p1FactorCoord, h] using continuous_fst.continuousAt
    · simp only [p1FactorCoord, h, ↓reduceIte]; exact (continuousAt_inv₀ (h1 h)).comp continuous_fst.continuousAt
  · by_cases h : σ.2 = τ.2
    · simpa [p1p1Coord, p1FactorCoord, h] using continuous_snd.continuousAt
    · simp only [p1FactorCoord, h, ↓reduceIte]; exact (continuousAt_inv₀ (h2 h)).comp continuous_snd.continuousAt
private lemma h2c1a_in_B_of_C {Lam : ℂ} {ι : Type} {mC mB : ℕ}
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
  have hA := h2c1a_at hO; have hAB := h2c1a_at hOB; have hAC := h2c1a_at hOC
  filter_upwards [h2c1a_ref_Q hRefB, h2c1a_ref_Q hRefC] with x hQB hQC a b z u hu
  rcases (hQB a b z).1 with ⟨v, hv, hvS⟩
  have huS := ((hQC a b z).2 u hu).1
  have huU : atlasCoord O_C.phiY (O_C.Q x a b z) u ∈ O_C.UY u := (hAC.2.1 u _).2 (hAC.2.2.2.2.1 _ u hu)
  have hvU : atlasCoord O_B.phiY (O_B.Q x a b z) v ∈ O_B.UY v := (hAB.2.1 v _).2 (hAB.2.2.2.2.1 _ v hv)
  have hSame := h2c1a_same_trans hA hvS (h2c1a_same_trans hA (h2c1a_same_symm hA huS)
    (⟨(hCB u).1 huU, rfl⟩ : AtlasSame O.OY O.phiY (rC u, atlasCoord O_C.phiY (O_C.Q x a b z) u)
      (rB (pB u), O.phiY (rC u) (rB (pB u)) (atlasCoord O_C.phiY (O_C.Q x a b z) u))))
  have hOvB : atlasCoord O_B.phiY (O_B.Q x a b z) v ∈ O_B.OY v (pB u) :=
    hFullB v (pB u) ⟨⟨hSame.1, hvU⟩, show O.phiY (rB v) (rB (pB u)) _ ∈ O_B.UY (pB u) from hSame.2 ▸ (hCB u).2 huU⟩
  have hT := hAB.2.2.2.2.2.2.1 (O_B.Q x a b z).1 v (pB u) (O_B.Q x a b z).2 hv hOvB
  exact ⟨hT.1, by show O_B.phiY _ (pB u) _ = _; rw [← hT.2]; exact (h2c1a_ref_phiY hRefB v (pB u) _ hOvB).1.trans hSame.2⟩
private lemma h2c1a_coneIso_of_objs {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    {h : CalibratedAffineHom ι κ} (hAn : AnalyticAt ℂ h.base 0) (h0 : h.base 0 = 0) :
    ∃ hF : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
      ∀ᶠ x in 𝓝 (0 : MPt), O1.coneFrame x ≠ 0 ∧ O2.coneFrame (h.base x) ≠ 0 ∧
        f1IsConeLocalSystemIso (O2.coneLocSys (h.base x)) (O1.coneLocSys x) (hF x) ∧
        hF x ((false, false), false) f1CalibratedConePt * O1.coneFrame x = O2.coneFrame (h.base x) := by
  rcases hO1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨W1, hW1n, _, _, _, _, _, _, _, _, _, _, _, _, _, hcf1, h1, hh1i, _, hh1c⟩
  rcases hO2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨W2, hW2n, _, _, _, _, _, _, _, _, _, _, _, _, _, hcf2, h2, hh2i, _, hh2c⟩
  refine ⟨fun x I q => h2 (h.base x) I q / h1 x I q, ?_⟩
  filter_upwards [hW1n, hAn.continuousAt.preimage_mem_nhds (by rwa [h0])] with x hx1 hx2
  have h1i := hh1i x hx1; have h2i := hh2i (h.base x) hx2
  refine ⟨hcf1 x hx1, hcf2 (h.base x) hx2, ⟨fun I q hq => ?_, fun I q hq => div_ne_zero (h2i.2.1 I q hq) (h1i.2.1 I q hq),
    fun I J q hq => ?_⟩, by rw [hh1c x hx1, hh2c (h.base x) hx2]; exact div_mul_cancel₀ _ (hcf1 x hx1)⟩
  · rcases h1i.1 I q hq with ⟨r1, hr1, hc1'⟩; rcases h2i.1 I q hq with ⟨r2, hr2, hc2'⟩
    exact ⟨min r1 r2, lt_min hr1 hr2, fun y hy hdy => by
      dsimp only; rw [hc2' y hy (hdy.trans_le (min_le_right _ _)), hc1' y hy (hdy.trans_le (min_le_left _ _))]⟩
  · have h1j := h1i.2.2 I J q hq; have h2j := h2i.2.2 I J q hq
    simp only [f1TrivialConeLocalSystem, mul_one] at h1j h2j
    rw [eq_div_of_mul_eq (h1i.2.1 J q hq.2) h1j.symm, eq_div_of_mul_eq (h2i.2.1 J q hq.2) h2j.symm]
    have h1I := h1i.2.1 I q hq.1; have h2J := h2i.2.1 J q hq.2
    calc h2 (h.base x) I q / h1 x I q * (h1 x I q / h1 x J q)
        = (h2 (h.base x) I q * h1 x I q) / (h1 x I q * h1 x J q) := div_mul_div_comm _ _ _ _
      _ = h2 (h.base x) I q / h1 x J q := by rw [mul_comm (h2 (h.base x) I q), mul_div_mul_left _ _ h1I]
      _ = (h2 (h.base x) I q * h2 (h.base x) J q) / (h2 (h.base x) J q * h1 x J q) := by
            rw [mul_comm (h2 (h.base x) J q), mul_div_mul_right _ _ h2J]
      _ = h2 (h.base x) I q / h2 (h.base x) J q * (h2 (h.base x) J q / h1 x J q) := (div_mul_div_comm _ _ _ _).symm
private def h2c1a_cast_mod_atlas {n : ℕ} {δ : Type} [Fintype δ] {O : IndependentOperatorTuple (Fin n)} {y₁ y₂ : MPt} (h : y₁ = y₂)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O) (fun _ => y₁) (fun (_ : MPt) (b : Fin n) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom y₁ b)) :
    H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O) (fun _ => y₂) (fun (_ : MPt) (b : Fin n) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom y₂ b) := h ▸ C
private def h2c1a_cast_pt_atlas {n : ℕ} {δ : Type} [Fintype δ] {O : IndependentOperatorTuple (Fin n)} {r : MPt → Fin n → H3ModQ → Prop} {y₁ y₂ : MPt} (h : y₁ = y₂)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O) (fun _ => y₁) r) :
    H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O) (fun _ => y₂) r := h ▸ C
private lemma h2c1a_flat_of_anc {ι α₀ γ : Type} [Fintype α₀] [Fintype γ] {m : ℕ}
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple (Fin m)} {r : Fin m → ι}
    {old : H4OriginalRootAtEndpointV1 (α := α₀) O 0} {rs : MPt → Fin m → H3ModQ → Prop}
    {C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O') (fun _ => (0 : MPt)) rs}
    (hRef : IsOpFiniteRefinementV2 O O' r) (hAnc : j6eRefRootSliceAnchoredTo r old C) :
    C.flat 0 ((false, false), false) f1CalibratedConePt = O'.coneFrame 0 := by
  rcases hAnc with ⟨_, CsA, _, hA, _, hFl, _⟩
  rw [hFl 0, hA.2.2.2.1 0, hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact old.reference

/-! ### Section 2: Axis-Avoiding Common Sky Cover at `x = 0` -/

private lemma h2c1a_avoid_axis {Lam : ℂ} {α : Type} [Fintype α]
    {O_A : IndependentOperatorTuple α} (hOA : IsIndependentOperatorObjectV2 Lam O_A)
    {a : α} {y0 : P9Pt} (hy0 : y0 ∈ O_A.UY a) (hAxis : Bool)
    (hAv : ∀ (b0 : Bool) (w : ℂ), w ∈ Metric.closedBall (0 : ℂ) 1 →
      ¬ AtlasSame O_A.OY O_A.phiY
          (if hAxis then O_A.Q 0 b0 (O_A.modPatch a).2 (w, 0) else O_A.Q 0 (O_A.modPatch a).1 b0 (0, w)) (a, y0)) :
    ∃ V : Set P9Pt, IsOpen V ∧ y0 ∈ V ∧
      ∀ z : ℂ × ℂ, (if hAxis then z.2 else z.1) = 0 →
        AtlasInChart O_A.OY (O_A.Q 0 (O_A.modPatch a).1 (O_A.modPatch a).2 z) a →
        atlasCoord O_A.phiY (O_A.Q 0 (O_A.modPatch a).1 (O_A.modPatch a).2 z) a ∉ V := by
  have hAtA := h2c1a_at hOA; have hSkyA := h2c1a_sky0 hOA
  have hQholA := hSkyA.choose_spec.2.2.1
  have hSkyAt := (hSkyA.choose_spec.2.2.2 0 (mem_of_mem_nhds hSkyA.choose_spec.1)).1
  let τ := O_A.modPatch a
  let mkPt : Bool → MPt → ℂ → α × P9Pt := fun b0 x w =>
    if hAxis then O_A.Q x b0 τ.2 (w, 0) else O_A.Q x τ.1 b0 (0, w)
  have hOne : ∀ b0 : Bool, ∃ k : ℕ, ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      AtlasInChart O_A.OY (mkPt b0 0 w) a →
      atlasCoord O_A.phiY (mkPt b0 0 w) a ∉ Metric.ball y0 (1 / ((k : ℝ) + 1)) := by
    intro b0; by_contra hAll; push Not at hAll
    choose w hwK hwIn hwBall using hAll
    rcases (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hwK with ⟨wstar, hwstar, φ, hMono, hTend⟩
    have hHol : ∃ c, (∀ᶠ p in 𝓝 (0, if hAxis then (wstar, (0 : ℂ)) else ((0 : ℂ), wstar)),
        AtlasInChart O_A.OY (if hAxis then O_A.Q p.1 b0 τ.2 p.2 else O_A.Q p.1 τ.1 b0 p.2) c) ∧
        DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) =>
          atlasCoord O_A.phiY (if hAxis then O_A.Q p.1 b0 τ.2 p.2 else O_A.Q p.1 τ.1 b0 p.2) c)
          (0, if hAxis then (wstar, 0) else (0, wstar)) := by
      cases hAxis
      · exact hQholA τ.1 b0 (0, (0, wstar)) ⟨mem_of_mem_nhds hSkyA.choose_spec.1, Set.mem_univ _⟩
      · exact hQholA b0 τ.2 (0, (wstar, 0)) ⟨mem_of_mem_nhds hSkyA.choose_spec.1, Set.mem_univ _⟩
    rcases hHol with ⟨c, hEvC, hDiffC⟩
    let pairSeq : ℕ → MPt × (ℂ × ℂ) := fun m => (0, if hAxis then (w (φ m), 0) else (0, w (φ m)))
    have hTendPair : Tendsto pairSeq atTop (𝓝 (0, if hAxis then (wstar, 0) else (0, wstar))) := by
      cases hAxis
      · exact tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hTend)
      · exact tendsto_const_nhds.prodMk_nhds (hTend.prodMk_nhds tendsto_const_nhds)
    rcases Filter.eventually_atTop.mp (hTendPair.eventually hEvC) with ⟨M, hM⟩
    let s : ℕ → P9Pt := fun m => atlasCoord O_A.phiY (mkPt b0 0 (w (φ (m + M)))) c
    have hsInC : ∀ m, AtlasInChart O_A.OY (mkPt b0 0 (w (φ (m + M)))) c := fun m => by
      have h := hM (m + M) (Nat.le_add_left M m); cases hAxis <;> simpa [mkPt, pairSeq] using h
    have hsSame : ∀ m, AtlasSame O_A.OY O_A.phiY (c, s m) (a, atlasCoord O_A.phiY (mkPt b0 0 (w (φ (m + M)))) a) := fun m =>
      h2c1a_same_trans hAtA (h2c1a_same_symm hAtA (h2c1a_in_coord (hsInC m))) (h2c1a_in_coord (hwIn (φ (m + M))))
    have hsTend : Tendsto s atTop (𝓝 (atlasCoord O_A.phiY (mkPt b0 0 wstar) c)) := by
      have h1 := hDiffC.continuousAt.tendsto.comp (hTendPair.comp (tendsto_add_atTop_nat M))
      cases hAxis <;> exact h1
    have hphiTend : Tendsto (fun m => O_A.phiY c a (s m)) atTop (𝓝 y0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      rcases exists_nat_one_div_lt hε with ⟨N, hN⟩; refine ⟨N, fun m hm => ?_⟩
      rw [(hsSame m).2]
      have hDist : dist (atlasCoord O_A.phiY (mkPt b0 0 (w (φ (m + M)))) a) y0 < 1 / ((φ (m + M) : ℝ) + 1) := by
        simpa [Metric.mem_ball, mkPt] using hwBall (φ (m + M))
      have hLe : (N : ℝ) + 1 ≤ (φ (m + M) : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (le_trans hm (le_trans (Nat.le_add_right m M) (hMono.id_le (m + M)))) 1
      exact lt_trans (lt_of_lt_of_le hDist (one_div_le_one_div_of_le (by positivity) hLe)) hN
    have hStarInC : AtlasInChart O_A.OY (mkPt b0 0 wstar) c := by
      have h := hEvC.self_of_nhds; cases hAxis <;> simpa [mkPt] using h
    have hHaus := hAtA.2.2.2.2.2.2.2 c a (atlasCoord O_A.phiY (mkPt b0 0 wstar) c)
      ((hAtA.2.1 c _).2 (hAtA.2.2.2.2.1 _ c hStarInC)) y0 hy0 ⟨s, fun m => (hsSame m).1, hsTend, hphiTend⟩
    exact hAv b0 wstar hwstar (h2c1a_same_trans hAtA (h2c1a_in_coord hStarInC) hHaus)
  rcases hOne false with ⟨kf, hkf⟩; rcases hOne true with ⟨kt, hkt⟩
  refine ⟨Metric.ball y0 (1 / ((kf : ℝ) + 1)) ∩ Metric.ball y0 (1 / ((kt : ℝ) + 1)),
    Metric.isOpen_ball.inter Metric.isOpen_ball,
    ⟨Metric.mem_ball_self (by positivity), Metric.mem_ball_self (by positivity)⟩, ?_⟩
  intro z hz hInA hMem
  cases hAxis
  · simp only [Bool.false_eq_true, ↓reduceIte] at hz
    rcases h2c1a_p1_disk τ.2 z.2 with ⟨b0, w, hp2, hw⟩
    have hSameQ := hSkyAt.1 τ.1 τ.2 z τ.1 b0 (0, w) ⟨Or.inl ⟨rfl, hz⟩, hp2⟩
    have hInB := (h2c1a_same_trans hAtA (h2c1a_same_symm hAtA hSameQ) (h2c1a_in_coord hInA)).1
    have hEqC : atlasCoord O_A.phiY (O_A.Q 0 τ.1 b0 (0, w)) a = atlasCoord O_A.phiY (O_A.Q 0 τ.1 τ.2 z) a :=
      (h2c1a_same_trans hAtA (h2c1a_same_symm hAtA hSameQ) (h2c1a_in_coord hInA)).2
    cases b0
    · exact hkf w hw hInB (by simpa [mkPt, hEqC] using hMem.1)
    · exact hkt w hw hInB (by simpa [mkPt, hEqC] using hMem.2)
  · simp only [↓reduceIte] at hz
    rcases h2c1a_p1_disk τ.1 z.1 with ⟨b0, w, hp1, hw⟩
    have hSameQ := hSkyAt.1 τ.1 τ.2 z b0 τ.2 (w, 0) ⟨hp1, Or.inl ⟨rfl, hz⟩⟩
    have hInB := (h2c1a_same_trans hAtA (h2c1a_same_symm hAtA hSameQ) (h2c1a_in_coord hInA)).1
    have hEqC : atlasCoord O_A.phiY (O_A.Q 0 b0 τ.2 (w, 0)) a = atlasCoord O_A.phiY (O_A.Q 0 τ.1 τ.2 z) a :=
      (h2c1a_same_trans hAtA (h2c1a_same_symm hAtA hSameQ) (h2c1a_in_coord hInA)).2
    cases b0
    · exact hkf w hw hInB (by simpa [mkPt, hEqC] using hMem.1)
    · exact hkt w hw hInB (by simpa [mkPt, hEqC] using hMem.2)

private lemma h2c1a_cover_nv {Lam : ℂ} {ι α γ : Type} [Fintype α] [Fintype γ]
    {O : IndependentOperatorTuple ι} {O_A : IndependentOperatorTuple α} {O_B : IndependentOperatorTuple γ}
    {rA : α → ι} {rB : γ → ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hOA : IsIndependentOperatorObjectV2 Lam O_A)
    (hOB : IsIndependentOperatorObjectV2 Lam O_B)
    (hRefA : IsOpFiniteRefinementV2 O O_A rA) (hRefB : IsOpFiniteRefinementV2 O O_B rB)
    (EA : α → Set P9Pt) (hEAo : ∀ a, IsOpen (EA a))
    (hEAc : ∀ a b z i, AtlasInChart O_A.OY (O_A.Q 0 a b z) i → atlasCoord O_A.phiY (O_A.Q 0 a b z) i ∈ EA i) :
    ∃ (n : ℕ) (pA : Fin n → α) (pB : Fin n → γ) (U : Fin n → Set P9Pt),
      h4c2c_chartsCoverSky O_A 0 pA U ∧
      (∀ u, IsOpen (U u) ∧ U u ⊆ O_A.UY (pA u) ∧ U u ⊆ EA (pA u) ∧
        U u ⊆ O.OY (rA (pA u)) (rB (pB u)) ∧
        MapsTo (O.phiY (rA (pA u)) (rB (pB u))) (U u) (O_B.UY (pB u)) ∧
        {q ∈ f1ConicSector | f1PhaseToContact q ∈ U u} ⊆ O.OOp (rA (pA u)) (rB (pB u)) ∧
        MapsTo (f1ContactSymplect (O.phiY (rA (pA u)) (rB (pB u))) (O.cY (rA (pA u)) (rB (pB u))))
          {q ∈ f1ConicSector | f1PhaseToContact q ∈ U u} (O_B.UOp (pB u)) ∧
        ∀ z : ℂ × ℂ,
          AtlasInChart O_A.OY (O_A.Q 0 (O_A.modPatch (pA u)).1 (O_A.modPatch (pA u)).2 z) (pA u) →
          atlasCoord O_A.phiY (O_A.Q 0 (O_A.modPatch (pA u)).1 (O_A.modPatch (pA u)).2 z) (pA u) ∈ U u →
          ((O_A.modPatch (pA u)).1 ≠ (O_B.modPatch (pB u)).1 → z.1 ≠ 0) ∧
          ((O_A.modPatch (pA u)).2 ≠ (O_B.modPatch (pB u)).2 → z.2 ≠ 0)) := by
  have hAt := h2c1a_at hO; have hAtA := h2c1a_at hOA; have hAtB := h2c1a_at hOB
  have hSkyO := h2c1a_sky0 hO; have hSkyA := h2c1a_sky0 hOA; have hSkyB := h2c1a_sky0 hOB
  have hDataO := hSkyO.choose_spec.2.2.2 0 (mem_of_mem_nhds hSkyO.choose_spec.1)
  have hDataA := hSkyA.choose_spec.2.2.2 0 (mem_of_mem_nhds hSkyA.choose_spec.1)
  have hDataB := hSkyB.choose_spec.2.2.2 0 (mem_of_mem_nhds hSkyB.choose_spec.1)
  have hPt : ∀ (ab : Bool × Bool) (z0 : ℂ × ℂ),
      ∃ (a : α) (b : γ) (U0 : Set P9Pt) (Wz : Set (ℂ × ℂ)),
        IsOpen Wz ∧ z0 ∈ Wz ∧
        (∀ z ∈ Wz, (ab.1 ≠ (O_A.modPatch a).1 → z.1 ≠ 0) ∧ (ab.2 ≠ (O_A.modPatch a).2 → z.2 ≠ 0) ∧
          AtlasInChart O_A.OY (O_A.Q 0 (O_A.modPatch a).1 (O_A.modPatch a).2 (p1p1Coord ab (O_A.modPatch a) z)) a ∧
          atlasCoord O_A.phiY (O_A.Q 0 (O_A.modPatch a).1 (O_A.modPatch a).2 (p1p1Coord ab (O_A.modPatch a) z)) a ∈ U0) ∧
        IsOpen U0 ∧ U0 ⊆ O_A.UY a ∧ U0 ⊆ EA a ∧ U0 ⊆ O.OY (rA a) (rB b) ∧
        MapsTo (O.phiY (rA a) (rB b)) U0 (O_B.UY b) ∧
        {q ∈ f1ConicSector | f1PhaseToContact q ∈ U0} ⊆ O.OOp (rA a) (rB b) ∧
        MapsTo (f1ContactSymplect (O.phiY (rA a) (rB b)) (O.cY (rA a) (rB b)))
          {q ∈ f1ConicSector | f1PhaseToContact q ∈ U0} (O_B.UOp b) ∧
        ∀ z : ℂ × ℂ, AtlasInChart O_A.OY (O_A.Q 0 (O_A.modPatch a).1 (O_A.modPatch a).2 z) a →
          atlasCoord O_A.phiY (O_A.Q 0 (O_A.modPatch a).1 (O_A.modPatch a).2 z) a ∈ U0 →
          ((O_A.modPatch a).1 ≠ (O_B.modPatch b).1 → z.1 ≠ 0) ∧
          ((O_A.modPatch a).2 ≠ (O_B.modPatch b).2 → z.2 ≠ 0) := by
    intro ab z0
    rcases (h2c1a_mod0 hOA).2.2.2.1 ab.1 ab.2 z0 with ⟨a, hne1, hne2, haIn⟩
    let τ := O_A.modPatch a; let w0 := p1p1Coord ab τ z0
    let y0 := atlasCoord O_A.phiY (O_A.Q 0 τ.1 τ.2 w0) a
    have hy0_A : y0 ∈ O_A.UY a := (hAtA.2.1 a _).2 (hAtA.2.2.2.2.1 _ a haIn)
    rcases (h2c1a_mod0 hOB).2.2.2.1 τ.1 τ.2 w0 with ⟨b, hneB1, hneB2, hbIn_raw⟩
    let σ := O_B.modPatch b
    have hSameB : AtlasSame O_B.OY O_B.phiY (O_B.Q 0 τ.1 τ.2 w0) (O_B.Q 0 σ.1 σ.2 (p1p1Coord τ σ w0)) :=
      hDataB.1.1 _ _ _ _ _ _ (h2c1a_p1p1Same_coord hneB1 hneB2)
    have hbIn : AtlasInChart O_B.OY (O_B.Q 0 τ.1 τ.2 w0) b :=
      (h2c1a_same_trans hAtB hSameB (h2c1a_in_coord hbIn_raw)).1
    have hSA := ((h2c1a_ref_Q hRefA).self_of_nhds τ.1 τ.2 w0).2 a haIn
    have hSB := ((h2c1a_ref_Q hRefB).self_of_nhds τ.1 τ.2 w0).2 b hbIn
    have hS_ab : AtlasSame O.OY O.phiY (rA a, y0) (rB b, atlasCoord O_B.phiY (O_B.Q 0 τ.1 τ.2 w0) b) :=
      h2c1a_same_trans hAt hSA.1 (h2c1a_same_symm hAt hSB.1)
    have hV1 : ∃ V1 : Set P9Pt, IsOpen V1 ∧ y0 ∈ V1 ∧
        ∀ z : ℂ × ℂ, AtlasInChart O_A.OY (O_A.Q 0 τ.1 τ.2 z) a →
          atlasCoord O_A.phiY (O_A.Q 0 τ.1 τ.2 z) a ∈ V1 → (τ.1 ≠ σ.1 → z.1 ≠ 0) := by
      by_cases h1 : τ.1 ≠ σ.1
      · rcases h2c1a_avoid_axis hOA hy0_A false (fun b0 w _ hS => by
          have hPP := hDataA.1.2.1.1 _ _ _ _ _ _ (h2c1a_same_trans hAtA hS (h2c1a_same_symm hAtA (h2c1a_in_coord haIn)))
          rcases hPP.1 with ⟨hEq, h0⟩ | ⟨_, hnz, _⟩
          · exact hneB1 (hEq ▸ h1) h0.symm
          · exact hnz rfl) with ⟨V1, hV1o, hy01, hV1av⟩
        exact ⟨V1, hV1o, hy01, fun z hIn hMem _ hz0 => hV1av z hz0 hIn hMem⟩
      · exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ _ _ h => (h1 h).elim⟩
    have hV2 : ∃ V2 : Set P9Pt, IsOpen V2 ∧ y0 ∈ V2 ∧
        ∀ z : ℂ × ℂ, AtlasInChart O_A.OY (O_A.Q 0 τ.1 τ.2 z) a →
          atlasCoord O_A.phiY (O_A.Q 0 τ.1 τ.2 z) a ∈ V2 → (τ.2 ≠ σ.2 → z.2 ≠ 0) := by
      by_cases h2 : τ.2 ≠ σ.2
      · rcases h2c1a_avoid_axis hOA hy0_A true (fun b0 w _ hS => by
          have hPP := hDataA.1.2.1.1 _ _ _ _ _ _ (h2c1a_same_trans hAtA hS (h2c1a_same_symm hAtA (h2c1a_in_coord haIn)))
          rcases hPP.2 with ⟨hEq, h0⟩ | ⟨_, hnz, _⟩
          · exact hneB2 (hEq ▸ h2) h0.symm
          · exact hnz rfl) with ⟨V2, hV2o, hy02, hV2av⟩
        exact ⟨V2, hV2o, hy02, fun z hIn hMem _ hz0 => hV2av z hz0 hIn hMem⟩
      · exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ _ _ h => (h2 h).elim⟩
    rcases hV1 with ⟨V1, hV1o, hy0V1, hV1p⟩; rcases hV2 with ⟨V2, hV2o, hy0V2, hV2p⟩
    let U0 : Set P9Pt :=
      O_A.UY a ∩ EA a ∩ (O.OY (rA a) (rB b) ∩ O.phiY (rA a) (rB b) ⁻¹' O_B.UY b) ∩
      ((fun y => f1ContactToPhase y 1) ⁻¹' O.OOp (rA a) (rB b)) ∩
      ((fun y => f1ContactSymplect (O.phiY (rA a) (rB b)) (O.cY (rA a) (rB b)) (f1ContactToPhase y 1)) ⁻¹' O_B.UOp b) ∩
      (V1 ∩ V2)
    have hS1o : IsOpen (O.OY (rA a) (rB b) ∩ O.phiY (rA a) (rB b) ⁻¹' O_B.UY b) :=
      (hAt.2.2.2.1 (rA a) (rB b)).continuousOn.isOpen_inter_preimage (hAt.2.1 (rA a) (rB b)).1 (hAtB.1 b)
    have hO3 : IsOpen (O_A.UY a ∩ EA a ∩ (O.OY (rA a) (rB b) ∩ O.phiY (rA a) (rB b) ⁻¹' O_B.UY b) ∩
        ((fun y => f1ContactToPhase y 1) ⁻¹' O.OOp (rA a) (rB b))) :=
      (((hAtA.1 a).inter (hEAo a)).inter hS1o).inter ((hO.1.2.1 (rA a) (rB b)).1.preimage h2c1a_cont_c2p1)
    have hU0o : IsOpen U0 :=
      (((h2c1a_symp_one_cont hO (rA a) (rB b)).mono fun _ hy => hy.1.2.1).isOpen_inter_preimage hO3 (hOB.1.1 b).1).inter (hV1o.inter hV2o)
    have hO_y0 := h2c1a_same_symm hAt hSA.1
    have hO_y0_eq : atlasCoord O.phiY (O.Q 0 τ.1 τ.2 w0) (rA a) = y0 := hO_y0.2
    have hPh1 : f1ContactToPhase y0 1 ∈ O.OOp (rA a) (rB b) := by
      rw [← hO_y0_eq]; exact (hDataO.2.1 τ.1 τ.2 w0 1 one_ne_zero).2.1 (rA a) (rB b) hO_y0.1 (h2c1a_same_symm hAt hSB.1).1
    have hPh2 : f1ContactSymplect (O.phiY (rA a) (rB b)) (O.cY (rA a) (rB b)) (f1ContactToPhase y0 1) ∈ O_B.UOp b := by
      have hEq : f1ContactSymplect (O.phiY (rA a) (rB b)) (O.cY (rA a) (rB b)) (f1ContactToPhase y0 1) =
          f1ContactToPhase (atlasCoord O_B.phiY (O_B.Q 0 τ.1 τ.2 w0) b) ((O.cY (rA a) (rB b) y0)⁻¹ * 1) := by
        unfold f1ContactSymplect; rw [h2c1a_p2c_c2p y0 one_ne_zero, hS_ab.2]; rfl
      rw [hEq]
      exact (hDataB.2.1 τ.1 τ.2 w0 _ (mul_ne_zero (inv_ne_zero (h2c1a_cY_ne_zero hO _ _ _ hS_ab.1)) one_ne_zero)).1 b hbIn
    have hy0U0 : y0 ∈ U0 :=
      ⟨⟨⟨⟨⟨hy0_A, hEAc τ.1 τ.2 w0 a haIn⟩, hS_ab.1, by show O.phiY (rA a) (rB b) y0 ∈ O_B.UY b; rw [hS_ab.2]; exact (hAtB.2.1 b _).2 (hAtB.2.2.2.2.1 _ b hbIn)⟩,
        hPh1⟩, hPh2⟩, hy0V1, hy0V2⟩
    rcases hSkyA.choose_spec.2.2.1 τ.1 τ.2 (0, w0) ⟨mem_of_mem_nhds hSkyA.choose_spec.1, Set.mem_univ _⟩ with ⟨cA, hcAEv, hcAD⟩
    have hcA_a : AtlasSame O_A.OY O_A.phiY (cA, atlasCoord O_A.phiY (O_A.Q 0 τ.1 τ.2 w0) cA) (a, y0) :=
      h2c1a_same_trans hAtA (h2c1a_same_symm hAtA (h2c1a_in_coord hcAEv.self_of_nhds)) (h2c1a_in_coord haIn)
    have hContW : ContinuousAt (fun z : ℂ × ℂ => atlasCoord O_A.phiY (O_A.Q 0 τ.1 τ.2 (p1p1Coord ab τ z)) cA) z0 :=
      ContinuousAt.comp (g := fun p : MPt × (ℂ × ℂ) => atlasCoord O_A.phiY (O_A.Q p.1 τ.1 τ.2 p.2) cA)
        (f := fun z : ℂ × ℂ => (0, p1p1Coord ab τ z)) hcAD.continuousAt (continuousAt_const.prodMk (h2c1a_p1p1Coord_contAt hne1 hne2))
    have hEvZ : ∀ᶠ z in 𝓝 z0, (ab.1 ≠ τ.1 → z.1 ≠ 0) ∧ (ab.2 ≠ τ.2 → z.2 ≠ 0) ∧
        AtlasInChart O_A.OY (O_A.Q 0 τ.1 τ.2 (p1p1Coord ab τ z)) a ∧
        atlasCoord O_A.phiY (O_A.Q 0 τ.1 τ.2 (p1p1Coord ab τ z)) a ∈ U0 := by
      have hN1 : ∀ᶠ z in 𝓝 z0, ab.1 ≠ τ.1 → z.1 ≠ 0 := by
        by_cases h1 : ab.1 ≠ τ.1
        · filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds (hne1 h1)] with z hz _; exact hz
        · exact Eventually.of_forall fun _ h => (h1 h).elim
      have hN2 : ∀ᶠ z in 𝓝 z0, ab.2 ≠ τ.2 → z.2 ≠ 0 := by
        by_cases h2 : ab.2 ≠ τ.2
        · filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds (hne2 h2)] with z hz _; exact hz
        · exact Eventually.of_forall fun _ h => (h2 h).elim
      have hCev : ∀ᶠ z in 𝓝 z0, AtlasInChart O_A.OY (O_A.Q 0 τ.1 τ.2 (p1p1Coord ab τ z)) cA :=
        ((continuousAt_const.prodMk (h2c1a_p1p1Coord_contAt hne1 hne2)) : ContinuousAt (fun z => ((0 : MPt), p1p1Coord ab τ z)) z0).eventually hcAEv
      have hP1 : ∀ᶠ z in 𝓝 z0, atlasCoord O_A.phiY (O_A.Q 0 τ.1 τ.2 (p1p1Coord ab τ z)) cA ∈ O_A.OY cA a :=
        hContW.preimage_mem_nhds ((hAtA.2.1 cA a).1.mem_nhds hcA_a.1)
      have hCp : ContinuousAt (O_A.phiY cA a) (atlasCoord O_A.phiY (O_A.Q 0 τ.1 τ.2 w0) cA) :=
        (hAtA.2.2.2.1 cA a).continuousOn.continuousAt ((hAtA.2.1 cA a).1.mem_nhds hcA_a.1)
      have hP2 : ∀ᶠ z in 𝓝 z0, O_A.phiY cA a (atlasCoord O_A.phiY (O_A.Q 0 τ.1 τ.2 (p1p1Coord ab τ z)) cA) ∈ U0 :=
        (ContinuousAt.comp (g := O_A.phiY cA a) (f := fun z => atlasCoord O_A.phiY (O_A.Q 0 τ.1 τ.2 (p1p1Coord ab τ z)) cA) hCp hContW).preimage_mem_nhds
          (by dsimp only [Function.comp]; rw [hcA_a.2]; exact hU0o.mem_nhds hy0U0)
      filter_upwards [hN1, hN2, hCev, hP1, hP2] with z hn1 hn2 hca hp1 hp2
      have hS := h2c1a_same_trans hAtA (h2c1a_in_coord hca)
        (⟨hp1, rfl⟩ : AtlasSame O_A.OY O_A.phiY (cA, atlasCoord O_A.phiY (O_A.Q 0 τ.1 τ.2 (p1p1Coord ab τ z)) cA)
          (a, O_A.phiY cA a (atlasCoord O_A.phiY (O_A.Q 0 τ.1 τ.2 (p1p1Coord ab τ z)) cA)))
      exact ⟨hn1, hn2, hS.1, show O_A.phiY _ a _ ∈ U0 by rw [hS.2]; exact hp2⟩
    rcases _root_.mem_nhds_iff.mp hEvZ with ⟨Wz, hWzSub, hWzo, hz0W⟩
    refine ⟨a, b, U0, Wz, hWzo, hz0W, hWzSub, hU0o, fun _ hy => hy.1.1.1.1.1, fun _ hy => hy.1.1.1.1.2,
      fun _ hy => hy.1.1.1.2.1, fun _ hy => hy.1.1.1.2.2, ?_, ?_,
      fun z hIn hMem => ⟨hV1p z hIn hMem.2.1, hV2p z hIn hMem.2.2⟩⟩
    · intro q hq; rw [h2c1a_c2p_p2c q hq.1]; exact (hO.1.2.1 (rA a) (rB b)).2.1 _ hq.2.1.1.2 (q.2 0) hq.1
    · intro q hq; show f1ContactSymplect _ _ q ∈ O_B.UOp b
      rw [h2c1a_c2p_p2c q hq.1, h2c1a_symp_scale _ _ _ hq.1]; exact (hOB.1.1 b).2 _ hq.2.1.2 (q.2 0) hq.1
  let K : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  choose aPt bPt UPt WzPt hWzO hz0 hWzCov hU0Prop using hPt
  have hFin : ∀ ab : Bool × Bool, ∃ s : Finset (ℂ × ℂ), K ⊆ ⋃ z0 ∈ s, WzPt ab z0 :=
    fun ab => hK.elim_finite_subcover (WzPt ab) (hWzO ab) (fun z0 _ => Set.mem_iUnion.mpr ⟨z0, hz0 ab z0⟩)
  choose sFin hsFin using hFin
  let allPts : Finset ((Bool × Bool) × (ℂ × ℂ)) :=
    Finset.biUnion Finset.univ fun ab => (sFin ab).image fun z0 => (ab, z0)
  let e : Fin allPts.card ≃ allPts := (Fintype.equivFinOfCardEq (Fintype.card_coe allPts)).symm
  refine ⟨allPts.card, fun u => aPt (e u).1.1 (e u).1.2, fun u => bPt (e u).1.1 (e u).1.2,
    fun u => UPt (e u).1.1 (e u).1.2, ?_, fun u => hU0Prop (e u).1.1 (e u).1.2⟩
  intro a1 b1 z
  rcases h2c1a_p1_disk a1 z.1 with ⟨a2, w1, hp1, hw1⟩
  rcases h2c1a_p1_disk b1 z.2 with ⟨b2, w2, hp2, hw2⟩
  rcases Set.mem_iUnion₂.mp (hsFin (a2, b2) (show (w1, w2) ∈ K from ⟨hw1, hw2⟩)) with ⟨z0, hz0s, hwWz⟩
  have hMem : ((a2, b2), z0) ∈ allPts :=
    Finset.mem_biUnion.mpr ⟨(a2, b2), Finset.mem_univ _, Finset.mem_image.mpr ⟨z0, hz0s, rfl⟩⟩
  let u : Fin allPts.card := e.symm ⟨((a2, b2), z0), hMem⟩
  have heu : (e u).1 = ((a2, b2), z0) := by simp [u]
  have hP := hWzCov (a2, b2) z0 (w1, w2) hwWz
  let τ := O_A.modPatch (aPt (a2, b2) z0)
  have h1' : a1 ≠ τ.1 → z.1 ≠ 0 := fun hne => by
    rcases hp1 with ⟨rfl, rfl⟩ | ⟨_, hnz, _⟩
    · exact hP.1 hne
    · exact hnz
  have h2' : b1 ≠ τ.2 → z.2 ≠ 0 := fun hne => by
    rcases hp2 with ⟨rfl, rfl⟩ | ⟨_, hnz, _⟩
    · exact hP.2.1 hne
    · exact hnz
  have hEqCoord : p1p1Coord (a1, b1) τ z = p1p1Coord (a2, b2) τ (w1, w2) := by
    ext
    · rcases hp1 with ⟨rfl, rfl⟩ | ⟨hne, _, rfl⟩
      · rfl
      · change p1FactorCoord a1 τ.1 z.1 = p1FactorCoord a2 τ.1 z.1⁻¹
        cases a1 <;> cases a2 <;> cases τ.1 <;> simp [p1FactorCoord] at hne ⊢
    · rcases hp2 with ⟨rfl, rfl⟩ | ⟨hne, _, rfl⟩
      · rfl
      · change p1FactorCoord b1 τ.2 z.2 = p1FactorCoord b2 τ.2 z.2⁻¹
        cases b1 <;> cases b2 <;> cases τ.2 <;> simp [p1FactorCoord] at hne ⊢
  refine ⟨u, ?_⟩
  change (a1 ≠ (O_A.modPatch (aPt (e u).1.1 (e u).1.2)).1 → z.1 ≠ 0) ∧
    (b1 ≠ (O_A.modPatch (aPt (e u).1.1 (e u).1.2)).2 → z.2 ≠ 0) ∧
    AtlasInChart O_A.OY (O_A.Q 0 (O_A.modPatch (aPt (e u).1.1 (e u).1.2)).1 (O_A.modPatch (aPt (e u).1.1 (e u).1.2)).2
      (p1p1Coord (a1, b1) (O_A.modPatch (aPt (e u).1.1 (e u).1.2)) z)) (aPt (e u).1.1 (e u).1.2) ∧
    atlasCoord O_A.phiY (O_A.Q 0 (O_A.modPatch (aPt (e u).1.1 (e u).1.2)).1 (O_A.modPatch (aPt (e u).1.1 (e u).1.2)).2
      (p1p1Coord (a1, b1) (O_A.modPatch (aPt (e u).1.1 (e u).1.2)) z)) (aPt (e u).1.1 (e u).1.2) ∈ UPt (e u).1.1 (e u).1.2
  rw [heu, hEqCoord]; exact ⟨h1', h2', hP.2.2.1, hP.2.2.2⟩

/-! ### Section 3: Guarded Source-Refinement Restriction `(q2, id)` of `L₂.cTo` -/

private lemma h2c1a_guarded_src_restr
    (h57aff : T_5_7_affine_recognition_v1) (h57cal : T_5_7_calibrated_affine_equivalence_v1)
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1) (hRefDesc : T_h_4c2c_refinement_op_module_descent_v1)
    (hGluing : T_h_4c2c_fixed_slice_designated_root_gluing_v1) (hFaith : T_h_4c2c_rooted_faithfulness_v1) (hh2b1 : T_j_6e_h2b1_id_restr_and_shadow_v1)
    {Lam : ℂ} {m2 mM n2 kMM kTM kN1 kN2 : ℕ} {O2S : IndependentOperatorTuple (Fin m2)} {O2M : IndependentOperatorTuple (Fin mM)}
    {O3T : IndependentOperatorTuple (Fin n2)} {q2 : Fin mM → Fin m2} {h_from_q2 : CalibratedAffineHom (Fin mM) (Fin m2)}
    {c2 : OpPhysicalComparison (Fin m2) (Fin n2)} {c2_aux : OpPhysicalComparison (Fin mM) (Fin n2)}
    (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kN1) (fun _ => O2S) (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O2S.modDom 0 a))
    (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kN2) (fun _ => O3T) (fun _ => (0 : MPt)) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O3T.modDom 0 b))
    (Cm_M : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kMM) (fun _ => O2M) (fun _ => (0 : MPt)) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2M.modDom 0 b))
    (Ct_M : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kTM) (fun _ => O3T) (fun _ => (0 : MPt)) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ O3T.modDom 0 c))
    (hc20 : c2.affHom.base 0 = 0) (hAux0 : c2_aux.affHom.base 0 = 0)
    (hO2S : IsIndependentOperatorObjectV2 Lam O2S) (hO2M : IsIndependentOperatorObjectV2 Lam O2M) (hO3T : IsIndependentOperatorObjectV2 Lam O3T)
    (hRq2 : IsOpFiniteRefinementV2 O2S O2M q2) (hfq2b : h_from_q2.base = id) (hfq2v : h_from_q2.Vsrc = O2M.UY) (hfq2f : h_from_q2.f = fun p => (q2 p.1, p.2))
    (hfq2c : IsCalibratedAffineComparison (opToCalibratedAffine O2M) (opToCalibratedAffine O2S) h_from_q2)
    (hSubV : ∀ b, O2M.UY b ⊆ c2.affHom.Vsrc (q2 b)) (hs2 : c2.spin = 1) (hsAux : c2_aux.spin = 1) (hbAux : c2_aux.affHom.base = c2.affHom.base)
    (hkAux : ∀ b c, c2_aux.kOp b c = c2.kOp (q2 b) c) (hTAux : ∀ b1 b2 c1 c2', c2_aux.TOp b1 b2 c1 c2' = c2.TOp (q2 b1) (q2 b2) c1 c2')
    (hFAux : ∀ b c, c2_aux.FMod b c = c2.FMod (q2 b) c) (hStdM : h4RootSliceStandardAtV1 Cm_M) (hStdT : h4RootSliceStandardAtV1 Ct_M)
    (hFlM : Cm_M.flat 0 ((false, false), false) f1CalibratedConePt = O2M.coneFrame 0)
    (hFlT : Ct_M.flat 0 ((false, false), false) f1CalibratedConePt = O3T.coneFrame 0)
    (hc2 : IsRootedOpPhysicalComparisonV1 O2S O3T 1 (fun _ => 1) id id c2 N1 (hc20.symm ▸ N2))
    (hc2Aux : IsRootedOpPhysicalComparisonV1 O2M O3T 1 (fun _ => 1) id id c2_aux Cm_M (hAux0.symm ▸ Ct_M)) :
    ∃ (c₂_M : OpPhysicalComparison (Fin mM) (Fin n2)) (h2M0 : c₂_M.affHom.base 0 = 0),
      c₂_M.spin = 1 ∧ c₂_M.affHom.base = c2.affHom.base ∧ (∀ b c, c₂_M.kOp b c = c2.kOp (q2 b) c) ∧
      (∀ b1 b2 c1 c2', c₂_M.TOp b1 b2 c1 c2' = c2.TOp (q2 b1) (q2 b2) c1 c2') ∧ (∀ b c, c₂_M.FMod b c = c2.FMod (q2 b) c) ∧
      (∀ b c q, q ∈ opCompDtgt O2M O3T c₂_M.affHom b c → q ∈ opCompDtgt O2S O3T c2.affHom (q2 b) c ∧ opCompPhaseMap O2M c₂_M.affHom b c q = opCompPhaseMap O2S c2.affHom (q2 b) c q) ∧
      IsRootedOpPhysicalComparisonV1 O2M O3T 1 (fun _ => 1) id id c₂_M Cm_M (h2M0.symm ▸ Ct_M) := by
  have hRefId := h2c1a_ref_id hO3T; have hIdAff := h57aff.2.1.1 Lam (Fin n2) (opToCalibratedAffine O3T) (h2c1a_cal hO3T)
  have hAff2 := h2c1a_phys_to_aff hc20 (hs2 ▸ hc2.1)
  have hEx := hAffGerm.2.2.2.2.2.2 hO2S hO3T hO2M hO3T hRq2 hRefId
    (by rw [hc20]; exact h2c1a_sky0 hO3T) (h2c1a_sky0 hO2M) (by rw [hc20]; exact h2c1a_sky0 hO3T)
    (h2c1a_near0 hRq2) (by rw [hc20]; exact h2c1a_near0 hRefId)
    hfq2b hfq2v hfq2f hfq2c rfl rfl rfl hIdAff
    (by rw [hc20]; intro a b z j hj; exact ((h2c1a_at hO3T).2.1 j _).2 ((h2c1a_at hO3T).2.2.2.2.1 _ j hj))
    (hs2 ▸ hc2.1) hc2.2.2.1 (fun a b z j hj => (hc2.2.2.2.1 a b z j hj).1)
    (by rw [hc20]; exact h2c1a_finv_sky h57aff (h2c1a_cal hO2S) (h2c1a_cal hO3T) hAff2)
  rcases hEx with ⟨h2M, h2Mb, h2MVs, h2MVt, _, h2MfI, h2MMp, h2MU, h2MArr, h2MCS, h2MCT, _⟩
  have h2M0 : h2M.base 0 = 0 := (congrFun h2Mb 0).trans hc20
  have h2MCT0 : ∀ a b z j, AtlasInChart O3T.OY (O3T.Q 0 a b z) j → atlasCoord O3T.phiY (O3T.Q 0 a b z) j ∈ h2M.Vtgt j :=
    fun a b z j hj => by have h := h2MCT a b z j (by rwa [hc20]); rwa [hc20] at h
  let c2M : OpPhysicalComparison (Fin mM) (Fin n2) :=
    ⟨h2M, 1, fun b c => c2.kOp (q2 b) c, fun b1 b2 c1 c2' => c2.TOp (q2 b1) (q2 b2) c1 c2', fun b c => c2.FMod (q2 b) c⟩
  have hA2S := h2c1a_at hO2S; have hA3T := h2c1a_at hO3T
  have hDt : ∀ b c q, q ∈ opCompDtgt O2M O3T h2M b c →
      q ∈ opCompDtgt O2S O3T c2.affHom (q2 b) c ∧ opCompPhaseMap O2M h2M b c q = opCompPhaseMap O2S c2.affHom (q2 b) c q := by
    intro b c q hq
    have hInS : AtlasInChart O2S.OY (q2 (h2M.fInv (c, f1PhaseToContact q)).1, (h2M.fInv (c, f1PhaseToContact q)).2) (q2 b) :=
      (hRq2.2.1 _ b).1 hq.2.2.1
    have hCoordS : atlasCoord O2M.phiY (h2M.fInv (c, f1PhaseToContact q)) b =
        atlasCoord O2S.phiY (q2 (h2M.fInv (c, f1PhaseToContact q)).1, (h2M.fInv (c, f1PhaseToContact q)).2) (q2 b) :=
      (h2c1a_ref_phiY hRq2 _ b _ hq.2.2.1).1
    have hIn2 := h2c1a_same_trans hA2S (h2MfI c _ hq.2.1) (h2c1a_in_coord hInS)
    have hIn2Eq : atlasCoord O2S.phiY (c2.affHom.fInv (c, f1PhaseToContact q)) (q2 b) =
        atlasCoord O2M.phiY (h2M.fInv (c, f1PhaseToContact q)) b := hIn2.2.trans hCoordS.symm
    have hPh : opCompPhaseMap O2M h2M b c q = opCompPhaseMap O2S c2.affHom (q2 b) c q := by
      unfold opCompPhaseMap; dsimp only; rw [← hIn2Eq, h2MU]; rfl
    exact ⟨⟨hq.1, (h2MVt c hq.2.1).2, hIn2.1, hPh ▸ (hRq2.1 b).2.2 hq.2.2.2⟩, hPh⟩
  have hDov : ∀ b1 b2 c1 c2' q, q ∈ opCompDov O2M O3T h2M b1 b2 c1 c2' →
      q ∈ opCompDov O2S O3T c2.affHom (q2 b1) (q2 b2) c1 c2' ∧
      f1ContactSymplect (O3T.phiY c1 c2') (O3T.cY c1 c2') q = f1ContactSymplect (O3T.phiY c1 c2') (O3T.cY c1 c2') q := by
    intro b1 b2 c1 c2' q hq
    have hD1 := hDt b1 c1 q ⟨(hO3T.1.2.1 c1 c2').2.2 hq.1, hq.2.1, hq.2.2.2.1, (hO2M.1.2.1 b1 b2).2.2 hq.2.2.2.2.2.1⟩
    have hP2cS : f1PhaseToContact (f1ContactSymplect (O3T.phiY c1 c2') (O3T.cY c1 c2') q) = O3T.phiY c1 c2' (f1PhaseToContact q) :=
      h2c1a_p2c_c2p _ (mul_ne_zero (inv_ne_zero (h2c1a_cY_ne_zero hO3T c1 c2' _ ((hO3T.2.2.2.2.2.1 c1 c2').1 hq.1)))
        ((hO3T.2.2.2.2.1 c1).1 ((hO3T.1.2.1 c1 c2').2.2 hq.1)))
    have hD2 := hDt b2 c2' (f1ContactSymplect (O3T.phiY c1 c2') (O3T.cY c1 c2') q)
      ⟨(hO3T.1.2.1 c2' c1).2.2 ((hO3T.2.2.2.2.2.1 c1 c2').2 hq.1),
        by rw [hP2cS]; exact hq.2.2.1, by rw [hP2cS]; exact hq.2.2.2.2.1, hq.2.2.2.2.2.2⟩
    exact ⟨⟨hq.1, hD1.1.2.1, (h2MVt c2' hq.2.2.1).2, hD1.1.2.2.1, by rw [← hP2cS]; exact hD2.1.2.2.1,
      hD1.2 ▸ (hRq2.2.1 b1 b2).2 hq.2.2.2.2.2.1, hD2.1.2.2.2⟩, rfl⟩
  have hD3 : ∀ b1 b2 b3 c1 c2' c3 q, q ∈ opCompD3 O2M O3T h2M b1 b2 b3 c1 c2' c3 →
      q ∈ opCompD3 O2S O3T c2.affHom (q2 b1) (q2 b2) (q2 b3) c1 c2' c3 := by
    intro b1 b2 b3 c1 c2' c3 q hq
    have h12 := (hO3T.1.2.2.1 c1 c2' c3).2.2.1 hq.1
    have hD1 := hDt b1 c1 q ⟨(hO3T.1.2.1 c1 c2').2.2 h12, hq.2.1, hq.2.2.2.2.1,
      (hO2M.1.2.1 b1 b2).2.2 ((hO2M.1.2.2.1 b1 b2 b3).2.2.1 hq.2.2.2.2.2.2.2)⟩
    have hInS : ∀ b c w, w ∈ h2M.Vtgt c → AtlasInChart O2M.OY (h2M.fInv (c, w)) b →
        AtlasInChart O2S.OY (c2.affHom.fInv (c, w)) (q2 b) := fun b c w hw hIn =>
      (h2c1a_same_trans hA2S (h2MfI c w hw) (h2c1a_in_coord ((hRq2.2.1 _ b).1 hIn))).1
    exact ⟨hq.1, hD1.1.2.1, (h2MVt c2' hq.2.2.1).2, (h2MVt c3 hq.2.2.2.1).2, hD1.1.2.2.1,
      hInS b2 c2' _ hq.2.2.1 hq.2.2.2.2.2.1, hInS b3 c3 _ hq.2.2.2.1 hq.2.2.2.2.2.2.1,
      hD1.2 ▸ hRq2.2.2.1 b1 b2 b3 hq.2.2.2.2.2.2.2⟩
  have hKLoc : ∀ b c, f1IsSheafLocalOpMap (O2M.UOp b) (opCompDtgt O2M O3T h2M b c)
      (fun P => c2.kOp (q2 b) c P) (opCompPhaseMap O2M h2M b c) := by
    intro b c Vs Vt hVso hVsc hVsSub hVto hVtc hVtSub hMap
    have hBase := hc2.2.2.2.2.1 (q2 b) c Vs Vt hVso hVsc (hVsSub.trans (hRq2.1 b).2.2)
      hVto hVtc (fun q hq => (hDt b c q (hVtSub hq)).1) (fun q hq => (hDt b c q (hVtSub hq)).2 ▸ hMap hq)
    exact ⟨hBase.1, hBase.2.1, hBase.2.2.1, hBase.2.2.2.1,
      fun m P hP => ⟨(hBase.2.2.2.2.1 m P hP).1,
        fun q hq => by dsimp only; rw [(hDt b c q (hVtSub hq)).2]; exact (hBase.2.2.2.2.1 m P hP).2 q hq⟩,
      hBase.2.2.2.2.2.1, hBase.2.2.2.2.2.2⟩
  have hC2 := hRefDesc.1 hO2S hO3T hO2M hO3T hRq2 hRefId hc2 h2MfI h2MU (hs2.symm ▸ h2MArr) hDt hDov hKLoc
  have hC3 := hRefDesc.2.1 hO2S hO3T hO2M hO3T hRq2 hRefId hSubV hc2 (fun c _ hw => h2MVt c hw) h2MfI h2MU (hs2.symm ▸ h2MArr) hD3 hKLoc
  have hMpSub : ∀ b c Ws Wt, OpCompModPair O2M O3T h2M b c Ws Wt → OpCompModPair O2S O3T c2.affHom (q2 b) c Ws Wt := by
    intro b c Ws Wt hP
    have hMP := (hRq2.1 b).1; have hSub1 := ((h2c1a_ref_mod hRq2).self_of_nhds).1 b
    have hMapsQ : ∀ q1 q2', AtlasMapsTo O2M.OY O2M.phiY O3T.OY O3T.phiY h2M.Vsrc h2M.f
        (O2M.Q 0 (O2M.modPatch b).1 (O2M.modPatch b).2 q1) (O3T.Q (h2M.base 0) (O3T.modPatch c).1 (O3T.modPatch c).2 q2') →
        AtlasMapsTo O2S.OY O2S.phiY O3T.OY O3T.phiY c2.affHom.Vsrc c2.affHom.f
        (O2S.Q 0 (O2S.modPatch (q2 b)).1 (O2S.modPatch (q2 b)).2 q1) (O3T.Q (c2.affHom.base 0) (O3T.modPatch c).1 (O3T.modPatch c).2 q2') := by
      intro q1 q2' hM
      rcases ((h2c1a_ref_Q hRq2).self_of_nhds (O2M.modPatch b).1 (O2M.modPatch b).2 q1).1 with ⟨a', ha', ha'S⟩
      have hS1 : AtlasSame O2S.OY O2S.phiY (O2S.Q 0 (O2S.modPatch (q2 b)).1 (O2S.modPatch (q2 b)).2 q1)
          (q2 (O2M.Q 0 (O2M.modPatch b).1 (O2M.modPatch b).2 q1).1, (O2M.Q 0 (O2M.modPatch b).1 (O2M.modPatch b).2 q1).2) := by
        rw [← hMP]; exact h2c1a_same_trans hA2S (h2c1a_same_symm hA2S ha'S)
          (h2c1a_same_symm hA2S (⟨(hRq2.2.1 _ a').1 ha', (h2c1a_ref_phiY hRq2 _ a' _ ha').1.symm⟩ : AtlasSame O2S.OY O2S.phiY _ (q2 a', _)))
      rcases h2MMp _ _ hM with ⟨p0, hp0S, hp0V, hp0F⟩
      exact ⟨p0, h2c1a_same_trans hA2S hS1 hp0S, hp0V, by rw [← h2Mb]; exact hp0F⟩
    have hDsrc : opCompModDsrc O2M O3T h2M b c ⊆ opCompModDsrc O2S O3T c2.affHom (q2 b) c := by
      intro pt hpt
      have hSym := h2c1a_same_symm hA2S (((h2c1a_ref_Q hRq2).self_of_nhds (O2M.modPatch b).1 (O2M.modPatch b).2 pt.1).2 b hpt.2.1).1
      set yM := atlasCoord O2M.phiY (O2M.Q 0 (O2M.modPatch b).1 (O2M.modPatch b).2 pt.1) b
      have hSymEq : atlasCoord O2S.phiY (O2S.Q 0 (O2M.modPatch b).1 (O2M.modPatch b).2 pt.1) (q2 b) = yM := hSym.2
      have hMF : AtlasMapsTo O2M.OY O2M.phiY O3T.OY O3T.phiY h2M.Vsrc h2M.f (b, yM) (c, atlasCoord O3T.phiY (h2M.f (b, yM)) c) :=
        ⟨(b, yM), h2c1a_same_refl (h2c1a_at hO2M) (h2MVs b hpt.2.2.1).1, hpt.2.2.1, h2c1a_in_coord hpt.2.2.2.1⟩
      rcases h2MMp _ _ hMF with ⟨p0, hp0S, hp0V, hp0F⟩
      have hSF := h2c1a_same_trans hA3T (hAff2.2.2.2.2.2.1.1 (q2 b, yM) p0 (h2MVs b hpt.2.2.1).2 hp0V hp0S) hp0F
      have hSFEq : atlasCoord O3T.phiY (c2.affHom.f (q2 b, yM)) c = atlasCoord O3T.phiY (h2M.f (b, yM)) c := hSF.2
      have hU : h2M.unit b c = c2.affHom.unit (q2 b) c := h2MU b c
      exact ⟨hSub1 hpt.1, by rw [← hMP]; exact hSym.1, by rw [← hMP, hSymEq]; exact (h2MVs b hpt.2.2.1).2,
        by rw [← hMP, hSymEq]; exact hSF.1, by rw [← hMP, hSymEq, hSFEq, ← hU]; exact (hDt b c _ hpt.2.2.2.2).1⟩
    have hDtgt : opCompModDtgt O2M O3T h2M b c ⊆ opCompModDtgt O2S O3T c2.affHom (q2 b) c := fun pt' hpt' => by
      have hMb0 : h2M.base 0 = c2.affHom.base 0 := congrFun h2Mb 0
      exact ⟨hMb0 ▸ hpt'.1, hMb0 ▸ hpt'.2.1, (hDt b c _ (by have h := hpt'.2.2; rwa [hMb0] at h)).1⟩
    exact ⟨hP.1, hP.2.1, fun pt hpt => let ⟨h1, q2', hq2', hM⟩ := hP.2.2.1 hpt; ⟨hDsrc h1, q2', hDtgt hq2', hMapsQ pt.1 q2' hM⟩,
      hP.2.2.2.1, hP.2.2.2.2.1, fun pt' hpt' => let ⟨h1, q1, hq1, hM⟩ := hP.2.2.2.2.2.1 hpt'; ⟨hDtgt h1, q1, hDsrc hq1, hMapsQ q1 pt'.1 hM⟩,
      fun pt' hpt' => let ⟨q1, hq1, hM⟩ := hP.2.2.2.2.2.2 pt' hpt'; ⟨q1, hq1, hMapsQ q1 pt'.1 hM⟩⟩
  have hC4 : ∀ b c,
      (∀ Ws Wt, OpCompModPair O2M O3T h2M b c Ws Wt →
        (∀ d m1 m2, opModIsAnalytic d Ws m1 → opModIsAnalytic d Ws m2 → opModEqOn Ws m1 m2 → opModEqOn Wt (c2M.FMod b c m1) (c2M.FMod b c m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d Ws m1 → opModIsAnalytic d Ws m2 → opModEqOn Wt (c2M.FMod b c (opModAdd m1 m2)) (opModAdd (c2M.FMod b c m1) (c2M.FMod b c m2))) ∧
        (∀ d (s : ℂ) v, opModIsAnalytic d Ws v → opModEqOn Wt (c2M.FMod b c (opModSmul s v)) (opModSmul s (c2M.FMod b c v))) ∧
        (∀ d v, opModIsAnalytic d Ws v → opModIsAnalytic d Wt (c2M.FMod b c v))) ∧
      (∃ inv : OpModSec → OpModSec, ∀ Ws Wt, OpCompModBiPair O2M O3T h2M b c Ws Wt →
        (∀ d m1 m2, opModIsAnalytic d Wt m1 → opModIsAnalytic d Wt m2 → opModEqOn Wt m1 m2 → opModEqOn Ws (inv m1) (inv m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d Wt m1 → opModIsAnalytic d Wt m2 → opModEqOn Ws (inv (opModAdd m1 m2)) (opModAdd (inv m1) (inv m2))) ∧
        (∀ d (s : ℂ) v, opModIsAnalytic d Wt v → opModEqOn Ws (inv (opModSmul s v)) (opModSmul s (inv v))) ∧
        (∀ d v, opModIsAnalytic d Wt v → opModIsAnalytic d Ws (inv v)) ∧
        (∀ d v, opModIsAnalytic d Ws v → opModEqOn Ws (inv (c2M.FMod b c v)) v) ∧
        (∀ d v, opModIsAnalytic d Wt v → opModEqOn Wt (c2M.FMod b c (inv v)) v)) ∧
      (∀ Us Ut Ws Wt, OpCompModPair O2M O3T h2M b c Ws Wt →
        OpModDomLiftsInto O2M 0 b Us Ws → OpModDomLiftsInto O3T (h2M.base 0) c Ut Wt →
        Ut ⊆ opCompDtgt O2M O3T h2M b c → MapsTo (opCompPhaseMap O2M h2M b c) Ut Us →
        ∀ m d P v, f1ZIsAnalytic m Us P → opModIsAnalytic d Ws v →
          opModEqOn Wt (c2M.FMod b c (O2M.modAct 0 b P v)) (O3T.modAct (h2M.base 0) c (c2M.kOp b c P) (c2M.FMod b c v))) := by
    intro b c
    rcases hc2.2.2.2.2.2.2.2.1 (q2 b) c with ⟨hLin, ⟨inv, hInv⟩, hSemi⟩
    refine ⟨fun Ws Wt hP => hLin Ws Wt (hMpSub b c Ws Wt hP), ⟨inv, fun Ws Wt hBi => hInv Ws Wt ⟨hMpSub b c Ws Wt hBi.1, fun pt hpt => ?_⟩⟩,
      fun Us Ut Ws Wt hP hLs hLt hUt hMap m d P v hP' hv => ?_⟩
    · rcases hBi.2 pt hpt with ⟨q', hq', hM⟩
      have hMP := (hRq2.1 b).1
      rcases ((h2c1a_ref_Q hRq2).self_of_nhds (O2M.modPatch b).1 (O2M.modPatch b).2 pt.1).1 with ⟨a', ha', ha'S⟩
      have hS1 : AtlasSame O2S.OY O2S.phiY (O2S.Q 0 (O2S.modPatch (q2 b)).1 (O2S.modPatch (q2 b)).2 pt.1)
          (q2 (O2M.Q 0 (O2M.modPatch b).1 (O2M.modPatch b).2 pt.1).1, (O2M.Q 0 (O2M.modPatch b).1 (O2M.modPatch b).2 pt.1).2) := by
        rw [← hMP]; exact h2c1a_same_trans hA2S (h2c1a_same_symm hA2S ha'S)
          (h2c1a_same_symm hA2S (⟨(hRq2.2.1 _ a').1 ha', (h2c1a_ref_phiY hRq2 _ a' _ ha').1.symm⟩ : AtlasSame O2S.OY O2S.phiY _ (q2 a', _)))
      rcases h2MMp _ _ hM with ⟨p0, hp0S, hp0V, hp0F⟩
      exact ⟨q', hq', p0, h2c1a_same_trans hA2S hS1 hp0S, hp0V, by rw [← h2Mb]; exact hp0F⟩
    · have hMP := (hRq2.1 b).1
      have hLsS : OpModDomLiftsInto O2S 0 (q2 b) Us Ws :=
        ⟨hLs.1, hLs.2.1, hLs.2.2.1.trans (hRq2.1 b).2.2, hLs.2.2.2.1, hLs.2.2.2.2.1,
         hLs.2.2.2.2.2.1.trans (((h2c1a_ref_mod hRq2).self_of_nhds).1 b), fun pt hpt => by
           have hS := h2c1a_same_symm hA2S (((h2c1a_ref_Q hRq2).self_of_nhds (O2M.modPatch b).1 (O2M.modPatch b).2 pt.1).2 b (hLs.2.2.2.2.2.2 pt hpt).1).1
           have hSEq : atlasCoord O2S.phiY (O2S.Q 0 (O2M.modPatch b).1 (O2M.modPatch b).2 pt.1) (q2 b) =
               atlasCoord O2M.phiY (O2M.Q 0 (O2M.modPatch b).1 (O2M.modPatch b).2 pt.1) b := hS.2
           rw [← hMP]; exact ⟨hS.1, by rw [hSEq]; exact (hLs.2.2.2.2.2.2 pt hpt).2⟩⟩
      have hE1 := (hLin Ws Wt (hMpSub b c Ws Wt hP)).1 (m + d) _ _
        ((h2c1a_mod0 hO2M).2.2.2.2.2.1 b Us Ws m d P v hLs hP' hv)
        ((h2c1a_mod0 hO2S).2.2.2.2.2.1 (q2 b) Us Ws m d P v hLsS hP' hv)
        (((h2c1a_ref_mod hRq2).self_of_nhds).2.1 b Us Ws m d P v hLs hP' hv)
      have hE2 := hSemi Us Ut Ws Wt (hMpSub b c Ws Wt hP) hLsS (by rw [← h2Mb]; exact hLt)
        (fun q hq => (hDt b c q (hUt hq)).1) (fun q hq => (hDt b c q (hUt hq)).2 ▸ hMap hq) m d P v hP' hv
      intro k pt hpt; rw [hE1 k pt hpt]; have h := hE2 k pt hpt; rwa [← h2Mb] at h
  have hAuxAff := h2c1a_phys_to_aff hAux0 (hsAux ▸ hc2Aux.1)
  have h2MAff := h2c1a_phys_to_aff h2M0 h2MArr
  have hIsoAux : OpPhysicalHomEquivV2 O2M O3T c2_aux c2M :=
    ⟨fun _ _ => f1ZOne, hh2b1.2.1 Cm_M (hAux0.symm ▸ Ct_M) hO2M hO3T hAux0 h2M0 hsAux rfl
      (funext fun b => funext fun c => (hkAux b c).symm)
      (funext fun b1 => funext fun b2 => funext fun c1 => funext fun c2' => (hTAux b1 b2 c1 c2').symm)
      (funext fun b => funext fun c => (hFAux b c).symm)
      hc2Aux h2MArr h2MCT0
      (h2c1a_germ_eq_of_base h57aff h57cal (h2c1a_cal hO2M) (h2c1a_cal hO3T) hAuxAff h2MAff
        (Eventually.of_forall fun x => by rw [hbAux, h2Mb]))⟩
  have hSlit : ∀ R : H4RootedPhysicalSliceWindowV1 (h := h2M) (k := c2M.kOp) Cm_M (h2M0.symm ▸ Ct_M),
      h4GluedSliceWindowSlitMarkComparisonV1 R c2M.FMod := by
    let rt : MPt → Fin n2 → H3ModQ → Prop := fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O3T.modDom 0 b
    let mkCt : ∀ {y : MPt}, y = 0 → H1SlitProjectiveCalibrationAtlasV1 (α := Fin kTM) (fun _ => O3T) (fun _ => y) rt :=
      fun {y} hy => Eq.rec (motive := fun z _ => H1SlitProjectiveCalibrationAtlasV1 (α := Fin kTM) (fun _ => O3T) (fun _ => z) rt) Ct_M hy.symm
    have hMkEq : ∀ {y : MPt} (hy : y = 0)
        (P : ∀ r : MPt → Fin n2 → H3ModQ → Prop, H1SlitProjectiveCalibrationAtlasV1 (α := Fin kTM) (fun _ => O3T) (fun _ => y) r → Prop),
        P (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O3T.modDom y b) (hy.symm ▸ Ct_M) ↔ P rt (mkCt hy) := by rintro _ rfl P; exact Iff.rfl
    have hSame : ∀ (y1 y2 : MPt) (h1 : y1 = 0) (h2 : y2 = 0) (h0 : y1 = y2), h0 ▸ mkCt h1 = mkCt h2 := by rintro _ _ rfl rfl _; rfl
    have hRef' := (hMkEq hAux0 (fun _ C => IsRootedOpPhysicalComparisonV1 O2M O3T 1 (fun _ => 1) id id c2_aux Cm_M C)).mp hc2Aux
    have hAll := hFaith.2.2.2 Cm_M (mkCt hAux0) (mkCt h2M0) hO2M hO3T (hAux0.symm ▸ h2c1a_sky0 hO3T)
      (fun h0 => hSame _ _ hAux0 h2M0 h0) hRef' (fun b c Ws Wt hP => (hC4 b c).1 Ws Wt hP |>.2.2.2) hIsoAux
    exact (hMkEq h2M0 (fun _ C => ∀ R : H4RootedPhysicalSliceWindowV1 (h := h2M) (k := c2M.kOp) Cm_M C,
      h4GluedSliceWindowSlitMarkComparisonV1 R c2M.FMod)).mpr hAll
  have hT0 : ∀ (y : MPt) (hy : y = 0),
      h4RootSliceStandardAtV1 (hy.symm ▸ Ct_M) ∧
      (hy.symm ▸ Ct_M).flat y ((false, false), false) f1CalibratedConePt = O3T.coneFrame y := by
    rintro _ rfl; exact ⟨hStdT, hFlT⟩
  have hGlued : h4HasSliceGluedModuleMapsV1 O2M O3T h2M c2M.kOp c2M.TOp Cm_M (h2M0.symm ▸ Ct_M) :=
    hGluing O2M O3T h2M 1 c2M.kOp hO2M hO3T h2MArr hKLoc h2MArr.1.continuousAt
      h2MArr.2.2.2.2.2.2.2.2.2.2.2.2.2 (h2c1a_sky0 hO2M) (h2M0.symm ▸ h2c1a_sky0 hO3T)
      (h2c1a_id_cover hO2M h2MCS) (by rw [h2M0]; exact h2c1a_id_cover hO3T h2MCT0)
      c2M.TOp hC2 Cm_M (h2M0.symm ▸ Ct_M) hStdM (hT0 _ h2M0).1
      (fun _ _ _ hq => by simpa using hq.1.1) (fun _ _ _ hq => by simpa using hq.1.1)
      hFlM (hT0 _ h2M0).2
  have hC5 := hRefDesc.2.2 hO2S hO3T hO2M hO3T hRq2 hRefId (h2c1a_sky0 hO2S) (h2c1a_sky0 hO2M)
    (hc20.symm ▸ h2c1a_sky0 hO3T) (h2c1a_near0 hRq2) (hc20.symm ▸ h2c1a_near0 hRefId) hc2 h2Mb h2MMp
    (hs2.symm ▸ h2MArr) hDov hMpSub (fun _ _ _ h => h) hGlued (fun b c => (hC4 b c).1)
  rcases hGlued with ⟨cov, _, _, hCov, _⟩
  have hSky3 := (h2c1a_sky0 hO3T).choose_spec.2.2.2 0 (mem_of_mem_nhds (h2c1a_sky0 hO3T).choose_spec.1)
  exact ⟨c2M, h2M0, rfl, h2Mb, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, hDt,
    h2MArr, h2M0.symm ▸ h2c1a_mod0 hO3T, h2MCS,
    fun ab1' ab2' z' j hj => by
      rw [h2M0] at hj ⊢; exact ⟨h2MCT0 ab1' ab2' z' j hj, fun t' ht' => (hSky3.2.1 ab1' ab2' z' t' ht').1 j hj⟩,
    hKLoc, hC2, hC3, hC4, h2Mb.symm ▸ hC5, h2c1a_coneIso_of_objs hO2M hO3T h2MArr.1 h2M0, cov, hCov, fun R _ => hSlit R⟩

private lemma h2c1a_unpack_aux_tgt {m n kN : ℕ} {γ δ : Type} [Fintype γ] [Fintype δ]
    {O1 : IndependentOperatorTuple (Fin m)} {O2 : IndependentOperatorTuple (Fin n)} {y : MPt}
    {c_aux : OpPhysicalComparison (Fin m) (Fin n)}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O1) (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 a)}
    (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kN) (fun _ => O2) (fun _ => (0 : MPt)) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom 0 b))
    (Ct_raw : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2) (fun _ => y) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom y b))
    (oldT : δ → Fin kN) (hTo0 : y = 0) (hAux0_x : c_aux.affHom.base 0 = y) (hAux0 : c_aux.affHom.base 0 = 0)
    (h1 : ∀ b, (h2c1a_cast_mod_atlas hTo0.symm N2).index (oldT b) = Ct_raw.index b)
    (h2 : ∀ b, y ∈ (h2c1a_cast_mod_atlas hTo0.symm N2).X (oldT b) ∧ Ct_raw.V b ⊆ (h2c1a_cast_mod_atlas hTo0.symm N2).V (oldT b))
    (h3 : ∀ b s, Ct_raw.standard b s = (h2c1a_cast_mod_atlas hTo0.symm N2).standard (oldT b) y)
    (h4 : ∀ s, Ct_raw.flat s = (h2c1a_cast_mod_atlas hTo0.symm N2).flat y)
    (h5 : ∀ b s q, (Ct_raw.line b).frame.relativeSquare (s, q) = ((h2c1a_cast_mod_atlas hTo0.symm N2).line (oldT b)).frame.relativeSquare (y, q))
    (h6 : ∀ b s, (Ct_raw.line b).frame.baseFrame s = ((h2c1a_cast_mod_atlas hTo0.symm N2).line (oldT b)).frame.baseFrame y)
    (h7 : ∀ b s (hs : s ∈ Ct_raw.X b) p (hp : p ∈ h1SymbolCone (Ct_raw.V b)),
      ∃ (hs₀ : y ∈ (h2c1a_cast_mod_atlas hTo0.symm N2).X (oldT b)) (hp₀ : p ∈ h1SymbolCone ((h2c1a_cast_mod_atlas hTo0.symm N2).V (oldT b)))
        (e : H1RootGermV1 O2 y (Ct_raw.index b) p ≃ H1RootGermV1 O2 y ((h2c1a_cast_mod_atlas hTo0.symm N2).index (oldT b)) p),
        (∀ v, h1GermAngularReadV1 (Ct_raw.line b) s hs p hp v = h1GermAngularReadV1 ((h2c1a_cast_mod_atlas hTo0.symm N2).line (oldT b)) y hs₀ p hp₀ (e v)) ∧
        (∀ v : H1RootGermRepV1 O2 y (Ct_raw.index b) p, ∃ L : OpModDomLiftsInto O2 y ((h2c1a_cast_mod_atlas hTo0.symm N2).index (oldT b)) v.U v.W,
          e (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, L, v.at_point, v.rep⟩) ∧
        ∀ v : H1RootGermRepV1 O2 y ((h2c1a_cast_mod_atlas hTo0.symm N2).index (oldT b)) p,
          let U := v.U ∩ O2.UOp (Ct_raw.index b); let W := v.W ∩ O2.modDom y (Ct_raw.index b)
          ∃ (L : OpModDomLiftsInto O2 y (Ct_raw.index b) U W) (hW : p ∈ W) (hv : opModIsAnalytic 0 W v.rep.val),
            e.symm (Quot.mk _ v) = Quot.mk _ ⟨U, W, L, hW, ⟨v.rep.val, hv⟩⟩)
    (h8 : IsRootedOpPhysicalComparisonV1 O1 O2 1 (fun _ => 1) id id c_aux Cs (h2c1a_cast_mod_atlas hAux0_x.symm Ct_raw)) :
    let Ct0 := h2c1a_cast_mod_atlas hTo0 Ct_raw
    (∀ b, N2.index (oldT b) = Ct0.index b) ∧ (∀ s, Ct0.flat s = N2.flat 0) ∧
    h4SameOriginalRootSliceV1 N2 Ct0 oldT ∧
    IsRootedOpPhysicalComparisonV1 O1 O2 1 (fun _ => 1) id id c_aux Cs (h2c1a_cast_pt_atlas hAux0.symm Ct0) := by
  subst hTo0
  have hCastR : ∀ {r1 r2 : MPt → Fin n → H3ModQ → Prop} (hr : r1 = r2)
      (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2) (fun _ => c_aux.affHom.base 0) r1),
      IsRootedOpPhysicalComparisonV1 O1 O2 1 (fun _ => 1) id id c_aux Cs C1 →
      IsRootedOpPhysicalComparisonV1 O1 O2 1 (fun _ => 1) id id c_aux Cs (hr ▸ C1) := by rintro _ _ rfl _ h; exact h
  have hrEq : (fun (_ : MPt) (b : Fin n) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom (c_aux.affHom.base 0) b) =
      (fun (_ : MPt) (b : Fin n) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom 0 b) := by funext _ b q; rw [hAux0]
  have hEqC : ∀ (z : MPt) (hz : z = 0)
      (C : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2) (fun _ => (0 : MPt)) (fun (_ : MPt) (b : Fin n) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom 0 b))
      (hr : (fun (_ : MPt) (b : Fin n) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom z b) =
            (fun (_ : MPt) (b : Fin n) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom 0 b)),
      (hr ▸ h2c1a_cast_mod_atlas hz.symm C) = h2c1a_cast_pt_atlas hz.symm C := by rintro _ rfl _ _; rfl
  exact ⟨h1, h4, ⟨h2, h3, h5, h6, h7⟩, (hEqC _ hAux0 Ct_raw hrEq) ▸ hCastR hrEq _ h8⟩

/-! ### Section 4: Main Theorem -/

theorem S_j_6e_h2c1a_mid_cover_and_restr_v1_v1 (h57aff : T_5_7_affine_recognition_v1) (h57cal : T_5_7_calibrated_affine_equivalence_v1)
    (hChosen : T_h_4c2c_chosen_chart_restriction_v1) (hAffComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1) (hRefDesc : T_h_4c2c_refinement_op_module_descent_v1)
    (hRefRestr : T_h_4c2c_refinement_restriction_v1) (hGluing : T_h_4c2c_fixed_slice_designated_root_gluing_v1)
    (hFaith : T_h_4c2c_rooted_faithfulness_v1) (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hh2a1 : T_j_6e_h2a1_root_reanchor_v1) (hh2b1 : T_j_6e_h2b1_id_restr_and_shadow_v1) : T_j_6e_h2c1a_mid_cover_and_restr_v1 := by
  intro Λ ι₁ ι₂ ι₃ α₁ α₂ α₃ _ _ _ O₁ O₂ O₃ h₁ g₁ h₂ g₂ old₁ old₂ old₃ L₁ L₂
    hO₁ hO₂ hO₃ hh₁ hg₁ hh₂ hg₂ hL₁ hL₂
  -- Unpack L₁ and L₂ via .1/.2 projections
  have hL1b := hL₁.2.2.2.2.2.2.2.2.2.2; have hL1c := hL1b.2.2.2.2.2.2.2.2.2
  have hL1d := hL1c.2.2.2.2.2.2.2.2.2; have hL1e := hL1d.2.2.2.2.2.2.2.2.2.2
  have hL2b := hL₂.2.2.2.2.2.2.2.2.2.2; have hL2c := hL2b.2.2.2.2.2.2.2.2.2
  have hL2d := hL2c.2.2.2.2.2.2.2.2.2; have hL2e := hL2d.2.2.2.2.2.2.2.2.2.2
  rcases hL1e.2.2.2.2 with ⟨h1To0, _, hR1To, _⟩
  rcases hL2e.2.2.2.2 with ⟨h2To0, _, hR2To, _⟩
  -- Step 1: Build slight source refinement O₁_M of L₁.srcObj
  let U1M : Fin L₁.m → Set P9Pt := fun a =>
    L₁.srcObj.UY a ∩ L₁.cTo.affHom.Vsrc a ∩ ((fun y => f1ContactToPhase y 1) ⁻¹' O₁.OOp (L₁.srcRef a) (L₁.srcRef a))
  have hU1MO : ∀ a, IsOpen (U1M a) := fun a =>
    (((h2c1a_at hL₁.1).1 a).inter (hL1d.2.2.2.2.2.2.2.2.1.2.2.2.1.1 a).1).inter ((hO₁.1.2.1 _ _).1.preimage h2c1a_cont_c2p1)
  have hSkyO1 := (h2c1a_sky0 hO₁).choose_spec.2.2.2 0 (mem_of_mem_nhds (h2c1a_sky0 hO₁).choose_spec.1)
  have hU1MCov : h4c2c_chartsCoverSky L₁.srcObj 0 id U1M := h2c1a_id_cover (V := U1M) hL₁.1 fun a b z i hi => by
    have hSym1 := h2c1a_same_symm (h2c1a_at hO₁) (((h2c1a_ref_Q hL₁.2.2.1).self_of_nhds a b z).2 i hi).1
    have hSym1Eq : atlasCoord O₁.phiY (O₁.Q 0 a b z) (L₁.srcRef i) = atlasCoord L₁.srcObj.phiY (L₁.srcObj.Q 0 a b z) i := hSym1.2
    refine ⟨⟨((h2c1a_at hL₁.1).2.1 i _).2 ((h2c1a_at hL₁.1).2.2.2.2.1 _ i hi), hR1To.2.2.1 a b z i hi⟩, ?_⟩
    show f1ContactToPhase _ 1 ∈ O₁.OOp (L₁.srcRef i) (L₁.srcRef i)
    rw [← hSym1Eq]; exact (hSkyO1.2.1 a b z 1 one_ne_zero).2.1 _ _ hSym1.1 hSym1.1
  let R1M := Classical.choice (hChosen Λ (Fin L₁.m) L₁.m L₁.srcObj id U1M hL₁.1 hU1MO (fun _ _ hy => hy.1.1) hU1MCov)
  let O₁_M := R1M.object
  have hR1M_O : IsOpFiniteRefinementV2 O₁ O₁_M L₁.srcRef := hAffGerm.1 (r2 := id) hO₁ hL₁.1 R1M.independent hL₁.2.2.1 R1M.finite
  have hFull1M_O := h2c1a_oy_full_comp hL₁.2.2.1 R1M.finite
    (h2c1a_oy_full_of_from hO₁ hL₁.1 hL1b.2.1 hL1b.2.2.1 hL1b.2.2.2.1)
    (h2c1a_oy_full_of_from hL₁.1 R1M.independent (R1M.fromSrc.trans R1M.chart.symm) R1M.fromMap R1M.backward)
  rcases hh2a1.1 Λ O₁ O₁_M L₁.srcRef hO₁ R1M.independent hR1M_O hFull1M_O with ⟨h_from1M, _, hf1Mb, hf1Mv, hf1Mf, hf1Mc, _, _, _, _, _⟩
  have hO1M_UY : ∀ a, O₁_M.UY a ⊆ O₁.OY (L₁.srcRef a) (L₁.srcRef a) ∧
      MapsTo (O₁.phiY (L₁.srcRef a) (L₁.srcRef a)) (O₁_M.UY a) (L₁.srcObj.UY a ∩ L₁.cTo.affHom.Vsrc a) := fun a => by
    have hA1 := h2c1a_at hO₁
    refine ⟨fun y hy => (hA1.2.2.1 (L₁.srcRef a)).1.symm ▸ (hR1M_O.1 a).2.1 hy, fun y hy => ?_⟩
    show O₁.phiY (L₁.srcRef a) (L₁.srcRef a) y ∈ L₁.srcObj.UY a ∩ L₁.cTo.affHom.Vsrc a
    rw [(hA1.2.2.1 (L₁.srcRef a)).2 y ((hR1M_O.1 a).2.1 hy)]; exact (R1M.chart ▸ hy).1
  have hO1M_UOp : ∀ a, O₁_M.UOp a ⊆ O₁.OOp (L₁.srcRef a) (L₁.srcRef a) ∧
      MapsTo (f1ContactSymplect (O₁.phiY (L₁.srcRef a) (L₁.srcRef a)) (O₁.cY (L₁.srcRef a) (L₁.srcRef a)))
        (O₁_M.UOp a) (L₁.srcObj.UOp a) := fun a => by
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · have hnz : q.2 0 ≠ 0 := (R1M.independent.2.2.2.2.1 a).1 hq
      rw [h2c1a_c2p_p2c q hnz]; exact (hO₁.1.2.1 _ _).2.1 _ (R1M.phase a ▸ hq).2.2 (q.2 0) hnz
    · have hnz : q.2 0 ≠ 0 := (R1M.independent.2.2.2.2.1 a).1 hq
      have hy1 : f1PhaseToContact q ∈ O₁.UY (L₁.srcRef a) := (hO₁.2.2.2.2.1 (L₁.srcRef a)).2 ((hR1M_O.1 a).2.2 hq)
      have hId : f1ContactSymplect (O₁.phiY (L₁.srcRef a) (L₁.srcRef a)) (O₁.cY (L₁.srcRef a) (L₁.srcRef a)) q = q := by
        have hc1 : O₁.cY (L₁.srcRef a) (L₁.srcRef a) (f1PhaseToContact q) = 1 := (h2c1a_cal hO₁).1.2.1.1.2.1 _ _ hy1
        unfold f1ContactSymplect; rw [((h2c1a_at hO₁).2.2.1 (L₁.srcRef a)).2 _ hy1, hc1, inv_one, one_mul]
        ext k <;> (fin_cases k <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hnz])
      show f1ContactSymplect _ _ q ∈ L₁.srcObj.UOp a; rw [hId]; exact (R1M.finite.1 a).2.2 hq
  -- Step 2: Build mid-bridge refinement O₂_M of L₂.srcObj overlapping L₁.tgtObj + phase shrinkage
  rcases h2c1a_cover_nv hO₂ hL₂.1 hL₁.2.1 hL₂.2.2.1 hL₁.2.2.2.1 L₂.cTo.affHom.Vsrc
      (fun a => (hL2d.2.2.2.2.2.2.2.2.1.2.2.2.1.1 a).1) hR2To.2.2.1 with ⟨mM, q2, q1, U2M, hCov2M, hU2M⟩
  let R2M := Classical.choice (hChosen Λ (Fin L₂.m) mM L₂.srcObj q2 U2M hL₂.1
    (fun u => (hU2M u).1) (fun u => (hU2M u).2.1) hCov2M)
  let O2M_raw := R2M.object
  let m1 : Fin mM → ι₂ := L₁.tgtRef ∘ q1; let m2 : Fin mM → ι₂ := L₂.srcRef ∘ q2
  have hR2Mraw_O : IsOpFiniteRefinementV2 O₂ O2M_raw m2 := hAffGerm.1 hO₂ hL₂.1 R2M.independent hL₂.2.2.1 R2M.finite
  have hO2Mraw_UOp : ∀ b, O2M_raw.UOp b ⊆ O₂.OOp (m2 b) (m1 b) ∧
      MapsTo (f1ContactSymplect (O₂.phiY (m2 b) (m1 b)) (O₂.cY (m2 b) (m1 b))) (O2M_raw.UOp b) (L₁.tgtObj.UOp (q1 b)) := fun b =>
    ⟨fun q hq => (hU2M b).2.2.2.2.2.1 ⟨(R2M.independent.2.2.2.2.1 b).1 hq, (R2M.phase b ▸ hq).2⟩,
     fun q hq => (hU2M b).2.2.2.2.2.2.1 ⟨(R2M.independent.2.2.2.2.1 b).1 hq, (R2M.phase b ▸ hq).2⟩⟩
  have hFullL1t := h2c1a_oy_full_of_from hO₂ hL₁.2.1 hL1c.2.1 hL1c.2.2.1 hL1c.2.2.2.1
  have hIn1t_raw := h2c1a_in_B_of_C hO₂ hL₁.2.1 R2M.independent hL₁.2.2.2.1 hR2Mraw_O hFullL1t
    (fun b => ⟨fun y hy => (hU2M b).2.2.2.1 (R2M.chart ▸ hy), fun y hy => (hU2M b).2.2.2.2.1 (R2M.chart ▸ hy)⟩)
  let P2 : Fin mM → Fin mM → Set F1PhasePt := fun b1 b2 =>
    O2M_raw.OOp b1 b2 ∩
      (f1ContactSymplect (O₂.phiY (m2 b1) (m1 b1)) (O₂.cY (m2 b1) (m1 b1)) ⁻¹' L₁.tgtObj.OOp (q1 b1) (q1 b2)) ∩
      O₂.O3Op (m2 b1) (m1 b1) (m1 b2) ∩ O₂.O3Op (m2 b1) (m2 b2) (m1 b2)
  let P3 : Fin mM → Fin mM → Fin mM → Set F1PhasePt := fun b1 b2 b3 =>
    O2M_raw.O3Op b1 b2 b3 ∩
      (f1ContactSymplect (O₂.phiY (m2 b1) (m1 b1)) (O₂.cY (m2 b1) (m1 b1)) ⁻¹' L₁.tgtObj.O3Op (q1 b1) (q1 b2) (q1 b3)) ∩
      O₂.O4Op (m2 b1) (m1 b1) (m1 b2) (m1 b3) ∩ O₂.O4Op (m2 b1) (m2 b2) (m1 b2) (m1 b3) ∩ O₂.O4Op (m2 b1) (m2 b2) (m2 b3) (m1 b3)
  have hP2_ok : ∀ b1 b2, IsOpen (P2 b1 b2) ∧ f1IsConic (P2 b1 b2) ∧ P2 b1 b2 ⊆ O2M_raw.OOp b1 b2 := fun b1 b2 => by
    have hSubO : O2M_raw.OOp b1 b2 ⊆ O₂.OOp (m2 b1) (m1 b1) :=
      (R2M.independent.1.2.1 b1 b2).2.2.trans (hO2Mraw_UOp b1).1
    have hOp1 := ((h2c1a_symp_cont hO₂ (m2 b1) (m1 b1)).mono hSubO).isOpen_inter_preimage (R2M.independent.1.2.1 b1 b2).1 (hL₁.2.1.1.2.1 (q1 b1) (q1 b2)).1
    refine ⟨(hOp1.inter (hO₂.1.2.2.1 _ _ _).1).inter (hO₂.1.2.2.1 _ _ _).1, fun q hq s hs => ⟨⟨⟨(R2M.independent.1.2.1 b1 b2).2.1 q hq.1.1.1 s hs, ?_⟩,
      (hO₂.1.2.2.1 _ _ _).2.1 q hq.1.2 s hs⟩, (hO₂.1.2.2.1 _ _ _).2.1 q hq.2 s hs⟩, fun _ hq => hq.1.1.1⟩
    show f1ContactSymplect _ _ (q.1, s • q.2) ∈ L₁.tgtObj.OOp (q1 b1) (q1 b2)
    rw [h2c1a_symp_scale _ _ _ hs]; exact (hL₁.2.1.1.2.1 _ _).2.1 _ hq.1.1.2 s hs
  have hP3_ok : ∀ b1 b2 b3, IsOpen (P3 b1 b2 b3) ∧ f1IsConic (P3 b1 b2 b3) ∧ P3 b1 b2 b3 ⊆ O2M_raw.O3Op b1 b2 b3 := fun b1 b2 b3 => by
    have hSubO : O2M_raw.O3Op b1 b2 b3 ⊆ O₂.OOp (m2 b1) (m1 b1) :=
      (R2M.independent.1.2.2.1 b1 b2 b3).2.2.1.trans ((R2M.independent.1.2.1 b1 b2).2.2.trans (hO2Mraw_UOp b1).1)
    have hOp1 := ((h2c1a_symp_cont hO₂ (m2 b1) (m1 b1)).mono hSubO).isOpen_inter_preimage (R2M.independent.1.2.2.1 b1 b2 b3).1 (hL₁.2.1.1.2.2.1 (q1 b1) (q1 b2) (q1 b3)).1
    refine ⟨((hOp1.inter (hO₂.1.2.2.2.1 _ _ _ _).1).inter (hO₂.1.2.2.2.1 _ _ _ _).1).inter (hO₂.1.2.2.2.1 _ _ _ _).1,
      fun q hq s hs => ⟨⟨⟨⟨(R2M.independent.1.2.2.1 b1 b2 b3).2.1 q hq.1.1.1.1 s hs, ?_⟩,
        (hO₂.1.2.2.2.1 _ _ _ _).2.1 q hq.1.1.2 s hs⟩, (hO₂.1.2.2.2.1 _ _ _ _).2.1 q hq.1.2 s hs⟩,
        (hO₂.1.2.2.2.1 _ _ _ _).2.1 q hq.2 s hs⟩, fun _ hq => hq.1.1.1.1⟩
    show f1ContactSymplect _ _ (q.1, s • q.2) ∈ L₁.tgtObj.O3Op (q1 b1) (q1 b2) (q1 b3)
    rw [h2c1a_symp_scale _ _ _ hs]; exact (hL₁.2.1.1.2.2.1 _ _ _).2.1 _ hq.1.1.1.2 s hs
  have hP_cov : ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
      (∀ b1 b2, AtlasInChart O2M_raw.OY (O2M_raw.Q x ab1 ab2 z) b1 → AtlasInChart O2M_raw.OY (O2M_raw.Q x ab1 ab2 z) b2 →
        f1ContactToPhase (atlasCoord O2M_raw.phiY (O2M_raw.Q x ab1 ab2 z) b1) t ∈ P2 b1 b2) ∧
      (∀ b1 b2 b3, AtlasInChart O2M_raw.OY (O2M_raw.Q x ab1 ab2 z) b1 → AtlasInChart O2M_raw.OY (O2M_raw.Q x ab1 ab2 z) b2 →
        AtlasInChart O2M_raw.OY (O2M_raw.Q x ab1 ab2 z) b3 →
        f1ContactToPhase (atlasCoord O2M_raw.phiY (O2M_raw.Q x ab1 ab2 z) b1) t ∈ P3 b1 b2 b3) := by
    rcases hO₂.2.2.2.2.2.2.2.2.1 with ⟨W2, hW2n, _, hW2c⟩
    rcases hL₁.2.1.2.2.2.2.2.2.2.2.1 with ⟨W1t, hW1tn, _, hW1tc⟩
    rcases R2M.independent.2.2.2.2.2.2.2.2.1 with ⟨Wraw, hWrawn, _, hWrawc⟩
    filter_upwards [hW2n, hW1tn, hWrawn, h2c1a_ref_Q hR2Mraw_O, h2c1a_ref_Q hL₁.2.2.2.1, hIn1t_raw] with x h2 h1t hraw hQR hQ1t hIn1 a b z t ht
    have hInO : ∀ u, AtlasInChart O2M_raw.OY (O2M_raw.Q x a b z) u →
        AtlasInChart O₂.OY (O₂.Q x a b z) (m2 u) ∧ AtlasInChart O₂.OY (O₂.Q x a b z) (m1 u) ∧
        atlasCoord O₂.phiY (O₂.Q x a b z) (m2 u) = atlasCoord O2M_raw.phiY (O2M_raw.Q x a b z) u ∧
        f1ContactSymplect (O₂.phiY (m2 u) (m1 u)) (O₂.cY (m2 u) (m1 u))
          (f1ContactToPhase (atlasCoord O2M_raw.phiY (O2M_raw.Q x a b z) u) t) =
          f1ContactToPhase (atlasCoord L₁.tgtObj.phiY (L₁.tgtObj.Q x a b z) (q1 u))
            ((O₂.cY (m2 u) (m1 u) (atlasCoord O2M_raw.phiY (O2M_raw.Q x a b z) u))⁻¹ * t) := by
      intro u hu
      have hS2 := h2c1a_same_symm (h2c1a_at hO₂) ((hQR a b z).2 u hu).1
      have h1B := hIn1 a b z u hu
      have hS1 := h2c1a_same_symm (h2c1a_at hO₂) ((hQ1t a b z).2 (q1 u) h1B.1).1
      refine ⟨hS2.1, hS1.1, hS2.2, ?_⟩
      have hEq1B : atlasCoord L₁.tgtObj.phiY (L₁.tgtObj.Q x a b z) (q1 u) =
          O₂.phiY (m2 u) (m1 u) (atlasCoord O2M_raw.phiY (O2M_raw.Q x a b z) u) := h1B.2
      unfold f1ContactSymplect; rw [h2c1a_p2c_c2p _ ht, ← hEq1B]; rfl
    refine ⟨fun b1 b2 hb1 hb2 => ?_, fun b1 b2 b3 hb1 hb2 hb3 => ?_⟩
    · have h1 := hInO b1 hb1; have h2' := hInO b2 hb2
      have hY1 : atlasCoord O2M_raw.phiY (O2M_raw.Q x a b z) b1 ∈ O₂.OY (m2 b1) (m1 b1) :=
        (R2M.chart ▸ (hU2M b1).2.2.2.1) (((h2c1a_at R2M.independent).2.1 b1 _).2 ((h2c1a_at R2M.independent).2.2.2.2.1 _ b1 hb1))
      refine ⟨⟨⟨(hWrawc x hraw a b z t ht).2.1 b1 b2 hb1 hb2, ?_⟩, ?_⟩, ?_⟩
      · show f1ContactSymplect _ _ _ ∈ L₁.tgtObj.OOp (q1 b1) (q1 b2); rw [h1.2.2.2]
        exact (hW1tc x h1t a b z _ (mul_ne_zero (inv_ne_zero (h2c1a_cY_ne_zero hO₂ _ _ _ hY1)) ht)).2.1
          (q1 b1) (q1 b2) (hIn1 a b z b1 hb1).1 (hIn1 a b z b2 hb2).1
      · rw [← h1.2.2.1]; exact (hW2c x h2 a b z t ht).2.2.1 (m2 b1) (m1 b1) (m1 b2) h1.1 h1.2.1 h2'.2.1
      · rw [← h1.2.2.1]; exact (hW2c x h2 a b z t ht).2.2.1 (m2 b1) (m2 b2) (m1 b2) h1.1 h2'.1 h2'.2.1
    · have h1 := hInO b1 hb1; have h2' := hInO b2 hb2; have h3 := hInO b3 hb3
      have hY1 : atlasCoord O2M_raw.phiY (O2M_raw.Q x a b z) b1 ∈ O₂.OY (m2 b1) (m1 b1) :=
        (R2M.chart ▸ (hU2M b1).2.2.2.1) (((h2c1a_at R2M.independent).2.1 b1 _).2 ((h2c1a_at R2M.independent).2.2.2.2.1 _ b1 hb1))
      refine ⟨⟨⟨⟨(hWrawc x hraw a b z t ht).2.2.1 b1 b2 b3 hb1 hb2 hb3, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · show f1ContactSymplect _ _ _ ∈ L₁.tgtObj.O3Op (q1 b1) (q1 b2) (q1 b3); rw [h1.2.2.2]
        exact (hW1tc x h1t a b z _ (mul_ne_zero (inv_ne_zero (h2c1a_cY_ne_zero hO₂ _ _ _ hY1)) ht)).2.2.1
          (q1 b1) (q1 b2) (q1 b3) (hIn1 a b z b1 hb1).1 (hIn1 a b z b2 hb2).1 (hIn1 a b z b3 hb3).1
      · rw [← h1.2.2.1]; exact (hW2c x h2 a b z t ht).2.2.2 (m2 b1) (m1 b1) (m1 b2) (m1 b3) h1.1 h1.2.1 h2'.2.1 h3.2.1
      · rw [← h1.2.2.1]; exact (hW2c x h2 a b z t ht).2.2.2 (m2 b1) (m2 b2) (m1 b2) (m1 b3) h1.1 h2'.1 h2'.2.1 h3.2.1
      · rw [← h1.2.2.1]; exact (hW2c x h2 a b z t ht).2.2.2 (m2 b1) (m2 b2) (m2 b3) (m1 b3) h1.1 h2'.1 h3.1 h3.2.1
  have hShr := hCoverAnc.2.2.1 R2M.independent P2 P3 hP2_ok hP3_ok hP_cov
  let Q2 : Fin mM → Fin mM → Set F1PhasePt := fun a b => P2 a b ∩ (f1ContactSymplect (O2M_raw.phiY a b) (O2M_raw.cY a b) ⁻¹' P2 b a)
  let Q3 : Fin mM → Fin mM → Fin mM → Set F1PhasePt := fun a b c =>
    P3 a b c ∩ Q2 a b ∩ Q2 a c ∩ (f1ContactSymplect (O2M_raw.phiY a b) (O2M_raw.cY a b) ⁻¹' Q2 b c)
  let O₂_M : IndependentOperatorTuple (Fin mM) :=
    { O2M_raw with
      OOp := Q2
      O3Op := Q3
      O4Op := fun a b c d => O2M_raw.O4Op a b c d ∩ Q3 a b c ∩ Q3 a c d ∩ Q3 a b d ∩ (f1ContactSymplect (O2M_raw.phiY a b) (O2M_raw.cY a b) ⁻¹' Q3 b c d) }
  have hO2M : IsIndependentOperatorObjectV2 Λ O₂_M := hShr.2.1
  have hR2M_L2 : IsOpFiniteRefinementV2 L₂.srcObj O₂_M q2 := hShr.2.2.2.2.1 R2M.finite
  have hR2M_O : IsOpFiniteRefinementV2 O₂ O₂_M m2 := hShr.2.2.2.2.1 hR2Mraw_O
  have hFull2M_O : ∀ a b, O₂.OY (m2 a) (m2 b) ∩ O₂_M.UY a ∩ (O₂.phiY (m2 a) (m2 b)) ⁻¹' O₂_M.UY b ⊆ O₂_M.OY a b :=
    h2c1a_oy_full_comp (r1 := L₂.srcRef) (r2 := q2) hL₂.2.2.1 hR2M_L2
      (h2c1a_oy_full_of_from (ref := L₂.srcRef) hO₂ hL₂.1 hL2b.2.1 hL2b.2.2.1 hL2b.2.2.2.1)
      (h2c1a_oy_full_of_from (ref := q2) hL₂.1 hO2M (R2M.fromSrc.trans R2M.chart.symm) R2M.fromMap (by rw [hShr.1]; exact R2M.backward))
  rcases hh2a1.1 Λ O₂ O₂_M m2 hO₂ hO2M hR2M_O hFull2M_O with ⟨h_from2M, h_to2M, hf2Mb, hf2Mv, hf2Mf, hf2Mc, ht2Mb, ht2Mv, ht2Mf, ht2Mc, ht2Ms⟩
  rcases hh2a1.1 Λ O₂ L₁.tgtObj L₁.tgtRef hO₂ hL₁.2.1 hL₁.2.2.2.1 hFullL1t with ⟨_, h_to_L1tgt, _, _, _, _, ht1tb, ht1tv, ht1tf, ht1tc, ht1ts⟩
  have hModNV : ∀ b, ∀ pt ∈ O₂_M.modDom 0 b,
      ((O₂_M.modPatch b).1 ≠ (L₁.tgtObj.modPatch (q1 b)).1 → pt.1.1 ≠ 0) ∧
      ((O₂_M.modPatch b).2 ≠ (L₁.tgtObj.modPatch (q1 b)).2 → pt.1.2 ≠ 0) := fun b pt hpt => by
    have hInM : AtlasInChart O₂_M.OY (O₂_M.Q 0 (O₂_M.modPatch b).1 (O₂_M.modPatch b).2 pt.1) b :=
      ((h2c1a_mod0 hO2M).2.1 b pt.1 pt.2).mp hpt |>.2
    have hSC := ((h2c1a_ref_Q hR2M_L2).self_of_nhds _ _ _).2 b hInM |>.1
    have hMP := (hR2M_L2.1 b).1
    have hInA : AtlasInChart L₂.srcObj.OY (L₂.srcObj.Q 0 (L₂.srcObj.modPatch (q2 b)).1 (L₂.srcObj.modPatch (q2 b)).2 pt.1) (q2 b) := by
      rw [← hMP]; exact (h2c1a_same_symm (h2c1a_at hL₂.1) hSC).1
    have hEqA : atlasCoord L₂.srcObj.phiY (L₂.srcObj.Q 0 (L₂.srcObj.modPatch (q2 b)).1 (L₂.srcObj.modPatch (q2 b)).2 pt.1) (q2 b) =
        atlasCoord O₂_M.phiY (O₂_M.Q 0 (O₂_M.modPatch b).1 (O₂_M.modPatch b).2 pt.1) b := by
      rw [← hMP]; exact (h2c1a_same_symm (h2c1a_at hL₂.1) hSC).2
    have hMemU : atlasCoord L₂.srcObj.phiY (L₂.srcObj.Q 0 (L₂.srcObj.modPatch (q2 b)).1 (L₂.srcObj.modPatch (q2 b)).2 pt.1) (q2 b) ∈ U2M b := by
      rw [hEqA]; exact R2M.chart ▸ ((h2c1a_at hO2M).2.1 b _).2 ((h2c1a_at hO2M).2.2.2.2.1 _ b hInM)
    rw [hMP]; exact (hU2M b).2.2.2.2.2.2.2 pt.1 hInA hMemU
  -- Step 3: Build Cs_M on O₁_M (via hRefRestr.2.1 on L₁.cTo + hh2a1.2)
  have hRefId1 := h2c1a_ref_id hL₁.2.1; have hIdAff1 := h57aff.2.1.1 Λ (Fin L₁.n) (opToCalibratedAffine L₁.tgtObj) (h2c1a_cal hL₁.2.1)
  have hR1To_0 : IsRootedOpPhysicalComparisonV1 L₁.srcObj L₁.tgtObj 1 (fun _ => 1) id id L₁.cTo L₁.N1 (h1To0.symm ▸ L₁.N2) := hR1To
  have hStd1N2 : h4RootSliceStandardAtV1 (h1To0.symm ▸ L₁.N2) := by
    have hG : ∀ (y : MPt) (hy : y = 0), h4RootSliceStandardAtV1 (hy.symm ▸ L₁.N2) := by rintro _ rfl; exact hL1d.2.1
    exact hG _ h1To0
  have hFl1N1 := h2c1a_flat_of_anc hL₁.2.2.1 hL1d.2.2.1
  have hFl1N2 : (h1To0.symm ▸ L₁.N2).flat (L₁.cTo.affHom.base 0) ((false, false), false) f1CalibratedConePt = L₁.tgtObj.coneFrame (L₁.cTo.affHom.base 0) := by
    have h0 := h2c1a_flat_of_anc hL₁.2.2.2.1 hL1d.2.2.2.1
    have hG : ∀ (y : MPt) (hy : y = 0), (hy.symm ▸ L₁.N2).flat y ((false, false), false) f1CalibratedConePt = L₁.tgtObj.coneFrame y := by rintro _ rfl; exact h0
    exact hG _ h1To0
  rcases hRefRestr.2.1 L₁.N1 (h1To0.symm ▸ L₁.N2) hL₁.1 hL₁.2.1 R1M.independent hL₁.2.1 R1M.finite hRefId1
      (h2c1a_sky0 hL₁.1) (by rw [h1To0]; exact h2c1a_sky0 hL₁.2.1) (h2c1a_sky0 R1M.independent) (by rw [h1To0]; exact h2c1a_sky0 hL₁.2.1)
      (h2c1a_near0 R1M.finite) (by rw [h1To0]; exact h2c1a_near0 hRefId1)
      R1M.fromBase (R1M.fromSrc.trans R1M.chart.symm) R1M.fromMap R1M.backward rfl rfl rfl hIdAff1
      (by rw [h1To0]; intro a b z j hj; exact ((h2c1a_at hL₁.2.1).2.1 j _).2 ((h2c1a_at hL₁.2.1).2.2.2.2.1 _ j hj))
      (fun a _ hy => (R1M.chart ▸ hy).1.2) hL1d.1 hStd1N2
      (fun a q hq => ((h2c1a_ref_mod R1M.finite).self_of_nhds).1 a hq)
      (fun b q hq => by have hG : ∀ (y : MPt) (hy : y = 0), ((q 0, q 1), (1 : ℂ)) ∈ L₁.tgtObj.modDom y b → ((q 0, q 1), (1 : ℂ)) ∈ L₁.tgtObj.modDom y b := fun _ _ h => h
                        exact hG _ h1To0 hq)
      hFl1N1 hFl1N2 hR1To_0 with
    ⟨c1_aux, γ1M, δ1M, fγ1M, fδ1M, CsM_raw, Ct1_raw, old1M, old1T, h1Aux0_x, h1Aux⟩
  let _ : Fintype γ1M := fγ1M; let _ : Fintype δ1M := fδ1M
  have h1Aux0 : c1_aux.affHom.base 0 = 0 := h1Aux0_x.trans h1To0
  rcases hL1d.2.2.1 with ⟨_, Cs1A, old1S, hAnc1S, hIdx1S, hFl1S, hSame1S⟩
  rcases hL1d.2.2.2.1 with ⟨_, Ct1A, old1T0, hAnc1T, hIdx1T, hFl1T, hSame1T⟩
  have h1AuxR := h1Aux.2.2.2.2.2.2.2.2.2
  have h1AuxTProps := h2c1a_unpack_aux_tgt L₁.N2 Ct1_raw old1T h1To0 h1Aux0_x h1Aux0
    h1AuxR.1 h1AuxR.2.1 h1AuxR.2.2.1 h1AuxR.2.2.2.1 h1AuxR.2.2.2.2.1 h1AuxR.2.2.2.2.2.1 h1AuxR.2.2.2.2.2.2.1 h1AuxR.2.2.2.2.2.2.2
  rcases hh2a1.2 Λ O₁ O₂ O₁_M L₁.tgtObj L₁.srcRef L₁.tgtRef L₁.srcRef L₁.tgtRef c1_aux old₁ old₂ Cs1A Ct1A CsM_raw (h2c1a_cast_mod_atlas h1To0 Ct1_raw)
      (old1S ∘ old1M) (old1T0 ∘ old1T) h1Aux0 hO₁ hO₂ R1M.independent hL₁.2.1 hR1M_O hL₁.2.2.2.1 hAnc1S hAnc1T
      (fun a => by dsimp only [Function.comp]; rw [hIdx1S, h1Aux.2.2.2.2.2.2.2.1]; rfl)
      (fun b => by dsimp only [Function.comp]; rw [hIdx1T, h1AuxTProps.1])
      (fun s => by rw [h1Aux.2.2.2.2.2.2.2.2.1 s, hFl1S 0])
      (fun s => by rw [h1AuxTProps.2.1 s, hFl1T 0])
      (fun _ _ h => h) (fun _ _ h => h)
      (hCoverAnc.2.2.2.2.2.2.1 R1M.finite (h2c1a_near0 R1M.finite) h1Aux.2.2.2.2.2.2.2.1 hSame1S h1Aux.2.2.2.2.2.2.1)
      (hCoverAnc.2.2.2.2.2.2.1 hRefId1 (h2c1a_near0 hRefId1) h1AuxTProps.1 hSame1T h1AuxTProps.2.2.1)
      h1AuxTProps.2.2.2 with
    ⟨kSM, _, Cs_M, _, hAncSM, _, _, _, _⟩
  -- Step 4: Build c₂_aux, Cm_M, Ct_M via hRefRestr.2.1 on L₂.cTo + hh2a1.2, then guarded c₂_M
  have hRefId2 := h2c1a_ref_id hL₂.2.1; have hIdAff2 := h57aff.2.1.1 Λ (Fin L₂.n) (opToCalibratedAffine L₂.tgtObj) (h2c1a_cal hL₂.2.1)
  have hStd2N2 : h4RootSliceStandardAtV1 (h2To0.symm ▸ L₂.N2) := by
    have hG : ∀ (y : MPt) (hy : y = 0), h4RootSliceStandardAtV1 (hy.symm ▸ L₂.N2) := by rintro _ rfl; exact hL2d.2.1
    exact hG _ h2To0
  have hFl2N1 := h2c1a_flat_of_anc hL₂.2.2.1 hL2d.2.2.1
  have hFl2N2 : (h2To0.symm ▸ L₂.N2).flat (L₂.cTo.affHom.base 0) ((false, false), false) f1CalibratedConePt = L₂.tgtObj.coneFrame (L₂.cTo.affHom.base 0) := by
    have h0 := h2c1a_flat_of_anc hL₂.2.2.2.1 hL2d.2.2.2.1
    have hG : ∀ (y : MPt) (hy : y = 0), (hy.symm ▸ L₂.N2).flat y ((false, false), false) f1CalibratedConePt = L₂.tgtObj.coneFrame y := by rintro _ rfl; exact h0
    exact hG _ h2To0
  have hFromq2C : IsCalibratedAffineComparison (opToCalibratedAffine O₂_M) (opToCalibratedAffine L₂.srcObj) R2M.fromHom := by
    rw [hShr.1]; exact R2M.backward
  rcases hRefRestr.2.1 L₂.N1 (h2To0.symm ▸ L₂.N2) hL₂.1 hL₂.2.1 hO2M hL₂.2.1 hR2M_L2 hRefId2
      (h2c1a_sky0 hL₂.1) (by rw [h2To0]; exact h2c1a_sky0 hL₂.2.1) (h2c1a_sky0 hO2M) (by rw [h2To0]; exact h2c1a_sky0 hL₂.2.1)
      (h2c1a_near0 hR2M_L2) (by rw [h2To0]; exact h2c1a_near0 hRefId2)
      R2M.fromBase (R2M.fromSrc.trans R2M.chart.symm) R2M.fromMap hFromq2C rfl rfl rfl hIdAff2
      (by rw [h2To0]; intro a b z j hj; exact ((h2c1a_at hL₂.2.1).2.1 j _).2 ((h2c1a_at hL₂.2.1).2.2.2.2.1 _ j hj))
      (fun b _ hy => (hU2M b).2.2.1 (R2M.chart ▸ hy)) hL2d.1 hStd2N2
      (fun b q hq => ((h2c1a_ref_mod hR2M_L2).self_of_nhds).1 b hq)
      (fun c q hq => by have hG : ∀ (y : MPt) (hy : y = 0), ((q 0, q 1), (1 : ℂ)) ∈ L₂.tgtObj.modDom y c → ((q 0, q 1), (1 : ℂ)) ∈ L₂.tgtObj.modDom y c := fun _ _ h => h
                        exact hG _ h2To0 hq)
      hFl2N1 hFl2N2 hR2To with
    ⟨c2_aux, γ2M, δ2M, fγ2M, fδ2M, CmM_raw, Ct2_raw, old2M, old2T, h2Aux0_x, h2Aux⟩
  let _ : Fintype γ2M := fγ2M; let _ : Fintype δ2M := fδ2M
  have h2Aux0 : c2_aux.affHom.base 0 = 0 := h2Aux0_x.trans h2To0
  rcases hL2d.2.2.1 with ⟨_, Cs2A, old2S, hAnc2S, hIdx2S, hFl2S, hSame2S⟩
  rcases hL2d.2.2.2.1 with ⟨_, Ct2A, old2T0, hAnc2T, hIdx2T, hFl2T, hSame2T⟩
  have h2AuxR := h2Aux.2.2.2.2.2.2.2.2.2
  have h2AuxTProps := h2c1a_unpack_aux_tgt L₂.N2 Ct2_raw old2T h2To0 h2Aux0_x h2Aux0
    h2AuxR.1 h2AuxR.2.1 h2AuxR.2.2.1 h2AuxR.2.2.2.1 h2AuxR.2.2.2.2.1 h2AuxR.2.2.2.2.2.1 h2AuxR.2.2.2.2.2.2.1 h2AuxR.2.2.2.2.2.2.2
  rcases hh2a1.2 Λ O₂ O₃ O₂_M L₂.tgtObj m2 L₂.tgtRef L₂.srcRef L₂.tgtRef c2_aux old₂ old₃ Cs2A Ct2A CmM_raw (h2c1a_cast_mod_atlas h2To0 Ct2_raw)
      (old2S ∘ old2M) (old2T0 ∘ old2T) h2Aux0 hO₂ hO₃ hO2M hL₂.2.1 hR2M_O hL₂.2.2.2.1 hAnc2S hAnc2T
      (fun b => by dsimp only [Function.comp]; rw [hIdx2S, h2Aux.2.2.2.2.2.2.2.1]; rfl)
      (fun c => by dsimp only [Function.comp]; rw [hIdx2T, h2AuxTProps.1])
      (fun s => by rw [h2Aux.2.2.2.2.2.2.2.2.1 s, hFl2S 0])
      (fun s => by rw [h2AuxTProps.2.1 s, hFl2T 0])
      (fun _ _ h => h) (fun _ _ h => h)
      (hCoverAnc.2.2.2.2.2.2.1 hR2M_L2 (h2c1a_near0 hR2M_L2) h2Aux.2.2.2.2.2.2.2.1 hSame2S h2Aux.2.2.2.2.2.2.1)
      (hCoverAnc.2.2.2.2.2.2.1 hRefId2 (h2c1a_near0 hRefId2) h2AuxTProps.1 hSame2T h2AuxTProps.2.2.1)
      h2AuxTProps.2.2.2 with
    ⟨kMM, kTM, Cm_M, Ct_M, hAncMM, hAncTM, hStdMM, hStdTM, hc2AuxM⟩
  rcases h2c1a_guarded_src_restr h57aff h57cal hAffGerm hRefDesc hGluing hFaith hh2b1
      L₂.N1 L₂.N2 Cm_M Ct_M h2To0 h2Aux0 hL₂.1 hO2M hL₂.2.1 hR2M_L2
      R2M.fromBase (R2M.fromSrc.trans R2M.chart.symm) R2M.fromMap hFromq2C
      (fun b _ hy => (hU2M b).2.2.1 (R2M.chart ▸ hy)) hL2d.2.2.2.2.1 (h2Aux.2.1.trans hL2d.2.2.2.2.1)
      h2Aux.1 h2Aux.2.2.1 h2Aux.2.2.2.1 h2Aux.2.2.2.2.1 hStdMM hStdTM
      (h2c1a_flat_of_anc hR2M_O hAncMM) (h2c1a_flat_of_anc hL₂.2.2.2.1 hAncTM) hR2To hc2AuxM with
    ⟨c₂_M, h2M0, hs2M, hb2M, hk2M, hT2M, hF2M, hDt2M, hR2M⟩
  have hGerm2M : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O₂_M) (opToCalibratedAffine L₂.tgtObj)
      (c₂_M.affHom, 1) (h4CompAffHom (opToCalibratedAffine O₃) (h4CompAffHom (opToCalibratedAffine O₂) h_from2M h₂) L₂.h_to_tgt, 1) := by
    have hCmp := hAffComp Λ _ _ _ _ (opToCalibratedAffine O₃) _ _ L₂.h_to_tgt (h2c1a_cal hO2M) (h2c1a_cal hO₃) (h2c1a_cal hL₂.2.1)
      (hAffComp Λ _ _ _ _ (opToCalibratedAffine O₂) (opToCalibratedAffine O₃) h_from2M h₂ (h2c1a_cal hO2M) (h2c1a_cal hO₂) (h2c1a_cal hO₃) hf2Mc hh₂)
      hL2c.2.2.2.2.2.2.2.1
    exact ⟨h2c1a_germ_eq_of_base h57aff h57cal (h2c1a_cal hO2M) (h2c1a_cal hL₂.2.1)
      (h2c1a_phys_to_aff h2M0 (hs2M ▸ hR2M.1)) hCmp
      (Eventually.of_forall fun x => by
        show c₂_M.affHom.base x = L₂.h_to_tgt.base (h₂.base (h_from2M.base x))
        rw [hb2M, hL2d.2.2.2.2.2.2.1, hL2c.2.2.2.2.1, hf2Mb]; rfl), rfl⟩
  refine ⟨mM, O₁_M, O₂_M, q1, q2, h_from1M, h_to2M, h_from2M, h_to_L1tgt, c₂_M, kSM, kMM, kTM, Cs_M, Cm_M, Ct_M, h2M0,
    ⟨R1M.independent, hO2M, R1M.finite, hR1M_O, hR2M_L2, hR2M_O, hFull1M_O, hO1M_UY, hO1M_UOp,
     fun b => ⟨fun y hy => (hU2M b).2.2.2.1 (R2M.chart ▸ hy), fun y hy => (hU2M b).2.2.2.2.1 (R2M.chart ▸ hy)⟩, hO2Mraw_UOp,
     fun b1 b2 => ⟨fun _ hq => (hShr.2.2.1 b1 b2 hq).1.1.2, fun _ hq => ⟨(hShr.2.2.1 b1 b2 hq).1.2, (hShr.2.2.1 b1 b2 hq).2⟩⟩,
     fun b1 b2 b3 => ⟨fun _ hq => (hShr.2.2.2.1 b1 b2 b3 hq).1.1.1.2,
       fun _ hq => ⟨⟨(hShr.2.2.2.1 b1 b2 b3 hq).1.1.2, (hShr.2.2.2.1 b1 b2 b3 hq).1.2⟩, (hShr.2.2.2.1 b1 b2 b3 hq).2⟩⟩,
     hModNV, hIn1t_raw.mono fun _ hx a b z v hv => (hx a b z v hv).1⟩,
    ⟨hf1Mb, hf1Mv, hf1Mf, hf1Mc, ht2Mb, ht2Mv, ht2Mf, ht2Mc, h2c1a_to_vsrc_cov hO₂ hO2M hR2M_O ht2Ms,
     hf2Mb, hf2Mv, hf2Mf, hf2Mc, ht1tb, ht1tv, ht1tf, ht1tc, h2c1a_to_vsrc_cov hO₂ hL₁.2.1 hL₁.2.2.2.1 ht1ts⟩,
    ⟨hAncSM, hAncMM, hAncTM, hs2M, hb2M, hk2M, hT2M, hF2M, hDt2M, hGerm2M, hR2M⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
