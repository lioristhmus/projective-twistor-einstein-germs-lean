module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_canonical_affine_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_aff_germ_cancellation_and_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_cover_and_anchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_recenter_and_spin_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_comp_refinement_assembly_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2a1_root_reanchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2c1b1_target_bridge_c1m_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2c1b2_recenter_c2_at_zero_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2c1b_bridged_leg_comp_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Compact Atlas, Phase, Recentering, and Slit-Window Transfer Utilities -/

private lemma h2c1b_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h2c1b_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloAtlas 5 O.UY O.OY O.phiY := (h2c1b_cal hO).1.1
private lemma h2c1b_locMod {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleV2 O := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h2c1b_mod0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleAtV2 O 0 := let ⟨_, hWn, _, hMod, _⟩ := h2c1b_locMod hO; hMod 0 (mem_of_mem_nhds hWn)
private lemma h2c1b_clock0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    ∀ᶠ x in 𝓝 (0 : MPt), h4MovingAffineClockAtV1 O x := (h2c1b_cal hO).2.2.2.2.1.mono fun _ hx => hx.2.2.2.1
private lemma h2c1b_sky0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W1, hW1n, hW1o, hW1cov⟩
  rcases (h2c1b_cal hO).1.2.2.1 with ⟨W2, hW2n, hW2hol⟩
  rcases h2c1b_locMod hO with ⟨W3, hW3n, hW3o, hW3mod, _⟩
  rcases _root_.mem_nhds_iff.mp (Filter.inter_mem hW2n (h2c1b_cal hO).1.2.2.2) with ⟨W4, hW4s, hW4o, h04⟩
  exact ⟨W1 ∩ W3 ∩ W4, Filter.inter_mem (Filter.inter_mem hW1n hW3n) (hW4o.mem_nhds h04),
    (hW1o.inter hW3o).inter hW4o, fun ab1 ab2 y hy => hW2hol ab1 ab2 y ⟨(hW4s hy.1.2).1, hy.2⟩,
    fun x hx => ⟨(hW4s hx.2).2, hW1cov x hx.1.1, hW3mod x hx.1.2⟩⟩
private lemma h2c1b_ref_Q {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      (∃ a : κ, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a ∧ AtlasSame O.OY O.phiY (ref a, atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) (O.Q x ab1 ab2 z)) ∧
      (∀ a : κ, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a → AtlasSame O.OY O.phiY (ref a, atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) (O.Q x ab1 ab2 z) ∧ O'.tau x ab1 ab2 z a = O.tau x ab1 ab2 z (ref a)) :=
  hRef.2.2.2.2.1
private lemma h2c1b_ref_phiY {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) (a b : κ) (y : P9Pt) (hy : y ∈ O'.OY a b) :
    O'.phiY a b y = O.phiY (ref a) (ref b) y ∧ O'.cY a b y = O.cY (ref a) (ref b) y ∧ O'.u1Shift a b y = O.u1Shift (ref a) (ref b) y :=
  hRef.2.2.2.2.2.2.1 a b y hy
private lemma h2c1b_ref_mod {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) :
    ∀ᶠ x in 𝓝 (0 : MPt), (∀ a, O'.modDom x a ⊆ O.modDom x (ref a)) ∧
      (∀ a U W m d P v, OpModDomLiftsInto O' x a U W → f1ZIsAnalytic m U P → opModIsAnalytic d W v → opModEqOn W (O'.modAct x a P v) (O.modAct x (ref a) P v)) ∧
      (∀ a b W_src W_tgt d v, OpModOvPair O' x a b W_src W_tgt → opModIsAnalytic d W_src v → opModEqOn W_tgt (O'.tauMod x a b v) (O.tauMod x (ref a) (ref b) v)) ∧
      (∀ a q, O'.skyFrame x a q = O.skyFrame x (ref a) q) :=
  hRef.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h2c1b_near0 {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) : h4IsOpRefinementNear O O' ref 0 := by
  filter_upwards [h2c1b_ref_Q hRef, hRef.2.2.2.2.2.1, h2c1b_ref_mod hRef] with x h1 h2 h3
  exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩
private lemma h2c1b_same_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ) {p : ι × P9Pt} (hp : p.2 ∈ U p.1) : AtlasSame O φ p p :=
  ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩
private lemma h2c1b_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩
private lemma h2c1b_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt} (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1); exact ⟨h.1, by rw [← h.2, h1.2, h2.2]⟩
private lemma h2c1b_in_coord {ι : Type} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt} {p : ι × P9Pt} {i : ι}
    (h : AtlasInChart O p i) : AtlasSame O φ p (i, atlasCoord φ p i) := ⟨h, rfl⟩
private lemma h2c1b_id_cover {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O)
    {V : ι → Set P9Pt} (hV : ∀ a b z i, AtlasInChart O.OY (O.Q 0 a b z) i → atlasCoord O.phiY (O.Q 0 a b z) i ∈ V i) :
    h4c2c_chartsCoverSky O 0 id V := fun a b z => by
  rcases (h2c1b_mod0 hO).2.2.2.1 a b z with ⟨j, h1, h2, hIn⟩; exact ⟨j, h1, h2, hIn, hV _ _ _ j hIn⟩
private lemma h2c1b_jac_id (x : Point) : ActualNonlinearMetricPullback.jacobian id x = 1 := by
  ext a b; simp [ActualNonlinearMetricPullback.jacobian, Matrix.one_apply, Pi.single_apply]
private lemma h2c1b_aff_to_phys {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {h : CalibratedAffineHom ι κ} (hc : IsCalibratedAffineComparison C1 C2 h) :
    IsCalibratedAffinePhysicalArrow C1 C2 1 (fun _ => 1) id id h 1 := by
  have hL : (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian id (h.base 0) * 1) *
      FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap = ContinuousLinearMap.id ℂ MPt := by
    rw [h2c1b_jac_id, mul_one, one_mul, FullSpinGroup.vectorMatrix_one]; ext v; simp
  exact ⟨hc.1, by simp [hc.2.1], by simp, hL.symm ▸ hc.2.2.1, hc.2.2.2.1, by rw [hc.2.1]; exact hc.2.2.2.2.1, hc.2.2.2.2.2⟩
private lemma h2c1b_phys_to_aff {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {h : CalibratedAffineHom ι κ} (hb0 : h.base 0 = 0)
    (hp : IsCalibratedAffinePhysicalArrow C1 C2 1 (fun _ => 1) id id h 1) :
    IsCalibratedAffineComparison C1 C2 h := by
  have hL : (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian id (h.base 0) * 1) *
      FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap = ContinuousLinearMap.id ℂ MPt := by
    rw [h2c1b_jac_id, mul_one, one_mul, FullSpinGroup.vectorMatrix_one]; ext v; simp
  exact ⟨hp.1, hb0, hL ▸ hp.2.2.2.1, hp.2.2.2.2.1, by rw [← hb0]; exact hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩
private lemma h2c1b_phys_upgrade {Lam : ℂ} {ι κ : Type}
    {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {g hN : MetricField} {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {h : CalibratedAffineHom ι κ} (hCNC : IsCanonicalNormalChartOf Lam g hN ρ E φ ψ)
    (hb0 : h.base 0 = 0) (hp : IsCalibratedAffinePhysicalArrow C1 C2 1 (fun _ => 1) id id h 1) :
    IsCalibratedAffinePhysicalArrow C1 C2 ρ E φ ψ h 1 := by
  have hJac0 : ActualNonlinearMetricPullback.jacobian φ 0 = 1 := by
    ext a b; simp [ActualNonlinearMetricPullback.jacobian, hCNC.2.2.2.2.1.fderiv, Matrix.one_apply, Pi.single_apply]
  have hL : (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φ (ψ (h.base 0)) * E (ψ (h.base 0))) *
      FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap = ContinuousLinearMap.id ℂ MPt := by
    rw [hb0, hCNC.2.2.2.2.2.2.1, hJac0, hCNC.2.1.1, mul_one, one_mul, FullSpinGroup.vectorMatrix_one]; ext v; simp
  have hL1 : (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian id (h.base 0) * 1) *
      FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap = ContinuousLinearMap.id ℂ MPt := by
    rw [h2c1b_jac_id, mul_one, one_mul, FullSpinGroup.vectorMatrix_one]; ext v; simp
  exact ⟨hp.1, by rw [hb0, hCNC.2.2.2.2.2.2.1]; exact Metric.mem_ball_self hCNC.1.1,
    by rw [hb0, hCNC.2.2.2.2.2.2.1, hCNC.2.2.2.1], hL.symm ▸ hL1 ▸ hp.2.2.2.1, hp.2.2.2.2⟩
private lemma h2c1b_germ_eq_of_base (h57aff : T_5_7_affine_recognition_v1) (h57cal : T_5_7_calibrated_affine_equivalence_v1)
    {Lam : ℂ} {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    (hC1 : IsCalibratedAffineObject Lam C1) (hC2 : IsCalibratedAffineObject Lam C2)
    {h1 h2 : CalibratedAffineHom ι κ} (hc1 : IsCalibratedAffineComparison C1 C2 h1)
    (hc2 : IsCalibratedAffineComparison C1 C2 h2) (hb : h1.base =ᶠ[𝓝 (0 : MPt)] h2.base) :
    CalibratedAffineComparisonGermEq C1 C2 h1 h2 := by
  obtain ⟨g1, _, _, _, _, _, _, _, _, hg1, _⟩ := h57cal.1.2.1 Lam ι C1 hC1
  obtain ⟨g2, _, _, _, _, _, _, _, _, hg2, _⟩ := h57cal.1.2.1 Lam κ C2 hC2
  exact (h57aff.2.2.1 Lam ι κ C1 C2 hC1 hC2 g1 g2 hg1 hg2).2.2 h1 h2 hc1 hc2 hb
private lemma h2c1b_oy_full_of_from {Lam : ℂ} {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hO' : IsIndependentOperatorObjectV2 Lam O')
    {h_from : CalibratedAffineHom κ ι} (hV : h_from.Vsrc = O'.UY) (hf : h_from.f = fun p => (ref p.1, p.2))
    (hC : IsCalibratedAffineComparison (opToCalibratedAffine O') (opToCalibratedAffine O) h_from) :
    ∀ a b, O.OY (ref a) (ref b) ∩ O'.UY a ∩ (O.phiY (ref a) (ref b)) ⁻¹' O'.UY b ⊆ O'.OY a b := by
  have hA := h2c1b_at hO; have hA' := h2c1b_at hO'; intro a b y ⟨⟨hyO, hyUa⟩, hyUb⟩
  have hMA : AtlasMapsTo O'.OY O'.phiY O.OY O.phiY h_from.Vsrc h_from.f (a, y) (ref a, y) :=
    ⟨(a, y), h2c1b_same_refl hA' hyUa, by rw [hV]; exact hyUa, by rw [hf]; exact h2c1b_same_refl hA ((hA.2.1 (ref a) (ref b)).2 hyO)⟩
  have hMB : AtlasMapsTo O'.OY O'.phiY O.OY O.phiY h_from.Vsrc h_from.f (b, O.phiY (ref a) (ref b) y) (ref a, y) :=
    ⟨(b, O.phiY (ref a) (ref b) y), h2c1b_same_refl hA' hyUb, by rw [hV]; exact hyUb, by rw [hf]; exact h2c1b_same_symm hA ⟨hyO, rfl⟩⟩
  rcases hC.2.2.2.2.2.2.2.1 _ _ hMA with ⟨q1, hq1S, hq1V, hq1F⟩
  rcases hC.2.2.2.2.2.2.2.1 _ _ hMB with ⟨q2, hq2S, hq2V, hq2F⟩
  have hF := hC.2.2.2.2.2.2.1.1 q1 q2 hq1V hq2V (h2c1b_same_trans hA (h2c1b_same_symm hA hq1S) hq2S)
  exact (h2c1b_same_trans hA' (h2c1b_same_symm hA' hq1F) (h2c1b_same_trans hA' hF hq2F)).1
private lemma h2c1b_oy_full_comp {ι α β : Type} [Fintype α] [Fintype β]
    {O : IndependentOperatorTuple ι} {O1 : IndependentOperatorTuple α} {O2 : IndependentOperatorTuple β}
    {r1 : α → ι} {r2 : β → α} (hRef1 : IsOpFiniteRefinementV2 O O1 r1) (hRef2 : IsOpFiniteRefinementV2 O1 O2 r2)
    (hF1 : ∀ a b, O.OY (r1 a) (r1 b) ∩ O1.UY a ∩ (O.phiY (r1 a) (r1 b)) ⁻¹' O1.UY b ⊆ O1.OY a b)
    (hF2 : ∀ a b, O1.OY (r2 a) (r2 b) ∩ O2.UY a ∩ (O1.phiY (r2 a) (r2 b)) ⁻¹' O2.UY b ⊆ O2.OY a b) :
    ∀ a b, O.OY (r1 (r2 a)) (r1 (r2 b)) ∩ O2.UY a ∩ (O.phiY (r1 (r2 a)) (r1 (r2 b))) ⁻¹' O2.UY b ⊆ O2.OY a b := by
  intro a b y ⟨⟨hyO, hyUa⟩, hyUb⟩
  have h1 := hF1 (r2 a) (r2 b) ⟨⟨hyO, (hRef2.1 a).2.1 hyUa⟩, (hRef2.1 b).2.1 hyUb⟩
  exact hF2 a b ⟨⟨h1, hyUa⟩, by show O1.phiY (r2 a) (r2 b) y ∈ O2.UY b; rw [(h2c1b_ref_phiY hRef1 (r2 a) (r2 b) y h1).1]; exact hyUb⟩
private lemma h2c1b_flat_of_anc {ι α₀ : Type} [Fintype α₀] {m k : ℕ}
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple (Fin m)} {r : Fin m → ι}
    {old : H4OriginalRootAtEndpointV1 (α := α₀) O 0}
    {N : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k) (fun _ : MPt => O') (fun _ => (0 : MPt))
      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom 0 a)}
    (hRef : IsOpFiniteRefinementV2 O O' r) (hAnc : j6eRefRootSliceAnchoredTo r old N) :
    N.flat 0 ((false, false), false) f1CalibratedConePt = O'.coneFrame 0 := by
  rcases hAnc.2 with ⟨C, _, hA, _, hFl, _⟩
  rw [hFl 0, hA.2.2.2.1 0, hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact old.reference
private lemma h2c1b_std_of_anc (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    {Lam : ℂ} {ι α₀ : Type} [Fintype α₀] {m k : ℕ}
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple (Fin m)} {r : Fin m → ι}
    {old : H4OriginalRootAtEndpointV1 (α := α₀) O 0}
    {N : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k) (fun _ : MPt => O') (fun _ => (0 : MPt))
      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom 0 a)}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hAnc : j6eRefRootSliceAnchoredTo r old N) :
    h4RootSliceStandardAtV1 N := by
  rcases hAnc.2 with ⟨C, oldN, hA, _, _, hSame⟩
  exact hCoverAnc.2.2.2.2.2.1 hO (h2c1b_sky0 hO) old C hA N oldN hSame
private def h2c1b_cast_mod_atlas {ι γ : Type} [Fintype γ] {O : IndependentOperatorTuple ι}
    {x y : MPt} (h : x = y)
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O) (fun _ : MPt => x)
      (fun (_ : MPt) (b : ι) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom x b)) :
    H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O) (fun _ : MPt => y)
      (fun (_ : MPt) (b : ι) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom y b) :=
  @Eq.rec MPt x (fun z _ => H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O) (fun _ : MPt => z)
    (fun (_ : MPt) (b : ι) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom z b)) A y h
private lemma h2c1b_cast_heq {ι γ : Type} [Fintype γ] {O : IndependentOperatorTuple ι}
    {x y : MPt} (h : x = y)
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O) (fun _ : MPt => x)
      (fun (_ : MPt) (b : ι) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom x b)) :
    HEq (h2c1b_cast_mod_atlas h A) A := by
  subst h; rfl
private lemma h2c1b_unpack_C3 {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {m : ℕ} {O' : IndependentOperatorTuple (Fin m)} {r : Fin m → ι} {γ : Type} [Fintype γ]
    {y z : MPt} (hy : y = 0) (hz : z = y)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O) (fun _ => (0 : MPt))
      (fun (_ : MPt) (b : ι) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 b))
    (N : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O') (fun _ => y)
      (fun (_ : MPt) (b : Fin m) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom y b))
    (old : γ → α)
    (hS : (∀ a, (h2c1b_cast_mod_atlas hy.symm C).index (old a) = r (N.index a)) ∧
      (∀ a, y ∈ (h2c1b_cast_mod_atlas hy.symm C).X (old a) ∧ N.V a ⊆ (h2c1b_cast_mod_atlas hy.symm C).V (old a)) ∧
      (∀ a, N.X a = univ) ∧ (∀ a s, N.standard a s = (h2c1b_cast_mod_atlas hy.symm C).standard (old a) y) ∧
      (∀ s, N.flat s = (h2c1b_cast_mod_atlas hy.symm C).flat y) ∧
      (∀ a s q, (N.line a).frame.line (s, q) = ((h2c1b_cast_mod_atlas hy.symm C).line (old a)).frame.line (y, q)) ∧
      (∀ a s q, (N.line a).frame.relativeSquare (s, q) = ((h2c1b_cast_mod_atlas hy.symm C).line (old a)).frame.relativeSquare (y, q)) ∧
      (∀ a s, (N.line a).frame.baseFrame s = ((h2c1b_cast_mod_atlas hy.symm C).line (old a)).frame.baseFrame y) ∧
      ∀ a s (hs : s ∈ N.X a) p (hp : p ∈ h1SymbolCone (N.V a)),
        ∃ (hs₀ : y ∈ (h2c1b_cast_mod_atlas hy.symm C).X (old a)) (hp₀ : p ∈ h1SymbolCone ((h2c1b_cast_mod_atlas hy.symm C).V (old a)))
          (e : H1RootGermV1 O' y (N.index a) p ≃ H1RootGermV1 O y ((h2c1b_cast_mod_atlas hy.symm C).index (old a)) p),
          (∀ v, h1GermAngularReadV1 (N.line a) s hs p hp v = h1GermAngularReadV1 ((h2c1b_cast_mod_atlas hy.symm C).line (old a)) y hs₀ p hp₀ (e v)) ∧
          (∀ v : H1RootGermRepV1 O' y (N.index a) p, ∃ L : OpModDomLiftsInto O y ((h2c1b_cast_mod_atlas hy.symm C).index (old a)) v.U v.W,
            e (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, L, v.at_point, v.rep⟩) ∧
          ∀ v : H1RootGermRepV1 O y ((h2c1b_cast_mod_atlas hy.symm C).index (old a)) p,
            let U := v.U ∩ O'.UOp (N.index a); let W := v.W ∩ O'.modDom y (N.index a)
            ∃ (L : OpModDomLiftsInto O' y (N.index a) U W) (hW : p ∈ W) (hv : opModIsAnalytic 0 W v.rep.val),
              e.symm (Quot.mk _ v) = Quot.mk _ ⟨U, W, L, hW, ⟨v.rep.val, hv⟩⟩)
    {mS : ℕ} {O1' : IndependentOperatorTuple (Fin mS)} {γS : Type} [Fintype γS]
    {c3 : OpPhysicalComparison (Fin mS) (Fin m)} (hc30 : c3.affHom.base 0 = z)
    {C1' : H1SlitProjectiveCalibrationAtlasV1 (α := γS) (fun _ : MPt => O1') (fun _ => (0 : MPt))
      (fun (_ : MPt) (a : Fin mS) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a)}
    (hR3 : IsRootedOpPhysicalComparisonV1 O1' O' 1 (fun _ => 1) id id c3 C1'
      (@Eq.rec MPt y (fun x _ => H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O') (fun _ => x)
        (fun (_ : MPt) (b : Fin m) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom y b)) N (c3.affHom.base 0) (hc30.trans hz).symm)) :
    let N0 := h2c1b_cast_mod_atlas hy N
    (∀ a, C.index (old a) = r (N0.index a)) ∧ (∀ s, N0.flat s = C.flat 0) ∧
    h4SameOriginalRootSliceV1 C N0 old ∧
    IsRootedOpPhysicalComparisonV1 O1' O' 1 (fun _ => 1) id id c3 C1'
      (@Eq.rec MPt (0 : MPt) (fun x _ => H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O') (fun _ => x)
        (fun (_ : MPt) (b : Fin m) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom 0 b)) N0 (c3.affHom.base 0) (hc30.trans (hz.trans hy)).symm) := by
  subst hy; subst hz; dsimp only [h2c1b_cast_mod_atlas] at hS ⊢
  exact ⟨hS.1, hS.2.2.2.2.1, ⟨hS.2.1, hS.2.2.2.1, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2⟩, hR3⟩

/-! ### Section 2: Main Theorem (`S_j_6e_h2c1b_bridged_leg_comp_v1_v1`) -/

theorem S_j_6e_h2c1b_bridged_leg_comp_v1_v1
    (h57aff : T_5_7_affine_recognition_v1)
    (h57cal : T_5_7_calibrated_affine_equivalence_v1)
    (hAffComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hRecenter : T_h_4c2c_moving_recenter_and_spin_core_v1)
    (hCompAssm : T_h_4c2c_moving_comp_refinement_assembly_v1)
    (hh2a1 : T_j_6e_h2a1_root_reanchor_v1)
    (hh2c1b1 : T_j_6e_h2c1b1_target_bridge_c1m_v1)
    (hh2c1b2 : T_j_6e_h2c1b2_recenter_c2_at_zero_v1) :
    T_j_6e_h2c1b_bridged_leg_comp_v1 := by
  intro Λ ι₁ ι₂ ι₃ α₁ α₂ α₃ _ _ _ O₁ O₂ O₃ h₁ g₁ h₂ g₂ old₁ old₂ old₃ L₁ L₂
    hO₁ hO₂ hO₃ hh₁ hg₁ hh₂ hg₂ hL₁ hL₂
  rcases hh2c1b1 Λ O₁ O₂ O₃ h₁ g₁ h₂ g₂ old₁ old₂ old₃ L₁ L₂ hO₁ hO₂ hO₃ hh₁ hg₁ hh₂ hg₂ hL₁ hL₂ with
    ⟨mM, O₁_M, O₂_M, q1, q2, c₁_M, c₂_M, kSM, kMM, kTM, Cs_M, Cm_M, Ct_M, h1M0, h2M0,
     hO1M, hO2M, hR1M_L1, hR1M_O, hR2M_L2, hR2M_O, hFull1M_O, hU2M_OOp, hAncS, hAncM, hAncT,
     h1Ms, h1Mb, h1Mk, h1MT, h1MF, h1MDtgt, hR1M, h2Ms, h2Mb, h2Mk, h2MT, h2MF, h2MDtgt, hR2M⟩
  let m1 : Fin mM → ι₂ := L₁.tgtRef ∘ q1
  let m2 : Fin mM → ι₂ := L₂.srcRef ∘ q2
  -- Step 1: Recenter O₂_M along c₁_M.affHom.base via hRecenter.1,2 to get IsIndependentOperatorObjectV2 Λ O₂_pb
  rcases (hRecenter.1 O₂_M hO2M).1 with ⟨g2, hN2, ρ2, E2, φ2, ψ2, hg2, _, hAdm2⟩
  rcases (hRecenter.1 L₂.tgtObj hL₂.2.1).1 with ⟨g3, hN3, ρ3, E3, φ3, ψ3, hg3, _, hAdm3⟩
  have hR1M_up : IsRootedOpPhysicalComparisonV1 O₁_M O₂_M ρ2 E2 φ2 ψ2 c₁_M Cs_M (h1M0.symm ▸ Cm_M) :=
    ⟨h1Ms.symm ▸ h2c1b_phys_upgrade hAdm2.1 h1M0 (h1Ms ▸ hR1M.1), hR1M.2⟩
  have hR2M_up : IsRootedOpPhysicalComparisonV1 O₂_M L₂.tgtObj ρ3 E3 φ3 ψ3 c₂_M Cm_M (h2M0.symm ▸ Ct_M) :=
    ⟨h2Ms.symm ▸ h2c1b_phys_upgrade hAdm3.1 h2M0 (h2Ms ▸ hR2M.1), hR2M.2⟩
  rcases hRecenter.2 Cm_M (h2M0.symm ▸ Ct_M) hO2M hL₂.2.1 hg2 hg3 hAdm2 hAdm3
      (by rw [h2M0]; exact h2c1b_sky0 hL₂.2.1) (by rw [h2M0]; exact h2c1b_clock0 hL₂.2.1) hR2M_up with
    ⟨δ, hδpos, _, hRec⟩
  have hO2pb : IsIndependentOperatorObjectV2 Λ (h4ReindexPointV1 O₂_M c₁_M.affHom.base) :=
    (hRec Cs_M (h1M0.symm ▸ Cm_M) hO1M (by rw [h1M0, hAdm2.1.2.2.2.2.2.2.1]; exact Metric.mem_ball_self hδpos) hR1M_up).1
  -- Step 2: Transfer c₂_M to c₂_pb on O₂_pb retaining literal kOp, TOp, FMod via hh2c1b2
  have hAff1M := h2c1b_phys_to_aff h1M0 (h1Ms ▸ hR1M.1)
  have hStdS := h2c1b_std_of_anc hCoverAnc hO₁ hAncS
  have hStdM := h2c1b_std_of_anc hCoverAnc hO₂ hAncM
  have hStdT := h2c1b_std_of_anc hCoverAnc hO₃ hAncT
  have hFlS := h2c1b_flat_of_anc hR1M_O hAncS
  have hFlM := h2c1b_flat_of_anc hR2M_O hAncM
  have hFlT := h2c1b_flat_of_anc hL₂.2.2.2.1 hAncT
  let O₂_pb := h4ReindexPointV1 O₂_M c₁_M.affHom.base
  let c₂_pb : OpPhysicalComparison (Fin mM) (Fin L₂.n) :=
    { c₂_M with affHom := { c₂_M.affHom with base := fun u => c₂_M.affHom.base (c₁_M.affHom.base u) } }
  let C2x := h2c1b_cast_mod_atlas h1M0.symm Cm_M
  have h2pb0 : c₂_pb.affHom.base 0 = 0 := by change c₂_M.affHom.base (c₁_M.affHom.base 0) = 0; rw [h1M0, h2M0]
  rcases hh2c1b2 c₁_M.affHom.base hAff1M.1 h1M0 hAff1M.2.2.1
      c₂_M h2M0 h2Ms Cm_M C2x Ct_M (h2c1b_cast_heq h1M0.symm Cm_M)
      hO2M hL₂.2.1 hO2pb hStdM hStdT hFlM hFlT hR2M with
    ⟨C₂_pb, hRec2_std, hRec2_fl, hRec2_m1, hRec2_m2, hRec2_m3, hRec2_m4, hRec2_m5, hRec2_R⟩
  -- Step 3: Call hCompAssm.2 (S2 Clause 2b) on (c₁_M, c₂_pb)!
  have hStdM_x : h4RootSliceStandardAtV1 C2x := by
    have hG : ∀ (y : MPt) (hy : (0 : MPt) = y), h4RootSliceStandardAtV1 (h2c1b_cast_mod_atlas hy Cm_M) := by rintro _ rfl; exact hStdM
    exact hG _ h1M0.symm
  have hStdT_x : h4RootSliceStandardAtV1 (h2c1b_cast_mod_atlas h2pb0.symm Ct_M) := by
    have hG : ∀ (y : MPt) (hy : (0 : MPt) = y), h4RootSliceStandardAtV1 (h2c1b_cast_mod_atlas hy Ct_M) := by rintro _ rfl; exact hStdT
    exact hG _ h2pb0.symm
  have hFlM_x : C2x.flat (c₁_M.affHom.base 0) ((false, false), false) f1CalibratedConePt = O₂_M.coneFrame (c₁_M.affHom.base 0) := by
    have hG : ∀ (y : MPt) (hy : (0 : MPt) = y), (h2c1b_cast_mod_atlas hy Cm_M).flat y ((false, false), false) f1CalibratedConePt = O₂_M.coneFrame y := by
      rintro _ rfl; exact hFlM
    exact hG _ h1M0.symm
  have hFlT_x : (h2c1b_cast_mod_atlas h2pb0.symm Ct_M).flat (c₂_pb.affHom.base 0) ((false, false), false) f1CalibratedConePt =
      L₂.tgtObj.coneFrame (c₂_pb.affHom.base 0) := by
    have hG : ∀ (y : MPt) (hy : (0 : MPt) = y), (h2c1b_cast_mod_atlas hy Ct_M).flat y ((false, false), false) f1CalibratedConePt = L₂.tgtObj.coneFrame y := by
      rintro _ rfl; exact hFlT
    exact hG _ h2pb0.symm
  rcases hCompAssm.2 (rho2 := 1) (rho3 := 1) (E2 := fun _ => 1) (E3 := fun _ => 1) (phi2 := id) (psi2 := id)
      (phi3 := id) (psi3 := id) (c1 := c₁_M) (c2_x2 := c₂_pb) Cs_M C2x C₂_pb (h2c1b_cast_mod_atlas h2pb0.symm Ct_M)
      hO1M hO2M hL₂.2.1 hO2pb (by rw [h2pb0]; exact h2c1b_sky0 hL₂.2.1) (by rw [h2pb0]; exact h2c1b_clock0 hL₂.2.1)
      hStdS hStdM_x hRec2_std hStdT_x (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
      hFlS hFlM_x hRec2_fl hFlT_x ⟨hRec2_m1, hRec2_m2, hRec2_m3, hRec2_m4, hRec2_m5⟩
      hR1M hRec2_R with
    ⟨m_comp, n_comp, O₁_comp, O₃_comp, p_s, p_t, midM, h_from1_M, h_to3_M, c_comp,
     γ₁, γ₃, fγ₁, fγ₃, C1', C3', old1', old3', hComp0_pb, hCA⟩
  let _ : Fintype γ₁ := fγ₁; let _ : Fintype γ₃ := fγ₃
  have hComp0 : c_comp.affHom.base 0 = 0 := hComp0_pb.trans h2pb0
  have hCA1 := hCA.2.2.2.2.2.2.2; have hCA2 := hCA1.2.2.2.2.2.2.2.2.2
  have hO1c := hCA.2.1; have hO3c := hCA.2.2.1
  have hRps := hCA.2.2.2.1; have hRpt := hCA.2.2.2.2.1
  have hRps_L1 : IsOpFiniteRefinementV2 L₁.srcObj O₁_comp p_s := hAffGerm.1 (r1 := id) (r2 := p_s) hL₁.1 hO1M hO1c hR1M_L1 hRps
  have hRps_O1 : IsOpFiniteRefinementV2 O₁ O₁_comp (L₁.srcRef ∘ p_s) := hAffGerm.1 hO₁ hO1M hO1c hR1M_O hRps
  have hRpt_O3 : IsOpFiniteRefinementV2 O₃ O₃_comp (L₂.tgtRef ∘ p_t) := hAffGerm.1 hO₃ hL₂.2.1 hO3c hL₂.2.2.2.1 hRpt
  -- Step 4: Direct refinement maps h_from_comp, h_to_comp via hh2a1.1
  have hFull1c : ∀ a b, O₁.OY (L₁.srcRef (p_s a)) (L₁.srcRef (p_s b)) ∩ O₁_comp.UY a ∩
      (O₁.phiY (L₁.srcRef (p_s a)) (L₁.srcRef (p_s b))) ⁻¹' O₁_comp.UY b ⊆ O₁_comp.OY a b :=
    h2c1b_oy_full_comp (r1 := L₁.srcRef) (r2 := p_s) hR1M_O hRps hFull1M_O
      (h2c1b_oy_full_of_from (ref := p_s) hO1M hO1c hCA1.2.1 hCA1.2.2.1 hCA1.2.2.2.1)
  have hL2b := hL₂.2.2.2.2.2.2.2.2.2.2; have hL2c := hL2b.2.2.2.2.2.2.2.2.2
  have hFullL2t := h2c1b_oy_full_of_from (ref := L₂.tgtRef) hO₃ hL₂.2.1 hL2c.2.1 hL2c.2.2.1 hL2c.2.2.2.1
  have hFrom3M : ∃ h_f3 : CalibratedAffineHom (Fin n_comp) (Fin L₂.n),
      h_f3.Vsrc = O₃_comp.UY ∧ h_f3.f = (fun p => (p_t p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O₃_comp) (opToCalibratedAffine L₂.tgtObj) h_f3 := by
    have hA3 := h2c1b_at hL₂.2.1; have hA3c := h2c1b_at hO3c
    have hFull3 : ∀ a b, L₂.tgtObj.OY (p_t a) (p_t b) ∩ O₃_comp.UY a ∩ (L₂.tgtObj.phiY (p_t a) (p_t b)) ⁻¹' O₃_comp.UY b ⊆ O₃_comp.OY a b := by
      intro a b y ⟨⟨hyO, hyUa⟩, hyUb⟩
      have hInvC := hCA1.2.2.2.2.2.2.2.1; have hInvM := hCA1.2.2.2.2.2.2.1; have hInvV := hCA1.2.2.2.2.2.1
      have hMA : AtlasMapsTo O₃_comp.OY O₃_comp.phiY L₂.tgtObj.OY L₂.tgtObj.phiY h_to3_M.Vtgt h_to3_M.fInv (a, y) (p_t a, y) :=
        ⟨(a, y), h2c1b_same_refl hA3c hyUa, by rw [hInvV]; exact hyUa, by rw [hInvM]; exact h2c1b_same_refl hA3 ((hA3.2.1 (p_t a) (p_t b)).2 hyO)⟩
      have hMB : AtlasMapsTo O₃_comp.OY O₃_comp.phiY L₂.tgtObj.OY L₂.tgtObj.phiY h_to3_M.Vtgt h_to3_M.fInv (b, L₂.tgtObj.phiY (p_t a) (p_t b) y) (p_t a, y) :=
        ⟨(b, L₂.tgtObj.phiY (p_t a) (p_t b) y), h2c1b_same_refl hA3c hyUb, by rw [hInvV]; exact hyUb, by rw [hInvM]; exact h2c1b_same_symm hA3 ⟨hyO, rfl⟩⟩
      rcases hInvC.2.2.2.2.2.2.2.2.1 _ _ hMA with ⟨q1, hq1S, hq1V, hq1F⟩
      rcases hInvC.2.2.2.2.2.2.2.2.1 _ _ hMB with ⟨q2, hq2S, hq2V, hq2F⟩
      have hF := hInvC.2.2.2.2.2.1.1 q1 q2 hq1V hq2V (h2c1b_same_trans hA3 (h2c1b_same_symm hA3 hq1S) hq2S)
      exact (h2c1b_same_trans hA3c (h2c1b_same_symm hA3c hq1F) (h2c1b_same_trans hA3c hF hq2F)).1
    rcases hh2a1.1 Λ L₂.tgtObj O₃_comp p_t hL₂.2.1 hO3c hRpt hFull3 with ⟨h_f3, _, _, hv, hf, hc, _⟩
    exact ⟨h_f3, hv, hf, hc⟩
  rcases hFrom3M with ⟨h_f3, hf3v, hf3f, hf3c⟩
  have hFull3c : ∀ a b, O₃.OY (L₂.tgtRef (p_t a)) (L₂.tgtRef (p_t b)) ∩ O₃_comp.UY a ∩
      (O₃.phiY (L₂.tgtRef (p_t a)) (L₂.tgtRef (p_t b))) ⁻¹' O₃_comp.UY b ⊆ O₃_comp.OY a b :=
    h2c1b_oy_full_comp (r1 := L₂.tgtRef) (r2 := p_t) hL₂.2.2.2.1 hRpt hFullL2t
      (h2c1b_oy_full_of_from (ref := p_t) hL₂.2.1 hO3c hf3v hf3f hf3c)
  rcases hh2a1.1 Λ O₁ O₁_comp (L₁.srcRef ∘ p_s) hO₁ hO1c hRps_O1 hFull1c with
    ⟨h_from_comp, _, hfcB, hfcV, hfcF, hfcC, _⟩
  rcases hh2a1.1 Λ O₃ O₃_comp (L₂.tgtRef ∘ p_t) hO₃ hO3c hRpt_O3 hFull3c with
    ⟨_, h_to_comp, _, _, _, _, htcB, htcV, htcF, htcC, _⟩
  -- Step 5: Re-anchor (C1', C3') to Fin-indexed (Cs_comp, Ct_comp) via hh2a1.2
  have hCA3 := hCA2.2.2.2.2.2.2.2.2
  have hUnp3 := h2c1b_unpack_C3 h2pb0 rfl Ct_M C3' old3' hCA2.2.2.1 hComp0_pb hCA3.2.1
  rcases hAncS.2 with ⟨Cs1A, oldS1, hAncS1, hIdxS1, hFlS1, hSameS1⟩
  rcases hAncT.2 with ⟨Ct3A, oldT3, hAncT3, hIdxT3, hFlT3, hSameT3⟩
  rcases hh2a1.2 Λ O₁ O₃ O₁_comp O₃_comp (L₁.srcRef ∘ p_s) (L₂.tgtRef ∘ p_t) L₁.srcRef L₂.tgtRef
      c_comp old₁ old₃ Cs1A Ct3A C1' (h2c1b_cast_mod_atlas h2pb0 C3') (oldS1 ∘ old1') (oldT3 ∘ old3')
      hComp0 hO₁ hO₃ hO1c hO3c hRps_O1 hRpt_O3 hAncS1 hAncT3
      (fun a => by dsimp only [Function.comp]; rw [hIdxS1, hCA2.2.1.1])
      (fun b => by dsimp only [Function.comp]; rw [hIdxT3, hUnp3.1])
      (fun s => by rw [hCA2.2.1.2.2.2.2.1 s, hFlS1 0]) (fun s => by rw [hUnp3.2.1 s, hFlT3 0])
      (fun _ _ h => h) (fun _ _ h => h)
      (hCoverAnc.2.2.2.2.2.2.1 hRps (h2c1b_near0 hRps) hCA2.2.1.1 hSameS1 hCA2.1)
      (hCoverAnc.2.2.2.2.2.2.1 hRpt (h2c1b_near0 hRpt) hUnp3.1 hSameT3 hUnp3.2.2.1) hUnp3.2.2.2 with
    ⟨kS_comp, kT_comp, Cs_comp, Ct_comp0, hAncSc, hAncTc, _, _, hRComp⟩
  -- Step 6: Germ equivalence and bridged domain guard
  have hSpinC : c_comp.spin = 1 := hCA2.2.2.2.2.1.trans h2Ms
  have hBaseC : c_comp.affHom.base = fun u => L₂.cTo.affHom.base (L₁.cTo.affHom.base u) := by
    rw [hCA2.2.2.2.1]; change (fun u => c₂_M.affHom.base (c₁_M.affHom.base u)) = _; rw [h2Mb, h1Mb]
  have hAffC := h2c1b_phys_to_aff hComp0 (hSpinC ▸ hRComp.1)
  have hGermC : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O₁_comp) (opToCalibratedAffine O₃_comp)
      (c_comp.affHom, 1) (h4CompAffHom (opToCalibratedAffine O₃)
        (h4CompAffHom (opToCalibratedAffine O₁) h_from_comp (h4CompAffHom (opToCalibratedAffine O₂) h₁ h₂)) h_to_comp, 1) := by
    have h12 := hAffComp Λ _ _ _ _ (opToCalibratedAffine O₂) (opToCalibratedAffine O₃) h₁ h₂ (h2c1b_cal hO₁) (h2c1b_cal hO₂) (h2c1b_cal hO₃) hh₁ hh₂
    have hRHS := hAffComp Λ _ _ _ _ (opToCalibratedAffine O₃) (opToCalibratedAffine O₃_comp)
      (h4CompAffHom (opToCalibratedAffine O₁) h_from_comp (h4CompAffHom (opToCalibratedAffine O₂) h₁ h₂)) h_to_comp
      (h2c1b_cal hO1c) (h2c1b_cal hO₃) (h2c1b_cal hO3c)
      (hAffComp Λ _ _ _ _ (opToCalibratedAffine O₁) (opToCalibratedAffine O₃) h_from_comp _ (h2c1b_cal hO1c) (h2c1b_cal hO₁) (h2c1b_cal hO₃) hfcC h12) htcC
    have hL1e := hL₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hL2e := hL₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hb1 : L₁.cTo.affHom.base =ᶠ[𝓝 (0 : MPt)] h₁.base := by
      filter_upwards [hL1e.1.1.1] with x hx
      simpa [h4CompAffHom, hL₁.2.2.2.2.2.2.2.2.2.2.1, hL₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hx
    have hb2 : L₂.cTo.affHom.base =ᶠ[𝓝 (0 : MPt)] h₂.base := by
      filter_upwards [hL2e.1.1.1] with x hx
      simpa [h4CompAffHom, hL₂.2.2.2.2.2.2.2.2.2.2.1, hL₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using hx
    have hTend1 : Tendsto L₁.cTo.affHom.base (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
      simpa [h1Mb, h1M0] using hAff1M.1.continuousAt.tendsto
    have hbEq : c_comp.affHom.base =ᶠ[𝓝 (0 : MPt)]
        (h4CompAffHom (opToCalibratedAffine O₃) (h4CompAffHom (opToCalibratedAffine O₁) h_from_comp (h4CompAffHom (opToCalibratedAffine O₂) h₁ h₂)) h_to_comp).base := by
      filter_upwards [hb1, hTend1.eventually hb2] with x hx1 hx2
      simp only [hBaseC, h4CompAffHom, hfcB, htcB, id_eq]; rw [hx2, hx1]
    exact ⟨h2c1b_germ_eq_of_base h57aff h57cal (h2c1b_cal hO1c) (h2c1b_cal hO3c) hAffC hRHS hbEq, rfl⟩
  have hGuard : j6eBridgedCompDomainGuard L₁.srcObj L₁.tgtObj L₁.cTo.affHom O₂
      L₂.srcObj L₂.tgtObj L₂.cTo.affHom O₁_comp O₃_comp c_comp.affHom
      p_s (q1 ∘ midM) (L₁.tgtRef ∘ (q1 ∘ midM)) (L₂.srcRef ∘ (q2 ∘ midM)) (q2 ∘ midM) p_t := by
    intro a b
    have hInl := hCA3.2.2.2 a b
    refine ⟨fun q hq => (h2MDtgt (midM b) (p_t b) q (hInl.1 hq)).1,
      fun q hq => by
        have hEq := (h2MDtgt (midM b) (p_t b) q (hInl.1 hq)).2
        have hIn1 : opCompPhaseMap O₂_M c₂_M.affHom (midM b) (p_t b) q ∈ opCompDtgt O₁_M O₂_M c₁_M.affHom (p_s a) (midM b) := hInl.2 hq
        dsimp only [Function.comp]; rw [← hEq]; exact hU2M_OOp (midM b) hIn1.1,
      fun q hq => by
        have hEq := (h2MDtgt (midM b) (p_t b) q (hInl.1 hq)).2
        have hIn1 : opCompPhaseMap O₂_M c₂_M.affHom (midM b) (p_t b) q ∈ opCompDtgt O₁_M O₂_M c₁_M.affHom (p_s a) (midM b) := hInl.2 hq
        change f1ContactSymplect _ _ (opCompPhaseMap L₂.srcObj L₂.cTo.affHom (q2 (midM b)) (p_t b) q) ∈ _
        rw [← hEq]; exact h1MDtgt (p_s a) (midM b) hIn1⟩
  have hAncTc' : j6eRefRootSliceAnchoredTo (L₂.tgtRef ∘ p_t) old₃ (hComp0 ▸ (hComp0.symm ▸ Ct_comp0)) := by
    have hG : ∀ (y : MPt) (hy : y = 0), j6eRefRootSliceAnchoredTo (L₂.tgtRef ∘ p_t) old₃ (hy ▸ (hy.symm ▸ Ct_comp0)) := by
      rintro _ rfl; exact hAncTc
    exact hG _ hComp0
  refine ⟨m_comp, n_comp, O₁_comp, O₃_comp, p_s, q1 ∘ midM, q2 ∘ midM, p_t, h_from_comp, h_to_comp, c_comp,
    kS_comp, kT_comp, Cs_comp, hComp0.symm ▸ Ct_comp0, hComp0,
    hO1c, hO3c, hRps_L1, hRpt, hRps_O1, hRpt_O3,
    hfcB, hfcV, hfcF, hfcC, htcB, htcV, htcF, htcC,
    hSpinC, hBaseC, hGermC, hGuard,
    fun a b => by rw [hCA2.2.2.2.2.2.1 a b, h2Mk, h1Mk]; rfl,
    fun a1 a2 b1 b2 => by rw [hCA2.2.2.2.2.2.2.1 a1 a2 b1 b2, h2Mk, h2MT, h1MT]; rfl,
    fun a b => by rw [hCA2.2.2.2.2.2.2.2.1 a b, h2MF, h1MF]; rfl,
    hAncSc, hAncTc', hRComp⟩

end ProjectiveTwistorEinsteinGerms.Cards

end