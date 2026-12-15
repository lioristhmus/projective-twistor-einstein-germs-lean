module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_canonical_affine_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_conjugate_aff_hom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_op_composition_and_mixed_conjugation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_cover_and_anchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2c1a_mid_cover_and_restr_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2c1b1a_c1m_op_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Compact Atlas, Phase, Refinement, and Module Utilities -/

private lemma h2b1m_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h2b1m_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloAtlas 5 O.UY O.OY O.phiY := (h2b1m_cal hO).1.1
private lemma h2b1m_locMod {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleV2 O := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h2b1m_mod0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleAtV2 O 0 := let ⟨_, hWn, _, hMod, _⟩ := h2b1m_locMod hO; hMod 0 (mem_of_mem_nhds hWn)
private lemma h2b1m_clock0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    ∀ᶠ x in 𝓝 (0 : MPt), h4MovingAffineClockAtV1 O x := (h2b1m_cal hO).2.2.2.2.1.mono fun _ hx => hx.2.2.2.1
private lemma h2b1m_sky0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W1, hW1n, hW1o, hW1cov⟩
  rcases (h2b1m_cal hO).1.2.2.1 with ⟨W2, hW2n, hW2hol⟩
  rcases h2b1m_locMod hO with ⟨W3, hW3n, hW3o, hW3mod, _⟩
  rcases _root_.mem_nhds_iff.mp (Filter.inter_mem hW2n (h2b1m_cal hO).1.2.2.2) with ⟨W4, hW4s, hW4o, h04⟩
  exact ⟨W1 ∩ W3 ∩ W4, Filter.inter_mem (Filter.inter_mem hW1n hW3n) (hW4o.mem_nhds h04),
    (hW1o.inter hW3o).inter hW4o, fun ab1 ab2 y hy => hW2hol ab1 ab2 y ⟨(hW4s hy.1.2).1, hy.2⟩,
    fun x hx => ⟨(hW4s hx.2).2, hW1cov x hx.1.1, hW3mod x hx.1.2⟩⟩
private lemma h2b1m_ref_Q {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      (∃ a : κ, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a ∧ AtlasSame O.OY O.phiY (ref a, atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) (O.Q x ab1 ab2 z)) ∧
      (∀ a : κ, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a → AtlasSame O.OY O.phiY (ref a, atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) (O.Q x ab1 ab2 z) ∧ O'.tau x ab1 ab2 z a = O.tau x ab1 ab2 z (ref a)) :=
  hRef.2.2.2.2.1
private lemma h2b1m_ref_phiY {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) (a b : κ) (y : P9Pt) (hy : y ∈ O'.OY a b) :
    O'.phiY a b y = O.phiY (ref a) (ref b) y ∧ O'.cY a b y = O.cY (ref a) (ref b) y ∧ O'.u1Shift a b y = O.u1Shift (ref a) (ref b) y :=
  hRef.2.2.2.2.2.2.1 a b y hy
private lemma h2b1m_ref_mod {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) :
    ∀ᶠ x in 𝓝 (0 : MPt), (∀ a, O'.modDom x a ⊆ O.modDom x (ref a)) ∧
      (∀ a U W m d P v, OpModDomLiftsInto O' x a U W → f1ZIsAnalytic m U P → opModIsAnalytic d W v → opModEqOn W (O'.modAct x a P v) (O.modAct x (ref a) P v)) ∧
      (∀ a b W_src W_tgt d v, OpModOvPair O' x a b W_src W_tgt → opModIsAnalytic d W_src v → opModEqOn W_tgt (O'.tauMod x a b v) (O.tauMod x (ref a) (ref b) v)) ∧
      (∀ a q, O'.skyFrame x a q = O.skyFrame x (ref a) q) :=
  hRef.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h2b1m_near0 {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) : h4IsOpRefinementNear O O' ref 0 := by
  filter_upwards [h2b1m_ref_Q hRef, hRef.2.2.2.2.2.1, h2b1m_ref_mod hRef] with x h1 h2 h3
  exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩
private lemma h2b1m_same_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ) {p : ι × P9Pt} (hp : p.2 ∈ U p.1) : AtlasSame O φ p p :=
  ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩
private lemma h2b1m_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩
private lemma h2b1m_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt} (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1); exact ⟨h.1, by rw [← h.2, h1.2, h2.2]⟩
private lemma h2b1m_in_coord {ι : Type} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt} {p : ι × P9Pt} {i : ι}
    (h : AtlasInChart O p i) : AtlasSame O φ p (i, atlasCoord φ p i) := ⟨h, rfl⟩
private lemma h2b1m_cY_ne_zero {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) (y : P9Pt) (hy : y ∈ O.OY i j) : O.cY i j y ≠ 0 := by
  intro h0
  have h := (h2b1m_cal hO).1.2.1.1.2.2 i j i y hy ((h2b1m_at hO).2.2.2.2.1 i j hy)
  have h1 : O.cY i i y = 1 := (h2b1m_cal hO).1.2.1.1.2.1 i y (((h2b1m_at hO).2.1 i j).2 hy)
  dsimp only [opToCalibratedAffine] at h; rw [h0, mul_zero, h1] at h; exact one_ne_zero h.symm
private lemma h2b1m_jac_id (x : Point) : ActualNonlinearMetricPullback.jacobian id x = 1 := by
  ext a b; simp [ActualNonlinearMetricPullback.jacobian, Matrix.one_apply, Pi.single_apply]
private lemma h2b1m_aff_to_phys {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {h : CalibratedAffineHom ι κ} (hc : IsCalibratedAffineComparison C1 C2 h) :
    IsCalibratedAffinePhysicalArrow C1 C2 1 (fun _ => 1) id id h 1 := by
  have hL : (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian id (h.base 0) * 1) *
      FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap = ContinuousLinearMap.id ℂ MPt := by
    rw [h2b1m_jac_id, mul_one, one_mul, FullSpinGroup.vectorMatrix_one]; ext v; simp
  exact ⟨hc.1, by simp [hc.2.1], by simp, hL.symm ▸ hc.2.2.1, hc.2.2.2.1, by rw [hc.2.1]; exact hc.2.2.2.2.1, hc.2.2.2.2.2⟩
private lemma h2b1m_phys_to_aff {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {h : CalibratedAffineHom ι κ} (hb0 : h.base 0 = 0)
    (hp : IsCalibratedAffinePhysicalArrow C1 C2 1 (fun _ => 1) id id h 1) :
    IsCalibratedAffineComparison C1 C2 h := by
  have hL : (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian id (h.base 0) * 1) *
      FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap = ContinuousLinearMap.id ℂ MPt := by
    rw [h2b1m_jac_id, mul_one, one_mul, FullSpinGroup.vectorMatrix_one]; ext v; simp
  exact ⟨hp.1, hb0, hL ▸ hp.2.2.2.1, hp.2.2.2.2.1, by rw [← hb0]; exact hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩
private lemma h2b1m_germ_eq_of_base (h57aff : T_5_7_affine_recognition_v1) (h57cal : T_5_7_calibrated_affine_equivalence_v1)
    {Lam : ℂ} {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    (hC1 : IsCalibratedAffineObject Lam C1) (hC2 : IsCalibratedAffineObject Lam C2)
    {h1 h2 : CalibratedAffineHom ι κ} (hc1 : IsCalibratedAffineComparison C1 C2 h1)
    (hc2 : IsCalibratedAffineComparison C1 C2 h2) (hb : h1.base =ᶠ[𝓝 (0 : MPt)] h2.base) :
    CalibratedAffineComparisonGermEq C1 C2 h1 h2 := by
  obtain ⟨g1, _, _, _, _, _, _, _, _, hg1, _⟩ := h57cal.1.2.1 Lam ι C1 hC1
  obtain ⟨g2, _, _, _, _, _, _, _, _, hg2, _⟩ := h57cal.1.2.1 Lam κ C2 hC2
  exact (h57aff.2.2.1 Lam ι κ C1 C2 hC1 hC2 g1 g2 hg1 hg2).2.2 h1 h2 hc1 hc2 hb
private lemma h2b1m_finv_sky (h57aff : T_5_7_affine_recognition_v1)
    {Lam : ℂ} {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    (hC1 : IsCalibratedAffineObject Lam C1) (hC2 : IsCalibratedAffineObject Lam C2)
    {h : CalibratedAffineHom ι κ} (hh : IsCalibratedAffineComparison C1 C2 h) :
    ∀ a b z, ∃ a' b' z', AtlasMapsTo C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv (C2.Q 0 a b z) (C1.Q 0 a' b' z') := by
  obtain ⟨hInv, hhInv, _, _, _, hV, _, hf, _, _⟩ := h57aff.2.1.2.2 Lam ι κ C1 C2 hC1 hC2 h hh
  rcases hhInv.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨r1, r2, hr⟩
  intro a b z; refine ⟨(r1 a z.1).1, (r2 b z.2).1, ((r1 a z.1).2, (r2 b z.2).2), ?_⟩
  have h1 := (hr a b z).1; rwa [hV, hf, hhInv.2.1] at h1
private lemma h2b1m_p2c_c2p (y : P9Pt) {t : ℂ} (ht : t ≠ 0) : f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext k; fin_cases k <;> simp [f1PhaseToContact, f1ContactToPhase, ht]
private lemma h2b1m_c2p_p2c {q : F1PhasePt} (hq : q.2 0 ≠ 0) : f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  ext k <;> (fin_cases k <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])
private lemma h2b1m_p2c_scale (q : F1PhasePt) {s : ℂ} (hs : s ≠ 0) : f1PhaseToContact (q.1, s • q.2) = f1PhaseToContact q := by
  funext k; fin_cases k <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hs]
private lemma h2b1m_symp_scale (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ) (q : F1PhasePt) {s : ℂ} (hs : s ≠ 0) :
    f1ContactSymplect Φ c (q.1, s • q.2) = ((f1ContactSymplect Φ c q).1, s • (f1ContactSymplect Φ c q).2) := by
  ext k <;> (fin_cases k <;> simp [f1ContactSymplect, f1ContactToPhase, h2b1m_p2c_scale q hs] <;> ring)
private lemma h2b1m_opPh_scale {ι κ : Type} (O1 : IndependentOperatorTuple ι) (h : CalibratedAffineHom ι κ)
    (i : ι) (j : κ) (q : F1PhasePt) {s : ℂ} (hs : s ≠ 0) :
    opCompPhaseMap O1 h i j (q.1, s • q.2) = ((opCompPhaseMap O1 h i j q).1, s • (opCompPhaseMap O1 h i j q).2) := by
  ext k <;> (fin_cases k <;> simp [opCompPhaseMap, f1ContactToPhase, h2b1m_p2c_scale q hs] <;> ring)
private lemma h2b1m_symp_id {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i : ι) {q : F1PhasePt} (hq : q ∈ O.UOp i) :
    f1ContactSymplect (O.phiY i i) (O.cY i i) q = q := by
  have hc1 : O.cY i i (f1PhaseToContact q) = 1 := (h2b1m_cal hO).1.2.1.1.2.1 i _ ((hO.2.2.2.2.1 i).2 hq)
  unfold f1ContactSymplect
  rw [(h2b1m_at hO).2.2.1 i |>.2 _ ((hO.2.2.2.2.1 i).2 hq), hc1, inv_one, one_mul, h2b1m_c2p_p2c ((hO.2.2.2.2.1 i).1 hq)]
private lemma h2b1m_symp_comp {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j k : ι) {q : F1PhasePt} (hq : q ∈ O.O3Op i j k) :
    f1ContactSymplect (O.phiY j k) (O.cY j k) (f1ContactSymplect (O.phiY i j) (O.cY i j) q) =
      f1ContactSymplect (O.phiY i k) (O.cY i k) q := by
  have hyij := (hO.2.2.2.2.2.1 i j).1 ((hO.1.2.2.1 i j k).2.2.1 hq)
  have hq0 := (hO.2.2.2.2.1 i).1 ((hO.1.2.1 i j).2.2 ((hO.1.2.2.1 i j k).2.2.1 hq))
  have hcNz := h2b1m_cY_ne_zero hO i j _ hyij
  have hyjk : O.phiY i j (f1PhaseToContact q) ∈ O.OY j k := by
    have h := (hO.2.2.2.2.2.1 j k).1 (hO.2.2.2.2.2.2.1 i j k hq); unfold f1ContactSymplect at h
    rwa [h2b1m_p2c_c2p _ (mul_ne_zero (inv_ne_zero hcNz) hq0)] at h
  have hCoc := (h2b1m_cal hO).1.2.1.1.2.2 i j k _ hyij hyjk; dsimp only [opToCalibratedAffine] at hCoc
  unfold f1ContactSymplect; rw [h2b1m_p2c_c2p _ (mul_ne_zero (inv_ne_zero hcNz) hq0), ((h2b1m_at hO).2.2.2.2.2.2.1 i j k _ hyij hyjk).2]
  change f1ContactToPhase (O.phiY i k (f1PhaseToContact q))
    ((O.cY j k (O.phiY i j (f1PhaseToContact q)))⁻¹ * ((O.cY i j (f1PhaseToContact q))⁻¹ * q.2 0)) = _
  rw [← mul_assoc, ← mul_inv, hCoc]
private lemma h2b1m_cont_c2p : Continuous (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2) := by
  refine Continuous.prodMk (continuous_pi fun k => ?_) (continuous_pi fun k => ?_)
  · fin_cases k
    · change Continuous (fun p : P9Pt × ℂ => p.1 0); exact (continuous_apply 0).comp continuous_fst
    · change Continuous (fun p : P9Pt × ℂ => p.1 1); exact (continuous_apply 1).comp continuous_fst
    · change Continuous (fun p : P9Pt × ℂ => p.1 4); exact (continuous_apply 4).comp continuous_fst
  · fin_cases k
    · change Continuous (fun p : P9Pt × ℂ => p.2); exact continuous_snd
    · change Continuous (fun p : P9Pt × ℂ => p.2 * p.1 2); exact continuous_snd.mul ((continuous_apply 2).comp continuous_fst)
    · change Continuous (fun p : P9Pt × ℂ => p.2 * p.1 3); exact continuous_snd.mul ((continuous_apply 3).comp continuous_fst)
private lemma h2b1m_contOn_p2c {S : Set F1PhasePt} (hS : ∀ q ∈ S, q.2 0 ≠ 0) : ContinuousOn f1PhaseToContact S := by
  refine continuousOn_pi.mpr fun k => ?_; fin_cases k
  · exact ((continuous_apply 0).comp continuous_fst).continuousOn
  · exact ((continuous_apply 1).comp continuous_fst).continuousOn
  · exact (((continuous_apply 1).comp continuous_snd).continuousOn).div (((continuous_apply 0).comp continuous_snd).continuousOn) hS
  · exact (((continuous_apply 2).comp continuous_snd).continuousOn).div (((continuous_apply 0).comp continuous_snd).continuousOn) hS
  · exact ((continuous_apply 2).comp continuous_fst).continuousOn
private lemma h2b1m_symp_contOn {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) :
    ContinuousOn (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.OOp i j) := by
  have hP2c := h2b1m_contOn_p2c (fun q (hq : q ∈ O.OOp i j) => (hO.2.2.2.2.1 i).1 ((hO.1.2.1 i j).2.2 hq))
  have hMaps := (hO.2.2.2.2.2.1 i j).1
  exact h2b1m_cont_c2p.comp_continuousOn
    ((((h2b1m_at hO).2.2.2.1 i j).continuousOn.comp hP2c hMaps).prodMk
      (((((h2b1m_cal hO).1.2.1.1.1 i j).continuousOn.comp hP2c hMaps).inv₀
        (fun q hq => h2b1m_cY_ne_zero hO i j _ (hMaps hq))).mul ((continuous_apply 0).comp continuous_snd).continuousOn))
private lemma h2b1m_atlasMap_open_cont {ι κ : Type}
    {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt} {U' : κ → Set P9Pt} {O' : κ → κ → Set P9Pt} {φ' : κ → κ → P9Pt → P9Pt}
    (hA' : IsHoloAtlas 5 U' O' φ') {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hV : ∀ i, IsOpen (V i)) (hMap : IsAtlasMapOn O φ O' φ' V f) (i : ι) (j : κ) :
    IsOpen {w | w ∈ V i ∧ AtlasInChart O' (f (i, w)) j} ∧
    ContinuousOn (fun w => atlasCoord φ' (f (i, w)) j) {w | w ∈ V i ∧ AtlasInChart O' (f (i, w)) j} := by
  have hLoc : ∀ w, w ∈ V i ∧ AtlasInChart O' (f (i, w)) j →
      (∀ᶠ w' in 𝓝 w, w' ∈ V i ∧ AtlasInChart O' (f (i, w')) j) ∧ ContinuousAt (fun w' => atlasCoord φ' (f (i, w')) j) w := by
    intro w ⟨hwV, hwJ⟩; rcases hMap.2 (i, w) hwV with ⟨k, hkIn, hkDiff⟩
    have hSame := h2b1m_same_trans hA' (h2b1m_same_symm hA' (h2b1m_in_coord hkIn.self_of_nhds)) (h2b1m_in_coord hwJ)
    have hCk : ContinuousAt (fun y' => atlasCoord φ' (f (i, y')) k) w := hkDiff.continuousAt
    have hCphi : ContinuousAt (φ' k j) (atlasCoord φ' (f (i, w)) k) := (hA'.2.2.2.1 k j).continuousOn.continuousAt ((hA'.2.1 k j).1.mem_nhds hSame.1)
    have hEv : ∀ᶠ w' in 𝓝 w, w' ∈ V i ∧ AtlasInChart O' (f (i, w')) j ∧ atlasCoord φ' (f (i, w')) j = φ' k j (atlasCoord φ' (f (i, w')) k) := by
      filter_upwards [(hV i).mem_nhds hwV, hkIn, hCk.preimage_mem_nhds ((hA'.2.1 k j).1.mem_nhds hSame.1)] with w' h1 h2 h3
      have hT := hA'.2.2.2.2.2.2.1 (f (i, w')).1 k j (f (i, w')).2 h2 h3; exact ⟨h1, hT.1, hT.2.symm⟩
    exact ⟨hEv.mono fun _ h => ⟨h.1, h.2.1⟩,
      (ContinuousAt.comp (g := φ' k j) (f := fun y' => atlasCoord φ' (f (i, y')) k) hCphi hCk).congr (hEv.mono fun _ h => h.2.2.symm)⟩
  exact ⟨isOpen_iff_mem_nhds.mpr fun w hw => (hLoc w hw).1, fun w hw => (hLoc w hw).2.continuousWithinAt⟩
private def h2b1m_dgood {ι κ : Type} (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (i : ι) (j : κ) : Set F1PhasePt :=
  {q ∈ opCompDtgt O1 O2 h i j | atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i ∈ h.Vsrc i}
private lemma h2b1m_dgood_props {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    {h : CalibratedAffineHom ι κ} (hh : IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h)
    (i : ι) (j : κ) :
    IsOpen (h2b1m_dgood O1 O2 h i j) ∧ f1IsConic (h2b1m_dgood O1 O2 h i j) ∧
    ContinuousOn (opCompPhaseMap O1 h i j) (h2b1m_dgood O1 O2 h i j) := by
  have hA1 := h2b1m_at hO1; have hA2 := h2b1m_at hO2
  have hP2c := h2b1m_contOn_p2c (fun q (hq : q ∈ O2.UOp j) => (hO2.2.2.2.2.1 j).1 hq)
  have hInvOC := h2b1m_atlasMap_open_cont hA1 (fun k => (hh.2.2.2.2.1.1 k).1) hh.2.2.2.2.2.2.1 j i
  have hS1 := hP2c.isOpen_inter_preimage (hO2.1.1 j).1 hInvOC.1
  have hCoord1 := hInvOC.2.comp (hP2c.mono inter_subset_left) (fun _ hq => hq.2)
  let S0 := (O2.UOp j ∩ f1PhaseToContact ⁻¹' {w | w ∈ h.Vtgt j ∧ AtlasInChart O1.OY (h.fInv (j, w)) i}) ∩
    (fun q => atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i) ⁻¹' h.Vsrc i
  have hS0O := hCoord1.isOpen_inter_preimage hS1 (hh.2.2.2.1.1 i).1
  have hMapsU : MapsTo (fun q => atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i) S0
      {y | y ∈ h.Vsrc i ∧ AtlasInChart O2.OY (h.f (i, y)) j} := fun q hq => by
    have hM : AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv (j, f1PhaseToContact q)
        (i, atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i) :=
      ⟨(j, f1PhaseToContact q), h2b1m_same_refl hA2 ((hh.2.2.2.2.1.1 j).2 hq.1.2.1), hq.1.2.1, h2b1m_in_coord hq.1.2.2⟩
    rcases hh.2.2.2.2.2.2.2.2.1 _ _ hM with ⟨p0, hp0S, hp0V, hp0F⟩
    exact ⟨hq.2, (h2b1m_same_trans hA2 (hh.2.2.2.2.2.1.1 (i, atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i) p0 hq.2 hp0V hp0S) hp0F).1⟩
  have hCont0 : ContinuousOn (opCompPhaseMap O1 h i j) S0 :=
    h2b1m_cont_c2p.comp_continuousOn
      ((hCoord1.mono inter_subset_left).prodMk
        (((hh.2.2.2.2.2.2.2.2.2.1 i j).1.continuousOn.comp (hCoord1.mono inter_subset_left) hMapsU).mul
          ((continuous_apply 0).comp continuous_snd).continuousOn))
  have hEq : h2b1m_dgood O1 O2 h i j = S0 ∩ opCompPhaseMap O1 h i j ⁻¹' O1.UOp i := by
    ext q; simp [h2b1m_dgood, opCompDtgt, S0, and_assoc, and_left_comm, and_comm]
  refine ⟨by rw [hEq]; exact hCont0.isOpen_inter_preimage hS0O (hO1.1.1 i).1, fun q hq s hs => ?_,
    by rw [hEq]; exact hCont0.mono inter_subset_left⟩
  have hP := h2b1m_p2c_scale q hs; have hPh := h2b1m_opPh_scale O1 h i j q hs
  exact ⟨⟨(hO2.1.1 j).2 q hq.1.1 s hs, by rw [hP]; exact hq.1.2.1, by rw [hP]; exact hq.1.2.2.1,
    by rw [hPh]; exact (hO1.1.1 i).2 _ hq.1.2.2.2 s hs⟩, by rw [hP]; exact hq.2⟩
private lemma h2b1m_sheaf_restrict {Us Ut Us' Ut' : Set F1PhasePt} {k : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    (hS : f1IsSheafLocalOpMap Us Ut k Φ) (hUs : Us' ⊆ Us) (hUt : Ut' ⊆ Ut) : f1IsSheafLocalOpMap Us' Ut' k Φ :=
  fun Vs Vt hVsO hVsC hVsSub hVtO hVtC hVtSub hMap => hS Vs Vt hVsO hVsC (hVsSub.trans hUs) hVtO hVtC (hVtSub.trans hUt) hMap
private lemma h2b1m_sheaf_congr {Us Ut : Set F1PhasePt} {k : F1ZSym → F1ZSym} {Φ Φ' : F1PhasePt → F1PhasePt}
    (hS : f1IsSheafLocalOpMap Us Ut k Φ) (hEq : ∀ q ∈ Ut, Φ q = Φ' q) : f1IsSheafLocalOpMap Us Ut k Φ' :=
  fun Vs Vt hVsO hVsC hVsSub hVtO hVtC hVtSub hMap => by
    have hL := hS Vs Vt hVsO hVsC hVsSub hVtO hVtC hVtSub (fun q hq => by rw [hEq q (hVtSub hq)]; exact hMap hq)
    exact ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, fun m P hP => ⟨(hL.2.2.2.2.1 m P hP).1,
      fun q hq => by rw [(hL.2.2.2.2.1 m P hP).2 q hq]; dsimp only; rw [hEq q (hVtSub hq)]⟩, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2⟩
private lemma h2b1m_sym_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hO : IsOpen V) (hC : f1IsConic V) (hSub : V ⊆ U) : f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hSub hq), hO, hC,
   fun r => ⟨(hP.2.2.2.1 r).1.mono hSub, fun q hq s hs => (hP.2.2.2.1 r).2 q (hSub hq) s hs⟩,
   fun K hK hKsub => hP.2.2.2.2 K hK (hKsub.trans hSub)⟩
private lemma h2b1m_unit_mono {U V : Set F1PhasePt} {T : F1ZSym}
    (hT : g5IsNormalizedUnitary U T) (hO : IsOpen V) (hC : f1IsConic V) (hSub : V ⊆ U) : g5IsNormalizedUnitary V T :=
  ⟨h2b1m_sym_mono hT.1 hO hC hSub, ⟨fun d hd q hq => hT.2.1.1 d hd q (hSub hq), fun q hq => hT.2.1.2 q (hSub hq)⟩,
   fun d q hq => hT.2.2.1 d q (hSub hq), fun d q hq => hT.2.2.2 d q (hSub hq)⟩
private lemma h2b1m_one_unitary (hf1 : T_f_1_local_model_v1) {U : Set F1PhasePt} (hO : IsOpen U) (hC : f1IsConic U) :
    g5IsNormalizedUnitary U f1ZOne := by
  have hAn := hf1.2.2.2.2.2.2.2.2.2.2.1.2.1 U hO hC
  have hAdj1 : f1ZEqOn U (f1ZAdjoint 0 f1ZOne) f1ZOne := by
    have hT : f1ToDrop 0 f1ZOne = f1DropOne := by
      funext k y p; by_cases hk : k = 0 <;> simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hk]
    have hAnD : f1DropIsAnalytic 0 U f1DropOne := hT ▸ hAn.2
    have hD := (hf1.2.2.1 U 0 0 f1DropOne f1DropOne hAnD hAnD).2.1
    intro d q hq; by_cases hd : d ≤ 0
    · change f1OfDrop 0 (f1DropAdjoint (f1ToDrop 0 f1ZOne)) d q.1 q.2 = f1OfDrop 0 f1DropOne d q.1 q.2
      rw [hT]; simp only [f1OfDrop, hd, ↓reduceIte]; exact hD (0 - d).toNat q hq
    · simp [f1ZAdjoint, f1ZOne, f1OfDrop, hd]
  have hP11 := hf1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U 0 f1ZOne hAn; have hCg := hf1.2.2.2.2.2.2.2.2.2.2.2.1 U hO 0 0
  refine ⟨hAn, ⟨hAn.1, fun _ _ => by simp [f1ZOne, f1OfDrop, f1DropOne]⟩,
    fun d q hq => (hCg _ _ _ _ hAdj1 (fun _ _ _ => rfl) d q hq).trans (hP11 d q hq),
    fun d q hq => (hCg _ _ _ _ (fun _ _ _ => rfl) hAdj1 d q hq).trans (hP11 d q hq)⟩
private lemma h2b1m_g5Ad_congr (hf1 : T_f_1_local_model_v1) {U : Set F1PhasePt} (hO : IsOpen U)
    {T : F1ZSym} {m : ℤ} {P Q : F1ZSym} (hEq : f1ZEqOn U P Q) : f1ZEqOn U (g5Ad T m P) (g5Ad T m Q) :=
  hf1.2.2.2.2.2.2.2.2.2.2.2.1 U hO m 0 _ _ _ _
    (hf1.2.2.2.2.2.2.2.2.2.2.2.1 U hO 0 m _ _ _ _ (fun _ _ _ => rfl) hEq) (fun _ _ _ => rfl)
private lemma h2b1m_opPh_symp {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    {h : CalibratedAffineHom ι κ} (hh : IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O2) h)
    {i1 i2 : ι} {j1 j2 : κ} {q : F1PhasePt} (hqO : q ∈ O2.OOp j1 j2)
    (hy1V : f1PhaseToContact q ∈ h.Vtgt j1) (hy2V : O2.phiY j1 j2 (f1PhaseToContact q) ∈ h.Vtgt j2)
    (hIn1 : AtlasInChart O1.OY (h.fInv (j1, f1PhaseToContact q)) i1)
    (hIn2 : AtlasInChart O1.OY (h.fInv (j2, O2.phiY j1 j2 (f1PhaseToContact q))) i2)
    (hV1 : atlasCoord O1.phiY (h.fInv (j1, f1PhaseToContact q)) i1 ∈ h.Vsrc i1)
    (hV2 : atlasCoord O1.phiY (h.fInv (j2, O2.phiY j1 j2 (f1PhaseToContact q))) i2 ∈ h.Vsrc i2) :
    opCompPhaseMap O1 h i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) =
      f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2) (opCompPhaseMap O1 h i1 j1 q) := by
  have hA1 := h2b1m_at hO1; have hA2 := h2b1m_at hO2
  have hq0 := (hO2.2.2.2.2.1 j1).1 ((hO2.1.2.1 j1 j2).2.2 hqO)
  have hy12 := (hO2.2.2.2.2.2.1 j1 j2).1 hqO; have hc2Nz := h2b1m_cY_ne_zero hO2 j1 j2 _ hy12
  have hP2c := h2b1m_p2c_c2p (O2.phiY j1 j2 (f1PhaseToContact q)) (mul_ne_zero (inv_ne_zero hc2Nz) hq0)
  let y1 := atlasCoord O1.phiY (h.fInv (j1, f1PhaseToContact q)) i1
  let y2 := atlasCoord O1.phiY (h.fInv (j2, O2.phiY j1 j2 (f1PhaseToContact q))) i2
  have hSame1 : AtlasSame O1.OY O1.phiY (i1, y1) (i2, y2) :=
    h2b1m_same_trans hA1 (h2b1m_same_symm hA1 (h2b1m_in_coord hIn1))
      (h2b1m_same_trans hA1 (hh.2.2.2.2.2.2.1.1 (j1, f1PhaseToContact q) (j2, O2.phiY j1 j2 (f1PhaseToContact q)) hy1V hy2V ⟨hy12, rfl⟩) (h2b1m_in_coord hIn2))
  have hInF1 : AtlasInChart O2.OY (h.f (i1, y1)) j1 ∧ atlasCoord O2.phiY (h.f (i1, y1)) j1 = f1PhaseToContact q := by
    have hM : AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv (j1, f1PhaseToContact q) (i1, y1) :=
      ⟨(j1, f1PhaseToContact q), h2b1m_same_refl hA2 ((hh.2.2.2.2.1.1 j1).2 hy1V), hy1V, h2b1m_in_coord hIn1⟩
    rcases hh.2.2.2.2.2.2.2.2.1 _ _ hM with ⟨p0, hp0S, hp0V, hp0F⟩
    exact h2b1m_same_trans hA2 (hh.2.2.2.2.2.1.1 _ p0 hV1 hp0V hp0S) hp0F
  have hInF2 : AtlasInChart O2.OY (h.f (i2, y2)) j2 := by
    have hM : AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv (j2, O2.phiY j1 j2 (f1PhaseToContact q)) (i2, y2) :=
      ⟨(j2, O2.phiY j1 j2 (f1PhaseToContact q)), h2b1m_same_refl hA2 ((hh.2.2.2.2.1.1 j2).2 hy2V), hy2V, h2b1m_in_coord hIn2⟩
    rcases hh.2.2.2.2.2.2.2.2.1 _ _ hM with ⟨p0, hp0S, hp0V, hp0F⟩
    exact (h2b1m_same_trans hA2 (hh.2.2.2.2.2.1.1 _ p0 hV2 hp0V hp0S) hp0F).1
  have hCoc := (hh.2.2.2.2.2.2.2.2.2.2.2.1 i1 i2 j1 j2 y1 y2 hV1 hV2 hSame1 hInF1.1 hInF2).1
  dsimp only [opToCalibratedAffine] at hCoc; rw [hInF1.2] at hCoc
  have hu1Nz := (hh.2.2.2.2.2.2.2.2.2.2.1 i1 y1 j1 hV1 hInF1.1).1
  have hc1Nz := h2b1m_cY_ne_zero hO1 i1 i2 y1 hSame1.1
  have hScale : h.unit i2 j2 y2 * ((O2.cY j1 j2 (f1PhaseToContact q))⁻¹ * q.2 0) = (O1.cY i1 i2 y1)⁻¹ * (h.unit i1 j1 y1 * q.2 0) := by
    have h1 : h.unit i2 j2 y2 * (O2.cY j1 j2 (f1PhaseToContact q))⁻¹ = (O1.cY i1 i2 y1)⁻¹ * h.unit i1 j1 y1 := by
      field_simp [hc1Nz, hc2Nz]; linear_combination hCoc
    rw [← mul_assoc, h1, mul_assoc]
  unfold opCompPhaseMap f1ContactSymplect; dsimp only
  rw [hP2c, h2b1m_p2c_c2p _ (mul_ne_zero hu1Nz hq0), hSame1.2]
  change f1ContactToPhase y2 (h.unit i2 j2 y2 * ((O2.cY j1 j2 (f1PhaseToContact q))⁻¹ * q.2 0)) =
    f1ContactToPhase y2 ((O1.cY i1 i2 y1)⁻¹ * (h.unit i1 j1 y1 * q.2 0)); rw [hScale]

/-! ### Section 2: Main Theorem (`S_j_6e_h2c1b1a_c1m_op_v1_v1`) -/

theorem S_j_6e_h2c1b1a_c1m_op_v1_v1
    (hf1 : T_f_1_local_model_v1)
    (h57aff : T_5_7_affine_recognition_v1)
    (h57cal : T_5_7_calibrated_affine_equivalence_v1)
    (hAffComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hConjAff : T_h_4c2c_conjugate_aff_hom_v1)
    (hOpComp : T_h_4c2c_op_composition_and_mixed_conjugation_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hh2c1a : T_j_6e_h2c1a_mid_cover_and_restr_v1) :
    T_j_6e_h2c1b1a_c1m_op_v1 := by
  intro Λ ι₁ ι₂ ι₃ α₁ α₂ α₃ _ _ _ O₁ O₂ O₃ h₁ g₁ h₂ g₂ old₁ old₂ old₃ L₁ L₂
    hO₁ hO₂ hO₃ hh₁ hg₁ hh₂ hg₂ hL₁ hL₂
  rcases hh2c1a Λ O₁ O₂ O₃ h₁ g₁ h₂ g₂ old₁ old₂ old₃ L₁ L₂ hO₁ hO₂ hO₃ hh₁ hg₁ hh₂ hg₂ hL₁ hL₂ with
    ⟨mM, O₁_M, O₂_M, q1, q2, h_from1M, h_to2M, h_from2M, h_to_L1tgt, c₂_M, kSM, kMM, kTM, Cs_M, Cm_M, Ct_M, h2M0,
     hG1, hG2, hG3⟩
  let m1 : Fin mM → ι₂ := L₁.tgtRef ∘ q1
  let m2 : Fin mM → ι₂ := L₂.srcRef ∘ q2
  rcases hG1 with ⟨hO1M, hO2M, hR1M_L1, hR1M_O, hR2M_L2, hR2M_O, hFull1M_O, hU1M, hPh1M, hU2M, hPh2M, hO2M2, hO2M3, hModNV, hQ2M⟩
  rcases hG2 with ⟨hf1Mb, hf1Mv, hf1Mf, hf1Mc, ht2Mb, ht2Mv, ht2Mf, ht2Mc, ht2Ms, _, _, _, _, ht1tb, ht1tv, ht1tf, ht1tc, ht1ts⟩
  rcases hG3 with ⟨hAncS, hAncM, hAncT, h2Ms, h2Mb, h2Mk, h2MT, h2MF, h2MDtgt, _, hR2M⟩
  have hL1b := hL₁.2.2.2.2.2.2.2.2.2.2; have hL1c := hL1b.2.2.2.2.2.2.2.2.2
  have hL1d := hL1c.2.2.2.2.2.2.2.2.2; have hL1e := hL1d.2.2.2.2.2.2.2.2.2.2
  rcases hL1e.2.2.2.2 with ⟨h1To0, _, hR1To, _⟩
  have h1s : L₁.cTo.spin = 1 := hL1d.2.2.2.2.1
  have hA1 := h2b1m_at hO₁; have hA2 := h2b1m_at hO₂
  have hA1B := h2b1m_at hL₁.1; have hA2B := h2b1m_at hL₁.2.1
  have hA1M := h2b1m_at hO1M; have hA2M := h2b1m_at hO2M
  have hAff1To := h2b1m_phys_to_aff h1To0 (h1s ▸ hR1To.1)
  have hGerm1To : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine L₁.srcObj) (opToCalibratedAffine L₁.tgtObj)
      (L₁.cTo.affHom, L₁.cTo.spin)
      (h4CompAffHom (opToCalibratedAffine O₂) (h4CompAffHom (opToCalibratedAffine O₁) L₁.h_from_src h₁) h_to_L1tgt, L₁.cTo.spin) := by
    have hComp1 := hAffComp Λ _ _ _ _ (opToCalibratedAffine O₂) (opToCalibratedAffine L₁.tgtObj)
      (h4CompAffHom (opToCalibratedAffine O₁) L₁.h_from_src h₁) h_to_L1tgt
      (h2b1m_cal hL₁.1) (h2b1m_cal hO₂) (h2b1m_cal hL₁.2.1)
      (hAffComp Λ _ _ _ _ (opToCalibratedAffine O₁) (opToCalibratedAffine O₂) L₁.h_from_src h₁
        (h2b1m_cal hL₁.1) (h2b1m_cal hO₁) (h2b1m_cal hO₂) hL1b.2.2.2.1 hh₁) ht1tc
    have hbEq : L₁.cTo.affHom.base =ᶠ[𝓝 (0 : MPt)]
        (h4CompAffHom (opToCalibratedAffine O₂) (h4CompAffHom (opToCalibratedAffine O₁) L₁.h_from_src h₁) h_to_L1tgt).base := by
      filter_upwards [hL1e.1.1.1] with x hx; simpa [h4CompAffHom, hL1b.1, hL1c.2.2.2.2.1, ht1tb] using hx
    exact ⟨h2b1m_germ_eq_of_base h57aff h57cal (h2b1m_cal hL₁.1) (h2b1m_cal hL₁.2.1) hAff1To hComp1 hbEq, rfl⟩
  have hQ1M : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z u, AtlasInChart O₁_M.OY (O₁_M.Q x a b z) u →
      AtlasInChart L₁.srcObj.OY (L₁.srcObj.Q x a b z) u := by
    filter_upwards [h2b1m_ref_Q hR1M_L1] with x hx a b z u hu; exact (h2b1m_same_symm hA1B ((hx a b z).2 u hu).1).1
  -- Step 1: Conjugated calibrated-affine arrow h₁_M : O₁_M → O₂_M via hConjAff
  rcases hConjAff (O1 := O₁) (O2 := O₂) (O1_B := L₁.srcObj) (O2_B := L₁.tgtObj) (O1_C := O₁_M) (O2_C := O₂_M)
      (r1B := L₁.srcRef) (r2B := L₁.tgtRef) (r1C := L₁.srcRef) (r2C := m2) (p1B := id) (p2B := q1)
      (h_from1B := L₁.h_from_src) (h_to2B := h_to_L1tgt) (h_from1C := h_from1M) (h_to2C := h_to2M)
      (rho := 1) (E := fun _ => 1) (phi := id) (psi := id) (h2_O := h₁) (c2 := L₁.cTo)
      hO₁ hO₂ hL₁.1 hL₁.2.1 hO1M hO2M hL₁.2.2.1 hL₁.2.2.2.1 hR1M_O hR2M_O
      (h1To0.symm ▸ h2b1m_sky0 hO₂) (h1To0.symm ▸ h2b1m_sky0 hL₁.2.1) (h1To0.symm ▸ h2b1m_sky0 hO2M)
      (h1To0.symm ▸ h2b1m_near0 hL₁.2.2.2.1) (h1To0.symm ▸ h2b1m_near0 hR2M_O) (h1To0.symm ▸ h2b1m_clock0 hO₂)
      hL1b.1 hL1b.2.1 hL1b.2.2.1 hL1b.2.2.2.1 ht1tb ht1tv ht1tf ht1tc (h1To0.symm ▸ ht1ts)
      hf1Mb hf1Mv hf1Mf hf1Mc ht2Mb ht2Mv ht2Mf ht2Mc (h1To0.symm ▸ ht2Ms)
      (h1s.symm ▸ h2b1m_aff_to_phys hh₁) hR1To.1 hGerm1To
      (h1To0.symm ▸ h2b1m_finv_sky h57aff (h2b1m_cal hL₁.1) (h2b1m_cal hL₁.2.1) hAff1To)
      hU1M hU2M hQ1M (h1To0.symm ▸ hQ2M) (fun a b z j hj => (hR1To.2.2.2.1 a b z j hj).1) hPh1M hPh2M with
    ⟨h₁_M, h1Mb, h1MPhys, h1MSrcCov, h1MTgtCov, h1MF_eq, h1MFInv_eq, h1MPh, _⟩
  have h1M0 : h₁_M.base 0 = 0 := by rw [h1Mb, h1To0]
  have h1MAff := h2b1m_phys_to_aff h1M0 (h1s ▸ h1MPhys)
  let dM : Fin mM → Fin mM → F1ZSym := fun b1 b2 =>
    f1ZProd 0 0 (O₂.COp (m2 b1) (m1 b1) (m1 b2)) (f1ZAdjoint 0 (O₂.COp (m2 b1) (m2 b2) (m1 b2)))
  let c₁_M : OpPhysicalComparison (Fin L₁.m) (Fin mM) :=
    { affHom := h₁_M, spin := 1,
      kOp := fun a b => O₂.phiOp (m2 b) (m1 b) ∘ L₁.cTo.kOp a (q1 b),
      TOp := fun a1 a2 b1 b2 => f1ZProd 0 0 (O₂.phiOp (m2 b1) (m1 b1) (L₁.cTo.TOp a1 a2 (q1 b1) (q1 b2))) (dM b1 b2),
      FMod := fun a b => O₂.tauMod 0 (m2 b) (m1 b) ∘ L₁.cTo.FMod a (q1 b) }
  -- Step 2: Phase domains and Clauses (1)–(3) via Call A and Call B of hOpComp.1
  have hPhEq : ∀ a b, ∀ q ∈ opCompDtgt O₁_M O₂_M h₁_M a b,
      opCompPhaseMap L₁.srcObj L₁.cTo.affHom a (q1 b)
        (f1ContactSymplect (O₂.phiY (m2 b) (m1 b)) (O₂.cY (m2 b) (m1 b)) q) =
      opCompPhaseMap O₁_M h₁_M a b q := fun a b q hq => by
    have h1 := ((h1MPh a b).2 q hq).1; dsimp only [id, Function.comp, m1, m2] at h1 ⊢
    rw [h1, h2b1m_symp_id hO₁ (L₁.srcRef a) ((hR1M_O.1 a).2.2 hq.2.2.2)]
  have hDgood1M : ∀ a b, opCompDtgt O₁_M O₂_M h₁_M a b = h2b1m_dgood O₁_M O₂_M h₁_M a b := fun a b =>
    Set.Subset.antisymm (fun q hq => ⟨hq, (h1MFInv_eq a b _ hq.2.1 hq.2.2.1).2.2.2⟩) (fun _ hq => hq.1)
  have hDtgt1M_props : ∀ a b, IsOpen (opCompDtgt O₁_M O₂_M h₁_M a b) ∧ f1IsConic (opCompDtgt O₁_M O₂_M h₁_M a b) ∧
      ContinuousOn (opCompPhaseMap O₁_M h₁_M a b) (opCompDtgt O₁_M O₂_M h₁_M a b) := fun a b => by
    rw [hDgood1M a b]; exact h2b1m_dgood_props hO1M hO2M h1MAff a b
  let Um : Fin L₁.m → Fin mM → Set F1PhasePt := fun a b =>
    {q ∈ h2b1m_dgood L₁.srcObj L₁.tgtObj L₁.cTo.affHom a (q1 b) | opCompPhaseMap L₁.srcObj L₁.cTo.affHom a (q1 b) q ∈ O₁_M.UOp a}
  have hUm_props : ∀ a b, IsOpen (Um a b) ∧ f1IsConic (Um a b) ∧ ContinuousOn (opCompPhaseMap L₁.srcObj L₁.cTo.affHom a (q1 b)) (Um a b) := fun a b => by
    have hD := h2b1m_dgood_props hL₁.1 hL₁.2.1 hAff1To a (q1 b)
    exact ⟨hD.2.2.isOpen_inter_preimage hD.1 (hO1M.1.1 a).1,
      fun q hq s hs => ⟨hD.2.1 q hq.1 s hs, by rw [h2b1m_opPh_scale _ _ _ _ q hs]; exact (hO1M.1.1 a).2 _ hq.2 s hs⟩,
      hD.2.2.mono inter_subset_left⟩
  have hSympToUm : ∀ a b, MapsTo (f1ContactSymplect (O₂.phiY (m2 b) (m1 b)) (O₂.cY (m2 b) (m1 b)))
      (opCompDtgt O₁_M O₂_M h₁_M a b) (Um a b) := fun a b q hq => by
    have hq0 := (hO2M.2.2.2.2.1 b).1 hq.1
    have hcNz := h2b1m_cY_ne_zero hO₂ _ _ _ ((hU2M b).1 ((hO2M.2.2.2.2.1 b).2 hq.1))
    have hP2c := h2b1m_p2c_c2p (O₂.phiY (m2 b) (m1 b) (f1PhaseToContact q)) (mul_ne_zero (inv_ne_zero hcNz) hq0)
    have hF := h1MFInv_eq a b (f1PhaseToContact q) hq.2.1 hq.2.2.1; dsimp only [id] at hF
    have hMemU := (h1MAff.2.2.2.1.1 a).2 hF.2.2.2
    have hInvPhi : O₁.phiY (L₁.srcRef a) (L₁.srcRef a) (atlasCoord L₁.srcObj.phiY (L₁.cTo.affHom.fInv (q1 b, O₂.phiY (m2 b) (m1 b) (f1PhaseToContact q))) a) =
        atlasCoord L₁.srcObj.phiY (L₁.cTo.affHom.fInv (q1 b, O₂.phiY (m2 b) (m1 b) (f1PhaseToContact q))) a :=
      (hA1.2.2.1 (L₁.srcRef a)).2 _ ((hL₁.2.2.1.1 a).2.1 ((hA1B.2.1 a _).2 (hA1B.2.2.2.2.1 _ a hF.2.1)))
    have hEqY : atlasCoord L₁.srcObj.phiY (L₁.cTo.affHom.fInv (q1 b, O₂.phiY (m2 b) (m1 b) (f1PhaseToContact q))) a =
        atlasCoord O₁_M.phiY (h₁_M.fInv (b, f1PhaseToContact q)) a := by
      dsimp only [m1, m2, Function.comp] at hF hInvPhi ⊢; rw [← hInvPhi, ← hF.2.2.1]
    have hIdM : O₁.phiY (L₁.srcRef a) (L₁.srcRef a) (atlasCoord O₁_M.phiY (h₁_M.fInv (b, f1PhaseToContact q)) a) =
        atlasCoord O₁_M.phiY (h₁_M.fInv (b, f1PhaseToContact q)) a :=
      (hA1.2.2.1 (L₁.srcRef a)).2 _ ((hR1M_O.1 a).2.1 hMemU)
    exact ⟨⟨(h1MPh a b).1 hq, by rw [show f1PhaseToContact (f1ContactSymplect _ _ q) = _ from hP2c, hEqY, ← hIdM]; exact ((hU1M a).2 hMemU).2⟩,
      by rw [hPhEq a b q hq]; exact hq.2.2.2⟩
  have hDov1M_props : ∀ a1 a2 b1 b2, IsOpen (opCompDov O₁_M O₂_M h₁_M a1 a2 b1 b2) ∧
      f1IsConic (opCompDov O₁_M O₂_M h₁_M a1 a2 b1 b2) ∧
      opCompDov O₁_M O₂_M h₁_M a1 a2 b1 b2 ⊆ opCompDtgt O₁_M O₂_M h₁_M a1 b1 ∧
      MapsTo (f1ContactSymplect (O₂_M.phiY b1 b2) (O₂_M.cY b1 b2))
        (opCompDov O₁_M O₂_M h₁_M a1 a2 b1 b2) (opCompDtgt O₁_M O₂_M h₁_M a2 b2) := fun a1 a2 b1 b2 => by
    have hD1 := hDtgt1M_props a1 b1; have hD2 := hDtgt1M_props a2 b2; have hS12 := h2b1m_symp_contOn hO2M b1 b2
    have hEq : opCompDov O₁_M O₂_M h₁_M a1 a2 b1 b2 =
        (O₂_M.OOp b1 b2 ∩ opCompDtgt O₁_M O₂_M h₁_M a1 b1) ∩ (opCompPhaseMap O₁_M h₁_M a1 b1 ⁻¹' O₁_M.OOp a1 a2) ∩
        (f1ContactSymplect (O₂_M.phiY b1 b2) (O₂_M.cY b1 b2) ⁻¹' opCompDtgt O₁_M O₂_M h₁_M a2 b2) := by
      ext q; constructor
      · intro hq
        have hq0 := (hO2M.2.2.2.2.1 b1).1 ((hO2M.1.2.1 b1 b2).2.2 hq.1)
        have hcNz := h2b1m_cY_ne_zero hO2M b1 b2 _ ((hO2M.2.2.2.2.2.1 b1 b2).1 hq.1)
        have hP2c := h2b1m_p2c_c2p (O₂_M.phiY b1 b2 (f1PhaseToContact q)) (mul_ne_zero (inv_ne_zero hcNz) hq0)
        exact ⟨⟨⟨hq.1, (hO2M.1.2.1 b1 b2).2.2 hq.1, hq.2.1, hq.2.2.2.1, (hO1M.1.2.1 a1 a2).2.2 hq.2.2.2.2.2.1⟩,
          hq.2.2.2.2.2.1⟩, (hO2M.1.2.1 b2 b1).2.2 ((hO2M.2.2.2.2.2.1 b1 b2).2 hq.1),
          by unfold f1ContactSymplect; rw [hP2c]; exact hq.2.2.1,
          by unfold f1ContactSymplect; rw [hP2c]; exact hq.2.2.2.2.1,
          hq.2.2.2.2.2.2⟩
      · rintro ⟨⟨⟨hqO, hqD1⟩, hqO1⟩, hqD2⟩
        have hq0 := (hO2M.2.2.2.2.1 b1).1 ((hO2M.1.2.1 b1 b2).2.2 hqO)
        have hcNz := h2b1m_cY_ne_zero hO2M b1 b2 _ ((hO2M.2.2.2.2.2.1 b1 b2).1 hqO)
        have hP2c := h2b1m_p2c_c2p (O₂_M.phiY b1 b2 (f1PhaseToContact q)) (mul_ne_zero (inv_ne_zero hcNz) hq0)
        exact ⟨hqO, hqD1.2.1, by rw [← hP2c]; exact hqD2.2.1, hqD1.2.2.1, by rw [← hP2c]; exact hqD2.2.2.1, hqO1, hqD2.2.2.2⟩
    have hO_a := (hD1.2.2.mono inter_subset_right).isOpen_inter_preimage ((hO2M.1.2.1 b1 b2).1.inter hD1.1) (hO1M.1.2.1 a1 a2).1
    refine ⟨by rw [hEq]; exact (hS12.mono (inter_subset_left.trans inter_subset_left)).isOpen_inter_preimage hO_a hD2.1,
      fun q hq s hs => by
        rw [hEq] at hq ⊢
        exact ⟨⟨⟨(hO2M.1.2.1 b1 b2).2.1 q hq.1.1.1 s hs, hD1.2.1 q hq.1.1.2 s hs⟩,
          Set.mem_preimage.mpr (by rw [h2b1m_opPh_scale _ _ _ _ q hs]; exact (hO1M.1.2.1 a1 a2).2.1 _ hq.1.2 s hs)⟩,
          Set.mem_preimage.mpr (by rw [h2b1m_symp_scale _ _ q hs]; exact hD2.2.1 _ hq.2 s hs)⟩,
      fun q hq => by rw [hEq] at hq; exact hq.1.1.2, fun q hq => by rw [hEq] at hq; exact hq.2⟩
  let Dov_m : Fin L₁.m → Fin L₁.m → Fin mM → Fin mM → Set F1PhasePt := fun a1 a2 b1 b2 =>
    (L₁.tgtObj.OOp (q1 b1) (q1 b2) ∩ Um a1 b1) ∩ (opCompPhaseMap L₁.srcObj L₁.cTo.affHom a1 (q1 b1) ⁻¹' O₁_M.OOp a1 a2) ∩
    (f1ContactSymplect (L₁.tgtObj.phiY (q1 b1) (q1 b2)) (L₁.tgtObj.cY (q1 b1) (q1 b2)) ⁻¹' Um a2 b2)
  have hqM_ref : ∀ b1 b2 q, q ∈ O₂_M.OOp b1 b2 →
      f1ContactSymplect (L₁.tgtObj.phiY (q1 b1) (q1 b2)) (L₁.tgtObj.cY (q1 b1) (q1 b2))
        (f1ContactSymplect (O₂.phiY (m2 b1) (m1 b1)) (O₂.cY (m2 b1) (m1 b1)) q) =
      f1ContactSymplect (O₂.phiY (m2 b2) (m1 b2)) (O₂.cY (m2 b2) (m1 b2))
        (f1ContactSymplect (O₂_M.phiY b1 b2) (O₂_M.cY b1 b2) q) := fun b1 b2 q hq => by
    have hO2q := (hO2M2 b1 b2).2 hq; have hqM := (hO2M2 b1 b2).1 hq
    have h1 := h2b1m_ref_phiY hL₁.2.2.2.1 (q1 b1) (q1 b2) _ ((hL₁.2.1.2.2.2.2.2.1 (q1 b1) (q1 b2)).1 hqM)
    have h2 := h2b1m_ref_phiY hR2M_O b1 b2 _ ((hO2M.2.2.2.2.2.1 b1 b2).1 hq)
    have hE1 : f1ContactSymplect (L₁.tgtObj.phiY (q1 b1) (q1 b2)) (L₁.tgtObj.cY (q1 b1) (q1 b2))
        (f1ContactSymplect (O₂.phiY (m2 b1) (m1 b1)) (O₂.cY (m2 b1) (m1 b1)) q) =
        f1ContactSymplect (O₂.phiY (m1 b1) (m1 b2)) (O₂.cY (m1 b1) (m1 b2)) (f1ContactSymplect (O₂.phiY (m2 b1) (m1 b1)) (O₂.cY (m2 b1) (m1 b1)) q) := by
      dsimp only [f1ContactSymplect, m1, m2, Function.comp] at h1 ⊢; rw [h1.1, h1.2.1]
    have hE2 : f1ContactSymplect (O₂_M.phiY b1 b2) (O₂_M.cY b1 b2) q = f1ContactSymplect (O₂.phiY (m2 b1) (m2 b2)) (O₂.cY (m2 b1) (m2 b2)) q := by
      dsimp only [f1ContactSymplect, m2] at h2 ⊢; rw [h2.1, h2.2.1]
    rw [hE1, hE2, h2b1m_symp_comp hO₂ (m2 b1) (m1 b1) (m1 b2) hO2q.1, h2b1m_symp_comp hO₂ (m2 b1) (m2 b2) (m1 b2) hO2q.2]
  have hDovm_props : ∀ a1 a2 b1 b2, IsOpen (Dov_m a1 a2 b1 b2) ∧ f1IsConic (Dov_m a1 a2 b1 b2) ∧
      Dov_m a1 a2 b1 b2 ⊆ Um a1 b1 ∧ Dov_m a1 a2 b1 b2 ⊆ opCompDov L₁.srcObj L₁.tgtObj L₁.cTo.affHom a1 a2 (q1 b1) (q1 b2) ∧
      MapsTo (f1ContactSymplect (O₂.phiY (m2 b1) (m1 b1)) (O₂.cY (m2 b1) (m1 b1)))
        (opCompDov O₁_M O₂_M h₁_M a1 a2 b1 b2) (Dov_m a1 a2 b1 b2) := fun a1 a2 b1 b2 => by
    have hU1 := hUm_props a1 b1; have hU2 := hUm_props a2 b2; have hS := h2b1m_symp_contOn hL₁.2.1 (q1 b1) (q1 b2)
    have hO_a := (hU1.2.2.mono inter_subset_right).isOpen_inter_preimage ((hL₁.2.1.1.2.1 (q1 b1) (q1 b2)).1.inter hU1.1) (hO1M.1.2.1 a1 a2).1
    have hSubDov : Dov_m a1 a2 b1 b2 ⊆ opCompDov L₁.srcObj L₁.tgtObj L₁.cTo.affHom a1 a2 (q1 b1) (q1 b2) := by
      intro q ⟨⟨⟨hqO, hqU1⟩, hqO1⟩, hqU2⟩
      have hq0 := (hL₁.2.1.2.2.2.2.1 (q1 b1)).1 ((hL₁.2.1.1.2.1 (q1 b1) (q1 b2)).2.2 hqO)
      have hcNz := h2b1m_cY_ne_zero hL₁.2.1 (q1 b1) (q1 b2) _ ((hL₁.2.1.2.2.2.2.2.1 (q1 b1) (q1 b2)).1 hqO)
      have hP2c := h2b1m_p2c_c2p (L₁.tgtObj.phiY (q1 b1) (q1 b2) (f1PhaseToContact q)) (mul_ne_zero (inv_ne_zero hcNz) hq0)
      exact ⟨hqO, hqU1.1.1.2.1, by rw [← hP2c]; exact hqU2.1.1.2.1, hqU1.1.1.2.2.1, by rw [← hP2c]; exact hqU2.1.1.2.2.1,
        (hR1M_L1.2.1 a1 a2).2 hqO1, hqU2.1.1.2.2.2⟩
    refine ⟨(hS.mono (inter_subset_left.trans inter_subset_left)).isOpen_inter_preimage hO_a hU2.1,
      fun q hq s hs => ⟨⟨⟨(hL₁.2.1.1.2.1 (q1 b1) (q1 b2)).2.1 q hq.1.1.1 s hs, hU1.2.1 q hq.1.1.2 s hs⟩,
        Set.mem_preimage.mpr (by rw [h2b1m_opPh_scale _ _ _ _ q hs]; exact (hO1M.1.2.1 a1 a2).2.1 _ hq.1.2 s hs)⟩,
       Set.mem_preimage.mpr (by rw [h2b1m_symp_scale _ _ q hs]; exact hU2.2.1 _ hq.2 s hs)⟩,
      fun _ hq => hq.1.1.2, hSubDov, fun q hq =>
      ⟨⟨⟨(hO2M2 b1 b2).1 hq.1, hSympToUm a1 b1 ((hDov1M_props a1 a2 b1 b2).2.2.1 hq)⟩,
        Set.mem_preimage.mpr (by rw [hPhEq a1 b1 q ((hDov1M_props a1 a2 b1 b2).2.2.1 hq)]; exact hq.2.2.2.2.2.1)⟩,
       Set.mem_preimage.mpr (by rw [hqM_ref b1 b2 q hq.1]; exact hSympToUm a2 b2 ((hDov1M_props a1 a2 b1 b2).2.2.2 hq))⟩⟩
  have hSympM12_eq : ∀ a1 a2 b1 b2, ∀ q ∈ Dov_m a1 a2 b1 b2,
      f1ContactSymplect (O₂.phiY (m1 b1) (m1 b2)) (O₂.cY (m1 b1) (m1 b2)) q =
      f1ContactSymplect (L₁.tgtObj.phiY (q1 b1) (q1 b2)) (L₁.tgtObj.cY (q1 b1) (q1 b2)) q := fun a1 a2 b1 b2 q hq => by
    have h := h2b1m_ref_phiY hL₁.2.2.2.1 (q1 b1) (q1 b2) _ ((hL₁.2.1.2.2.2.2.2.1 (q1 b1) (q1 b2)).1 hq.1.1.1)
    unfold f1ContactSymplect; dsimp only [m1, Function.comp]; rw [h.1, h.2.1]
  have hInterA : ∀ a1 a2 b1 b2 Vs Vm, IsOpen Vs → f1IsConic Vs → Vs ⊆ O₁_M.UOp a2 →
      IsOpen Vm → f1IsConic Vm → Vm ⊆ Dov_m a1 a2 b1 b2 →
      MapsTo (fun q => opCompPhaseMap L₁.srcObj L₁.cTo.affHom a2 (q1 b2) (f1ContactSymplect (O₂.phiY (m1 b1) (m1 b2)) (O₂.cY (m1 b1) (m1 b2)) q)) Vm Vs →
      ∀ m P, f1ZIsAnalytic m Vs P → f1ZEqOn Vm (L₁.cTo.kOp a1 (q1 b1) (O₁_M.phiOp a1 a2 P))
        (g5Ad (L₁.cTo.TOp a1 a2 (q1 b1) (q1 b2)) m (O₂.phiOp (m1 b1) (m1 b2) (L₁.cTo.kOp a2 (q1 b2) P))) := by
    intro a1 a2 b1 b2 Vs Vm hVsO hVsC hVsSub hVmO hVmC hVmSub hMap m P hP
    have hDvM := hDovm_props a1 a2 b1 b2; have hU2 := hUm_props a2 b2
    have hM1 : MapsTo (fun q => opCompPhaseMap L₁.srcObj L₁.cTo.affHom a2 (q1 b2) (f1ContactSymplect (L₁.tgtObj.phiY (q1 b1) (q1 b2)) (L₁.tgtObj.cY (q1 b1) (q1 b2)) q)) Vm Vs :=
      fun q hq => by dsimp only; rw [← hSympM12_eq a1 a2 b1 b2 q (hVmSub hq)]; exact hMap hq
    have hEq1 := (hR1To.2.2.2.2.2.1 a1 a2 (q1 b1) (q1 b2)).2.2.2.2 Vs Vm hVsO hVsC (hVsSub.trans (hR1M_L1.1 a2).2.2) hVmO hVmC (hVmSub.trans hDvM.2.2.2.1) hM1 m P hP
    let Vt1 := O₁_M.OOp a1 a2 ∩ (f1ContactSymplect (O₁_M.phiY a1 a2) (O₁_M.cY a1 a2) ⁻¹' Vs)
    have hVt1O := (h2b1m_symp_contOn hO1M a1 a2).isOpen_inter_preimage (hO1M.1.2.1 a1 a2).1 hVsO
    have hVt1C : f1IsConic Vt1 := fun q hq s hs => ⟨(hO1M.1.2.1 a1 a2).2.1 q hq.1 s hs, by show f1ContactSymplect _ _ (q.1, s • q.2) ∈ Vs; rw [h2b1m_symp_scale _ _ q hs]; exact hVsC _ hq.2 s hs⟩
    have hPhiS_eq := hR1M_L1.2.2.2.2.2.2.2.2.2.1 a1 a2 Vs Vt1 m P hVsO hVsC hVsSub hVt1O hVt1C inter_subset_left (fun _ hq => hq.2) hP
    have hMapVt1 : MapsTo (opCompPhaseMap L₁.srcObj L₁.cTo.affHom a1 (q1 b1)) Vm Vt1 := fun q hq => by
      have hqm := hVmSub hq; have hD := hDvM.2.2.2.1 hqm
      have hS1 := h2b1m_ref_phiY hR1M_L1 a1 a2 _ ((hO1M.2.2.2.2.2.1 a1 a2).1 hqm.1.2)
      have hSympEq : f1ContactSymplect (O₁_M.phiY a1 a2) (O₁_M.cY a1 a2) (opCompPhaseMap L₁.srcObj L₁.cTo.affHom a1 (q1 b1) q) =
          f1ContactSymplect (L₁.srcObj.phiY a1 a2) (L₁.srcObj.cY a1 a2) (opCompPhaseMap L₁.srcObj L₁.cTo.affHom a1 (q1 b1) q) := by
        unfold f1ContactSymplect; dsimp only [id] at hS1; rw [hS1.1, hS1.2.1]
      have hV2 : atlasCoord L₁.srcObj.phiY (L₁.cTo.affHom.fInv (q1 b2, L₁.tgtObj.phiY (q1 b1) (q1 b2) (f1PhaseToContact q))) a2 ∈ L₁.cTo.affHom.Vsrc a2 := by
        have hq0 := (hL₁.2.1.2.2.2.2.1 (q1 b1)).1 ((hL₁.2.1.1.2.1 (q1 b1) (q1 b2)).2.2 hqm.1.1.1)
        have hcNz := h2b1m_cY_ne_zero hL₁.2.1 (q1 b1) (q1 b2) _ ((hL₁.2.1.2.2.2.2.2.1 (q1 b1) (q1 b2)).1 hqm.1.1.1)
        simpa [f1ContactSymplect, h2b1m_p2c_c2p (L₁.tgtObj.phiY (q1 b1) (q1 b2) (f1PhaseToContact q)) (mul_ne_zero (inv_ne_zero hcNz) hq0)] using hqm.2.1.2
      exact ⟨hqm.1.2, by
        show f1ContactSymplect (O₁_M.phiY a1 a2) (O₁_M.cY a1 a2) (opCompPhaseMap L₁.srcObj L₁.cTo.affHom a1 (q1 b1) q) ∈ Vs
        rw [hSympEq, ← h2b1m_opPh_symp hL₁.1 hL₁.2.1 hAff1To hD.1 hD.2.1 hD.2.2.1 hD.2.2.2.1 hD.2.2.2.2.1 hqm.1.1.2.1.2 hV2]; exact hM1 hq⟩
    have hEqS := (hR1To.2.2.2.2.1 a1 (q1 b1) Vt1 Vm hVt1O hVt1C (inter_subset_left.trans ((hO1M.1.2.1 a1 a2).2.2.trans (hR1M_L1.1 a1).2.2))
      hVmO hVmC ((hVmSub.trans hDvM.2.2.1).trans (fun _ hq => hq.1.1)) hMapVt1).1 _ _ hPhiS_eq
    let Vm2 := Um a2 b2 ∩ (opCompPhaseMap L₁.srcObj L₁.cTo.affHom a2 (q1 b2) ⁻¹' Vs)
    have hVm2O := hU2.2.2.isOpen_inter_preimage hU2.1 hVsO
    have hVm2C : f1IsConic Vm2 := fun q hq s hs => ⟨hU2.2.1 q hq.1 s hs, by show opCompPhaseMap _ _ _ _ (q.1, s • q.2) ∈ Vs; rw [h2b1m_opPh_scale _ _ _ _ q hs]; exact hVsC _ hq.2 s hs⟩
    have hK2An := ((hR1To.2.2.2.2.1 a2 (q1 b2) Vs Vm2 hVsO hVsC (hVsSub.trans (hR1M_L1.1 a2).2.2) hVm2O hVm2C
      (inter_subset_left.trans (fun _ hq => hq.1.1)) (fun _ hq => hq.2)).2.2.2.2.1 m P hP).1
    have hPhiM_eq := hL₁.2.2.2.1.2.2.2.2.2.2.2.2.2.1 (q1 b1) (q1 b2) Vm2 Vm m (L₁.cTo.kOp a2 (q1 b2) P)
      hVm2O hVm2C (inter_subset_left.trans (fun _ hq => hq.1.1.1)) hVmO hVmC (fun q hq => (hVmSub hq).1.1.1) (fun q hq => ⟨(hVmSub hq).2, hM1 hq⟩) hK2An
    exact fun d q hq => (hEqS d q hq).trans ((hEq1 d q hq).trans (h2b1m_g5Ad_congr hf1 hVmO hPhiM_eq d q hq))
  have hInterB : ∀ a1 a2 b1 b2 Vm Vt, IsOpen Vm → f1IsConic Vm → Vm ⊆ Um a2 b2 →
      IsOpen Vt → f1IsConic Vt → Vt ⊆ opCompDov O₁_M O₂_M h₁_M a1 a2 b1 b2 →
      MapsTo (fun q => f1ContactSymplect (O₂.phiY (m2 b2) (m1 b2)) (O₂.cY (m2 b2) (m1 b2)) (f1ContactSymplect (O₂_M.phiY b1 b2) (O₂_M.cY b1 b2) q)) Vt Vm →
      ∀ m P, f1ZIsAnalytic m Vm P → f1ZEqOn Vt (O₂.phiOp (m2 b1) (m1 b1) (O₂.phiOp (m1 b1) (m1 b2) P))
        (g5Ad (dM b1 b2) m (O₂_M.phiOp b1 b2 (O₂.phiOp (m2 b2) (m1 b2) P))) := by
    intro a1 a2 b1 b2 Vm Vt hVmO hVmC hVmSub hVtO hVtC hVtSub hMap m P hP
    have h1Cov := hCoverAnc.1 hO₂ (m2 b1) (m2 b2) (m2 b2) (m1 b1) (m1 b2) (m1 b2)
    have hSympEq : ∀ q ∈ Vt, f1ContactSymplect (O₂_M.phiY b1 b2) (O₂_M.cY b1 b2) q = f1ContactSymplect (O₂.phiY (m2 b1) (m2 b2)) (O₂.cY (m2 b1) (m2 b2)) q := fun q hq => by
      have h := h2b1m_ref_phiY hR2M_O b1 b2 _ ((hO2M.2.2.2.2.2.1 b1 b2).1 (hVtSub hq).1); unfold f1ContactSymplect; rw [h.1, h.2.1]
    have hEq2 := h1Cov.2.1 Vm Vt hVmO hVmC (hVmSub.trans (fun _ hq => (hL₁.2.2.2.1.1 (q1 b2)).2.2 hq.1.1.1))
      hVtO hVtC (hVtSub.trans (fun q hq => (hO2M2 b1 b2).2 hq.1)) (fun q hq => by dsimp only; rw [← hSympEq q hq]; exact hMap hq) m P hP
    let Vt2 := opCompDtgt O₁_M O₂_M h₁_M a2 b2 ∩ (f1ContactSymplect (O₂.phiY (m2 b2) (m1 b2)) (O₂.cY (m2 b2) (m1 b2)) ⁻¹' Vm)
    have hDt2 := hDtgt1M_props a2 b2
    have hVt2O := ((h2b1m_symp_contOn hO₂ (m2 b2) (m1 b2)).mono (fun q hq => (hPh2M b2).1 hq.1)).isOpen_inter_preimage hDt2.1 hVmO
    have hVt2C : f1IsConic Vt2 := fun q hq s hs => ⟨hDt2.2.1 q hq.1 s hs, by show f1ContactSymplect _ _ (q.1, s • q.2) ∈ Vm; rw [h2b1m_symp_scale _ _ q hs]; exact hVmC _ hq.2 s hs⟩
    have hP2An := ((hO₂.2.1 (m2 b2) (m1 b2) Vm Vt2 hVmO hVmC (hVmSub.trans (fun _ hq => (hL₁.2.2.2.1.1 (q1 b2)).2.2 hq.1.1.1))
      hVt2O hVt2C (inter_subset_left.trans (fun q hq => (hPh2M b2).1 hq.1)) (fun _ hq => hq.2)).2.2.2.2.1 m P hP).1
    have hPhiT := hR2M_O.2.2.2.2.2.2.2.2.2.1 b1 b2 Vt2 Vt m (O₂.phiOp (m2 b2) (m1 b2) P) hVt2O hVt2C
      (inter_subset_left.trans (fun _ hq => hq.1)) hVtO hVtC (fun q hq => (hVtSub hq).1) (fun q hq => ⟨(hDov1M_props a1 a2 b1 b2).2.2.2 (hVtSub hq), hMap hq⟩) hP2An
    exact fun d q hq => (hEq2 d q hq).trans (h2b1m_g5Ad_congr hf1 hVtO (fun d' q' hq' => (hPhiT d' q' hq').symm) d q hq)
  have hC12 : ∀ a1 a2 b1 b2,
      f1IsSheafLocalOpMap (O₁_M.UOp a1) (opCompDtgt O₁_M O₂_M h₁_M a1 b1) (c₁_M.kOp a1 b1) (opCompPhaseMap O₁_M h₁_M a1 b1) ∧
      g5IsNormalizedUnitary (opCompDov O₁_M O₂_M h₁_M a1 a2 b1 b2) (c₁_M.TOp a1 a2 b1 b2) ∧
      (∀ (Vs Vt : Set F1PhasePt), IsOpen Vs → f1IsConic Vs → Vs ⊆ O₁_M.UOp a2 →
        IsOpen Vt → f1IsConic Vt → Vt ⊆ opCompDov O₁_M O₂_M h₁_M a1 a2 b1 b2 →
        MapsTo (fun q => opCompPhaseMap O₁_M h₁_M a2 b2 (f1ContactSymplect (O₂_M.phiY b1 b2) (O₂_M.cY b1 b2) q)) Vt Vs →
        ∀ m P, f1ZIsAnalytic m Vs P →
          f1ZEqOn Vt (c₁_M.kOp a1 b1 (O₁_M.phiOp a1 a2 P)) (g5Ad (c₁_M.TOp a1 a2 b1 b2) m (O₂_M.phiOp b1 b2 (c₁_M.kOp a2 b2 P)))) := by
    intro a1 a2 b1 b2
    have hU1 := hUm_props a1 b1; have hU2 := hUm_props a2 b2
    have hDt1 := hDtgt1M_props a1 b1; have hDt2 := hDtgt1M_props a2 b2
    have hDvT := hDov1M_props a1 a2 b1 b2; have hDvM := hDovm_props a1 a2 b1 b2
    have h1Cov := hCoverAnc.1 hO₂ (m2 b1) (m2 b2) (m2 b2) (m1 b1) (m1 b2) (m1 b2)
    have hEmptyC : f1IsConic (∅ : Set F1PhasePt) := fun _ h => h.elim
    have hOneEm := h2b1m_one_unitary hf1 isOpen_empty hEmptyC
    have hOpA := hOpComp.1 (O₁_M.UOp a1) (O₁_M.UOp a2) (Um a1 b1) (Um a2 b2) (opCompDtgt O₁_M O₂_M h₁_M a1 b1) (opCompDtgt O₁_M O₂_M h₁_M a2 b2)
      (O₁_M.OOp a1 a2) (Dov_m a1 a2 b1 b2) (opCompDov O₁_M O₂_M h₁_M a1 a2 b1 b2) ∅ ∅ ∅
      (opCompPhaseMap L₁.srcObj L₁.cTo.affHom a1 (q1 b1)) (opCompPhaseMap L₁.srcObj L₁.cTo.affHom a2 (q1 b2))
      (f1ContactSymplect (O₂.phiY (m2 b1) (m1 b1)) (O₂.cY (m2 b1) (m1 b1))) (f1ContactSymplect (O₂.phiY (m2 b2) (m1 b2)) (O₂.cY (m2 b2) (m1 b2)))
      (f1ContactSymplect (O₁_M.phiY a1 a2) (O₁_M.cY a1 a2)) (f1ContactSymplect (O₂.phiY (m1 b1) (m1 b2)) (O₂.cY (m1 b1) (m1 b2))) (f1ContactSymplect (O₂_M.phiY b1 b2) (O₂_M.cY b1 b2))
      (L₁.cTo.kOp a1 (q1 b1)) (L₁.cTo.kOp a2 (q1 b2)) (O₂.phiOp (m2 b1) (m1 b1)) (O₂.phiOp (m2 b2) (m1 b2)) (O₁_M.phiOp a1 a2) (O₂.phiOp (m1 b1) (m1 b2)) (O₂_M.phiOp b1 b2)
      (L₁.cTo.TOp a1 a2 (q1 b1) (q1 b2)) f1ZOne f1ZOne (dM b1 b2) f1ZOne f1ZOne f1ZOne f1ZOne f1ZOne
      (hO1M.1.1 a1).1 (hO1M.1.1 a1).2 (hO1M.1.1 a2).1 (hO1M.1.1 a2).2 hU1.1 hU1.2.1 hU2.1 hU2.2.1 hDt1.1 hDt1.2.1 hDt2.1 hDt2.2.1
      (hO1M.1.2.1 a1 a2).1 (hO1M.1.2.1 a1 a2).2.1 (hO1M.1.2.1 a1 a2).2.2 hDvM.1 hDvM.2.1 hDvM.2.2.1 hDvT.1 hDvT.2.1 hDvT.2.2.1
      isOpen_empty hEmptyC (empty_subset _) isOpen_empty hEmptyC (empty_subset _) isOpen_empty hEmptyC (empty_subset _)
      (fun _ hq => hq.2) (fun _ hq => hq.2) (hSympToUm a1 b1) (hSympToUm a2 b2)
      (fun q hq => (hO1M.1.2.1 a2 a1).2.2 ((hO1M.2.2.2.2.2.1 a1 a2).2 hq)) (fun q hq => by rw [hSympM12_eq a1 a2 b1 b2 q hq]; exact hq.2) hDvT.2.2.2
      (fun _ hq => hq.1.2) hDvM.2.2.2.2 (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim)
      hU1.2.2 (fun q _ s hs => h2b1m_opPh_scale _ _ _ _ q hs) hU2.2.2 (fun q _ s hs => h2b1m_opPh_scale _ _ _ _ q hs)
      ((h2b1m_symp_contOn hO₂ (m2 b2) (m1 b2)).mono (fun q hq => (hPh2M b2).1 hq.1)) (fun q _ s hs => h2b1m_symp_scale _ _ q hs)
      ((h2b1m_symp_contOn hO₂ (m1 b1) (m1 b2)).mono (fun q hq => (hL₁.2.2.2.1.2.1 (q1 b1) (q1 b2)).2 hq.1.1.1)) (fun q _ s hs => h2b1m_symp_scale _ _ q hs)
      (h2b1m_sheaf_restrict (hR1To.2.2.2.2.1 a1 (q1 b1)) (hR1M_L1.1 a1).2.2 (fun _ hq => hq.1.1))
      (h2b1m_sheaf_restrict (hR1To.2.2.2.2.1 a2 (q1 b2)) (hR1M_L1.1 a2).2.2 (fun _ hq => hq.1.1))
      (h2b1m_sheaf_restrict (hO₂.2.1 (m2 b1) (m1 b1)) (fun _ hq => (hL₁.2.2.2.1.1 (q1 b1)).2.2 hq.1.1.1) (fun q hq => (hPh2M b1).1 hq.1))
      (h2b1m_sheaf_restrict (hO₂.2.1 (m2 b2) (m1 b2)) (fun _ hq => (hL₁.2.2.2.1.1 (q1 b2)).2.2 hq.1.1.1) (fun q hq => (hPh2M b2).1 hq.1))
      (hO1M.2.1 a1 a2) (h2b1m_sheaf_restrict (hO₂.2.1 (m1 b1) (m1 b2)) (fun _ hq => (hL₁.2.2.2.1.1 (q1 b2)).2.2 hq.1.1.1) (fun q hq => (hL₁.2.2.2.1.2.1 (q1 b1) (q1 b2)).2 hq.1.1.1))
      (h2b1m_sheaf_restrict (hO2M.2.1 b1 b2) (fun _ hq => hq.1) (fun _ hq => hq.1))
      (h2b1m_unit_mono (let h := hR1To.2.2.2.2.2.1 a1 a2 (q1 b1) (q1 b2); ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) hDvM.1 hDvM.2.1 hDvM.2.2.2.1)
      (h2b1m_one_unitary hf1 hU2.1 hU2.2.1) hOneEm (h2b1m_unit_mono h1Cov.1 hDvT.1 hDvT.2.1 (fun q hq => (hO2M2 b1 b2).2 hq.1))
      (h2b1m_one_unitary hf1 hDt2.1 hDt2.2.1) hOneEm hOneEm.1 hOneEm.1 hOneEm.1 (hInterA a1 a2 b1 b2) (hInterB a1 a2 b1 b2) (fun _ _ h => h.elim) (fun _ _ h => h.elim)
    refine ⟨h2b1m_sheaf_congr hOpA.1 (hPhEq a1 b1), hOpA.2.1, fun Vs Vt hVsO hVsC hVsSub hVtO hVtC hVtSub hMap m P hP =>
      hOpA.2.2.1 Vs Vt hVsO hVsC hVsSub hVtO hVtC hVtSub
        (fun q hq => by dsimp only; rw [hPhEq a2 b2 _ (hDvT.2.2.2 (hVtSub hq))]; exact hMap hq)
        (fun q hq => hSympToUm a2 b2 (hDvT.2.2.2 (hVtSub hq)))
        (fun q hq => by
          have hO2q := (hO2M2 b1 b2).2 (hVtSub hq).1
          have h2 := h2b1m_ref_phiY hR2M_O b1 b2 _ ((hO2M.2.2.2.2.2.1 b1 b2).1 (hVtSub hq).1)
          have hE : f1ContactSymplect (O₂_M.phiY b1 b2) (O₂_M.cY b1 b2) q = f1ContactSymplect (O₂.phiY (m2 b1) (m2 b2)) (O₂.cY (m2 b1) (m2 b2)) q := by unfold f1ContactSymplect; rw [h2.1, h2.2.1]
          rw [hE, h2b1m_symp_comp hO₂ (m2 b1) (m2 b2) (m1 b2) hO2q.2, h2b1m_symp_comp hO₂ (m2 b1) (m1 b1) (m1 b2) hO2q.1]) m P hP⟩
  -- Clause (3) via Call B of hOpComp.1
  have hC3 : ∀ a1 a2 a3 b1 b2 b3, g5SatisfiesBothAssocDescent (opCompD3 O₁_M O₂_M h₁_M a1 a2 a3 b1 b2 b3)
      (c₁_M.kOp a1 b1) (O₂_M.phiOp b1 b2) (c₁_M.TOp a1 a2 b1 b2) (c₁_M.TOp a2 a3 b2 b3) (c₁_M.TOp a1 a3 b1 b3)
      (O₂_M.COp b1 b2 b3) (O₁_M.COp a1 a2 a3) := by
    intro a1 a2 a3 b1 b2 b3
    let D3_t := opCompD3 O₁_M O₂_M h₁_M a1 a2 a3 b1 b2 b3
    have hD3t_in : ∀ q ∈ D3_t, q ∈ opCompDov O₁_M O₂_M h₁_M a1 a2 b1 b2 ∧ q ∈ opCompDov O₁_M O₂_M h₁_M a1 a3 b1 b3 ∧
        f1ContactSymplect (O₂_M.phiY b1 b2) (O₂_M.cY b1 b2) q ∈ opCompDov O₁_M O₂_M h₁_M a2 a3 b2 b3 := fun q hq => by
      have hq12 := (hO2M.1.2.2.1 b1 b2 b3).2.2.1 hq.1; have hq13 := (hO2M.1.2.2.1 b1 b2 b3).2.2.2 hq.1
      have h12 := (hO1M.1.2.2.1 a1 a2 a3).2.2.1 hq.2.2.2.2.2.2.2; have h13 := (hO1M.1.2.2.1 a1 a2 a3).2.2.2 hq.2.2.2.2.2.2.2
      have hV1 := (h1MFInv_eq a1 b1 _ hq.2.1 hq.2.2.2.2.1).2.2.2
      have hV2 := (h1MFInv_eq a2 b2 _ hq.2.2.1 hq.2.2.2.2.2.1).2.2.2
      have hV3 := (h1MFInv_eq a3 b3 _ hq.2.2.2.1 hq.2.2.2.2.2.2.1).2.2.2
      have hP12 := h2b1m_opPh_symp hO1M hO2M h1MAff hq12 hq.2.1 hq.2.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2.1 hV1 hV2
      have hP13 := h2b1m_opPh_symp hO1M hO2M h1MAff hq13 hq.2.1 hq.2.2.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2.2.1 hV1 hV3
      have hq23 := hO2M.2.2.2.2.2.2.1 b1 b2 b3 hq.1
      have hq0 := (hO2M.2.2.2.2.1 b1).1 ((hO2M.1.2.1 b1 b2).2.2 hq12)
      have hcNz := h2b1m_cY_ne_zero hO2M b1 b2 _ ((hO2M.2.2.2.2.2.1 b1 b2).1 hq12)
      have hP2c := h2b1m_p2c_c2p (O₂_M.phiY b1 b2 (f1PhaseToContact q)) (mul_ne_zero (inv_ne_zero hcNz) hq0)
      have hy23 : O₂_M.phiY b2 b3 (O₂_M.phiY b1 b2 (f1PhaseToContact q)) = O₂_M.phiY b1 b3 (f1PhaseToContact q) :=
        ((hA2M.2.2.2.2.2.2.1 b1 b2 b3 _ ((hO2M.2.2.2.2.2.1 b1 b2).1 hq12) (by have h := (hO2M.2.2.2.2.2.1 b2 b3).1 hq23; unfold f1ContactSymplect at h; rwa [hP2c] at h)).2)
      refine ⟨⟨hq12, hq.2.1, hq.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1, h12, by rw [hP12]; exact (hO1M.1.2.1 a2 a1).2.2 ((hO1M.2.2.2.2.2.1 a1 a2).2 h12)⟩,
        ⟨hq13, hq.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.2.1, h13, by rw [hP13]; exact (hO1M.1.2.1 a3 a1).2.2 ((hO1M.2.2.2.2.2.1 a1 a3).2 h13)⟩,
        ⟨hq23, by unfold f1ContactSymplect; rw [hP2c]; exact hq.2.2.1,
         by unfold f1ContactSymplect; rw [hP2c, hy23]; exact hq.2.2.2.1,
         by unfold f1ContactSymplect; rw [hP2c]; exact hq.2.2.2.2.2.1,
         by unfold f1ContactSymplect; rw [hP2c, hy23]; exact hq.2.2.2.2.2.2.1,
         by rw [hP12]; exact hO1M.2.2.2.2.2.2.1 a1 a2 a3 hq.2.2.2.2.2.2.2,
         by rw [h2b1m_symp_comp hO2M b1 b2 b3 hq.1, hP13]; exact (hO1M.1.2.1 a3 a1).2.2 ((hO1M.2.2.2.2.2.1 a1 a3).2 h13)⟩⟩
    have hD3t_eq : D3_t = (O₂_M.O3Op b1 b2 b3 ∩ opCompDov O₁_M O₂_M h₁_M a1 a2 b1 b2 ∩ opCompDov O₁_M O₂_M h₁_M a1 a3 b1 b3) ∩
        (opCompPhaseMap O₁_M h₁_M a1 b1 ⁻¹' O₁_M.O3Op a1 a2 a3) := by
      ext q; constructor
      · intro hq; exact ⟨⟨⟨hq.1, (hD3t_in q hq).1⟩, (hD3t_in q hq).2.1⟩, hq.2.2.2.2.2.2.2⟩
      · rintro ⟨⟨⟨hq3, hq12⟩, hq13⟩, hqO3⟩; exact ⟨hq3, hq12.2.1, hq12.2.2.1, hq13.2.2.1, hq12.2.2.2.1, hq12.2.2.2.2.1, hq13.2.2.2.2.1, hqO3⟩
    have hD3tO : IsOpen D3_t := by
      rw [hD3t_eq]
      exact ((hDtgt1M_props a1 b1).2.2.mono (fun _ hq => (hDov1M_props a1 a2 b1 b2).2.2.1 hq.1.2)).isOpen_inter_preimage
        (((hO2M.1.2.2.1 b1 b2 b3).1.inter (hDov1M_props a1 a2 b1 b2).1).inter (hDov1M_props a1 a3 b1 b3).1) (hO1M.1.2.2.1 a1 a2 a3).1
    have hD3tC : f1IsConic D3_t := fun q hq s hs => by
      rw [hD3t_eq] at hq ⊢
      exact ⟨⟨⟨(hO2M.1.2.2.1 b1 b2 b3).2.1 q hq.1.1.1 s hs, (hDov1M_props a1 a2 b1 b2).2.1 q hq.1.1.2 s hs⟩,
        (hDov1M_props a1 a3 b1 b3).2.1 q hq.1.2 s hs⟩,
       Set.mem_preimage.mpr (by rw [h2b1m_opPh_scale _ _ _ _ q hs]; exact (hO1M.1.2.2.1 a1 a2 a3).2.1 _ hq.2 s hs)⟩
    let D3_m : Set F1PhasePt := (L₁.tgtObj.O3Op (q1 b1) (q1 b2) (q1 b3) ∩ Dov_m a1 a2 b1 b2 ∩ Dov_m a1 a3 b1 b3) ∩
      (opCompPhaseMap L₁.srcObj L₁.cTo.affHom a1 (q1 b1) ⁻¹' O₁_M.O3Op a1 a2 a3) ∩
      (f1ContactSymplect (L₁.tgtObj.phiY (q1 b1) (q1 b2)) (L₁.tgtObj.cY (q1 b1) (q1 b2)) ⁻¹' Dov_m a2 a3 b2 b3)
    have hD3mO : IsOpen D3_m := by
      have hO1 := ((hUm_props a1 b1).2.2.mono (fun _ hq => (hDovm_props a1 a2 b1 b2).2.2.1 hq.1.2)).isOpen_inter_preimage
        (((hL₁.2.1.1.2.2.1 (q1 b1) (q1 b2) (q1 b3)).1.inter (hDovm_props a1 a2 b1 b2).1).inter (hDovm_props a1 a3 b1 b3).1) (hO1M.1.2.2.1 a1 a2 a3).1
      exact ((h2b1m_symp_contOn hL₁.2.1 (q1 b1) (q1 b2)).mono (fun _ hq => hq.1.1.2.1.1.1)).isOpen_inter_preimage hO1 (hDovm_props a2 a3 b2 b3).1
    have hD3mC : f1IsConic D3_m := fun q hq s hs =>
      ⟨⟨⟨⟨(hL₁.2.1.1.2.2.1 (q1 b1) (q1 b2) (q1 b3)).2.1 q hq.1.1.1.1 s hs, (hDovm_props a1 a2 b1 b2).2.1 q hq.1.1.1.2 s hs⟩,
        (hDovm_props a1 a3 b1 b3).2.1 q hq.1.1.2 s hs⟩,
       Set.mem_preimage.mpr (by rw [h2b1m_opPh_scale _ _ _ _ q hs]; exact (hO1M.1.2.2.1 a1 a2 a3).2.1 _ hq.1.2 s hs)⟩,
       Set.mem_preimage.mpr (by rw [h2b1m_symp_scale _ _ q hs]; exact (hDovm_props a2 a3 b2 b3).2.1 _ hq.2 s hs)⟩
    have hD3mSub : D3_m ⊆ opCompD3 L₁.srcObj L₁.tgtObj L₁.cTo.affHom a1 a2 a3 (q1 b1) (q1 b2) (q1 b3) := by
      rintro q ⟨⟨⟨⟨hq3, hq12⟩, hq13⟩, hqO3⟩, _⟩
      have h1 := (hDovm_props a1 a2 b1 b2).2.2.2.1 hq12; have h2 := (hDovm_props a1 a3 b1 b3).2.2.2.1 hq13
      exact ⟨hq3, h1.2.1, h1.2.2.1, h2.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h2.2.2.2.2.1, hR1M_L1.2.2.1 a1 a2 a3 hqO3⟩
    have hMapsD3 : MapsTo (f1ContactSymplect (O₂.phiY (m2 b1) (m1 b1)) (O₂.cY (m2 b1) (m1 b1))) D3_t D3_m := fun q hq =>
      let hi := hD3t_in q hq
      ⟨⟨⟨⟨(hO2M3 b1 b2 b3).1 hq.1, (hDovm_props a1 a2 b1 b2).2.2.2.2 hi.1⟩, (hDovm_props a1 a3 b1 b3).2.2.2.2 hi.2.1⟩,
        Set.mem_preimage.mpr (by rw [hPhEq a1 b1 q ((hDov1M_props a1 a2 b1 b2).2.2.1 hi.1)]; exact hq.2.2.2.2.2.2.2)⟩,
       Set.mem_preimage.mpr (by rw [hqM_ref b1 b2 q hi.1.1]; exact (hDovm_props a2 a3 b2 b3).2.2.2.2 hi.2.2)⟩
    have hAssocA : g5SatisfiesBothAssocDescent D3_m (L₁.cTo.kOp a1 (q1 b1)) (O₂.phiOp (m1 b1) (m1 b2))
        (L₁.cTo.TOp a1 a2 (q1 b1) (q1 b2)) (L₁.cTo.TOp a2 a3 (q1 b2) (q1 b3)) (L₁.cTo.TOp a1 a3 (q1 b1) (q1 b3))
        (O₂.COp (m1 b1) (m1 b2) (m1 b3)) (O₁_M.COp a1 a2 a3) := by
      have h0 := hR1To.2.2.2.2.2.2.1 a1 a2 a3 (q1 b1) (q1 b2) (q1 b3)
      have hPhiEq := hL₁.2.2.2.1.2.2.2.2.2.2.2.2.2.1 (q1 b1) (q1 b2) (Dov_m a2 a3 b2 b3) D3_m 0 (L₁.cTo.TOp a2 a3 (q1 b2) (q1 b3))
        (hDovm_props a2 a3 b2 b3).1 (hDovm_props a2 a3 b2 b3).2.1 (fun _ hq => hq.1.1.2.1.1.1) hD3mO hD3mC (fun _ hq => hq.1.1.1.2.1.1.1)
        (fun _ hq => hq.2) (h2b1m_sym_mono (hR1To.2.2.2.2.2.1 a2 a3 (q1 b2) (q1 b3)).1 (hDovm_props a2 a3 b2 b3).1 (hDovm_props a2 a3 b2 b3).2.1 (hDovm_props a2 a3 b2 b3).2.2.2.1)
      have hCO2 := hL₁.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1 (q1 b1) (q1 b2) (q1 b3)
      have hCO1 := hR1M_L1.2.2.2.2.2.2.2.2.2.2.1 a1 a2 a3
      have hK1 := (hR1To.2.2.2.2.1 a1 (q1 b1) (O₁_M.O3Op a1 a2 a3) D3_m (hO1M.1.2.2.1 a1 a2 a3).1 (hO1M.1.2.2.1 a1 a2 a3).2.1
        (((hO1M.1.2.2.1 a1 a2 a3).2.2.1.trans (hO1M.1.2.1 a1 a2).2.2).trans (hR1M_L1.1 a1).2.2) hD3mO hD3mC
        (fun _ hq => hq.1.1.1.2.1.1.2.1.1) (fun _ hq => hq.1.2)).1 _ _ hCO1
      have hCg := hf1.2.2.2.2.2.2.2.2.2.2.2.1 D3_m hD3mO 0 0
      intro d q hq
      have hL := hCg _ _ _ _
        (hCg (L₁.cTo.TOp a1 a2 (q1 b1) (q1 b2)) (L₁.cTo.TOp a1 a2 (q1 b1) (q1 b2)) _ _
          (fun _ _ _ => rfl) (fun d' q' hq' => (hPhiEq d' q' hq').symm))
        (fun d' q' hq' => (hCO2 d' q' hq'.1.1.1.1).symm) d q hq
      have hR := hCg _ _ (L₁.cTo.TOp a1 a3 (q1 b1) (q1 b3)) (L₁.cTo.TOp a1 a3 (q1 b1) (q1 b3)) hK1 (fun _ _ _ => rfl) d q hq
      exact hL.trans ((h0 d q (hD3mSub hq)).trans hR.symm)
    have hAssocB : g5SatisfiesBothAssocDescent D3_t (O₂.phiOp (m2 b1) (m1 b1)) (O₂_M.phiOp b1 b2)
        (dM b1 b2) (dM b2 b3) (dM b1 b3) (O₂_M.COp b1 b2 b3) (O₂.COp (m1 b1) (m1 b2) (m1 b3)) := by
      have h1Cov := hCoverAnc.1 hO₂ (m2 b1) (m2 b2) (m2 b3) (m1 b1) (m1 b2) (m1 b3)
      have hPhiEq := hR2M_O.2.2.2.2.2.2.2.2.2.1 b1 b2 (opCompDov O₁_M O₂_M h₁_M a2 a3 b2 b3) D3_t 0 (dM b2 b3)
        (hDov1M_props a2 a3 b2 b3).1 (hDov1M_props a2 a3 b2 b3).2.1 (fun _ hq => (hO2M.1.2.1 b2 b3).2.2 hq.1)
        hD3tO hD3tC (fun q hq => (hD3t_in q hq).1.1) (fun q hq => (hD3t_in q hq).2.2)
        (h2b1m_sym_mono (hCoverAnc.1 hO₂ (m2 b2) (m2 b3) (m2 b3) (m1 b2) (m1 b3) (m1 b3)).1.1 (hDov1M_props a2 a3 b2 b3).1 (hDov1M_props a2 a3 b2 b3).2.1 (fun q hq => (hO2M2 b2 b3).2 hq.1))
      have hCO := hR2M_O.2.2.2.2.2.2.2.2.2.2.1 b1 b2 b3
      have hCg := hf1.2.2.2.2.2.2.2.2.2.2.2.1 D3_t hD3tO 0 0
      intro d q hq
      have hL := hCg _ _ _ _ (hCg (dM b1 b2) (dM b1 b2) _ _ (fun _ _ _ => rfl) hPhiEq) (fun d' q' hq' => hCO d' q' hq'.1) d q hq
      exact hL.trans (h1Cov.2.2 d q ((hO2M3 b1 b2 b3).2 hq.1))
    have hOpB := hOpComp.1 (O₁_M.UOp a1) (O₁_M.OOp a2 a3) (Um a1 b1) (Dov_m a2 a3 b2 b3) (opCompDtgt O₁_M O₂_M h₁_M a1 b1) (opCompDov O₁_M O₂_M h₁_M a2 a3 b2 b3)
      (O₁_M.O3Op a1 a2 a3) D3_m D3_t (O₁_M.O3Op a1 a2 a3) D3_m D3_t
      (opCompPhaseMap L₁.srcObj L₁.cTo.affHom a1 (q1 b1)) (opCompPhaseMap L₁.srcObj L₁.cTo.affHom a2 (q1 b2))
      (f1ContactSymplect (O₂.phiY (m2 b1) (m1 b1)) (O₂.cY (m2 b1) (m1 b1))) (f1ContactSymplect (O₂.phiY (m2 b2) (m1 b2)) (O₂.cY (m2 b2) (m1 b2)))
      (f1ContactSymplect (O₁_M.phiY a1 a2) (O₁_M.cY a1 a2)) (f1ContactSymplect (O₂.phiY (m1 b1) (m1 b2)) (O₂.cY (m1 b1) (m1 b2))) (f1ContactSymplect (O₂_M.phiY b1 b2) (O₂_M.cY b1 b2))
      (L₁.cTo.kOp a1 (q1 b1)) (L₁.cTo.kOp a2 (q1 b2)) (O₂.phiOp (m2 b1) (m1 b1)) (O₂.phiOp (m2 b2) (m1 b2)) (O₁_M.phiOp a1 a2) (O₂.phiOp (m1 b1) (m1 b2)) (O₂_M.phiOp b1 b2)
      (L₁.cTo.TOp a1 a2 (q1 b1) (q1 b2)) (L₁.cTo.TOp a2 a3 (q1 b2) (q1 b3)) (L₁.cTo.TOp a1 a3 (q1 b1) (q1 b3))
      (dM b1 b2) (dM b2 b3) (dM b1 b3) (O₁_M.COp a1 a2 a3) (O₂.COp (m1 b1) (m1 b2) (m1 b3)) (O₂_M.COp b1 b2 b3)
      (hO1M.1.1 a1).1 (hO1M.1.1 a1).2 (hO1M.1.2.1 a2 a3).1 (hO1M.1.2.1 a2 a3).2.1
      (hUm_props a1 b1).1 (hUm_props a1 b1).2.1 (hDovm_props a2 a3 b2 b3).1 (hDovm_props a2 a3 b2 b3).2.1
      (hDtgt1M_props a1 b1).1 (hDtgt1M_props a1 b1).2.1 (hDov1M_props a2 a3 b2 b3).1 (hDov1M_props a2 a3 b2 b3).2.1
      (hO1M.1.2.2.1 a1 a2 a3).1 (hO1M.1.2.2.1 a1 a2 a3).2.1 ((hO1M.1.2.2.1 a1 a2 a3).2.2.1.trans (hO1M.1.2.1 a1 a2).2.2)
      hD3mO hD3mC (fun _ hq => (hDovm_props a1 a2 b1 b2).2.2.1 hq.1.1.1.2) hD3tO hD3tC (fun q hq => (hDov1M_props a1 a2 b1 b2).2.2.1 (hD3t_in q hq).1)
      (hO1M.1.2.2.1 a1 a2 a3).1 (hO1M.1.2.2.1 a1 a2 a3).2.1 Subset.rfl hD3mO hD3mC Subset.rfl hD3tO hD3tC Subset.rfl
      (fun _ hq => hq.2) (fun _ hq => hq.1.2) (hSympToUm a1 b1) (hDovm_props a2 a3 b2 b3).2.2.2.2 (hO1M.2.2.2.2.2.2.1 a1 a2 a3)
      (fun q hq => by rw [hSympM12_eq a1 a2 b1 b2 q hq.1.1.1.2]; exact hq.2) (fun q hq => (hD3t_in q hq).2.2) (fun _ hq => hq.1.2) hMapsD3 (fun _ hq => hq.1.2) hMapsD3
      (fun q hq => (hD3t_in q hq).2.2) (fun q hq => (hDovm_props a2 a3 b2 b3).2.2.2.2 (hD3t_in q hq).2.2)
      (hUm_props a1 b1).2.2 (fun q _ s hs => h2b1m_opPh_scale _ _ _ _ q hs) ((hUm_props a2 b2).2.2.mono (hDovm_props a2 a3 b2 b3).2.2.1) (fun q _ s hs => h2b1m_opPh_scale _ _ _ _ q hs)
      ((h2b1m_symp_contOn hO₂ (m2 b2) (m1 b2)).mono (fun q hq => (hPh2M b2).1 ((hDov1M_props a2 a3 b2 b3).2.2.1 hq).1)) (fun q _ s hs => h2b1m_symp_scale _ _ q hs)
      ((h2b1m_symp_contOn hO₂ (m1 b1) (m1 b2)).mono (fun q hq => (hL₁.2.2.2.1.2.1 (q1 b1) (q1 b2)).2 hq.1.1.1.2.1.1.1)) (fun q _ s hs => h2b1m_symp_scale _ _ q hs)
      (h2b1m_sheaf_restrict (hR1To.2.2.2.2.1 a1 (q1 b1)) (hR1M_L1.1 a1).2.2 (fun _ hq => hq.1.1))
      (h2b1m_sheaf_restrict (hR1To.2.2.2.2.1 a2 (q1 b2)) ((hO1M.1.2.1 a2 a3).2.2.trans (hR1M_L1.1 a2).2.2) (fun _ hq => hq.1.1.2.1.1))
      (h2b1m_sheaf_restrict (hO₂.2.1 (m2 b1) (m1 b1)) (fun _ hq => (hL₁.2.2.2.1.1 (q1 b1)).2.2 hq.1.1.1) (fun q hq => (hPh2M b1).1 hq.1))
      (h2b1m_sheaf_restrict (hO₂.2.1 (m2 b2) (m1 b2)) (fun _ hq => (hL₁.2.2.2.1.1 (q1 b2)).2.2 hq.1.1.2.1.1.1) (fun q hq => (hPh2M b2).1 ((hDov1M_props a2 a3 b2 b3).2.2.1 hq).1))
      (h2b1m_sheaf_restrict (hO1M.2.1 a1 a2) (hO1M.1.2.1 a2 a3).2.2 (hO1M.1.2.2.1 a1 a2 a3).2.2.1)
      (h2b1m_sheaf_restrict (hO₂.2.1 (m1 b1) (m1 b2)) (fun _ hq => (hL₁.2.2.2.1.1 (q1 b2)).2.2 hq.1.1.2.1.1.1) (fun q hq => (hL₁.2.2.2.1.2.1 (q1 b1) (q1 b2)).2 hq.1.1.1.2.1.1.1))
      (h2b1m_sheaf_restrict (hO2M.2.1 b1 b2) (fun q hq => (hO2M.1.2.1 b2 b3).2.2 hq.1) (fun q hq => (hO2M.1.2.2.1 b1 b2 b3).2.2.1 hq.1))
      (h2b1m_unit_mono (let h := hR1To.2.2.2.2.2.1 a1 a2 (q1 b1) (q1 b2); ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) hD3mO hD3mC (fun _ hq => (hDovm_props a1 a2 b1 b2).2.2.2.1 hq.1.1.1.2))
      (h2b1m_unit_mono (let h := hR1To.2.2.2.2.2.1 a2 a3 (q1 b2) (q1 b3); ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) (hDovm_props a2 a3 b2 b3).1 (hDovm_props a2 a3 b2 b3).2.1 (hDovm_props a2 a3 b2 b3).2.2.2.1)
      (h2b1m_unit_mono (let h := hR1To.2.2.2.2.2.1 a1 a3 (q1 b1) (q1 b3); ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) hD3mO hD3mC (fun _ hq => (hDovm_props a1 a3 b1 b3).2.2.2.1 hq.1.1.2))
      (h2b1m_unit_mono (hCoverAnc.1 hO₂ (m2 b1) (m2 b2) (m2 b2) (m1 b1) (m1 b2) (m1 b2)).1 hD3tO hD3tC (fun q hq => (hO2M2 b1 b2).2 (hD3t_in q hq).1.1))
      (h2b1m_unit_mono (hCoverAnc.1 hO₂ (m2 b2) (m2 b3) (m2 b3) (m1 b2) (m1 b3) (m1 b3)).1 (hDov1M_props a2 a3 b2 b3).1 (hDov1M_props a2 a3 b2 b3).2.1 (fun q hq => (hO2M2 b2 b3).2 hq.1))
      (h2b1m_unit_mono (hCoverAnc.1 hO₂ (m2 b1) (m2 b3) (m2 b3) (m1 b1) (m1 b3) (m1 b3)).1 hD3tO hD3tC (fun q hq => (hO2M2 b1 b3).2 (hD3t_in q hq).2.1.1))
      (hO1M.1.2.2.2.2.2.2.2.1 a1 a2 a3).1 (h2b1m_sym_mono (hO₂.1.2.2.2.2.2.2.2.1 (m1 b1) (m1 b2) (m1 b3)).1 hD3mO hD3mC (fun _ hq => hL₁.2.2.2.1.2.2.1 (q1 b1) (q1 b2) (q1 b3) hq.1.1.1.1))
      (h2b1m_sym_mono (hO2M.1.2.2.2.2.2.2.2.1 b1 b2 b3).1 hD3tO hD3tC (fun _ hq => hq.1))
      (fun Vs Vm hVsO hVsC hVsSub hVmO hVmC hVmSub hMap => hInterA a1 a2 b1 b2 Vs Vm hVsO hVsC (hVsSub.trans (hO1M.1.2.1 a2 a3).2.2) hVmO hVmC (hVmSub.trans fun _ hq => hq.1.1.1.2) hMap)
      (fun Vm Vt hVmO hVmC hVmSub hVtO hVtC hVtSub hMap => hInterB a1 a2 b1 b2 Vm Vt hVmO hVmC (hVmSub.trans (hDovm_props a2 a3 b2 b3).2.2.1) hVtO hVtC (hVtSub.trans fun q hq => (hD3t_in q hq).1) hMap)
      hAssocA hAssocB
    exact hOpB.2.2.2
  have hTgtCov : ∀ a b z j, AtlasInChart O₂_M.OY (O₂_M.Q (c₁_M.affHom.base 0) a b z) j →
      atlasCoord O₂_M.phiY (O₂_M.Q (c₁_M.affHom.base 0) a b z) j ∈ c₁_M.affHom.Vtgt j ∧
      ∀ t : ℂ, t ≠ 0 → f1ContactToPhase (atlasCoord O₂_M.phiY (O₂_M.Q (c₁_M.affHom.base 0) a b z) j) t ∈ O₂_M.UOp j := by
    intro a b z j hj
    refine ⟨Eq.mpr (congrArg (fun y => atlasCoord O₂_M.phiY (O₂_M.Q y a b z) j ∈ c₁_M.affHom.Vtgt j) (congrFun h1Mb 0))
      (h1MTgtCov a b z j (Eq.mp (congrArg (fun y => AtlasInChart O₂_M.OY (O₂_M.Q y a b z) j) (congrFun h1Mb 0)) hj)), fun t ht => ?_⟩
    rcases hO2M.2.2.2.2.2.2.2.2.1 with ⟨W, hWn, _, hWcov⟩
    rw [h1M0] at hj ⊢; exact (hWcov 0 (mem_of_mem_nhds hWn) a b z t ht).1 j hj
  exact ⟨mM, O₁_M, O₂_M, q1, q2, c₁_M, c₂_M, kSM, kMM, kTM, Cs_M, Cm_M, Ct_M, h1M0, h2M0,
    ⟨hO1M, hO2M, hR1M_L1, hR1M_O, hR2M_L2, hR2M_O, hFull1M_O, hU1M, hU2M, hPh2M, hO2M2, hModNV,
     hQ1M.self_of_nhds, hQ2M.self_of_nhds⟩,
    ⟨hAncS, hAncM, hAncT, h2Ms, h2Mb, h2Mk, h2MT, h2MF, h2MDtgt, hR2M⟩,
    ⟨rfl, h1Mb, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
     Eq.mp (congrArg (IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁_M) (opToCalibratedAffine O₂_M) 1 (fun _ => 1) id id c₁_M.affHom) h1s) h1MPhys,
     h1MSrcCov, hTgtCov, h1MF_eq, fun u v => ⟨(h1MPh u v).1, fun q hq => ((h1MPh u v).2 q hq).1⟩,
     fun a b => (hC12 a a b b).1, fun a1 a2 b1 b2 => (hC12 a1 a2 b1 b2).2, hC3⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
