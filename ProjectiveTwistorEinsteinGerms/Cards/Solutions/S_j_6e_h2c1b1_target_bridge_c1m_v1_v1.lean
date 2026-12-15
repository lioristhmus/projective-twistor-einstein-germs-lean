module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_cover_and_anchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_conj_slit_window_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2c1b1a_c1m_op_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2c1b1_target_bridge_c1m_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Compact Atlas, Phase, Module, and Analyticity Utilities -/

private lemma h2b1_modEq_trans {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 v3 : OpModSec}
    (h1 : opModEqOn W v1 v2) (h2 : opModEqOn W v2 v3) : opModEqOn W v1 v3 :=
  fun d pt hpt => (h1 d pt hpt).trans (h2 d pt hpt)
private lemma h2b1_modEq_symm {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 : OpModSec}
    (h : opModEqOn W v1 v2) : opModEqOn W v2 v1 :=
  fun d pt hpt => (h d pt hpt).symm
private lemma h2b1_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h2b1_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloAtlas 5 O.UY O.OY O.phiY := (h2b1_cal hO).1.1
private lemma h2b1_locMod {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleV2 O := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h2b1_mod0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleAtV2 O 0 := let ⟨_, hWn, _, hMod, _⟩ := h2b1_locMod hO; hMod 0 (mem_of_mem_nhds hWn)
private lemma h2b1_sky0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W1, hW1n, hW1o, hW1cov⟩
  rcases (h2b1_cal hO).1.2.2.1 with ⟨W2, hW2n, hW2hol⟩
  rcases h2b1_locMod hO with ⟨W3, hW3n, hW3o, hW3mod, _⟩
  rcases _root_.mem_nhds_iff.mp (Filter.inter_mem hW2n (h2b1_cal hO).1.2.2.2) with ⟨W4, hW4s, hW4o, h04⟩
  exact ⟨W1 ∩ W3 ∩ W4, Filter.inter_mem (Filter.inter_mem hW1n hW3n) (hW4o.mem_nhds h04),
    (hW1o.inter hW3o).inter hW4o, fun ab1 ab2 y hy => hW2hol ab1 ab2 y ⟨(hW4s hy.1.2).1, hy.2⟩,
    fun x hx => ⟨(hW4s hx.2).2, hW1cov x hx.1.1, hW3mod x hx.1.2⟩⟩
private lemma h2b1_ref_Q {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      (∃ a : κ, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a ∧ AtlasSame O.OY O.phiY (ref a, atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) (O.Q x ab1 ab2 z)) ∧
      (∀ a : κ, AtlasInChart O'.OY (O'.Q x ab1 ab2 z) a → AtlasSame O.OY O.phiY (ref a, atlasCoord O'.phiY (O'.Q x ab1 ab2 z) a) (O.Q x ab1 ab2 z) ∧ O'.tau x ab1 ab2 z a = O.tau x ab1 ab2 z (ref a)) :=
  hRef.2.2.2.2.1
private lemma h2b1_ref_mod {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) :
    ∀ᶠ x in 𝓝 (0 : MPt), (∀ a, O'.modDom x a ⊆ O.modDom x (ref a)) ∧
      (∀ a U W m d P v, OpModDomLiftsInto O' x a U W → f1ZIsAnalytic m U P → opModIsAnalytic d W v → opModEqOn W (O'.modAct x a P v) (O.modAct x (ref a) P v)) ∧
      (∀ a b W_src W_tgt d v, OpModOvPair O' x a b W_src W_tgt → opModIsAnalytic d W_src v → opModEqOn W_tgt (O'.tauMod x a b v) (O.tauMod x (ref a) (ref b) v)) ∧
      (∀ a q, O'.skyFrame x a q = O.skyFrame x (ref a) q) :=
  hRef.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h2b1_near0 {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) : h4IsOpRefinementNear O O' ref 0 := by
  filter_upwards [h2b1_ref_Q hRef, hRef.2.2.2.2.2.1, h2b1_ref_mod hRef] with x h1 h2 h3
  exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩
private lemma h2b1_same_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ) {p : ι × P9Pt} (hp : p.2 ∈ U p.1) : AtlasSame O φ p p :=
  ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩
private lemma h2b1_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩
private lemma h2b1_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt} (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1); exact ⟨h.1, by rw [← h.2, h1.2, h2.2]⟩
private lemma h2b1_in_coord {ι : Type} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt} {p : ι × P9Pt} {i : ι}
    (h : AtlasInChart O p i) : AtlasSame O φ p (i, atlasCoord φ p i) := ⟨h, rfl⟩
private lemma h2b1_ref_coord {Lam : ℂ} {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hRef : IsOpFiniteRefinementV2 O O' ref)
    (a : κ) {ab1 ab2 : Bool} {z : ℂ × ℂ} (hIn : AtlasInChart O'.OY (O'.Q 0 ab1 ab2 z) a) :
    atlasCoord O.phiY (O.Q 0 ab1 ab2 z) (ref a) = atlasCoord O'.phiY (O'.Q 0 ab1 ab2 z) a :=
  (h2b1_same_symm (h2b1_at hO) (((h2b1_ref_Q hRef).self_of_nhds ab1 ab2 z).2 a hIn).1).2
private lemma h2b1_cY_ne_zero {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) (y : P9Pt) (hy : y ∈ O.OY i j) : O.cY i j y ≠ 0 := by
  intro h0
  have h := (h2b1_cal hO).1.2.1.1.2.2 i j i y hy ((h2b1_at hO).2.2.2.2.1 i j hy)
  have h1 : O.cY i i y = 1 := (h2b1_cal hO).1.2.1.1.2.1 i y (((h2b1_at hO).2.1 i j).2 hy)
  dsimp only [opToCalibratedAffine] at h; rw [h0, mul_zero, h1] at h; exact one_ne_zero h.symm
private lemma h2b1_id_cover {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O)
    {V : ι → Set P9Pt} (hV : ∀ a b z i, AtlasInChart O.OY (O.Q 0 a b z) i → atlasCoord O.phiY (O.Q 0 a b z) i ∈ V i) :
    h4c2c_chartsCoverSky O 0 id V := fun a b z => by
  rcases (h2b1_mod0 hO).2.2.2.1 a b z with ⟨j, h1, h2, hIn⟩; exact ⟨j, h1, h2, hIn, hV _ _ _ j hIn⟩
private lemma h2b1_phys_to_aff {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {h : CalibratedAffineHom ι κ} (hb0 : h.base 0 = 0)
    (hp : IsCalibratedAffinePhysicalArrow C1 C2 1 (fun _ => 1) id id h 1) :
    IsCalibratedAffineComparison C1 C2 h := by
  have hJ : ActualNonlinearMetricPullback.jacobian id (h.base 0) = 1 := by
    ext a b; simp [ActualNonlinearMetricPullback.jacobian, Matrix.one_apply, Pi.single_apply]
  have hL : (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian id (h.base 0) * 1) *
      FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap = ContinuousLinearMap.id ℂ MPt := by
    rw [hJ, mul_one, one_mul, FullSpinGroup.vectorMatrix_one]; ext v; simp
  exact ⟨hp.1, hb0, hL ▸ hp.2.2.2.1, hp.2.2.2.2.1, by rw [← hb0]; exact hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩
private lemma h2b1_p2c_c2p (y : P9Pt) {t : ℂ} (ht : t ≠ 0) : f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext k; fin_cases k <;> simp [f1PhaseToContact, f1ContactToPhase, ht]
private lemma h2b1_c2p_p2c {q : F1PhasePt} (hq : q.2 0 ≠ 0) : f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  ext k <;> (fin_cases k <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])
private lemma h2b1_c2p_scale (y : P9Pt) (t : ℂ) {c : ℂ} (hc : c ≠ 0) :
    f1ContactToPhase y t = ((f1ContactToPhase y (c⁻¹ * t)).1, c • (f1ContactToPhase y (c⁻¹ * t)).2) := by
  ext k <;> (fin_cases k <;> simp [f1ContactToPhase, ← mul_assoc, mul_inv_cancel_left₀ hc])
private lemma h2b1_p2c_scale (q : F1PhasePt) {s : ℂ} (hs : s ≠ 0) : f1PhaseToContact (q.1, s • q.2) = f1PhaseToContact q := by
  funext k; fin_cases k <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hs]
private lemma h2b1_symp_scale (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ) (q : F1PhasePt) {s : ℂ} (hs : s ≠ 0) :
    f1ContactSymplect Φ c (q.1, s • q.2) = ((f1ContactSymplect Φ c q).1, s • (f1ContactSymplect Φ c q).2) := by
  ext k <;> (fin_cases k <;> simp [f1ContactSymplect, f1ContactToPhase, h2b1_p2c_scale q hs] <;> ring)
private lemma h2b1_opPh_scale {ι κ : Type} (O1 : IndependentOperatorTuple ι) (h : CalibratedAffineHom ι κ)
    (i : ι) (j : κ) (q : F1PhasePt) {s : ℂ} (hs : s ≠ 0) :
    opCompPhaseMap O1 h i j (q.1, s • q.2) = ((opCompPhaseMap O1 h i j q).1, s • (opCompPhaseMap O1 h i j q).2) := by
  ext k <;> (fin_cases k <;> simp [opCompPhaseMap, f1ContactToPhase, h2b1_p2c_scale q hs] <;> ring)
private lemma h2b1_symp_id {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i : ι) {q : F1PhasePt} (hq : q ∈ O.UOp i) :
    f1ContactSymplect (O.phiY i i) (O.cY i i) q = q := by
  have hc1 : O.cY i i (f1PhaseToContact q) = 1 := (h2b1_cal hO).1.2.1.1.2.1 i _ ((hO.2.2.2.2.1 i).2 hq)
  unfold f1ContactSymplect
  rw [(h2b1_at hO).2.2.1 i |>.2 _ ((hO.2.2.2.2.1 i).2 hq), hc1, inv_one, one_mul, h2b1_c2p_p2c ((hO.2.2.2.2.1 i).1 hq)]
private lemma h2b1_symp_inv {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) {q : F1PhasePt} (hq : q ∈ O.OOp i j) :
    f1ContactSymplect (O.phiY j i) (O.cY j i) (f1ContactSymplect (O.phiY i j) (O.cY i j) q) = q := by
  have hy := (hO.2.2.2.2.2.1 i j).1 hq; have hq0 := (hO.2.2.2.2.1 i).1 ((hO.1.2.1 i j).2.2 hq)
  have hcNz := h2b1_cY_ne_zero hO i j _ hy
  have hCoc := (h2b1_cal hO).1.2.1.1.2.2 i j i _ hy ((h2b1_at hO).2.2.2.2.1 i j hy)
  have hc1 : O.cY i i (f1PhaseToContact q) = 1 := (h2b1_cal hO).1.2.1.1.2.1 i _ (((h2b1_at hO).2.1 i j).2 hy)
  dsimp only [opToCalibratedAffine] at hCoc; rw [hc1] at hCoc
  have hInv : (O.cY j i (O.phiY i j (f1PhaseToContact q)))⁻¹ * (O.cY i j (f1PhaseToContact q))⁻¹ = 1 := by
    rw [← mul_inv, hCoc, inv_one]
  unfold f1ContactSymplect; rw [h2b1_p2c_c2p _ (mul_ne_zero (inv_ne_zero hcNz) hq0), (h2b1_at hO).2.2.2.2.2.1 i j _ hy]
  change f1ContactToPhase (f1PhaseToContact q) ((O.cY j i (O.phiY i j (f1PhaseToContact q)))⁻¹ * ((O.cY i j (f1PhaseToContact q))⁻¹ * q.2 0)) = q
  rw [← mul_assoc, hInv, one_mul, h2b1_c2p_p2c hq0]
private lemma h2b1_cont_c2p : Continuous (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2) := by
  refine Continuous.prodMk (continuous_pi fun k => ?_) (continuous_pi fun k => ?_)
  · fin_cases k
    · change Continuous (fun p : P9Pt × ℂ => p.1 0); exact (continuous_apply 0).comp continuous_fst
    · change Continuous (fun p : P9Pt × ℂ => p.1 1); exact (continuous_apply 1).comp continuous_fst
    · change Continuous (fun p : P9Pt × ℂ => p.1 4); exact (continuous_apply 4).comp continuous_fst
  · fin_cases k
    · change Continuous (fun p : P9Pt × ℂ => p.2); exact continuous_snd
    · change Continuous (fun p : P9Pt × ℂ => p.2 * p.1 2); exact continuous_snd.mul ((continuous_apply 2).comp continuous_fst)
    · change Continuous (fun p : P9Pt × ℂ => p.2 * p.1 3); exact continuous_snd.mul ((continuous_apply 3).comp continuous_fst)
private lemma h2b1_contOn_p2c {S : Set F1PhasePt} (hS : ∀ q ∈ S, q.2 0 ≠ 0) : ContinuousOn f1PhaseToContact S := by
  refine continuousOn_pi.mpr fun k => ?_; fin_cases k
  · exact ((continuous_apply 0).comp continuous_fst).continuousOn
  · exact ((continuous_apply 1).comp continuous_fst).continuousOn
  · exact (((continuous_apply 1).comp continuous_snd).continuousOn).div (((continuous_apply 0).comp continuous_snd).continuousOn) hS
  · exact (((continuous_apply 2).comp continuous_snd).continuousOn).div (((continuous_apply 0).comp continuous_snd).continuousOn) hS
  · exact ((continuous_apply 2).comp continuous_fst).continuousOn
private lemma h2b1_symp_contOn {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) :
    ContinuousOn (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.OOp i j) := by
  have hP2c := h2b1_contOn_p2c (fun q (hq : q ∈ O.OOp i j) => (hO.2.2.2.2.1 i).1 ((hO.1.2.1 i j).2.2 hq))
  have hMaps := (hO.2.2.2.2.2.1 i j).1
  exact h2b1_cont_c2p.comp_continuousOn
    ((((h2b1_at hO).2.2.2.1 i j).continuousOn.comp hP2c hMaps).prodMk
      (((((h2b1_cal hO).1.2.1.1.1 i j).continuousOn.comp hP2c hMaps).inv₀
        (fun q hq => h2b1_cY_ne_zero hO i j _ (hMaps hq))).mul ((continuous_apply 0).comp continuous_snd).continuousOn))
private lemma h2b1_sym_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hO : IsOpen V) (hC : f1IsConic V) (hSub : V ⊆ U) : f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hSub hq), hO, hC,
   fun r => ⟨(hP.2.2.2.1 r).1.mono hSub, fun q hq s hs => (hP.2.2.2.1 r).2 q (hSub hq) s hs⟩,
   fun K hK hKsub => hP.2.2.2.2 K hK (hKsub.trans hSub)⟩
private lemma h2b1_p1p1_contAt {σ τ : P1P1Chart} {z : ℂ × ℂ} (h1 : σ.1 ≠ τ.1 → z.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → z.2 ≠ 0) :
    ContinuousAt (p1p1Coord σ τ) z := by
  refine ContinuousAt.prodMk ?_ ?_
  · by_cases h : σ.1 = τ.1; simpa [p1p1Coord, p1FactorCoord, h] using continuous_fst.continuousAt
    simp only [p1FactorCoord, h, ↓reduceIte]; exact (continuousAt_inv₀ (h1 h)).comp continuous_fst.continuousAt
  · by_cases h : σ.2 = τ.2; simpa [p1p1Coord, p1FactorCoord, h] using continuous_snd.continuousAt
    simp only [p1FactorCoord, h, ↓reduceIte]; exact (continuousAt_inv₀ (h2 h)).comp continuous_snd.continuousAt
private lemma h2b1_p1p1_inv {σ τ : P1P1Chart} {z : ℂ × ℂ} (h1 : σ.1 ≠ τ.1 → z.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → z.2 ≠ 0) :
    p1p1Coord τ σ (p1p1Coord σ τ z) = z ∧ (τ.1 ≠ σ.1 → (p1p1Coord σ τ z).1 ≠ 0) ∧ (τ.2 ≠ σ.2 → (p1p1Coord σ τ z).2 ≠ 0) := by
  refine ⟨Prod.ext ?_ ?_, ?_, ?_⟩
  · by_cases h : σ.1 = τ.1 <;> simp [p1p1Coord, p1FactorCoord, h, eq_comm]
  · by_cases h : σ.2 = τ.2 <;> simp [p1p1Coord, p1FactorCoord, h, eq_comm]
  · intro hne; simp [p1p1Coord, p1FactorCoord, Ne.symm hne, h1 (Ne.symm hne)]
  · intro hne; simp [p1p1Coord, p1FactorCoord, Ne.symm hne, h2 (Ne.symm hne)]
private lemma h2b1_p1p1_comp {σ τ υ : P1P1Chart} {z : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → z.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → z.2 ≠ 0)
    (h3 : τ.1 ≠ υ.1 → (p1p1Coord σ τ z).1 ≠ 0) (h4 : τ.2 ≠ υ.2 → (p1p1Coord σ τ z).2 ≠ 0) :
    p1p1Coord τ υ (p1p1Coord σ τ z) = p1p1Coord σ υ z ∧ (σ.1 ≠ υ.1 → z.1 ≠ 0) ∧ (σ.2 ≠ υ.2 → z.2 ≠ 0) := by
  have hb : ∀ (a b c : Bool) (w : ℂ), (a ≠ b → w ≠ 0) → (b ≠ c → p1FactorCoord a b w ≠ 0) →
      p1FactorCoord b c (p1FactorCoord a b w) = p1FactorCoord a c w ∧ (a ≠ c → w ≠ 0) := by
    intro a b c w hab hbc; cases a <;> cases b <;> cases c <;> simp_all [p1FactorCoord]
  have hx := hb σ.1 τ.1 υ.1 z.1 h1 h3; have hy := hb σ.2 τ.2 υ.2 z.2 h2 h4
  exact ⟨Prod.ext hx.1 hy.1, hx.2, hy.2⟩
private lemma h2b1_Q_patch {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O)
    {σ τ : P1P1Chart} {z : ℂ × ℂ} (h1 : σ.1 ≠ τ.1 → z.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → z.2 ≠ 0) :
    AtlasSame O.OY O.phiY (O.Q 0 σ.1 σ.2 z) (O.Q 0 τ.1 τ.2 (p1p1Coord σ τ z)) := by
  refine (h2b1_cal hO).1.2.2.2.self_of_nhds.1 σ.1 σ.2 z τ.1 τ.2 (p1p1Coord σ τ z) ⟨?_, ?_⟩
  · by_cases h : σ.1 = τ.1; left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    right; exact ⟨h, h1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩
  · by_cases h : σ.2 = τ.2; left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    right; exact ⟨h, h2 h, by simp [p1p1Coord, p1FactorCoord, h]⟩
private lemma h2b1_mod_open_push {σ τ : P1P1Chart} {W : Set ((ℂ × ℂ) × ℂ)}
    (hWO : IsOpen W) (hWC : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W)
    (hNV : ∀ pt ∈ W, (σ.1 ≠ τ.1 → pt.1.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → pt.1.2 ≠ 0)) :
    let W' : Set ((ℂ × ℂ) × ℂ) :=
      {pt | (τ.1 ≠ σ.1 → pt.1.1 ≠ 0) ∧ (τ.2 ≠ σ.2 → pt.1.2 ≠ 0) ∧ (p1p1Coord τ σ pt.1, pt.2) ∈ W}
    IsOpen W' ∧ (∀ pt ∈ W', pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W') ∧
    (∀ pt ∈ W, (p1p1Coord σ τ pt.1, pt.2) ∈ W') ∧ (∀ pt ∈ W', (p1p1Coord τ σ pt.1, pt.2) ∈ W) := by
  dsimp only
  let S : Set ((ℂ × ℂ) × ℂ) := {pt | (τ.1 ≠ σ.1 → pt.1.1 ≠ 0) ∧ (τ.2 ≠ σ.2 → pt.1.2 ≠ 0)}
  have hSO : IsOpen S := (by by_cases h : τ.1 = σ.1; simp [h]; simpa [h] using (isOpen_ne (x := (0 : ℂ))).preimage (continuous_fst.comp continuous_fst) : IsOpen {pt : (ℂ × ℂ) × ℂ | τ.1 ≠ σ.1 → pt.1.1 ≠ 0}).inter
    (by by_cases h : τ.2 = σ.2; simp [h]; simpa [h] using (isOpen_ne (x := (0 : ℂ))).preimage (continuous_snd.comp continuous_fst) : IsOpen {pt : (ℂ × ℂ) × ℂ | τ.2 ≠ σ.2 → pt.1.2 ≠ 0})
  have hCont : ContinuousOn (fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord τ σ pt.1, pt.2)) S :=
    fun pt hpt => ((h2b1_p1p1_contAt hpt.1 hpt.2).comp continuous_fst.continuousAt).prodMk continuous_snd.continuousAt |>.continuousWithinAt
  have hEq : {pt : (ℂ × ℂ) × ℂ | (τ.1 ≠ σ.1 → pt.1.1 ≠ 0) ∧ (τ.2 ≠ σ.2 → pt.1.2 ≠ 0) ∧ (p1p1Coord τ σ pt.1, pt.2) ∈ W} =
      S ∩ (fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord τ σ pt.1, pt.2)) ⁻¹' W := by ext pt; simp [S, and_assoc]
  refine ⟨by rw [hEq]; exact hCont.isOpen_inter_preimage hSO hWO,
    fun pt hpt => ⟨(hWC _ hpt.2.2).1, fun c hc => ⟨hpt.1, hpt.2.1, (hWC _ hpt.2.2).2 c hc⟩⟩,
    fun pt hpt => let hi := h2b1_p1p1_inv (hNV pt hpt).1 (hNV pt hpt).2; ⟨hi.2.1, hi.2.2, by simpa [hi.1] using hpt⟩,
    fun _ hpt => hpt.2.2⟩
private lemma h2b1_modAn_mono {d : ℤ} {W W' : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hv : opModIsAnalytic d W v) (hO : IsOpen W') (hC : ∀ pt ∈ W', pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W')
    (hSub : W' ⊆ W) : opModIsAnalytic d W' v := by
  have hSub3 : opModToH3Set W' ⊆ opModToH3Set W := fun qt hqt => hSub hqt
  have hO3 : IsOpen (opModToH3Set W') := by
    have hc : Continuous (fun qt : H3ModPt => ((qt.1 0, qt.1 1), qt.2)) :=
      (((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 1).comp continuous_fst)).prodMk continuous_snd
    exact hO.preimage hc
  refine ⟨fun k hk pt hpt => hv.1 k hk pt (hSub hpt), hO3,
    fun qt hqt c hc => (hC _ hqt).2 c hc, fun qt hqt => (hC _ hqt).1,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hSub3, fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hSub3 hqt) c hc⟩,
    fun K hK hKsub => hv.2.2.2.2.2 K hK (hKsub.trans hSub3)⟩
private lemma h2b1_add_an {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {m1 m2 : OpModSec}
    (h1 : opModIsAnalytic d W m1) (h2 : opModIsAnalytic d W m2) : opModIsAnalytic d W (opModAdd m1 m2) := by
  refine ⟨fun k hk pt hpt => by simp [opModAdd, h1.1 k hk pt hpt, h2.1 k hk pt hpt],
    h1.2.1, h1.2.2.1, h1.2.2.2.1, fun r => ⟨by
        have hEq : h3ModPiece (opModToH3Form d (opModAdd m1 m2)) r =
            fun qt => h3ModPiece (opModToH3Form d m1) r qt + h3ModPiece (opModToH3Form d m2) r qt := rfl
        rw [hEq]; exact (h1.2.2.2.2.1 r).1.add (h2.2.2.2.2.1 r).1,
      fun qt hqt c hc => by
        show opModToH3Form d (opModAdd m1 m2) r qt.1 (c * qt.2) = c ^ (d - ↑r) * opModToH3Form d (opModAdd m1 m2) r qt.1 qt.2
        have e1 := (h1.2.2.2.2.1 r).2 qt hqt c hc; have e2 := (h2.2.2.2.2.1 r).2 qt hqt c hc
        simp only [opModToH3Form, opModAdd, h3ModPiece] at e1 e2 ⊢; rw [e1, e2, mul_add]⟩,
    fun K hK hKsub => by
      rcases h1.2.2.2.2.2 K hK hKsub with ⟨M1, A1, hM1, hA1, hB1⟩
      rcases h2.2.2.2.2.2 K hK hKsub with ⟨M2, A2, hM2, hA2, hB2⟩
      refine ⟨M1 + M2, max A1 A2, add_nonneg hM1 hM2, lt_of_lt_of_le hA1 (le_max_left _ _), fun r qt hqt => ?_⟩
      have b1 := le_trans (hB1 r qt hqt) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA1.le (le_max_left A1 A2) r) hM1) (Nat.cast_nonneg _))
      have b2 := le_trans (hB2 r qt hqt) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA2.le (le_max_right A1 A2) r) hM2) (Nat.cast_nonneg _))
      have hT := le_trans (norm_add_le _ _) (add_le_add b1 b2)
      simpa [opModToH3Form, opModAdd, add_mul] using hT⟩
private lemma h2b1_smul_an {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} (c : ℂ) {v : OpModSec}
    (hv : opModIsAnalytic d W v) : opModIsAnalytic d W (opModSmul c v) := by
  refine ⟨fun k hk pt hpt => by simp [opModSmul, hv.1 k hk pt hpt],
    hv.2.1, hv.2.2.1, hv.2.2.2.1, fun r => ⟨by
        have hEq : h3ModPiece (opModToH3Form d (opModSmul c v)) r =
            fun qt => c * h3ModPiece (opModToH3Form d v) r qt := rfl
        rw [hEq]; exact (analyticOnNhd_const (v := c)).mul (hv.2.2.2.2.1 r).1,
      fun qt hqt s hs => by
        have e := (hv.2.2.2.2.1 r).2 qt hqt s hs
        simp only [opModToH3Form, opModSmul, h3ModPiece] at e ⊢; rw [e]; ring⟩,
    fun K hK hKsub => by
      rcases hv.2.2.2.2.2 K hK hKsub with ⟨M, A, hM, hA, hB⟩
      refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg _) hM, hA, fun r qt hqt => ?_⟩
      simpa [opModToH3Form, opModSmul, norm_mul, mul_assoc] using mul_le_mul_of_nonneg_left (hB r qt hqt) (norm_nonneg c)⟩
private lemma h2b1_flat_of_anc {ι α₀ : Type} [Fintype α₀] {m k : ℕ}
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple (Fin m)} {r : Fin m → ι}
    {old : H4OriginalRootAtEndpointV1 (α := α₀) O 0}
    {N : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k) (fun _ : MPt => O') (fun _ => (0 : MPt))
      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom 0 a)}
    (hRef : IsOpFiniteRefinementV2 O O' r) (hAnc : j6eRefRootSliceAnchoredTo r old N) :
    N.flat 0 ((false, false), false) f1CalibratedConePt = O'.coneFrame 0 := by
  rcases hAnc.2 with ⟨C, _, hA, _, hFl, _⟩
  rw [hFl 0, hA.2.2.2.1 0, hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact old.reference
private lemma h2b1_cone_open {V : Set H3ModQ} (hV : IsOpen V) : IsOpen (h1SymbolCone V) := by
  have hc : Continuous (fun pt : (ℂ × ℂ) × ℂ => (![pt.1.1, pt.1.2] : H3ModQ)) :=
    continuous_pi fun k => by fin_cases k; exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst
  exact (hV.preimage hc).inter (isOpen_ne.preimage continuous_snd)

/-! ### Section 2: Main Theorem (`S_j_6e_h2c1b1_target_bridge_c1m_v1_v1`) -/

theorem S_j_6e_h2c1b1_target_bridge_c1m_v1_v1
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hConjSlit : T_h_4c2c_conj_slit_window_v1)
    (hGluing : T_h_4c2c_fixed_slice_designated_root_gluing_v1)
    (hh2c1b1a : T_j_6e_h2c1b1a_c1m_op_v1) :
    T_j_6e_h2c1b1_target_bridge_c1m_v1 := by
  intro Λ ι₁ ι₂ ι₃ α₁ α₂ α₃ _ _ _ O₁ O₂ O₃ h₁ g₁ h₂ g₂ old₁ old₂ old₃ L₁ L₂
    hO₁ hO₂ hO₃ hh₁ hg₁ hh₂ hg₂ hL₁ hL₂
  rcases hh2c1b1a Λ O₁ O₂ O₃ h₁ g₁ h₂ g₂ old₁ old₂ old₃ L₁ L₂ hO₁ hO₂ hO₃ hh₁ hg₁ hh₂ hg₂ hL₁ hL₂ with
    ⟨mM, O₁_M, O₂_M, q1, q2, c₁_M, c₂_M, kSM, kMM, kTM, Cs_M, Cm_M, Ct_M, h1M0, h2M0, hG1, hG2, hG3⟩
  let m1 : Fin mM → ι₂ := L₁.tgtRef ∘ q1
  let m2 : Fin mM → ι₂ := L₂.srcRef ∘ q2
  rcases hG1 with ⟨hO1M, hO2M, hR1M_L1, hR1M_O, hR2M_L2, hR2M_O, hFull1M_O, hU1M, hU2M, hPh2M, hO2M2, hModNV, hQ1M, hQ2M⟩
  rcases hG2 with ⟨hAncS, hAncM, hAncT, h2Ms, h2Mb, h2Mk, h2MT, h2MF, h2MDtgt, hR2M⟩
  rcases hG3 with ⟨h1Ms, h1Mb, h1Mk, h1MT, h1MF, h1MPhys, h1MSrcCov, h1MTgtCov, h1MF_eq, h1MPh, h1MC1, h1MC2, h1MC3⟩
  let h₁_M := c₁_M.affHom
  have hL1b := hL₁.2.2.2.2.2.2.2.2.2.2; have hL1c := hL1b.2.2.2.2.2.2.2.2.2
  have hL1d := hL1c.2.2.2.2.2.2.2.2.2; have hL1e := hL1d.2.2.2.2.2.2.2.2.2.2
  rcases hL1e.2.2.2.2 with ⟨h1To0, _, hR1To, _⟩
  have h1s : L₁.cTo.spin = 1 := hL1d.2.2.2.2.1
  have hA1 := h2b1_at hO₁; have hA2 := h2b1_at hO₂; have hA1B := h2b1_at hL₁.1; have hA2B := h2b1_at hL₁.2.1
  have hA1M := h2b1_at hO1M; have hA2M := h2b1_at hO2M
  have hAff1To := h2b1_phys_to_aff h1To0 (h1s ▸ hR1To.1)
  have h1MAff := h2b1_phys_to_aff h1M0 (h1Ms ▸ h1MPhys)
  have hPhEq : ∀ a b, ∀ q ∈ opCompDtgt O₁_M O₂_M h₁_M a b,
      opCompPhaseMap L₁.srcObj L₁.cTo.affHom a (q1 b)
        (f1ContactSymplect (O₂.phiY (m2 b) (m1 b)) (O₂.cY (m2 b) (m1 b)) q) =
      opCompPhaseMap O₁_M h₁_M a b q := fun a b q hq => by
    rw [((h1MPh a b).2 q hq), h2b1_symp_id hO₁ (L₁.srcRef a) ((hR1M_O.1 a).2.2 hq.2.2.2)]
  -- Step 1: Module Bridge Helpers
  have hModOv2 : ∀ (i j : ι₂) (pt : (ℂ × ℂ) × ℂ), pt ∈ O₂.modDom 0 i →
      ((O₂.modPatch i).1 ≠ (O₂.modPatch j).1 → pt.1.1 ≠ 0) →
      ((O₂.modPatch i).2 ≠ (O₂.modPatch j).2 → pt.1.2 ≠ 0) →
      AtlasInChart O₂.OY (O₂.Q 0 (O₂.modPatch i).1 (O₂.modPatch i).2 pt.1) j →
      f1ContactToPhase (atlasCoord O₂.phiY (O₂.Q 0 (O₂.modPatch i).1 (O₂.modPatch i).2 pt.1) i) pt.2 ∈ O₂.OOp i j →
      pt ∈ opModDomOv O₂ 0 i j ∧ (p1p1Coord (O₂.modPatch i) (O₂.modPatch j) pt.1, pt.2) ∈ opModDomOv O₂ 0 j i := by
    intro i j pt hDom h1 h2 hInJ hOOp
    have hD := ((h2b1_mod0 hO₂).2.1 i pt.1 pt.2).mp hDom
    have hInJp := (h2b1_same_trans hA2 (h2b1_same_symm hA2 (h2b1_Q_patch hO₂ h1 h2)) (h2b1_in_coord hInJ)).1
    have hDomJ : (p1p1Coord (O₂.modPatch i) (O₂.modPatch j) pt.1, pt.2) ∈ O₂.modDom 0 j := ((h2b1_mod0 hO₂).2.1 j _ pt.2).mpr ⟨hD.1, hInJp⟩
    have hi := h2b1_p1p1_inv h1 h2
    have hSameC := h2b1_same_trans hA2 (h2b1_same_symm hA2 (h2b1_in_coord hD.2))
      (h2b1_same_trans hA2 (h2b1_Q_patch hO₂ h1 h2) (h2b1_in_coord hInJp))
    have hcNz := h2b1_cY_ne_zero hO₂ i j _ hSameC.1
    have hSymp := (hO₂.2.2.2.2.2.1 i j).2 hOOp; unfold f1ContactSymplect at hSymp
    rw [h2b1_p2c_c2p _ hD.1, hSameC.2] at hSymp
    have hOOpJ : f1ContactToPhase (atlasCoord O₂.phiY (O₂.Q 0 (O₂.modPatch j).1 (O₂.modPatch j).2 (p1p1Coord (O₂.modPatch i) (O₂.modPatch j) pt.1)) j) pt.2 ∈ O₂.OOp j i := by
      rw [h2b1_c2p_scale _ pt.2 hcNz]; exact (hO₂.1.2.1 j i).2.1 _ hSymp _ hcNz
    exact ⟨⟨hDom, h1, h2, hD.2, hInJ, hOOp, hDomJ⟩,
      ⟨hDomJ, hi.2.1, hi.2.2, hInJp, (h2b1_same_trans hA2 (h2b1_same_symm hA2 (h2b1_Q_patch hO₂ h1 h2)) (h2b1_in_coord hD.2)).1, hOOpJ, by simpa [hi.1] using hDom⟩⟩
  have hMapBridge : ∀ a b q1' q2', AtlasMapsTo O₁_M.OY O₁_M.phiY O₂_M.OY O₂_M.phiY h₁_M.Vsrc h₁_M.f
      (O₁_M.Q 0 (O₁_M.modPatch a).1 (O₁_M.modPatch a).2 q1') (O₂_M.Q (h₁_M.base 0) (O₂_M.modPatch b).1 (O₂_M.modPatch b).2 q2') →
      AtlasInChart O₁_M.OY (O₁_M.Q 0 (O₁_M.modPatch a).1 (O₁_M.modPatch a).2 q1') a →
      AtlasInChart O₂_M.OY (O₂_M.Q 0 (O₂_M.modPatch b).1 (O₂_M.modPatch b).2 q2') b →
      ((O₂.modPatch (m2 b)).1 ≠ (O₂.modPatch (m1 b)).1 → q2'.1 ≠ 0) →
      ((O₂.modPatch (m2 b)).2 ≠ (O₂.modPatch (m1 b)).2 → q2'.2 ≠ 0) →
      AtlasMapsTo L₁.srcObj.OY L₁.srcObj.phiY L₁.tgtObj.OY L₁.tgtObj.phiY L₁.cTo.affHom.Vsrc L₁.cTo.affHom.f
        (L₁.srcObj.Q 0 (L₁.srcObj.modPatch a).1 (L₁.srcObj.modPatch a).2 q1')
        (L₁.tgtObj.Q (L₁.cTo.affHom.base 0) (L₁.tgtObj.modPatch (q1 b)).1 (L₁.tgtObj.modPatch (q1 b)).2
          (p1p1Coord (O₂.modPatch (m2 b)) (O₂.modPatch (m1 b)) q2')) := by
    intro a b q1' q2' hM hIn1 hIn2 hnv1 hnv2
    have hMP1 : L₁.tgtObj.modPatch (q1 b) = O₂.modPatch (m1 b) := (hL₁.2.2.2.1.1 (q1 b)).1
    have hMP2 : O₂_M.modPatch b = O₂.modPatch (m2 b) := (hR2M_O.1 b).1
    have hMPs : O₁_M.modPatch a = L₁.srcObj.modPatch a := (hR1M_L1.1 a).1
    rw [h1M0] at hM; rw [h1To0]
    let y1 := atlasCoord O₁_M.phiY (O₁_M.Q 0 (O₁_M.modPatch a).1 (O₁_M.modPatch a).2 q1') a
    let y2M := atlasCoord O₂_M.phiY (O₂_M.Q 0 (O₂_M.modPatch b).1 (O₂_M.modPatch b).2 q2') b
    have hy1V : y1 ∈ h₁_M.Vsrc a := h1MSrcCov _ _ _ _ hIn1
    have hInF : AtlasSame O₂_M.OY O₂_M.phiY (h₁_M.f (a, y1)) (b, y2M) := by
      rcases hM with ⟨p0, hp0S, hp0V, hp0F⟩
      exact h2b1_same_trans hA2M (h1MAff.2.2.2.2.2.1.1 _ p0 hy1V hp0V (h2b1_same_trans hA1M (h2b1_same_symm hA1M (h2b1_in_coord hIn1)) hp0S))
        (h2b1_same_trans hA2M hp0F (h2b1_in_coord hIn2))
    have hS1 : AtlasSame L₁.srcObj.OY L₁.srcObj.phiY (L₁.srcObj.Q 0 (L₁.srcObj.modPatch a).1 (L₁.srcObj.modPatch a).2 q1') (a, y1) := by
      rw [← hMPs]; exact h2b1_same_symm hA1B (((h2b1_ref_Q hR1M_L1).self_of_nhds _ _ _).2 a hIn1).1
    have hInB2 : AtlasInChart L₁.tgtObj.OY (L₁.tgtObj.Q 0 (O₂.modPatch (m1 b)).1 (O₂.modPatch (m1 b)).2 (p1p1Coord (O₂.modPatch (m2 b)) (O₂.modPatch (m1 b)) q2')) (q1 b) :=
      hQ2M _ _ _ b (h2b1_same_trans hA2M (h2b1_same_symm hA2M (by rw [← hMP2]; exact h2b1_Q_patch hO2M (by rwa [hMP2]) (by rwa [hMP2]))) (h2b1_in_coord hIn2)).1
    have hS2 : AtlasSame O₂.OY O₂.phiY (m2 b, y2M)
        (m1 b, atlasCoord L₁.tgtObj.phiY (L₁.tgtObj.Q 0 (O₂.modPatch (m1 b)).1 (O₂.modPatch (m1 b)).2 (p1p1Coord (O₂.modPatch (m2 b)) (O₂.modPatch (m1 b)) q2')) (q1 b)) :=
      h2b1_same_trans hA2 (((h2b1_ref_Q hR2M_O).self_of_nhds _ _ _).2 b hIn2).1
        (h2b1_same_trans hA2 (by rw [hMP2]; exact h2b1_Q_patch hO₂ hnv1 hnv2) (h2b1_same_symm hA2 (((h2b1_ref_Q hL₁.2.2.2.1).self_of_nhds _ _ _).2 (q1 b) hInB2).1))
    -- Use h1MPh at q0 := f1ContactToPhase y2M 1 to deduce AtlasMapsTo ... fInv (q1 b, y2Q) (a, y1)
    let q0 : F1PhasePt := f1ContactToPhase y2M 1
    have hIn2_0 : AtlasInChart O₂_M.OY (O₂_M.Q (h₁_M.base 0) (O₂_M.modPatch b).1 (O₂_M.modPatch b).2 q2') b := by rwa [h1M0]
    have hTgt0 := h1MTgtCov _ _ _ b hIn2_0; rw [h1M0] at hTgt0
    have hInvEq : AtlasSame O₁_M.OY O₁_M.phiY (h₁_M.fInv (b, y2M)) (a, y1) := by
      have hM0 : AtlasMapsTo O₁_M.OY O₁_M.phiY O₂_M.OY O₂_M.phiY h₁_M.Vsrc h₁_M.f (a, y1) (b, y2M) :=
        ⟨(a, y1), h2b1_same_refl hA1M ((h1MAff.2.2.2.1.1 a).2 hy1V), hy1V, hInF⟩
      rcases h1MAff.2.2.2.2.2.2.2.1 _ _ hM0 with ⟨p0, hp0S, hp0V, hp0F⟩
      exact h2b1_same_trans hA1M (h1MAff.2.2.2.2.2.2.1.1 (b, y2M) p0 hTgt0.1 hp0V hp0S) hp0F
    have hInvC : atlasCoord O₁_M.phiY (h₁_M.fInv (b, y2M)) a = y1 := hInvEq.2
    have hu1 : h₁_M.unit a b y1 ≠ 0 := (h1MAff.2.2.2.2.2.2.2.2.2.2.1 a y1 b hy1V hInF.1).1
    have hq0Dtgt : q0 ∈ opCompDtgt O₁_M O₂_M h₁_M a b := by
      refine ⟨hTgt0.2 1 one_ne_zero, by rw [h2b1_p2c_c2p y2M one_ne_zero]; exact hTgt0.1,
        by rw [h2b1_p2c_c2p y2M one_ne_zero]; exact hInvEq.1, ?_⟩
      unfold opCompPhaseMap; dsimp only [q0]; rw [h2b1_p2c_c2p y2M one_ne_zero, hInvC]
      change f1ContactToPhase y1 (h₁_M.unit a b y1 * 1) ∈ O₁_M.UOp a
      have hM1 : (q1', h₁_M.unit a b y1 * 1) ∈ O₁_M.modDom 0 a :=
        ((h2b1_mod0 hO1M).2.1 a q1' (h₁_M.unit a b y1 * 1)).mpr ⟨mul_ne_zero hu1 one_ne_zero, hIn1⟩
      exact (h2b1_mod0 hO1M).2.2.1 a _ hM1
    let q0' : F1PhasePt := f1ContactSymplect (O₂.phiY (m2 b) (m1 b)) (O₂.cY (m2 b) (m1 b)) q0
    have hq0'Dtgt : q0' ∈ opCompDtgt L₁.srcObj L₁.tgtObj L₁.cTo.affHom a (q1 b) := (h1MPh a b).1 hq0Dtgt
    have hcNz2 : O₂.cY (m2 b) (m1 b) y2M ≠ 0 := h2b1_cY_ne_zero hO₂ _ _ _ hS2.1
    have hp2c_q0' : f1PhaseToContact q0' = atlasCoord L₁.tgtObj.phiY (L₁.tgtObj.Q 0 (O₂.modPatch (m1 b)).1 (O₂.modPatch (m1 b)).2 (p1p1Coord (O₂.modPatch (m2 b)) (O₂.modPatch (m1 b)) q2')) (q1 b) := by
      unfold q0' f1ContactSymplect; dsimp only [q0]
      rw [h2b1_p2c_c2p y2M one_ne_zero]
      change f1PhaseToContact (f1ContactToPhase (O₂.phiY (m2 b) (m1 b) y2M) ((O₂.cY (m2 b) (m1 b) y2M)⁻¹ * 1)) = _
      rw [h2b1_p2c_c2p _ (mul_ne_zero (inv_ne_zero hcNz2) one_ne_zero), hS2.2]
    have hEqP : atlasCoord L₁.srcObj.phiY (L₁.cTo.affHom.fInv (q1 b, f1PhaseToContact q0')) a = y1 := by
      have hPh := (h1MPh a b).2 q0 hq0Dtgt
      rw [h2b1_symp_id hO₁ (L₁.srcRef a) ((hR1M_O.1 a).2.2 hq0Dtgt.2.2.2)] at hPh
      have h1 := congrArg f1PhaseToContact hPh
      have hL0 : L₁.cTo.affHom.unit a (q1 b) (atlasCoord L₁.srcObj.phiY (L₁.cTo.affHom.fInv (q1 b, f1PhaseToContact q0')) a) * q0'.2 0 ≠ 0 :=
        (hL₁.1.2.2.2.2.1 a).1 hq0'Dtgt.2.2.2
      have hR0 : h₁_M.unit a b (atlasCoord O₁_M.phiY (h₁_M.fInv (b, f1PhaseToContact q0)) a) * q0.2 0 ≠ 0 :=
        (hO1M.2.2.2.2.1 a).1 hq0Dtgt.2.2.2
      unfold opCompPhaseMap at h1
      rw [h2b1_p2c_c2p _ hL0, h2b1_p2c_c2p _ hR0] at h1
      dsimp only [q0] at h1; rw [h2b1_p2c_c2p y2M one_ne_zero, hInvC] at h1
      exact h1
    have hInvM : AtlasMapsTo L₁.tgtObj.OY L₁.tgtObj.phiY L₁.srcObj.OY L₁.srcObj.phiY L₁.cTo.affHom.Vtgt L₁.cTo.affHom.fInv
        (q1 b, f1PhaseToContact q0') (a, y1) :=
      ⟨(q1 b, f1PhaseToContact q0'), h2b1_same_refl hA2B ((hAff1To.2.2.2.2.1.1 (q1 b)).2 hq0'Dtgt.2.1),
        hq0'Dtgt.2.1, ⟨hq0'Dtgt.2.2.1, hEqP⟩⟩
    rcases hAff1To.2.2.2.2.2.2.2.2.1 _ _ hInvM with ⟨p1, hp1S, hp1V, hp1F⟩
    exact ⟨p1, h2b1_same_trans hA1B hS1 hp1S, hp1V, by rw [hMP1]; exact h2b1_same_trans hA2B hp1F (hp2c_q0' ▸ h2b1_same_symm hA2B (h2b1_in_coord hInB2))⟩
  have hDsrcM_any : ∀ a b pt, pt ∈ opCompModDsrc O₁_M O₂_M h₁_M a b → pt ∈ opCompModDsrc L₁.srcObj L₁.tgtObj L₁.cTo.affHom a (q1 b) := by
    intro a b pt hD
    have hMPs : O₁_M.modPatch a = L₁.srcObj.modPatch a := (hR1M_L1.1 a).1
    have hDom := ((h2b1_ref_mod hR1M_L1).self_of_nhds).1 a hD.1
    have hIn := (h2b1_same_symm hA1B (((h2b1_ref_Q hR1M_L1).self_of_nhds _ _ _).2 a hD.2.1).1).1
    have hEqY : atlasCoord L₁.srcObj.phiY (L₁.srcObj.Q 0 (L₁.srcObj.modPatch a).1 (L₁.srcObj.modPatch a).2 pt.1) a =
        atlasCoord O₁_M.phiY (O₁_M.Q 0 (O₁_M.modPatch a).1 (O₁_M.modPatch a).2 pt.1) a := by
      rw [← hMPs]; exact (h2b1_same_symm hA1B (((h2b1_ref_Q hR1M_L1).self_of_nhds _ _ _).2 a hD.2.1).1).2
    have hF := h1MF_eq a b _ hD.2.2.1 hD.2.2.2.1
    have hId1 : O₁.phiY (L₁.srcRef a) (L₁.srcRef a) _ = _ := (hA1.2.2.1 _).2 _ ((hR1M_O.1 a).2.1 ((h1MAff.2.2.2.1.1 a).2 hD.2.2.1))
    have hMemV : atlasCoord L₁.srcObj.phiY (L₁.srcObj.Q 0 (L₁.srcObj.modPatch a).1 (L₁.srcObj.modPatch a).2 pt.1) a ∈ L₁.cTo.affHom.Vsrc a := by
      rw [hEqY, ← hId1]; exact ((hU1M a).2 ((h1MAff.2.2.2.1.1 a).2 hD.2.2.1)).2
    have hDt := (h1MPh a b).1 hD.2.2.2.2; unfold f1ContactSymplect at hDt
    have hc1 : O₁.cY (L₁.srcRef a) (L₁.srcRef a) (atlasCoord O₁_M.phiY (O₁_M.Q 0 (O₁_M.modPatch a).1 (O₁_M.modPatch a).2 pt.1) a) = 1 :=
      (h2b1_cal hO₁).1.2.1.1.2.1 _ _ ((hR1M_O.1 a).2.1 ((h1MAff.2.2.2.1.1 a).2 hD.2.2.1))
    have hU := hF.2.2; rw [hId1, hc1, mul_one] at hU
    have hpt2 := (((h2b1_mod0 hO1M).2.1 a pt.1 pt.2).mp hD.1).1
    have hu1 := (h1MAff.2.2.2.2.2.2.2.2.2.2.1 a _ b hD.2.2.1 hD.2.2.2.1).1
    rw [h2b1_p2c_c2p _ (mul_ne_zero (inv_ne_zero hu1) hpt2)] at hDt
    have hPhi := hF.2.1; rw [hId1] at hPhi
    let y1 := atlasCoord O₁_M.phiY (O₁_M.Q 0 (O₁_M.modPatch a).1 (O₁_M.modPatch a).2 pt.1) a
    let y2M := atlasCoord O₂_M.phiY (h₁_M.f (a, y1)) b
    let y2B := atlasCoord L₁.tgtObj.phiY (L₁.cTo.affHom.f (a, y1)) (q1 b)
    have hMem2 : y2M ∈ O₂.OY (m2 b) (m1 b) := (hU2M b).1 ((hA2M.2.1 b _).2 (hA2M.2.2.2.2.1 _ b hD.2.2.2.1))
    have hcNz2 : O₂.cY (m2 b) (m1 b) y2M ≠ 0 := h2b1_cY_ne_zero hO₂ _ _ _ hMem2
    have hInvEq : AtlasSame O₁_M.OY O₁_M.phiY (h₁_M.fInv (b, y2M)) (a, y1) := by
      rcases h1MAff.2.2.2.2.2.2.2.1 _ _ ⟨(a, y1), h2b1_same_refl hA1M ((h1MAff.2.2.2.1.1 a).2 hD.2.2.1), hD.2.2.1, h2b1_in_coord hD.2.2.2.1⟩ with ⟨p0, hp0S, hp0V, hp0F⟩
      exact h2b1_same_trans hA1M (h1MAff.2.2.2.2.2.2.1.1 (b, y2M) p0 (by have h := hD.2.2.2.2.2.1; rwa [h2b1_p2c_c2p _ (mul_ne_zero (inv_ne_zero hu1) hpt2)] at h) hp0V hp0S) hp0F
    have hInv2 : O₂.phiY (m2 b) (m1 b) y2M = y2B := by
      let q0 := f1ContactToPhase y2M ((h₁_M.unit a b y1)⁻¹ * pt.2)
      let q0' := f1ContactSymplect (O₂.phiY (m2 b) (m1 b)) (O₂.cY (m2 b) (m1 b)) q0
      have hPh := (h1MPh a b).2 q0 hD.2.2.2.2
      rw [h2b1_symp_id hO₁ (L₁.srcRef a) ((hR1M_O.1 a).2.2 hD.2.2.2.2.2.2.2)] at hPh
      have h1 := congrArg f1PhaseToContact hPh
      have hL0 : L₁.cTo.affHom.unit a (q1 b) (atlasCoord L₁.srcObj.phiY (L₁.cTo.affHom.fInv (q1 b, f1PhaseToContact q0')) a) * q0'.2 0 ≠ 0 := (hL₁.1.2.2.2.2.1 a).1 ((h1MPh a b).1 hD.2.2.2.2).2.2.2
      have hR0 : h₁_M.unit a b (atlasCoord O₁_M.phiY (h₁_M.fInv (b, f1PhaseToContact q0)) a) * q0.2 0 ≠ 0 := (hO1M.2.2.2.2.1 a).1 hD.2.2.2.2.2.2.2
      have hP2cS : f1PhaseToContact q0' = O₂.phiY (m2 b) (m1 b) y2M := by
        unfold q0' f1ContactSymplect; rw [h2b1_p2c_c2p y2M (mul_ne_zero (inv_ne_zero hu1) hpt2)]
        exact h2b1_p2c_c2p _ (mul_ne_zero (inv_ne_zero hcNz2) (mul_ne_zero (inv_ne_zero hu1) hpt2))
      unfold opCompPhaseMap at h1; rw [h2b1_p2c_c2p _ hL0, h2b1_p2c_c2p _ hR0, hP2cS, h2b1_p2c_c2p y2M (mul_ne_zero (inv_ne_zero hu1) hpt2)] at h1
      have hInvC : atlasCoord O₁_M.phiY (h₁_M.fInv (b, y2M)) a = y1 := hInvEq.2; rw [hInvC] at h1
      have hDt21 : O₂.phiY (m2 b) (m1 b) y2M ∈ L₁.cTo.affHom.Vtgt (q1 b) := by have h := ((h1MPh a b).1 hD.2.2.2.2).2.1; rwa [hP2cS] at h
      have hDt221 : AtlasInChart L₁.srcObj.OY (L₁.cTo.affHom.fInv (q1 b, O₂.phiY (m2 b) (m1 b) y2M)) a := by have h := ((h1MPh a b).1 hD.2.2.2.2).2.2.1; rwa [hP2cS] at h
      rcases hAff1To.2.2.2.2.2.2.2.2.1 (a, y1) (q1 b, O₂.phiY (m2 b) (m1 b) y2M) ⟨(q1 b, O₂.phiY (m2 b) (m1 b) y2M), h2b1_same_refl hA2B ((hAff1To.2.2.2.2.1.1 (q1 b)).2 hDt21), hDt21, ⟨hDt221, h1⟩⟩ with ⟨p1, hp1S, hp1V, hp1F⟩
      have hSameF := h2b1_same_trans hA2B (hAff1To.2.2.2.2.2.1.1 (a, y1) p1 (by dsimp only [y1]; rw [← hEqY]; exact hMemV) hp1V hp1S) hp1F
      exact ((hA2B.2.2.1 (q1 b)).2 _ ((hAff1To.2.2.2.2.1.1 (q1 b)).2 hDt21)).symm.trans
        (h2b1_same_symm hA2B (h2b1_same_trans hA2B (h2b1_same_symm hA2B (h2b1_in_coord (by have h := hF.1; rw [hId1] at h; exact h))) hSameF)).2
    rw [hInv2] at hDt
    have hMem2B : y2B ∈ O₂.OY (m1 b) (m2 b) := hInv2 ▸ hA2.2.2.2.2.1 (m2 b) (m1 b) hMem2
    have hMem2' : O₂.phiY (m1 b) (m2 b) y2B ∈ O₂.OY (m2 b) (m1 b) := by rw [← hPhi]; exact hMem2
    have hC1 := (h2b1_cal hO₂).1.2.1.1.2.2 (m1 b) (m2 b) (m1 b) y2B hMem2B hMem2'
    have h1 := (h2b1_cal hO₂).1.2.1.1.2.1 (m1 b) y2B ((hA2.2.1 _ _).2 hMem2B)
    dsimp only [opToCalibratedAffine] at hC1 h1; rw [← hPhi, h1] at hC1
    have hC2 : (O₂.cY (m2 b) (m1 b) y2M)⁻¹ * (O₂.cY (m1 b) (m2 b) y2B)⁻¹ = 1 := by rw [← mul_inv, hC1, inv_one]
    have hSc : (L₁.cTo.affHom.unit a (q1 b) (atlasCoord L₁.srcObj.phiY (L₁.srcObj.Q 0 (L₁.srcObj.modPatch a).1 (L₁.srcObj.modPatch a).2 pt.1) a))⁻¹ * pt.2 =
        (O₂.cY (m2 b) (m1 b) y2M)⁻¹ * ((h₁_M.unit a b y1)⁻¹ * pt.2) := by
      rw [hEqY, hU, mul_inv]; calc _ = 1 * (L₁.cTo.affHom.unit a (q1 b) y1)⁻¹ * pt.2 := by ring
        _ = _ := by rw [← hC2]; ring
    exact ⟨hDom, by rwa [← hMPs], hMemV, by rw [hEqY]; exact hId1 ▸ hF.1, by rw [hSc, hEqY]; exact hDt⟩
  have hDtgtM_any : ∀ a b pt', pt' ∈ opCompModDtgt O₁_M O₂_M h₁_M a b →
      ((O₂.modPatch (m2 b)).1 ≠ (O₂.modPatch (m1 b)).1 → pt'.1.1 ≠ 0) ∧
      ((O₂.modPatch (m2 b)).2 ≠ (O₂.modPatch (m1 b)).2 → pt'.1.2 ≠ 0) ∧
      (p1p1Coord (O₂.modPatch (m2 b)) (O₂.modPatch (m1 b)) pt'.1, pt'.2) ∈ opCompModDtgt L₁.srcObj L₁.tgtObj L₁.cTo.affHom a (q1 b) ∧
      pt' ∈ opModDomOv O₂ 0 (m2 b) (m1 b) ∧ (p1p1Coord (O₂.modPatch (m2 b)) (O₂.modPatch (m1 b)) pt'.1, pt'.2) ∈ opModDomOv O₂ 0 (m1 b) (m2 b) := by
    intro a b pt' hD
    have hMP1 : L₁.tgtObj.modPatch (q1 b) = O₂.modPatch (m1 b) := (hL₁.2.2.2.1.1 (q1 b)).1
    have hMP2 : O₂_M.modPatch b = O₂.modPatch (m2 b) := (hR2M_O.1 b).1
    have hDomM : pt' ∈ O₂_M.modDom 0 b := h1M0 ▸ hD.1
    have hnv : ((O₂.modPatch (m2 b)).1 ≠ (O₂.modPatch (m1 b)).1 → pt'.1.1 ≠ 0) ∧ ((O₂.modPatch (m2 b)).2 ≠ (O₂.modPatch (m1 b)).2 → pt'.1.2 ≠ 0) := by
      have h := hModNV b pt' hDomM; rwa [hMP1, hMP2] at h
    have hpt2 := (((h2b1_mod0 hO2M).2.1 b pt'.1 pt'.2).mp hDomM).1
    have hIn2M := (((h2b1_mod0 hO2M).2.1 b pt'.1 pt'.2).mp hDomM).2
    have hDom2 := ((h2b1_ref_mod hR2M_O).self_of_nhds).1 b hDomM
    have hIn1M := hQ2M (O₂.modPatch (m2 b)).1 (O₂.modPatch (m2 b)).2 pt'.1 b (by rw [← hMP2]; exact hIn2M)
    have hIn1_O2 := (h2b1_same_symm hA2 (((h2b1_ref_Q hL₁.2.2.2.1).self_of_nhds _ _ _).2 (q1 b) hIn1M).1).1
    have hEq2 : atlasCoord O₂.phiY (O₂.Q 0 (O₂_M.modPatch b).1 (O₂_M.modPatch b).2 pt'.1) (m2 b) =
        atlasCoord O₂_M.phiY (O₂_M.Q 0 (O₂_M.modPatch b).1 (O₂_M.modPatch b).2 pt'.1) b :=
      h2b1_ref_coord hO₂ hR2M_O b hIn2M
    have hPtOOp : f1ContactToPhase (atlasCoord O₂.phiY (O₂.Q 0 (O₂.modPatch (m2 b)).1 (O₂.modPatch (m2 b)).2 pt'.1) (m2 b)) pt'.2 ∈ O₂.OOp (m2 b) (m1 b) := by
      have hL := (h2b1_mod0 hO2M).2.2.1 b pt' hDomM; rw [← hEq2, hMP2] at hL; exact (hPh2M b).1 hL
    have hOv := hModOv2 (m2 b) (m1 b) pt' hDom2 hnv.1 hnv.2 hIn1_O2 hPtOOp
    have hIn1p : AtlasInChart L₁.tgtObj.OY (L₁.tgtObj.Q 0 (O₂.modPatch (m1 b)).1 (O₂.modPatch (m1 b)).2 (p1p1Coord (O₂.modPatch (m2 b)) (O₂.modPatch (m1 b)) pt'.1)) (q1 b) :=
      hQ2M (O₂.modPatch (m1 b)).1 (O₂.modPatch (m1 b)).2 (p1p1Coord (O₂.modPatch (m2 b)) (O₂.modPatch (m1 b)) pt'.1) b
        (by rw [← hMP2]; exact (h2b1_same_trans hA2M (h2b1_same_symm hA2M (h2b1_Q_patch hO2M (σ := O₂_M.modPatch b) (τ := O₂.modPatch (m1 b)) (by rw [hMP2]; exact hnv.1) (by rw [hMP2]; exact hnv.2))) (h2b1_in_coord hIn2M)).1)
    have hIn1p' : AtlasInChart L₁.tgtObj.OY (L₁.tgtObj.Q 0 (L₁.tgtObj.modPatch (q1 b)).1 (L₁.tgtObj.modPatch (q1 b)).2 (p1p1Coord (O₂.modPatch (m2 b)) (O₂.modPatch (m1 b)) pt'.1)) (q1 b) := by
      rw [hMP1]; exact hIn1p
    have hDom1 : (p1p1Coord (O₂.modPatch (m2 b)) (O₂.modPatch (m1 b)) pt'.1, pt'.2) ∈ L₁.tgtObj.modDom (L₁.cTo.affHom.base 0) (q1 b) := by
      rw [h1To0]; exact ((h2b1_mod0 hL₁.2.1).2.1 (q1 b) _ pt'.2).mpr ⟨hpt2, hIn1p'⟩
    have hEq1 : atlasCoord O₂.phiY (O₂.Q 0 (L₁.tgtObj.modPatch (q1 b)).1 (L₁.tgtObj.modPatch (q1 b)).2 (p1p1Coord (O₂.modPatch (m2 b)) (O₂.modPatch (m1 b)) pt'.1)) (m1 b) =
        atlasCoord L₁.tgtObj.phiY (L₁.tgtObj.Q 0 (L₁.tgtObj.modPatch (q1 b)).1 (L₁.tgtObj.modPatch (q1 b)).2 (p1p1Coord (O₂.modPatch (m2 b)) (O₂.modPatch (m1 b)) pt'.1)) (q1 b) :=
      h2b1_ref_coord hO₂ hL₁.2.2.2.1 (q1 b) hIn1p'
    have hSameC := h2b1_same_trans hA2 (h2b1_same_symm hA2 (h2b1_in_coord hOv.1.2.2.2.1))
      (h2b1_same_trans hA2 (h2b1_Q_patch hO₂ hnv.1 hnv.2) (h2b1_in_coord hOv.2.2.2.2.1))
    have hSameC2 : O₂.phiY (m2 b) (m1 b) (atlasCoord O₂.phiY (O₂.Q 0 (O₂.modPatch (m2 b)).1 (O₂.modPatch (m2 b)).2 pt'.1) (m2 b)) =
        atlasCoord O₂.phiY (O₂.Q 0 (O₂.modPatch (m1 b)).1 (O₂.modPatch (m1 b)).2 (p1p1Coord (O₂.modPatch (m2 b)) (O₂.modPatch (m1 b)) pt'.1)) (m1 b) := hSameC.2
    have hcNz := h2b1_cY_ne_zero hO₂ (m2 b) (m1 b) _ hSameC.1
    have hDt := (h1MPh a b).1 hD.2.2; unfold f1ContactSymplect at hDt
    rw [h2b1_p2c_c2p _ hpt2, h1M0, ← hEq2, hMP2] at hDt
    have hDtS : f1ContactToPhase (atlasCoord L₁.tgtObj.phiY (L₁.tgtObj.Q (L₁.cTo.affHom.base 0) (L₁.tgtObj.modPatch (q1 b)).1 (L₁.tgtObj.modPatch (q1 b)).2 (p1p1Coord (O₂.modPatch (m2 b)) (O₂.modPatch (m1 b)) pt'.1)) (q1 b)) pt'.2 ∈
        opCompDtgt L₁.srcObj L₁.tgtObj L₁.cTo.affHom a (q1 b) := by
      rw [h1To0, ← hEq1, hMP1, ← hSameC2, h2b1_c2p_scale _ pt'.2 hcNz]
      exact ⟨(hL₁.2.1.1.1 (q1 b)).2 _ hDt.1 _ hcNz, by rw [h2b1_p2c_scale _ hcNz]; exact hDt.2.1,
        by rw [h2b1_p2c_scale _ hcNz]; exact hDt.2.2.1, by rw [h2b1_opPh_scale _ _ _ _ _ hcNz]; exact (hL₁.1.1.1 a).2 _ hDt.2.2.2 _ hcNz⟩
    exact ⟨hnv.1, hnv.2, ⟨hDom1, by rw [h1To0, hMP1]; exact hIn1p, hDtS⟩, hOv.1, hOv.2⟩
  have hModPush : ∀ a b Ws Wt, OpCompModPair O₁_M O₂_M h₁_M a b Ws Wt →
      let Wm : Set ((ℂ × ℂ) × ℂ) := {pt | ((O₂.modPatch (m1 b)).1 ≠ (O₂.modPatch (m2 b)).1 → pt.1.1 ≠ 0) ∧
        ((O₂.modPatch (m1 b)).2 ≠ (O₂.modPatch (m2 b)).2 → pt.1.2 ≠ 0) ∧ (p1p1Coord (O₂.modPatch (m1 b)) (O₂.modPatch (m2 b)) pt.1, pt.2) ∈ Wt}
      OpCompModPair L₁.srcObj L₁.tgtObj L₁.cTo.affHom a (q1 b) Ws Wm ∧
      OpModOvPair O₂ 0 (m2 b) (m1 b) Wm Wt ∧ OpModOvPair O₂ 0 (m1 b) (m2 b) Wt Wm := by
    intro a b Ws Wt hP; dsimp only
    have hPush := h2b1_mod_open_push hP.2.2.2.1 hP.2.2.2.2.1 (fun pt hpt => let h := hDtgtM_any a b pt (hP.2.2.2.2.2.1 hpt).1; ⟨h.1, h.2.1⟩)
    refine ⟨⟨hP.1, hP.2.1, fun pt hpt => by
        rcases (hP.2.2.1 hpt).2 with ⟨q', hq'D, hq'M⟩; have hq'T := hDtgtM_any a b (q', pt.2) hq'D
        exact ⟨hDsrcM_any a b pt (hP.2.2.1 hpt).1, _, hq'T.2.2.1, hMapBridge a b pt.1 q' hq'M (hP.2.2.1 hpt).1.2.1 (h1M0 ▸ hq'D.2.1) hq'T.1 hq'T.2.1⟩,
      hPush.1, hPush.2.1, fun pt hpt => by
        rcases hP.2.2.2.2.2.2 _ hpt.2.2 with ⟨q, hqW, hqM⟩
        have hT := hDtgtM_any a b _ (hP.2.2.2.2.2.1 hpt.2.2).1; have hi := h2b1_p1p1_inv hpt.1 hpt.2.1
        exact ⟨by simpa [hi.1] using hT.2.2.1, q, hDsrcM_any a b _ (hP.2.2.1 hqW).1,
          by simpa [hi.1] using hMapBridge a b q _ hqM (hP.2.2.1 hqW).1.2.1 (h1M0 ▸ (hP.2.2.2.2.2.1 hpt.2.2).1.2.1) hT.1 hT.2.1⟩,
      fun pt hpt => by
        rcases hP.2.2.2.2.2.2 _ hpt.2.2 with ⟨q, hqW, hqM⟩
        have hT := hDtgtM_any a b _ (hP.2.2.2.2.2.1 hpt.2.2).1; have hi := h2b1_p1p1_inv hpt.1 hpt.2.1
        exact ⟨q, hqW, by simpa [hi.1] using hMapBridge a b q _ hqM (hP.2.2.1 hqW).1.2.1 (h1M0 ▸ (hP.2.2.2.2.2.1 hpt.2.2).1.2.1) hT.1 hT.2.1⟩⟩,
      ⟨hPush.1, hPush.2.1, fun pt hpt => by have hi := h2b1_p1p1_inv hpt.1 hpt.2.1; simpa [hi.1] using (hDtgtM_any a b _ (hP.2.2.2.2.2.1 hpt.2.2).1).2.2.2.2,
       hP.2.2.2.1, hP.2.2.2.2.1, fun pt hpt => (hDtgtM_any a b pt (hP.2.2.2.2.2.1 hpt).1).2.2.2.1, hPush.2.2.1⟩,
      ⟨hP.2.2.2.1, hP.2.2.2.2.1, fun pt hpt => (hDtgtM_any a b pt (hP.2.2.2.2.2.1 hpt).1).2.2.2.1,
       hPush.1, hPush.2.1, fun pt hpt => by have hi := h2b1_p1p1_inv hpt.1 hpt.2.1; simpa [hi.1] using (hDtgtM_any a b _ (hP.2.2.2.2.2.1 hpt.2.2).1).2.2.2.2, hPush.2.2.2⟩⟩
  -- Step 2: Glued Rooted Slice Cover via hGluing (used by both Clause 5 and Clause 6b)
  have hStdS : h4RootSliceStandardAtV1 Cs_M := by
    rcases hAncS.2 with ⟨C, oldN, hA, _, _, hSame⟩
    exact hCoverAnc.2.2.2.2.2.1 hO₁ (h2b1_sky0 hO₁) old₁ C hA Cs_M oldN hSame
  have hStdM : h4RootSliceStandardAtV1 (h1M0.symm ▸ Cm_M) := by
    rcases hAncM.2 with ⟨C, oldN, hA, _, _, hSame⟩
    have h0 := hCoverAnc.2.2.2.2.2.1 hO₂ (h2b1_sky0 hO₂) old₂ C hA Cm_M oldN hSame
    have hG : ∀ (y : MPt) (hy : (0 : MPt) = y), h4RootSliceStandardAtV1 (hy ▸ Cm_M) := by rintro _ rfl; exact h0
    exact hG _ h1M0.symm
  have hFlM_1 : (h1M0.symm ▸ Cm_M).flat (h₁_M.base 0) ((false, false), false) f1CalibratedConePt = O₂_M.coneFrame (h₁_M.base 0) := by
    have h0 := h2b1_flat_of_anc hR2M_O hAncM
    have hG : ∀ (y : MPt) (hy : (0 : MPt) = y), (hy ▸ Cm_M).flat y ((false, false), false) f1CalibratedConePt = O₂_M.coneFrame y := by
      rintro _ rfl; exact h0
    exact hG _ h1M0.symm
  have hGlue := hGluing O₁_M O₂_M h₁_M 1 c₁_M.kOp hO1M hO2M (h1Ms ▸ h1MPhys) h1MC1 h1MAff.1.continuousAt
    h1MAff.2.2.2.2.2.2.2.2.2.2.2.2 (h2b1_sky0 hO₁ |> fun _ => h2b1_sky0 hO1M) (h1M0.symm ▸ h2b1_sky0 hO2M)
    (h2b1_id_cover hO1M h1MSrcCov) (h1M0.symm ▸ h2b1_id_cover hO2M (fun a b z j hj =>
      Eq.mp (congrArg (fun y => atlasCoord O₂_M.phiY (O₂_M.Q y a b z) j ∈ h₁_M.Vtgt j) h1M0)
        (h1MTgtCov a b z j (Eq.mpr (congrArg (fun y => AtlasInChart O₂_M.OY (O₂_M.Q y a b z) j) h1M0) hj)).1))
    c₁_M.TOp (fun a1 a2 b1 b2 => let h := h1MC2 a1 a2 b1 b2; ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2⟩)
    Cs_M (h1M0.symm ▸ Cm_M) hStdS hStdM (fun _ _ _ hq => hq.1.1) (fun _ _ _ hq => h1M0 ▸ hq.1.1)
    (h2b1_flat_of_anc hR1M_O hAncS) hFlM_1
  rcases hGlue with ⟨cover, _, _, hCovSky, hPtWin, _⟩
  -- Step 3: Clause (4) (4a, 4b, 4c)
  have hC4 : ∀ a b,
      (∀ Ws Wt, OpCompModPair O₁_M O₂_M h₁_M a b Ws Wt →
        (∀ d m1 m2, opModIsAnalytic d Ws m1 → opModIsAnalytic d Ws m2 → opModEqOn Ws m1 m2 → opModEqOn Wt (c₁_M.FMod a b m1) (c₁_M.FMod a b m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d Ws m1 → opModIsAnalytic d Ws m2 → opModEqOn Wt (c₁_M.FMod a b (opModAdd m1 m2)) (opModAdd (c₁_M.FMod a b m1) (c₁_M.FMod a b m2))) ∧
        (∀ d (c : ℂ) v, opModIsAnalytic d Ws v → opModEqOn Wt (c₁_M.FMod a b (opModSmul c v)) (opModSmul c (c₁_M.FMod a b v))) ∧
        (∀ d v, opModIsAnalytic d Ws v → opModIsAnalytic d Wt (c₁_M.FMod a b v))) ∧
      (∃ inv : OpModSec → OpModSec, ∀ Ws Wt, OpCompModBiPair O₁_M O₂_M h₁_M a b Ws Wt →
        (∀ d m1 m2, opModIsAnalytic d Wt m1 → opModIsAnalytic d Wt m2 → opModEqOn Wt m1 m2 → opModEqOn Ws (inv m1) (inv m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d Wt m1 → opModIsAnalytic d Wt m2 → opModEqOn Ws (inv (opModAdd m1 m2)) (opModAdd (inv m1) (inv m2))) ∧
        (∀ d (c : ℂ) v, opModIsAnalytic d Wt v → opModEqOn Ws (inv (opModSmul c v)) (opModSmul c (inv v))) ∧
        (∀ d v, opModIsAnalytic d Wt v → opModIsAnalytic d Ws (inv v)) ∧
        (∀ d v, opModIsAnalytic d Ws v → opModEqOn Ws (inv (c₁_M.FMod a b v)) v) ∧
        (∀ d v, opModIsAnalytic d Wt v → opModEqOn Wt (c₁_M.FMod a b (inv v)) v)) ∧
      (∀ Us Ut Ws Wt, OpCompModPair O₁_M O₂_M h₁_M a b Ws Wt → OpModDomLiftsInto O₁_M 0 a Us Ws → OpModDomLiftsInto O₂_M (h₁_M.base 0) b Ut Wt →
        Ut ⊆ opCompDtgt O₁_M O₂_M h₁_M a b → MapsTo (opCompPhaseMap O₁_M h₁_M a b) Ut Us →
        ∀ m d P v, f1ZIsAnalytic m Us P → opModIsAnalytic d Ws v →
          opModEqOn Wt (c₁_M.FMod a b (O₁_M.modAct 0 a P v)) (O₂_M.modAct (h₁_M.base 0) b (c₁_M.kOp a b P) (c₁_M.FMod a b v))) := by
    intro a b
    have hM2 := h2b1_mod0 hO₂; have hF1 := hR1To.2.2.2.2.2.2.2.1 a (q1 b)
    refine ⟨fun Ws Wt hP => by
        obtain ⟨hPM, hOv1, _⟩ := hModPush a b Ws Wt hP
        have h1 := hF1.1 Ws _ hPM; have h2 := hM2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (m2 b) (m1 b) _ Wt hOv1
        rw [h1MF a b]
        exact ⟨fun d m1 m2 hm1 hm2 heq => h2.1 d _ _ (h1.2.2.2 d m1 hm1) (h1.2.2.2 d m2 hm2) (h1.1 d m1 m2 hm1 hm2 heq),
          fun d m1 m2 hm1 hm2 => h2b1_modEq_trans (h2.1 d _ _ (h1.2.2.2 d _ (h2b1_add_an hm1 hm2)) (h2b1_add_an (h1.2.2.2 d m1 hm1) (h1.2.2.2 d m2 hm2)) (h1.2.1 d m1 m2 hm1 hm2)) (h2.2.1 d _ _ (h1.2.2.2 d m1 hm1) (h1.2.2.2 d m2 hm2)),
          fun d c v hv => h2b1_modEq_trans (h2.1 d _ _ (h1.2.2.2 d _ (h2b1_smul_an c hv)) (h2b1_smul_an c (h1.2.2.2 d v hv)) (h1.2.2.1 d c v hv)) (h2.2.2.1 d c _ (h1.2.2.2 d v hv)),
          fun d v hv => h2.2.2.2 d _ (h1.2.2.2 d v hv)⟩,
      by
        rcases hF1.2.1 with ⟨inv1, hinv1⟩; rcases hM2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (m2 b) (m1 b) with ⟨invT, hinvT⟩
        refine ⟨inv1 ∘ invT, fun Ws Wt hBi => ?_⟩
        obtain ⟨hPM, hOv1, hOv2⟩ := hModPush a b Ws Wt hBi.1
        have hBiM : OpCompModBiPair L₁.srcObj L₁.tgtObj L₁.cTo.affHom a (q1 b) Ws _ := ⟨hPM, fun pt hpt => by
          rcases hBi.2 pt hpt with ⟨q', hq'W, hq'M⟩; have hT := hDtgtM_any a b (q', pt.2) (hBi.1.2.2.2.2.2.1 hq'W).1
          have hi := h2b1_p1p1_inv hT.1 hT.2.1
          exact ⟨p1p1Coord (O₂.modPatch (m2 b)) (O₂.modPatch (m1 b)) q', ⟨hi.2.1, hi.2.2, by dsimp only; rw [hi.1]; exact hq'W⟩, hMapBridge a b pt.1 q' hq'M (hBi.1.2.2.1 hpt).1.2.1 (h1M0 ▸ (hBi.1.2.2.2.2.2.1 hq'W).1.2.1) hT.1 hT.2.1⟩⟩
        have h1 := hinv1 Ws _ hBiM; have h2 := hinvT _ Wt hOv1 hOv2; have hF1a := hF1.1 Ws _ hPM; have hT2a := hM2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (m2 b) (m1 b) _ Wt hOv1
        rw [h1MF a b]
        exact ⟨fun d m1 m2 hm1 hm2 heq => h1.1 d _ _ (h2.2.2.2.1 d m1 hm1) (h2.2.2.2.1 d m2 hm2) (h2.1 d m1 m2 hm1 hm2 heq),
          fun d m1 m2 hm1 hm2 => h2b1_modEq_trans (h1.1 d _ _ (h2.2.2.2.1 d _ (h2b1_add_an hm1 hm2)) (h2b1_add_an (h2.2.2.2.1 d m1 hm1) (h2.2.2.2.1 d m2 hm2)) (h2.2.1 d m1 m2 hm1 hm2)) (h1.2.1 d _ _ (h2.2.2.2.1 d m1 hm1) (h2.2.2.2.1 d m2 hm2)),
          fun d c v hv => h2b1_modEq_trans (h1.1 d _ _ (h2.2.2.2.1 d _ (h2b1_smul_an c hv)) (h2b1_smul_an c (h2.2.2.2.1 d v hv)) (h2.2.2.1 d c v hv)) (h1.2.2.1 d c _ (h2.2.2.2.1 d v hv)),
          fun d v hv => h1.2.2.2.1 d _ (h2.2.2.2.1 d v hv),
          fun d v hv => h2b1_modEq_trans (h1.1 d _ _ (h2.2.2.2.1 d _ (hT2a.2.2.2 d _ (hF1a.2.2.2 d v hv))) (hF1a.2.2.2 d v hv) (h2.2.2.2.2.1 d _ (hF1a.2.2.2 d v hv))) (h1.2.2.2.2.1 d v hv),
          fun d v hv => h2b1_modEq_trans (hT2a.1 d _ _ (hF1a.2.2.2 d _ (h1.2.2.2.1 d _ (h2.2.2.2.1 d v hv))) (h2.2.2.2.1 d v hv) (h1.2.2.2.2.2 d _ (h2.2.2.2.1 d v hv))) (h2.2.2.2.2.2 d v hv)⟩,
      fun Us Ut Ws Wt hP hLs hLt hUtSub hMap m d P v hPAn hv => ?_⟩
    obtain ⟨hPM, hOv1, _⟩ := hModPush a b Ws Wt hP
    let Wm : Set ((ℂ × ℂ) × ℂ) := {pt | ((O₂.modPatch (m1 b)).1 ≠ (O₂.modPatch (m2 b)).1 → pt.1.1 ≠ 0) ∧
      ((O₂.modPatch (m1 b)).2 ≠ (O₂.modPatch (m2 b)).2 → pt.1.2 ≠ 0) ∧ (p1p1Coord (O₂.modPatch (m1 b)) (O₂.modPatch (m2 b)) pt.1, pt.2) ∈ Wt}
    let Um_t : Set F1PhasePt := O₂.OOp (m1 b) (m2 b) ∩ (f1ContactSymplect (O₂.phiY (m1 b) (m2 b)) (O₂.cY (m1 b) (m2 b)) ⁻¹' Ut)
    have hUmtO := (h2b1_symp_contOn hO₂ (m1 b) (m2 b)).isOpen_inter_preimage (hO₂.1.2.1 (m1 b) (m2 b)).1 hLt.1
    have hUmtC : f1IsConic Um_t := fun q hq s hs => ⟨(hO₂.1.2.1 (m1 b) (m2 b)).2.1 q hq.1 s hs,
      by show f1ContactSymplect _ _ (q.1, s • q.2) ∈ Ut; rw [h2b1_symp_scale _ _ q hs]; exact hLt.2.1 _ hq.2 s hs⟩
    have hUmtSub : Um_t ⊆ opCompDtgt L₁.srcObj L₁.tgtObj L₁.cTo.affHom a (q1 b) := fun q hq => by
      rw [← h2b1_symp_inv hO₂ (m1 b) (m2 b) hq.1]; exact (h1MPh a b).1 (hUtSub hq.2)
    have hMapTU : MapsTo (f1ContactSymplect (O₂.phiY (m2 b) (m1 b)) (O₂.cY (m2 b) (m1 b))) Ut Um_t := fun q hq =>
      ⟨(hO₂.2.2.2.2.2.1 (m2 b) (m1 b)).2 ((hPh2M b).1 (hLt.2.2.1 hq)),
       by show f1ContactSymplect _ _ _ ∈ Ut; rw [h2b1_symp_inv hO₂ (m2 b) (m1 b) ((hPh2M b).1 (hLt.2.2.1 hq))]; exact hq⟩
    have hMapMU : MapsTo (opCompPhaseMap L₁.srcObj L₁.cTo.affHom a (q1 b)) Um_t Us := fun q hq => by
      rw [← h2b1_symp_inv hO₂ (m1 b) (m2 b) hq.1, hPhEq a b _ (hUtSub hq.2)]; exact hMap hq.2
    have hLiftM : OpModDomLiftsInto L₁.tgtObj 0 (q1 b) Um_t Wm := ⟨hUmtO, hUmtC, fun _ hq => (hUmtSub hq).1, hPM.2.2.2.1, hPM.2.2.2.2.1, fun _ hpt => h1To0 ▸ (hPM.2.2.2.2.2.1 hpt).1.1, fun pt hpt => by
      have hPtT := hLt.2.2.2.2.2.2 _ hpt.2.2; have hOv := hOv1.2.2.1 hpt
      have hMP1 := (hL₁.2.2.2.1.1 (q1 b)).1; have hMP2 := (hR2M_O.1 b).1
      have hIn1 := (h1To0 ▸ (hPM.2.2.2.2.2.1 hpt).1.2.1); have hIn2 := (h1M0 ▸ (hP.2.2.2.2.2.1 hpt.2.2).1.2.1)
      have hEq1 := h2b1_ref_coord hO₂ hL₁.2.2.2.1 (q1 b) hIn1
      have hEq2 := h2b1_ref_coord hO₂ hR2M_O b hIn2
      have hSameC := h2b1_same_trans hA2 (h2b1_same_symm hA2 (h2b1_in_coord (hOv1.2.2.2.2.2.1 hpt.2.2).2.2.2.1))
        (h2b1_same_trans hA2 (h2b1_same_symm hA2 (h2b1_Q_patch hO₂ hpt.1 hpt.2.1)) (h2b1_in_coord hOv.2.2.2.1))
      have hcNz := h2b1_cY_ne_zero hO₂ (m2 b) (m1 b) _ hSameC.1
      have hSym := hMapTU hPtT.2; unfold f1ContactSymplect at hSym
      rw [h1M0, ← hEq2, hMP2] at hSym; rw [h2b1_p2c_c2p _ (hPM.2.2.2.2.1 pt hpt).1, hSameC.2] at hSym
      exact ⟨hIn1, by rw [← hEq1, hMP1, h2b1_c2p_scale _ pt.2 hcNz]; exact hUmtC _ hSym _ hcNz⟩⟩
    have hLiftO2m : OpModDomLiftsInto O₂ 0 (m1 b) Um_t Wm := ⟨hUmtO, hUmtC, fun _ hq => (hL₁.2.2.2.1.1 (q1 b)).2.2 (hUmtSub hq).1, hPM.2.2.2.1, hPM.2.2.2.2.1, fun _ hpt => (hOv1.2.2.1 hpt).1, fun pt hpt => by
      have h := (hLiftM.2.2.2.2.2.2 pt hpt).2; have hEq := h2b1_ref_coord hO₂ hL₁.2.2.2.1 (q1 b) (h1To0 ▸ (hPM.2.2.2.2.2.1 hpt).1.2.1)
      rw [← hEq, (hL₁.2.2.2.1.1 (q1 b)).1] at h; exact ⟨(hOv1.2.2.1 hpt).2.2.2.1, h⟩⟩
    have hLiftO2t : OpModDomLiftsInto O₂ 0 (m2 b) Ut Wt := ⟨hLt.1, hLt.2.1, hLt.2.2.1.trans (hR2M_O.1 b).2.2, hP.2.2.2.1, hP.2.2.2.2.1, fun _ hpt => (hOv1.2.2.2.2.2.1 hpt).1, fun pt hpt => by
      have h := (hLt.2.2.2.2.2.2 pt hpt).2; have hEq := h2b1_ref_coord hO₂ hR2M_O b (h1M0 ▸ (hP.2.2.2.2.2.1 hpt).1.2.1)
      rw [h1M0, ← hEq, (hR2M_O.1 b).1] at h; exact ⟨(hOv1.2.2.2.2.2.1 hpt).2.2.2.1, h⟩⟩
    have hLiftL1s : OpModDomLiftsInto L₁.srcObj 0 a Us Ws := ⟨hLs.1, hLs.2.1, hLs.2.2.1.trans (hR1M_L1.1 a).2.2, hP.1, hP.2.1, fun _ hpt => (hPM.2.2.1 hpt).1.1, fun pt hpt => by
      have h := (hLs.2.2.2.2.2.2 pt hpt).2; have hEq := h2b1_ref_coord hL₁.1 hR1M_L1 a (hP.2.2.1 hpt).1.2.1
      rw [← hEq, (hR1M_L1.1 a).1] at h; exact ⟨(hPM.2.2.1 hpt).1.2.1, h⟩⟩
    have hS1 := ((h2b1_ref_mod hR1M_L1).self_of_nhds).2.1 a Us Ws m d P v hLs hPAn hv
    have hA1m := (h2b1_mod0 hO1M).2.2.2.2.2.1 a Us Ws m d P v hLs hPAn hv
    have hA1L := (h2b1_mod0 hL₁.1).2.2.2.2.2.1 a Us Ws m d P v hLiftL1s (h2b1_sym_mono hPAn hLs.1 hLs.2.1 Subset.rfl) hv
    have hS2 := hF1.2.2 Us Um_t Ws Wm hPM hLiftL1s (h1To0.symm ▸ hLiftM) hUmtSub hMapMU m d P v hPAn hv
    have hKAn := ((hR1To.2.2.2.2.1 a (q1 b) Us Um_t hLs.1 hLs.2.1 (hLs.2.2.1.trans (hR1M_L1.1 a).2.2) hUmtO hUmtC hUmtSub hMapMU).2.2.2.2.1 m P hPAn).1
    have hF1v := (hF1.1 Ws Wm hPM).2.2.2 d v hv
    have hS3 := ((h2b1_ref_mod hL₁.2.2.2.1).self_of_nhds).2.1 (q1 b) Um_t Wm m d (L₁.cTo.kOp a (q1 b) P) (L₁.cTo.FMod a (q1 b) v) hLiftM hKAn hF1v
    have hT2 := hM2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (m2 b) (m1 b) Wm Wt hOv1
    have hE1 := hT2.1 (m + d) _ _ ((hF1.1 Ws Wm hPM).2.2.2 _ _ hA1m) (hM2.2.2.2.2.2.1 (m1 b) Um_t Wm m d _ _ hLiftO2m hKAn hF1v)
      (h2b1_modEq_trans ((hF1.1 Ws Wm hPM).1 _ _ _ hA1m hA1L hS1) (h2b1_modEq_trans (by simpa [h1To0] using hS2) hS3))
    have hE2 := hM2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (m2 b) (m1 b) Um_t Ut Wm Wt hOv1 hLiftO2m hLiftO2t (fun _ hq => (hPh2M b).1 (hLt.2.2.1 hq)) hMapTU m d (L₁.cTo.kOp a (q1 b) P) (L₁.cTo.FMod a (q1 b) v) hKAn hF1v
    have hK2An := ((hO₂.2.1 (m2 b) (m1 b) Um_t Ut hUmtO hUmtC (fun _ hq => (hL₁.2.2.2.1.1 (q1 b)).2.2 (hUmtSub hq).1) hLt.1 hLt.2.1 (fun _ hq => (hPh2M b).1 (hLt.2.2.1 hq)) hMapTU).2.2.2.2.1 m _ hKAn).1
    have hE3 := ((h2b1_ref_mod hR2M_O).self_of_nhds).2.1 b Ut Wt m d (c₁_M.kOp a b P) (c₁_M.FMod a b v) (h1M0 ▸ hLt) (by rw [h1Mk a b]; exact hK2An) (by rw [h1MF a b]; exact hT2.2.2.2 d _ hF1v)
    rw [h1M0, h1MF a b, h1Mk a b]; exact h2b1_modEq_trans hE1 (h2b1_modEq_trans hE2 (by rw [h1MF a b, h1Mk a b] at hE3; exact h2b1_modEq_symm hE3))
  -- Step 4: Clause (5) via pointwise local slice windows from hPtWin + L₁.cTo Clause (5) + hCoverAnc.2
  have hC5 : ∀ a1 a2 b1 b2 Ws Wov,
      IsOpen Ws ∧ (∀ pt ∈ Ws, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ Ws) →
      Ws ⊆ opCompModDsrcV2 O₁_M O₂_M h₁_M a2 b2 ∩ opModDomOv O₁_M 0 a2 a1 →
      IsOpen Wov ∧ (∀ pt ∈ Wov, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ Wov) →
      Wov ⊆ opCompModDovV2 O₁_M O₂_M h₁_M a1 a2 b1 b2 →
      (∀ pt' ∈ Wov, ∀ q1' : ℂ × ℂ, AtlasMapsTo O₁_M.OY O₁_M.phiY O₂_M.OY O₂_M.phiY h₁_M.Vsrc h₁_M.f
        (O₁_M.Q 0 (O₁_M.modPatch a1).1 (O₁_M.modPatch a1).2 q1') (O₂_M.Q (h₁_M.base 0) (O₂_M.modPatch b1).1 (O₂_M.modPatch b1).2 pt'.1) →
        (p1p1Coord (O₁_M.modPatch a1) (O₁_M.modPatch a2) q1', pt'.2) ∈ Ws) →
      ∀ d v, opModIsAnalytic d Ws v →
        opModEqOn Wov (c₁_M.FMod a1 b1 (O₁_M.tauMod 0 a1 a2 v))
          (O₂_M.modAct (h₁_M.base 0) b1 (c₁_M.TOp a1 a2 b1 b2) (O₂_M.tauMod (h₁_M.base 0) b1 b2 (c₁_M.FMod a2 b2 v))) := by
    intro a1 a2 b1 b2 Ws Wov hWs hWsSub hWov hWovSub hMapW d v hv
    have hM2 := h2b1_mod0 hO₂
    have hMP11 := (hL₁.2.2.2.1.1 (q1 b1)).1; have hMP12 := (hL₁.2.2.2.1.1 (q1 b2)).1
    have hMP21 := (hR2M_O.1 b1).1; have hMP22 := (hR2M_O.1 b2).1
    have hMPs1 : O₁_M.modPatch a1 = L₁.srcObj.modPatch a1 := (hR1M_L1.1 a1).1
    have hMPs2 : O₁_M.modPatch a2 = L₁.srcObj.modPatch a2 := (hR1M_L1.1 a2).1
    have hP_m1 := h2b1_mod_open_push hWov.1 hWov.2 (fun pt hpt => let h := hDtgtM_any a1 b1 pt (hWovSub hpt).1.1; ⟨h.1, h.2.1⟩)
    let Wm1 : Set ((ℂ × ℂ) × ℂ) := {pt | ((O₂.modPatch (m1 b1)).1 ≠ (O₂.modPatch (m2 b1)).1 → pt.1.1 ≠ 0) ∧
      ((O₂.modPatch (m1 b1)).2 ≠ (O₂.modPatch (m2 b1)).2 → pt.1.2 ≠ 0) ∧ (p1p1Coord (O₂.modPatch (m1 b1)) (O₂.modPatch (m2 b1)) pt.1, pt.2) ∈ Wov}
    have hP_t2 := h2b1_mod_open_push hWov.1 hWov.2 (fun pt hpt => by have h := (hWovSub hpt).1.2; rw [hMP21, hMP22] at h; exact ⟨h.1, h.2.1⟩)
    let Wov2 : Set ((ℂ × ℂ) × ℂ) := {pt | ((O₂.modPatch (m2 b2)).1 ≠ (O₂.modPatch (m2 b1)).1 → pt.1.1 ≠ 0) ∧
      ((O₂.modPatch (m2 b2)).2 ≠ (O₂.modPatch (m2 b1)).2 → pt.1.2 ≠ 0) ∧ (p1p1Coord (O₂.modPatch (m2 b2)) (O₂.modPatch (m2 b1)) pt.1, pt.2) ∈ Wov}
    have hWov2Sub : Wov2 ⊆ opCompModDtgtV2 O₁_M O₂_M h₁_M a2 b2 := fun pt hpt => by
      have hi := h2b1_p1p1_inv hpt.1 hpt.2.1; have h := (hWovSub hpt.2.2).2.2
      rw [hMP21, hMP22] at h
      have h' : (p1p1Coord (O₂.modPatch (m2 b1)) (O₂.modPatch (m2 b2)) (p1p1Coord (O₂.modPatch (m2 b2)) (O₂.modPatch (m2 b1)) pt.1), pt.2) ∈ opCompModDtgtV2 O₁_M O₂_M h₁_M a2 b2 := h
      rwa [hi.1] at h'
    have hP_m2 := h2b1_mod_open_push hP_t2.1 hP_t2.2.1 (fun pt hpt => let h := hDtgtM_any a2 b2 pt (hWov2Sub hpt).1; ⟨h.1, h.2.1⟩)
    let Wm2 : Set ((ℂ × ℂ) × ℂ) := {pt | ((O₂.modPatch (m1 b2)).1 ≠ (O₂.modPatch (m2 b2)).1 → pt.1.1 ≠ 0) ∧
      ((O₂.modPatch (m1 b2)).2 ≠ (O₂.modPatch (m2 b2)).2 → pt.1.2 ≠ 0) ∧ (p1p1Coord (O₂.modPatch (m1 b2)) (O₂.modPatch (m2 b2)) pt.1, pt.2) ∈ Wov2}
    have hPair2 : OpCompModPair O₁_M O₂_M h₁_M a2 b2 Ws Wov2 := ⟨hWs.1, hWs.2, fun _ hpt => (hWsSub hpt).1, hP_t2.1, hP_t2.2.1, hWov2Sub, fun pt2 hpt2 => by
      have hpt1 := hpt2.2.2; rcases (hWovSub hpt1).2.1.2 with ⟨q1', hq1'D, hq1'M⟩
      have hq2Ws := hMapW _ hpt1 q1' hq1'M; have hOv1 := (hWsSub hq2Ws).2
      have hq1_nv1 : (O₁_M.modPatch a1).1 ≠ (O₁_M.modPatch a2).1 → q1'.1 ≠ 0 := fun hne h0 => by
        have h := hOv1.2.1 hne.symm; simp [p1p1Coord, p1FactorCoord, hne, h0] at h
      have hq1_nv2 : (O₁_M.modPatch a1).2 ≠ (O₁_M.modPatch a2).2 → q1'.2 ≠ 0 := fun hne h0 => by
        have h := hOv1.2.2.1 hne.symm; simp [p1p1Coord, p1FactorCoord, hne, h0] at h
      have hSq1 := h2b1_Q_patch hO1M hq1_nv1 hq1_nv2
      have hi2 := h2b1_p1p1_inv hpt2.1 hpt2.2.1
      have hSq2 := h2b1_Q_patch hO2M (σ := O₂_M.modPatch b1) (τ := O₂_M.modPatch b2)
        (z := p1p1Coord (O₂.modPatch (m2 b2)) (O₂.modPatch (m2 b1)) pt2.1)
        (by rw [hMP21, hMP22]; exact hi2.2.1) (by rw [hMP21, hMP22]; exact hi2.2.2)
      have hEqP : p1p1Coord (O₂_M.modPatch b1) (O₂_M.modPatch b2) (p1p1Coord (O₂.modPatch (m2 b2)) (O₂.modPatch (m2 b1)) pt2.1) = pt2.1 := by
        rw [hMP21, hMP22]; exact hi2.1
      rcases hq1'M with ⟨p0, hp0S, hp0V, hp0F⟩
      exact ⟨_, hq2Ws, ⟨p0, h2b1_same_trans hA1M (h2b1_same_symm hA1M hSq1) hp0S, hp0V,
        h2b1_same_trans hA2M hp0F (by rw [h1M0]; rw [hEqP] at hSq2; exact hSq2)⟩⟩⟩
    obtain ⟨hPM2, hOv2_1, _⟩ := hModPush a2 b2 Ws Wov2 hPair2
    have hWsL1 : Ws ⊆ opCompModDsrcV2 L₁.srcObj L₁.tgtObj L₁.cTo.affHom a2 (q1 b2) ∩ opModDomOv L₁.srcObj 0 a2 a1 := fun pt hpt => by
      refine ⟨hPM2.2.2.1 hpt, ?_⟩
      have hO := (hWsSub hpt).2; have hDom := ((h2b1_ref_mod hR1M_L1).self_of_nhds).1 a2 hO.1
      have hDom1 := ((h2b1_ref_mod hR1M_L1).self_of_nhds).1 a1 hO.2.2.2.2.2.2
      have hIn2 := (h2b1_same_symm hA1B (((h2b1_ref_Q hR1M_L1).self_of_nhds _ _ _).2 a2 hO.2.2.2.1).1).1
      have hIn1 := (h2b1_same_symm hA1B (((h2b1_ref_Q hR1M_L1).self_of_nhds _ _ _).2 a1 hO.2.2.2.2.1).1).1
      have hEq : atlasCoord L₁.srcObj.phiY (L₁.srcObj.Q 0 (O₁_M.modPatch a2).1 (O₁_M.modPatch a2).2 pt.1) a2 = atlasCoord O₁_M.phiY (O₁_M.Q 0 (O₁_M.modPatch a2).1 (O₁_M.modPatch a2).2 pt.1) a2 := h2b1_ref_coord hL₁.1 hR1M_L1 a2 hO.2.2.2.1
      exact ⟨hDom, hMPs2 ▸ hMPs1 ▸ hO.2.1, hMPs2 ▸ hMPs1 ▸ hO.2.2.1, hMPs2 ▸ hIn2, hMPs2 ▸ hIn1,
        by rw [← hMPs2, hEq]; exact (hR1M_L1.2.1 a2 a1).2 hO.2.2.2.2.2.1, by rwa [← hMPs2, ← hMPs1]⟩
    have hDvM_an := (hR1To.2.2.2.2.2.1 a1 a2 (q1 b1) (q1 b2)).1
    have hDvT_an := (h1MC2 a1 a2 b1 b2).1.1
    have hDvT_to_M : MapsTo (f1ContactSymplect (O₂.phiY (m2 b1) (m1 b1)) (O₂.cY (m2 b1) (m1 b1)))
        (opCompDov O₁_M O₂_M h₁_M a1 a2 b1 b2) (opCompDov L₁.srcObj L₁.tgtObj L₁.cTo.affHom a1 a2 (q1 b1) (q1 b2)) := fun q hq => by
      have hqD1 : q ∈ opCompDtgt O₁_M O₂_M h₁_M a1 b1 := ⟨(hO2M.1.2.1 b1 b2).2.2 hq.1, hq.2.1, hq.2.2.2.1, (hO1M.1.2.1 a1 a2).2.2 hq.2.2.2.2.2.1⟩
      have hq0 := (hO2M.2.2.2.2.1 b1).1 ((hO2M.1.2.1 b1 b2).2.2 hq.1)
      have hcNz := h2b1_cY_ne_zero hO2M b1 b2 _ ((hO2M.2.2.2.2.2.1 b1 b2).1 hq.1)
      have hP2c := h2b1_p2c_c2p (O₂_M.phiY b1 b2 (f1PhaseToContact q)) (mul_ne_zero (inv_ne_zero hcNz) hq0)
      have hqD2 : f1ContactSymplect (O₂_M.phiY b1 b2) (O₂_M.cY b1 b2) q ∈ opCompDtgt O₁_M O₂_M h₁_M a2 b2 :=
        ⟨(hO2M.1.2.1 b2 b1).2.2 ((hO2M.2.2.2.2.2.1 b1 b2).2 hq.1),
         by unfold f1ContactSymplect; rw [hP2c]; exact hq.2.2.1,
         by unfold f1ContactSymplect; rw [hP2c]; exact hq.2.2.2.2.1,
         hq.2.2.2.2.2.2⟩
      have hD1m := (h1MPh a1 b1).1 hqD1; have hD2m := (h1MPh a2 b2).1 hqD2
      have hqM := (hO2M2 b1 b2).1 hq.1; have hO2q := (hO2M2 b1 b2).2 hq.1
      have h1 := hL₁.2.2.2.1.2.2.2.2.2.2.1 (q1 b1) (q1 b2) _ ((hL₁.2.1.2.2.2.2.2.1 (q1 b1) (q1 b2)).1 hqM)
      have h2 := hR2M_O.2.2.2.2.2.2.1 b1 b2 _ ((hO2M.2.2.2.2.2.1 b1 b2).1 hq.1)
      have hRefS : f1ContactSymplect (L₁.tgtObj.phiY (q1 b1) (q1 b2)) (L₁.tgtObj.cY (q1 b1) (q1 b2))
          (f1ContactSymplect (O₂.phiY (m2 b1) (m1 b1)) (O₂.cY (m2 b1) (m1 b1)) q) =
          f1ContactSymplect (O₂.phiY (m2 b2) (m1 b2)) (O₂.cY (m2 b2) (m1 b2)) (f1ContactSymplect (O₂_M.phiY b1 b2) (O₂_M.cY b1 b2) q) := by
        let qm := f1ContactSymplect (O₂.phiY (m2 b1) (m1 b1)) (O₂.cY (m2 b1) (m1 b1)) q
        have hE1 : f1ContactSymplect (L₁.tgtObj.phiY (q1 b1) (q1 b2)) (L₁.tgtObj.cY (q1 b1) (q1 b2)) qm =
            f1ContactSymplect (O₂.phiY (m1 b1) (m1 b2)) (O₂.cY (m1 b1) (m1 b2)) qm := by unfold f1ContactSymplect; rw [h1.1, h1.2.1]; rfl
        have hE2 : f1ContactSymplect (O₂_M.phiY b1 b2) (O₂_M.cY b1 b2) q = f1ContactSymplect (O₂.phiY (m2 b1) (m2 b2)) (O₂.cY (m2 b1) (m2 b2)) q := by unfold f1ContactSymplect; rw [h2.1, h2.2.1]
        change f1ContactSymplect (L₁.tgtObj.phiY (q1 b1) (q1 b2)) (L₁.tgtObj.cY (q1 b1) (q1 b2)) qm = _
        rw [hE1, hE2]; dsimp only [qm]
        have hA := (hO₂.1.2.2.1 (m2 b1) (m1 b1) (m1 b2)).2.2.1 hO2q.1
        have hq02 := (hO₂.2.2.2.2.1 (m2 b1)).1 ((hO₂.1.2.1 (m2 b1) (m1 b1)).2.2 hA)
        have hcA := h2b1_cY_ne_zero hO₂ (m2 b1) (m1 b1) _ ((hO₂.2.2.2.2.2.1 _ _).1 hA)
        have hP2a := h2b1_p2c_c2p (O₂.phiY (m2 b1) (m1 b1) (f1PhaseToContact q)) (mul_ne_zero (inv_ne_zero hcA) hq02)
        have hyA : O₂.phiY (m2 b1) (m1 b1) (f1PhaseToContact q) ∈ O₂.OY (m1 b1) (m1 b2) := by
          have h := (hO₂.2.2.2.2.2.1 (m1 b1) (m1 b2)).1 (hO₂.2.2.2.2.2.2.1 _ _ _ hO2q.1); unfold f1ContactSymplect at h; rwa [hP2a] at h
        have hB := (hO₂.1.2.2.1 (m2 b1) (m2 b2) (m1 b2)).2.2.1 hO2q.2
        have hcB := h2b1_cY_ne_zero hO₂ (m2 b1) (m2 b2) _ ((hO₂.2.2.2.2.2.1 _ _).1 hB)
        have hP2b := h2b1_p2c_c2p (O₂.phiY (m2 b1) (m2 b2) (f1PhaseToContact q)) (mul_ne_zero (inv_ne_zero hcB) hq02)
        have hyB : O₂.phiY (m2 b1) (m2 b2) (f1PhaseToContact q) ∈ O₂.OY (m2 b2) (m1 b2) := by
          have h := (hO₂.2.2.2.2.2.1 (m2 b2) (m1 b2)).1 (hO₂.2.2.2.2.2.2.1 _ _ _ hO2q.2); unfold f1ContactSymplect at h; rwa [hP2b] at h
        have hCoc1 := (h2b1_cal hO₂).1.2.1.1.2.2 (m2 b1) (m1 b1) (m1 b2) _ ((hO₂.2.2.2.2.2.1 _ _).1 hA) hyA
        have hCoc2 := (h2b1_cal hO₂).1.2.1.1.2.2 (m2 b1) (m2 b2) (m1 b2) _ ((hO₂.2.2.2.2.2.1 _ _).1 hB) hyB
        dsimp only [opToCalibratedAffine] at hCoc1 hCoc2
        unfold f1ContactSymplect; rw [hP2a, hP2b, ((hA2.2.2.2.2.2.2.1 _ _ _ _ ((hO₂.2.2.2.2.2.1 _ _).1 hA) hyA).2), ((hA2.2.2.2.2.2.2.1 _ _ _ _ ((hO₂.2.2.2.2.2.1 _ _).1 hB) hyB).2)]
        change f1ContactToPhase _ ((O₂.cY (m1 b1) (m1 b2) _)⁻¹ * ((O₂.cY (m2 b1) (m1 b1) _)⁻¹ * q.2 0)) =
          f1ContactToPhase _ ((O₂.cY (m2 b2) (m1 b2) _)⁻¹ * ((O₂.cY (m2 b1) (m2 b2) _)⁻¹ * q.2 0))
        rw [← mul_assoc, ← mul_assoc, ← mul_inv, ← mul_inv, hCoc1, hCoc2]
      have hqm0 := (hL₁.2.1.2.2.2.2.1 (q1 b1)).1 ((hL₁.2.1.1.2.1 (q1 b1) (q1 b2)).2.2 hqM)
      have hcmNz := h2b1_cY_ne_zero hL₁.2.1 (q1 b1) (q1 b2) _ ((hL₁.2.1.2.2.2.2.2.1 (q1 b1) (q1 b2)).1 hqM)
      have hP2m := h2b1_p2c_c2p (L₁.tgtObj.phiY (q1 b1) (q1 b2) (f1PhaseToContact (f1ContactSymplect (O₂.phiY (m2 b1) (m1 b1)) (O₂.cY (m2 b1) (m1 b1)) q))) (mul_ne_zero (inv_ne_zero hcmNz) hqm0)
      rw [← hRefS] at hD2m
      exact ⟨hqM, hD1m.2.1, by rw [← hP2m]; exact hD2m.2.1, hD1m.2.2.1, by rw [← hP2m]; exact hD2m.2.2.1,
        by rw [hPhEq a1 b1 q hqD1]; exact (hR1M_L1.2.1 a1 a2).2 hq.2.2.2.2.2.1, hD2m.2.2.2⟩
    -- Build triples and Wm1 ⊆ opCompModDovV2 L₁
    have hTrip : ∀ pt ∈ Wov,
        pt ∈ opModDom3 O₂ 0 (m2 b1) (m1 b1) (m1 b2) ∧ pt ∈ opModDom3 O₂ 0 (m2 b1) (m2 b2) (m1 b2) ∧
        (p1p1Coord (O₂.modPatch (m2 b1)) (O₂.modPatch (m1 b2)) pt.1, pt.2) ∈ Wm2 ∧
        (p1p1Coord (O₂.modPatch (m2 b1)) (O₂.modPatch (m1 b1)) pt.1, pt.2) ∈ opCompModDovV2 L₁.srcObj L₁.tgtObj L₁.cTo.affHom a1 a2 (q1 b1) (q1 b2) ∧
        (p1p1Coord (O₂.modPatch (m2 b1)) (O₂.modPatch (m1 b2)) pt.1, pt.2) ∈ opModDomOv O₂ 0 (m1 b2) (m1 b1) ∩ opModDomOv O₂ 0 (m1 b2) (m2 b2) ∩ opModDomOv O₂ 0 (m1 b2) (m2 b1) ∧
        (p1p1Coord (O₂.modPatch (m2 b1)) (O₂.modPatch (m1 b1)) pt.1, pt.2) ∈ opModDomOv L₁.tgtObj 0 (q1 b1) (q1 b2) ∧
        (p1p1Coord (O₂.modPatch (m2 b1)) (O₂.modPatch (m1 b2)) pt.1, pt.2) ∈ opModDomOv L₁.tgtObj 0 (q1 b2) (q1 b1) ∧
        pt ∈ opModDomOv O₂_M 0 b1 b2 ∧ (p1p1Coord (O₂_M.modPatch b1) (O₂_M.modPatch b2) pt.1, pt.2) ∈ opModDomOv O₂_M 0 b2 b1 := by
      intro pt hpt
      have hD := (hWovSub hpt).1; have hT1 := hDtgtM_any a1 b1 pt hD.1
      have hnv12 : ((O₂.modPatch (m2 b1)).1 ≠ (O₂.modPatch (m2 b2)).1 → pt.1.1 ≠ 0) ∧ ((O₂.modPatch (m2 b1)).2 ≠ (O₂.modPatch (m2 b2)).2 → pt.1.2 ≠ 0) := by
        rw [← hMP21, ← hMP22]; exact ⟨hD.2.1, hD.2.2.1⟩
      have hpt2 := hP_t2.2.2.1 pt hpt; have hT2 := hDtgtM_any a2 b2 _ (hWov2Sub hpt2).1
      have hC1 := h2b1_p1p1_comp hnv12.1 hnv12.2 hT2.1 hT2.2.1; have hi1 := h2b1_p1p1_inv hT1.1 hT1.2.1
      have hC2 := h2b1_p1p1_comp hi1.2.1 hi1.2.2 (by rw [hi1.1]; exact hC1.2.1) (by rw [hi1.1]; exact hC1.2.2)
      have hIn2M := (h1M0 ▸ hD.1.2.1); have hEq2 := h2b1_ref_coord hO₂ hR2M_O b1 hIn2M
      have hDv_pt : f1ContactToPhase (atlasCoord O₂.phiY (O₂.Q 0 (O₂.modPatch (m2 b1)).1 (O₂.modPatch (m2 b1)).2 pt.1) (m2 b1)) pt.2 ∈ opCompDov O₁_M O₂_M h₁_M a1 a2 b1 b2 := by
        have h := hD.2.2.2.2.2; have h1M0' : h₁_M.base 0 = 0 := h1M0; rw [h1M0', ← hEq2, hMP21] at h; exact h
      have hO3 := (hO2M2 b1 b2).2 hDv_pt.1
      have hDom21 := hT1.2.2.2.1.1
      have hIn_m22 : AtlasInChart O₂.OY (O₂.Q 0 (O₂.modPatch (m2 b1)).1 (O₂.modPatch (m2 b1)).2 pt.1) (m2 b2) :=
        (h2b1_same_trans hA2 (h2b1_Q_patch hO₂ hnv12.1 hnv12.2) (h2b1_in_coord hT2.2.2.2.1.2.2.2.1)).1
      have hIn_m12 : AtlasInChart O₂.OY (O₂.Q 0 (O₂.modPatch (m2 b1)).1 (O₂.modPatch (m2 b1)).2 pt.1) (m1 b2) :=
        (h2b1_same_trans hA2 (h2b1_Q_patch hO₂ hnv12.1 hnv12.2) (h2b1_in_coord hT2.2.2.2.1.2.2.2.2.1)).1
      have hOv_21_12 := hModOv2 (m2 b1) (m1 b2) pt hDom21 hC1.2.1 hC1.2.2 hIn_m12 ((hO₂.1.2.2.1 _ _ _).2.2.2 hO3.1)
      have hOv_21_22 := hModOv2 (m2 b1) (m2 b2) pt hDom21 hnv12.1 hnv12.2 hIn_m22 ((hO₂.1.2.2.1 _ _ _).2.2.1 hO3.2)
      have hSym1 := hO₂.2.2.2.2.2.2.1 _ _ _ hO3.1
      have hSC1 := h2b1_same_trans hA2 (h2b1_same_symm hA2 (h2b1_in_coord hT1.2.2.2.1.2.2.2.1))
        (h2b1_same_trans hA2 (h2b1_Q_patch hO₂ hT1.1 hT1.2.1) (h2b1_in_coord hT1.2.2.2.2.2.2.2.1))
      have hc1Nz := h2b1_cY_ne_zero hO₂ (m2 b1) (m1 b1) _ hSC1.1
      unfold f1ContactSymplect at hSym1; rw [h2b1_p2c_c2p _ (hWov.2 pt hpt).1, hSC1.2] at hSym1
      have hOOp11_12 : f1ContactToPhase (atlasCoord O₂.phiY (O₂.Q 0 (O₂.modPatch (m1 b1)).1 (O₂.modPatch (m1 b1)).2 (p1p1Coord (O₂.modPatch (m2 b1)) (O₂.modPatch (m1 b1)) pt.1)) (m1 b1)) pt.2 ∈ O₂.OOp (m1 b1) (m1 b2) := by
        rw [h2b1_c2p_scale _ pt.2 hc1Nz]; exact (hO₂.1.2.1 _ _).2.1 _ hSym1 _ hc1Nz
      have hOv_11_12 := hModOv2 (m1 b1) (m1 b2) _ hT1.2.2.2.2.1 hC2.2.1 hC2.2.2
        (h2b1_same_trans hA2 (h2b1_same_symm hA2 (h2b1_Q_patch hO₂ hT1.1 hT1.2.1)) (h2b1_in_coord hIn_m12)).1 hOOp11_12
      have hWm2_mem : (p1p1Coord (O₂.modPatch (m2 b1)) (O₂.modPatch (m1 b2)) pt.1, pt.2) ∈ Wm2 := by rw [← hC1.1]; exact hP_m2.2.2.1 _ hpt2
      have hDt1_v2 : (p1p1Coord (O₂.modPatch (m2 b1)) (O₂.modPatch (m1 b1)) pt.1, pt.2) ∈ opCompModDtgtV2 L₁.srcObj L₁.tgtObj L₁.cTo.affHom a1 (q1 b1) := by
        rcases (hWovSub hpt).2.1.2 with ⟨q, hqD, hqM⟩
        exact ⟨hT1.2.2.1, q, hDsrcM_any a1 b1 _ hqD, hMapBridge a1 b1 q pt.1 hqM hqD.2.1 (h1M0 ▸ hD.1.2.1) hT1.1 hT1.2.1⟩
      have hDt2_v2 : (p1p1Coord (L₁.tgtObj.modPatch (q1 b1)) (L₁.tgtObj.modPatch (q1 b2)) (p1p1Coord (O₂.modPatch (m2 b1)) (O₂.modPatch (m1 b1)) pt.1), pt.2) ∈ opCompModDtgtV2 L₁.srcObj L₁.tgtObj L₁.cTo.affHom a2 (q1 b2) := by
        rw [hMP11, hMP12]; change (p1p1Coord (O₂.modPatch (m1 b1)) (O₂.modPatch (m1 b2)) _, pt.2) ∈ _
        rw [← hC2.1, hi1.1, ← hC1.1]; exact hPM2.2.2.2.2.2.1 (hP_m2.2.2.1 _ hpt2)
      have hIn_q2 : AtlasInChart L₁.tgtObj.OY (L₁.tgtObj.Q (L₁.cTo.affHom.base 0) (L₁.tgtObj.modPatch (q1 b1)).1 (L₁.tgtObj.modPatch (q1 b1)).2 (p1p1Coord (O₂.modPatch (m2 b1)) (O₂.modPatch (m1 b1)) pt.1)) (q1 b2) := by
        have h := hDt2_v2.1.2.1; rw [h1To0, hMP11, hMP12] at h; rw [h1To0, hMP11]
        exact (h2b1_same_trans hA2B (h2b1_Q_patch hL₁.2.1 hC2.2.1 hC2.2.2) (h2b1_in_coord h)).1
      have hDv_m := hDvT_to_M hDv_pt
      have hDv_m1 : f1ContactToPhase (atlasCoord L₁.tgtObj.phiY (L₁.tgtObj.Q (L₁.cTo.affHom.base 0) (L₁.tgtObj.modPatch (q1 b1)).1 (L₁.tgtObj.modPatch (q1 b1)).2 (p1p1Coord (O₂.modPatch (m2 b1)) (O₂.modPatch (m1 b1)) pt.1)) (q1 b1)) pt.2 ∈
          opCompDov L₁.srcObj L₁.tgtObj L₁.cTo.affHom a1 a2 (q1 b1) (q1 b2) := by
        unfold f1ContactSymplect at hDv_m; rw [h2b1_p2c_c2p _ (hWov.2 pt hpt).1, hSC1.2] at hDv_m
        have hEq1 := h2b1_ref_coord hO₂ hL₁.2.2.2.1 (q1 b1) (h1To0 ▸ hT1.2.2.1.2.1)
        rw [h1To0, ← hEq1, hMP11, h2b1_c2p_scale _ pt.2 hc1Nz]; exact hDvM_an.2.2.1 _ hDv_m _ hc1Nz
      have hOv_q1q2 : (p1p1Coord (O₂.modPatch (m2 b1)) (O₂.modPatch (m1 b1)) pt.1, pt.2) ∈ opModDomOv L₁.tgtObj 0 (q1 b1) (q1 b2) :=
        ⟨h1To0 ▸ hT1.2.2.1.1, by rw [hMP11, hMP12]; exact hC2.2.1, by rw [hMP11, hMP12]; exact hC2.2.2, h1To0 ▸ hT1.2.2.1.2.1, h1To0 ▸ hIn_q2, (h1To0 ▸ hDv_m1).1, h1To0 ▸ hDt2_v2.1.1⟩
      have h1_eq : p1p1Coord (O₂.modPatch (m2 b1)) (O₂.modPatch (m1 b2)) pt.1 = p1p1Coord (O₂.modPatch (m1 b1)) (O₂.modPatch (m1 b2)) (p1p1Coord (O₂.modPatch (m2 b1)) (O₂.modPatch (m1 b1)) pt.1) := by rw [← hC2.1, hi1.1]
      have hOv_q2q1 : (p1p1Coord (O₂.modPatch (m2 b1)) (O₂.modPatch (m1 b2)) pt.1, pt.2) ∈ opModDomOv L₁.tgtObj 0 (q1 b2) (q1 b1) := by
        have hi2 := h2b1_p1p1_inv hC2.2.1 hC2.2.2
        have hDom2 : (p1p1Coord (O₂.modPatch (m2 b1)) (O₂.modPatch (m1 b2)) pt.1, pt.2) ∈ L₁.tgtObj.modDom 0 (q1 b2) := by
          rw [h1_eq]; have h := h1To0 ▸ hDt2_v2.1.1; rw [hMP11, hMP12] at h; exact h
        have hIn_dt2 : AtlasInChart L₁.tgtObj.OY (L₁.tgtObj.Q 0 (O₂.modPatch (m1 b2)).1 (O₂.modPatch (m1 b2)).2 (p1p1Coord (O₂.modPatch (m1 b1)) (O₂.modPatch (m1 b2)) (p1p1Coord (O₂.modPatch (m2 b1)) (O₂.modPatch (m1 b1)) pt.1))) (q1 b2) := by
          have h := h1To0 ▸ hDt2_v2.1.2.1; rw [hMP11, hMP12] at h; exact h
        have hSC2 := h2b1_same_trans hA2B (h2b1_same_symm hA2B (h2b1_in_coord (hMP11 ▸ (h1To0 ▸ hT1.2.2.1.2.1))))
          (h2b1_same_trans hA2B (h2b1_Q_patch hL₁.2.1 hC2.2.1 hC2.2.2) (h2b1_in_coord hIn_dt2))
        have hc2Nz := h2b1_cY_ne_zero hL₁.2.1 (q1 b1) (q1 b2) _ hSC2.1
        have hS2 := (hL₁.2.1.2.2.2.2.2.1 (q1 b1) (q1 b2)).2 (h1To0 ▸ hDv_m1).1; unfold f1ContactSymplect at hS2
        have hSC2e : L₁.tgtObj.phiY (q1 b1) (q1 b2) (atlasCoord L₁.tgtObj.phiY (L₁.tgtObj.Q 0 (O₂.modPatch (L₁.tgtRef (q1 b1))).1 (O₂.modPatch (L₁.tgtRef (q1 b1))).2 (p1p1Coord (O₂.modPatch (m2 b1)) (O₂.modPatch (m1 b1)) pt.1)) (q1 b1)) = _ := hSC2.2
        rw [h2b1_p2c_c2p _ (hWov.2 pt hpt).1, hMP11, hSC2e] at hS2
        have hOOp2 : f1ContactToPhase (atlasCoord L₁.tgtObj.phiY (L₁.tgtObj.Q 0 (L₁.tgtObj.modPatch (q1 b2)).1 (L₁.tgtObj.modPatch (q1 b2)).2 (p1p1Coord (O₂.modPatch (m2 b1)) (O₂.modPatch (m1 b2)) pt.1)) (q1 b2)) pt.2 ∈ L₁.tgtObj.OOp (q1 b2) (q1 b1) := by
          rw [h2b1_c2p_scale _ pt.2 hc2Nz, hMP12, h1_eq]; exact (hL₁.2.1.1.2.1 _ _).2.1 _ hS2 _ hc2Nz
        exact ⟨hDom2, by rw [hMP11, hMP12, h1_eq]; exact hi2.2.1, by rw [hMP11, hMP12, h1_eq]; exact hi2.2.2, (((h2b1_mod0 hL₁.2.1).2.1 (q1 b2) _ pt.2).mp hDom2).2,
          by rw [hMP12, h1_eq]; exact (h2b1_same_trans hA2B (h2b1_same_symm hA2B (h2b1_Q_patch hL₁.2.1 hC2.2.1 hC2.2.2)) (h2b1_in_coord (by have h := h1To0 ▸ hT1.2.2.1.2.1; rw [hMP11] at h; exact h))).1,
          hOOp2, by rw [hMP11, hMP12]; change (p1p1Coord (O₂.modPatch (m1 b2)) (O₂.modPatch (m1 b1)) _, pt.2) ∈ _; rw [h1_eq, hi2.1]; exact h1To0 ▸ hT1.2.2.1.1⟩
      have hOv2M_12 : pt ∈ opModDomOv O₂_M 0 b1 b2 := ⟨h1M0 ▸ hD.1.1, hD.2.1, hD.2.2.1, h1M0 ▸ hD.1.2.1, h1M0 ▸ hD.2.2.2.1, (h1M0 ▸ hD.2.2.2.2.2).1, h1M0 ▸ hD.2.2.2.2.1.1⟩
      have hOv2M_21 : (p1p1Coord (O₂_M.modPatch b1) (O₂_M.modPatch b2) pt.1, pt.2) ∈ opModDomOv O₂_M 0 b2 b1 := by
        have hi2 := h2b1_p1p1_inv hD.2.1 hD.2.2.1
        have hSC2 := h2b1_same_trans hA2M (h2b1_same_symm hA2M (h2b1_in_coord (h1M0 ▸ hD.1.2.1)))
          (h2b1_same_trans hA2M (h2b1_Q_patch hO2M hD.2.1 hD.2.2.1) (h2b1_in_coord (h1M0 ▸ hD.2.2.2.2.1.2.1)))
        have hc2Nz := h2b1_cY_ne_zero hO2M b1 b2 _ hSC2.1
        have hS2 := (hO2M.2.2.2.2.2.1 b1 b2).2 (h1M0 ▸ hD.2.2.2.2.2).1; unfold f1ContactSymplect at hS2
        rw [h2b1_p2c_c2p _ (hWov.2 pt hpt).1, hSC2.2] at hS2
        have hOOp2 : f1ContactToPhase (atlasCoord O₂_M.phiY (O₂_M.Q 0 (O₂_M.modPatch b2).1 (O₂_M.modPatch b2).2 (p1p1Coord (O₂_M.modPatch b1) (O₂_M.modPatch b2) pt.1)) b2) pt.2 ∈ O₂_M.OOp b2 b1 := by
          rw [h2b1_c2p_scale _ pt.2 hc2Nz]; exact (hO2M.1.2.1 b2 b1).2.1 _ hS2 _ hc2Nz
        exact ⟨h1M0 ▸ hD.2.2.2.2.1.1, hi2.2.1, hi2.2.2, h1M0 ▸ hD.2.2.2.2.1.2.1,
          (h2b1_same_trans hA2M (h2b1_same_symm hA2M (h2b1_Q_patch hO2M hD.2.1 hD.2.2.1)) (h2b1_in_coord (h1M0 ▸ hD.1.2.1))).1,
          hOOp2, by simpa [hi2.1] using (h1M0 ▸ hD.1.1)⟩
      exact ⟨⟨⟨hT1.2.2.2.1, hOv_21_12.1⟩, hC1.2.1, hC1.2.2, hC2.2.1, hC2.2.2, hIn_m12, hO3.1, hOv_11_12.1⟩,
        ⟨⟨hOv_21_22.1, hOv_21_12.1⟩, hC1.2.1, hC1.2.2, hT2.1, hT2.2.1, hIn_m12, hO3.2, hT2.2.2.2.1⟩,
        hWm2_mem, ⟨⟨hT1.2.2.1, by rw [hMP11, hMP12]; exact hC2.2.1, by rw [hMP11, hMP12]; exact hC2.2.2, hIn_q2, hDt2_v2.1, hDv_m1⟩, hDt1_v2, hDt2_v2⟩,
        ⟨⟨by rw [h1_eq]; exact hOv_11_12.2, by rw [← hC1.1]; exact hT2.2.2.2.2⟩, hOv_21_12.2⟩,
        hOv_q1q2, hOv_q2q1, hOv2M_12, hOv2M_21⟩
    have hWm1Sub : Wm1 ⊆ opCompModDovV2 L₁.srcObj L₁.tgtObj L₁.cTo.affHom a1 a2 (q1 b1) (q1 b2) := fun pt hpt => by
      have hi := h2b1_p1p1_inv hpt.1 hpt.2.1; simpa [hi.1] using (hTrip _ hpt.2.2).2.2.2.1
    have hMapWm1 : ∀ pt' ∈ Wm1, ∀ q1' : ℂ × ℂ, AtlasMapsTo L₁.srcObj.OY L₁.srcObj.phiY L₁.tgtObj.OY L₁.tgtObj.phiY L₁.cTo.affHom.Vsrc L₁.cTo.affHom.f
        (L₁.srcObj.Q 0 (L₁.srcObj.modPatch a1).1 (L₁.srcObj.modPatch a1).2 q1') (L₁.tgtObj.Q (L₁.cTo.affHom.base 0) (L₁.tgtObj.modPatch (q1 b1)).1 (L₁.tgtObj.modPatch (q1 b1)).2 pt'.1) →
        (p1p1Coord (L₁.srcObj.modPatch a1) (L₁.srcObj.modPatch a2) q1', pt'.2) ∈ Ws := by
      intro pt' hpt' q1' hML1
      rcases (hWovSub hpt'.2.2).2.1.2 with ⟨q0, hq0D, hq0M⟩
      have hT1 := hDtgtM_any a1 b1 _ (hWovSub hpt'.2.2).1.1; have hi := h2b1_p1p1_inv hpt'.1 hpt'.2.1
      have hM0 : AtlasMapsTo L₁.srcObj.OY L₁.srcObj.phiY L₁.tgtObj.OY L₁.tgtObj.phiY L₁.cTo.affHom.Vsrc L₁.cTo.affHom.f
          (L₁.srcObj.Q 0 (L₁.srcObj.modPatch a1).1 (L₁.srcObj.modPatch a1).2 q0) (L₁.tgtObj.Q (L₁.cTo.affHom.base 0) (L₁.tgtObj.modPatch (q1 b1)).1 (L₁.tgtObj.modPatch (q1 b1)).2 pt'.1) := by
        simpa [hi.1] using hMapBridge a1 b1 q0 _ hq0M hq0D.2.1 (h1M0 ▸ (hWovSub hpt'.2.2).1.1.2.1) hT1.1 hT1.2.1
      rcases hAff1To.2.2.2.2.2.2.2.1 _ _ hML1 with ⟨p1, hp1S, hp1V, hp1F⟩
      rcases hAff1To.2.2.2.2.2.2.2.1 _ _ hM0 with ⟨p2, hp2S, hp2V, hp2F⟩
      have hSame := h2b1_same_trans hA1B (h2b1_same_symm hA1B hp1F)
        (h2b1_same_trans hA1B (hAff1To.2.2.2.2.2.2.1.1 p1 p2 hp1V hp2V (h2b1_same_trans hA2B (h2b1_same_symm hA2B hp1S) hp2S)) hp2F)
      have hPS := (h2b1_cal hL₁.1).1.2.2.2.self_of_nhds.2.1.1 _ _ _ _ _ _ hSame
      have hEqQ : q1' = q0 := Prod.ext (by rcases hPS.1 with ⟨_, h⟩ | ⟨h, _⟩; exact h; exact (h rfl).elim)
        (by rcases hPS.2 with ⟨_, h⟩ | ⟨h, _⟩; exact h; exact (h rfl).elim)
      rw [hEqQ, ← hMPs1, ← hMPs2]; exact hMapW _ hpt'.2.2 q0 hq0M
    have hL1C5 := hR1To.2.2.2.2.2.2.2.2.1 a1 a2 (q1 b1) (q1 b2) Ws Wm1 hWs hWsL1 ⟨hP_m1.1, hP_m1.2.1⟩ hWm1Sub hMapWm1 d v hv
    -- Steps B-E on Wov: O₂.tauMod 0 (m2 b1) (m1 b1) (L₁.cTo.FMod a1 (q1 b1) (L₁.srcObj.tauMod 0 a1 a2 v)) = RHS
    have hF1v2 := ((hR1To.2.2.2.2.2.2.2.1 a2 (q1 b2)).1 Ws Wm2 hPM2).2.2.2 d v hv
    have hOvL1_m : OpModOvPair L₁.tgtObj 0 (q1 b1) (q1 b2) Wm2 Wm1 := ⟨hP_m2.1, hP_m2.2.1, fun pt hpt => by
        have h1 := hP_t2.2.2.2 _ hpt.2.2; have hTr := hTrip _ h1
        have hT2 := hDtgtM_any a2 b2 _ (hWov2Sub hpt.2.2).1; have hi := h2b1_p1p1_inv hpt.1 hpt.2.1; have hi2 := h2b1_p1p1_inv hpt.2.2.1 hpt.2.2.2.1
        have hnv12 : ((O₂.modPatch (m2 b1)).1 ≠ (O₂.modPatch (m2 b2)).1 → (p1p1Coord (O₂.modPatch (m2 b2)) (O₂.modPatch (m2 b1)) (p1p1Coord (O₂.modPatch (m1 b2)) (O₂.modPatch (m2 b2)) pt.1)).1 ≠ 0) ∧
            ((O₂.modPatch (m2 b1)).2 ≠ (O₂.modPatch (m2 b2)).2 → (p1p1Coord (O₂.modPatch (m2 b2)) (O₂.modPatch (m2 b1)) (p1p1Coord (O₂.modPatch (m1 b2)) (O₂.modPatch (m2 b2)) pt.1)).2 ≠ 0) := by
          have h := (hWovSub h1).1.2; rw [hMP21, hMP22] at h; exact ⟨h.1, h.2.1⟩
        have hC := h2b1_p1p1_comp hnv12.1 hnv12.2 (by rw [hi2.1]; exact hT2.1) (by rw [hi2.1]; exact hT2.2.1)
        have hEq : p1p1Coord (O₂.modPatch (m2 b1)) (O₂.modPatch (m1 b2)) (p1p1Coord (O₂.modPatch (m2 b2)) (O₂.modPatch (m2 b1)) (p1p1Coord (O₂.modPatch (m1 b2)) (O₂.modPatch (m2 b2)) pt.1)) = pt.1 := by rw [← hC.1, hi2.1, hi.1]
        have h := hTr.2.2.2.2.2.2.1; change (p1p1Coord (O₂.modPatch (m2 b1)) (O₂.modPatch (m1 b2)) (p1p1Coord (O₂.modPatch (m2 b2)) (O₂.modPatch (m2 b1)) (p1p1Coord (O₂.modPatch (m1 b2)) (O₂.modPatch (m2 b2)) pt.1)), pt.2) ∈ _ at h; rwa [hEq] at h,
      hP_m1.1, hP_m1.2.1, fun pt hpt => by have hi := h2b1_p1p1_inv hpt.1 hpt.2.1; simpa [hi.1] using (hTrip _ hpt.2.2).2.2.2.2.2.1,
      fun pt hpt => by
        have hi := h2b1_p1p1_inv hpt.1 hpt.2.1; have hTr := hTrip _ hpt.2.2
        have hnv12 : ((O₂.modPatch (m2 b1)).1 ≠ (O₂.modPatch (m2 b2)).1 → (p1p1Coord (O₂.modPatch (m1 b1)) (O₂.modPatch (m2 b1)) pt.1).1 ≠ 0) ∧
            ((O₂.modPatch (m2 b1)).2 ≠ (O₂.modPatch (m2 b2)).2 → (p1p1Coord (O₂.modPatch (m1 b1)) (O₂.modPatch (m2 b1)) pt.1).2 ≠ 0) := by
          have h := (hWovSub hpt.2.2).1.2; rw [hMP21, hMP22] at h; exact ⟨h.1, h.2.1⟩
        have hT2 := hDtgtM_any a2 b2 _ (hWov2Sub (hP_t2.2.2.1 _ hpt.2.2)).1
        have hC1 := h2b1_p1p1_comp hnv12.1 hnv12.2 hT2.1 hT2.2.1
        have hC2 := h2b1_p1p1_comp hpt.1 hpt.2.1 hC1.2.1 hC1.2.2
        rw [hMP11, hMP12]; change (p1p1Coord (O₂.modPatch (m1 b1)) (O₂.modPatch (m1 b2)) pt.1, pt.2) ∈ Wm2; rw [← hC2.1]; exact hTr.2.2.1⟩
    have hTauM_eq := ((h2b1_ref_mod hL₁.2.2.2.1).self_of_nhds).2.2.1 (q1 b1) (q1 b2) Wm2 Wm1 d _ hOvL1_m hF1v2
    have hLiftDvM : OpModDomLiftsInto L₁.tgtObj 0 (q1 b1) (opCompDov L₁.srcObj L₁.tgtObj L₁.cTo.affHom a1 a2 (q1 b1) (q1 b2)) Wm1 :=
      ⟨hDvM_an.2.1, hDvM_an.2.2.1, fun _ hq => (hL₁.2.1.1.2.1 (q1 b1) (q1 b2)).2.2 hq.1, hP_m1.1, hP_m1.2.1, fun _ hpt => (hOvL1_m.2.2.2.2.2.1 hpt).1, fun pt hpt => ⟨(hOvL1_m.2.2.2.2.2.1 hpt).2.2.2.1, h1To0 ▸ (hWm1Sub hpt).1.2.2.2.2.2⟩⟩
    have hLiftDvM2 : OpModDomLiftsInto O₂ 0 (m1 b1) (opCompDov L₁.srcObj L₁.tgtObj L₁.cTo.affHom a1 a2 (q1 b1) (q1 b2)) Wm1 :=
      ⟨hDvM_an.2.1, hDvM_an.2.2.1, fun _ hq => (hL₁.2.2.2.1.1 (q1 b1)).2.2 ((hL₁.2.1.1.2.1 (q1 b1) (q1 b2)).2.2 hq.1), hP_m1.1, hP_m1.2.1,
       fun pt hpt => ((h2b1_ref_mod hL₁.2.2.2.1).self_of_nhds).1 (q1 b1) (hOvL1_m.2.2.2.2.2.1 hpt).1, fun pt hpt => by
         have h := (hLiftDvM.2.2.2.2.2.2 pt hpt).2; have hEq := h2b1_ref_coord hO₂ hL₁.2.2.2.1 (q1 b1) (hOvL1_m.2.2.2.2.2.1 hpt).2.2.2.1
         rw [← hEq, hMP11] at h; exact ⟨(((h2b1_mod0 hO₂).2.1 (m1 b1) pt.1 pt.2).mp (((h2b1_ref_mod hL₁.2.2.2.1).self_of_nhds).1 (q1 b1) (hOvL1_m.2.2.2.2.2.1 hpt).1)).2, h⟩⟩
    have hLiftDvT : OpModDomLiftsInto O₂_M 0 b1 (opCompDov O₁_M O₂_M h₁_M a1 a2 b1 b2) Wov :=
      ⟨hDvT_an.2.1, hDvT_an.2.2.1, fun _ hq => (hO2M.1.2.1 b1 b2).2.2 hq.1, hWov.1, hWov.2, fun _ hpt => h1M0 ▸ (hWovSub hpt).1.1.1, fun pt hpt => ⟨h1M0 ▸ (hWovSub hpt).1.1.2.1, h1M0 ▸ (hWovSub hpt).1.2.2.2.2.2⟩⟩
    have hLiftDvT2 : OpModDomLiftsInto O₂ 0 (m2 b1) (opCompDov O₁_M O₂_M h₁_M a1 a2 b1 b2) Wov :=
      ⟨hDvT_an.2.1, hDvT_an.2.2.1, fun _ hq => (hR2M_O.1 b1).2.2 ((hO2M.1.2.1 b1 b2).2.2 hq.1), hWov.1, hWov.2,
       fun pt hpt => ((h2b1_ref_mod hR2M_O).self_of_nhds).1 b1 (h1M0 ▸ (hWovSub hpt).1.1.1), fun pt hpt => by
         have h := (hLiftDvT.2.2.2.2.2.2 pt hpt).2; have hEq := h2b1_ref_coord hO₂ hR2M_O b1 (h1M0 ▸ (hWovSub hpt).1.1.2.1)
         rw [← hEq, hMP21] at h; exact ⟨(((h2b1_mod0 hO₂).2.1 (m2 b1) pt.1 pt.2).mp (((h2b1_ref_mod hR2M_O).self_of_nhds).1 b1 (h1M0 ▸ (hWovSub hpt).1.1.1))).2, h⟩⟩
    have hOv2_11 : OpModOvPair O₂ 0 (m2 b1) (m1 b1) Wm1 Wov := ⟨hP_m1.1, hP_m1.2.1, fun pt hpt => by have hi := h2b1_p1p1_inv hpt.1 hpt.2.1; simpa [hi.1] using (hDtgtM_any a1 b1 _ (hWovSub hpt.2.2).1.1).2.2.2.2,
      hWov.1, hWov.2, fun pt hpt => (hDtgtM_any a1 b1 pt (hWovSub hpt).1.1).2.2.2.1, hP_m1.2.2.1⟩
    have hOv2_12 : OpModOvPair O₂ 0 (m1 b1) (m1 b2) Wm2 Wm1 := ⟨hP_m2.1, hP_m2.2.1, fun pt hpt => by
        have h1 := hP_t2.2.2.2 _ hpt.2.2; have hTr := hTrip _ h1; have hT2 := hDtgtM_any a2 b2 _ (hWov2Sub hpt.2.2).1
        have hi := h2b1_p1p1_inv hpt.1 hpt.2.1; have hi2 := h2b1_p1p1_inv hpt.2.2.1 hpt.2.2.2.1
        have hnv12 : ((O₂.modPatch (m2 b1)).1 ≠ (O₂.modPatch (m2 b2)).1 → (p1p1Coord (O₂.modPatch (m2 b2)) (O₂.modPatch (m2 b1)) (p1p1Coord (O₂.modPatch (m1 b2)) (O₂.modPatch (m2 b2)) pt.1)).1 ≠ 0) ∧
            ((O₂.modPatch (m2 b1)).2 ≠ (O₂.modPatch (m2 b2)).2 → (p1p1Coord (O₂.modPatch (m2 b2)) (O₂.modPatch (m2 b1)) (p1p1Coord (O₂.modPatch (m1 b2)) (O₂.modPatch (m2 b2)) pt.1)).2 ≠ 0) := by
          have h := (hWovSub h1).1.2; rw [hMP21, hMP22] at h; exact ⟨h.1, h.2.1⟩
        have hC := h2b1_p1p1_comp hnv12.1 hnv12.2 (by rw [hi2.1]; exact hT2.1) (by rw [hi2.1]; exact hT2.2.1)
        have hEq : p1p1Coord (O₂.modPatch (m2 b1)) (O₂.modPatch (m1 b2)) (p1p1Coord (O₂.modPatch (m2 b2)) (O₂.modPatch (m2 b1)) (p1p1Coord (O₂.modPatch (m1 b2)) (O₂.modPatch (m2 b2)) pt.1)) = pt.1 := by rw [← hC.1, hi2.1, hi.1]
        have h := hTr.2.2.2.2.1.1.1; change (p1p1Coord (O₂.modPatch (m2 b1)) (O₂.modPatch (m1 b2)) (p1p1Coord (O₂.modPatch (m2 b2)) (O₂.modPatch (m2 b1)) (p1p1Coord (O₂.modPatch (m1 b2)) (O₂.modPatch (m2 b2)) pt.1)), pt.2) ∈ _ at h; rwa [hEq] at h,
      hP_m1.1, hP_m1.2.1, fun pt hpt => by have hi := h2b1_p1p1_inv hpt.1 hpt.2.1; simpa [hi.1] using (hTrip _ hpt.2.2).1.2.2.2.2.2.2.2,
      fun pt hpt => by have h := hOvL1_m.2.2.2.2.2.2 pt hpt; rw [hMP11, hMP12] at h; exact h⟩
    have hTauM_an := ((h2b1_mod0 hL₁.2.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (q1 b1) (q1 b2) Wm2 Wm1 hOvL1_m).2.2.2 d _ hF1v2
    have hTauO2_an := (hM2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (m1 b1) (m1 b2) Wm2 Wm1 hOv2_12).2.2.2 d _ hF1v2
    have hStepB : opModEqOn Wm1 (L₁.cTo.FMod a1 (q1 b1) (L₁.srcObj.tauMod 0 a1 a2 v))
        (O₂.modAct 0 (m1 b1) (L₁.cTo.TOp a1 a2 (q1 b1) (q1 b2)) (O₂.tauMod 0 (m1 b1) (m1 b2) (L₁.cTo.FMod a2 (q1 b2) v))) := by
      have h1 := (h2b1_mod0 hL₁.2.1).2.2.2.2.1 (q1 b1) _ Wm1 0 d _ _ _ _ hLiftDvM hDvM_an hDvM_an hTauM_an hTauO2_an (fun _ _ _ => rfl) hTauM_eq
      have h2 := ((h2b1_ref_mod hL₁.2.2.2.1).self_of_nhds).2.1 (q1 b1) _ Wm1 0 d (L₁.cTo.TOp a1 a2 (q1 b1) (q1 b2)) (O₂.tauMod 0 (m1 b1) (m1 b2) (L₁.cTo.FMod a2 (q1 b2) v)) hLiftDvM hDvM_an hTauO2_an
      exact h2b1_modEq_trans (by simpa [h1To0] using hL1C5) (h2b1_modEq_trans h1 h2)
    have hStepC := hM2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (m2 b1) (m1 b1) _ _ Wm1 Wov hOv2_11 hLiftDvM2 hLiftDvT2
      (fun _ hq => (hPh2M b1).1 ((hO2M.1.2.1 b1 b2).2.2 hq.1)) hDvT_to_M 0 d (L₁.cTo.TOp a1 a2 (q1 b1) (q1 b2))
      (O₂.tauMod 0 (m1 b1) (m1 b2) (L₁.cTo.FMod a2 (q1 b2) v)) hDvM_an hTauO2_an
    have hStepD := hCoverAnc.2.1 hO₂ (h2b1_sky0 hO₂) (m2 b1) (m2 b2) (m1 b1) (m1 b2) hP_m2.1 hP_m2.2.1 hWov.1 hWov.2 hLiftDvT2
      (fun _ hq => (hO2M2 b1 b2).2 hq.1) (fun _ hpt => (hTrip _ hpt).1) (fun _ hpt => (hTrip _ hpt).2.1)
      (fun pt hpt => by
        have h1 := hP_t2.2.2.2 _ hpt.2.2; have hTr := hTrip _ h1; have hT2 := hDtgtM_any a2 b2 _ (hWov2Sub hpt.2.2).1
        have hi := h2b1_p1p1_inv hpt.1 hpt.2.1; have hi2 := h2b1_p1p1_inv hpt.2.2.1 hpt.2.2.2.1
        have hnv12 : ((O₂.modPatch (m2 b1)).1 ≠ (O₂.modPatch (m2 b2)).1 → (p1p1Coord (O₂.modPatch (m2 b2)) (O₂.modPatch (m2 b1)) (p1p1Coord (O₂.modPatch (m1 b2)) (O₂.modPatch (m2 b2)) pt.1)).1 ≠ 0) ∧
            ((O₂.modPatch (m2 b1)).2 ≠ (O₂.modPatch (m2 b2)).2 → (p1p1Coord (O₂.modPatch (m2 b2)) (O₂.modPatch (m2 b1)) (p1p1Coord (O₂.modPatch (m1 b2)) (O₂.modPatch (m2 b2)) pt.1)).2 ≠ 0) := by
          have h := (hWovSub h1).1.2; rw [hMP21, hMP22] at h; exact ⟨h.1, h.2.1⟩
        have hC := h2b1_p1p1_comp hnv12.1 hnv12.2 (by rw [hi2.1]; exact hT2.1) (by rw [hi2.1]; exact hT2.2.1)
        have hEq : p1p1Coord (O₂.modPatch (m2 b1)) (O₂.modPatch (m1 b2)) (p1p1Coord (O₂.modPatch (m2 b2)) (O₂.modPatch (m2 b1)) (p1p1Coord (O₂.modPatch (m1 b2)) (O₂.modPatch (m2 b2)) pt.1)) = pt.1 := by rw [← hC.1, hi2.1, hi.1]
        have h := hTr.2.2.2.2.1; change (p1p1Coord (O₂.modPatch (m2 b1)) (O₂.modPatch (m1 b2)) (p1p1Coord (O₂.modPatch (m2 b2)) (O₂.modPatch (m2 b1)) (p1p1Coord (O₂.modPatch (m1 b2)) (O₂.modPatch (m2 b2)) pt.1)), pt.2) ∈ _ at h; rwa [hEq] at h)
      (fun _ hpt => (hTrip _ hpt).2.2.1) hF1v2
    have hPhiT_an := ((hO₂.2.1 (m2 b1) (m1 b1) _ _ hDvM_an.2.1 hDvM_an.2.2.1 (fun _ hq => (hL₁.2.2.2.1.1 (q1 b1)).2.2 ((hL₁.2.1.1.2.1 (q1 b1) (q1 b2)).2.2 hq.1))
      hDvT_an.2.1 hDvT_an.2.2.1 (fun _ hq => (hPh2M b1).1 ((hO2M.1.2.1 b1 b2).2.2 hq.1)) hDvT_to_M).2.2.2.2.1 0 _ hDvM_an).1
    have hdM_an := h2b1_sym_mono (hCoverAnc.1 hO₂ (m2 b1) (m2 b2) (m2 b2) (m1 b1) (m1 b2) (m1 b2)).1.1 hDvT_an.2.1 hDvT_an.2.2.1 (fun _ hq => (hO2M2 b1 b2).2 hq.1)
    have hOv2M_pair : OpModOvPair O₂_M 0 b1 b2 Wov2 Wov := ⟨hP_t2.1, hP_t2.2.1, fun pt hpt => by have hi := h2b1_p1p1_inv hpt.1 hpt.2.1; have h := (hTrip _ hpt.2.2).2.2.2.2.2.2.2.2; rw [hMP21, hMP22] at h; change (p1p1Coord (O₂.modPatch (m2 b1)) (O₂.modPatch (m2 b2)) (p1p1Coord (O₂.modPatch (m2 b2)) (O₂.modPatch (m2 b1)) pt.1), pt.2) ∈ _ at h; rwa [hi.1] at h,
      hWov.1, hWov.2, fun _ hpt => (hTrip _ hpt).2.2.2.2.2.2.2.1, fun pt hpt => by rw [hMP21, hMP22]; exact hP_t2.2.2.1 pt hpt⟩
    have hOvO2_22 : OpModOvPair O₂ 0 (m2 b1) (m2 b2) Wov2 Wov := ⟨hP_t2.1, hP_t2.2.1, fun pt hpt => by
        have h1 := (hTrip _ hpt.2.2).2.1.1.1; have hi := h2b1_p1p1_inv hpt.1 hpt.2.1
        have hO := hModOv2 (m2 b1) (m2 b2) _ h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2.1; simpa [hi.1] using hO.2,
      hWov.1, hWov.2, fun _ hpt => (hTrip _ hpt).2.1.1.1, hP_t2.2.2.1⟩
    have hF2v_an : opModIsAnalytic d Wov2 (c₁_M.FMod a2 b2 v) := ((hC4 a2 b2).1 Ws Wov2 hPair2).2.2.2 d v hv
    have hTau2_eq := ((h2b1_ref_mod hR2M_O).self_of_nhds).2.2.1 b1 b2 Wov2 Wov d (c₁_M.FMod a2 b2 v) hOv2M_pair hF2v_an
    have hTau2O2_an := (hM2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (m2 b1) (m2 b2) Wov2 Wov hOvO2_22).2.2.2 d _ hF2v_an
    have hTau2M_an := ((h2b1_mod0 hO2M).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b1 b2 Wov2 Wov hOv2M_pair).2.2.2 d _ hF2v_an
    have hStepE_rhs : opModEqOn Wov
        (O₂.tauMod 0 (m2 b1) (m1 b1) (O₂.modAct 0 (m1 b1) (L₁.cTo.TOp a1 a2 (q1 b1) (q1 b2)) (O₂.tauMod 0 (m1 b1) (m1 b2) (L₁.cTo.FMod a2 (q1 b2) v))))
        (O₂_M.modAct 0 b1 (c₁_M.TOp a1 a2 b1 b2) (O₂_M.tauMod 0 b1 b2 (c₁_M.FMod a2 b2 v))) := by
      have hT11_an := (hM2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (m2 b1) (m1 b1) Wm1 Wov hOv2_11).2.2.2 d _ hTauO2_an
      have hTau2O2_an' : opModIsAnalytic d Wov (O₂.tauMod 0 (m2 b1) (m2 b2) (O₂.tauMod 0 (m2 b2) (m1 b2) (L₁.cTo.FMod a2 (q1 b2) v))) := by rw [h1MF a2 b2] at hTau2O2_an; exact hTau2O2_an
      have hMd_an : opModIsAnalytic d Wov (O₂.modAct 0 (m2 b1) (f1ZProd 0 0 (O₂.COp (m2 b1) (m1 b1) (m1 b2)) (f1ZAdjoint 0 (O₂.COp (m2 b1) (m2 b2) (m1 b2)))) (O₂.tauMod 0 (m2 b1) (m2 b2) (O₂.tauMod 0 (m2 b2) (m1 b2) (L₁.cTo.FMod a2 (q1 b2) v)))) :=
        zero_add d ▸ hM2.2.2.2.2.2.1 (m2 b1) _ Wov 0 d _ _ hLiftDvT2 hdM_an hTau2O2_an'
      have h1 := hM2.2.2.2.2.1 (m2 b1) _ Wov 0 d _ _ _ _ hLiftDvT2 hPhiT_an hPhiT_an hT11_an hMd_an (fun _ _ _ => rfl) hStepD
      have h2 := hM2.2.2.2.2.2.2.2.1 (m2 b1) _ Wov 0 0 d _ _ _ hLiftDvT2 hPhiT_an hdM_an hTau2O2_an'
      have h2' : opModEqOn Wov (O₂.modAct 0 (m2 b1) (O₂.phiOp (m2 b1) (m1 b1) (L₁.cTo.TOp a1 a2 (q1 b1) (q1 b2))) (O₂.modAct 0 (m2 b1) (f1ZProd 0 0 (O₂.COp (m2 b1) (m1 b1) (m1 b2)) (f1ZAdjoint 0 (O₂.COp (m2 b1) (m2 b2) (m1 b2)))) (O₂.tauMod 0 (m2 b1) (m2 b2) (O₂.tauMod 0 (m2 b2) (m1 b2) (L₁.cTo.FMod a2 (q1 b2) v)))))
          (O₂.modAct 0 (m2 b1) (c₁_M.TOp a1 a2 b1 b2) (O₂.tauMod 0 (m2 b1) (m2 b2) (c₁_M.FMod a2 b2 v))) := by rw [h1MT a1 a2 b1 b2, h1MF a2 b2]; exact h2b1_modEq_symm h2
      have h3 := hM2.2.2.2.2.1 (m2 b1) _ Wov 0 d _ _ _ _ hLiftDvT2 hDvT_an hDvT_an hTau2O2_an hTau2M_an (fun _ _ _ => rfl) (h2b1_modEq_symm hTau2_eq)
      have h4 := ((h2b1_ref_mod hR2M_O).self_of_nhds).2.1 b1 _ Wov 0 d (c₁_M.TOp a1 a2 b1 b2) (O₂_M.tauMod 0 b1 b2 (c₁_M.FMod a2 b2 v)) hLiftDvT hDvT_an hTau2M_an
      exact h2b1_modEq_trans hStepC (h2b1_modEq_trans h1 (h2b1_modEq_trans h2' (h2b1_modEq_trans h3 (h2b1_modEq_symm h4))))
    -- Pointwise at any (q0, t0) ∈ Wov using local slice window from hPtWin to swap O₁_M.tauMod -> L₁.srcObj.tauMod!
    have hP_s1 := h2b1_mod_open_push hWs.1 hWs.2 (fun pt hpt => let h := (hWsSub hpt).2; ⟨h.2.1, h.2.2.1⟩)
    let Ws1 : Set ((ℂ × ℂ) × ℂ) := {pt | ((O₁_M.modPatch a1).1 ≠ (O₁_M.modPatch a2).1 → pt.1.1 ≠ 0) ∧
      ((O₁_M.modPatch a1).2 ≠ (O₁_M.modPatch a2).2 → pt.1.2 ≠ 0) ∧ (p1p1Coord (O₁_M.modPatch a1) (O₁_M.modPatch a2) pt.1, pt.2) ∈ Ws}
    have hOvS1M : OpModOvPair O₁_M 0 a1 a2 Ws Ws1 := ⟨hWs.1, hWs.2, fun _ hpt => (hWsSub hpt).2, hP_s1.1, hP_s1.2.1, fun pt hpt => by
      have h := (hWsSub hpt.2.2).2; have hi := h2b1_p1p1_inv hpt.1 hpt.2.1
      have hD := ((h2b1_mod0 hO1M).2.1 a1 pt.1 pt.2).mp (by simpa [hi.1] using h.2.2.2.2.2.2)
      have hSC := h2b1_same_trans hA1M (h2b1_same_symm hA1M (h2b1_in_coord h.2.2.2.1))
        (h2b1_same_trans hA1M (h2b1_same_symm hA1M (h2b1_Q_patch hO1M hpt.1 hpt.2.1)) (h2b1_in_coord hD.2))
      have hcNz := h2b1_cY_ne_zero hO1M a2 a1 _ hSC.1
      have hSym := (hO1M.2.2.2.2.2.1 a2 a1).2 h.2.2.2.2.2.1; unfold f1ContactSymplect at hSym
      rw [h2b1_p2c_c2p _ (hP_s1.2.1 pt hpt).1, hSC.2] at hSym
      have hOOp1 : f1ContactToPhase (atlasCoord O₁_M.phiY (O₁_M.Q 0 (O₁_M.modPatch a1).1 (O₁_M.modPatch a1).2 pt.1) a1) pt.2 ∈ O₁_M.OOp a1 a2 := by
        rw [h2b1_c2p_scale _ pt.2 hcNz]; exact (hO1M.1.2.1 a1 a2).2.1 _ hSym _ hcNz
      exact ⟨by simpa [hi.1] using h.2.2.2.2.2.2, hpt.1, hpt.2.1, hD.2, (h2b1_same_trans hA1M (h2b1_Q_patch hO1M hpt.1 hpt.2.1) (h2b1_in_coord h.2.2.2.1)).1, hOOp1, h.1⟩, hP_s1.2.2.2⟩
    have hTauS_eq := ((h2b1_ref_mod hR1M_L1).self_of_nhds).2.2.1 a1 a2 Ws Ws1 d v hOvS1M hv
    have hTauS1M_an := ((h2b1_mod0 hO1M).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a1 a2 Ws Ws1 hOvS1M).2.2.2 d v hv
    have hOvS1L : OpModOvPair L₁.srcObj 0 a1 a2 Ws Ws1 := ⟨hWs.1, hWs.2, fun _ hpt => (hWsL1 hpt).2, hP_s1.1, hP_s1.2.1, fun pt hpt => by
      have h := hOvS1M.2.2.2.2.2.1 hpt; have hDom := ((h2b1_ref_mod hR1M_L1).self_of_nhds).1 a1 h.1
      have hDom2 := ((h2b1_ref_mod hR1M_L1).self_of_nhds).1 a2 h.2.2.2.2.2.2
      have hIn1 := (h2b1_same_symm hA1B (((h2b1_ref_Q hR1M_L1).self_of_nhds _ _ _).2 a1 h.2.2.2.1).1).1
      have hIn2 := (h2b1_same_symm hA1B (((h2b1_ref_Q hR1M_L1).self_of_nhds _ _ _).2 a2 h.2.2.2.2.1).1).1
      have hEq : atlasCoord L₁.srcObj.phiY (L₁.srcObj.Q 0 (O₁_M.modPatch a1).1 (O₁_M.modPatch a1).2 pt.1) a1 = atlasCoord O₁_M.phiY (O₁_M.Q 0 (O₁_M.modPatch a1).1 (O₁_M.modPatch a1).2 pt.1) a1 := h2b1_ref_coord hL₁.1 hR1M_L1 a1 h.2.2.2.1
      exact ⟨hDom, hMPs1 ▸ hMPs2 ▸ h.2.1, hMPs1 ▸ hMPs2 ▸ h.2.2.1, hMPs1 ▸ hIn1, hMPs1 ▸ hIn2,
        by rw [← hMPs1, hEq]; exact (hR1M_L1.2.1 a1 a2).2 h.2.2.2.2.2.1, by rwa [← hMPs1, ← hMPs2]⟩,
      fun pt hpt => by rw [← hMPs1, ← hMPs2]; exact hP_s1.2.2.2 pt hpt⟩
    have hTauS1L_an := ((h2b1_mod0 hL₁.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a1 a2 Ws Ws1 hOvS1L).2.2.2 d v hv
    rintro k ⟨q0, t0⟩ hpt0
    have ht0 : t0 ≠ 0 := (hWov.2 (q0, t0) hpt0).1
    have hq0_1 : (q0, (1 : ℂ)) ∈ Wov := by simpa [inv_mul_cancel₀ ht0] using (hWov.2 (q0, t0) hpt0).2 t0⁻¹ (inv_ne_zero ht0)
    have hTgtAt : (q0, (1 : ℂ)) ∈ h4ModTgtAtV1 O₁_M O₂_M h₁_M 0 a1 b1 := (hWovSub hq0_1).2.1
    rcases hPtWin a1 b1 q0 hTgtAt with ⟨R, hRi, hRj, hRc⟩
    subst hRi; subst hRj
    let q0H : H3ModQ := ![q0.1, q0.2]
    have hcW : Continuous (fun u : H3ModQ => ((u 0, u 1), (1 : ℂ))) :=
      (((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const)
    let Vt_loc : Set H3ModQ := (R.P.target ∩ (fun u : H3ModQ => ((u 0, u 1), (1 : ℂ))) ⁻¹' Wov) ∩
      (R.P.angle ⁻¹' ((fun u : H3ModQ => ((u 0, u 1), (1 : ℂ))) ⁻¹' Ws1))
    have hVtO : IsOpen Vt_loc :=
      ContinuousOn.isOpen_inter_preimage (f := R.P.angle) (fun u hu => (R.P.spec.2.2.2.2.2.1 u hu.1).continuousAt.continuousWithinAt)
        (Metric.isOpen_ball.inter (hWov.1.preimage hcW)) (hP_s1.1.preimage hcW)
    let Vs_loc : Set H3ModQ := R.P.source ∩ R.P.angleInv ⁻¹' Vt_loc
    have hVsO : IsOpen Vs_loc :=
      ContinuousOn.isOpen_inter_preimage (f := R.P.angleInv) (fun u hu => (R.P.spec.2.2.2.2.2.2.1 u hu).continuousAt.continuousWithinAt) R.P.spec.2.1 hVtO
    have hq0Vt : q0H ∈ Vt_loc := by
      have hInT : q0H ∈ R.P.target := R.in_parent (hRc ▸ Metric.mem_ball_self R.positive_radius)
      have hAng := R.P.spec.2.2.2.2.2.2.2.1 q0H hInT
      have hq2Ws := hMapW (q0, 1) hq0_1 (R.P.angle q0H 0, R.P.angle q0H 1) (by simpa [q0H] using hAng.2.2)
      have hO := (hWsSub hq2Ws).2
      have hq_nv1 : (O₁_M.modPatch R.P.i).1 ≠ (O₁_M.modPatch a2).1 → R.P.angle q0H 0 ≠ 0 := fun hne h0 => by have h := hO.2.1 hne.symm; simp [p1p1Coord, p1FactorCoord, hne, h0] at h
      have hq_nv2 : (O₁_M.modPatch R.P.i).2 ≠ (O₁_M.modPatch a2).2 → R.P.angle q0H 1 ≠ 0 := fun hne h0 => by have h := hO.2.2.1 hne.symm; simp [p1p1Coord, p1FactorCoord, hne, h0] at h
      exact ⟨⟨hInT, by simpa [q0H] using hq0_1⟩, Set.mem_preimage.mpr ⟨hq_nv1, hq_nv2, hq2Ws⟩⟩
    have hPairLoc : OpCompModPair O₁_M O₂_M h₁_M R.P.i R.P.j (h1SymbolCone Vs_loc) (h1SymbolCone Vt_loc) :=
      ⟨h2b1_cone_open hVsO, fun _ hu => ⟨hu.2, fun c hc => ⟨hu.1, mul_ne_zero hc hu.2⟩⟩, fun _ hu => R.P.spec.2.2.2.1 ⟨hu.1.1, hu.2⟩,
       h2b1_cone_open hVtO, fun _ hu => ⟨hu.2, fun c hc => ⟨hu.1, mul_ne_zero hc hu.2⟩⟩, fun _ hu => R.P.spec.2.2.2.2.1 ⟨hu.1.1.1, hu.2⟩,
       fun u hu => by
         have hAng := R.P.spec.2.2.2.2.2.2.2.1 ![u.1.1, u.1.2] hu.1.1.1
         have hEq : ![R.P.angle ![u.1.1, u.1.2] 0, R.P.angle ![u.1.1, u.1.2] 1] = R.P.angle ![u.1.1, u.1.2] := by funext j; fin_cases j <;> rfl
         exact ⟨(R.P.angle ![u.1.1, u.1.2] 0, R.P.angle ![u.1.1, u.1.2] 1),
           ⟨⟨by change ![R.P.angle ![u.1.1, u.1.2] 0, R.P.angle ![u.1.1, u.1.2] 1] ∈ R.P.source; rw [hEq]; exact hAng.1,
             Set.mem_preimage.mpr (by change R.P.angleInv ![R.P.angle ![u.1.1, u.1.2] 0, R.P.angle ![u.1.1, u.1.2] 1] ∈ Vt_loc; rw [hEq, hAng.2.1]; exact hu.1)⟩, hu.2⟩, by simpa using hAng.2.2⟩⟩
    have hVs1Sub : h1SymbolCone Vs_loc ⊆ Ws1 := fun u hu => by
      have hEq := (R.P.spec.2.2.2.2.2.2.2.2.1 ![u.1.1, u.1.2] hu.1.1).2
      have h1 : (u.1, (1 : ℂ)) ∈ Ws1 := by have h : ((R.P.angle (R.P.angleInv ![u.1.1, u.1.2]) 0, R.P.angle (R.P.angleInv ![u.1.1, u.1.2]) 1), (1 : ℂ)) ∈ Ws1 := hu.1.2.2; rw [hEq] at h; exact h
      have h2 : (u.1, u.2 * 1) ∈ Ws1 := (hP_s1.2.1 (u.1, 1) h1).2 u.2 hu.2; rwa [mul_one] at h2
    have hVtSub : h1SymbolCone Vt_loc ⊆ Wov := fun u hu => by have h1 : (u.1, (1 : ℂ)) ∈ Wov := hu.1.1.2; simpa [mul_one] using (hWov.2 _ h1).2 u.2 hu.2
    obtain ⟨hPMloc, hOvloc, _⟩ := hModPush R.P.i R.P.j (h1SymbolCone Vs_loc) (h1SymbolCone Vt_loc) hPairLoc
    have hStepA_m := ((hR1To.2.2.2.2.2.2.2.1 R.P.i (q1 R.P.j)).1 _ _ hPMloc).1 d _ _
      (h2b1_modAn_mono hTauS1M_an hPairLoc.1 hPairLoc.2.1 hVs1Sub) (h2b1_modAn_mono hTauS1L_an hPairLoc.1 hPairLoc.2.1 hVs1Sub)
      (fun k' pt' h' => hTauS_eq k' pt' (hVs1Sub h'))
    have hWmLocSub : ∀ pt, ((O₂.modPatch (m1 R.P.j)).1 ≠ (O₂.modPatch (m2 R.P.j)).1 → pt.1.1 ≠ 0) ∧
        ((O₂.modPatch (m1 R.P.j)).2 ≠ (O₂.modPatch (m2 R.P.j)).2 → pt.1.2 ≠ 0) ∧
        (p1p1Coord (O₂.modPatch (m1 R.P.j)) (O₂.modPatch (m2 R.P.j)) pt.1, pt.2) ∈ h1SymbolCone Vt_loc → pt ∈ Wm1 := fun _ h => ⟨h.1, h.2.1, hVtSub h.2.2⟩
    have hStepAB_m : opModEqOn _ (L₁.cTo.FMod R.P.i (q1 R.P.j) (O₁_M.tauMod 0 R.P.i a2 v))
        (O₂.modAct 0 (m1 R.P.j) (L₁.cTo.TOp R.P.i a2 (q1 R.P.j) (q1 b2)) (O₂.tauMod 0 (m1 R.P.j) (m1 b2) (L₁.cTo.FMod a2 (q1 b2) v))) :=
      h2b1_modEq_trans hStepA_m (fun k' pt' h' => hStepB k' pt' (hWmLocSub _ h'))
    have hT_loc := (hM2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (m2 R.P.j) (m1 R.P.j) _ (h1SymbolCone Vt_loc) hOvloc).1 d _ _
      (((hR1To.2.2.2.2.2.2.2.1 R.P.i (q1 R.P.j)).1 _ _ hPMloc).2.2.2 d _ (h2b1_modAn_mono hTauS1M_an hPairLoc.1 hPairLoc.2.1 hVs1Sub))
      (h2b1_modAn_mono (zero_add d ▸ hM2.2.2.2.2.2.1 (m1 R.P.j) _ Wm1 0 d _ _ hLiftDvM2 hDvM_an hTauO2_an) hOvloc.1 hOvloc.2.1 hWmLocSub) hStepAB_m
    rw [h1MF R.P.i R.P.j]
    exact Eq.mpr (congrArg (fun y => (O₂.tauMod 0 (m2 R.P.j) (m1 R.P.j) ∘ L₁.cTo.FMod R.P.i (q1 R.P.j)) (O₁_M.tauMod 0 R.P.i a2 v) k q0 t0 =
      O₂_M.modAct y R.P.j (c₁_M.TOp R.P.i a2 R.P.j b2) (O₂_M.tauMod y R.P.j b2 (c₁_M.FMod a2 b2 v)) k q0 t0) h1M0)
      ((hT_loc k (q0, t0) ⟨hq0Vt, ht0⟩).trans (hStepE_rhs k (q0, t0) hpt0))
  -- Step 5: Clause (6a) and Clause (6b) via hConjSlit
  have hC6a : ∃ hF : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ, ∀ᶠ x in 𝓝 (0 : MPt),
      O₁_M.coneFrame x ≠ 0 ∧ O₂_M.coneFrame (h₁_M.base x) ≠ 0 ∧
      f1IsConeLocalSystemIso (O₂_M.coneLocSys (h₁_M.base x)) (O₁_M.coneLocSys x) (hF x) ∧
      hF x ((false, false), false) f1CalibratedConePt * O₁_M.coneFrame x = O₂_M.coneFrame (h₁_M.base x) := by
    rcases hR1To.2.2.2.2.2.2.2.2.2.1 with ⟨hF, hhF⟩
    refine ⟨hF, ?_⟩; filter_upwards [hhF] with x hx
    rw [h1Mb, hR1M_L1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hR1M_L1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hR2M_O.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hR2M_O.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      ← hL₁.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, ← hL₁.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact hx
  have hC6b : ∀ R ∈ cover, h4GluedSliceWindowSlitMarkComparisonV1 R c₁_M.FMod := by
    let c₁_M_conj : OpPhysicalComparison (Fin L₁.m) (Fin mM) :=
      { c₁_M with FMod := fun a b => O₂.tauMod (L₁.cTo.affHom.base 0) (m2 b) (m1 b) ∘ L₁.cTo.FMod a (q1 b) ∘ O₁.tauMod 0 (L₁.srcRef a) (L₁.srcRef a) }
    have hO1_diag : ∀ a W, IsOpen W → (∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) →
        W ⊆ O₁_M.modDom 0 a → OpModOvPair O₁ 0 (L₁.srcRef a) (L₁.srcRef a) W W := fun a W hWO hWC hSub => by
      rcases hO₁.2.2.2.2.2.2.2.2.1 with ⟨W1, hW1n, _, hW1cov⟩
      have hOv : W ⊆ opModDomOv O₁ 0 (L₁.srcRef a) (L₁.srcRef a) := fun pt hpt => by
        have hD := ((h2b1_ref_mod hR1M_O).self_of_nhds).1 a (hSub hpt)
        have hM := ((h2b1_mod0 hO₁).2.1 (L₁.srcRef a) pt.1 pt.2).mp hD
        have hId : p1p1Coord (O₁.modPatch (L₁.srcRef a)) (O₁.modPatch (L₁.srcRef a)) pt.1 = pt.1 := by
          ext <;> simp [p1p1Coord, p1FactorCoord]
        exact ⟨hD, fun h => (h rfl).elim, fun h => (h rfl).elim, hM.2, hM.2,
          (hW1cov 0 (mem_of_mem_nhds hW1n) _ _ pt.1 pt.2 hM.1).2.1 _ _ hM.2 hM.2, by rwa [hId]⟩
      exact ⟨hWO, hWC, hOv, hWO, hWC, hOv, fun pt hpt => by have hId : p1p1Coord (O₁.modPatch (L₁.srcRef a)) (O₁.modPatch (L₁.srcRef a)) pt.1 = pt.1 := (by ext <;> simp [p1p1Coord, p1FactorCoord]); change (p1p1Coord (O₁.modPatch (L₁.srcRef a)) (O₁.modPatch (L₁.srcRef a)) pt.1, pt.2) ∈ W; rwa [hId]⟩
    have hConjEq : ∀ a b Ws Wt, OpCompModPair O₁_M O₂_M h₁_M a b Ws Wt → ∀ d v, opModIsAnalytic d Ws v →
        opModEqOn Wt (c₁_M_conj.FMod a b v) (c₁_M.FMod a b v) ∧ opModIsAnalytic d Wt (c₁_M_conj.FMod a b v) := by
      intro a b Ws Wt hP d v hv
      have hOv := hO1_diag a Ws hP.1 hP.2.1 (fun _ hpt => (hP.2.2.1 hpt).1.1)
      have hId := (h2b1_mod0 hO₁).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (L₁.srcRef a) Ws d v hOv hv
      have hAn := ((h2b1_mod0 hO₁).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (L₁.srcRef a) (L₁.srcRef a) Ws Ws hOv).2.2.2 d v hv
      have hF : O₂.tauMod 0 (m2 b) (m1 b) ∘ L₁.cTo.FMod a (q1 b) = c₁_M.FMod a b := (h1MF a b).symm
      have hEq : opModEqOn Wt (c₁_M_conj.FMod a b v) (c₁_M.FMod a b v) := by
        show opModEqOn Wt ((O₂.tauMod (L₁.cTo.affHom.base 0) (m2 b) (m1 b) ∘ L₁.cTo.FMod a (q1 b)) (O₁.tauMod 0 (L₁.srcRef a) (L₁.srcRef a) v)) (c₁_M.FMod a b v)
        rw [h1To0, hF]; exact ((hC4 a b).1 Ws Wt hP).1 d _ _ hAn hv hId
      have hAnC : opModIsAnalytic d Wt (c₁_M_conj.FMod a b v) := by
        show opModIsAnalytic d Wt ((O₂.tauMod (L₁.cTo.affHom.base 0) (m2 b) (m1 b) ∘ L₁.cTo.FMod a (q1 b)) (O₁.tauMod 0 (L₁.srcRef a) (L₁.srcRef a) v))
        rw [h1To0, hF]; exact ((hC4 a b).1 Ws Wt hP).2.2.2 d _ hAn
      exact ⟨hEq, hAnC⟩
    rcases hAncS.2 with ⟨CsA, oldCS, hAnchCS, hIdxCS, _, hSameCS⟩
    rcases hAncM.2 with ⟨CtA, oldCT, hAnchCT, hIdxCT, _, hSameCT⟩
    rcases hL1d.2.2.1.2 with ⟨CsB, oldBS, hAnchBS, hIdxBS, _, hSameBS⟩
    rcases hL1d.2.2.2.1.2 with ⟨CtB, oldBT, hAnchBT, hIdxBT, _, hSameBT⟩
    have hTr : ∀ (y : MPt) (hy : y = 0),
        h4AnchoredEndpointRootV1 (C := hy.symm ▸ old₂) m2 (hy.symm ▸ CtA) ∧
        h4AnchoredEndpointRootV1 (C := hy.symm ▸ old₂) L₁.tgtRef (hy.symm ▸ CtB) ∧
        h4SameOriginalRootSliceV1 (hy.symm ▸ CtA) (hy.symm ▸ Cm_M) oldCT ∧
        (∀ b, (hy.symm ▸ CtA).index (oldCT b) = m2 ((hy.symm ▸ Cm_M).index b)) ∧
        h4SameOriginalRootSliceV1 (hy.symm ▸ CtB) (hy.symm ▸ L₁.N2) oldBT ∧
        (∀ b, (hy.symm ▸ CtB).index (oldBT b) = L₁.tgtRef ((hy.symm ▸ L₁.N2).index b)) := by
      rintro _ rfl; exact ⟨hAnchCT, hAnchBT, hSameCT, hIdxCT, hSameBT, hIdxBT⟩
    have hTr0 := hTr _ h1To0
    have hSlitConj0 := hConjSlit (O1 := O₁) (O2 := O₂) (O1_B := L₁.srcObj) (O2_B := L₁.tgtObj) (O1_C := O₁_M) (O2_C := O₂_M)
      (r1A := L₁.srcRef) (r2A := m2) (r1B := L₁.srcRef) (r2B := L₁.tgtRef) (r1C := L₁.srcRef) (r2C := m2)
      (p1B := id) (p2B := q1) (c2 := L₁.cTo) (c2_C := c₁_M_conj)
      old₁ (h1To0.symm ▸ old₂) CsA (h1To0.symm ▸ CtA) CsB (h1To0.symm ▸ CtB) L₁.N1 (h1To0.symm ▸ L₁.N2) Cs_M (h1To0.symm ▸ Cm_M)
      oldCS oldCT oldBS oldBT (congrFun h1Mb 0)
      hO₁ hO₂ hL₁.1 hL₁.2.1 hO1M hO2M hL₁.2.2.1 hL₁.2.2.2.1 hR1M_O hR2M_O
      (h2b1_sky0 hO₁) (h1To0.symm ▸ h2b1_sky0 hO₂) (h2b1_sky0 hL₁.1) (h1To0.symm ▸ h2b1_sky0 hL₁.2.1) (h2b1_sky0 hO1M) (h1To0.symm ▸ h2b1_sky0 hO2M)
      (h2b1_near0 hL₁.2.2.1) (h1To0.symm ▸ h2b1_near0 hL₁.2.2.2.1) (h2b1_near0 hR1M_O) (h1To0.symm ▸ h2b1_near0 hR2M_O)
      hR1To h1MPhys (fun a b Ws Wt hP d v hv => (hConjEq a b Ws Wt hP d v hv).2) h1Mb
      (fun _ _ => rfl) hU1M hU2M hQ1M (h1To0.symm ▸ hQ2M) h1MF_eq h1MPh
      (fun a _ _ => ⟨fun h => (h (congrArg Prod.fst (hR1M_L1.1 a).1)).elim, fun h => (h (congrArg Prod.snd (hR1M_L1.1 a).1)).elim⟩)
      (h1To0.symm ▸ hModNV) hAnchCS hTr0.1 hAnchBS hTr0.2.1 hSameCS hTr0.2.2.1 hIdxCS hTr0.2.2.2.1 hSameBS hTr0.2.2.2.2.1 hIdxBS hTr0.2.2.2.2.2
    have hSlitConj : ∀ R : H4RootedPhysicalSliceWindowV1 (h := c₁_M.affHom) (k := c₁_M.kOp) Cs_M (h1M0.symm ▸ Cm_M),
        h4GluedSliceWindowSlitMarkComparisonV1 R c₁_M_conj.FMod := by
      have hKeepEq : (fun (_ : MPt) (b : Fin mM) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O₂_M.modDom (L₁.cTo.affHom.base 0) b) =
          (fun (_ : MPt) (b : Fin mM) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O₂_M.modDom (c₁_M.affHom.base 0) b) := by rw [h1To0, h1M0]
      have hCtHeq : HEq (@Eq.rec MPt (L₁.cTo.affHom.base 0) (fun x _ => H1SlitProjectiveCalibrationAtlasV1 (fun _ => O₂_M) (fun _ => x) (fun _ b (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O₂_M.modDom (L₁.cTo.affHom.base 0) b)) (h1To0.symm ▸ Cm_M) (c₁_M.affHom.base 0) (congrFun h1Mb 0).symm) (h1M0.symm ▸ Cm_M) := by
        have h : ∀ (y1 y2 : MPt) (e1 : y1 = 0) (e2 : y2 = y1) (e3 : y2 = 0), HEq (@Eq.rec MPt y1 (fun x _ => H1SlitProjectiveCalibrationAtlasV1 (fun _ => O₂_M) (fun _ => x) (fun _ b (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O₂_M.modDom y1 b)) (e1.symm ▸ Cm_M) y2 e2.symm) (e3.symm ▸ Cm_M) := by rintro _ _ rfl rfl _; exact HEq.rfl
        exact h _ _ h1To0 (congrFun h1Mb 0) h1M0
      have hCast : ∀ {rt1 rt2 : MPt → Fin mM → H3ModQ → Prop} {Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kMM) (fun _ => O₂_M) (fun _ => c₁_M.affHom.base 0) rt1} {Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kMM) (fun _ => O₂_M) (fun _ => c₁_M.affHom.base 0) rt2}, rt1 = rt2 → HEq Ct1 Ct2 → (∀ R : H4RootedPhysicalSliceWindowV1 (h := c₁_M.affHom) (k := c₁_M.kOp) Cs_M Ct1, h4GluedSliceWindowSlitMarkComparisonV1 R c₁_M_conj.FMod) → ∀ R : H4RootedPhysicalSliceWindowV1 (h := c₁_M.affHom) (k := c₁_M.kOp) Cs_M Ct2, h4GluedSliceWindowSlitMarkComparisonV1 R c₁_M_conj.FMod := by rintro _ _ _ _ rfl hE; cases eq_of_heq hE; exact id
      exact hCast hKeepEq hCtHeq hSlitConj0
    intro R _; have hSC := hSlitConj R
    refine ⟨hSC.1, fun q hq Vs Vt hVsO hVs hVtO hVt hMap hMapInv Us Ut Ls Lt Is It zs zt hzs hzt hps hpt hs ht v => ?_⟩
    have hPair : OpCompModPair O₁_M O₂_M h₁_M R.P.i R.P.j (h1SymbolCone Vs) (h1SymbolCone Vt) :=
      ⟨Ls.2.2.2.1, Ls.2.2.2.2.1, fun u hu => R.P.spec.2.2.2.1 ⟨(hVs hu.1).1, hu.2⟩,
       Lt.2.2.2.1, Lt.2.2.2.2.1, fun u hu => R.P.spec.2.2.2.2.1 ⟨R.in_parent (hVt hu.1), hu.2⟩, fun u hu => by
         have hAng := R.P.spec.2.2.2.2.2.2.2.1 ![u.1.1, u.1.2] (R.in_parent (hVt hu.1))
         have hEq : ![R.P.angle ![u.1.1, u.1.2] 0, R.P.angle ![u.1.1, u.1.2] 1] = R.P.angle ![u.1.1, u.1.2] := by funext j; fin_cases j <;> rfl
         exact ⟨(R.P.angle ![u.1.1, u.1.2] 0, R.P.angle ![u.1.1, u.1.2] 1), ⟨by simpa [hEq] using hMap hu.1, hu.2⟩, by simpa using hAng.2.2⟩⟩
    have hf : opModIsAnalytic 0 (h1SymbolCone Vt) (c₁_M.FMod R.P.i R.P.j v.val) :=
      ((hC4 R.P.i R.P.j).1 _ _ hPair).2.2.2 0 v.val v.property
    rcases hSC.2 q hq Vs Vt hVsO hVs hVtO hVt hMap hMapInv Us Ut Ls Lt Is It zs zt hzs hzt hps hpt hs ht v with ⟨hf_c, hEqC⟩
    have hEqMod := (hConjEq R.P.i R.P.j _ _ hPair 0 v.val v.property).1
    have hQuot : (Quot.mk _ ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨c₁_M_conj.FMod R.P.i R.P.j v.val, hf_c⟩⟩ : H1RootGermV1 O₂_M (h₁_M.base 0) R.P.j (h1RootOpMarkV1 It zt)) =
        Quot.mk _ ⟨Ut, h1SymbolCone Vt, Lt, ht, ⟨c₁_M.FMod R.P.i R.P.j v.val, hf⟩⟩ :=
      Quot.sound ⟨Ut, h1SymbolCone Vt, Lt, ht, Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl,
        ⟨c₁_M_conj.FMod R.P.i R.P.j v.val, hf_c⟩, ⟨c₁_M.FMod R.P.i R.P.j v.val, hf⟩,
        fun _ _ _ => rfl, fun _ _ _ => rfl, Quot.sound (H1SymbolFiberRel.agree hEqMod)⟩
    exact ⟨hf, by simpa only [hQuot] using hEqC⟩
  exact ⟨mM, O₁_M, O₂_M, q1, q2, c₁_M, c₂_M, kSM, kMM, kTM, Cs_M, Cm_M, Ct_M, h1M0, h2M0,
    hO1M, hO2M, hR1M_L1, hR1M_O, hR2M_L2, hR2M_O, hFull1M_O, fun b => (hPh2M b).1,
    hAncS, hAncM, hAncT, h1Ms, h1Mb, h1Mk, h1MT, h1MF, fun a b => (h1MPh a b).1,
    ⟨h1MPhys, h1M0.symm ▸ h2b1_mod0 hO2M, h1MSrcCov, h1MTgtCov, h1MC1,
     fun a1 a2 b1 b2 => let h := h1MC2 a1 a2 b1 b2; ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2⟩,
     h1MC3, hC4, hC5, hC6a, cover, hCovSky, hC6b⟩,
    h2Ms, h2Mb, h2Mk, h2MT, h2MF, h2MDtgt, hR2M⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
