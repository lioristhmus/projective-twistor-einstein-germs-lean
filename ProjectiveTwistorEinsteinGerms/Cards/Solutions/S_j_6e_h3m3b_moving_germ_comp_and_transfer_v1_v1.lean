module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_aff_germ_cancellation_and_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m3a_moving_ref_eval_and_iso_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m3b_moving_germ_comp_and_transfer_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Compact Atlas, Sky, and Phase Utilities -/

private lemma h3m3b_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) : IsCalibratedAffineObject Lam (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h3m3b_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) : IsHoloAtlas 5 O.UY O.OY O.phiY := (h3m3b_cal hO).1.1
private lemma h3m3b_sky0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W1, hW1n, hW1o, hW1cov⟩; rcases (h3m3b_cal hO).1.2.2.1 with ⟨W2, hW2n, hW2hol⟩
  rcases hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨W3, hW3n, hW3o, hW3mod, _⟩
  rcases _root_.mem_nhds_iff.mp (Filter.inter_mem hW2n (h3m3b_cal hO).1.2.2.2) with ⟨W4, hW4s, hW4o, h04⟩
  exact ⟨W1 ∩ W3 ∩ W4, Filter.inter_mem (Filter.inter_mem hW1n hW3n) (hW4o.mem_nhds h04),
    (hW1o.inter hW3o).inter hW4o, fun ab1 ab2 y hy => hW2hol ab1 ab2 y ⟨(hW4s hy.1.2).1, hy.2⟩,
    fun x hx => ⟨(hW4s hx.2).2, hW1cov x hx.1.1, hW3mod x hx.1.2⟩⟩
private lemma h3m3b_sky_self_in {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} (hSky : h4HasLocalSkyModuleDataV1 O x) (a b : Bool) (z : ℂ × ℂ) : AtlasInChart O.OY (O.Q x a b z) (O.Q x a b z).1 :=
  ((hSky.choose_spec.2.2.2 x (mem_of_mem_nhds hSky.choose_spec.1)).1.1 a b z a b z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
private lemma h3m3b_near0 {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι} (hRef : IsOpFiniteRefinementV2 O O' ref) : h4IsOpRefinementNear O O' ref 0 := by
  filter_upwards [hRef.2.2.2.2.1, hRef.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.1] with x h1 h2 h3; exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩
private lemma h3m3b_same_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p : ι × P9Pt} (hp : p.2 ∈ U p.1) : AtlasSame O φ p p := ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩
private lemma h3m3b_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩
private lemma h3m3b_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt} (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1); exact ⟨h.1, by rw [← h.2, h1.2, h2.2]⟩
private lemma h3m3b_in_coord {ι : Type} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt} {p : ι × P9Pt} {i : ι} (h : AtlasInChart O p i) : AtlasSame O φ p (i, atlasCoord φ p i) := ⟨h, rfl⟩
private lemma h3m3b_p2c_c2p (y : P9Pt) {t : ℂ} (ht : t ≠ 0) : f1PhaseToContact (f1ContactToPhase y t) = y := by funext k; fin_cases k <;> simp [f1PhaseToContact, f1ContactToPhase, ht]
private lemma h3m3b_p2c_scale (q : F1PhasePt) {s : ℂ} (hs : s ≠ 0) : f1PhaseToContact (q.1, s • q.2) = f1PhaseToContact q := by funext k; fin_cases k <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hs]
private lemma h3m3b_cont_c2p : Continuous (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2) := by
  unfold f1ContactToPhase
  refine Continuous.prodMk (continuous_pi fun k => by fin_cases k <;> dsimp; exact (continuous_apply 0).comp continuous_fst; exact (continuous_apply 1).comp continuous_fst; exact (continuous_apply 4).comp continuous_fst)
    (continuous_pi fun k => by fin_cases k <;> dsimp; exact continuous_snd; exact continuous_snd.mul ((continuous_apply 2).comp continuous_fst); exact continuous_snd.mul ((continuous_apply 3).comp continuous_fst))
private lemma h3m3b_comp_f {ι κ μ : Type} (C₂ : CalibratedAffineTuple κ) (h₁ : CalibratedAffineHom ι κ) (h₂ : CalibratedAffineHom κ μ) (i : ι) (y : P9Pt) (hEx : ∃ j, AtlasInChart C₂.O (h₁.f (i, y)) j ∧ atlasCoord C₂.phi (h₁.f (i, y)) j ∈ h₂.Vsrc j) : (h4CompAffHom C₂ h₁ h₂).f (i, y) = h₂.f (hEx.choose, atlasCoord C₂.phi (h₁.f (i, y)) hEx.choose) := by dsimp only [h4CompAffHom]; split_ifs; rfl
private lemma h3m3b_comp_unit {ι κ μ : Type} (C₂ : CalibratedAffineTuple κ) (h₁ : CalibratedAffineHom ι κ) (h₂ : CalibratedAffineHom κ μ) (i : ι) (k : μ) (y : P9Pt) (hEx : ∃ j, AtlasInChart C₂.O (h₁.f (i, y)) j ∧ atlasCoord C₂.phi (h₁.f (i, y)) j ∈ h₂.Vsrc j) : (h4CompAffHom C₂ h₁ h₂).unit i k y = h₂.unit hEx.choose k (atlasCoord C₂.phi (h₁.f (i, y)) hEx.choose) * h₁.unit i hEx.choose y := by dsimp only [h4CompAffHom]; split_ifs; rfl
private lemma h3m3b_comp_shift {ι κ μ : Type} (C₂ : CalibratedAffineTuple κ) (h₁ : CalibratedAffineHom ι κ) (h₂ : CalibratedAffineHom κ μ) (i : ι) (k : μ) (y : P9Pt) (hEx : ∃ j, AtlasInChart C₂.O (h₁.f (i, y)) j ∧ atlasCoord C₂.phi (h₁.f (i, y)) j ∈ h₂.Vsrc j) : (h4CompAffHom C₂ h₁ h₂).shift i k y = (h₂.unit hEx.choose k (atlasCoord C₂.phi (h₁.f (i, y)) hEx.choose))⁻¹ * h₁.shift i hEx.choose y + h₂.shift hEx.choose k (atlasCoord C₂.phi (h₁.f (i, y)) hEx.choose) := by dsimp only [h4CompAffHom]; split_ifs; rfl
private lemma h3m3b_contOn_p2c {S : Set F1PhasePt} (hS : ∀ q ∈ S, q.2 0 ≠ 0) : ContinuousOn f1PhaseToContact S :=
  continuousOn_pi.mpr fun k => by fin_cases k; exact ((continuous_apply 0).comp continuous_fst).continuousOn; exact ((continuous_apply 1).comp continuous_fst).continuousOn; exact (((continuous_apply 1).comp continuous_snd).continuousOn).div (((continuous_apply 0).comp continuous_snd).continuousOn) hS; exact (((continuous_apply 2).comp continuous_snd).continuousOn).div (((continuous_apply 0).comp continuous_snd).continuousOn) hS; exact ((continuous_apply 2).comp continuous_fst).continuousOn
private lemma h3m3b_sym_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) (hO : IsOpen V) (hC : f1IsConic V) (hSub : V ⊆ U) : f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hSub hq), hO, hC, fun r => ⟨(hP.2.2.2.1 r).1.mono hSub, fun q hq s hs => (hP.2.2.2.1 r).2 q (hSub hq) s hs⟩, fun K hK hKsub => hP.2.2.2.2 K hK (hKsub.trans hSub)⟩

private lemma h3m3b_atlasIn_open {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} {W : ι → Set P9Pt}
    (hA : IsHoloAtlas 5 U O φ) (hWo : ∀ k, IsOpen (W k)) (i : ι) :
    IsOpen {y ∈ U i | AtlasIn O φ W (i, y)} := by
  refine isOpen_iff_mem_nhds.mpr fun y ⟨_, q, hqS, hqW⟩ => ?_
  have hOpen : IsOpen (O i q.1 ∩ φ i q.1 ⁻¹' W q.1) :=
    (hA.2.2.2.1 i q.1).continuousOn.isOpen_inter_preimage (hA.2.1 i q.1).1 (hWo q.1)
  exact mem_nhds_iff.mpr ⟨O i q.1 ∩ φ i q.1 ⁻¹' W q.1,
    fun y' hy' => ⟨(hA.2.1 i q.1).2 hy'.1, (q.1, φ i q.1 y'), ⟨hy'.1, rfl⟩, hy'.2⟩,
    hOpen, ⟨hqS.1, by simpa [hqS.2] using hqW⟩⟩

private lemma h3m3b_atlasMap_open_cont {ι κ : Type}
    {U2 : κ → Set P9Pt} {O1 : ι → ι → Set P9Pt} {O2 : κ → κ → Set P9Pt}
    {φ1 : ι → ι → P9Pt → P9Pt} {φ2 : κ → κ → P9Pt → P9Pt}
    {V1 : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hA2 : IsHoloAtlas 5 U2 O2 φ2) (hV1 : ∀ i, IsOpen (V1 i))
    (hMap : IsAtlasMapOn O1 φ1 O2 φ2 V1 f) (i : ι) (j : κ) :
    IsOpen {y | y ∈ V1 i ∧ AtlasInChart O2 (f (i, y)) j} ∧
    ContinuousOn (fun y => atlasCoord φ2 (f (i, y)) j)
      {y | y ∈ V1 i ∧ AtlasInChart O2 (f (i, y)) j} := by
  have hLoc : ∀ y, y ∈ V1 i → AtlasInChart O2 (f (i, y)) j →
      (∀ᶠ y' in 𝓝 y, y' ∈ V1 i ∧ AtlasInChart O2 (f (i, y')) j) ∧
      ContinuousAt (fun y' => atlasCoord φ2 (f (i, y')) j) y := by
    intro y hy hIn
    rcases hMap.2 (i, y) hy with ⟨j0, hIn0, hDiff⟩
    have hCont0 := hDiff.continuousAt
    have hInO : atlasCoord φ2 (f (i, y)) j0 ∈ O2 j0 j :=
      (h3m3b_same_trans hA2 (h3m3b_same_symm hA2 (h3m3b_in_coord hIn0.self_of_nhds)) (h3m3b_in_coord hIn)).1
    have hEv : ∀ᶠ y' in 𝓝 y, y' ∈ V1 i ∧ AtlasInChart O2 (f (i, y')) j0 ∧
        atlasCoord φ2 (f (i, y')) j0 ∈ O2 j0 j :=
      Filter.Eventually.and ((hV1 i).mem_nhds hy)
        (hIn0.and (hCont0.preimage_mem_nhds ((hA2.2.1 j0 j).1.mem_nhds hInO)))
    refine ⟨hEv.mono fun y' ⟨hy', h0', hO'⟩ =>
      ⟨hy', (h3m3b_same_trans hA2 (h3m3b_in_coord h0')
        (⟨hO', rfl⟩ : AtlasSame O2 φ2 (j0, atlasCoord φ2 (f (i, y')) j0)
          (j, φ2 j0 j (atlasCoord φ2 (f (i, y')) j0)))).1⟩, ?_⟩
    have hComp : ContinuousAt (fun y' => φ2 j0 j (atlasCoord φ2 (f (i, y')) j0)) y :=
      ContinuousAt.comp (g := φ2 j0 j) (f := fun y' => atlasCoord φ2 (f (i, y')) j0)
        ((hA2.2.2.2.1 j0 j).continuousOn.continuousAt ((hA2.2.1 j0 j).1.mem_nhds hInO)) hCont0
    exact hComp.congr (hEv.mono fun y' ⟨_, h0', hO'⟩ =>
      (hA2.2.2.2.2.2.2.1 (f (i, y')).1 j0 j (f (i, y')).2 h0' hO').2)
  exact ⟨isOpen_iff_mem_nhds.mpr fun y hy => (hLoc y hy.1 hy.2).1,
    fun y hy => (hLoc y hy.1 hy.2).2.continuousWithinAt⟩

/-! ### Section 2: Clause (1) — Moving 2-Step Refinement Germ-Composition Transitivity -/

private lemma h3m3b_from_shift_zero
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    {Lam : ℂ} {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple α}
    {ref : α → ι} {h_from : CalibratedAffineHom α ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hO' : IsIndependentOperatorObjectV2 Lam O')
    (hR : IsOpFiniteRefinementV2 O O' ref)
    (hFb : h_from.base = id) (hFV : h_from.Vsrc = O'.UY) (hFF : h_from.f = fun p => (ref p.1, p.2))
    (hFc : IsCalibratedAffineComparison (opToCalibratedAffine O') (opToCalibratedAffine O) h_from) :
    ∃ W_f : α → Set P9Pt,
      (∀ a, IsOpen (W_f a) ∧ W_f a ⊆ O'.UY a) ∧
      (∀ a b z k, AtlasInChart O'.OY (O'.Q 0 a b z) k → atlasCoord O'.phiY (O'.Q 0 a b z) k ∈ W_f k) ∧
      ∀ a y, y ∈ W_f a → h_from.shift a (ref a) y = 0 := by
  have hA := h3m3b_at hO; have hA' := h3m3b_at hO'
  let S : α → Set P9Pt := fun a => {y ∈ O'.UY a | h_from.shift a (ref a) y = 0}
  refine ⟨fun a => interior (S a), fun a => ⟨isOpen_interior, interior_subset.trans fun _ h => h.1⟩,
    ?_, fun a y hy => (interior_subset hy).2⟩
  intro a b z k hk
  have hEvX : ∀ᶠ x in 𝓝 (0 : MPt), ∀ z' : ℂ × ℂ, AtlasInChart O'.OY (O'.Q x a b z') k →
      h_from.shift k (ref k) (atlasCoord O'.phiY (O'.Q x a b z') k) = 0 := by
    filter_upwards [hFc.2.2.2.2.2.2.2.2.2.2.2.2, hR.2.2.2.2.1, (h3m3b_cal hO).1.2.2.2, (h3m3b_cal hO).2.2.2.2.1] with
      x hFsky hRx hSkyO hLiftO z' hz'
    rcases hFsky with ⟨r1, r2, hr⟩
    rcases hr a b z' with ⟨hM, hTau⟩
    set y := atlasCoord O'.phiY (O'.Q x a b z') k
    have hyU : y ∈ O'.UY k := (hA'.2.1 k _).2 (hA'.2.2.2.2.1 _ k hz')
    have hSameO := (hRx a b z').2 k hz'
    have hInO : AtlasInChart O.OY (O.Q x a b z') (ref k) := (h3m3b_same_symm hA hSameO.1).1
    have hSameF : AtlasSame O.OY O.phiY (O.Q x a b z') (O.Q x (r1 a z'.1).1 (r2 b z'.2).1 ((r1 a z'.1).2, (r2 b z'.2).2)) := by
      rcases hM with ⟨p0, hp0S, hp0V, hp0F⟩
      have hS0 := hFc.2.2.2.2.2.1.1 (k, y) p0 (hFV ▸ hyU) hp0V
        (h3m3b_same_trans hA' (h3m3b_same_symm hA' (h3m3b_in_coord hz')) hp0S)
      dsimp only [opToCalibratedAffine] at hp0F hS0
      rw [hFb, id_eq] at hp0F; rw [hFF] at hS0 hp0F
      exact h3m3b_same_trans hA (h3m3b_same_symm hA hSameO.1) (h3m3b_same_trans hA hS0 hp0F)
    have hP1 := hSkyO.2.1.1 a b z' (r1 a z'.1).1 (r2 b z'.2).1 ((r1 a z'.1).2, (r2 b z'.2).2) hSameF
    have hInO' : AtlasInChart O.OY (O.Q x (r1 a z'.1).1 (r2 b z'.2).1 ((r1 a z'.1).2, (r2 b z'.2).2)) (ref k) :=
      (h3m3b_same_trans hA (h3m3b_same_symm hA hSameF) (h3m3b_in_coord hInO)).1
    have hTauEq : O.tau x (r1 a z'.1).1 (r2 b z'.2).1 ((r1 a z'.1).2, (r2 b z'.2).2) (ref k) = O.tau x a b z' (ref k) := by
      have hT1 : ∀ (a1 a2 b1 : Bool) (u1 u2 v : ℂ), P1Same a1 u1 a2 u2 →
          AtlasInChart O.OY (O.Q x a1 b1 (u1, v)) (ref k) → AtlasInChart O.OY (O.Q x a2 b1 (u2, v)) (ref k) →
          O.tau x a1 b1 (u1, v) (ref k) = O.tau x a2 b1 (u2, v) (ref k) := by
        intro a1 a2 b1 u1 u2 v hP h1 h2
        rcases hP with ⟨rfl, rfl⟩ | ⟨hne, hu, rfl⟩
        · rfl
        · cases a1 <;> cases a2
          · exact (hne rfl).elim
          · exact hLiftO.2.1 b1 (u1, v) (ref k) hu h1 h2
          · exact by simpa [opToCalibratedAffine, inv_inv] using (hLiftO.2.1 b1 (u1⁻¹, v) (ref k) (inv_ne_zero hu) h2 (by dsimp only [opToCalibratedAffine]; simpa [inv_inv] using h1)).symm
          · exact (hne rfl).elim
      have hT2 : ∀ (a2 b1 b2 : Bool) (u v1 v2 : ℂ), P1Same b1 v1 b2 v2 →
          AtlasInChart O.OY (O.Q x a2 b1 (u, v1)) (ref k) → AtlasInChart O.OY (O.Q x a2 b2 (u, v2)) (ref k) →
          O.tau x a2 b1 (u, v1) (ref k) = O.tau x a2 b2 (u, v2) (ref k) := by
        intro a2 b1 b2 u v1 v2 hP h1 h2
        rcases hP with ⟨rfl, rfl⟩ | ⟨hne, hv, rfl⟩
        · rfl
        · cases b1 <;> cases b2
          · exact (hne rfl).elim
          · exact hLiftO.2.2.1 a2 (u, v1) (ref k) hv h1 h2
          · exact by simpa [opToCalibratedAffine, inv_inv] using (hLiftO.2.2.1 a2 (u, v1⁻¹) (ref k) (inv_ne_zero hv) h2 (by dsimp only [opToCalibratedAffine]; simpa [inv_inv] using h1)).symm
          · exact (hne rfl).elim
      have hMid : AtlasInChart O.OY (O.Q x (r1 a z'.1).1 b ((r1 a z'.1).2, z'.2)) (ref k) :=
        (h3m3b_same_trans hA (hSkyO.1 (r1 a z'.1).1 b ((r1 a z'.1).2, z'.2) a b z'
          ⟨by rcases hP1.1 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩; exact Or.inl ⟨h1.symm, h2.symm⟩
              exact Or.inr ⟨h1.symm, by rw [h3]; exact inv_ne_zero h2, by rw [h3, inv_inv]⟩,
           Or.inl ⟨rfl, rfl⟩⟩) (h3m3b_in_coord hInO)).1
      exact (hT2 _ _ _ _ _ _ hP1.2 hMid hInO').symm.trans (hT1 _ _ _ _ _ _ hP1.1 hInO hMid).symm
    have hInSelf : AtlasInChart O.OY (h_from.f (k, y)) (ref k) := by
      rw [hFF]; exact (h3m3b_same_refl hA ((hR.1 k).2.1 hyU)).1
    have hT := hTau k (ref k) hz' (hFV ▸ hyU) hInSelf (by rw [hFb]; exact hInO')
    have hU1 := hAffGerm.2.2.2.2.2.1.1 hO hO' hR hFV hFF hFc hyU
    dsimp only [opToCalibratedAffine] at hT
    rw [hFb, id_eq, hTauEq, hU1, inv_one, one_mul, hSameO.2] at hT
    linear_combination -hT
  have hSubm := hAffGerm.2.2.2.2.2.1.2.2.2.2 hO' (h3m3b_sky0 hO') hk hEvX
  have hy0U : atlasCoord O'.phiY (O'.Q 0 a b z) k ∈ O'.UY k := (hA'.2.1 k _).2 (hA'.2.2.2.2.1 _ k hk)
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [(hA'.1 k).mem_nhds hy0U, hSubm] with y hyU ⟨x, hxU, z', hz', heq⟩
  exact ⟨hyU, by rw [← heq]; exact hxU z' hz'⟩

private lemma h3m3b_to_shift_eq
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    {Lam : ℂ} {κ β : Type} [Fintype β]
    {O : IndependentOperatorTuple κ} {O' : IndependentOperatorTuple β}
    {ref : β → κ} {h_to : CalibratedAffineHom κ β} {x2 : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hO' : IsIndependentOperatorObjectV2 Lam O')
    (hR : IsOpFiniteRefinementV2 O O' ref)
    (hSky : h4HasLocalSkyModuleDataV1 O x2) (hSky' : h4HasLocalSkyModuleDataV1 O' x2)
    (hNear : h4IsOpRefinementNear O O' ref x2)
    (hTV : h_to.Vtgt = O'.UY) (hTI : h_to.fInv = fun p => (ref p.1, p.2))
    (hTc : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O') h_to) :
    ∃ W_t : β → Set P9Pt,
      (∀ b, IsOpen (W_t b) ∧ W_t b ⊆ O'.UY b) ∧
      (∀ a b z k, AtlasInChart O'.OY (O'.Q x2 a b z) k → atlasCoord O'.phiY (O'.Q x2 a b z) k ∈ W_t k) ∧
      ∀ b w i, w ∈ W_t b → AtlasInChart O.OY (ref b, w) i → O.phiY (ref b) i w ∈ h_to.Vsrc i →
        h_to.shift i b (O.phiY (ref b) i w) = O.u1Shift i (ref b) (O.phiY (ref b) i w) := by
  have hA' := h3m3b_at hO'
  rcases hAffGerm.2.2.2.2.2.1.2.2.2.1 hO hO' hR hSky hSky' hNear hTV hTI hTc with ⟨Φ, hΦeq, _, hΦzero⟩
  let S : β → Set P9Pt := fun b => {w ∈ O'.UY b | Φ b w = 0}
  refine ⟨fun b => interior (S b), fun b => ⟨isOpen_interior, interior_subset.trans fun _ h => h.1⟩, ?_, ?_⟩
  · intro a b z k hk
    have hSubm := hAffGerm.2.2.2.2.2.1.2.2.2.2 hO' hSky' hk hΦzero
    have hw0U : atlasCoord O'.phiY (O'.Q x2 a b z) k ∈ O'.UY k := (hA'.2.1 k _).2 (hA'.2.2.2.2.1 _ k hk)
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [(hA'.1 k).mem_nhds hw0U, hSubm] with w hwU ⟨u, hu, z', hz', heq⟩
    exact ⟨hwU, by rw [← heq]; exact hu a b z' k hz'⟩
  · intro b w i hw hIn hSrc
    have h0 := (interior_subset hw).2
    rw [hΦeq b w i (interior_subset hw).1 hIn hSrc] at h0
    exact sub_eq_zero.mp h0

private lemma h3m3b_comp_ref_germ_trans
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hh3m3a : T_j_6e_h3m3a_moving_ref_eval_and_iso_v1)
    {Lam : ℂ} {ι κ αM βM αF βF : Type} [Fintype αM] [Fintype βM] [Fintype αF] [Fintype βF]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1M : IndependentOperatorTuple αM} {O2M : IndependentOperatorTuple βM}
    {O1F : IndependentOperatorTuple αF} {O2F : IndependentOperatorTuple βF}
    {r1M : αM → ι} {r2M : βM → κ} {p1 : αF → αM} {p2 : βF → βM}
    {h_from1M : CalibratedAffineHom αM ι} {h_to2M : CalibratedAffineHom κ βM}
    {h_from1FM : CalibratedAffineHom αF αM} {h_to2FM : CalibratedAffineHom βM βF}
    {h_from1F : CalibratedAffineHom αF ι} {h_to2F : CalibratedAffineHom κ βF}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {hO : CalibratedAffineHom ι κ} {hM : CalibratedAffineHom αM βM} {hF : CalibratedAffineHom αF βF}
    {s : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1M : IsIndependentOperatorObjectV2 Lam O1M) (hO2M : IsIndependentOperatorObjectV2 Lam O2M)
    (hO1F : IsIndependentOperatorObjectV2 Lam O1F) (hO2F : IsIndependentOperatorObjectV2 Lam O2F)
    (hR1M : IsOpFiniteRefinementV2 O1 O1M r1M) (hR2M : IsOpFiniteRefinementV2 O2 O2M r2M)
    (hR1FM : IsOpFiniteRefinementV2 O1M O1F p1) (hR2FM : IsOpFiniteRefinementV2 O2M O2F p2)
    (hR1F : IsOpFiniteRefinementV2 O1 O1F (r1M ∘ p1)) (hR2F : IsOpFiniteRefinementV2 O2 O2F (r2M ∘ p2))
    (hSky2 : h4HasLocalSkyModuleDataV1 O2 (hO.base 0))
    (hSky2M : h4HasLocalSkyModuleDataV1 O2M (hO.base 0))
    (hSky2F : h4HasLocalSkyModuleDataV1 O2F (hO.base 0))
    (hNear2M : h4IsOpRefinementNear O2 O2M r2M (hO.base 0))
    (hNear2FM : h4IsOpRefinementNear O2M O2F p2 (hO.base 0))
    (hNear2F : h4IsOpRefinementNear O2 O2F (r2M ∘ p2) (hO.base 0))
    (hFMb : h_from1M.base = id) (hFMs : h_from1M.Vsrc = O1M.UY) (hFMf : h_from1M.f = fun p => (r1M p.1, p.2))
    (hFMc : IsCalibratedAffineComparison (opToCalibratedAffine O1M) (opToCalibratedAffine O1) h_from1M)
    (hTMb : h_to2M.base = id) (hTMt : h_to2M.Vtgt = O2M.UY) (hTMi : h_to2M.fInv = fun p => (r2M p.1, p.2))
    (hTMc : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2M) h_to2M)
    (hTMcov : ∀ a b z j, AtlasInChart O2.OY (O2.Q (hO.base 0) a b z) j → atlasCoord O2.phiY (O2.Q (hO.base 0) a b z) j ∈ h_to2M.Vsrc j)
    (hFFMb : h_from1FM.base = id) (hFFMs : h_from1FM.Vsrc = O1F.UY) (hFFMf : h_from1FM.f = fun p => (p1 p.1, p.2))
    (hFFMc : IsCalibratedAffineComparison (opToCalibratedAffine O1F) (opToCalibratedAffine O1M) h_from1FM)
    (hTFMb : h_to2FM.base = id) (hTFMt : h_to2FM.Vtgt = O2F.UY) (hTFMi : h_to2FM.fInv = fun p => (p2 p.1, p.2))
    (hTFMc : IsCalibratedAffineComparison (opToCalibratedAffine O2M) (opToCalibratedAffine O2F) h_to2FM)
    (hTFMcov : ∀ a b z j, AtlasInChart O2M.OY (O2M.Q (hO.base 0) a b z) j → atlasCoord O2M.phiY (O2M.Q (hO.base 0) a b z) j ∈ h_to2FM.Vsrc j)
    (hFFb : h_from1F.base = id) (hFFs : h_from1F.Vsrc = O1F.UY) (hFFf : h_from1F.f = fun p => ((r1M ∘ p1) p.1, p.2))
    (hFFc : IsCalibratedAffineComparison (opToCalibratedAffine O1F) (opToCalibratedAffine O1) h_from1F)
    (hTFb : h_to2F.base = id) (hTFt : h_to2F.Vtgt = O2F.UY) (hTFi : h_to2F.fInv = fun p => ((r2M ∘ p2) p.1, p.2))
    (hTFc : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2F) h_to2F)
    (hTFcov : ∀ a b z j, AtlasInChart O2.OY (O2.Q (hO.base 0) a b z) j → atlasCoord O2.phiY (O2.Q (hO.base 0) a b z) j ∈ h_to2F.Vsrc j)
    (hhO : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi hO s)
    (hhM : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1M) (opToCalibratedAffine O2M) rho E phi psi hM s)
    (hhF : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1F) (opToCalibratedAffine O2F) rho E phi psi hF s)
    (hCovMS : ∀ a b z i, AtlasInChart O1M.OY (O1M.Q 0 a b z) i → atlasCoord O1M.phiY (O1M.Q 0 a b z) i ∈ hM.Vsrc i)
    (hCovMT : ∀ a b z j, AtlasInChart O2M.OY (O2M.Q (hO.base 0) a b z) j → atlasCoord O2M.phiY (O2M.Q (hO.base 0) a b z) j ∈ hM.Vtgt j)
    (hCovFS : ∀ a b z i, AtlasInChart O1F.OY (O1F.Q 0 a b z) i → atlasCoord O1F.phiY (O1F.Q 0 a b z) i ∈ hF.Vsrc i)
    (hCovFT : ∀ a b z j, AtlasInChart O2F.OY (O2F.Q (hO.base 0) a b z) j → atlasCoord O2F.phiY (O2F.Q (hO.base 0) a b z) j ∈ hF.Vtgt j)
    (hGM : CalibratedAffineComparisonGermEq (opToCalibratedAffine O1M) (opToCalibratedAffine O2M) hM
      (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1M hO) h_to2M))
    (hGF : CalibratedAffineComparisonGermEq (opToCalibratedAffine O1F) (opToCalibratedAffine O2F) hF
      (h4CompAffHom (opToCalibratedAffine O2M) (h4CompAffHom (opToCalibratedAffine O1M) h_from1FM hM) h_to2FM)) :
    CalibratedAffineComparisonGermEq (opToCalibratedAffine O1F) (opToCalibratedAffine O2F) hF
      (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1F hO) h_to2F) := by
  have hA1 := h3m3b_at hO1; have hA2 := h3m3b_at hO2
  have hA1M := h3m3b_at hO1M; have hA2M := h3m3b_at hO2M
  have hA1F := h3m3b_at hO1F; have hA2F := h3m3b_at hO2F
  let C1 := opToCalibratedAffine O1; let C2 := opToCalibratedAffine O2
  let C1M := opToCalibratedAffine O1M; let C2M := opToCalibratedAffine O2M
  let h_midF := h4CompAffHom C1 h_from1F hO; let h_R := h4CompAffHom C2 h_midF h_to2F
  let h_midM := h4CompAffHom C1 h_from1M hO; let h_Mcomp := h4CompAffHom C2 h_midM h_to2M
  let h_midFM := h4CompAffHom C1M h_from1FM hM; let h_Fcomp := h4CompAffHom C2M h_midFM h_to2FM
  have hBaseEq : hF.base =ᶠ[𝓝 0] h_R.base := by
    have h1 : hF.base =ᶠ[𝓝 0] hM.base := by simpa [h_Fcomp, h_midFM, h4CompAffHom, hFFMb, hTFMb] using hGF.1
    have h2 : hM.base =ᶠ[𝓝 0] hO.base := by simpa [h_Mcomp, h_midM, h4CompAffHom, hFMb, hTMb] using hGM.1
    exact h1.trans (by simpa [h_R, h_midF, h4CompAffHom, hFFb, hTFb] using h2)
  have hF0 : hF.base 0 = hO.base 0 := by simpa [h_R, h_midF, h4CompAffHom, hFFb, hTFb] using hBaseEq.self_of_nhds
  have hEvalTriple : ∀ {ι' κ' α' β' : Type} [Fintype α'] [Fintype β']
      (X1 : IndependentOperatorTuple ι') (X2 : IndependentOperatorTuple κ')
      (X1' : IndependentOperatorTuple α') (X2' : IndependentOperatorTuple β')
      (r1 : α' → ι') (r2 : β' → κ')
      (hf : CalibratedAffineHom α' ι') (ht : CalibratedAffineHom κ' β') (hh0 : CalibratedAffineHom ι' κ'),
      IsIndependentOperatorObjectV2 Lam X1 → IsIndependentOperatorObjectV2 Lam X2 →
      IsIndependentOperatorObjectV2 Lam X1' → IsIndependentOperatorObjectV2 Lam X2' →
      IsOpFiniteRefinementV2 X1 X1' r1 → IsOpFiniteRefinementV2 X2 X2' r2 →
      hf.Vsrc = X1'.UY → hf.f = (fun p => (r1 p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine X1') (opToCalibratedAffine X1) hf →
      ht.Vtgt = X2'.UY → ht.fInv = (fun p => (r2 p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine X2) (opToCalibratedAffine X2') ht →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine X1) (opToCalibratedAffine X2) rho E phi psi hh0 s →
      ∀ (a : α') (b : β') (y w : P9Pt) (i0 : ι') (y0 : P9Pt),
        y ∈ X1'.UY a → w ∈ X2'.UY b → w ∈ ht.Vsrc (r2 b) →
        hf.shift a (r1 a) y = 0 →
        (∀ j1, AtlasInChart X2.OY (r2 b, w) j1 → X2.phiY (r2 b) j1 w ∈ ht.Vsrc j1 →
          ht.shift j1 b (X2.phiY (r2 b) j1 w) = X2.u1Shift j1 (r2 b) (X2.phiY (r2 b) j1 w)) →
        y0 ∈ hh0.Vsrc i0 → AtlasSame X1.OY X1.phiY (r1 a, y) (i0, y0) →
        AtlasSame X2.OY X2.phiY (hh0.f (i0, y0)) (r2 b, w) →
        let hC := h4CompAffHom (opToCalibratedAffine X2) (h4CompAffHom (opToCalibratedAffine X1) hf hh0) ht
        y ∈ hC.Vsrc a ∧ AtlasSame X2'.OY X2'.phiY (hC.f (a, y)) (b, w) ∧
        hC.unit a b y = hh0.unit i0 (r2 b) y0 * X1.cY (r1 a) i0 y ∧
        hC.shift a b y = (hh0.unit i0 (r2 b) y0)⁻¹ * X1.u1Shift (r1 a) i0 y + hh0.shift i0 (r2 b) y0 := by
    intro ι' κ' α' β' _ _ X1 X2 X1' X2' r1 r2 hf ht hh0 hX1 hX2 hX1' hX2' hRX1 hRX2
      hfV hfF hfc htV htI htc hhh0 a b y w i0 y0 hyU hwU hwTo hfSh0 htSh hy0V hSame0 hF0'
    have hAX1 := h3m3b_at hX1; have hAX2 := h3m3b_at hX2; have hAX1' := h3m3b_at hX1'
    let hM0 := h4CompAffHom (opToCalibratedAffine X1) hf hh0
    let hC := h4CompAffHom (opToCalibratedAffine X2) hM0 ht
    have hEx1 : ∃ i1 : ι', AtlasInChart X1.OY (hf.f (a, y)) i1 ∧ atlasCoord X1.phiY (hf.f (a, y)) i1 ∈ hh0.Vsrc i1 :=
      ⟨i0, by rw [hfF]; exact hSame0.1, by rw [hfF]; simpa [atlasCoord, hSame0.2] using hy0V⟩
    have hyM : y ∈ hM0.Vsrc a := ⟨hfV ▸ hyU, hEx1⟩
    let i1 := hEx1.choose
    have hfFp : hf.f (a, y) = (r1 a, y) := congrFun hfF (a, y)
    have hi1 : AtlasInChart X1.OY (r1 a, y) i1 := hfFp ▸ hEx1.choose_spec.1
    let y1 := atlasCoord X1.phiY (r1 a, y) i1
    have hy1V : y1 ∈ hh0.Vsrc i1 := by
      change atlasCoord X1.phiY (r1 a, y) i1 ∈ hh0.Vsrc i1; rw [← hfFp]; exact hEx1.choose_spec.2
    have hMF : hM0.f (a, y) = hh0.f (i1, y1) := by
      dsimp only [hM0, h4CompAffHom, opToCalibratedAffine]; split_ifs
      exact congrArg hh0.f (Prod.ext rfl (congrArg (fun p => atlasCoord X1.phiY p i1) hfFp))
    have hS10 := h3m3b_same_trans hAX1 (h3m3b_same_symm hAX1 (h3m3b_in_coord hi1)) hSame0
    have hFMw : AtlasSame X2.OY X2.phiY (hM0.f (a, y)) (r2 b, w) := by
      rw [hMF]; exact h3m3b_same_trans hAX2 (hhh0.2.2.2.2.2.2.1.1 (i1, y1) (i0, y0) hy1V hy0V hS10) hF0'
    have hEx2 : ∃ j1 : κ', AtlasInChart X2.OY (hM0.f (a, y)) j1 ∧ atlasCoord X2.phiY (hM0.f (a, y)) j1 ∈ ht.Vsrc j1 :=
      ⟨r2 b, hFMw.1, by simpa [atlasCoord, hFMw.2] using hwTo⟩
    let j1 := hEx2.choose; have hj1 := hEx2.choose_spec.1; let w1 := atlasCoord X2.phiY (hM0.f (a, y)) j1
    have hSw1 := h3m3b_same_trans hAX2 (h3m3b_same_symm hAX2 hFMw) (h3m3b_in_coord hj1)
    have hTo2 := hAffGerm.2.2.2.2.2.1.2.2.1 hX2 hX2' hRX2 htV htI htc hwU hSw1.1 (by simpa [hSw1.2] using hEx2.choose_spec.2)
    have hFromCoc := hfc.2.2.2.2.2.2.2.2.2.2.2.1 a a (r1 a) i1 y y (hfV ▸ hyU) (hfV ▸ hyU)
      (h3m3b_same_refl hAX1' hyU) (by rw [hfF]; exact (h3m3b_same_refl hAX1 ((hRX1.1 a).2.1 hyU)).1) (by rw [hfF]; exact hi1)
    have hc1' : X1'.cY a a y = 1 := (h3m3b_cal hX1').1.2.1.1.2.1 a y hyU
    have ha1' : X1'.u1Shift a a y = 0 := (h3m3b_cal hX1').2.2.2.1.2.1 a y hyU
    have hCoordSelf : atlasCoord X1.phiY (hf.f (a, y)) (r1 a) = y := by rw [hfF]; exact (hAX1.2.2.1 (r1 a)).2 y ((hRX1.1 a).2.1 hyU)
    have hU1 := hAffGerm.2.2.2.2.2.1.1 hX1 hX1' hRX1 hfV hfF hfc hyU
    dsimp only [opToCalibratedAffine] at hFromCoc
    rw [hc1', mul_one, ha1', mul_zero, zero_add, hCoordSelf, hU1, mul_one, hfSh0, mul_zero, zero_add] at hFromCoc
    have hCoc0 := hhh0.2.2.2.2.2.2.2.2.2.2.2.2.1 i1 i0 j1 (r2 b) y1 y0 hy1V hy0V hS10 (hMF ▸ hj1) hF0'.1
    have hW1Eq : atlasCoord X2.phiY (hh0.f (i1, y1)) j1 = w1 := by simp [w1, hMF]
    dsimp only [opToCalibratedAffine] at hCoc0; rw [hW1Eq] at hCoc0
    have hC1Coc : X1.cY i1 i0 y1 * X1.cY (r1 a) i1 y = X1.cY (r1 a) i0 y :=
      (h3m3b_cal hX1).1.2.1.1.2.2 (r1 a) i1 i0 y hi1 hS10.1
    have hA1Coc : X1.u1Shift (r1 a) i0 y = X1.u1Shift i1 i0 y1 + (X1.cY i1 i0 y1)⁻¹ * X1.u1Shift (r1 a) i1 y :=
      (h3m3b_cal hX1).2.2.2.1.2.2 (r1 a) i1 i0 y hi1 hS10.1
    have hY1 : atlasCoord X1.phiY (hf.f (a, y)) i1 = y1 :=
      congrArg (fun p => atlasCoord X1.phiY p i1) hfFp
    have hU_eq : hC.unit a b y = hh0.unit i0 (r2 b) y0 * X1.cY (r1 a) i0 y := by
      dsimp only [hC, h4CompAffHom, opToCalibratedAffine]; split_ifs
      change ht.unit j1 b w1 * hM0.unit a j1 y = _
      dsimp only [hM0, h4CompAffHom, opToCalibratedAffine]; split_ifs
      have hTu : ht.unit j1 b w1 = X2.cY j1 (r2 b) w1 := by simpa [w1, hSw1.2] using hTo2.2
      change ht.unit j1 b w1 * (hh0.unit i1 j1 (atlasCoord X1.phiY (hf.f (a, y)) i1) * hf.unit a i1 y) = _
      rw [hTu, hY1, hFromCoc.1]
      calc X2.cY j1 (r2 b) w1 * (hh0.unit i1 j1 y1 * X1.cY (r1 a) i1 y)
          = (X2.cY j1 (r2 b) w1 * hh0.unit i1 j1 y1) * X1.cY (r1 a) i1 y := by ring
        _ = (hh0.unit i0 (r2 b) y0 * X1.cY i1 i0 y1) * X1.cY (r1 a) i1 y := by rw [← hCoc0.1]
        _ = hh0.unit i0 (r2 b) y0 * (X1.cY i1 i0 y1 * X1.cY (r1 a) i1 y) := by ring
        _ = hh0.unit i0 (r2 b) y0 * X1.cY (r1 a) i0 y := by rw [hC1Coc]
    have hSh_eq : hC.shift a b y = (hh0.unit i0 (r2 b) y0)⁻¹ * X1.u1Shift (r1 a) i0 y + hh0.shift i0 (r2 b) y0 := by
      dsimp only [hC, h4CompAffHom, opToCalibratedAffine]; split_ifs
      change (ht.unit j1 b w1)⁻¹ * hM0.shift a j1 y + ht.shift j1 b w1 = _
      dsimp only [hM0, h4CompAffHom, opToCalibratedAffine]; split_ifs
      have hTu : ht.unit j1 b w1 = X2.cY j1 (r2 b) w1 := by simpa [w1, hSw1.2] using hTo2.2
      have hTs : ht.shift j1 b w1 = X2.u1Shift j1 (r2 b) w1 := by
        have h1 := htSh j1 hSw1.1 (by rw [hSw1.2]; exact hEx2.choose_spec.2)
        change ht.shift j1 b (atlasCoord X2.phiY (hM0.f (a, y)) j1) =
          X2.u1Shift j1 (r2 b) (atlasCoord X2.phiY (hM0.f (a, y)) j1)
        rwa [hSw1.2] at h1
      have hProdInv : (X2.cY j1 (r2 b) w1)⁻¹ * (hh0.unit i1 j1 y1)⁻¹ =
          (hh0.unit i0 (r2 b) y0)⁻¹ * (X1.cY i1 i0 y1)⁻¹ := by rw [← mul_inv, ← mul_inv, hCoc0.1, mul_comm]
      change (ht.unit j1 b w1)⁻¹ * ((hh0.unit i1 j1 (atlasCoord X1.phiY (hf.f (a, y)) i1))⁻¹ * hf.shift a i1 y +
          hh0.shift i1 j1 (atlasCoord X1.phiY (hf.f (a, y)) i1)) + ht.shift j1 b w1 = _
      rw [hTu, hTs, hY1, hFromCoc.2]
      calc (X2.cY j1 (r2 b) w1)⁻¹ * ((hh0.unit i1 j1 y1)⁻¹ * X1.u1Shift (r1 a) i1 y + hh0.shift i1 j1 y1) + X2.u1Shift j1 (r2 b) w1
          = ((X2.cY j1 (r2 b) w1)⁻¹ * (hh0.unit i1 j1 y1)⁻¹) * X1.u1Shift (r1 a) i1 y +
            ((X2.cY j1 (r2 b) w1)⁻¹ * hh0.shift i1 j1 y1 + X2.u1Shift j1 (r2 b) w1) := by ring
        _ = ((hh0.unit i0 (r2 b) y0)⁻¹ * (X1.cY i1 i0 y1)⁻¹) * X1.u1Shift (r1 a) i1 y +
            ((hh0.unit i0 (r2 b) y0)⁻¹ * X1.u1Shift i1 i0 y1 + hh0.shift i0 (r2 b) y0) := by rw [hProdInv, ← hCoc0.2]
        _ = (hh0.unit i0 (r2 b) y0)⁻¹ * (X1.u1Shift i1 i0 y1 + (X1.cY i1 i0 y1)⁻¹ * X1.u1Shift (r1 a) i1 y) + hh0.shift i0 (r2 b) y0 := by ring
        _ = (hh0.unit i0 (r2 b) y0)⁻¹ * X1.u1Shift (r1 a) i0 y + hh0.shift i0 (r2 b) y0 := by rw [← hA1Coc]
    have hCf_eq : hC.f (a, y) = ht.f (j1, w1) := h3m3b_comp_f (opToCalibratedAffine X2) hM0 ht a y hEx2
    refine ⟨⟨hyM, hEx2⟩, by rw [hCf_eq]; simpa [w1, hSw1.2] using hTo2.1, hU_eq, hSh_eq⟩
  rcases h3m3b_from_shift_zero hAffGerm hO1 hO1M hR1M hFMb hFMs hFMf hFMc with ⟨WfM, hWfMo, hWfMc, hWfM0⟩
  rcases h3m3b_from_shift_zero hAffGerm hO1M hO1F hR1FM hFFMb hFFMs hFFMf hFFMc with ⟨WfFM, hWfFMo, hWfFMc, hWfFM0⟩
  rcases h3m3b_from_shift_zero hAffGerm hO1 hO1F hR1F hFFb hFFs hFFf hFFc with ⟨WfF, hWfFo, hWfFc, hWfF0⟩
  rcases h3m3b_to_shift_eq hAffGerm hO2 hO2M hR2M hSky2 hSky2M hNear2M hTMt hTMi hTMc with ⟨WtM, hWtMo, hWtMc, hWtMeq⟩
  rcases h3m3b_to_shift_eq hAffGerm hO2M hO2F hR2FM hSky2M hSky2F hNear2FM hTFMt hTFMi hTFMc with ⟨WtFM, hWtFMo, hWtFMc, hWtFMeq⟩
  rcases h3m3b_to_shift_eq hAffGerm hO2 hO2F hR2F hSky2 hSky2F hNear2F hTFt hTFi hTFc with ⟨WtF, hWtFo, hWtFc, hWtFeq⟩
  rcases hGM with ⟨_, WM, hWMn, _, hWMm, hWMu⟩
  rcases hGF with ⟨_, WF, hWFn, _, hWFm, hWFu⟩
  let WtAll : βF → Set P9Pt := fun b =>
    O2F.UY b ∩ hF.Vtgt b ∩ hM.Vtgt (p2 b) ∩ WtF b ∩ WtFM b ∩ WtM (p2 b) ∩
      h_to2F.Vsrc (r2M (p2 b)) ∩ h_to2M.Vsrc (r2M (p2 b)) ∩ h_to2FM.Vsrc (p2 b)
  have hWtAllO : ∀ b, IsOpen (WtAll b) := fun b =>
    ((((((((hA2F.1 b).inter (hhF.2.2.2.2.2.1.1 b).1).inter (hhM.2.2.2.2.2.1.1 (p2 b)).1).inter
      (hWtFo b).1).inter (hWtFMo b).1).inter (hWtMo (p2 b)).1).inter
      (hTFc.2.2.2.1.1 (r2M (p2 b))).1).inter (hTMc.2.2.2.1.1 (r2M (p2 b))).1).inter
      (hTFMc.2.2.2.1.1 (p2 b)).1
  let W : αF → Set P9Pt := fun a =>
    O1F.UY a ∩ hF.Vsrc a ∩ hM.Vsrc (p1 a) ∩ WfFM a ∩ WfF a ∩ WfM (p1 a) ∩
      {y ∈ O1F.UY a | AtlasIn O1F.OY O1F.phiY WF (a, y)} ∩
      {y ∈ O1F.UY a | AtlasIn O1M.OY O1M.phiY WM (p1 a, y)} ∩
      {y ∈ O1F.UY a | AtlasIn O1.OY O1.phiY hO.Vsrc (r1M (p1 a), y)} ∩
      {y ∈ hF.Vsrc a | AtlasIn O2F.OY O2F.phiY WtAll (hF.f (a, y))}
  have hWO : ∀ a, IsOpen (W a) := fun a => by
    have hO_WM : IsOpen {y ∈ O1F.UY a | AtlasIn O1M.OY O1M.phiY WM (p1 a, y)} := by
      have hEq : {y ∈ O1F.UY a | AtlasIn O1M.OY O1M.phiY WM (p1 a, y)} =
          O1F.UY a ∩ {y ∈ O1M.UY (p1 a) | AtlasIn O1M.OY O1M.phiY WM (p1 a, y)} := by
        ext y; exact ⟨fun h => ⟨h.1, (hR1FM.1 a).2.1 h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
      rw [hEq]; exact (hA1F.1 a).inter (h3m3b_atlasIn_open hA1M (fun k => (hWMn.1 k).1) (p1 a))
    have hO_hO : IsOpen {y ∈ O1F.UY a | AtlasIn O1.OY O1.phiY hO.Vsrc (r1M (p1 a), y)} := by
      have hEq : {y ∈ O1F.UY a | AtlasIn O1.OY O1.phiY hO.Vsrc (r1M (p1 a), y)} =
          O1F.UY a ∩ {y ∈ O1.UY (r1M (p1 a)) | AtlasIn O1.OY O1.phiY hO.Vsrc (r1M (p1 a), y)} := by
        ext y; exact ⟨fun h => ⟨h.1, (hR1F.1 a).2.1 h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
      rw [hEq]; exact (hA1F.1 a).inter (h3m3b_atlasIn_open hA1 (fun k => (hhO.2.2.2.2.1.1 k).1) (r1M (p1 a)))
    have hO_Wt : IsOpen {y ∈ hF.Vsrc a | AtlasIn O2F.OY O2F.phiY WtAll (hF.f (a, y))} := by
      refine isOpen_iff_mem_nhds.mpr fun y ⟨hyV, q, hqS, hqW⟩ => ?_
      have hOC := h3m3b_atlasMap_open_cont hA2F (fun k => (hhF.2.2.2.2.1.1 k).1) hhF.2.2.2.2.2.2.1 a q.1
      have hWo := hOC.2.isOpen_inter_preimage hOC.1 (hWtAllO q.1)
      exact mem_nhds_iff.mpr ⟨_, fun y' hy' => ⟨hy'.1.1, (q.1, atlasCoord O2F.phiY (hF.f (a, y')) q.1),
        h3m3b_in_coord hy'.1.2, hy'.2⟩, hWo, ⟨⟨hyV, hqS.1⟩, by simpa [atlasCoord, hqS.2] using hqW⟩⟩
    exact (((((((((hA1F.1 a).inter (hhF.2.2.2.2.1.1 a).1).inter (hhM.2.2.2.2.1.1 (p1 a)).1).inter
      (hWfFMo a).1).inter (hWfFo a).1).inter (hWfMo (p1 a)).1).inter
      (h3m3b_atlasIn_open hA1F (fun k => (hWFn.1 k).1) a)).inter hO_WM).inter hO_hO).inter hO_Wt
  have hPointEq : ∀ a y, y ∈ W a →
      y ∈ hF.Vsrc a ∧ y ∈ h_R.Vsrc a ∧
      AtlasSame O2F.OY O2F.phiY (hF.f (a, y)) (h_R.f (a, y)) ∧
      (∀ q, AtlasMapsTo O1F.OY O1F.phiY O2F.OY O2F.phiY hF.Vsrc hF.f (a, y) q ↔
        AtlasMapsTo O1F.OY O1F.phiY O2F.OY O2F.phiY h_R.Vsrc h_R.f (a, y) q) ∧
      (∀ b, AtlasInChart O2F.OY (hF.f (a, y)) b → AtlasInChart O2F.OY (h_R.f (a, y)) b →
        h_R.unit a b y = hF.unit a b y ∧ h_R.shift a b y = hF.shift a b y) := by
    intro a y hyW
    have hyU : y ∈ O1F.UY a := hyW.1.1.1.1.1.1.1.1.1
    have hyVF : y ∈ hF.Vsrc a := hyW.1.1.1.1.1.1.1.1.2
    have hyVM : y ∈ hM.Vsrc (p1 a) := hyW.1.1.1.1.1.1.1.2
    rcases hyW.1.2.2 with ⟨⟨i0, y0⟩, hSame0, hy0V⟩
    rcases hyW.2.2 with ⟨⟨b0, w0⟩, hF0S, hw0All⟩
    have hE1 := hh3m3a.2.1 hO1M hO2M hO1F hO2F hR1FM hR2FM hFFMs hFFMf hFFMc hTFMt hTFMi hTFMc hhM hhF
      hWFm (fun i1 i2 j y1 y2 h1 h2 h3 h4 h5 h6 => (hWFu i1 i2 j y1 y2 h1 h2 h3 h4 h5 h6).1)
      hyVF hw0All.1.1.1.1.1.1.1.2 hw0All.2 hyW.1.1.1.2.2 hyVM (h3m3b_same_refl hA1M ((hR1FM.1 a).2.1 hyU))
    have hInvF0 : AtlasSame O1F.OY O1F.phiY (hF.fInv (b0, w0)) (a, y) := by
      rcases hhF.2.2.2.2.2.2.2.2.1 (a, y) (b0, w0) ⟨(a, y), h3m3b_same_refl hA1F hyU, hyVF, hF0S⟩ with
        ⟨q0, hq0S, hq0V, hq0I⟩
      exact h3m3b_same_trans hA1F (hhF.2.2.2.2.2.2.2.1.1 (b0, w0) q0 hw0All.1.1.1.1.1.1.1.2 hq0V hq0S) hq0I
    have hMSame0 : AtlasSame O2M.OY O2M.phiY (hM.f (p1 a, y)) (p2 b0, w0) := hE1.1.mp hInvF0
    have hE2 := hh3m3a.2.1 hO1 hO2 hO1M hO2M hR1M hR2M hFMs hFMf hFMc hTMt hTMi hTMc hhO hhM
      hWMm (fun i1 i2 j y1 y2 h1 h2 h3 h4 h5 h6 => (hWMu i1 i2 j y1 y2 h1 h2 h3 h4 h5 h6).1)
      hyVM hw0All.1.1.1.1.1.1.2 hw0All.1.2 hyW.1.1.2.2 hy0V hSame0
    have hInvM0 : AtlasSame O1M.OY O1M.phiY (hM.fInv (p2 b0, w0)) (p1 a, y) := by
      rcases hhM.2.2.2.2.2.2.2.2.1 (p1 a, y) (p2 b0, w0) ⟨(p1 a, y), h3m3b_same_refl hA1M ((hR1FM.1 a).2.1 hyU), hyVM, hMSame0⟩ with
        ⟨q0, hq0S, hq0V, hq0I⟩
      exact h3m3b_same_trans hA1M (hhM.2.2.2.2.2.2.2.1.1 (p2 b0, w0) q0 hw0All.1.1.1.1.1.1.2 hq0V hq0S) hq0I
    have hOSame0 : AtlasSame O2.OY O2.phiY (hO.f (i0, y0)) (r2M (p2 b0), w0) := hE2.1.mp hInvM0
    have hEvFM := hEvalTriple O1M O2M O1F O2F p1 p2 h_from1FM h_to2FM hM hO1M hO2M hO1F hO2F hR1FM hR2FM
      hFFMs hFFMf hFFMc hTFMt hTFMi hTFMc hhM a b0 y w0 (p1 a) y hyU hw0All.1.1.1.1.1.1.1.1 hw0All.2
      (hWfFM0 a y hyW.1.1.1.1.1.1.2) (fun j1 h1 h2 => hWtFMeq b0 w0 j1 hw0All.1.1.1.1.2 h1 h2)
      hyVM (h3m3b_same_refl hA1M ((hR1FM.1 a).2.1 hyU)) hMSame0
    have hEvM := hEvalTriple O1 O2 O1M O2M r1M r2M h_from1M h_to2M hO hO1 hO2 hO1M hO2M hR1M hR2M
      hFMs hFMf hFMc hTMt hTMi hTMc hhO (p1 a) (p2 b0) y w0 i0 y0 ((hR1FM.1 a).2.1 hyU) ((hR2FM.1 b0).2.1 hw0All.1.1.1.1.1.1.1.1)
      hw0All.1.2 (hWfM0 (p1 a) y hyW.1.1.1.1.2) (fun j1 h1 h2 => hWtMeq (p2 b0) w0 j1 hw0All.1.1.1.2 h1 h2)
      hy0V hSame0 hOSame0
    have hEvF := hEvalTriple O1 O2 O1F O2F (r1M ∘ p1) (r2M ∘ p2) h_from1F h_to2F hO hO1 hO2 hO1F hO2F hR1F hR2F
      hFFs hFFf hFFc hTFt hTFi hTFc hhO a b0 y w0 i0 y0 hyU hw0All.1.1.1.1.1.1.1.1 hw0All.1.1.2
      (hWfF0 a y hyW.1.1.1.1.1.2) (fun j1 h1 h2 => hWtFeq b0 w0 j1 hw0All.1.1.1.1.1.2 h1 h2)
      hy0V hSame0 hOSame0
    have hSameFR : AtlasSame O2F.OY O2F.phiY (hF.f (a, y)) (h_R.f (a, y)) :=
      h3m3b_same_trans hA2F hF0S (h3m3b_same_symm hA2F hEvF.2.1)
    have hU0 : h_R.unit a b0 y = hF.unit a b0 y ∧ h_R.shift a b0 y = hF.shift a b0 y := by
      have hG1 := hWFu a a b0 y y hyVF hEvFM.1 hyW.1.1.1.2.2 (h3m3b_same_refl hA1F hyU) hF0S.1 hEvFM.2.1.1
      have hG2 := hWMu (p1 a) (p1 a) (p2 b0) y y hyVM hEvM.1 hyW.1.1.2.2 (h3m3b_same_refl hA1M ((hR1FM.1 a).2.1 hyU)) hMSame0.1 hEvM.2.1.1
      have hc1F : O1F.cY a a y = 1 := (h3m3b_cal hO1F).1.2.1.1.2.1 a y hyU
      have ha1F : O1F.u1Shift a a y = 0 := (h3m3b_cal hO1F).2.2.2.1.2.1 a y hyU
      have hc1M : O1M.cY (p1 a) (p1 a) y = 1 := (h3m3b_cal hO1M).1.2.1.1.2.1 (p1 a) y ((hR1FM.1 a).2.1 hyU)
      have ha1M : O1M.u1Shift (p1 a) (p1 a) y = 0 := (h3m3b_cal hO1M).2.2.2.1.2.1 (p1 a) y ((hR1FM.1 a).2.1 hyU)
      have hG1u : h_Fcomp.unit a b0 y = hF.unit a b0 y := by
        have h1 : h_Fcomp.unit a b0 y * O1F.cY a a y = hF.unit a b0 y := hG1.1; rwa [hc1F, mul_one] at h1
      have hG1s : h_Fcomp.shift a b0 y = hF.shift a b0 y := by
        have h1 : (h_Fcomp.unit a b0 y)⁻¹ * O1F.u1Shift a a y + h_Fcomp.shift a b0 y = hF.shift a b0 y := hG1.2; rwa [ha1F, mul_zero, zero_add] at h1
      have hG2u : h_Mcomp.unit (p1 a) (p2 b0) y = hM.unit (p1 a) (p2 b0) y := by
        have h1 : h_Mcomp.unit (p1 a) (p2 b0) y * O1M.cY (p1 a) (p1 a) y = hM.unit (p1 a) (p2 b0) y := hG2.1; rwa [hc1M, mul_one] at h1
      have hG2s : h_Mcomp.shift (p1 a) (p2 b0) y = hM.shift (p1 a) (p2 b0) y := by
        have h1 : (h_Mcomp.unit (p1 a) (p2 b0) y)⁻¹ * O1M.u1Shift (p1 a) (p1 a) y + h_Mcomp.shift (p1 a) (p2 b0) y = hM.shift (p1 a) (p2 b0) y := hG2.2; rwa [ha1M, mul_zero, zero_add] at h1
      refine ⟨?_, ?_⟩
      · have hM1 : h_Mcomp.unit (p1 a) (p2 b0) y = hO.unit i0 (r2M (p2 b0)) y0 * O1.cY (r1M (p1 a)) i0 y := hEvM.2.2.1
        have hF1 : h_Fcomp.unit a b0 y = hM.unit (p1 a) (p2 b0) y * O1M.cY (p1 a) (p1 a) y := hEvFM.2.2.1
        change h_R.unit a b0 y = hF.unit a b0 y; rw [hEvF.2.2.1]; dsimp only [Function.comp_apply]
        rw [← hM1, hG2u, ← hG1u, hF1, hc1M, mul_one]
      · have hM2 : h_Mcomp.shift (p1 a) (p2 b0) y = (hO.unit i0 (r2M (p2 b0)) y0)⁻¹ * O1.u1Shift (r1M (p1 a)) i0 y + hO.shift i0 (r2M (p2 b0)) y0 := hEvM.2.2.2
        have hF2 : h_Fcomp.shift a b0 y = (hM.unit (p1 a) (p2 b0) y)⁻¹ * O1M.u1Shift (p1 a) (p1 a) y + hM.shift (p1 a) (p2 b0) y := hEvFM.2.2.2
        change h_R.shift a b0 y = hF.shift a b0 y; rw [hEvF.2.2.2]; dsimp only [Function.comp_apply]
        rw [← hM2, hG2s, ← hG1s, hF2, ha1M, mul_zero, zero_add]
    refine ⟨hyVF, hEvF.1, hSameFR, fun q => ?_, fun b hInF hInR => ?_⟩
    · constructor
      · rintro ⟨p0, hp0S, hp0V, hp0F⟩
        have hSF := h3m3b_same_trans hA2F (hhF.2.2.2.2.2.2.1.1 (a, y) p0 hyVF hp0V hp0S) hp0F
        exact ⟨(a, y), h3m3b_same_refl hA1F hyU, hEvF.1, h3m3b_same_trans hA2F (h3m3b_same_symm hA2F hSameFR) hSF⟩
      · rintro ⟨⟨a0, y0p⟩, hp0S, ⟨⟨_, hEx1p⟩, hEx2p⟩, hp0F⟩
        let p0 : αF × P9Pt := (a0, y0p)
        have hMidFp : h_midF.f p0 = hO.f (hEx1p.choose, atlasCoord O1.phiY (h_from1F.f p0) hEx1p.choose) :=
          h3m3b_comp_f C1 h_from1F hO a0 y0p hEx1p
        have hRFp : h_R.f p0 = h_to2F.f (hEx2p.choose, atlasCoord O2.phiY (h_midF.f p0) hEx2p.choose) :=
          h3m3b_comp_f C2 h_midF h_to2F a0 y0p hEx2p
        have hS0p : AtlasSame O1.OY O1.phiY (hEx1p.choose, atlasCoord O1.phiY (h_from1F.f p0) hEx1p.choose) (i0, y0) := by
          have hS := h3m3b_same_symm hA1F hp0S
          have hFFp0 : h_from1F.f p0 = ((r1M ∘ p1) p0.1, p0.2) := congrFun hFFf p0
          have hIn1p : AtlasInChart O1.OY ((r1M ∘ p1) p0.1, p0.2) hEx1p.choose := hFFp0 ▸ hEx1p.choose_spec.1
          have hC1p : atlasCoord O1.phiY (h_from1F.f p0) hEx1p.choose = atlasCoord O1.phiY ((r1M ∘ p1) p0.1, p0.2) hEx1p.choose :=
            congrArg (fun p => atlasCoord O1.phiY p hEx1p.choose) hFFp0
          rw [hC1p]
          exact h3m3b_same_trans hA1 (h3m3b_same_symm hA1 (h3m3b_in_coord hIn1p))
            (h3m3b_same_trans hA1 ⟨(hR1F.2.1 p0.1 a).1 hS.1, (hR1F.2.2.2.2.2.2.1 p0.1 a p0.2 hS.1).1.symm.trans hS.2⟩ hSame0)
        have hS2p : AtlasSame O2.OY O2.phiY (hEx2p.choose, atlasCoord O2.phiY (h_midF.f p0) hEx2p.choose) (r2M (p2 b0), w0) := by
          have h1 : AtlasSame O2.OY O2.phiY (hO.f (hEx1p.choose, atlasCoord O1.phiY (h_from1F.f p0) hEx1p.choose))
              (hEx2p.choose, atlasCoord O2.phiY (h_midF.f p0) hEx2p.choose) := by
            rw [← hMidFp]; exact h3m3b_in_coord hEx2p.choose_spec.1
          exact h3m3b_same_trans hA2 (h3m3b_same_symm hA2 h1)
            (h3m3b_same_trans hA2 (hhO.2.2.2.2.2.2.1.1 _ (i0, y0) hEx1p.choose_spec.2 hy0V hS0p) hOSame0)
        have hEx2p2 : atlasCoord O2.phiY (h_midF.f p0) hEx2p.choose ∈ h_to2F.Vsrc hEx2p.choose := hEx2p.choose_spec.2
        have hTo0 := hAffGerm.2.2.2.2.2.1.2.2.1 hO2 hO2F hR2F hTFt hTFi hTFc hw0All.1.1.1.1.1.1.1.1
          (h3m3b_same_symm hA2 hS2p).1 ((h3m3b_same_symm hA2 hS2p).2.symm ▸ hEx2p2)
        have hRp0 : AtlasSame O2F.OY O2F.phiY (h_R.f p0) (b0, w0) := by
          rw [hRFp]; simpa [(h3m3b_same_symm hA2 hS2p).2] using hTo0.1
        exact ⟨(a, y), h3m3b_same_refl hA1F hyU, hyVF,
          h3m3b_same_trans hA2F hF0S (h3m3b_same_trans hA2F (h3m3b_same_symm hA2F hRp0) hp0F)⟩
    · have hCocF := hhF.2.2.2.2.2.2.2.2.2.2.2.2.1 a a b0 b y y hyVF hyVF (h3m3b_same_refl hA1F hyU) hF0S.1 hInF
      have hC1F : O1F.cY a a y = 1 := (h3m3b_cal hO1F).1.2.1.1.2.1 a y hyU
      have hA1F' : O1F.u1Shift a a y = 0 := (h3m3b_cal hO1F).2.2.2.1.2.1 a y hyU
      have hF0S2 : atlasCoord O2F.phiY (hF.f (a, y)) b0 = w0 := hF0S.2
      dsimp only [opToCalibratedAffine] at hCocF
      rw [hC1F, mul_one, hA1F', mul_zero, zero_add, hF0S2] at hCocF
      have hEvFb : h_R.unit a b y = O2F.cY b0 b w0 * h_R.unit a b0 y ∧
          h_R.shift a b y = (O2F.cY b0 b w0)⁻¹ * h_R.shift a b0 y + O2F.u1Shift b0 b w0 := by
        rcases hEvF.1 with ⟨_, hEx2⟩
        let j1 := hEx2.choose; let w1 := atlasCoord O2.phiY (h_midF.f (a, y)) j1
        have hRFay : h_R.f (a, y) = h_to2F.f (j1, w1) := h3m3b_comp_f C2 h_midF h_to2F a y hEx2
        have hInR1 : AtlasInChart O2F.OY (h_to2F.f (j1, w1)) b := hRFay ▸ hInR
        have hInR0 : AtlasInChart O2F.OY (h_to2F.f (j1, w1)) b0 := hRFay ▸ hEvF.2.1.1
        have hEqW0 : atlasCoord O2F.phiY (h_to2F.f (j1, w1)) b0 = w0 := by rw [← hRFay]; exact hEvF.2.1.2
        have hTC := hTFc.2.2.2.2.2.2.2.2.2.2.2.1 j1 j1 b0 b w1 w1 hEx2.choose_spec.2 hEx2.choose_spec.2
          (h3m3b_same_refl hA2 ((hTFc.2.2.2.1.1 j1).2 hEx2.choose_spec.2)) hInR0 hInR1
        have hc2j : O2.cY j1 j1 w1 = 1 := (h3m3b_cal hO2).1.2.1.1.2.1 j1 w1 ((hTFc.2.2.2.1.1 j1).2 hEx2.choose_spec.2)
        have ha2j : O2.u1Shift j1 j1 w1 = 0 := (h3m3b_cal hO2).2.2.2.1.2.1 j1 w1 ((hTFc.2.2.2.1.1 j1).2 hEx2.choose_spec.2)
        dsimp only [opToCalibratedAffine] at hTC; rw [hc2j, mul_one, ha2j, mul_zero, zero_add, hEqW0] at hTC
        have hRU : ∀ b', h_R.unit a b' y = h_to2F.unit j1 b' w1 * h_midF.unit a j1 y :=
          fun b' => h3m3b_comp_unit C2 h_midF h_to2F a b' y hEx2
        have hRSh : ∀ b', h_R.shift a b' y = (h_to2F.unit j1 b' w1)⁻¹ * h_midF.shift a j1 y + h_to2F.shift j1 b' w1 :=
          fun b' => h3m3b_comp_shift C2 h_midF h_to2F a b' y hEx2
        rw [hRU b, hRU b0, hRSh b, hRSh b0]
        refine ⟨by rw [hTC.1]; ring, ?_⟩
        calc (h_to2F.unit j1 b w1)⁻¹ * h_midF.shift a j1 y + h_to2F.shift j1 b w1
            = (O2F.cY b0 b w0 * h_to2F.unit j1 b0 w1)⁻¹ * h_midF.shift a j1 y +
              ((O2F.cY b0 b w0)⁻¹ * h_to2F.shift j1 b0 w1 + O2F.u1Shift b0 b w0) := by rw [hTC.1, hTC.2]
          _ = (O2F.cY b0 b w0)⁻¹ * ((h_to2F.unit j1 b0 w1)⁻¹ * h_midF.shift a j1 y + h_to2F.shift j1 b0 w1) +
              O2F.u1Shift b0 b w0 := by rw [mul_inv]; ring
      exact ⟨by rw [hEvFb.1, hU0.1, ← hCocF.1], by rw [hEvFb.2, hU0.2, ← hCocF.2]⟩
  have hWNb : IsAtlasNbhd O1F.UY O1F.OY O1F.phiY W {p | ∃ a b z, p = O1F.Q 0 a b z} :=
    ⟨fun a => ⟨hWO a, fun _ hy => hy.1.1.1.1.1.1.1.1.1⟩, by
      rintro p ⟨a, b, z, rfl⟩
      have hu := h3m3b_sky_self_in (h3m3b_sky0 hO1F) a b z
      let u := (O1F.Q 0 a b z).1
      set y := atlasCoord O1F.phiY (O1F.Q 0 a b z) u
      have hyU : y ∈ O1F.UY u := (hA1F.2.1 u _).2 (hA1F.2.2.2.2.1 _ u hu)
      have hSameFM := (((h3m3b_near0 hR1FM).self_of_nhds).1 a b z).2 u hu |>.1
      have hInM := (h3m3b_same_symm hA1M hSameFM).1; have hEqM := (h3m3b_same_symm hA1M hSameFM).2
      have hSameO := (((h3m3b_near0 hR1F).self_of_nhds).1 a b z).2 u hu |>.1
      have hInWt : AtlasIn O2F.OY O2F.phiY WtAll (hF.f (u, y)) := by
        rcases hhF.2.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨r1, r2, hr⟩
        rcases (hr a b z).1 with ⟨p0, hp0S, hp0V, hp0F⟩
        have hSF := h3m3b_same_trans hA2F (hhF.2.2.2.2.2.2.1.1 (u, y) p0 (hCovFS a b z u hu) hp0V
          (h3m3b_same_trans hA1F (h3m3b_same_symm hA1F (h3m3b_in_coord hu)) hp0S)) (hF0 ▸ hp0F)
        let a' := (r1 a z.1).1; let b' := (r2 b z.2).1; let z' := ((r1 a z.1).2, (r2 b z.2).2)
        have hb0 := h3m3b_sky_self_in hSky2F a' b' z'
        let b0 := (O2F.Q (hO.base 0) a' b' z').1; set w0 := atlasCoord O2F.phiY (O2F.Q (hO.base 0) a' b' z') b0
        have hw0U : w0 ∈ O2F.UY b0 := (hA2F.2.1 b0 _).2 (hA2F.2.2.2.2.1 _ b0 hb0)
        have hS2M := ((hNear2FM.self_of_nhds).1 a' b' z').2 b0 hb0 |>.1
        have hIn2M := (h3m3b_same_symm hA2M hS2M).1; have hEq2M := (h3m3b_same_symm hA2M hS2M).2
        have hS2O := ((hNear2F.self_of_nhds).1 a' b' z').2 b0 hb0 |>.1
        have hIn2O := (h3m3b_same_symm hA2 hS2O).1; have hEq2O := (h3m3b_same_symm hA2 hS2O).2
        exact ⟨(b0, w0), h3m3b_same_trans hA2F hSF (h3m3b_in_coord hb0),
          ⟨⟨⟨⟨⟨⟨⟨⟨hw0U, hCovFT a' b' z' b0 hb0⟩, hEq2M ▸ hCovMT a' b' z' (p2 b0) hIn2M⟩,
            hWtFc a' b' z' b0 hb0⟩, hWtFMc a' b' z' b0 hb0⟩, hEq2M ▸ hWtMc a' b' z' (p2 b0) hIn2M⟩,
            hEq2O ▸ hTFcov a' b' z' (r2M (p2 b0)) hIn2O⟩, hEq2O ▸ hTMcov a' b' z' (r2M (p2 b0)) hIn2O⟩,
            hEq2M ▸ hTFMcov a' b' z' (p2 b0) hIn2M⟩⟩
      exact ⟨(u, y), h3m3b_in_coord hu,
        ⟨⟨⟨⟨⟨⟨⟨⟨⟨hyU, hCovFS a b z u hu⟩, hEqM ▸ hCovMS a b z (p1 u) hInM⟩,
          hWfFMc a b z u hu⟩, hWfFc a b z u hu⟩, hEqM ▸ hWfMc a b z (p1 u) hInM⟩,
          ⟨hyU, let ⟨q, h1, h2⟩ := hWFn.2 _ ⟨a, b, z, rfl⟩; ⟨q, h3m3b_same_trans hA1F (h3m3b_same_symm hA1F (h3m3b_in_coord hu)) h1, h2⟩⟩⟩,
          ⟨hyU, let ⟨q, h1, h2⟩ := hWMn.2 _ ⟨a, b, z, rfl⟩; ⟨q, h3m3b_same_trans hA1M hSameFM h1, h2⟩⟩⟩,
          ⟨hyU, let ⟨q, h1, h2⟩ := hhO.2.2.2.2.1.2 _ ⟨a, b, z, rfl⟩; ⟨q, h3m3b_same_trans hA1 hSameO h1, h2⟩⟩⟩,
          ⟨hCovFS a b z u hu, hInWt⟩⟩⟩⟩
  -- Cocycle law of h_R on two equivalent points (a, y) ~ (i2, y2) mapping into target chart j.
  have hRCoc : ∀ a i2 j y y2, y ∈ h_R.Vsrc a → y2 ∈ h_R.Vsrc i2 →
      AtlasSame O1F.OY O1F.phiY (a, y) (i2, y2) →
      AtlasInChart O2F.OY (h_R.f (a, y)) j → AtlasInChart O2F.OY (h_R.f (i2, y2)) j →
      h_R.unit i2 j y2 * O1F.cY a i2 y = h_R.unit a j y ∧
      (h_R.unit i2 j y2)⁻¹ * O1F.u1Shift a i2 y + h_R.shift i2 j y2 = h_R.shift a j y := by
    intro a i2 j y y2 ⟨⟨hyU, hEx1a⟩, hEx2a⟩ ⟨⟨hy2U, hEx1b⟩, hEx2b⟩ hS hIna hInb
    let i1a := hEx1a.choose; let y1a := atlasCoord O1.phiY (h_from1F.f (a, y)) i1a
    let i1b := hEx1b.choose; let y1b := atlasCoord O1.phiY (h_from1F.f (i2, y2)) i1b
    let j1a := hEx2a.choose; let w1a := atlasCoord O2.phiY (h_midF.f (a, y)) j1a
    let j1b := hEx2b.choose; let w1b := atlasCoord O2.phiY (h_midF.f (i2, y2)) j1b
    have hMFa : h_midF.f (a, y) = hO.f (i1a, y1a) := by dsimp only [h_midF, h4CompAffHom]; split_ifs; rfl
    have hMFb : h_midF.f (i2, y2) = hO.f (i1b, y1b) := by dsimp only [h_midF, h4CompAffHom]; split_ifs; rfl
    have hC1 := hFFc.2.2.2.2.2.2.2.2.2.2.2.1 a i2 i1a i1b y y2 hyU hy2U hS hEx1a.choose_spec.1 hEx1b.choose_spec.1
    have hS1ab : AtlasSame O1.OY O1.phiY (i1a, y1a) (i1b, y1b) :=
      h3m3b_same_trans hA1 (h3m3b_same_symm hA1 (h3m3b_in_coord hEx1a.choose_spec.1))
        (h3m3b_same_trans hA1 (hFFc.2.2.2.2.2.1.1 (a, y) (i2, y2) hyU hy2U hS) (h3m3b_in_coord hEx1b.choose_spec.1))
    have hC2 := hhO.2.2.2.2.2.2.2.2.2.2.2.2.1 i1a i1b j1a j1b y1a y1b hEx1a.choose_spec.2 hEx1b.choose_spec.2
      hS1ab (hMFa ▸ hEx2a.choose_spec.1) (hMFb ▸ hEx2b.choose_spec.1)
    have hS2ab : AtlasSame O2.OY O2.phiY (j1a, w1a) (j1b, w1b) := by
      have hA : AtlasSame O2.OY O2.phiY (hO.f (i1a, y1a)) (j1a, w1a) := by rw [← hMFa]; exact h3m3b_in_coord hEx2a.choose_spec.1
      have hB : AtlasSame O2.OY O2.phiY (hO.f (i1b, y1b)) (j1b, w1b) := by rw [← hMFb]; exact h3m3b_in_coord hEx2b.choose_spec.1
      exact h3m3b_same_trans hA2 (h3m3b_same_symm hA2 hA)
        (h3m3b_same_trans hA2 (hhO.2.2.2.2.2.2.1.1 (i1a, y1a) (i1b, y1b) hEx1a.choose_spec.2 hEx1b.choose_spec.2 hS1ab) hB)
    have hRFa : h_R.f (a, y) = h_to2F.f (j1a, w1a) := by dsimp only [h_R, h4CompAffHom]; split_ifs; rfl
    have hRFb : h_R.f (i2, y2) = h_to2F.f (j1b, w1b) := by dsimp only [h_R, h4CompAffHom]; split_ifs; rfl
    have hIna' : AtlasInChart O2F.OY (h_to2F.f (j1a, w1a)) j := hRFa ▸ hIna
    have hInb' : AtlasInChart O2F.OY (h_to2F.f (j1b, w1b)) j := hRFb ▸ hInb
    have hC3 := hTFc.2.2.2.2.2.2.2.2.2.2.2.1 j1a j1b j j w1a w1b hEx2a.choose_spec.2 hEx2b.choose_spec.2 hS2ab hIna' hInb'
    have hcjj : O2F.cY j j (atlasCoord O2F.phiY (h_to2F.f (j1a, w1a)) j) = 1 :=
      (h3m3b_cal hO2F).1.2.1.1.2.1 j _ ((hA2F.2.1 j _).2 (hA2F.2.2.2.2.1 _ j hIna'))
    have hajj : O2F.u1Shift j j (atlasCoord O2F.phiY (h_to2F.f (j1a, w1a)) j) = 0 :=
      (h3m3b_cal hO2F).2.2.2.1.2.1 j _ ((hA2F.2.1 j _).2 (hA2F.2.2.2.2.1 _ j hIna'))
    dsimp only [opToCalibratedAffine] at hC1 hC2 hC3
    have hW1aEq : atlasCoord O2.phiY (hO.f (i1a, y1a)) j1a = w1a := by simp [w1a, hMFa]
    rw [hW1aEq] at hC2; rw [hcjj, one_mul, inv_one, one_mul, hajj, add_zero] at hC3
    have hRU : ∀ (u : αF) (v : P9Pt) (h1 : ∃ i, AtlasInChart C1.O (h_from1F.f (u, v)) i ∧ atlasCoord C1.phi (h_from1F.f (u, v)) i ∈ hO.Vsrc i)
        (h2 : ∃ k, AtlasInChart C2.O (h_midF.f (u, v)) k ∧ atlasCoord C2.phi (h_midF.f (u, v)) k ∈ h_to2F.Vsrc k),
        h_R.unit u j v = h_to2F.unit h2.choose j (atlasCoord O2.phiY (h_midF.f (u, v)) h2.choose) *
          (hO.unit h1.choose h2.choose (atlasCoord O1.phiY (h_from1F.f (u, v)) h1.choose) * h_from1F.unit u h1.choose v) ∧
        h_R.shift u j v = (h_to2F.unit h2.choose j (atlasCoord O2.phiY (h_midF.f (u, v)) h2.choose))⁻¹ *
          ((hO.unit h1.choose h2.choose (atlasCoord O1.phiY (h_from1F.f (u, v)) h1.choose))⁻¹ * h_from1F.shift u h1.choose v +
            hO.shift h1.choose h2.choose (atlasCoord O1.phiY (h_from1F.f (u, v)) h1.choose)) +
          h_to2F.shift h2.choose j (atlasCoord O2.phiY (h_midF.f (u, v)) h2.choose) := fun u v h1 h2 => by
      refine ⟨?_, ?_⟩
      · dsimp only [h_R, h4CompAffHom]; split_ifs
        change h_to2F.unit h2.choose j _ * h_midF.unit u h2.choose v = _
        dsimp only [h_midF, h4CompAffHom]; split_ifs; rfl
      · dsimp only [h_R, h4CompAffHom]; split_ifs
        change (h_to2F.unit h2.choose j _)⁻¹ * h_midF.shift u h2.choose v + h_to2F.shift h2.choose j _ = _
        dsimp only [h_midF, h4CompAffHom]; split_ifs; rfl
    rw [(hRU a y hEx1a hEx2a).1, (hRU i2 y2 hEx1b hEx2b).1, (hRU a y hEx1a hEx2a).2, (hRU i2 y2 hEx1b hEx2b).2]
    have hU : (h_to2F.unit j1b j w1b * (hO.unit i1b j1b y1b * h_from1F.unit i2 i1b y2)) * O1F.cY a i2 y =
        h_to2F.unit j1a j w1a * (hO.unit i1a j1a y1a * h_from1F.unit a i1a y) := by
      calc (h_to2F.unit j1b j w1b * (hO.unit i1b j1b y1b * h_from1F.unit i2 i1b y2)) * O1F.cY a i2 y
          = h_to2F.unit j1b j w1b * (hO.unit i1b j1b y1b * (h_from1F.unit i2 i1b y2 * O1F.cY a i2 y)) := by ring
        _ = h_to2F.unit j1b j w1b * ((hO.unit i1b j1b y1b * O1.cY i1a i1b y1a) * h_from1F.unit a i1a y) := by rw [hC1.1]; ring
        _ = (h_to2F.unit j1b j w1b * O2.cY j1a j1b w1a) * (hO.unit i1a j1a y1a * h_from1F.unit a i1a y) := by rw [hC2.1]; ring
        _ = h_to2F.unit j1a j w1a * (hO.unit i1a j1a y1a * h_from1F.unit a i1a y) := by rw [hC3.1]
    have hP1 : (h_to2F.unit j1b j w1b)⁻¹ * (hO.unit i1b j1b y1b)⁻¹ =
        (h_to2F.unit j1a j w1a)⁻¹ * (hO.unit i1a j1a y1a)⁻¹ * O1.cY i1a i1b y1a := by
      have hN1 := (hTFc.2.2.2.2.2.2.2.2.2.2.1 j1b w1b j hEx2b.choose_spec.2 hInb').1
      have hN2 := (hhO.2.2.2.2.2.2.2.2.2.2.2.1 i1b y1b j1b hEx1b.choose_spec.2 (hMFb ▸ hEx2b.choose_spec.1)).1
      have hN3 := (hTFc.2.2.2.2.2.2.2.2.2.2.1 j1a w1a j hEx2a.choose_spec.2 hIna').1
      have hN4 := (hhO.2.2.2.2.2.2.2.2.2.2.2.1 i1a y1a j1a hEx1a.choose_spec.2 (hMFa ▸ hEx2a.choose_spec.1)).1
      have hProd : (h_to2F.unit j1b j w1b * hO.unit i1b j1b y1b) * O1.cY i1a i1b y1a =
          h_to2F.unit j1a j w1a * hO.unit i1a j1a y1a := by
        rw [mul_assoc, hC2.1, ← mul_assoc, hC3.1]
      field_simp [hN1, hN2, hN3, hN4]; linear_combination -hProd
    have hP2 : (h_to2F.unit j1b j w1b)⁻¹ * (O2.cY j1a j1b w1a)⁻¹ = (h_to2F.unit j1a j w1a)⁻¹ := by
      rw [← mul_inv, hC3.1]
    refine ⟨hU, ?_⟩
    calc (h_to2F.unit j1b j w1b * (hO.unit i1b j1b y1b * h_from1F.unit i2 i1b y2))⁻¹ * O1F.u1Shift a i2 y +
          ((h_to2F.unit j1b j w1b)⁻¹ * ((hO.unit i1b j1b y1b)⁻¹ * h_from1F.shift i2 i1b y2 + hO.shift i1b j1b y1b) +
            h_to2F.shift j1b j w1b)
        = (h_to2F.unit j1b j w1b)⁻¹ * (hO.unit i1b j1b y1b)⁻¹ *
            ((h_from1F.unit i2 i1b y2)⁻¹ * O1F.u1Shift a i2 y + h_from1F.shift i2 i1b y2) +
          (h_to2F.unit j1b j w1b)⁻¹ * hO.shift i1b j1b y1b + h_to2F.shift j1b j w1b := by
            rw [mul_inv, mul_inv]; ring
      _ = (h_to2F.unit j1b j w1b)⁻¹ * (hO.unit i1b j1b y1b)⁻¹ *
            ((O1.cY i1a i1b y1a)⁻¹ * h_from1F.shift a i1a y + O1.u1Shift i1a i1b y1a) +
          (h_to2F.unit j1b j w1b)⁻¹ * hO.shift i1b j1b y1b + h_to2F.shift j1b j w1b := by rw [hC1.2]
      _ = ((h_to2F.unit j1b j w1b)⁻¹ * (hO.unit i1b j1b y1b)⁻¹) * (O1.cY i1a i1b y1a)⁻¹ * h_from1F.shift a i1a y +
          (h_to2F.unit j1b j w1b)⁻¹ * ((hO.unit i1b j1b y1b)⁻¹ * O1.u1Shift i1a i1b y1a + hO.shift i1b j1b y1b) +
          h_to2F.shift j1b j w1b := by ring
      _ = ((h_to2F.unit j1a j w1a)⁻¹ * (hO.unit i1a j1a y1a)⁻¹ * O1.cY i1a i1b y1a) * (O1.cY i1a i1b y1a)⁻¹ *
            h_from1F.shift a i1a y +
          (h_to2F.unit j1b j w1b)⁻¹ * ((O2.cY j1a j1b w1a)⁻¹ * hO.shift i1a j1a y1a + O2.u1Shift j1a j1b w1a) +
          h_to2F.shift j1b j w1b := by rw [hP1, hC2.2]
      _ = (h_to2F.unit j1a j w1a)⁻¹ * (hO.unit i1a j1a y1a)⁻¹ * h_from1F.shift a i1a y +
          ((h_to2F.unit j1b j w1b)⁻¹ * (O2.cY j1a j1b w1a)⁻¹) * hO.shift i1a j1a y1a +
          ((h_to2F.unit j1b j w1b)⁻¹ * O2.u1Shift j1a j1b w1a + h_to2F.shift j1b j w1b) := by
            have hcNz : O1.cY i1a i1b y1a ≠ 0 := by
              intro h0; have h1 := (h3m3b_cal hO1).1.2.1.1.2.2 i1a i1b i1a y1a hS1ab.1 (hA1.2.2.2.2.1 _ _ hS1ab.1)
              have h2 : O1.cY i1a i1a y1a = 1 := (h3m3b_cal hO1).1.2.1.1.2.1 i1a y1a ((hA1.2.1 _ _).2 hS1ab.1)
              dsimp only [opToCalibratedAffine] at h1; rw [h0, mul_zero, h2] at h1; exact one_ne_zero h1.symm
            field_simp [hcNz]; ring
      _ = (h_to2F.unit j1a j w1a)⁻¹ * ((hO.unit i1a j1a y1a)⁻¹ * h_from1F.shift a i1a y + hO.shift i1a j1a y1a) +
          h_to2F.shift j1a j w1a := by rw [hP2, hC3.2]; ring
  refine ⟨hBaseEq, W, hWNb,
    fun p ⟨⟨a, y⟩, hSp, hyW⟩ => ⟨⟨(a, y), hSp, (hPointEq a y hyW).1⟩, ⟨(a, y), hSp, (hPointEq a y hyW).2.1⟩⟩,
    fun p q ⟨⟨a, y⟩, hSp, hyW⟩ => by
      have hP := (hPointEq a y hyW).2.2.2.1 q
      constructor
      · intro ⟨p0, h1, h2, h3⟩; exact hP.mp ⟨p0, h3m3b_same_trans hA1F (h3m3b_same_symm hA1F hSp) h1, h2, h3⟩ |>.elim
          fun r hr => ⟨r, h3m3b_same_trans hA1F hSp hr.1, hr.2⟩
      · intro ⟨p0, h1, h2, h3⟩; exact hP.mpr ⟨p0, h3m3b_same_trans hA1F (h3m3b_same_symm hA1F hSp) h1, h2, h3⟩ |>.elim
          fun r hr => ⟨r, h3m3b_same_trans hA1F hSp hr.1, hr.2⟩,
    fun i1 i2 j y1 y2 hy1 hy2 ⟨⟨a, y⟩, hSa, hyW⟩ hS12 hIn1 hIn2 => ?_⟩
  have hP := hPointEq a y hyW
  have hS_a2 := h3m3b_same_trans hA1F (h3m3b_same_symm hA1F hSa) hS12
  have hInFa : AtlasInChart O2F.OY (hF.f (a, y)) j :=
    (h3m3b_same_trans hA2F (hhF.2.2.2.2.2.2.1.1 (a, y) (i1, y1) hP.1 hy1 (h3m3b_same_symm hA1F hSa))
      (h3m3b_in_coord hIn1)).1
  have hInRa : AtlasInChart O2F.OY (h_R.f (a, y)) j :=
    (h3m3b_same_trans hA2F (h3m3b_same_symm hA2F hP.2.2.1) (h3m3b_in_coord hInFa)).1
  have hPeq := hP.2.2.2.2 j hInFa hInRa
  have hCF := hhF.2.2.2.2.2.2.2.2.2.2.2.2.1 i1 a j j y1 y hy1 hP.1 hSa hIn1 hInFa
  have hCR := hRCoc a i2 j y y2 hP.2.1 hy2 hS_a2 hInRa hIn2
  have hcjj : O2F.cY j j (atlasCoord O2F.phiY (hF.f (i1, y1)) j) = 1 :=
    (h3m3b_cal hO2F).1.2.1.1.2.1 j _ ((hA2F.2.1 j _).2 (hA2F.2.2.2.2.1 _ j hIn1))
  have hajj : O2F.u1Shift j j (atlasCoord O2F.phiY (hF.f (i1, y1)) j) = 0 :=
    (h3m3b_cal hO2F).2.2.2.1.2.1 j _ ((hA2F.2.1 j _).2 (hA2F.2.2.2.2.1 _ j hIn1))
  dsimp only [opToCalibratedAffine] at hCF; rw [hcjj, one_mul, inv_one, one_mul, hajj, add_zero] at hCF
  have hC1Coc := (h3m3b_cal hO1F).1.2.1.1.2.2 i1 a i2 y1 hSa.1 (by rw [hSa.2]; exact hS_a2.1)
  have hA1Coc := (h3m3b_cal hO1F).2.2.2.1.2.2 i1 a i2 y1 hSa.1 (by rw [hSa.2]; exact hS_a2.1)
  rw [hSa.2] at hC1Coc hA1Coc
  refine ⟨by
    change h_R.unit i2 j y2 * O1F.cY i1 i2 y1 = hF.unit i1 j y1
    have hC1' : O1F.cY i1 i2 y1 = O1F.cY a i2 y * O1F.cY i1 a y1 := hC1Coc.symm
    rw [hC1', ← mul_assoc, hCR.1, hPeq.1, hCF.1], ?_⟩
  have hInv : (h_R.unit i2 j y2)⁻¹ * (O1F.cY a i2 y)⁻¹ = (hF.unit a j y)⁻¹ := by
    rw [← mul_inv, hCR.1, hPeq.1]
  calc (h_R.unit i2 j y2)⁻¹ * O1F.u1Shift i1 i2 y1 + h_R.shift i2 j y2
      = (h_R.unit i2 j y2)⁻¹ * (O1F.u1Shift a i2 y + (O1F.cY a i2 y)⁻¹ * O1F.u1Shift i1 a y1) + h_R.shift i2 j y2 := by
          dsimp only [opToCalibratedAffine] at hA1Coc; rw [hA1Coc]
    _ = ((h_R.unit i2 j y2)⁻¹ * (O1F.cY a i2 y)⁻¹) * O1F.u1Shift i1 a y1 +
        ((h_R.unit i2 j y2)⁻¹ * O1F.u1Shift a i2 y + h_R.shift i2 j y2) := by ring
    _ = (hF.unit a j y)⁻¹ * O1F.u1Shift i1 a y1 + hF.shift a j y := by rw [hInv, hCR.2, hPeq.2]
    _ = hF.shift i1 j y1 := hCF.2

/-! ### Section 3: Clause (2) — Moving Refinement-Conjugation Congruence -/

private lemma h3m3b_comp_ref_germ_congr
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1' : IndependentOperatorTuple α} {O2' : IndependentOperatorTuple β}
    {r1 : α → ι} {r2 : β → κ}
    {h_from1 : CalibratedAffineHom α ι} {h_to2 : CalibratedAffineHom κ β}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h1 h2 : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1' : IsIndependentOperatorObjectV2 Lam O1') (hO2' : IsIndependentOperatorObjectV2 Lam O2')
    (_hR1 : IsOpFiniteRefinementV2 O1 O1' r1) (_hR2 : IsOpFiniteRefinementV2 O2 O2' r2)
    (hFb : h_from1.base = id) (_hFV : h_from1.Vsrc = O1'.UY) (_hFF : h_from1.f = fun p => (r1 p.1, p.2))
    (hFc : IsCalibratedAffineComparison (opToCalibratedAffine O1') (opToCalibratedAffine O1) h_from1)
    (hTb : h_to2.base = id) (_hTV : h_to2.Vtgt = O2'.UY) (_hTI : h_to2.fInv = fun p => (r2 p.1, p.2))
    (hTc : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2') h_to2)
    (hTcov : ∀ a b z j, AtlasInChart O2.OY (O2.Q (h1.base 0) a b z) j →
      atlasCoord O2.phiY (O2.Q (h1.base 0) a b z) j ∈ h_to2.Vsrc j)
    (hh1 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h1 s)
    (hh2 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h2 s)
    (hEq : CalibratedAffineComparisonGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) h1 h2) :
    CalibratedAffineComparisonGermEq (opToCalibratedAffine O1') (opToCalibratedAffine O2')
      (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1 h1) h_to2)
      (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1 h2) h_to2) := by
  let C1 := opToCalibratedAffine O1; let C2 := opToCalibratedAffine O2
  let C1' := opToCalibratedAffine O1'; let C2' := opToCalibratedAffine O2'
  have hFRefl : CalibratedAffineComparisonGermEq C1' C1 h_from1 h_from1 :=
    hAffGerm.2.1.1 (h3m3b_cal hO1') (h3m3b_cal hO1) hFc.2.2.2.1 hFc.2.2.2.2.2.2.2.2.2.2.2.1
  have hMidEq : CalibratedAffineComparisonGermEq C1' C2 (h4CompAffHom C1 h_from1 h1) (h4CompAffHom C1 h_from1 h2) :=
    hAffGerm.2.2.1 (h3m3b_cal hO1') (h3m3b_cal hO1) (h3m3b_cal hO2)
      hFc.1.continuousAt hFc.2.1 hFc.2.2.2.1 hFc.2.2.2.1 hh1.2.2.2.2.1 hh2.2.2.2.2.1
      hFc.2.2.2.2.2.1 hFc.2.2.2.2.2.1 hh1.2.2.2.2.2.2.1 hh2.2.2.2.2.2.2.1
      (fun a b z => let ⟨r1', r2', hr⟩ := hFc.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds
        ⟨(r1' a z.1).1, (r2' b z.2).1, ((r1' a z.1).2, (r2' b z.2).2), by simpa [hFc.2.1] using (hr a b z).1⟩)
      (fun i y j h1' h2' => (hFc.2.2.2.2.2.2.2.2.2.2.1 i y j h1' h2').1)
      (fun i y j h1' h2' => (hFc.2.2.2.2.2.2.2.2.2.2.1 i y j h1' h2').1)
      (fun j w k h1' h2' => (hh1.2.2.2.2.2.2.2.2.2.2.2.1 j w k h1' h2').1)
      (fun j w k h1' h2' => (hh2.2.2.2.2.2.2.2.2.2.2.2.1 j w k h1' h2').1)
      hFc.2.2.2.2.2.2.2.2.2.2.2.1 hFc.2.2.2.2.2.2.2.2.2.2.2.1
      hh1.2.2.2.2.2.2.2.2.2.2.2.2.1 hh2.2.2.2.2.2.2.2.2.2.2.2.2.1 hFRefl hEq
  have hFpt : ∀ p, h_from1.f p = (r1 p.1, p.2) := fun p => congrFun _hFF p
  have hMidProps : ∀ (h : CalibratedAffineHom ι κ),
      IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h s →
      let hm := h4CompAffHom C1 h_from1 h
      IsAtlasNbhd O1'.UY O1'.OY O1'.phiY hm.Vsrc {p | ∃ a b z, p = O1'.Q 0 a b z} ∧
      IsAtlasMapOn O1'.OY O1'.phiY O2.OY O2.phiY hm.Vsrc hm.f ∧
      (∀ a b z, ∃ a' b' z', AtlasMapsTo O1'.OY O1'.phiY O2.OY O2.phiY hm.Vsrc hm.f
        (O1'.Q 0 a b z) (O2.Q (hm.base 0) a' b' z')) ∧
      (∀ i y j, y ∈ hm.Vsrc i → AtlasInChart O2.OY (hm.f (i, y)) j → hm.unit i j y ≠ 0) ∧
      (∀ i i' j j' y y', y ∈ hm.Vsrc i → y' ∈ hm.Vsrc i' →
        AtlasSame O1'.OY O1'.phiY (i, y) (i', y') →
        AtlasInChart O2.OY (hm.f (i, y)) j → AtlasInChart O2.OY (hm.f (i', y')) j' →
        hm.unit i' j' y' * O1'.cY i i' y = O2.cY j j' (atlasCoord O2.phiY (hm.f (i, y)) j) * hm.unit i j y ∧
        (hm.unit i' j' y')⁻¹ * O1'.u1Shift i i' y + hm.shift i' j' y' =
          (O2.cY j j' (atlasCoord O2.phiY (hm.f (i, y)) j))⁻¹ * hm.shift i j y +
            O2.u1Shift j j' (atlasCoord O2.phiY (hm.f (i, y)) j)) := by
    intro h hh hm
    have hA1 := h3m3b_at hO1; have hA2 := h3m3b_at hO2; have hA1' := h3m3b_at hO1'
    have hVsrcEq : ∀ a, hm.Vsrc a = O1'.UY a ∩ {y ∈ O1.UY (r1 a) | AtlasIn O1.OY O1.phiY h.Vsrc (r1 a, y)} := by
      intro a; ext y; constructor
      · rintro ⟨hyU, i, hi, hyV⟩
        have hyU' : y ∈ O1'.UY a := _hFV ▸ hyU
        have hi' : AtlasInChart O1.OY (r1 a, y) i := by rw [← hFpt (a, y)]; exact hi
        have hyV' : atlasCoord O1.phiY (r1 a, y) i ∈ h.Vsrc i := by rw [← hFpt (a, y)]; exact hyV
        exact ⟨hyU', (_hR1.1 a).2.1 hyU', (i, atlasCoord O1.phiY (r1 a, y) i), h3m3b_in_coord hi', hyV'⟩
      · rintro ⟨hyU, _, q, hqS, hqV⟩
        have hq2 : atlasCoord O1.phiY (r1 a, y) q.1 = q.2 := hqS.2
        exact ⟨_hFV ▸ hyU, q.1, by rw [hFpt]; exact hqS.1,
          by show atlasCoord O1.phiY (h_from1.f (a, y)) q.1 ∈ h.Vsrc q.1; rw [hFpt, hq2]; exact hqV⟩
    have hNb : IsAtlasNbhd O1'.UY O1'.OY O1'.phiY hm.Vsrc {p | ∃ a b z, p = O1'.Q 0 a b z} :=
      ⟨fun a => ⟨by rw [hVsrcEq a]; exact (hA1'.1 a).inter (h3m3b_atlasIn_open hA1 (fun k => (hh.2.2.2.2.1.1 k).1) (r1 a)),
        fun _ hy => _hFV ▸ hy.1⟩, by
        rintro p ⟨a, b, z, rfl⟩
        have hu := h3m3b_sky_self_in (h3m3b_sky0 hO1') a b z
        let u := (O1'.Q 0 a b z).1; set y := atlasCoord O1'.phiY (O1'.Q 0 a b z) u
        have hSO := (((h3m3b_near0 _hR1).self_of_nhds).1 a b z).2 u hu |>.1
        rcases hh.2.2.2.2.1.2 _ ⟨a, b, z, rfl⟩ with ⟨q, hqS, hqV⟩
        refine ⟨(u, y), h3m3b_in_coord hu, ?_⟩
        rw [hVsrcEq u]; have hyU := (hA1'.2.1 u _).2 (hA1'.2.2.2.2.1 _ u hu)
        exact ⟨hyU, (_hR1.1 u).2.1 hyU, q, h3m3b_same_trans hA1 hSO hqS, hqV⟩⟩
    have hMapSame : ∀ p q : α × P9Pt, p.2 ∈ hm.Vsrc p.1 → q.2 ∈ hm.Vsrc q.1 →
        AtlasSame O1'.OY O1'.phiY p q → AtlasSame O2.OY O2.phiY (hm.f p) (hm.f q) := by
      intro p q ⟨hpU, hExp⟩ ⟨hqU, hExq⟩ hSpq
      have hS1 := h3m3b_same_trans hA1 (h3m3b_same_symm hA1 (h3m3b_in_coord hExp.choose_spec.1))
        (h3m3b_same_trans hA1 (hFc.2.2.2.2.2.1.1 p q hpU hqU hSpq) (h3m3b_in_coord hExq.choose_spec.1))
      have hFp : hm.f p = h.f (hExp.choose, atlasCoord C1.phi (h_from1.f (p.1, p.2)) hExp.choose) :=
        h3m3b_comp_f C1 h_from1 h p.1 p.2 hExp
      have hFq : hm.f q = h.f (hExq.choose, atlasCoord C1.phi (h_from1.f (q.1, q.2)) hExq.choose) :=
        h3m3b_comp_f C1 h_from1 h q.1 q.2 hExq
      rw [hFp, hFq]
      exact hh.2.2.2.2.2.2.1.1 _ _ hExp.choose_spec.2 hExq.choose_spec.2 hS1
    have hMap : IsAtlasMapOn O1'.OY O1'.phiY O2.OY O2.phiY hm.Vsrc hm.f := by
      refine ⟨hMapSame, fun p ⟨hpU, hExp⟩ => ?_⟩
      let i1 := hExp.choose; let y1 := atlasCoord O1.phiY (h_from1.f p) i1
      rcases hh.2.2.2.2.2.2.1.2 (i1, y1) hExp.choose_spec.2 with ⟨j, hIn, hDiff⟩
      have hi1O : p.2 ∈ O1.OY (r1 p.1) i1 :=
        Eq.mp (congrArg (fun x => AtlasInChart O1.OY x i1) (hFpt p)) hExp.choose_spec.1
      have hy1Eq : y1 = O1.phiY (r1 p.1) i1 p.2 :=
        congrArg (fun x => atlasCoord O1.phiY x i1) (hFpt p)
      have hPhiDiff : DifferentiableAt ℂ (O1.phiY (r1 p.1) i1) p.2 :=
        (hA1.2.2.2.1 (r1 p.1) i1).differentiableAt ((hA1.2.1 (r1 p.1) i1).1.mem_nhds hi1O)
      have hEv1 : ∀ᶠ y' in 𝓝 p.2, y' ∈ O1'.UY p.1 ∧ y' ∈ O1.OY (r1 p.1) i1 ∧
          O1.phiY (r1 p.1) i1 y' ∈ h.Vsrc i1 ∧ AtlasInChart O2.OY (h.f (i1, O1.phiY (r1 p.1) i1 y')) j := by
        have h1 := (hA1'.1 p.1).mem_nhds (_hFV ▸ hpU)
        have h2 := (hA1.2.1 (r1 p.1) i1).1.mem_nhds hi1O
        have h3 := hPhiDiff.continuousAt.preimage_mem_nhds ((hh.2.2.2.2.1.1 i1).1.mem_nhds (hy1Eq ▸ hExp.choose_spec.2))
        have h4 := hPhiDiff.continuousAt.preimage_mem_nhds (hy1Eq ▸ hIn)
        exact Filter.Eventually.and h1 (Filter.Eventually.and h2 (Filter.Eventually.and h3 h4))
      have hSameEv : ∀ᶠ y' in 𝓝 p.2, AtlasSame O2.OY O2.phiY (hm.f (p.1, y')) (h.f (i1, O1.phiY (r1 p.1) i1 y')) := by
        filter_upwards [hEv1] with y' ⟨_, hy'O, hy'V, _⟩
        have hEx' : ∃ i, AtlasInChart O1.OY (h_from1.f (p.1, y')) i ∧ atlasCoord O1.phiY (h_from1.f (p.1, y')) i ∈ h.Vsrc i :=
          ⟨i1, by rw [hFpt]; exact hy'O, by rw [hFpt]; exact hy'V⟩
        rw [h3m3b_comp_f C1 h_from1 h p.1 y' hEx']
        dsimp only [C1, opToCalibratedAffine]
        have hIn' : AtlasInChart O1.OY (r1 p.1, y') hEx'.choose :=
          Eq.mp (congrArg (fun x => AtlasInChart O1.OY x hEx'.choose) (hFpt (p.1, y'))) hEx'.choose_spec.1
        have hEq' : atlasCoord O1.phiY (h_from1.f (p.1, y')) hEx'.choose = atlasCoord O1.phiY (r1 p.1, y') hEx'.choose :=
          congrArg (fun x => atlasCoord O1.phiY x hEx'.choose) (hFpt (p.1, y'))
        rw [hEq']
        exact hh.2.2.2.2.2.2.1.1 _ _ (hEq' ▸ hEx'.choose_spec.2) hy'V
          (h3m3b_same_trans hA1 (h3m3b_same_symm hA1 (h3m3b_in_coord hIn'))
            (show AtlasSame O1.OY O1.phiY (r1 p.1, y') (i1, O1.phiY (r1 p.1) i1 y') from ⟨hy'O, rfl⟩))
      refine ⟨j, ?_, ?_⟩
      · filter_upwards [hEv1, hSameEv] with y' ⟨_, _, _, hIn'⟩ hS'
        exact (h3m3b_same_trans hA2 hS' (h3m3b_in_coord hIn')).1
      · have hDiff' : DifferentiableAt ℂ (fun x => atlasCoord O2.phiY (h.f (i1, x)) j) (O1.phiY (r1 p.1) i1 p.2) :=
          hy1Eq ▸ hDiff
        have hCompD : DifferentiableAt ℂ (fun y' => atlasCoord O2.phiY (h.f (i1, O1.phiY (r1 p.1) i1 y')) j) p.2 :=
          hDiff'.comp p.2 hPhiDiff
        exact hCompD.congr_of_eventuallyEq (by
          filter_upwards [hEv1, hSameEv] with y' ⟨_, _, _, hIn'⟩ hS'
          exact (h3m3b_same_trans hA2 hS' (h3m3b_in_coord hIn')).2)
    have hSkyFwd : ∀ a b z, ∃ a' b' z', AtlasMapsTo O1'.OY O1'.phiY O2.OY O2.phiY hm.Vsrc hm.f
        (O1'.Q 0 a b z) (O2.Q (hm.base 0) a' b' z') := by
      intro a b z
      rcases hh.2.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨r1', r2', hr⟩
      rcases (hr a b z).1 with ⟨p0, hp0S, hp0V, hp0F⟩
      rcases hNb.2 _ ⟨a, b, z, rfl⟩ with ⟨q, hqS, hqV⟩
      have hSO := (((h3m3b_near0 _hR1).self_of_nhds).1 a b z).2 q.1 hqS.1 |>.1
      rcases hqV with ⟨hqU, hExq⟩
      have hInq : AtlasInChart O1.OY (r1 q.1, q.2) hExq.choose :=
        Eq.mp (congrArg (fun x => AtlasInChart O1.OY x hExq.choose) (hFpt q)) hExq.choose_spec.1
      have hEqc : atlasCoord O1.phiY (h_from1.f q) hExq.choose = atlasCoord O1.phiY (r1 q.1, q.2) hExq.choose :=
        congrArg (fun x => atlasCoord O1.phiY x hExq.choose) (hFpt q)
      have hSq0 : AtlasSame O1.OY O1.phiY (hExq.choose, atlasCoord O1.phiY (h_from1.f q) hExq.choose) p0 := by
        rw [hEqc]
        exact h3m3b_same_trans hA1 (h3m3b_same_symm hA1 (h3m3b_in_coord hInq))
          (h3m3b_same_trans hA1 (by have hq2 : atlasCoord O1'.phiY (O1'.Q 0 a b z) q.1 = q.2 := hqS.2; rwa [hq2] at hSO) hp0S)
      have hFq : hm.f q = h.f (hExq.choose, atlasCoord C1.phi (h_from1.f (q.1, q.2)) hExq.choose) :=
        h3m3b_comp_f C1 h_from1 h q.1 q.2 hExq
      exact ⟨(r1' a z.1).1, (r2' b z.2).1, ((r1' a z.1).2, (r2' b z.2).2), q, hqS, ⟨hqU, hExq⟩,
        by rw [hFq, show hm.base 0 = h.base 0 by simp [hm, h4CompAffHom, hFb]]
           exact h3m3b_same_trans hA2 (hh.2.2.2.2.2.2.1.1 _ p0 hExq.choose_spec.2 hp0V hSq0) hp0F⟩
    have hUnz : ∀ i y j, y ∈ hm.Vsrc i → AtlasInChart O2.OY (hm.f (i, y)) j → hm.unit i j y ≠ 0 := by
      intro i y j ⟨hyU, hEx⟩ hIn
      have hIn' : AtlasInChart O2.OY (h.f (hEx.choose, atlasCoord O1.phiY (h_from1.f (i, y)) hEx.choose)) j := by
        rwa [h3m3b_comp_f C1 h_from1 h i y hEx] at hIn
      rw [h3m3b_comp_unit C1 h_from1 h i j y hEx]
      exact mul_ne_zero (hh.2.2.2.2.2.2.2.2.2.2.2.1 _ _ j hEx.choose_spec.2 hIn').1
        (hFc.2.2.2.2.2.2.2.2.2.2.1 i y hEx.choose hyU hEx.choose_spec.1).1
    have hCoc : ∀ i i' j j' y y', y ∈ hm.Vsrc i → y' ∈ hm.Vsrc i' →
        AtlasSame O1'.OY O1'.phiY (i, y) (i', y') →
        AtlasInChart O2.OY (hm.f (i, y)) j → AtlasInChart O2.OY (hm.f (i', y')) j' →
        hm.unit i' j' y' * O1'.cY i i' y = O2.cY j j' (atlasCoord O2.phiY (hm.f (i, y)) j) * hm.unit i j y ∧
        (hm.unit i' j' y')⁻¹ * O1'.u1Shift i i' y + hm.shift i' j' y' =
          (O2.cY j j' (atlasCoord O2.phiY (hm.f (i, y)) j))⁻¹ * hm.shift i j y +
            O2.u1Shift j j' (atlasCoord O2.phiY (hm.f (i, y)) j) := by
      intro i i' j j' y y' ⟨hyU, hEx1⟩ ⟨hy'U, hEx2⟩ hS hIn1 hIn2
      let i1 := hEx1.choose; let y1 := atlasCoord O1.phiY (h_from1.f (i, y)) i1
      let i2 := hEx2.choose; let y2 := atlasCoord O1.phiY (h_from1.f (i', y')) i2
      have hF1eq := h3m3b_comp_f C1 h_from1 h i y hEx1
      have hF2eq := h3m3b_comp_f C1 h_from1 h i' y' hEx2
      have hIn1' : AtlasInChart O2.OY (h.f (i1, y1)) j := by rwa [hF1eq] at hIn1
      have hIn2' : AtlasInChart O2.OY (h.f (i2, y2)) j' := by rwa [hF2eq] at hIn2
      have hC1 := hFc.2.2.2.2.2.2.2.2.2.2.2.1 i i' i1 i2 y y' hyU hy'U hS hEx1.choose_spec.1 hEx2.choose_spec.1
      have hS12 := h3m3b_same_trans hA1 (h3m3b_same_symm hA1 (h3m3b_in_coord hEx1.choose_spec.1))
        (h3m3b_same_trans hA1 (hFc.2.2.2.2.2.1.1 (i, y) (i', y') hyU hy'U hS) (h3m3b_in_coord hEx2.choose_spec.1))
      have hC2 := hh.2.2.2.2.2.2.2.2.2.2.2.2.1 i1 i2 j j' y1 y2 hEx1.choose_spec.2 hEx2.choose_spec.2 hS12 hIn1' hIn2'
      dsimp only [C1, C2, opToCalibratedAffine] at hC1 hC2
      rw [hF1eq, h3m3b_comp_unit C1 h_from1 h i j y hEx1, h3m3b_comp_unit C1 h_from1 h i' j' y' hEx2,
          h3m3b_comp_shift C1 h_from1 h i j y hEx1, h3m3b_comp_shift C1 h_from1 h i' j' y' hEx2]
      refine ⟨?_, ?_⟩
      · calc (h.unit i2 j' y2 * h_from1.unit i' i2 y') * O1'.cY i i' y
            = h.unit i2 j' y2 * (h_from1.unit i' i2 y' * O1'.cY i i' y) := by ring
          _ = (h.unit i2 j' y2 * O1.cY i1 i2 y1) * h_from1.unit i i1 y := by rw [hC1.1]; ring
          _ = O2.cY j j' (atlasCoord O2.phiY (h.f (i1, y1)) j) * (h.unit i1 j y1 * h_from1.unit i i1 y) := by rw [hC2.1]; ring
      · have hP : (h.unit i2 j' y2)⁻¹ * (O1.cY i1 i2 y1)⁻¹ =
            (O2.cY j j' (atlasCoord O2.phiY (h.f (i1, y1)) j))⁻¹ * (h.unit i1 j y1)⁻¹ := by
          rw [← mul_inv, ← mul_inv, hC2.1]
        calc (h.unit i2 j' y2 * h_from1.unit i' i2 y')⁻¹ * O1'.u1Shift i i' y +
              ((h.unit i2 j' y2)⁻¹ * h_from1.shift i' i2 y' + h.shift i2 j' y2)
            = (h.unit i2 j' y2)⁻¹ * ((h_from1.unit i' i2 y')⁻¹ * O1'.u1Shift i i' y + h_from1.shift i' i2 y') +
              h.shift i2 j' y2 := by rw [mul_inv]; ring
          _ = (h.unit i2 j' y2)⁻¹ * ((O1.cY i1 i2 y1)⁻¹ * h_from1.shift i i1 y + O1.u1Shift i1 i2 y1) +
              h.shift i2 j' y2 := by rw [hC1.2]
          _ = ((h.unit i2 j' y2)⁻¹ * (O1.cY i1 i2 y1)⁻¹) * h_from1.shift i i1 y +
              ((h.unit i2 j' y2)⁻¹ * O1.u1Shift i1 i2 y1 + h.shift i2 j' y2) := by ring
          _ = (O2.cY j j' (atlasCoord O2.phiY (h.f (i1, y1)) j))⁻¹ *
                ((h.unit i1 j y1)⁻¹ * h_from1.shift i i1 y + h.shift i1 j y1) +
              O2.u1Shift j j' (atlasCoord O2.phiY (h.f (i1, y1)) j) := by rw [hP, hC2.2]; ring
    exact ⟨hNb, hMap, hSkyFwd, hUnz, hCoc⟩
  have hP1 := hMidProps h1 hh1; have hP2 := hMidProps h2 hh2
  exact hAffGerm.2.2.2.1.2.2.2.1 (h3m3b_cal hO1') (h3m3b_cal hO2) (h3m3b_cal hO2') hTb
    hP1.1 hP2.1 hP1.2.1 hP2.2.1 hTc.2.2.2.2.2.1 hTc.2.2.2.1.1 hP1.2.2.1
    (by simpa [h4CompAffHom, hFb, opToCalibratedAffine] using hTcov)
    hP1.2.2.2.1 hP2.2.2.2.1 (fun j w k h1' h2' => (hTc.2.2.2.2.2.2.2.2.2.2.1 j w k h1' h2').1)
    hP1.2.2.2.2 hP2.2.2.2.2 hTc.2.2.2.2.2.2.2.2.2.2.2.1 hMidEq

/-! ### Section 4: Clause (3) — Source-`id` 2-Isomorphism Transfer -/

private lemma h3m3b_dgood_oc {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hh : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h s)
    (i : ι) (j : κ) :
    IsOpen {q ∈ opCompDtgt O1 O2 h i j | atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i ∈ h.Vsrc i} ∧
    f1IsConic {q ∈ opCompDtgt O1 O2 h i j | atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i ∈ h.Vsrc i} := by
  have hA1 := h3m3b_at hO1; have hA2 := h3m3b_at hO2
  have hP2c := h3m3b_contOn_p2c (fun q (hq : q ∈ O2.UOp j) => (hO2.2.2.2.2.1 j).1 hq)
  have hInvOC := h3m3b_atlasMap_open_cont hA1 (fun k => (hh.2.2.2.2.2.1.1 k).1) hh.2.2.2.2.2.2.2.1 j i
  have hS1 := hP2c.isOpen_inter_preimage (hO2.1.1 j).1 hInvOC.1
  have hC1 := hInvOC.2.comp (hP2c.mono Set.inter_subset_left) (fun _ h => h.2)
  let S0 := (O2.UOp j ∩ f1PhaseToContact ⁻¹' {w | w ∈ h.Vtgt j ∧ AtlasInChart O1.OY (h.fInv (j, w)) i}) ∩
    (fun q => atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i) ⁻¹' h.Vsrc i
  have hS0o := hC1.isOpen_inter_preimage hS1 (hh.2.2.2.2.1.1 i).1
  have hMapsU : MapsTo (fun q => atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i) S0
      {y | y ∈ h.Vsrc i ∧ AtlasInChart O2.OY (h.f (i, y)) j} := by
    intro q hq
    have hM : AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv (j, f1PhaseToContact q)
        (i, atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i) :=
      ⟨(j, f1PhaseToContact q), h3m3b_same_refl hA2 ((hh.2.2.2.2.2.1.1 j).2 hq.1.2.1), hq.1.2.1, h3m3b_in_coord hq.1.2.2⟩
    rcases hh.2.2.2.2.2.2.2.2.2.1 _ _ hM with ⟨p0, hp0S, hp0V, hp0F⟩
    exact ⟨hq.2, (h3m3b_same_trans hA2 (hh.2.2.2.2.2.2.1.1 (i, atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i) p0 hq.2 hp0V hp0S) hp0F).1⟩
  have hCont := h3m3b_cont_c2p.comp_continuousOn ((hC1.mono Set.inter_subset_left).prodMk
    (((hh.2.2.2.2.2.2.2.2.2.2.1 i j).1.continuousOn.comp (hC1.mono Set.inter_subset_left) hMapsU).mul
      ((continuous_apply 0).comp continuous_snd).continuousOn))
  have hEq : {q ∈ opCompDtgt O1 O2 h i j | atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i ∈ h.Vsrc i} =
      S0 ∩ opCompPhaseMap O1 h i j ⁻¹' O1.UOp i := by
    ext q; simp [opCompDtgt, S0, and_assoc, and_left_comm, and_comm]
  refine ⟨by rw [hEq]; exact hCont.isOpen_inter_preimage hS0o (hO1.1.1 i).1, fun q hq s0 hs0 => ?_⟩
  have hP2cS := h3m3b_p2c_scale q hs0
  have hPhS : opCompPhaseMap O1 h i j (q.1, s0 • q.2) = ((opCompPhaseMap O1 h i j q).1, s0 • (opCompPhaseMap O1 h i j q).2) := by
    ext k <;> (fin_cases k <;> simp [opCompPhaseMap, f1ContactToPhase, hP2cS] <;> ring)
  exact ⟨⟨(hO2.1.1 j).2 q hq.1.1 s0 hs0, by rw [hP2cS]; exact hq.1.2.1,
    by rw [hP2cS]; exact hq.1.2.2.1, by rw [hPhS]; exact (hO1.1.1 i).2 _ hq.1.2.2.2 s0 hs0⟩,
    by rw [hP2cS]; exact hq.2⟩

private lemma h3m3b_src_id_equiv_transfer
    (hh3m3a : T_j_6e_h3m3a_moving_ref_eval_and_iso_v1)
    {Lam : ℂ} {m n : ℕ}
    {O1_C O1_E : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {c1_C c2_C : OpPhysicalComparison (Fin m) (Fin n)}
    {h1_E h2_E : CalibratedAffineHom (Fin m) (Fin n)}
    (hO1C : IsIndependentOperatorObjectV2 Lam O1_C) (hO1E : IsIndependentOperatorObjectV2 Lam O1_E)
    (hO2C : IsIndependentOperatorObjectV2 Lam O2_C)
    (hR1CE : IsOpFiniteRefinementV2 O1_C O1_E id)
    (hSky2C : h4HasLocalSkyModuleDataV1 O2_C (c1_C.affHom.base 0))
    (hArr1C : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C) rho E phi psi c1_C.affHom c1_C.spin)
    (hArr2C : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C) rho E phi psi c2_C.affHom c2_C.spin)
    (hArr1E : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_E) (opToCalibratedAffine O2_C) rho E phi psi h1_E c1_C.spin)
    (hArr2E : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_E) (opToCalibratedAffine O2_C) rho E phi psi h2_E c2_C.spin)
    (h1b : h1_E.base = c1_C.affHom.base)
    (h1Vs : ∀ a, h1_E.Vsrc a ⊆ O1_E.UY a ∩ c1_C.affHom.Vsrc a)
    (h1Vt : ∀ b, h1_E.Vtgt b ⊆ O2_C.UY b ∩ c1_C.affHom.Vtgt b)
    (h1FI : ∀ b w, w ∈ h1_E.Vtgt b → AtlasSame O1_C.OY O1_C.phiY (c1_C.affHom.fInv (b, w)) (h1_E.fInv (b, w)))
    (h1Mp : ∀ p q, AtlasMapsTo O1_E.OY O1_E.phiY O2_C.OY O2_C.phiY h1_E.Vsrc h1_E.f p q →
      AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY c1_C.affHom.Vsrc c1_C.affHom.f p q)
    (h1U : ∀ a b, h1_E.unit a b = c1_C.affHom.unit a b)
    (h2b : h2_E.base = c2_C.affHom.base)
    (h2Vs : ∀ a, h2_E.Vsrc a ⊆ O1_E.UY a ∩ c2_C.affHom.Vsrc a)
    (h2Vt : ∀ b, h2_E.Vtgt b ⊆ O2_C.UY b ∩ c2_C.affHom.Vtgt b)
    (h2FI : ∀ b w, w ∈ h2_E.Vtgt b → AtlasSame O1_C.OY O1_C.phiY (c2_C.affHom.fInv (b, w)) (h2_E.fInv (b, w)))
    (h2Mp : ∀ p q, AtlasMapsTo O1_E.OY O1_E.phiY O2_C.OY O2_C.phiY h2_E.Vsrc h2_E.f p q →
      AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY c2_C.affHom.Vsrc c2_C.affHom.f p q)
    (h2U : ∀ a b, h2_E.unit a b = c2_C.affHom.unit a b)
    (hGermE : CalibratedAffineComparisonGermEq (opToCalibratedAffine O1_E) (opToCalibratedAffine O2_C) h1_E h2_E)
    (hEqC : OpPhysicalHomEquivV2 O1_C O2_C c1_C c2_C) :
    OpPhysicalHomEquivV2 O1_E O2_C { c1_C with affHom := h1_E } { c2_C with affHom := h2_E } := by
  have hA1E := h3m3b_at hO1E; have hA1C := h3m3b_at hO1C; have hA2C := h3m3b_at hO2C
  have h1b0 : h1_E.base 0 = c1_C.affHom.base 0 := congrFun h1b 0
  have hF1 := hh3m3a.2.2.1 hO1C hO1E hO2C hR1CE hArr1C h1b h1Vs h1Vt h1FI h1Mp h1U
  have hF2 := hh3m3a.2.2.1 hO1C hO1E hO2C hR1CE hArr2C h2b h2Vs h2Vt h2FI h2Mp h2U
  rcases hEqC with ⟨P, ⟨_, hSpin⟩, W_op, hW_prop, hW_cov, hW_P, hW_ov⟩
  let D1 : Fin m → Fin n → Set F1PhasePt := fun a b =>
    {q ∈ opCompDtgt O1_E O2_C h1_E a b | atlasCoord O1_E.phiY (h1_E.fInv (b, f1PhaseToContact q)) a ∈ h1_E.Vsrc a}
  let D2 : Fin m → Fin n → Set F1PhasePt := fun a b =>
    {q ∈ opCompDtgt O1_E O2_C h2_E a b | atlasCoord O1_E.phiY (h2_E.fInv (b, f1PhaseToContact q)) a ∈ h2_E.Vsrc a}
  let W_op' : Fin m → Fin n → Set F1PhasePt := fun a b => W_op a b ∩ D1 a b ∩ D2 a b
  have hW'OC : ∀ a b, IsOpen (W_op' a b) ∧ f1IsConic (W_op' a b) := fun a b => by
    have h1 := h3m3b_dgood_oc hO1E hO2C hArr1E a b
    have h2 := h3m3b_dgood_oc hO1E hO2C hArr2E a b
    exact ⟨((hW_prop a b).1.inter h1.1).inter h2.1,
      fun q hq s hs => ⟨⟨(hW_prop a b).2.1 q hq.1.1 s hs, h1.2 q hq.1.2 s hs⟩, h2.2 q hq.2 s hs⟩⟩
  refine ⟨P, ⟨hGermE, hSpin⟩, W_op',
    fun a b => ⟨(hW'OC a b).1, (hW'OC a b).2, fun _ hq => ⟨hq.1.2.1, hq.2.1⟩, fun q hq => by
      rw [(hF1.1 a b q hq.1.2.1).2, (hF2.1 a b q hq.2.1).2]; exact (hW_prop a b).2.2.2 q hq.1.1⟩,
    fun a b ab1 ab2 z ab1' ab2' z' t' ht' hp hp' h1s h2s h1t h2t hM1 hM2 => by
      have hSameS := (((h3m3b_near0 hR1CE).self_of_nhds).1 ab1 ab2 z).2 a hp |>.1
      have hpC : AtlasInChart O1_C.OY (O1_C.Q 0 ab1 ab2 z) a := (h3m3b_same_symm hA1C hSameS).1
      have hEqS : atlasCoord O1_C.phiY (O1_C.Q 0 ab1 ab2 z) a = atlasCoord O1_E.phiY (O1_E.Q 0 ab1 ab2 z) a :=
        (h3m3b_same_symm hA1C hSameS).2
      have hM1C : AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY c1_C.affHom.Vsrc c1_C.affHom.f
          (O1_C.Q 0 ab1 ab2 z) (O2_C.Q (c1_C.affHom.base 0) ab1' ab2' z') := by
        rcases h1Mp _ _ hM1 with ⟨p0, hp0S, hp0V, hp0F⟩
        have hS1 := h3m3b_same_trans hA1C (h3m3b_same_symm hA1C hSameS)
          (h3m3b_same_symm hA1C ⟨(hR1CE.2.1 _ a).1 hp, (hR1CE.2.2.2.2.2.2.1 _ a _ hp).1.symm⟩)
        exact ⟨p0, h3m3b_same_trans hA1C hS1 hp0S, hp0V, h1b0 ▸ hp0F⟩
      have hM2C : AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY c2_C.affHom.Vsrc c2_C.affHom.f
          (O1_C.Q 0 ab1 ab2 z) (O2_C.Q (c1_C.affHom.base 0) ab1' ab2' z') := by
        rcases h2Mp _ _ hM2 with ⟨p0, hp0S, hp0V, hp0F⟩
        have hS1 := h3m3b_same_trans hA1C (h3m3b_same_symm hA1C hSameS)
          (h3m3b_same_symm hA1C ⟨(hR1CE.2.1 _ a).1 hp, (hR1CE.2.2.2.2.2.2.1 _ a _ hp).1.symm⟩)
        exact ⟨p0, h3m3b_same_trans hA1C hS1 hp0S, hp0V, h1b0 ▸ hp0F⟩
      have hInW := hW_cov a b ab1 ab2 z ab1' ab2' z' t' ht' hpC (h1b0 ▸ hp')
        (hEqS ▸ (h1Vs a h1s).2) (hEqS ▸ (h2Vs a h2s).2) (h1b0 ▸ (h1Vt b h1t).2) (h1b0 ▸ (h2Vt b h2t).2) hM1C hM2C
      have hMkD : ∀ (h : CalibratedAffineHom (Fin m) (Fin n)) (s : FullSpinGroup.Spin)
          (_ : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_E) (opToCalibratedAffine O2_C) rho E phi psi h s)
          (_ : atlasCoord O1_E.phiY (O1_E.Q 0 ab1 ab2 z) a ∈ h.Vsrc a)
          (_ : atlasCoord O2_C.phiY (O2_C.Q (h1_E.base 0) ab1' ab2' z') b ∈ h.Vtgt b)
          (_ : AtlasMapsTo O1_E.OY O1_E.phiY O2_C.OY O2_C.phiY h.Vsrc h.f (O1_E.Q 0 ab1 ab2 z) (O2_C.Q (h1_E.base 0) ab1' ab2' z')),
          f1ContactToPhase (atlasCoord O2_C.phiY (O2_C.Q (h1_E.base 0) ab1' ab2' z') b) t' ∈
            {q ∈ opCompDtgt O1_E O2_C h a b | atlasCoord O1_E.phiY (h.fInv (b, f1PhaseToContact q)) a ∈ h.Vsrc a} := by
        intro h s hh hsV htV hM
        have hSky1E := (h3m3b_sky0 hO1E).choose_spec.2.2.2 0 (mem_of_mem_nhds (h3m3b_sky0 hO1E).choose_spec.1)
        have hSky2At := hSky2C.choose_spec.2.2.2 (c1_C.affHom.base 0) (mem_of_mem_nhds hSky2C.choose_spec.1)
        have hM' : AtlasMapsTo O1_E.OY O1_E.phiY O2_C.OY O2_C.phiY h.Vsrc h.f
            (a, atlasCoord O1_E.phiY (O1_E.Q 0 ab1 ab2 z) a) (b, atlasCoord O2_C.phiY (O2_C.Q (h1_E.base 0) ab1' ab2' z') b) := by
          rcases hM with ⟨p0, h1, h2, h3⟩
          exact ⟨p0, h3m3b_same_trans hA1E (h3m3b_same_symm hA1E (h3m3b_in_coord hp)) h1, h2,
            h3m3b_same_trans hA2C h3 (h3m3b_in_coord hp')⟩
        rcases hh.2.2.2.2.2.2.2.2.1 _ _ hM' with ⟨q0, hq0S, hq0V, hq0I⟩
        have hS := h3m3b_same_trans hA1E (hh.2.2.2.2.2.2.2.1.1 _ q0 htV hq0V hq0S) hq0I
        have hInF : AtlasInChart O2_C.OY (h.f (a, atlasCoord O1_E.phiY (O1_E.Q 0 ab1 ab2 z) a)) b := by
          rcases hM' with ⟨p0, h1, h2, h3⟩; exact (h3m3b_same_trans hA2C (hh.2.2.2.2.2.2.1.1 _ p0 hsV h2 h1) h3).1
        have hUnz := (hh.2.2.2.2.2.2.2.2.2.2.2.1 a _ b hsV hInF).1
        have hS2 : atlasCoord O1_E.phiY (h.fInv (b, atlasCoord O2_C.phiY (O2_C.Q (h1_E.base 0) ab1' ab2' z') b)) a =
            atlasCoord O1_E.phiY (O1_E.Q 0 ab1 ab2 z) a := hS.2
        have hPh : opCompPhaseMap O1_E h a b (f1ContactToPhase (atlasCoord O2_C.phiY (O2_C.Q (h1_E.base 0) ab1' ab2' z') b) t') =
            f1ContactToPhase (atlasCoord O1_E.phiY (O1_E.Q 0 ab1 ab2 z) a) (h.unit a b (atlasCoord O1_E.phiY (O1_E.Q 0 ab1 ab2 z) a) * t') := by
          unfold opCompPhaseMap; dsimp only; rw [h3m3b_p2c_c2p _ ht', hS2]; rfl
        exact ⟨⟨h1b0.symm ▸ (hSky2At.2.1 ab1' ab2' z' t' ht').1 b (h1b0 ▸ hp'),
          by rw [h3m3b_p2c_c2p _ ht']; exact htV, by rw [h3m3b_p2c_c2p _ ht']; exact hS.1,
          by rw [hPh]; exact (hSky1E.2.1 ab1 ab2 z _ (mul_ne_zero hUnz ht')).1 a hp⟩,
          by rw [h3m3b_p2c_c2p _ ht', hS2]; exact hsV⟩
      exact ⟨⟨h1b0.symm ▸ hInW, hMkD h1_E c1_C.spin hArr1E h1s h1t hM1⟩, hMkD h2_E c2_C.spin hArr2E h2s h2t hM2⟩,
    fun a b => by
      have hPi := hW_P a b
      have hSubW : W_op' a b ⊆ W_op a b := fun _ hq => hq.1.1
      refine ⟨h3m3b_sym_mono hPi.1 (hW'OC a b).1 (hW'OC a b).2 hSubW,
        ⟨fun d hd q hq => hPi.2.1.1 d hd q (hSubW hq), fun q hq => hPi.2.1.2 q (hSubW hq)⟩,
        fun d q hq => hPi.2.2.1 d q (hSubW hq), fun d q hq => hPi.2.2.2.1 d q (hSubW hq),
        fun Vs Vt h1 h2 h3 h4 h5 h6 h7 h8 =>
          hPi.2.2.2.2.1 Vs Vt h1 h2 (h3.trans (hR1CE.1 a).2.2) h4 h5 (h6.trans hSubW)
            (fun q hq => by rw [← (hF1.1 a b q (h6 hq).1.2.1).2]; exact h7 hq)
            (fun q hq => by rw [← (hF2.1 a b q (h6 hq).2.1).2]; exact h8 hq),
        fun Ws Wt hP1 hP2 hSub => by
          have h1' := hF1.2.2.2.1 a b Ws Wt hP1
          have h2' := hF2.2.2.2.1 a b Ws Wt hP2
          have hSub' : ∀ pt ∈ Wt, pt ∈ opCompModDtgtV2 O1_C O2_C c1_C.affHom a b ∩ opCompModDtgtV2 O1_C O2_C c2_C.affHom a b ∧
              f1ContactToPhase (atlasCoord O2_C.phiY (O2_C.Q (c1_C.affHom.base 0) (O2_C.modPatch b).1 (O2_C.modPatch b).2 pt.1) b) pt.2 ∈ W_op a b :=
            fun pt hpt => ⟨⟨h1'.2.2.2.2.2.1 hpt, h2'.2.2.2.2.2.1 hpt⟩, by simpa [h1b0] using (hSub hpt).2.1.1⟩
          simpa [h1b0] using hPi.2.2.2.2.2 Ws Wt h1' h2' hSub'⟩,
    fun a1 a2 b1 b2 d q hq =>
      hW_ov a1 a2 b1 b2 d q ⟨⟨hF1.2.1 a1 a2 b1 b2 q hq.1.1, hF2.2.1 a1 a2 b1 b2 q hq.1.2⟩, hq.2.1.1.1, hq.2.2.1.1⟩⟩

/-! ### Section 5: Main Theorem -/

theorem S_j_6e_h3m3b_moving_germ_comp_and_transfer_v1_v1
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hh3m3a : T_j_6e_h3m3a_moving_ref_eval_and_iso_v1) :
    T_j_6e_h3m3b_moving_germ_comp_and_transfer_v1 :=
  ⟨fun hO1 hO2 hO1M hO2M hO1F hO2F hR1M hR2M hR1FM hR2FM hR1F hR2F hS2 hS2M hS2F hN2M hN2FM hN2F
      hFMb hFMs hFMf hFMc hTMb hTMt hTMi hTMc hTMcov hFFMb hFFMs hFFMf hFFMc hTFMb hTFMt hTFMi hTFMc hTFMcov
      hFFb hFFs hFFf hFFc hTFb hTFt hTFi hTFc hTFcov hhO hhM hhF hCovMS hCovMT hCovFS hCovFT hGM hGF =>
     h3m3b_comp_ref_germ_trans hAffGerm hh3m3a hO1 hO2 hO1M hO2M hO1F hO2F hR1M hR2M hR1FM hR2FM hR1F hR2F
       hS2 hS2M hS2F hN2M hN2FM hN2F hFMb hFMs hFMf hFMc hTMb hTMt hTMi hTMc hTMcov hFFMb hFFMs hFFMf hFFMc
       hTFMb hTFMt hTFMi hTFMc hTFMcov hFFb hFFs hFFf hFFc hTFb hTFt hTFi hTFc hTFcov hhO hhM hhF
       hCovMS hCovMT hCovFS hCovFT hGM hGF,
   fun hO1 hO2 hO1' hO2' hR1 hR2 hFb hFV hFF hFc hTb hTV hTI hTc hTcov hh1 hh2 hEq =>
     h3m3b_comp_ref_germ_congr hAffGerm hO1 hO2 hO1' hO2' hR1 hR2 hFb hFV hFF hFc hTb hTV hTI hTc hTcov hh1 hh2 hEq,
   fun hO1C hO1E hO2C hR1CE hSky2C hArr1C hArr2C hArr1E hArr2E h1b h1Vs h1Vt h1FI h1Mp h1U
      h2b h2Vs h2Vt h2FI h2Mp h2U hGermE hEqC =>
     h3m3b_src_id_equiv_transfer hh3m3a hO1C hO1E hO2C hR1CE hSky2C hArr1C hArr2C hArr1E hArr2E
       h1b h1Vs h1Vt h1FI h1Mp h1U h2b h2Vs h2Vt h2FI h2Mp h2U hGermE hEqC⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
