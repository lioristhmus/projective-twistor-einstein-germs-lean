module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_chosen_chart_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_aff_germ_cancellation_and_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_refinement_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_cover_and_anchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_and_arrow_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2a1_root_reanchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m1_moving_domain_restr_and_shadow_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m2_moving_root_reanchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m3a_moving_ref_eval_and_iso_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m3b_moving_germ_comp_and_transfer_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m3c_src_id_rooted_transfer_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m3_moving_guarded_common_ref_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Compact Atlas, Sky, Refinement, and Phase Utilities -/

private lemma h3m3_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h3m3_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloAtlas 5 O.UY O.OY O.phiY := (h3m3_cal hO).1.1

private lemma h3m3_sky0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W1, hW1n, hW1o, hW1cov⟩
  rcases (h3m3_cal hO).1.2.2.1 with ⟨W2, hW2n, hW2hol⟩
  rcases hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨W3, hW3n, hW3o, hW3mod, _⟩
  rcases _root_.mem_nhds_iff.mp (Filter.inter_mem hW2n (h3m3_cal hO).1.2.2.2) with ⟨W4, hW4s, hW4o, h04⟩
  exact ⟨W1 ∩ W3 ∩ W4, Filter.inter_mem (Filter.inter_mem hW1n hW3n) (hW4o.mem_nhds h04),
    (hW1o.inter hW3o).inter hW4o, fun ab1 ab2 y hy => hW2hol ab1 ab2 y ⟨(hW4s hy.1.2).1, hy.2⟩,
    fun x hx => ⟨(hW4s hx.2).2, hW1cov x hx.1.1, hW3mod x hx.1.2⟩⟩

private lemma h3m3_modAt {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hSky : h4HasLocalSkyModuleDataV1 O x) : OpIsLocallyStandardModuleAtV2 O x := by
  rcases hSky with ⟨W, hWn, _, _, hW⟩; exact (hW x (mem_of_mem_nhds hWn)).2.2

private lemma h3m3_sky_self_in {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hSky : h4HasLocalSkyModuleDataV1 O x) (a b : Bool) (z : ℂ × ℂ) :
    AtlasInChart O.OY (O.Q x a b z) (O.Q x a b z).1 :=
  ((hSky.choose_spec.2.2.2 x (mem_of_mem_nhds hSky.choose_spec.1)).1.1 a b z a b z
    ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1

private lemma h3m3_near0 {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι}
    {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref) : h4IsOpRefinementNear O O' ref 0 := by
  filter_upwards [hRef.2.2.2.2.1, hRef.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.1] with x h1 h2 h3
  exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩

private lemma h3m3_same_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p : ι × P9Pt} (hp : p.2 ∈ U p.1) :
    AtlasSame O φ p p := ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩

private lemma h3m3_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h3m3_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨h.1, by rw [← h.2, h1.2, h2.2]⟩

private lemma h3m3_in_coord {ι : Type} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    {p : ι × P9Pt} {i : ι} (h : AtlasInChart O p i) : AtlasSame O φ p (i, atlasCoord φ p i) := ⟨h, rfl⟩

private lemma h3m3_cY_ne_zero {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) (y : P9Pt) (hy : y ∈ O.OY i j) :
    O.cY i j y ≠ 0 := by
  intro h0
  have h := (h3m3_cal hO).1.2.1.1.2.2 i j i y hy ((h3m3_at hO).2.2.2.2.1 i j hy)
  have h1 : O.cY i i y = 1 := (h3m3_cal hO).1.2.1.1.2.1 i y (((h3m3_at hO).2.1 i j).2 hy)
  dsimp only [opToCalibratedAffine] at h; rw [h0, mul_zero, h1] at h; exact one_ne_zero h.symm

private lemma h3m3_p2c_c2p (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext k; fin_cases k <;> simp [f1PhaseToContact, f1ContactToPhase, ht]

private lemma h3m3_c2p_one_scale (q : F1PhasePt) (hq : q.2 0 ≠ 0) :
    ((f1ContactToPhase (f1PhaseToContact q) 1).1, q.2 0 • (f1ContactToPhase (f1PhaseToContact q) 1).2) = q := by
  ext k
  · fin_cases k <;> simp [f1ContactToPhase, f1PhaseToContact]
  · fin_cases k <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq]

private lemma h3m3_cont_c2p : Continuous (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2) := by
  unfold f1ContactToPhase
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun k => ?_; fin_cases k <;> dsimp
    · exact (continuous_apply 0).comp continuous_fst
    · exact (continuous_apply 1).comp continuous_fst
    · exact (continuous_apply 4).comp continuous_fst
  · refine continuous_pi fun k => ?_; fin_cases k <;> dsimp
    · exact continuous_snd
    · exact continuous_snd.mul ((continuous_apply 2).comp continuous_fst)
    · exact continuous_snd.mul ((continuous_apply 3).comp continuous_fst)

private lemma h3m3_cont_c2p1 : Continuous (fun y : P9Pt => f1ContactToPhase y 1) :=
  h3m3_cont_c2p.comp (continuous_id.prodMk continuous_const)

private lemma h3m3_symp_contOn {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) :
    ContinuousOn (fun y => f1ContactSymplect (O.phiY i j) (O.cY i j) (f1ContactToPhase y 1))
      (O.OY i j) := by
  have hEq : Set.EqOn (fun y => f1ContactSymplect (O.phiY i j) (O.cY i j) (f1ContactToPhase y 1))
      (fun y => f1ContactToPhase (O.phiY i j y) ((O.cY i j y)⁻¹ * 1)) (O.OY i j) := fun y _ => by
    unfold f1ContactSymplect; dsimp only; rw [h3m3_p2c_c2p y one_ne_zero]; rfl
  refine (h3m3_cont_c2p.comp_continuousOn
    (((h3m3_at hO).2.2.2.1 i j).continuousOn.prodMk
      ((((h3m3_cal hO).1.2.1.1.1 i j).continuousOn.inv₀
        (fun y hy => h3m3_cY_ne_zero hO i j y hy)).mul continuousOn_const))).congr hEq

private lemma h3m3_atlasIn_open {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} {W : ι → Set P9Pt}
    (hA : IsHoloAtlas 5 U O φ) (hWo : ∀ k, IsOpen (W k)) (i : ι) :
    IsOpen {y ∈ U i | AtlasIn O φ W (i, y)} := by
  refine isOpen_iff_mem_nhds.mpr fun y ⟨_, q, hqS, hqW⟩ => ?_
  have hOpen : IsOpen (O i q.1 ∩ φ i q.1 ⁻¹' W q.1) :=
    (hA.2.2.2.1 i q.1).continuousOn.isOpen_inter_preimage (hA.2.1 i q.1).1 (hWo q.1)
  exact _root_.mem_nhds_iff.mpr ⟨O i q.1 ∩ φ i q.1 ⁻¹' W q.1,
    fun y' hy' => ⟨(hA.2.1 i q.1).2 hy'.1, (q.1, φ i q.1 y'), ⟨hy'.1, rfl⟩, hy'.2⟩,
    hOpen, ⟨hqS.1, by simpa [hqS.2] using hqW⟩⟩

private lemma h3m3_id_cover {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hSky : h4HasLocalSkyModuleDataV1 O x) {V : ι → Set P9Pt}
    (hV : ∀ a b z i, AtlasInChart O.OY (O.Q x a b z) i → atlasCoord O.phiY (O.Q x a b z) i ∈ V i) :
    h4c2c_chartsCoverSky O x id V := fun a b z => by
  rcases (h3m3_modAt hSky).2.2.2.1 a b z with ⟨j, h1, h2, hIn⟩
  exact ⟨j, h1, h2, hIn, hV _ _ _ j hIn⟩

private lemma h3m3_id_ref {Lam : ℂ} {ι : Type} [Fintype ι] {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : IsOpFiniteRefinementV2 O O id := by
  have hA := h3m3_at hO
  refine ⟨fun _ => ⟨rfl, Subset.rfl, Subset.rfl⟩, fun _ _ => ⟨Subset.rfl, Subset.rfl⟩,
    fun _ _ _ => Subset.rfl, fun _ _ _ _ => Subset.rfl, ?_, ?_,
    fun _ _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl,
    Filter.Eventually.of_forall fun _ => ⟨fun _ => Subset.rfl,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩,
    fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl,
    rfl, rfl, rfl, rfl⟩
  · rcases h3m3_sky0 hO with ⟨W, hWn, _, _, hW⟩
    filter_upwards [hWn] with x hx ab1 ab2 z
    have hIn : AtlasInChart O.OY (O.Q x ab1 ab2 z) (O.Q x ab1 ab2 z).1 :=
      ((hW x hx).1.1 ab1 ab2 z ab1 ab2 z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
    exact ⟨⟨_, hIn, h3m3_same_symm hA (h3m3_in_coord hIn)⟩, fun a ha => ⟨h3m3_same_symm hA (h3m3_in_coord ha), rfl⟩⟩
  · rcases h3m3_sky0 hO with ⟨W, hWn, _, _, hW⟩
    filter_upwards [hWn] with x hx ab1 ab2 z t ht
    exact ⟨((hW x hx).2.1 ab1 ab2 z t ht).1, ((hW x hx).2.1 ab1 ab2 z t ht).2.1⟩

private lemma h3m3_id_near {Lam : ℂ} {ι : Type} [Fintype ι] {O : IndependentOperatorTuple ι}
    {x0 : MPt} (hO : IsIndependentOperatorObjectV2 Lam O) (hSky : h4HasLocalSkyModuleDataV1 O x0) :
    h4IsOpRefinementNear O O id x0 := by
  have hA := h3m3_at hO; rcases hSky with ⟨W, hWn, _, _, hW⟩
  filter_upwards [hWn] with x hx
  have h1 : ∀ ab1 ab2 z, (∃ a, AtlasInChart O.OY (O.Q x ab1 ab2 z) a ∧
      AtlasSame O.OY O.phiY (a, atlasCoord O.phiY (O.Q x ab1 ab2 z) a) (O.Q x ab1 ab2 z)) ∧
      ∀ a, AtlasInChart O.OY (O.Q x ab1 ab2 z) a →
        AtlasSame O.OY O.phiY (a, atlasCoord O.phiY (O.Q x ab1 ab2 z) a) (O.Q x ab1 ab2 z) ∧
        O.tau x ab1 ab2 z a = O.tau x ab1 ab2 z a := fun ab1 ab2 z => by
    have hIn : AtlasInChart O.OY (O.Q x ab1 ab2 z) (O.Q x ab1 ab2 z).1 :=
      ((hW x hx).1.1 ab1 ab2 z ab1 ab2 z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
    exact ⟨⟨_, hIn, h3m3_same_symm hA (h3m3_in_coord hIn)⟩, fun a ha => ⟨h3m3_same_symm hA (h3m3_in_coord ha), rfl⟩⟩
  exact ⟨h1, fun ab1 ab2 z t ht => ⟨((hW x hx).2.1 ab1 ab2 z t ht).1, ((hW x hx).2.1 ab1 ab2 z t ht).2.1⟩,
    fun _ => Subset.rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩

private lemma h3m3_id_aff_comp {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O)
      (idCalibratedAffineHom (opToCalibratedAffine O)) := by
  have hC := h3m3_cal hO; have hA := h3m3_at hO
  have hIdHol : ∀ p : ι × P9Pt, p.2 ∈ O.UY p.1 →
      ∃ j, IsAtlasHolAt O.OY O.phiY (fun x => (p.1, x)) p.2 j := fun p hp =>
    ⟨p.1, Filter.mem_of_superset ((hA.1 p.1).mem_nhds hp) fun y hy => show y ∈ O.OY p.1 p.1 by rw [(hA.2.2.1 p.1).1]; exact hy,
      differentiableAt_id.congr_of_eventuallyEq
        (Filter.mem_of_superset ((hA.1 p.1).mem_nhds hp) fun y hy => (hA.2.2.1 p.1).2 y hy)⟩
  have hNb : IsAtlasNbhd O.UY O.OY O.phiY O.UY {p | ∃ a b z, p = O.Q 0 a b z} :=
    ⟨fun i => ⟨hA.1 i, Subset.rfl⟩, by
      rintro p ⟨a, b, z, rfl⟩
      have hMem := (hA.2.1 _ _).2 (h3m3_sky_self_in (h3m3_sky0 hO) a b z)
      exact ⟨O.Q 0 a b z, h3m3_same_refl hA hMem, hMem⟩⟩
  refine ⟨analyticAt_id, rfl, hasFDerivAt_id 0, hNb, hNb,
    ⟨fun _ _ _ _ h => h, hIdHol⟩, ⟨fun _ _ _ _ h => h, hIdHol⟩,
    fun _ _ ⟨p0, h1, h2, h3⟩ => ⟨p0, h3m3_same_symm hA h3, h2, h3m3_same_symm hA h1⟩,
    fun _ _ ⟨p0, h1, h2, h3⟩ => ⟨p0, h3m3_same_symm hA h3, h2, h3m3_same_symm hA h1⟩,
    fun i j => ⟨(hC.1.2.1.1.1 i j).mono fun _ hy => hy.2, (hC.2.2.2.1.1 i j).mono fun _ hy => hy.2⟩,
    fun i y j _ hIn => ⟨h3m3_cY_ne_zero hO i j y hIn, fun v => hC.1.2.1.2.2.2.2 i j y hIn v⟩,
    fun i i2 j j2 y y2 _ _ hSame hIn1 hIn2 => by
      have hS1 : y ∈ O.OY i i2 := hSame.1
      have hS2 : O.phiY i i2 y = y2 := hSame.2
      have hIn1' : y ∈ O.OY i j := hIn1
      have hIn2' : y2 ∈ O.OY i2 j2 := hIn2
      have h1 := hC.1.2.1.1.2.2 i i2 j2 y hS1 (by change O.phiY i i2 y ∈ O.OY i2 j2; rw [hS2]; exact hIn2')
      have hIn12 : O.phiY i j y ∈ O.OY j j2 := (h3m3_same_trans hA (h3m3_same_symm hA (h3m3_in_coord hIn1))
        (h3m3_same_trans hA hSame (h3m3_in_coord hIn2))).1
      have h2 := hC.1.2.1.1.2.2 i j j2 y hIn1' hIn12
      have ha1 := hC.2.2.2.1.2.2 i i2 j2 y hS1 (by change O.phiY i i2 y ∈ O.OY i2 j2; rw [hS2]; exact hIn2')
      have ha2 := hC.2.2.2.1.2.2 i j j2 y hIn1' hIn12
      dsimp only [opToCalibratedAffine] at h1 h2 ha1 ha2
      dsimp only [idCalibratedAffineHom, opToCalibratedAffine, atlasCoord, id_eq]
      rw [← hS2]; exact ⟨by rw [h1, h2], by linear_combination ha2 - ha1⟩,
    ?_⟩
  filter_upwards [hC.1.2.2.2, hC.2.2.2.2.1] with x hx hLift
  refine ⟨fun a z => (a, z), fun b z => (b, z), fun ab1 ab2 z => ⟨?_, fun i j hi _ _ hjQ => ?_⟩⟩
  · have hMem := (hA.2.1 _ _).2 (hx.1 ab1 ab2 z ab1 ab2 z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
    exact ⟨O.Q x ab1 ab2 z, h3m3_same_refl hA hMem, hMem, h3m3_same_refl hA hMem⟩
  · exact hLift.2.2.2.1 ab1 ab2 z i j hi hjQ

private lemma h3m3_oy_full_of_from {Lam : ℂ} {ι α : Type}
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple α}
    {ref : α → ι} {h_from : CalibratedAffineHom α ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hO' : IsIndependentOperatorObjectV2 Lam O')
    (hVsrc : h_from.Vsrc = O'.UY) (hF : h_from.f = fun p => (ref p.1, p.2))
    (hComp : IsCalibratedAffineComparison (opToCalibratedAffine O') (opToCalibratedAffine O) h_from) :
    ∀ a b, O.OY (ref a) (ref b) ∩ O'.UY a ∩ (O.phiY (ref a) (ref b)) ⁻¹' O'.UY b ⊆ O'.OY a b := by
  have hA := h3m3_at hO; have hA' := h3m3_at hO'
  intro a b y ⟨⟨hyO, hyUa⟩, hyUb⟩
  have hM1 : AtlasMapsTo O'.OY O'.phiY O.OY O.phiY h_from.Vsrc h_from.f (a, y) (ref b, O.phiY (ref a) (ref b) y) :=
    ⟨(a, y), h3m3_same_refl hA' hyUa, hVsrc ▸ hyUa, by rw [hF]; exact ⟨hyO, rfl⟩⟩
  have hM2 : AtlasMapsTo O'.OY O'.phiY O.OY O.phiY h_from.Vsrc h_from.f (b, O.phiY (ref a) (ref b) y)
      (ref b, O.phiY (ref a) (ref b) y) :=
    ⟨(b, O.phiY (ref a) (ref b) y), h3m3_same_refl hA' hyUb, hVsrc ▸ hyUb,
      by rw [hF]; exact h3m3_same_refl hA ((hA.2.1 (ref b) (ref a)).2 (hA.2.2.2.2.1 (ref a) (ref b) hyO))⟩
  rcases hComp.2.2.2.2.2.2.2.1 _ _ hM1 with ⟨q1, hq1S, hq1V, hq1I⟩
  rcases hComp.2.2.2.2.2.2.2.1 _ _ hM2 with ⟨q2, hq2S, hq2V, hq2I⟩
  exact (h3m3_same_trans hA' (h3m3_same_symm hA' hq1I)
    (h3m3_same_trans hA' (hComp.2.2.2.2.2.2.1.1 q1 q2 hq1V hq2V (h3m3_same_trans hA (h3m3_same_symm hA hq1S) hq2S)) hq2I)).1

private lemma h3m3_oy_full_of_to {Lam : ℂ} {ι α : Type}
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple α}
    {ref : α → ι} {h_to : CalibratedAffineHom ι α}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hO' : IsIndependentOperatorObjectV2 Lam O')
    (hVtgt : h_to.Vtgt = O'.UY) (hFI : h_to.fInv = fun p => (ref p.1, p.2))
    (hComp : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O') h_to) :
    ∀ a b, O.OY (ref a) (ref b) ∩ O'.UY a ∩ (O.phiY (ref a) (ref b)) ⁻¹' O'.UY b ⊆ O'.OY a b := by
  have hA := h3m3_at hO; have hA' := h3m3_at hO'
  intro a b y ⟨⟨hyO, hyUa⟩, hyUb⟩
  have hM1 : AtlasMapsTo O'.OY O'.phiY O.OY O.phiY h_to.Vtgt h_to.fInv (a, y) (ref b, O.phiY (ref a) (ref b) y) :=
    ⟨(a, y), h3m3_same_refl hA' hyUa, hVtgt ▸ hyUa, by rw [hFI]; exact ⟨hyO, rfl⟩⟩
  have hM2 : AtlasMapsTo O'.OY O'.phiY O.OY O.phiY h_to.Vtgt h_to.fInv (b, O.phiY (ref a) (ref b) y)
      (ref b, O.phiY (ref a) (ref b) y) :=
    ⟨(b, O.phiY (ref a) (ref b) y), h3m3_same_refl hA' hyUb, hVtgt ▸ hyUb,
      by rw [hFI]; exact h3m3_same_refl hA ((hA.2.1 (ref b) (ref a)).2 (hA.2.2.2.2.1 (ref a) (ref b) hyO))⟩
  rcases hComp.2.2.2.2.2.2.2.2.1 _ _ hM1 with ⟨q1, hq1S, hq1V, hq1F⟩
  rcases hComp.2.2.2.2.2.2.2.2.1 _ _ hM2 with ⟨q2, hq2S, hq2V, hq2F⟩
  exact (h3m3_same_trans hA' (h3m3_same_symm hA' hq1F)
    (h3m3_same_trans hA' (hComp.2.2.2.2.2.1.1 q1 q2 hq1V hq2V (h3m3_same_trans hA (h3m3_same_symm hA hq1S) hq2S)) hq2F)).1

private lemma h3m3_oy_full_comp {ι α β : Type} [Fintype α] [Fintype β]
    {O : IndependentOperatorTuple ι} {O1 : IndependentOperatorTuple α} {O2 : IndependentOperatorTuple β}
    {r1 : α → ι} {r2 : β → α}
    (hRef1 : IsOpFiniteRefinementV2 O O1 r1) (hRef2 : IsOpFiniteRefinementV2 O1 O2 r2)
    (hF1 : ∀ a b, O.OY (r1 a) (r1 b) ∩ O1.UY a ∩ (O.phiY (r1 a) (r1 b)) ⁻¹' O1.UY b ⊆ O1.OY a b)
    (hF2 : ∀ a b, O1.OY (r2 a) (r2 b) ∩ O2.UY a ∩ (O1.phiY (r2 a) (r2 b)) ⁻¹' O2.UY b ⊆ O2.OY a b) :
    ∀ a b, O.OY (r1 (r2 a)) (r1 (r2 b)) ∩ O2.UY a ∩ (O.phiY (r1 (r2 a)) (r1 (r2 b))) ⁻¹' O2.UY b ⊆ O2.OY a b := by
  intro a b y ⟨⟨hyO, hyUa⟩, hyUb⟩
  have h1 := hF1 (r2 a) (r2 b) ⟨⟨hyO, (hRef2.1 a).2.1 hyUa⟩, (hRef2.1 b).2.1 hyUb⟩
  exact hF2 a b ⟨⟨h1, hyUa⟩, by
    show O1.phiY (r2 a) (r2 b) y ∈ O2.UY b; rw [(hRef1.2.2.2.2.2.2.1 (r2 a) (r2 b) y h1).1]; exact hyUb⟩

private lemma h3m3_oy_full_mid {ι α β : Type} [Fintype α] [Fintype β]
    {O : IndependentOperatorTuple ι} {O1 : IndependentOperatorTuple α} {O2 : IndependentOperatorTuple β}
    {r1 : α → ι} {r2 : β → α} (hRef1 : IsOpFiniteRefinementV2 O O1 r1)
    (hF : ∀ a b, O.OY (r1 (r2 a)) (r1 (r2 b)) ∩ O2.UY a ∩ (O.phiY (r1 (r2 a)) (r1 (r2 b))) ⁻¹' O2.UY b ⊆ O2.OY a b) :
    ∀ a b, O1.OY (r2 a) (r2 b) ∩ O2.UY a ∩ (O1.phiY (r2 a) (r2 b)) ⁻¹' O2.UY b ⊆ O2.OY a b := by
  intro a b y ⟨⟨hyO, hyUa⟩, hyUb⟩
  exact hF a b ⟨⟨(hRef1.2.1 (r2 a) (r2 b)).1 hyO, hyUa⟩, by
    show O.phiY (r1 (r2 a)) (r1 (r2 b)) y ∈ O2.UY b; rw [← (hRef1.2.2.2.2.2.2.1 (r2 a) (r2 b) y hyO).1]; exact hyUb⟩

private lemma h3m3_comp_f {ι₁ ι₂ ι₃ : Type} (C2 : CalibratedAffineTuple ι₂)
    (h12 : CalibratedAffineHom ι₁ ι₂) (h23 : CalibratedAffineHom ι₂ ι₃) (p : ι₁ × P9Pt)
    (hEx : ∃ j, AtlasInChart C2.O (h12.f p) j ∧ atlasCoord C2.phi (h12.f p) j ∈ h23.Vsrc j) :
    (h4CompAffHom C2 h12 h23).f p = h23.f (hEx.choose, atlasCoord C2.phi (h12.f p) hEx.choose) := by
  dsimp only [h4CompAffHom]; split_ifs; rfl

private lemma h3m3_comp_unit {ι₁ ι₂ ι₃ : Type} (C2 : CalibratedAffineTuple ι₂)
    (h12 : CalibratedAffineHom ι₁ ι₂) (h23 : CalibratedAffineHom ι₂ ι₃) (i : ι₁) (k : ι₃) (y : P9Pt)
    (hEx : ∃ j, AtlasInChart C2.O (h12.f (i, y)) j ∧ atlasCoord C2.phi (h12.f (i, y)) j ∈ h23.Vsrc j) :
    (h4CompAffHom C2 h12 h23).unit i k y =
      h23.unit hEx.choose k (atlasCoord C2.phi (h12.f (i, y)) hEx.choose) * h12.unit i hEx.choose y := by
  dsimp only [h4CompAffHom]; split_ifs; rfl

private lemma h3m3_triple_same_and_unit {Lam : ℂ} {ι κ α β : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1' : IndependentOperatorTuple α} {O2' : IndependentOperatorTuple β}
    {h_from : CalibratedAffineHom α ι} {h_to : CalibratedAffineHom κ β}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hFc : IsCalibratedAffineComparison (opToCalibratedAffine O1') (opToCalibratedAffine O1) h_from)
    (hTc : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2') h_to)
    (hh : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h s) :
    let hC := h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from h) h_to
    (∀ p q : α × P9Pt, p.2 ∈ hC.Vsrc p.1 → q.2 ∈ hC.Vsrc q.1 →
      AtlasSame O1'.OY O1'.phiY p q → AtlasSame O2'.OY O2'.phiY (hC.f p) (hC.f q)) ∧
    (∀ i y j, y ∈ hC.Vsrc i → AtlasInChart O2'.OY (hC.f (i, y)) j → hC.unit i j y ≠ 0) := by
  have hA1 := h3m3_at hO1; have hA2 := h3m3_at hO2
  let hm := h4CompAffHom (opToCalibratedAffine O1) h_from h
  let hC := h4CompAffHom (opToCalibratedAffine O2) hm h_to
  refine ⟨fun ⟨pa, py⟩ ⟨qa, qy⟩ ⟨⟨hpU, hE1p⟩, hE2p⟩ ⟨⟨hqU, hE1q⟩, hE2q⟩ hSpq => ?_,
    fun i y j ⟨⟨hyU, hE1⟩, hE2⟩ hIn => ?_⟩
  · have hMFp : hm.f (pa, py) = h.f (hE1p.choose, atlasCoord O1.phiY (h_from.f (pa, py)) hE1p.choose) :=
      h3m3_comp_f (opToCalibratedAffine O1) h_from h (pa, py) hE1p
    have hMFq : hm.f (qa, qy) = h.f (hE1q.choose, atlasCoord O1.phiY (h_from.f (qa, qy)) hE1q.choose) :=
      h3m3_comp_f (opToCalibratedAffine O1) h_from h (qa, qy) hE1q
    have hS1 := h3m3_same_trans hA1 (h3m3_same_symm hA1 (h3m3_in_coord hE1p.choose_spec.1))
      (h3m3_same_trans hA1 (hFc.2.2.2.2.2.1.1 (pa, py) (qa, qy) hpU hqU hSpq) (h3m3_in_coord hE1q.choose_spec.1))
    have hSp2 : AtlasSame O2.OY O2.phiY (h.f (hE1p.choose, atlasCoord O1.phiY (h_from.f (pa, py)) hE1p.choose))
        (hE2p.choose, atlasCoord O2.phiY (hm.f (pa, py)) hE2p.choose) := by
      rw [← hMFp]; exact h3m3_in_coord hE2p.choose_spec.1
    have hSq2 : AtlasSame O2.OY O2.phiY (h.f (hE1q.choose, atlasCoord O1.phiY (h_from.f (qa, qy)) hE1q.choose))
        (hE2q.choose, atlasCoord O2.phiY (hm.f (qa, qy)) hE2q.choose) := by
      rw [← hMFq]; exact h3m3_in_coord hE2q.choose_spec.1
    have hS2 := h3m3_same_trans hA2 (h3m3_same_symm hA2 hSp2)
      (h3m3_same_trans hA2 (hh.2.2.2.2.2.2.1.1 _ _ hE1p.choose_spec.2 hE1q.choose_spec.2 hS1) hSq2)
    have hFp := h3m3_comp_f (opToCalibratedAffine O2) hm h_to (pa, py) hE2p
    have hFq := h3m3_comp_f (opToCalibratedAffine O2) hm h_to (qa, qy) hE2q
    rw [hFp, hFq]; exact hTc.2.2.2.2.2.1.1 _ _ hE2p.choose_spec.2 hE2q.choose_spec.2 hS2
  · have hFiy := h3m3_comp_f (opToCalibratedAffine O2) hm h_to (i, y) hE2
    have hIn' : AtlasInChart O2'.OY (h_to.f (hE2.choose, atlasCoord O2.phiY (hm.f (i, y)) hE2.choose)) j :=
      hFiy ▸ hIn
    have hMF := h3m3_comp_f (opToCalibratedAffine O1) h_from h (i, y) hE1
    have hU : hC.unit i j y = h_to.unit hE2.choose j (atlasCoord O2.phiY (hm.f (i, y)) hE2.choose) *
        (h.unit hE1.choose hE2.choose (atlasCoord O1.phiY (h_from.f (i, y)) hE1.choose) *
          h_from.unit i hE1.choose y) := by
      rw [h3m3_comp_unit (opToCalibratedAffine O2) hm h_to i j y hE2,
        h3m3_comp_unit (opToCalibratedAffine O1) h_from h i hE2.choose y hE1]
      rfl
    rw [hU]
    exact mul_ne_zero (hTc.2.2.2.2.2.2.2.2.2.2.1 _ _ j hE2.choose_spec.2 hIn').1
      (mul_ne_zero (hh.2.2.2.2.2.2.2.2.2.2.2.1 _ _ hE2.choose hE1.choose_spec.2 (hMF ▸ hE2.choose_spec.1)).1
        (hFc.2.2.2.2.2.2.2.2.2.2.1 i y hE1.choose hyU hE1.choose_spec.1).1)

/-! ### Section 2: Moving Guarded Common-Refinement Comparator -/

private lemma h3m3_moving_guarded_common_ref
    (hChosen : T_h_4c2c_chosen_chart_restriction_v1)
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hRefRestr : T_h_4c2c_refinement_restriction_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hCommon : T_h_4c2c_common_refinement_and_arrow_lift_v1)
    (hh2a1 : T_j_6e_h2a1_root_reanchor_v1)
    (hh3m1 : T_j_6e_h3m1_moving_domain_restr_and_shadow_v1)
    (hh3m2 : T_j_6e_h3m2_moving_root_reanchor_v1)
    (hh3m3a : T_j_6e_h3m3a_moving_ref_eval_and_iso_v1)
    (hh3m3b : T_j_6e_h3m3b_moving_germ_comp_and_transfer_v1)
    (hh3m3c : T_j_6e_h3m3c_src_id_rooted_transfer_v1) :
    T_j_6e_h3m3_moving_guarded_common_ref_v1 := by
  intro Lam ι κ α₀ β₀ γ₁ δ₁ γ₂ δ₂ _ _ _ _ _ _ mA nA mB nB
    O1 O2 O1_A O2_A O1_B O2_B r1A r2A r1B r2B h_from1A h_to2A h_from1B h_to2B
    rho E phi psi h1_O h2_O c1 c2 oldS oldT asrc atgt bsrc btgt A1 A2 B1 B2 hc10 hc20
    C1 C2 x2 hO1 hO2 hO1A hO2A hO1B hO2B hSky2 hClk2 hR1A hR2A hR1B hR2B hSky2A hSky2B hNear2A hNear2B
    hFAb hFAs hFAf hFAc hTAb hTAt hTAi hTAc hTAcov hFBb hFBs hFBf hFBc hTBb hTBt hTBi hTBc hTBcov
    h1Arr h2Arr hG1 hG2 hEq0 hAncA1 hAncA2 hAncB1 hAncB2 hc1 hc2
  -- Step 1: Unpack anchored roots and invoke H.4 common-refinement engine.
  rcases hAncA1 with ⟨hAs1, CsA, oldAS, hAncCsA, hIdxAS, hFlAS, hSameAS⟩
  rcases hAncA2 with ⟨hAt2, CtA, oldAT, hAncCtA, hIdxAT, hFlAT, hSameAT⟩
  rcases hAncB1 with ⟨hBs1, CsB, oldBS, hAncCsB, hIdxBS, hFlBS, hSameBS⟩
  rcases hAncB2 with ⟨hBt2, CtB, oldBT, hAncCtB, hIdxBT, hFlBT, hSameBT⟩
  have hAt2_raw : ∀ b q, ((q 0, q 1), (1 : ℂ)) ∈ O2_A.modDom (c1.affHom.base 0) b → atgt (c1.affHom.base 0) b q := by
    have hG : ∀ (y : MPt) (hy : y = x2), (∀ b q, ((q 0, q 1), (1 : ℂ)) ∈ O2_A.modDom x2 b → atgt x2 b q) →
        ∀ b q, ((q 0, q 1), (1 : ℂ)) ∈ O2_A.modDom y b → atgt y b q := by rintro _ rfl h; exact h
    exact hG _ hc10 hAt2
  have hA2_props : (∀ a, CtA.index (oldAT a) = r2A (A2.index a)) ∧ (∀ s, A2.flat s = CtA.flat 0) ∧
      h4SameOriginalRootSliceV1 CtA A2 oldAT := by
    have hG : ∀ (y : MPt) (hy : y = x2) (A : H1SlitProjectiveCalibrationAtlasV1 (α := δ₁) (fun _ => O2_A) (fun _ => y) atgt),
        (∀ a, CtA.index (oldAT a) = r2A ((hy ▸ A).index a)) → (∀ s, (hy ▸ A).flat s = CtA.flat 0) →
        h4SameOriginalRootSliceV1 CtA (hy ▸ A) oldAT →
        (∀ a, CtA.index (oldAT a) = r2A (A.index a)) ∧ (∀ s, A.flat s = CtA.flat 0) ∧
        h4SameOriginalRootSliceV1 CtA A oldAT := by rintro _ rfl _ h1 h2 h3; exact ⟨h1, h2, h3⟩
    exact hG _ hc10 A2 hIdxAT hFlAT hSameAT
  have hB2_props : (∀ a, CtB.index (oldBT a) = r2B (B2.index a)) ∧ (∀ s, B2.flat s = CtB.flat 0) ∧
      h4SameOriginalRootSliceV1 CtB B2 oldBT := by
    have hG : ∀ (y : MPt) (hy : y = x2) (B : H1SlitProjectiveCalibrationAtlasV1 (α := δ₂) (fun _ => O2_B) (fun _ => y) btgt),
        (∀ a, CtB.index (oldBT a) = r2B ((hy ▸ B).index a)) → (∀ s, (hy ▸ B).flat s = CtB.flat 0) →
        h4SameOriginalRootSliceV1 CtB (hy ▸ B) oldBT →
        (∀ a, CtB.index (oldBT a) = r2B (B.index a)) ∧ (∀ s, B.flat s = CtB.flat 0) ∧
        h4SameOriginalRootSliceV1 CtB B oldBT := by rintro _ rfl _ h1 h2 h3; exact ⟨h1, h2, h3⟩
    exact hG _ hc20 B2 hIdxBT hFlBT hSameBT
  rcases hCommon.1 oldS oldT CsA CtA CsB CtB A1 A2 B1 B2 oldAS oldAT oldBS oldBT
      hO1 hO2 hO1A hO2A hO1B hO2B hSky2 hClk2 hR1A hR2A hR1B hR2B hSky2A hSky2B hNear2A hNear2B
      hFAb hFAs hFAf hFAc hTAb hTAt hTAi hTAc hTAcov hFBb hFBs hFBf hFBc hTBb hTBt hTBi hTBc hTBcov
      h1Arr h2Arr hG1 hG2 hAncCsA hAncCtA hAncCsB hAncCtB hIdxAS hA2_props.1 hIdxBS hB2_props.1
      hFlAS hA2_props.2.1 hFlBS hB2_props.2.1 hAs1 hAt2_raw hSameAS hA2_props.2.2 hSameBS hB2_props.2.2
      hc1 hc2 hEq0 with
    ⟨mC, nC, O1_C, O2_C, p1A, p2A, p1B, p2B, h_from1C, h_to2C, c1_C, c2_C, γC, δC, fγC, fδC,
     Cs_C, Ct_C, old1C, old2C, h1C0, h2C0,
     hO1C, hO2C, hR1C, hR2C, hR1AC, hR2AC, hSky1C, hSky2C, hNear1C, hNear2C,
     hUY1B, hUY2B, hFCb, hFCs, hFCf, hFCc, hTCb, hTCt, hTCi, hTCc, hTCcov,
     _, _, _, _, _, h1Cs, h1Cb, h1Ck, h1CT, h1CF, h1CG, h2Cs, h2Cb, h2Ck, h2CT, h2CF, h2CG,
     hc1C, hc2C, hEqC⟩
  let _ : Fintype γC := fγC; let _ : Fintype δC := fδC
  let r1C : Fin mC → ι := r1A ∘ p1A; let r2C : Fin nC → κ := r2A ∘ p2A
  have hNear2AC : h4IsOpRefinementNear O2_A O2_C p2A x2 :=
    hh3m3a.1 hO2 hO2A hO2C hR2AC hSky2A hSky2C hNear2A hNear2C hTAt hTAi hTAc
  have hA1 := h3m3_at hO1; have hA2 := h3m3_at hO2
  have hA1A := h3m3_at hO1A; have hA1B := h3m3_at hO1B; have hA1C := h3m3_at hO1C; have hA2C := h3m3_at hO2C
  have hA2B := h3m3_at hO2B
  -- Step 2: Shrink ONLY source O1_C -> O1_E so every source chart UY a carries all domain/germ guards.
  rcases hG1.1 with ⟨_, W1A, hW1An, _, hW1Am, hW1Au⟩
  rcases hG2.1 with ⟨_, W2B, hW2Bn, _, hW2Bm, hW2Bu⟩
  rcases h1CG.1 with ⟨_, W1C, hW1Cn, _, hW1Cm, hW1Cu⟩
  rcases h2CG.1 with ⟨_, W2C, hW2Cn, _, hW2Cm, hW2Cu⟩
  let U1_E : Fin mC → Set P9Pt := fun a =>
    O1_C.UY a ∩ c1_C.affHom.Vsrc a ∩ c2_C.affHom.Vsrc a ∩ c1.affHom.Vsrc (p1A a) ∩
    (O1.phiY (r1C a) (r1B (p1B a)) ⁻¹' c2.affHom.Vsrc (p1B a)) ∩
    {y ∈ O1_C.UY a | AtlasIn O1_C.OY O1_C.phiY W1C (a, y)} ∩
    {y ∈ O1_C.UY a | AtlasIn O1_C.OY O1_C.phiY W2C (a, y)} ∩
    {y ∈ O1_C.UY a | AtlasIn O1_A.OY O1_A.phiY W1A (p1A a, y)} ∩
    {y ∈ O1_C.UY a | AtlasIn O1_B.OY O1_B.phiY W2B (p1B a, O1.phiY (r1C a) (r1B (p1B a)) y)} ∩
    {y ∈ O1_C.UY a | AtlasIn O1.OY O1.phiY h1_O.Vsrc (r1C a, y)} ∩
    {y ∈ O1_C.UY a | AtlasIn O1.OY O1.phiY h2_O.Vsrc (r1C a, y)} ∩
    {y ∈ O1_C.UY a | f1ContactToPhase y 1 ∈ O1.OOp (r1C a) (r1B (p1B a)) ∧
      f1ContactSymplect (O1.phiY (r1C a) (r1B (p1B a))) (O1.cY (r1C a) (r1B (p1B a)))
        (f1ContactToPhase y 1) ∈ O1_B.UOp (p1B a) ∩ O1.OOp (r1B (p1B a)) (r1C a)}
  have hU1EO : ∀ a, IsOpen (U1_E a) := fun a => by
    have hPhi1 : ContinuousOn (O1.phiY (r1C a) (r1B (p1B a))) (O1_C.UY a) := ((hA1.2.2.2.1 _ _).continuousOn).mono (hUY1B a).1
    have hO_c2V := hPhi1.isOpen_inter_preimage (hA1C.1 a) (hc2.1.2.2.2.2.1.1 (p1B a)).1
    have hO_W1A : IsOpen {y ∈ O1_C.UY a | AtlasIn O1_A.OY O1_A.phiY W1A (p1A a, y)} := by
      have hEq : {y ∈ O1_C.UY a | AtlasIn O1_A.OY O1_A.phiY W1A (p1A a, y)} =
          O1_C.UY a ∩ {y ∈ O1_A.UY (p1A a) | AtlasIn O1_A.OY O1_A.phiY W1A (p1A a, y)} := by
        ext y; exact ⟨fun h => ⟨h.1, (hR1AC.1 a).2.1 h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
      rw [hEq]; exact (hA1C.1 a).inter (h3m3_atlasIn_open hA1A (fun k => (hW1An.1 k).1) (p1A a))
    have hO_W2B : IsOpen {y ∈ O1_C.UY a | AtlasIn O1_B.OY O1_B.phiY W2B (p1B a, O1.phiY (r1C a) (r1B (p1B a)) y)} := by
      have hEq : {y ∈ O1_C.UY a | AtlasIn O1_B.OY O1_B.phiY W2B (p1B a, O1.phiY (r1C a) (r1B (p1B a)) y)} =
          O1_C.UY a ∩ O1.phiY (r1C a) (r1B (p1B a)) ⁻¹' {y ∈ O1_B.UY (p1B a) | AtlasIn O1_B.OY O1_B.phiY W2B (p1B a, y)} := by
        ext y; exact ⟨fun h => ⟨h.1, (hUY1B a).2 h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
      rw [hEq]; exact hPhi1.isOpen_inter_preimage (hA1C.1 a) (h3m3_atlasIn_open hA1B (fun k => (hW2Bn.1 k).1) (p1B a))
    have hO_h1 : IsOpen {y ∈ O1_C.UY a | AtlasIn O1.OY O1.phiY h1_O.Vsrc (r1C a, y)} := by
      have hEq : {y ∈ O1_C.UY a | AtlasIn O1.OY O1.phiY h1_O.Vsrc (r1C a, y)} =
          O1_C.UY a ∩ {y ∈ O1.UY (r1C a) | AtlasIn O1.OY O1.phiY h1_O.Vsrc (r1C a, y)} := by
        ext y; exact ⟨fun h => ⟨h.1, (hR1C.1 a).2.1 h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
      rw [hEq]; exact (hA1C.1 a).inter (h3m3_atlasIn_open hA1 (fun k => (h1Arr.2.2.2.2.1.1 k).1) (r1C a))
    have hO_h2 : IsOpen {y ∈ O1_C.UY a | AtlasIn O1.OY O1.phiY h2_O.Vsrc (r1C a, y)} := by
      have hEq : {y ∈ O1_C.UY a | AtlasIn O1.OY O1.phiY h2_O.Vsrc (r1C a, y)} =
          O1_C.UY a ∩ {y ∈ O1.UY (r1C a) | AtlasIn O1.OY O1.phiY h2_O.Vsrc (r1C a, y)} := by
        ext y; exact ⟨fun h => ⟨h.1, (hR1C.1 a).2.1 h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
      rw [hEq]; exact (hA1C.1 a).inter (h3m3_atlasIn_open hA1 (fun k => (h2Arr.2.2.2.2.1.1 k).1) (r1C a))
    have hO_ph : IsOpen {y ∈ O1_C.UY a | f1ContactToPhase y 1 ∈ O1.OOp (r1C a) (r1B (p1B a)) ∧
        f1ContactSymplect (O1.phiY (r1C a) (r1B (p1B a))) (O1.cY (r1C a) (r1B (p1B a)))
          (f1ContactToPhase y 1) ∈ O1_B.UOp (p1B a) ∩ O1.OOp (r1B (p1B a)) (r1C a)} := by
      have h1 : IsOpen (O1_C.UY a ∩ (fun y => f1ContactToPhase y 1) ⁻¹' O1.OOp (r1C a) (r1B (p1B a))) :=
        (hA1C.1 a).inter ((hO1.1.2.1 (r1C a) (r1B (p1B a))).1.preimage h3m3_cont_c2p1)
      have hCompC : ContinuousOn (fun y => f1ContactSymplect (O1.phiY (r1C a) (r1B (p1B a)))
          (O1.cY (r1C a) (r1B (p1B a))) (f1ContactToPhase y 1))
          (O1_C.UY a ∩ (fun y => f1ContactToPhase y 1) ⁻¹' O1.OOp (r1C a) (r1B (p1B a))) :=
        (h3m3_symp_contOn hO1 (r1C a) (r1B (p1B a))).mono (Set.inter_subset_left.trans (hUY1B a).1)
      have h2 := hCompC.isOpen_inter_preimage h1
        ((hO1B.1.1 (p1B a)).1.inter (hO1.1.2.1 (r1B (p1B a)) (r1C a)).1)
      convert h2 using 1; ext y; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
    have hBase : IsOpen (O1_C.UY a ∩ c1_C.affHom.Vsrc a ∩ c2_C.affHom.Vsrc a ∩ c1.affHom.Vsrc (p1A a) ∩
        O1.phiY (r1C a) (r1B (p1B a)) ⁻¹' c2.affHom.Vsrc (p1B a)) := by
      have hEq : O1_C.UY a ∩ c1_C.affHom.Vsrc a ∩ c2_C.affHom.Vsrc a ∩ c1.affHom.Vsrc (p1A a) ∩
          O1.phiY (r1C a) (r1B (p1B a)) ⁻¹' c2.affHom.Vsrc (p1B a) =
          (O1_C.UY a ∩ O1.phiY (r1C a) (r1B (p1B a)) ⁻¹' c2.affHom.Vsrc (p1B a)) ∩
          c1_C.affHom.Vsrc a ∩ c2_C.affHom.Vsrc a ∩ c1.affHom.Vsrc (p1A a) := by
        ext y; simp [and_left_comm, and_comm]
      rw [hEq]
      exact ((hO_c2V.inter (hc1C.1.2.2.2.2.1.1 a).1).inter (hc2C.1.2.2.2.2.1.1 a).1).inter (hc1.1.2.2.2.2.1.1 (p1A a)).1
    exact ((((((hBase.inter (h3m3_atlasIn_open hA1C (fun k => (hW1Cn.1 k).1) a)).inter
      (h3m3_atlasIn_open hA1C (fun k => (hW2Cn.1 k).1) a)).inter hO_W1A).inter hO_W2B).inter
      hO_h1).inter hO_h2).inter hO_ph
  have hU1ECov : ∀ a b z u, AtlasInChart O1_C.OY (O1_C.Q 0 a b z) u →
      atlasCoord O1_C.phiY (O1_C.Q 0 a b z) u ∈ U1_E u := fun a b z u hu => by
    set y := atlasCoord O1_C.phiY (O1_C.Q 0 a b z) u
    have hyU : y ∈ O1_C.UY u := (hA1C.2.1 u _).2 (hA1C.2.2.2.2.1 _ u hu)
    have hSameO := (((hNear1C.self_of_nhds).1 a b z).2 u hu).1
    have hSameA := (((h3m3_near0 hR1AC).self_of_nhds).1 a b z).2 u hu |>.1
    have hInA := (h3m3_same_symm hA1A hSameA).1
    have hEqA : atlasCoord O1_A.phiY (O1_A.Q 0 a b z) (p1A u) = y := (h3m3_same_symm hA1A hSameA).2
    have hInO := (h3m3_same_symm hA1 hSameO).1
    have hEqO : atlasCoord O1.phiY (O1.Q 0 a b z) (r1C u) = y := (h3m3_same_symm hA1 hSameO).2
    set yB := O1.phiY (r1C u) (r1B (p1B u)) y
    have hyBU := (hUY1B u).2 hyU
    have hSameOB := h3m3_same_trans hA1
      (h3m3_same_symm hA1 (⟨(hUY1B u).1 hyU, rfl⟩ : AtlasSame O1.OY O1.phiY (r1C u, y) (r1B (p1B u), yB))) hSameO
    have hInOB := (h3m3_same_symm hA1 hSameOB).1
    have hEqOB : atlasCoord O1.phiY (O1.Q 0 a b z) (r1B (p1B u)) = yB := (h3m3_same_symm hA1 hSameOB).2
    have hSameB : AtlasSame O1_B.OY O1_B.phiY (p1B u, yB) (O1_B.Q 0 a b z) := by
      rcases ((h3m3_near0 hR1B).self_of_nhds).1 a b z |>.1 with ⟨b0, hb0, hb0S⟩
      have hM1 : AtlasMapsTo O1_B.OY O1_B.phiY O1.OY O1.phiY h_from1B.Vsrc h_from1B.f (p1B u, yB) (O1.Q 0 a b z) :=
        ⟨(p1B u, yB), h3m3_same_refl hA1B hyBU, hFBs ▸ hyBU, hFBf ▸ hSameOB⟩
      have hM2 : AtlasMapsTo O1_B.OY O1_B.phiY O1.OY O1.phiY h_from1B.Vsrc h_from1B.f
          (b0, atlasCoord O1_B.phiY (O1_B.Q 0 a b z) b0) (O1.Q 0 a b z) :=
        ⟨(b0, atlasCoord O1_B.phiY (O1_B.Q 0 a b z) b0),
          h3m3_same_refl hA1B ((hA1B.2.1 b0 _).2 (hA1B.2.2.2.2.1 _ b0 hb0)),
          hFBs ▸ ((hA1B.2.1 b0 _).2 (hA1B.2.2.2.2.1 _ b0 hb0)), hFBf ▸ hb0S⟩
      rcases hFBc.2.2.2.2.2.2.2.1 _ _ hM1 with ⟨q1, hq1S, hq1V, hq1I⟩
      rcases hFBc.2.2.2.2.2.2.2.1 _ _ hM2 with ⟨q2, hq2S, hq2V, hq2I⟩
      exact h3m3_same_trans hA1B (h3m3_same_symm hA1B hq1I)
        (h3m3_same_trans hA1B (hFBc.2.2.2.2.2.2.1.1 q1 q2 hq1V hq2V (h3m3_same_trans hA1 (h3m3_same_symm hA1 hq1S) hq2S))
          (h3m3_same_trans hA1B hq2I (h3m3_same_symm hA1B (h3m3_in_coord hb0))))
    have hInB := (h3m3_same_symm hA1B hSameB).1
    have hEqB : atlasCoord O1_B.phiY (O1_B.Q 0 a b z) (p1B u) = yB := (h3m3_same_symm hA1B hSameB).2
    have hSky1At := (h3m3_sky0 hO1).choose_spec.2.2.2 0 (mem_of_mem_nhds (h3m3_sky0 hO1).choose_spec.1)
    have hSky1BAt := (h3m3_sky0 hO1B).choose_spec.2.2.2 0 (mem_of_mem_nhds (h3m3_sky0 hO1B).choose_spec.1)
    have hSympEq : f1ContactSymplect (O1.phiY (r1C u) (r1B (p1B u))) (O1.cY (r1C u) (r1B (p1B u))) (f1ContactToPhase y 1) =
        f1ContactToPhase yB ((O1.cY (r1C u) (r1B (p1B u)) y)⁻¹ * 1) := by
      unfold f1ContactSymplect; rw [h3m3_p2c_c2p y one_ne_zero]; rfl
    have htNz := mul_ne_zero (inv_ne_zero (h3m3_cY_ne_zero hO1 _ _ y ((hUY1B u).1 hyU))) one_ne_zero
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hyU, hc1C.2.2.1 a b z u hu⟩, hc2C.2.2.1 a b z u hu⟩,
      by rw [← hEqA]; exact hc1.2.2.1 a b z (p1A u) hInA⟩,
      by show yB ∈ c2.affHom.Vsrc (p1B u); rw [← hEqB]; exact hc2.2.2.1 a b z (p1B u) hInB⟩,
      ⟨hyU, let ⟨q, h1, h2⟩ := hW1Cn.2 _ ⟨a, b, z, rfl⟩; ⟨q, h3m3_same_trans hA1C (h3m3_same_symm hA1C (h3m3_in_coord hu)) h1, h2⟩⟩⟩,
      ⟨hyU, let ⟨q, h1, h2⟩ := hW2Cn.2 _ ⟨a, b, z, rfl⟩; ⟨q, h3m3_same_trans hA1C (h3m3_same_symm hA1C (h3m3_in_coord hu)) h1, h2⟩⟩⟩,
      ⟨hyU, let ⟨q, h1, h2⟩ := hW1An.2 _ ⟨a, b, z, rfl⟩; ⟨q, h3m3_same_trans hA1A hSameA h1, h2⟩⟩⟩,
      ⟨hyU, let ⟨q, h1, h2⟩ := hW2Bn.2 _ ⟨a, b, z, rfl⟩; ⟨q, h3m3_same_trans hA1B hSameB h1, h2⟩⟩⟩,
      ⟨hyU, let ⟨q, h1, h2⟩ := h1Arr.2.2.2.2.1.2 _ ⟨a, b, z, rfl⟩; ⟨q, h3m3_same_trans hA1 hSameO h1, h2⟩⟩⟩,
      ⟨hyU, let ⟨q, h1, h2⟩ := h2Arr.2.2.2.2.1.2 _ ⟨a, b, z, rfl⟩; ⟨q, h3m3_same_trans hA1 hSameO h1, h2⟩⟩⟩,
      ⟨hyU, by rw [← hEqO]; exact (hSky1At.2.1 a b z 1 one_ne_zero).2.1 _ _ hInO hInOB,
        by rw [hSympEq]; exact ⟨by rw [← hEqB]; exact (hSky1BAt.2.1 a b z _ htNz).1 _ hInB,
          by rw [← hEqOB]; exact (hSky1At.2.1 a b z _ htNz).2.1 _ _ hInOB hInO⟩⟩⟩
  let R1_E := Classical.choice (hChosen Lam (Fin mC) mC O1_C id U1_E hO1C hU1EO
    (fun a _ hy => hy.1.1.1.1.1.1.1.1.1.1.1) (h3m3_id_cover hSky1C hU1ECov))
  let O1_E := R1_E.object; have hO1E := R1_E.independent; have hR1CE := R1_E.finite
  have hA1E := h3m3_at hO1E
  have hR1OE := hAffGerm.1 (r2 := id) hO1 hO1C hO1E hR1C hR1CE
  have hR1AE := hAffGerm.1 (r2 := id) hO1A hO1C hO1E hR1AC hR1CE
  have hFull1E_O := h3m3_oy_full_comp hR1C hR1CE
    (h3m3_oy_full_of_from hO1 hO1C hFCs hFCf hFCc)
    (h3m3_oy_full_of_from hO1C hO1E (R1_E.fromSrc.trans R1_E.chart.symm) R1_E.fromMap R1_E.backward)
  have hFull2C_O := h3m3_oy_full_of_to hO2 hO2C hTCt hTCi hTCc
  rcases hh2a1.1 Lam O1 O1_E r1C hO1 hO1E hR1OE hFull1E_O with ⟨h_from1E, _, hFEb, hFEs, hFEf, hFEc, _, _, _, _, _⟩
  rcases hh2a1.1 Lam O1_A O1_E p1A hO1A hO1E hR1AE (h3m3_oy_full_mid hR1A hFull1E_O) with ⟨h_from1EA, _, hFEAb, hFEAs, hFEAf, hFEAc, _, _, _, _, _⟩
  rcases hh2a1.1 Lam O2_A O2_C p2A hO2A hO2C hR2AC (h3m3_oy_full_mid hR2A hFull2C_O) with ⟨_, h_to2CA, _, _, _, _, hTCAb, hTCAt, hTCAi, hTCAc, hTCAs⟩
  have hTCAcov : ∀ a b z j, AtlasInChart O2_A.OY (O2_A.Q x2 a b z) j → atlasCoord O2_A.phiY (O2_A.Q x2 a b z) j ∈ h_to2CA.Vsrc j := by
    have hA2A := h3m3_at hO2A; intro a b z j hj; rw [hTCAs j]
    rcases ((hNear2AC.self_of_nhds).1 a b z).1 with ⟨k, hk, hkS⟩
    have hS := h3m3_same_trans hA2A (h3m3_same_symm hA2A (h3m3_in_coord hj)) (h3m3_same_symm hA2A hkS)
    exact ⟨(hA2A.2.1 j _).2 (hA2A.2.2.2.2.1 _ j hj), k, hS.1, hS.2 ▸ (hA2C.2.1 k _).2 (hA2C.2.2.2.2.1 _ k hk)⟩
  -- Step 3: Restrict c1 along (O1_A, O2_A) -> (O1_E, O2_C) and re-anchor to Fin-indexed (Cs_fin, Ct_fin).
  have hStdA1 := hCoverAnc.2.2.2.2.2.1 hO1 (h3m3_sky0 hO1) oldS CsA hAncCsA A1 oldAS hSameAS
  have hStdA2 : h4RootSliceStandardAtV1 A2 := by
    have hG : ∀ (y : MPt) (hy : y = x2) (A : H1SlitProjectiveCalibrationAtlasV1 (α := δ₁) (fun _ => O2_A) (fun _ => y) atgt),
        h4RootSliceStandardAtV1 (hy ▸ A) → h4RootSliceStandardAtV1 A := by rintro _ rfl _ h; exact h
    exact hG _ hc10 A2 (hCoverAnc.2.2.2.2.2.1 hO2 hSky2 oldT CtA hAncCtA (hc10 ▸ A2) oldAT hSameAT)
  have hFlA1 : A1.flat 0 ((false, false), false) f1CalibratedConePt = O1_A.coneFrame 0 := by
    rw [hFlAS 0, hAncCsA.2.2.2.1 0, hR1A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact oldS.reference
  have hFlA2 : A2.flat (c1.affHom.base 0) ((false, false), false) f1CalibratedConePt = O2_A.coneFrame (c1.affHom.base 0) := by
    rw [hA2_props.2.1 _, hAncCtA.2.2.2.1 0, hc10, hR2A.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact oldT.reference
  rcases hRefRestr.2.1 A1 A2 hO1A hO2A hO1E hO2C hR1AE hR2AC
      (h3m3_sky0 hO1A) (hc10.symm ▸ hSky2A) (h3m3_sky0 hO1E) (hc10.symm ▸ hSky2C)
      (h3m3_near0 hR1AE) (hc10.symm ▸ hNear2AC)
      hFEAb hFEAs hFEAf hFEAc hTCAb hTCAt hTCAi hTCAc (hc10.symm ▸ hTCAcov)
      (fun a y hy => (R1_E.chart ▸ hy).1.1.1.1.1.1.1.1.2) hStdA1 hStdA2
      (fun a q hq => hAs1 (p1A a) q (((h3m3_near0 hR1AE).self_of_nhds).2.2.1 a hq))
      (fun b q hq => by rw [hc10] at hq ⊢; exact hAt2 (p2A b) q (((hNear2AC.self_of_nhds).2.2.1 b hq)))
      hFlA1 hFlA2 hc1 with
    ⟨c1_E0, γE, δE, fγE, fδE, Cs_E_raw, Ct_E_x, old1E, old2E, h1E0_x, h1E0_b, h1E0_s,
     h1E0_k, h1E0_T, h1E0_F, h1E0_G, hSame1E, hIdx1E, hFl1E, hIdx2E, hV2E, hStd2E, hFl2E,
     hSq2E, hBf2E, hGerm2E, hc1_E0⟩
  let _ : Fintype γE := fγE; let _ : Fintype δE := fδE
  have h1E0 : c1_E0.affHom.base 0 = x2 := h1E0_x.trans hc10
  let rtE : MPt → Fin nC → H3ModQ → Prop := fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom x2 b
  have hCastCtE : ∀ {y : MPt} (hy : y = x2)
      (A2' : H1SlitProjectiveCalibrationAtlasV1 (α := δ₁) (fun _ : MPt => O2_A) (fun _ => y) atgt)
      (C : H1SlitProjectiveCalibrationAtlasV1 (α := δE) (fun _ : MPt => O2_C) (fun _ => y)
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom y b))
      (h1x : c1_E0.affHom.base 0 = y),
      (∀ b, CtA.index (oldAT b) = r2A (A2'.index b)) →
      (∀ s, A2'.flat s = CtA.flat 0) →
      h4SameOriginalRootSliceV1 CtA (hy ▸ A2') oldAT →
      (∀ b, A2'.index (old2E b) = p2A (C.index b)) →
      (∀ s, C.flat s = A2'.flat y) →
      (∀ b, y ∈ A2'.X (old2E b) ∧ C.V b ⊆ A2'.V (old2E b)) →
      (∀ b s, C.standard b s = A2'.standard (old2E b) y) →
      (∀ b s q, (C.line b).frame.relativeSquare (s, q) = (A2'.line (old2E b)).frame.relativeSquare (y, q)) →
      (∀ b s, (C.line b).frame.baseFrame s = (A2'.line (old2E b)).frame.baseFrame y) →
      (∀ b s (hs : s ∈ C.X b) p (hp : p ∈ h1SymbolCone (C.V b)),
        ∃ (hs₀ : y ∈ A2'.X (old2E b)) (hp₀ : p ∈ h1SymbolCone (A2'.V (old2E b)))
          (e : H1RootGermV1 O2_C y (C.index b) p ≃ H1RootGermV1 O2_A y (A2'.index (old2E b)) p),
          (∀ v, h1GermAngularReadV1 (C.line b) s hs p hp v =
            h1GermAngularReadV1 (A2'.line (old2E b)) y hs₀ p hp₀ (e v)) ∧
          (∀ v : H1RootGermRepV1 O2_C y (C.index b) p,
            ∃ L : OpModDomLiftsInto O2_A y (A2'.index (old2E b)) v.U v.W,
              e (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, L, v.at_point, v.rep⟩) ∧
          ∀ v : H1RootGermRepV1 O2_A y (A2'.index (old2E b)) p,
            let U := v.U ∩ O2_C.UOp (C.index b)
            let W := v.W ∩ O2_C.modDom y (C.index b)
            ∃ (L : OpModDomLiftsInto O2_C y (C.index b) U W) (hW : p ∈ W)
              (hv : opModIsAnalytic 0 W v.rep.val),
              e.symm (Quot.mk _ v) = Quot.mk _ ⟨U, W, L, hW, ⟨v.rep.val, hv⟩⟩) →
      IsRootedOpPhysicalComparisonV1 O1_E O2_C rho E phi psi c1_E0 Cs_E_raw (h1x.symm ▸ C) →
      ∃ Ct_x2 : H1SlitProjectiveCalibrationAtlasV1 (α := δE) (fun _ : MPt => O2_C) (fun _ => x2) rtE,
      (∀ b, CtA.index ((oldAT ∘ old2E) b) = r2C (Ct_x2.index b)) ∧
      (∀ s, Ct_x2.flat s = CtA.flat 0) ∧ h4SameOriginalRootSliceV1 CtA Ct_x2 (oldAT ∘ old2E) ∧
      IsRootedOpPhysicalComparisonV1 O1_E O2_C rho E phi psi c1_E0 Cs_E_raw ((h1x.trans hy).symm ▸ Ct_x2) := by
    rintro _ rfl A2' C h1x hI1 hF1 hS1 hI2 hF2 hV2 hSt2 hSq2 hBf2 hG2 hRoot
    refine ⟨C, fun b => (hI1 (old2E b)).trans (congrArg r2A (hI2 b)),
      fun s => (hF2 s).trans (hF1 _),
      ⟨fun b => ⟨(hS1.1 (old2E b)).1, (hV2 b).2.trans (hS1.1 (old2E b)).2⟩,
       fun b s => (hSt2 b s).trans (hS1.2.1 (old2E b) x2),
       fun b s q => (hSq2 b s q).trans (hS1.2.2.1 (old2E b) x2 q),
       fun b s => (hBf2 b s).trans (hS1.2.2.2.1 (old2E b) x2),
       fun b s hs p hp => by
         rcases hG2 b s hs p hp with ⟨hs1, hp1, e1, hR1, hF1e, hB1e⟩
         rcases hS1.2.2.2.2 (old2E b) x2 hs1 p hp1 with ⟨hs0, hp0, e2, hR2, hF2e, hB2e⟩
         refine ⟨hs0, hp0, e1.trans e2, fun v => (hR1 v).trans (hR2 (e1 v)),
           fun v => by
             rcases hF1e v with ⟨L1, hE1⟩; rcases hF2e ⟨v.U, v.W, L1, v.at_point, v.rep⟩ with ⟨L2, hE2⟩
             exact ⟨L2, by simp [Equiv.trans_apply, hE1, hE2]⟩,
           fun v => by
             rcases hB2e v with ⟨L2, hW2, hv2, hE2⟩
             rcases hB1e ⟨v.U ∩ O2_A.UOp (A2'.index (old2E b)), v.W ∩ O2_A.modDom x2 (A2'.index (old2E b)),
               L2, hW2, ⟨v.rep.val, hv2⟩⟩ with ⟨L1, hW1, hv1, hE1⟩
             have hUeq : (v.U ∩ O2_A.UOp (A2'.index (old2E b))) ∩ O2_C.UOp (C.index b) = v.U ∩ O2_C.UOp (C.index b) := by
               rw [hI2 b]; ext q; exact ⟨fun ⟨⟨hq1, _⟩, hq2⟩ => ⟨hq1, hq2⟩, fun ⟨hq1, hq2⟩ => ⟨⟨hq1, (hR2AC.1 _).2.2 hq2⟩, hq2⟩⟩
             have hWeq : (v.W ∩ O2_A.modDom x2 (A2'.index (old2E b))) ∩ O2_C.modDom x2 (C.index b) = v.W ∩ O2_C.modDom x2 (C.index b) := by
               rw [hI2 b]; ext q; exact ⟨fun ⟨⟨hq1, _⟩, hq2⟩ => ⟨hq1, hq2⟩, fun ⟨hq1, hq2⟩ => ⟨⟨hq1, (hNear2AC.self_of_nhds.2.2.1 _) hq2⟩, hq2⟩⟩
             have hRepEq : ∀ {U1 U2 : Set F1PhasePt} {W1 W2 : Set ((ℂ × ℂ) × ℂ)} (hU : U1 = U2) (hW : W1 = W2)
                 (L : OpModDomLiftsInto O2_C x2 (C.index b) U1 W1) (hWp : p ∈ W1) (hv' : opModIsAnalytic 0 W1 v.rep.val),
                 (⟨U1, W1, L, hWp, ⟨v.rep.val, hv'⟩⟩ : H1RootGermRepV1 O2_C x2 (C.index b) p) =
                   ⟨U2, W2, hU ▸ hW ▸ L, hW ▸ hWp, ⟨v.rep.val, hW ▸ hv'⟩⟩ := by rintro _ _ _ _ rfl rfl _ _ _; rfl
             exact ⟨hUeq ▸ hWeq ▸ L1, hWeq ▸ hW1, hWeq ▸ hv1, by
               simp only [Equiv.symm_trans_apply, hE2, hE1]; exact congrArg (Quot.mk _) (hRepEq hUeq hWeq L1 hW1 hv1)⟩⟩⟩,
      by
        have hCastR : ∀ {r1 r2 : MPt → Fin nC → H3ModQ → Prop} (hr : r1 = r2)
            (C0 : H1SlitProjectiveCalibrationAtlasV1 (α := δE) (fun _ => O2_C) (fun _ => c1_E0.affHom.base 0) r1),
            IsRootedOpPhysicalComparisonV1 O1_E O2_C rho E phi psi c1_E0 Cs_E_raw C0 →
            IsRootedOpPhysicalComparisonV1 O1_E O2_C rho E phi psi c1_E0 Cs_E_raw (hr ▸ C0) := by
          rintro _ _ rfl _ h; exact h
        have hrE : (fun (_ : MPt) (b : Fin nC) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom (c1_E0.affHom.base 0) b) = rtE := by
          dsimp only [rtE]; rw [h1x]
        have hEqAt : ∀ {y1 : MPt} (hy1 : y1 = x2)
            (hr : (fun (_ : MPt) (b : Fin nC) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom y1 b) = rtE),
            hr ▸ (hy1.symm ▸ C) = @Eq.rec MPt x2
              (fun z _ => H1SlitProjectiveCalibrationAtlasV1 (α := δE) (fun _ => O2_C) (fun _ => z) rtE) C y1 hy1.symm := by
          rintro _ rfl _; rfl
        exact hEqAt h1x hrE ▸ hCastR hrE (h1x.symm ▸ C) hRoot⟩
  rcases hCastCtE hc10 A2 Ct_E_x h1E0_x hA2_props.1 hA2_props.2.1 hSameAT hIdx2E hFl2E
      hV2E hStd2E hSq2E hBf2E hGerm2E hc1_E0 with ⟨Ct_E_raw, hIdx2E_A, hFl2E_A, hSame2E_A, hc1_E0_x2⟩
  rcases hh3m2.2 Lam O1 O2 O1_E O2_C r1C r2C r1A r2A rho E phi psi x2 c1_E0
      oldS oldT CsA CtA Cs_E_raw Ct_E_raw (oldAS ∘ old1E) (oldAT ∘ old2E) h1E0
      hO1 hO2 hO1E hO2C hR1OE hR2C hSky2 hSky2C hNear2C hAncCsA hAncCtA
      (fun a => (hIdxAS (old1E a)).trans (congrArg r1A (hIdx1E a))) hIdx2E_A
      (fun s => (hFl1E s).trans (hFlAS 0)) hFl2E_A (fun _ _ h => h) (fun _ _ h => h)
      (hCoverAnc.2.2.2.2.2.2.1 hR1AE (h3m3_near0 hR1AE) hIdx1E hSameAS hSame1E)
      hSame2E_A hc1_E0_x2 with
    ⟨kSC, kTC, Cs_fin, Ct_fin, hAncS_fin, hAncT_fin, hStdS_fin, hStdT_fin, hc1_E0_fin⟩
  -- Step 4: Restrict c1_C.affHom and c2_C.affHom along (O1_C, O2_C) -> (O1_E, O2_C) via Clause 7,
  -- build rooted comparisons c1_E1, c2_E0 on (Cs_fin, Ct_fin), and transfer hEqC.
  have hInvSkyOfRoot : ∀ (c : OpPhysicalComparison (Fin mC) (Fin nC)) (hc0 : c.affHom.base 0 = x2)
      {r1' : MPt → Fin mC → H3ModQ → Prop} {r2' : MPt → Fin nC → H3ModQ → Prop}
      (Cs' : H1SlitProjectiveCalibrationAtlasV1 (α := γC) (fun _ => O1_C) (fun _ => (0 : MPt)) r1')
      (Ct' : H1SlitProjectiveCalibrationAtlasV1 (α := δC) (fun _ => O2_C) (fun _ => c.affHom.base 0) r2'),
      IsRootedOpPhysicalComparisonV1 O1_C O2_C rho E phi psi c Cs' Ct' →
      ∀ a b z, ∃ a' b' z', AtlasMapsTo O2_C.OY O2_C.phiY O1_C.OY O1_C.phiY c.affHom.Vtgt c.affHom.fInv
        (O2_C.Q (c.affHom.base 0) a b z) (O1_C.Q 0 a' b' z') := by
    intro c hc0 _ _ Cs' Ct' hc a b z
    rcases hc.2.2.2.2.2.2.2.2.2.2 with ⟨cover, hCov, _⟩
    rcases hCov a b z with ⟨R, _, w, hP1, hWin⟩
    rcases hc.1.2.2.2.2.2.2.2.2.1 _ _ (R.P.spec.2.2.2.2.2.2.2.1 ![w.1, w.2] (R.in_parent hWin)).2.2 with
      ⟨q0, hq0S, hq0V, hq0I⟩
    have hP1S := (hSky2C.choose_spec.2.2.2 x2 (mem_of_mem_nhds hSky2C.choose_spec.1)).1.1
      a b z (O2_C.modPatch R.P.j).1 (O2_C.modPatch R.P.j).2 w hP1
    exact ⟨(O1_C.modPatch R.P.i).1, (O1_C.modPatch R.P.i).2, (R.P.angle ![w.1, w.2] 0, R.P.angle ![w.1, w.2] 1),
      q0, h3m3_same_trans hA2C (hc0.symm ▸ hP1S) hq0S, hq0V, hq0I⟩
  have hIdC2 := h3m3_id_aff_comp hO2C
  have hIdC2cov : ∀ a b z j, AtlasInChart O2_C.OY (O2_C.Q x2 a b z) j →
      atlasCoord O2_C.phiY (O2_C.Q x2 a b z) j ∈ (idCalibratedAffineHom (opToCalibratedAffine O2_C)).Vsrc j :=
    fun _ _ _ j hj => (hA2C.2.1 j _).2 (hA2C.2.2.2.2.1 _ j hj)
  rcases hAffGerm.2.2.2.2.2.2 hO1C hO2C hO1E hO2C hR1CE (h3m3_id_ref hO2C)
      (h1C0.symm ▸ hSky2C) (h3m3_sky0 hO1E) (h1C0.symm ▸ hSky2C) (h3m3_near0 hR1CE)
      (h1C0.symm ▸ h3m3_id_near hO2C hSky2C) R1_E.fromBase (R1_E.fromSrc.trans R1_E.chart.symm)
      R1_E.fromMap R1_E.backward rfl rfl rfl hIdC2 (h1C0.symm ▸ hIdC2cov)
      hc1C.1 hc1C.2.2.1 (fun a b z j hj => (hc1C.2.2.2.1 a b z j hj).1)
      (hInvSkyOfRoot c1_C h1C0 Cs_C _ hc1C) with
    ⟨h1_E1, h1E1_b, h1E1_Vs, h1E1_Vt, _, h1E1_FI, h1E1_Mp, h1E1_U, h1E1_Arr, h1E1_CovS, h1E1_CovT, h1E1_Germ⟩
  rcases hAffGerm.2.2.2.2.2.2 hO1C hO2C hO1E hO2C hR1CE (h3m3_id_ref hO2C)
      (h2C0.symm ▸ hSky2C) (h3m3_sky0 hO1E) (h2C0.symm ▸ hSky2C) (h3m3_near0 hR1CE)
      (h2C0.symm ▸ h3m3_id_near hO2C hSky2C) R1_E.fromBase (R1_E.fromSrc.trans R1_E.chart.symm)
      R1_E.fromMap R1_E.backward rfl rfl rfl hIdC2 (h2C0.symm ▸ hIdC2cov)
      hc2C.1 hc2C.2.2.1 (fun a b z j hj => (hc2C.2.2.2.1 a b z j hj).1)
      (hInvSkyOfRoot c2_C h2C0 Cs_C _ hc2C) with
    ⟨h2_E0, h2E0_b, h2E0_Vs, h2E0_Vt, _, h2E0_FI, h2E0_Mp, h2E0_U, h2E0_Arr, h2E0_CovS, h2E0_CovT, h2E0_Germ⟩
  have h1E1_0 : h1_E1.base 0 = x2 := (congrFun h1E1_b 0).trans h1C0
  have h2E0_0 : h2_E0.base 0 = x2 := (congrFun h2E0_b 0).trans h2C0
  let c1_E1 : OpPhysicalComparison (Fin mC) (Fin nC) := { c1_C with affHom := h1_E1 }
  let c2_E0 : OpPhysicalComparison (Fin mC) (Fin nC) := { c2_C with affHom := h2_E0 }
  have h1E0_G_O : CalibratedAffineComparisonGermEq (opToCalibratedAffine O1_E) (opToCalibratedAffine O2_C)
      c1_E0.affHom (h4CompAffHom C2 (h4CompAffHom C1 h_from1E h1_O) h_to2C) :=
    hh3m3b.1 hO1 hO2 hO1A hO2A hO1E hO2C hR1A hR2A hR1AE hR2AC hR1OE hR2C
      hSky2 hSky2A hSky2C hNear2A hNear2AC hNear2C
      hFAb hFAs hFAf hFAc hTAb hTAt hTAi hTAc hTAcov
      hFEAb hFEAs hFEAf hFEAc hTCAb hTCAt hTCAi hTCAc hTCAcov
      hFEb hFEs hFEf hFEc hTCb hTCt hTCi hTCc hTCcov
      h1Arr hc1.1 (h1E0_s ▸ hc1_E0_fin.1) hc1.2.2.1
      (fun a b z j hj => by rw [← hc10] at hj ⊢; exact (hc1.2.2.2.1 a b z j hj).1)
      hc1_E0_fin.2.2.1 (fun a b z j hj => by change AtlasInChart O2_C.OY (O2_C.Q x2 a b z) j at hj; change atlasCoord O2_C.phiY (O2_C.Q x2 a b z) j ∈ _; rw [← h1E0] at hj ⊢; exact (hc1_E0_fin.2.2.2.1 a b z j hj).1) hG1.1 h1E0_G.1
  have h1E1_G_O : CalibratedAffineComparisonGermEq (opToCalibratedAffine O1_E) (opToCalibratedAffine O2_C)
      h1_E1 (h4CompAffHom C2 (h4CompAffHom C1 h_from1E h1_O) h_to2C) :=
    hh3m3b.1 hO1 hO2 hO1C hO2C hO1E hO2C hR1C hR2C hR1CE (h3m3_id_ref hO2C) hR1OE hR2C
      hSky2 hSky2C hSky2C hNear2C (h3m3_id_near hO2C hSky2C) hNear2C
      hFCb hFCs hFCf hFCc hTCb hTCt hTCi hTCc hTCcov
      R1_E.fromBase (R1_E.fromSrc.trans R1_E.chart.symm) R1_E.fromMap R1_E.backward
      rfl rfl rfl hIdC2 hIdC2cov hFEb hFEs hFEf hFEc hTCb hTCt hTCi hTCc hTCcov
      (h1Cs ▸ h1Arr) hc1C.1 h1E1_Arr hc1C.2.2.1
      (fun a b z j hj => by rw [← h1C0] at hj ⊢; exact (hc1C.2.2.2.1 a b z j hj).1)
      h1E1_CovS (h1C0 ▸ h1E1_CovT) h1CG.1 h1E1_Germ
  have h2E0_G_O : CalibratedAffineComparisonGermEq (opToCalibratedAffine O1_E) (opToCalibratedAffine O2_C)
      h2_E0 (h4CompAffHom C2 (h4CompAffHom C1 h_from1E h2_O) h_to2C) :=
    hh3m3b.1 hO1 hO2 hO1C hO2C hO1E hO2C hR1C hR2C hR1CE (h3m3_id_ref hO2C) hR1OE hR2C
      (hEq0.1.1.self_of_nhds ▸ hSky2) (hEq0.1.1.self_of_nhds ▸ hSky2C) (hEq0.1.1.self_of_nhds ▸ hSky2C)
      (hEq0.1.1.self_of_nhds ▸ hNear2C) (hEq0.1.1.self_of_nhds ▸ h3m3_id_near hO2C hSky2C) (hEq0.1.1.self_of_nhds ▸ hNear2C)
      hFCb hFCs hFCf hFCc hTCb hTCt hTCi hTCc (hEq0.1.1.self_of_nhds ▸ hTCcov)
      R1_E.fromBase (R1_E.fromSrc.trans R1_E.chart.symm) R1_E.fromMap R1_E.backward
      rfl rfl rfl hIdC2 (hEq0.1.1.self_of_nhds ▸ hIdC2cov) hFEb hFEs hFEf hFEc hTCb hTCt hTCi hTCc (hEq0.1.1.self_of_nhds ▸ hTCcov)
      (h2Cs ▸ h2Arr) hc2C.1 h2E0_Arr hc2C.2.2.1
      (fun a b z j hj => by rw [← h2C0.trans hEq0.1.1.self_of_nhds] at hj ⊢; exact (hc2C.2.2.2.1 a b z j hj).1)
      h2E0_CovS ((h2C0.trans hEq0.1.1.self_of_nhds) ▸ h2E0_CovT) h2CG.1 h2E0_Germ
  have hTri1 := h3m3_triple_same_and_unit hO1 hO2 hFEc hTCc h1Arr
  have hTri2 := h3m3_triple_same_and_unit hO1 hO2 hFEc hTCc h2Arr
  have hGerm01 : CalibratedAffineComparisonGermEq (opToCalibratedAffine O1_E) (opToCalibratedAffine O2_C)
      c1_E0.affHom h1_E1 :=
    hAffGerm.2.1.2.2 (h3m3_cal hO1E) (h3m3_cal hO2C) hTri1.1
      (fun i y j h1 h2 => (h1E1_Arr.2.2.2.2.2.2.2.2.2.2.2.1 i y j h1 h2).1) h1E0_G_O
      (hAffGerm.2.1.2.1 (h3m3_cal hO1E) hTri1.2 h1E1_G_O)
  have hSpin12 : c1.spin = c2.spin := hEq0.2
  have hGerm12E : CalibratedAffineComparisonGermEq (opToCalibratedAffine O1_E) (opToCalibratedAffine O2_C)
      h1_E1 h2_E0 :=
    hAffGerm.2.1.2.2 (h3m3_cal hO1E) (h3m3_cal hO2C) hTri1.1
      (fun i y j h1 h2 => (h2E0_Arr.2.2.2.2.2.2.2.2.2.2.2.1 i y j h1 h2).1) h1E1_G_O
      (hAffGerm.2.1.2.2 (h3m3_cal hO1E) (h3m3_cal hO2C) hTri2.1
        (fun i y j h1 h2 => (h2E0_Arr.2.2.2.2.2.2.2.2.2.2.2.1 i y j h1 h2).1)
        (hh3m3b.2.1 hO1 hO2 hO1E hO2C hR1OE hR2C hFEb hFEs hFEf hFEc hTCb hTCt hTCi hTCc hTCcov
          h1Arr (hSpin12 ▸ h2Arr) hEq0.1)
        (hAffGerm.2.1.2.1 (h3m3_cal hO1E) hTri2.2 h2E0_G_O))
  have hInvE1 : ∀ a b z, ∃ a' b' z', AtlasMapsTo O2_C.OY O2_C.phiY O1_E.OY O1_E.phiY h1_E1.Vtgt h1_E1.fInv
      (O2_C.Q x2 a b z) (O1_E.Q 0 a' b' z') := by
    intro a b z
    rcases h1E1_Arr.2.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨_, _, _⟩
    -- Use hInvSkyOfRoot on c1_C + h1E1_FI!
    rcases hInvSkyOfRoot c1_C h1C0 Cs_C _ hc1C a b z with ⟨a', b', z', q0, hq0S, hq0V, hq0I⟩
    have hb := h3m3_sky_self_in hSky2C a b z; let j := (O2_C.Q x2 a b z).1
    have h1C0x : c1_C.affHom.base 0 = x2 := h1C0
    have hwV : atlasCoord O2_C.phiY (O2_C.Q x2 a b z) j ∈ h1_E1.Vtgt j := h1C0x ▸ h1E1_CovT a b z j (h1C0x.symm ▸ hb)
    have hSameC := h3m3_same_trans hA1C (h3m3_same_symm hA1C (h1E1_FI j _ hwV))
      (h3m3_same_trans hA1C (hc1C.1.2.2.2.2.2.2.2.1.1 (j, _) q0 (h1E1_Vt j hwV).2 hq0V
        (h3m3_same_trans hA2C (h3m3_same_symm hA2C (h3m3_in_coord hb)) (h1C0x ▸ hq0S))) hq0I)
    rcases ((h3m3_near0 hR1CE).self_of_nhds).1 a' b' z' |>.1 with ⟨i', hi', hi'S⟩
    have hS1 := h3m3_same_trans hA1C hSameC (h3m3_same_symm hA1C hi'S)
    have hInE : AtlasInChart O1_E.OY (h1_E1.fInv (j, atlasCoord O2_C.phiY (O2_C.Q x2 a b z) j)) i' := by
      have hFull := h3m3_oy_full_of_from hO1C hO1E (R1_E.fromSrc.trans R1_E.chart.symm) R1_E.fromMap R1_E.backward
      have hpU : (h1_E1.fInv (j, atlasCoord O2_C.phiY (O2_C.Q x2 a b z) j)).2 ∈
          O1_E.UY (h1_E1.fInv (j, atlasCoord O2_C.phiY (O2_C.Q x2 a b z) j)).1 := by
        rcases h1E1_Arr.2.2.2.2.2.2.2.1.2 (j, atlasCoord O2_C.phiY (O2_C.Q x2 a b z) j) hwV with ⟨k, hk, _⟩
        exact (hA1E.2.1 _ k).2 hk.self_of_nhds
      exact hFull _ i' ⟨⟨hS1.1, hpU⟩, by change O1_C.phiY _ _ _ ∈ O1_E.UY i'; rw [hS1.2]; exact (hA1E.2.1 i' _).2 (hA1E.2.2.2.2.1 _ i' hi')⟩
    have hSE : AtlasSame O1_E.OY O1_E.phiY (h1_E1.fInv (j, atlasCoord O2_C.phiY (O2_C.Q x2 a b z) j)) (O1_E.Q 0 a' b' z') :=
      h3m3_same_trans hA1E
        (⟨hInE, (hR1CE.2.2.2.2.2.2.1 _ i' _ (show (h1_E1.fInv (j, atlasCoord O2_C.phiY (O2_C.Q x2 a b z) j)).2 ∈ O1_E.OY _ i' from hInE)).1.trans hS1.2⟩ :
          AtlasSame O1_E.OY O1_E.phiY (h1_E1.fInv (j, atlasCoord O2_C.phiY (O2_C.Q x2 a b z) j))
            (i', atlasCoord O1_E.phiY (O1_E.Q 0 a' b' z') i'))
        (h3m3_same_symm hA1E (h3m3_in_coord hi'))
    exact ⟨a', b', z', (j, atlasCoord O2_C.phiY (O2_C.Q x2 a b z) j), h3m3_in_coord hb, hwV, hSE⟩
  have hIso01 : OpPhysicalHomEquivV2 O1_E O2_C c1_E0 c1_E1 :=
    hh3m3a.2.2.2 Cs_fin (h1E0.symm ▸ Ct_fin) hO1E hO2C (h1E0.symm ▸ hSky2C) (h1E1_0.trans h1E0.symm)
      (h1Cs.trans h1E0_s.symm) (by funext a b; exact (h1Ck a b).trans (h1E0_k a b).symm)
      (by funext a1 a2 b1 b2; exact (h1CT a1 a2 b1 b2).trans (h1E0_T a1 a2 b1 b2).symm)
      (by funext a b; exact (h1CF a b).trans (h1E0_F a b).symm)
      hc1_E0_fin h1E1_Arr h1E1_CovS
      (fun a b z j hj => by rw [h1E0] at hj ⊢; dsimp only [x2] at hj ⊢; rw [← h1C0] at hj ⊢; exact h1E1_CovT a b z j hj)
      (h1E0.symm ▸ hInvE1) hGerm01
  -- Step 5: Transfer OpPhysicalHomEquivV2 across O1_C -> O1_E and build rooted comparisons via hh3m3c.
  have hIso12_E : OpPhysicalHomEquivV2 O1_E O2_C c1_E1 c2_E0 :=
    hh3m3b.2.2 hO1C hO1E hO2C hR1CE (h1C0.symm ▸ hSky2C) hc1C.1 hc2C.1 h1E1_Arr h2E0_Arr
      h1E1_b h1E1_Vs h1E1_Vt h1E1_FI h1E1_Mp h1E1_U
      h2E0_b h2E0_Vs h2E0_Vt h2E0_FI h2E0_Mp h2E0_U hGerm12E hEqC
  have hFlS_fin : Cs_fin.flat 0 ((false, false), false) f1CalibratedConePt = O1_E.coneFrame 0 := by
    rcases hAncS_fin with ⟨_, CsF, _, hAncF, _, hFlF, _⟩
    rw [hFlF 0, hAncF.2.2.2.1 0, hR1OE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact oldS.reference
  have hFlT_fin : Ct_fin.flat x2 ((false, false), false) f1CalibratedConePt = O2_C.coneFrame x2 := by
    rcases hAncT_fin with ⟨_, CtF, _, hAncF, _, hFlF, _⟩
    rw [hFlF x2, hAncF.2.2.2.1 0, hR2C.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact oldT.reference
  have hc1_E1 : IsRootedOpPhysicalComparisonV1 O1_E O2_C rho E phi psi c1_E1 Cs_fin (h1E1_0.symm ▸ Ct_fin) :=
    hh3m3c Cs_C Ct_C Cs_fin Ct_fin h1C0 h1E1_0 h1E0 hO1C hO1E hO2C hR1CE hSky2C hStdS_fin hStdT_fin
      hFlS_fin hFlT_fin hc1C h1E1_Arr h1E1_b
      (fun a y hy => (R1_E.chart ▸ hy).1.1.1.1.1.1.1.1.1.1.2)
      h1E1_Vs h1E1_Vt h1E1_FI h1E1_Mp h1E1_U h1E1_CovS (by simpa [h1E1_b] using h1E1_CovT)
      hc1_E0_fin hIso01
  have hc2_E0 : IsRootedOpPhysicalComparisonV1 O1_E O2_C rho E phi psi c2_E0 Cs_fin (h2E0_0.symm ▸ Ct_fin) :=
    hh3m3c Cs_C Ct_C Cs_fin Ct_fin h2C0 h2E0_0 h1E1_0 hO1C hO1E hO2C hR1CE hSky2C hStdS_fin hStdT_fin
      hFlS_fin hFlT_fin hc2C h2E0_Arr h2E0_b
      (fun a y hy => (R1_E.chart ▸ hy).1.1.1.1.1.1.1.1.1.2)
      h2E0_Vs h2E0_Vt h2E0_FI h2E0_Mp h2E0_U h2E0_CovS (by simpa [h2E0_b] using h2E0_CovT)
      hc1_E1 hIso12_E
  -- Step 6: Pure (Vsrc, Vtgt) restriction of c1_E1 and c2_E0 for exact opCompDtgt inclusion and
  -- j6eChartChangeDomainGuard without shrinking O2_C.
  have hA2A := h3m3_at hO2A
  let V2_1 : Fin nC → Set P9Pt := fun b =>
    h1_E1.Vtgt b ∩ c1.affHom.Vtgt (p2A b) ∩ h_to2A.Vsrc (r2C b) ∩ h_to2C.Vsrc (r2C b)
  have hV2_1_o : ∀ b, IsOpen (V2_1 b) ∧ V2_1 b ⊆ h1_E1.Vtgt b := fun b =>
    ⟨(((h1E1_Arr.2.2.2.2.2.1.1 b).1.inter (hc1.1.2.2.2.2.2.1.1 (p2A b)).1).inter
      (hTAc.2.2.2.1.1 (r2C b)).1).inter (hTCc.2.2.2.1.1 (r2C b)).1,
      fun _ h => h.1.1.1⟩
  have hV2_1_cov : ∀ a b z j, AtlasInChart O2_C.OY (O2_C.Q (h1_E1.base 0) a b z) j →
      atlasCoord O2_C.phiY (O2_C.Q (h1_E1.base 0) a b z) j ∈ V2_1 j := fun a b z j hj => by
    rw [h1E1_0] at hj ⊢
    have hSameA := (((hNear2AC.self_of_nhds).1 a b z).2 j hj).1
    have hInA := (h3m3_same_symm hA2A hSameA).1
    have hEqA : atlasCoord O2_A.phiY (O2_A.Q x2 a b z) (p2A j) = atlasCoord O2_C.phiY (O2_C.Q x2 a b z) j :=
      (h3m3_same_symm hA2A hSameA).2
    have hSameO := (((hNear2C.self_of_nhds).1 a b z).2 j hj).1
    have hInO := (h3m3_same_symm hA2 hSameO).1
    have hEqO : atlasCoord O2.phiY (O2.Q x2 a b z) (r2C j) = atlasCoord O2_C.phiY (O2_C.Q x2 a b z) j :=
      (h3m3_same_symm hA2 hSameO).2
    exact ⟨⟨⟨by dsimp only [x2] at hj ⊢; rw [← h1C0] at hj ⊢; exact h1E1_CovT a b z j hj,
      by rw [← hEqA]; dsimp only [x2] at hInA ⊢; rw [← hc10] at hInA ⊢; exact (hc1.2.2.2.1 a b z (p2A j) hInA).1⟩,
      by rw [← hEqO]; exact hTAcov a b z (r2C j) hInO⟩, by rw [← hEqO]; exact hTCcov a b z (r2C j) hInO⟩
  have h1E1_0' : h1_E1.base 0 = h1_O.base 0 := h1E1_0
  rcases hh3m1.1.1 (c := c1_E1) Cs_fin (h1E1_0.symm ▸ Ct_fin) h1_E1.Vsrc V2_1 hO1E hO2C (h1E1_0'.symm ▸ hSky2C)
      hc1_E1 (fun a => ⟨(h1E1_Arr.2.2.2.2.1.1 a).1, Subset.rfl⟩) hV2_1_o h1E1_CovS hV2_1_cov with
    ⟨h1_F, h1Fb, h1Ff, h1Ffi, h1Fu, h1Fs, h1FVs, h1FVt, h1FGerm, hc1_F_raw⟩
  have h1F0 : h1_F.base 0 = x2 := (congrFun h1Fb 0).trans h1E1_0
  let c1_F : OpPhysicalComparison (Fin mC) (Fin nC) := { c1_E1 with affHom := h1_F }
  have hc1_F : IsRootedOpPhysicalComparisonV1 O1_E O2_C rho E phi psi c1_F Cs_fin (h1F0.symm ▸ Ct_fin) := by
    have hCast : ∀ {z y2 : MPt} (e1 : z = y2) (e2 : y2 = x2) (e3 : z = x2)
        (P : ∀ {r}, H1SlitProjectiveCalibrationAtlasV1 (α := Fin _) (fun _ => O2_C) (fun _ => z) r → Prop),
        P (@Eq.rec MPt y2 (fun w _ => H1SlitProjectiveCalibrationAtlasV1 (α := Fin _) (fun _ => O2_C) (fun _ => w)
          (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom y2 b)) (e2.symm ▸ Ct_fin) z e1.symm) →
        P (e3.symm ▸ Ct_fin) := by
      rintro _ _ rfl rfl _ _ h; exact h
    exact hCast (congrFun h1Fb 0) h1E1_0 h1F0
      (fun C => IsRootedOpPhysicalComparisonV1 O1_E O2_C rho E phi psi c1_F Cs_fin C) hc1_F_raw
  have hDtgt1 : ∀ a b, opCompDtgt O1_E O2_C h1_F a b ⊆ opCompDtgt O1_A O2_A c1.affHom (p1A a) (p2A b) := by
    intro a b q hq
    set w := f1PhaseToContact q
    have hwV := h1FVt b hq.2.1
    have hInE : AtlasInChart O1_E.OY (h1_E1.fInv (b, w)) a := h1Ffi ▸ hq.2.2.1
    set y := atlasCoord O1_E.phiY (h1_E1.fInv (b, w)) a
    have hyE : y ∈ U1_E a := R1_E.chart ▸ (hA1E.2.1 a _).2 (hA1E.2.2.2.2.1 _ a hInE)
    rcases hyE.1.1.2.2 with ⟨⟨i0, y0⟩, hS0, hy0V⟩
    have hSameC : AtlasSame O1_C.OY O1_C.phiY (c1_C.affHom.fInv (b, w)) (a, y) :=
      h3m3_same_trans hA1C (h1E1_FI b w hwV.1.1.1)
        ⟨(hR1CE.2.1 _ a).1 hInE, (hR1CE.2.2.2.2.2.2.1 _ a _ hInE).1.symm⟩
    have hEvC := hh3m3a.2.1 hO1 hO2 hO1C hO2C hR1C hR2C hFCs hFCf hFCc hTCt hTCi hTCc
      (h1Cs ▸ h1Arr) hc1C.1 hW1Cm (fun i1 i2 j y1 y2 h1 h2 h3 h4 h5 h6 => (hW1Cu i1 i2 j y1 y2 h1 h2 h3 h4 h5 h6).1)
      hyE.1.1.1.1.1.1.1.1.1.1.2 (h1E1_Vt b hwV.1.1.1).2 hwV.2 hyE.1.1.1.1.1.1.2.2 hy0V hS0
    have hS2O : AtlasSame O2.OY O2.phiY (h1_O.f (i0, y0)) (r2C b, w) := hEvC.1.mp hSameC
    have hUC := hEvC.2 hS2O
    have hEvA := hh3m3a.2.1 hO1 hO2 hO1A hO2A hR1A hR2A hFAs hFAf hFAc hTAt hTAi hTAc
      h1Arr hc1.1 hW1Am (fun i1 i2 j y1 y2 h1 h2 h3 h4 h5 h6 => (hW1Au i1 i2 j y1 y2 h1 h2 h3 h4 h5 h6).1)
      hyE.1.1.1.1.1.1.1.1.2 hwV.1.1.2 hwV.1.2 hyE.1.1.1.1.2.2 hy0V hS0
    have hSameA := hEvA.1.mpr hS2O
    have hUA := hEvA.2 hS2O
    have hCoordA : atlasCoord O1_A.phiY (c1.affHom.fInv (p2A b, w)) (p1A a) = y := hSameA.2
    have hPhEq : opCompPhaseMap O1_A c1.affHom (p1A a) (p2A b) q = opCompPhaseMap O1_E h1_F a b q := by
      unfold opCompPhaseMap; dsimp only; rw [h1Ffi, h1Fu, h1E1_U, hCoordA, hUA]
      dsimp only [id_eq, Function.comp] at hUC ⊢; rw [← hUC]
    exact ⟨(hR2AC.1 b).2.2 hq.1, hwV.1.1.2, hSameA.1, by rw [hPhEq]; exact (hR1AE.1 a).2.2 hq.2.2.2⟩
  let V2_2 : Fin nC → Set P9Pt := fun b =>
    h2_E0.Vtgt b ∩ h_to2C.Vsrc (r2C b) ∩
    (O2.phiY (r2C b) (r2B (p2B b)) ⁻¹' (c2.affHom.Vtgt (p2B b) ∩ h_to2B.Vsrc (r2B (p2B b)))) ∩
    {w ∈ O2_C.UY b | f1ContactToPhase w 1 ∈ O2.OOp (r2C b) (r2B (p2B b)) ∧
      f1ContactSymplect (O2.phiY (r2C b) (r2B (p2B b))) (O2.cY (r2C b) (r2B (p2B b)))
        (f1ContactToPhase w 1) ∈ O2_B.UOp (p2B b)}
  have hV2_2_o : ∀ b, IsOpen (V2_2 b) ∧ V2_2 b ⊆ h2_E0.Vtgt b := fun b => by
    have hPhi2 : ContinuousOn (O2.phiY (r2C b) (r2B (p2B b))) (O2_C.UY b) :=
      ((hA2.2.2.2.1 _ _).continuousOn).mono (hUY2B b).1
    have hO_pre : IsOpen (O2_C.UY b ∩ O2.phiY (r2C b) (r2B (p2B b)) ⁻¹'
        (c2.affHom.Vtgt (p2B b) ∩ h_to2B.Vsrc (r2B (p2B b)))) :=
      hPhi2.isOpen_inter_preimage (hA2C.1 b) ((hc2.1.2.2.2.2.2.1.1 (p2B b)).1.inter (hTBc.2.2.2.1.1 (r2B (p2B b))).1)
    have hO_ph : IsOpen {w ∈ O2_C.UY b | f1ContactToPhase w 1 ∈ O2.OOp (r2C b) (r2B (p2B b)) ∧
        f1ContactSymplect (O2.phiY (r2C b) (r2B (p2B b))) (O2.cY (r2C b) (r2B (p2B b)))
          (f1ContactToPhase w 1) ∈ O2_B.UOp (p2B b)} := by
      have h1 := (hA2C.1 b).inter ((hO2.1.2.1 (r2C b) (r2B (p2B b))).1.preimage h3m3_cont_c2p1)
      have h2 := ((h3m3_symp_contOn hO2 (r2C b) (r2B (p2B b))).mono
        (Set.inter_subset_left.trans (hUY2B b).1)).isOpen_inter_preimage h1 (hO2B.1.1 (p2B b)).1
      have hEqPh : {w ∈ O2_C.UY b | f1ContactToPhase w 1 ∈ O2.OOp (r2C b) (r2B (p2B b)) ∧
          f1ContactSymplect (O2.phiY (r2C b) (r2B (p2B b))) (O2.cY (r2C b) (r2B (p2B b)))
            (f1ContactToPhase w 1) ∈ O2_B.UOp (p2B b)} =
          (O2_C.UY b ∩ (fun w => f1ContactToPhase w 1) ⁻¹' O2.OOp (r2C b) (r2B (p2B b))) ∩
            (fun w => f1ContactSymplect (O2.phiY (r2C b) (r2B (p2B b))) (O2.cY (r2C b) (r2B (p2B b)))
              (f1ContactToPhase w 1)) ⁻¹' O2_B.UOp (p2B b) := by
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]; tauto
      rw [hEqPh]; exact h2
    have hEq : V2_2 b = (h2_E0.Vtgt b ∩ h_to2C.Vsrc (r2C b)) ∩
        (O2_C.UY b ∩ O2.phiY (r2C b) (r2B (p2B b)) ⁻¹'
          (c2.affHom.Vtgt (p2B b) ∩ h_to2B.Vsrc (r2B (p2B b)))) ∩
        {w ∈ O2_C.UY b | f1ContactToPhase w 1 ∈ O2.OOp (r2C b) (r2B (p2B b)) ∧
          f1ContactSymplect (O2.phiY (r2C b) (r2B (p2B b))) (O2.cY (r2C b) (r2B (p2B b)))
            (f1ContactToPhase w 1) ∈ O2_B.UOp (p2B b)} := by
      ext w; simp only [V2_2, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
      tauto
    exact ⟨by rw [hEq]; exact (((h2E0_Arr.2.2.2.2.2.1.1 b).1.inter (hTCc.2.2.2.1.1 (r2C b)).1).inter hO_pre).inter hO_ph,
      fun _ h => h.1.1.1⟩
  have hV2_2_cov : ∀ a b z j, AtlasInChart O2_C.OY (O2_C.Q (h2_E0.base 0) a b z) j →
      atlasCoord O2_C.phiY (O2_C.Q (h2_E0.base 0) a b z) j ∈ V2_2 j := fun a b z j hj => by
    rw [h2E0_0] at hj ⊢
    set w := atlasCoord O2_C.phiY (O2_C.Q x2 a b z) j
    have hwU : w ∈ O2_C.UY j := (hA2C.2.1 j _).2 (hA2C.2.2.2.2.1 _ j hj)
    have hSameO := (((hNear2C.self_of_nhds).1 a b z).2 j hj).1
    have hInO := (h3m3_same_symm hA2 hSameO).1
    have hEqO : atlasCoord O2.phiY (O2.Q x2 a b z) (r2C j) = w := (h3m3_same_symm hA2 hSameO).2
    set wB := O2.phiY (r2C j) (r2B (p2B j)) w
    have hwBU := (hUY2B j).2 hwU
    have hSameOB := h3m3_same_trans hA2
      (h3m3_same_symm hA2 (⟨(hUY2B j).1 hwU, rfl⟩ : AtlasSame O2.OY O2.phiY (r2C j, w) (r2B (p2B j), wB))) hSameO
    have hInOB := (h3m3_same_symm hA2 hSameOB).1
    have hEqOB : atlasCoord O2.phiY (O2.Q x2 a b z) (r2B (p2B j)) = wB := (h3m3_same_symm hA2 hSameOB).2
    have hSameB : AtlasSame O2_B.OY O2_B.phiY (p2B j, wB) (O2_B.Q x2 a b z) := by
      rcases ((hNear2B.self_of_nhds).1 a b z).1 with ⟨b0, hb0, hb0S⟩
      have hM1 : AtlasMapsTo O2_B.OY O2_B.phiY O2.OY O2.phiY h_to2B.Vtgt h_to2B.fInv (p2B j, wB) (O2.Q x2 a b z) :=
        ⟨(p2B j, wB), h3m3_same_refl hA2B hwBU, hTBt ▸ hwBU, hTBi ▸ hSameOB⟩
      have hM2 : AtlasMapsTo O2_B.OY O2_B.phiY O2.OY O2.phiY h_to2B.Vtgt h_to2B.fInv
          (b0, atlasCoord O2_B.phiY (O2_B.Q x2 a b z) b0) (O2.Q x2 a b z) :=
        ⟨(b0, atlasCoord O2_B.phiY (O2_B.Q x2 a b z) b0),
          h3m3_same_refl hA2B ((hA2B.2.1 b0 _).2 (hA2B.2.2.2.2.1 _ b0 hb0)),
          hTBt ▸ ((hA2B.2.1 b0 _).2 (hA2B.2.2.2.2.1 _ b0 hb0)), hTBi ▸ hb0S⟩
      rcases hTBc.2.2.2.2.2.2.2.2.1 _ _ hM1 with ⟨q1, hq1S, hq1V, hq1F⟩
      rcases hTBc.2.2.2.2.2.2.2.2.1 _ _ hM2 with ⟨q2, hq2S, hq2V, hq2F⟩
      exact h3m3_same_trans hA2B (h3m3_same_symm hA2B hq1F)
        (h3m3_same_trans hA2B (hTBc.2.2.2.2.2.1.1 q1 q2 hq1V hq2V (h3m3_same_trans hA2 (h3m3_same_symm hA2 hq1S) hq2S))
          (h3m3_same_trans hA2B hq2F (h3m3_same_symm hA2B (h3m3_in_coord hb0))))
    have hInB := (h3m3_same_symm hA2B hSameB).1
    have hEqB : atlasCoord O2_B.phiY (O2_B.Q x2 a b z) (p2B j) = wB := (h3m3_same_symm hA2B hSameB).2
    have hSky2At := hSky2.choose_spec.2.2.2 x2 (mem_of_mem_nhds hSky2.choose_spec.1)
    have hSky2BAt := hSky2B.choose_spec.2.2.2 x2 (mem_of_mem_nhds hSky2B.choose_spec.1)
    have hSympEq : f1ContactSymplect (O2.phiY (r2C j) (r2B (p2B j))) (O2.cY (r2C j) (r2B (p2B j))) (f1ContactToPhase w 1) =
        f1ContactToPhase wB ((O2.cY (r2C j) (r2B (p2B j)) w)⁻¹ * 1) := by
      unfold f1ContactSymplect; rw [h3m3_p2c_c2p w one_ne_zero]; rfl
    have htNz := mul_ne_zero (inv_ne_zero (h3m3_cY_ne_zero hO2 _ _ w ((hUY2B j).1 hwU))) one_ne_zero
    exact ⟨⟨⟨by dsimp only [w, x2] at hj ⊢; rw [← h2C0] at hj ⊢; exact h2E0_CovT a b z j hj,
      by rw [← hEqO]; exact hTCcov a b z (r2C j) hInO⟩,
      ⟨by change wB ∈ _; rw [← hEqB]; dsimp only [x2] at hInB ⊢; rw [← hc20] at hInB ⊢; exact (hc2.2.2.2.1 a b z (p2B j) hInB).1,
       by change wB ∈ _; rw [← hEqOB]; exact hTBcov a b z (r2B (p2B j)) hInOB⟩⟩,
      ⟨hwU, by rw [← hEqO]; exact (hSky2At.2.1 a b z 1 one_ne_zero).2.1 _ _ hInO hInOB,
        by rw [hSympEq, ← hEqB]; exact (hSky2BAt.2.1 a b z _ htNz).1 _ hInB⟩⟩
  have h2E0_0' : h2_E0.base 0 = h1_O.base 0 := h2E0_0
  rcases hh3m1.1.1 (c := c2_E0) Cs_fin (h2E0_0.symm ▸ Ct_fin) h2_E0.Vsrc V2_2 hO1E hO2C (h2E0_0'.symm ▸ hSky2C)
      hc2_E0 (fun a => ⟨(h2E0_Arr.2.2.2.2.1.1 a).1, Subset.rfl⟩) hV2_2_o h2E0_CovS hV2_2_cov with
    ⟨h2_F, h2Fb, h2Ff, h2Ffi, h2Fu, h2Fs, h2FVs, h2FVt, h2FGerm, hc2_F_raw⟩
  have h2F0 : h2_F.base 0 = x2 := (congrFun h2Fb 0).trans h2E0_0
  let c2_F : OpPhysicalComparison (Fin mC) (Fin nC) := { c2_E0 with affHom := h2_F }
  have hc2_F : IsRootedOpPhysicalComparisonV1 O1_E O2_C rho E phi psi c2_F Cs_fin (h2F0.symm ▸ Ct_fin) := by
    have hCast : ∀ {z y2 : MPt} (e1 : z = y2) (e2 : y2 = x2) (e3 : z = x2)
        (P : ∀ {r}, H1SlitProjectiveCalibrationAtlasV1 (α := Fin _) (fun _ => O2_C) (fun _ => z) r → Prop),
        P (@Eq.rec MPt y2 (fun w _ => H1SlitProjectiveCalibrationAtlasV1 (α := Fin _) (fun _ => O2_C) (fun _ => w)
          (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom y2 b)) (e2.symm ▸ Ct_fin) z e1.symm) →
        P (e3.symm ▸ Ct_fin) := by
      rintro _ _ rfl rfl _ _ h; exact h
    exact hCast (congrFun h2Fb 0) h2E0_0 h2F0
      (fun C => IsRootedOpPhysicalComparisonV1 O1_E O2_C rho E phi psi c2_F Cs_fin C) hc2_F_raw
  have hGuard2 : j6eChartChangeDomainGuard O1 O2 O1_B O2_B c2.affHom O1_E O2_C h2_F
      r1C (r1B ∘ p1B) r2C (r2B ∘ p2B) p1B p2B := by
    refine ⟨fun a => ⟨(hR1CE.1 a).2.1.trans (hUY1B a).1, (hUY1B a).2.mono_left (hR1CE.1 a).2.1⟩,
      hUY2B, fun a b => ?_⟩
    have hCore : ∀ q ∈ opCompDtgt O1_E O2_C h2_F a b,
        let qB := f1ContactSymplect (O2.phiY (r2C b) (r2B (p2B b))) (O2.cY (r2C b) (r2B (p2B b))) q
        q ∈ O2.OOp (r2C b) (r2B (p2B b)) ∧
        qB ∈ opCompDtgt O1_B O2_B c2.affHom (p1B a) (p2B b) ∧
        opCompPhaseMap O1_B c2.affHom (p1B a) (p2B b) qB ∈ O1.OOp (r1B (p1B a)) (r1C a) := by
      intro q hq
      set w := f1PhaseToContact q
      have hq0 : q.2 0 ≠ 0 := (hO2C.2.2.2.2.1 b).1 hq.1
      have hwV := h2FVt b hq.2.1
      have hqO2 : q ∈ O2.OOp (r2C b) (r2B (p2B b)) := by
        rw [← h3m3_c2p_one_scale q hq0]
        exact (hO2.1.2.1 (r2C b) (r2B (p2B b))).2.1 _ hwV.2.2.1 (q.2 0) hq0
      set wB := O2.phiY (r2C b) (r2B (p2B b)) w
      set qB := f1ContactSymplect (O2.phiY (r2C b) (r2B (p2B b))) (O2.cY (r2C b) (r2B (p2B b))) q
      have hqB_scale : qB = ((f1ContactSymplect (O2.phiY (r2C b) (r2B (p2B b))) (O2.cY (r2C b) (r2B (p2B b)))
          (f1ContactToPhase w 1)).1,
          q.2 0 • (f1ContactSymplect (O2.phiY (r2C b) (r2B (p2B b))) (O2.cY (r2C b) (r2B (p2B b)))
            (f1ContactToPhase w 1)).2) := by
        dsimp only [qB, f1ContactSymplect]
        rw [h3m3_p2c_c2p w one_ne_zero]
        ext k <;> (fin_cases k <;> simp [w, f1ContactToPhase] <;> ring)
      have hqBU : qB ∈ O2_B.UOp (p2B b) := by
        rw [hqB_scale]; exact (hO2B.1.1 (p2B b)).2 _ hwV.2.2.2 (q.2 0) hq0
      have hqB0 : (O2.cY (r2C b) (r2B (p2B b)) w)⁻¹ * q.2 0 ≠ 0 :=
        mul_ne_zero (inv_ne_zero (h3m3_cY_ne_zero hO2 _ _ w ((hUY2B b).1 hwV.2.1))) hq0
      have hP2cB : f1PhaseToContact qB = wB := h3m3_p2c_c2p wB hqB0
      have hInE : AtlasInChart O1_E.OY (h2_E0.fInv (b, w)) a := h2Ffi ▸ hq.2.2.1
      set y := atlasCoord O1_E.phiY (h2_E0.fInv (b, w)) a
      have hyE : y ∈ U1_E a := R1_E.chart ▸ (hA1E.2.1 a _).2 (hA1E.2.2.2.2.1 _ a hInE)
      set yB := O1.phiY (r1C a) (r1B (p1B a)) y
      rcases hyE.1.2.2 with ⟨⟨i0, y0⟩, hS0, hy0V⟩
      have hSameC : AtlasSame O1_C.OY O1_C.phiY (c2_C.affHom.fInv (b, w)) (a, y) :=
        h3m3_same_trans hA1C (h2E0_FI b w hwV.1.1.1)
          ⟨(hR1CE.2.1 _ a).1 hInE, ((hR1CE.2.2.2.2.2.2.1 _ a _ hInE).1).symm⟩
      have hEvC := hh3m3a.2.1 hO1 hO2 hO1C hO2C hR1C hR2C hFCs hFCf hFCc hTCt hTCi hTCc
        (h2Cs ▸ h2Arr) hc2C.1 hW2Cm (fun i1 i2 j y1 y2 h1 h2 h3 h4 h5 h6 => (hW2Cu i1 i2 j y1 y2 h1 h2 h3 h4 h5 h6).1)
        hyE.1.1.1.1.1.1.1.1.1.2 (h2E0_Vt b hwV.1.1.1).2 hwV.1.1.2 hyE.1.1.1.1.1.2.2 hy0V hS0
      have hS2O : AtlasSame O2.OY O2.phiY (h2_O.f (i0, y0)) (r2B (p2B b), wB) :=
        h3m3_same_trans hA2 (hEvC.1.mp hSameC) ⟨(hUY2B b).1 hwV.2.1, rfl⟩
      have hS1B : AtlasSame O1.OY O1.phiY (r1B (p1B a), yB) (i0, y0) :=
        h3m3_same_trans hA1 (h3m3_same_symm hA1 ⟨(hUY1B a).1 hyE.1.1.1.1.1.1.1.1.1.1.1, rfl⟩) hS0
      have hEvB := hh3m3a.2.1 hO1 hO2 hO1B hO2B hR1B hR2B hFBs hFBf hFBc hTBt hTBi hTBc
        h2Arr hc2.1 hW2Bm (fun i1 i2 j y1 y2 h1 h2 h3 h4 h5 h6 => (hW2Bu i1 i2 j y1 y2 h1 h2 h3 h4 h5 h6).1)
        hyE.1.1.1.1.1.1.1.2 hwV.1.2.1 hwV.1.2.2 hyE.1.1.1.2.2 hy0V hS1B
      have hSameB := hEvB.1.mpr hS2O
      have hCoordB : atlasCoord O1_B.phiY (c2.affHom.fInv (p2B b, wB)) (p1B a) = yB := hSameB.2
      have hInF : AtlasInChart O2_B.OY (c2.affHom.f (p1B a, yB)) (p2B b) := by
        rcases hc2.1.2.2.2.2.2.2.2.2.2.1 _ _ ⟨(p2B b, wB), h3m3_same_refl hA2B ((hUY2B b).2 hwV.2.1),
          hwV.1.2.1, hSameB⟩ with ⟨p0, hp0S, hp0V, hp0F⟩
        exact (h3m3_same_trans hA2B (hc2.1.2.2.2.2.2.2.1.1 (p1B a, yB) p0 hyE.1.1.1.1.1.1.1.2 hp0V hp0S) hp0F).1
      have htNz : c2.affHom.unit (p1B a) (p2B b) yB * qB.2 0 ≠ 0 :=
        mul_ne_zero (hc2.1.2.2.2.2.2.2.2.2.2.2.2.1 (p1B a) yB (p2B b) hyE.1.1.1.1.1.1.1.2 hInF).1 hqB0
      have hc1Nz : O1.cY (r1C a) (r1B (p1B a)) y ≠ 0 :=
        h3m3_cY_ne_zero hO1 _ _ y ((hUY1B a).1 hyE.1.1.1.1.1.1.1.1.1.1.1)
      have ht0Nz : (O1.cY (r1C a) (r1B (p1B a)) y)⁻¹ * 1 ≠ 0 :=
        mul_ne_zero (inv_ne_zero hc1Nz) one_ne_zero
      have hSymp1 : f1ContactSymplect (O1.phiY (r1C a) (r1B (p1B a))) (O1.cY (r1C a) (r1B (p1B a)))
          (f1ContactToPhase y 1) = f1ContactToPhase yB ((O1.cY (r1C a) (r1B (p1B a)) y)⁻¹ * 1) := by
        unfold f1ContactSymplect; rw [h3m3_p2c_c2p y one_ne_zero]; rfl
      have hPhScale : opCompPhaseMap O1_B c2.affHom (p1B a) (p2B b) qB =
          ((f1ContactToPhase yB ((O1.cY (r1C a) (r1B (p1B a)) y)⁻¹ * 1)).1,
            (c2.affHom.unit (p1B a) (p2B b) yB * qB.2 0 * ((O1.cY (r1C a) (r1B (p1B a)) y)⁻¹ * 1)⁻¹) •
              (f1ContactToPhase yB ((O1.cY (r1C a) (r1B (p1B a)) y)⁻¹ * 1)).2) := by
        unfold opCompPhaseMap; dsimp only; rw [hP2cB, hCoordB]
        ext k <;> (fin_cases k <;> simp [f1ContactToPhase] <;> field_simp [hc1Nz])
      refine ⟨hqO2, ⟨hqBU, by rw [hP2cB]; exact hwV.1.2.1, by rw [hP2cB]; exact hSameB.1, ?_⟩, ?_⟩
      · rw [hPhScale]
        exact (hO1B.1.1 (p1B a)).2 _ (hSymp1 ▸ hyE.2.2.2.1) _ (mul_ne_zero htNz (inv_ne_zero ht0Nz))
      · rw [hPhScale]
        exact (hO1.1.2.1 (r1B (p1B a)) (r1C a)).2.1 _ (hSymp1 ▸ hyE.2.2.2.2) _ (mul_ne_zero htNz (inv_ne_zero ht0Nz))
    exact ⟨fun q hq => (hCore q hq).1, fun q hq => (hCore q hq).2.1, fun q hq => (hCore q hq).2.2⟩
  -- Step 7: Transfer OpPhysicalHomEquivV2 to (c1_F, c2_F), upgrade to shadow, and assemble output.
  have hIso12_F : OpPhysicalHomEquivV2 O1_E O2_C c1_F c2_F :=
    hh3m1.1.2 hO1E hO2C h1E1_Arr h2E0_Arr
      h1Fb h1Ff h1Ffi h1Fu h1Fs
      (fun a => ⟨(hc1_F.1.2.2.2.2.1.1 a).1, h1FVs a⟩)
      (fun b => ⟨(hc1_F.1.2.2.2.2.2.1.1 b).1, (h1FVt b).trans (hV2_1_o b).2⟩) hc1_F.2.2.1
      h2Fb h2Ff h2Ffi h2Fu h2Fs
      (fun a => ⟨(hc2_F.1.2.2.2.2.1.1 a).1, h2FVs a⟩)
      (fun b => ⟨(hc2_F.1.2.2.2.2.2.1.1 b).1, (h2FVt b).trans (hV2_2_o b).2⟩) hc2_F.2.2.1 hIso12_E
  have hSh12_F : j6eUniqueCompIsoWithShadow O1_E O2_C c1_F c2_F :=
    hh3m1.2.2 Cs_fin (h1F0.symm ▸ Ct_fin) Cs_fin (h2F0.symm ▸ Ct_fin)
      hO1E hO2C (h1F0.symm ▸ hSky2C) hc1_F hc2_F hIso12_F
  have hG1_univ : ∀ h1', IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h1' c1.spin →
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_A) (opToCalibratedAffine O2_A)
        (c1.affHom, c1.spin) (h4CompAffHom C2 (h4CompAffHom C1 h_from1A h1') h_to2A, c1.spin) →
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_E) (opToCalibratedAffine O2_C)
        (c1_F.affHom, c1_F.spin) (h4CompAffHom C2 (h4CompAffHom C1 h_from1E h1') h_to2C, c1.spin) := by
    intro h1' h1'Arr hG1'
    have hTriA0 := h3m3_triple_same_and_unit hO1 hO2 hFAc hTAc h1Arr
    have hTriA := h3m3_triple_same_and_unit hO1 hO2 hFAc hTAc h1'Arr
    have hEqA := hAffGerm.2.1.2.2 (h3m3_cal hO1A) (h3m3_cal hO2A)
      hc1.1.2.2.2.2.2.2.1.1 hTriA.2
      (hAffGerm.2.1.2.1 (h3m3_cal hO1A) hTriA0.2 hG1.1)
      hG1'.1
    have hEqO1 := hAffGerm.2.2.2.2.1 hO1 hO2 hO1A hO2A hR1A hFAb hFAs hFAf hFAc hTAb hTAt hTAi hTAc
      hTAcov h1Arr h1'Arr hEqA
    have hTri1' := h3m3_triple_same_and_unit hO1 hO2 hFEc hTCc h1'Arr
    have hConj1 := hh3m3b.2.1 hO1 hO2 hO1E hO2C hR1OE hR2C hFEb hFEs hFEf hFEc hTCb hTCt hTCi hTCc
      hTCcov h1Arr h1'Arr hEqO1
    exact ⟨hAffGerm.2.1.2.2 (h3m3_cal hO1E) (h3m3_cal hO2C) h1E1_Arr.2.2.2.2.2.2.1.1 hTri1'.2 h1FGerm.1
      (hAffGerm.2.1.2.2 (h3m3_cal hO1E) (h3m3_cal hO2C) hTri1.1 hTri1'.2 h1E1_G_O hConj1), h1Cs⟩
  have hG2_univ : ∀ h2', IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h2' c2.spin →
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_B) (opToCalibratedAffine O2_B)
        (c2.affHom, c2.spin) (h4CompAffHom C2 (h4CompAffHom C1 h_from1B h2') h_to2B, c2.spin) →
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_E) (opToCalibratedAffine O2_C)
        (c2_F.affHom, c2_F.spin) (h4CompAffHom C2 (h4CompAffHom C1 h_from1E h2') h_to2C, c2.spin) := by
    intro h2' h2'Arr hG2'
    have hTriB0 := h3m3_triple_same_and_unit hO1 hO2 hFBc hTBc h2Arr
    have hTriB := h3m3_triple_same_and_unit hO1 hO2 hFBc hTBc h2'Arr
    have hEqB := hAffGerm.2.1.2.2 (h3m3_cal hO1B) (h3m3_cal hO2B)
      hc2.1.2.2.2.2.2.2.1.1 hTriB.2
      (hAffGerm.2.1.2.1 (h3m3_cal hO1B) hTriB0.2 hG2.1)
      hG2'.1
    have hEqO2 := hAffGerm.2.2.2.2.1 hO1 hO2 hO1B hO2B hR1B hFBb hFBs hFBf hFBc hTBb hTBt hTBi hTBc
      (hEq0.1.1.self_of_nhds ▸ hTBcov) h2Arr h2'Arr hEqB
    have hTri2' := h3m3_triple_same_and_unit hO1 hO2 hFEc hTCc h2'Arr
    have hConj2 := hh3m3b.2.1 hO1 hO2 hO1E hO2C hR1OE hR2C hFEb hFEs hFEf hFEc hTCb hTCt hTCi hTCc
      (hEq0.1.1.self_of_nhds ▸ hTCcov) h2Arr h2'Arr hEqO2
    exact ⟨hAffGerm.2.1.2.2 (h3m3_cal hO1E) (h3m3_cal hO2C) h2E0_Arr.2.2.2.2.2.2.1.1 hTri2'.2 h2FGerm.1
      (hAffGerm.2.1.2.2 (h3m3_cal hO1E) (h3m3_cal hO2C) hTri2.1 hTri2'.2 h2E0_G_O hConj2), h2Cs⟩
  exact ⟨mC, nC, O1_E, O2_C, p1A, p2A, p1B, p2B, h_from1E, h_to2C, c1_F, c2_F, kSC, kTC, Cs_fin, Ct_fin,
    h1F0, h2F0, hO1E, hO2C, hR1OE, hR2C, hR1AE, hR2AC, hSky2C, hNear2C, hNear2AC,
    hFEb, hFEs, hFEf, hFEc, hTCb, hTCt, hTCi, hTCc, hTCcov,
    h1Cs, h2Cs, (h1Fb.trans h1E1_b).trans h1Cb, (h2Fb.trans h2E0_b).trans h2Cb,
    hDtgt1, h1Ck, h1CT, h1CF, hGuard2, h2Ck, h2CT,
    fun a b => by simpa [hc20] using h2CF a b,
    hG1_univ, hG2_univ, hAncS_fin, hAncT_fin, hc1_F, hc2_F, hSh12_F⟩

theorem S_j_6e_h3m3_moving_guarded_common_ref_v1_v1
    (hChosen : T_h_4c2c_chosen_chart_restriction_v1)
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hRefRestr : T_h_4c2c_refinement_restriction_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hCommon : T_h_4c2c_common_refinement_and_arrow_lift_v1)
    (hh2a1 : T_j_6e_h2a1_root_reanchor_v1)
    (hh3m1 : T_j_6e_h3m1_moving_domain_restr_and_shadow_v1)
    (hh3m2 : T_j_6e_h3m2_moving_root_reanchor_v1)
    (hh3m3a : T_j_6e_h3m3a_moving_ref_eval_and_iso_v1)
    (hh3m3b : T_j_6e_h3m3b_moving_germ_comp_and_transfer_v1)
    (hh3m3c : T_j_6e_h3m3c_src_id_rooted_transfer_v1) :
    T_j_6e_h3m3_moving_guarded_common_ref_v1 :=
  h3m3_moving_guarded_common_ref hChosen hAffGerm hRefRestr hCoverAnc hCommon
    hh2a1 hh3m1 hh3m2 hh3m3a hh3m3b hh3m3c

end ProjectiveTwistorEinsteinGerms.Cards

end
