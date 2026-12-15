module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_chosen_chart_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_aff_germ_cancellation_and_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_refinement_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_faithfulness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_cover_and_anchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m1_moving_domain_restr_and_shadow_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m2_moving_root_reanchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m3a_moving_ref_eval_and_iso_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m3b_moving_germ_comp_and_transfer_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m3c_src_id_rooted_transfer_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b1a_moving_right_assoc_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b2_moving_ref_germ_helpers_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b1_guarded_ref_restr_and_assoc_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical
/-! ### Section 1: Compact Atlas & Sky Utilities -/
private lemma h3b1_cal {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Λ O) : IsCalibratedAffineObject Λ (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h3b1_at {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Λ O) : IsHoloAtlas 5 O.UY O.OY O.phiY := (h3b1_cal hO).1.1
private lemma h3b1_sky0 {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Λ O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W1, hW1n, hW1o, hW1cov⟩; rcases (h3b1_cal hO).1.2.2.1 with ⟨W2, hW2n, hW2hol⟩
  rcases hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨W3, hW3n, hW3o, hW3mod, _⟩
  rcases _root_.mem_nhds_iff.mp (Filter.inter_mem hW2n (h3b1_cal hO).1.2.2.2) with ⟨W4, hW4s, hW4o, h04⟩
  exact ⟨W1 ∩ W3 ∩ W4, Filter.inter_mem (Filter.inter_mem hW1n hW3n) (hW4o.mem_nhds h04),
    (hW1o.inter hW3o).inter hW4o, fun ab1 ab2 y hy => hW2hol ab1 ab2 y ⟨(hW4s hy.1.2).1, hy.2⟩,
    fun x hx => ⟨(hW4s hx.2).2, hW1cov x hx.1.1, hW3mod x hx.1.2⟩⟩
private lemma h3b1_near0 {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι} (hRef : IsOpFiniteRefinementV2 O O' ref) : h4IsOpRefinementNear O O' ref 0 := by
  filter_upwards [hRef.2.2.2.2.1, hRef.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.1] with x h1 h2 h3; exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩
private lemma h3b1_same_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p : ι × P9Pt} (hp : p.2 ∈ U p.1) : AtlasSame O φ p p := ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩
private lemma h3b1_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩
private lemma h3b1_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt} (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1); exact ⟨h.1, by rw [← h.2, h1.2, h2.2]⟩
private lemma h3b1_in_coord {ι : Type} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt} {p : ι × P9Pt} {i : ι} (h : AtlasInChart O p i) : AtlasSame O φ p (i, atlasCoord φ p i) := ⟨h, rfl⟩
private lemma h3b1_atlasIn_open {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt} {W : ι → Set P9Pt} (hA : IsHoloAtlas 5 U O φ) (hWo : ∀ k, IsOpen (W k)) (i : ι) : IsOpen {y ∈ U i | AtlasIn O φ W (i, y)} := by
  refine isOpen_iff_mem_nhds.mpr fun y ⟨_, q, hqS, hqW⟩ => ?_
  have hOpen : IsOpen (O i q.1 ∩ φ i q.1 ⁻¹' W q.1) := (hA.2.2.2.1 i q.1).continuousOn.isOpen_inter_preimage (hA.2.1 i q.1).1 (hWo q.1)
  exact _root_.mem_nhds_iff.mpr ⟨O i q.1 ∩ φ i q.1 ⁻¹' W q.1, fun y' hy' => ⟨(hA.2.1 i q.1).2 hy'.1, (q.1, φ i q.1 y'), ⟨hy'.1, rfl⟩, hy'.2⟩, hOpen, ⟨hqS.1, by simpa [hqS.2] using hqW⟩⟩
/-! ### Section 2: Clause (1) — Fixed-Mark Admission in Any Canonical Normal Chart -/
private lemma h3b1_fixed_to_moving_arrow {Λ : ℂ} {ι κ : Type}
    {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    {g hN : MetricField} {ρ : ℝ}
    {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {h : CalibratedAffineHom ι κ}
    (hNorm : IsCanonicalNormalChartOf Λ g hN ρ E φ ψ) (hρ : 0 < ρ)
    (hb : h.base = id) (hCmp : IsCalibratedAffineComparison C₁ C₂ h) :
    IsCalibratedAffinePhysicalArrow C₁ C₂ ρ E φ ψ h 1 := by
  have hψ0 : ψ 0 = 0 := hNorm.2.2.2.2.2.2.1
  have hφ0 : φ 0 = 0 := hNorm.2.2.2.1
  have hDφ0 : HasFDerivAt φ (ContinuousLinearMap.id ℂ Point) 0 := hNorm.2.2.2.2.1
  have hE0 : E 0 = 1 := hNorm.2.1.1
  have hJac0 : ActualNonlinearMetricPullback.jacobian φ 0 = 1 := by
    ext i j
    simp [ActualNonlinearMetricPullback.jacobian, hDφ0.fderiv, Matrix.one_apply, Pi.single_apply]
  have hMat : (ActualNonlinearMetricPullback.jacobian φ (ψ (h.base 0)) * E (ψ (h.base 0))) *
      FullSpinGroup.vectorMatrix 1 = 1 := by
    rw [hb, id_eq, hψ0, hJac0, hE0, FullSpinGroup.vectorMatrix_one, mul_one, mul_one]
  have hFDeriv : HasFDerivAt h.base
      (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φ (ψ (h.base 0)) * E (ψ (h.base 0))) *
        FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap 0 := by
    rw [hMat, hb]
    have hLin : (Matrix.toLin' (1 : Matrix Index Index ℂ)).toContinuousLinearMap =
        ContinuousLinearMap.id ℂ Point := by ext x i; simp
    rw [hLin]; exact hasFDerivAt_id 0
  refine ⟨by rw [hb]; exact analyticAt_id,
    by rw [hb, id_eq, hψ0]; exact Metric.mem_ball_self hρ,
    by rw [hb, id_eq, hψ0, hφ0],
    hFDeriv, ?_⟩
  rcases hCmp with ⟨_, _, _, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  exact ⟨h4, by rw [hb, id_eq]; exact h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
private lemma h3b1_fixed_to_moving_rooted {Λ : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O₁ : IndependentOperatorTuple ι} {O₂ : IndependentOperatorTuple κ}
    {g hN : MetricField} {ρ : ℝ}
    {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {c : OpPhysicalComparison ι κ}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O₁) (fun _ => (0 : MPt)) rs)
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O₂) (fun _ => c.affHom.base 0) rt)
    (hNorm : IsCanonicalNormalChartOf Λ g hN ρ E φ ψ) (hρ : 0 < ρ)
    (hb : c.affHom.base = id) (hs : c.spin = 1)
    (hCmp : IsCalibratedAffineComparison (opToCalibratedAffine O₁) (opToCalibratedAffine O₂) c.affHom)
    (hc : IsRootedOpPhysicalComparisonV1 O₁ O₂ 1 (fun _ => 1) id id c Cs Ct) :
    IsRootedOpPhysicalComparisonV1 O₁ O₂ ρ E φ ψ c Cs Ct :=
  ⟨hs ▸ h3b1_fixed_to_moving_arrow hNorm hρ hb hCmp, hc.2⟩
/-! ### Section 3: Clause (2) — Moving Right-Associativity -/
private lemma h3b1_comp_f {ι₁ ι₂ ι₃ : Type} (C₂ : CalibratedAffineTuple ι₂)
    (h12 : CalibratedAffineHom ι₁ ι₂) (h23 : CalibratedAffineHom ι₂ ι₃) (p : ι₁ × P9Pt)
    (hEx : ∃ j, AtlasInChart C₂.O (h12.f p) j ∧ atlasCoord C₂.phi (h12.f p) j ∈ h23.Vsrc j) :
    (h4CompAffHom C₂ h12 h23).f p = h23.f (hEx.choose, atlasCoord C₂.phi (h12.f p) hEx.choose) := by
  dsimp only [h4CompAffHom]; split_ifs; rfl
private lemma h3b1_comp_unit {ι₁ ι₂ ι₃ : Type} (C₂ : CalibratedAffineTuple ι₂)
    (h12 : CalibratedAffineHom ι₁ ι₂) (h23 : CalibratedAffineHom ι₂ ι₃) (i : ι₁) (k : ι₃) (y : P9Pt)
    (hEx : ∃ j, AtlasInChart C₂.O (h12.f (i, y)) j ∧ atlasCoord C₂.phi (h12.f (i, y)) j ∈ h23.Vsrc j) :
    (h4CompAffHom C₂ h12 h23).unit i k y =
      h23.unit hEx.choose k (atlasCoord C₂.phi (h12.f (i, y)) hEx.choose) * h12.unit i hEx.choose y := by
  dsimp only [h4CompAffHom]; split_ifs; rfl
/-! ### Section 4: Clause (3) — Composing `h_from` / `h_to` & Identity Comparison -/
private lemma h3b1_cmp_to_arrow {ι κ : Type}
    {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ} {h : CalibratedAffineHom ι κ}
    (hh : IsCalibratedAffineComparison C₁ C₂ h) :
    IsCalibratedAffinePhysicalArrow C₁ C₂ 1 (fun _ => 1) id id h 1 := by
  have hMat : (ActualNonlinearMetricPullback.jacobian id (id (h.base 0)) * (1 : Matrix Index Index ℂ)) *
      FullSpinGroup.vectorMatrix 1 = 1 := by
    have hJ : ActualNonlinearMetricPullback.jacobian id (id (h.base 0)) = 1 := by
      ext i j; simp [ActualNonlinearMetricPullback.jacobian, (hasFDerivAt_id _).fderiv, Pi.single_apply, Matrix.one_apply]
    rw [hJ, mul_one, FullSpinGroup.vectorMatrix_one, mul_one]
  have hLin : (Matrix.toLin' (1 : Matrix Index Index ℂ)).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ Point := by ext x i; simp
  exact ⟨hh.1, by rw [id_eq, hh.2.1]; exact Metric.mem_ball_self one_pos, rfl,
    by rw [hMat, hLin]; exact hh.2.2.1,
    hh.2.2.2.1, by rw [hh.2.1]; exact hh.2.2.2.2.1,
    hh.2.2.2.2.2.1, hh.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.2.1,
    hh.2.2.2.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.2.2.2.2.1,
    hh.2.2.2.2.2.2.2.2.2.2.2.2⟩
private lemma h3b1_arrow_to_cmp {ι κ : Type}
    {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ} {h : CalibratedAffineHom ι κ}
    (hb : h.base = id) (hArr : IsCalibratedAffinePhysicalArrow C₁ C₂ 1 (fun _ => 1) id id h 1) :
    IsCalibratedAffineComparison C₁ C₂ h := by
  have h0 : h.base 0 = 0 := by rw [hb, id_eq]
  have hDF : HasFDerivAt h.base (ContinuousLinearMap.id ℂ MPt) 0 := by rw [hb]; exact hasFDerivAt_id 0
  exact ⟨hArr.1, h0, hDF, hArr.2.2.2.2.1, by rw [← h0]; exact hArr.2.2.2.2.2.1,
    hArr.2.2.2.2.2.2.1, hArr.2.2.2.2.2.2.2.1, hArr.2.2.2.2.2.2.2.2.1, hArr.2.2.2.2.2.2.2.2.2.1,
    hArr.2.2.2.2.2.2.2.2.2.2.1, hArr.2.2.2.2.2.2.2.2.2.2.2.1, hArr.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hArr.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
private lemma h3b1_id_cmp {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) :
    IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O)
      (idCalibratedAffineHom (opToCalibratedAffine O)) := by
  have hC := h3b1_cal hO; have hA := h3b1_at hO
  have hIdHol : ∀ p : ι × P9Pt, p.2 ∈ O.UY p.1 →
      ∃ j, IsAtlasHolAt O.OY O.phiY (fun x => (p.1, x)) p.2 j := fun p hp =>
    ⟨p.1, Filter.mem_of_superset ((hA.1 p.1).mem_nhds hp) fun y hy => show y ∈ O.OY p.1 p.1 by rw [(hA.2.2.1 p.1).1]; exact hy,
      differentiableAt_id.congr_of_eventuallyEq
        (Filter.mem_of_superset ((hA.1 p.1).mem_nhds hp) fun y hy => (hA.2.2.1 p.1).2 y hy)⟩
  have hNb : IsAtlasNbhd O.UY O.OY O.phiY O.UY {p | ∃ a b z, p = O.Q 0 a b z} :=
    ⟨fun i => ⟨hA.1 i, Subset.rfl⟩, by
      rintro p ⟨a, b, z, rfl⟩
      have hSelf : AtlasInChart O.OY (O.Q 0 a b z) (O.Q 0 a b z).1 :=
        ((h3b1_sky0 hO).choose_spec.2.2.2 0 (mem_of_mem_nhds (h3b1_sky0 hO).choose_spec.1)).1.1
          a b z a b z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩ |>.1
      have hMem := (hA.2.1 _ _).2 hSelf
      exact ⟨O.Q 0 a b z, h3b1_same_refl hA hMem, hMem⟩⟩
  refine ⟨analyticAt_id, rfl, hasFDerivAt_id 0, hNb, hNb,
    ⟨fun _ _ _ _ h => h, hIdHol⟩, ⟨fun _ _ _ _ h => h, hIdHol⟩,
    fun _ _ ⟨p0, h1, h2, h3⟩ => ⟨p0, h3b1_same_symm hA h3, h2, h3b1_same_symm hA h1⟩,
    fun _ _ ⟨p0, h1, h2, h3⟩ => ⟨p0, h3b1_same_symm hA h3, h2, h3b1_same_symm hA h1⟩,
    fun i j => ⟨(hC.1.2.1.1.1 i j).mono fun _ hy => hy.2, (hC.2.2.2.1.1 i j).mono fun _ hy => hy.2⟩,
    fun i y j _ hIn => ⟨by
        intro h0
        have h := hC.1.2.1.1.2.2 i j i y hIn (hA.2.2.2.2.1 i j hIn)
        have h1 : O.cY i i y = 1 := hC.1.2.1.1.2.1 i y ((hA.2.1 i j).2 hIn)
        dsimp only [idCalibratedAffineHom, opToCalibratedAffine] at h0 h; rw [h0, mul_zero, h1] at h; exact one_ne_zero h.symm,
      fun v => hC.1.2.1.2.2.2.2 i j y hIn v⟩,
    fun i i2 j j2 y y2 _ _ hSame hIn1 hIn2 => by
      have hS1 : y ∈ O.OY i i2 := hSame.1; have hS2 : O.phiY i i2 y = y2 := hSame.2
      have hIn1' : y ∈ O.OY i j := hIn1; have hIn2' : y2 ∈ O.OY i2 j2 := hIn2
      have h1 := hC.1.2.1.1.2.2 i i2 j2 y hS1 (by change O.phiY i i2 y ∈ O.OY i2 j2; rw [hS2]; exact hIn2')
      have hIn12 : O.phiY i j y ∈ O.OY j j2 := (h3b1_same_trans hA (h3b1_same_symm hA (h3b1_in_coord hIn1))
        (h3b1_same_trans hA hSame (h3b1_in_coord hIn2))).1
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
    exact ⟨O.Q x ab1 ab2 z, h3b1_same_refl hA hMem, hMem, h3b1_same_refl hA hMem⟩
  · exact hLift.2.2.2.1 ab1 ab2 z i j hi hjQ
private lemma h3b1_from_fInv_sky {Λ : ℂ} {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple α}
    {ref : α → ι} {h_from : CalibratedAffineHom α ι}
    (hO' : IsIndependentOperatorObjectV2 Λ O') (hR : IsOpFiniteRefinementV2 O O' ref)
    (hFV : h_from.Vsrc = O'.UY) (hFF : h_from.f = fun p => (ref p.1, p.2))
    (hFc : IsCalibratedAffineComparison (opToCalibratedAffine O') (opToCalibratedAffine O) h_from) :
    ∀ a b z, ∃ a' b' z', AtlasMapsTo O.OY O.phiY O'.OY O'.phiY h_from.Vtgt h_from.fInv
      (O.Q 0 a b z) (O'.Q 0 a' b' z') := by
  intro a b z
  rcases (hR.2.2.2.2.1.self_of_nhds a b z).1 with ⟨k, hk, hS⟩
  have hyU : atlasCoord O'.phiY (O'.Q 0 a b z) k ∈ O'.UY k :=
    ((h3b1_at hO').2.1 k _).2 ((h3b1_at hO').2.2.2.2.1 _ k hk)
  refine ⟨a, b, z, hFc.2.2.2.2.2.2.2.1 (O'.Q 0 a b z) (O.Q 0 a b z)
    ⟨(k, atlasCoord O'.phiY (O'.Q 0 a b z) k), h3b1_in_coord hk, hFV ▸ hyU, ?_⟩⟩
  dsimp only [opToCalibratedAffine]; rw [hFF]; exact hS
private lemma h3b1_comp_from
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    {Λ : ℂ} {ι α β : Type} [Fintype α] [Fintype β]
    (O : IndependentOperatorTuple ι) (O_M : IndependentOperatorTuple α) (O_F : IndependentOperatorTuple β)
    (r1 : α → ι) (p1 : β → α)
    (h_from1 : CalibratedAffineHom α ι) (h_from2 : CalibratedAffineHom β α)
    (hO : IsIndependentOperatorObjectV2 Λ O) (hOM : IsIndependentOperatorObjectV2 Λ O_M)
    (hOF : IsIndependentOperatorObjectV2 Λ O_F)
    (hR1 : IsOpFiniteRefinementV2 O O_M r1) (hR2 : IsOpFiniteRefinementV2 O_M O_F p1)
    (hF1b : h_from1.base = id) (hF1s : h_from1.Vsrc = O_M.UY) (hF1f : h_from1.f = fun p => (r1 p.1, p.2))
    (hF1c : IsCalibratedAffineComparison (opToCalibratedAffine O_M) (opToCalibratedAffine O) h_from1)
    (hF2b : h_from2.base = id) (hF2s : h_from2.Vsrc = O_F.UY) (hF2f : h_from2.f = fun p => (p1 p.1, p.2))
    (hF2c : IsCalibratedAffineComparison (opToCalibratedAffine O_F) (opToCalibratedAffine O_M) h_from2) :
    ∃ h_fromF : CalibratedAffineHom β ι,
      h_fromF.base = id ∧ h_fromF.Vsrc = O_F.UY ∧ h_fromF.f = (fun p => (r1 (p1 p.1), p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O_F) (opToCalibratedAffine O) h_fromF := by
  have hAO := h3b1_at hO; have hAM := h3b1_at hOM; have hAF := h3b1_at hOF
  let hc := h4CompAffHom (opToCalibratedAffine O_M) h_from2 h_from1
  have hcB : hc.base = id := by funext u; simp [hc, h4CompAffHom, hF1b, hF2b]
  have hcCmp : IsCalibratedAffineComparison (opToCalibratedAffine O_F) (opToCalibratedAffine O) hc :=
    h3b1_arrow_to_cmp hcB (hAffGerm.2.2.2.1.2.2.1 (h3b1_cal hOF) (h3b1_cal hOM) (h3b1_cal hO) hF2b hF2c
      (h3b1_cmp_to_arrow hF1c) (h3b1_from_fInv_sky hOF hR2 hF2s hF2f hF2c)
      (by rw [hF1b]; exact h3b1_from_fInv_sky hOM hR1 hF1s hF1f hF1c)).1
  have hVsEq : hc.Vsrc = O_F.UY := by
    funext a; ext y; constructor
    · intro hy; exact hF2s ▸ hy.1
    · intro hy
      have hyM : y ∈ O_M.UY (p1 a) := (hR2.1 a).2.1 hy
      have hRefM := h3b1_same_refl hAM (p := (p1 a, y)) hyM
      exact ⟨hF2s.symm ▸ hy, p1 a, by rw [hF2f]; exact hRefM.1,
        by rw [hF2f, hF1s]; change O_M.phiY (p1 a) (p1 a) y ∈ O_M.UY (p1 a); rw [hRefM.2]; exact hyM⟩
  have hFSame : ∀ a, ∀ y ∈ O_F.UY a, AtlasSame O.OY O.phiY (hc.f (a, y)) (r1 (p1 a), y) := by
    intro a y hy
    have hyC : y ∈ hc.Vsrc a := hVsEq.symm ▸ hy
    have hEx := hyC.2
    have hf := h3b1_comp_f (opToCalibratedAffine O_M) h_from2 h_from1 (a, y) hEx
    have hIn : AtlasInChart O_M.OY (p1 a, y) hEx.choose :=
      Eq.mp (congrArg (fun x => AtlasInChart O_M.OY x hEx.choose) (congrFun hF2f (a, y))) hEx.choose_spec.1
    have hC1 : atlasCoord O_M.phiY (h_from2.f (a, y)) hEx.choose = O_M.phiY (p1 a) hEx.choose y :=
      congrArg (fun x => atlasCoord O_M.phiY x hEx.choose) (congrFun hF2f (a, y))
    have hf' : hc.f (a, y) = (r1 hEx.choose, O_M.phiY (p1 a) hEx.choose y) := by
      rw [hf, hF1f]; exact congrArg (fun z => (r1 hEx.choose, z)) hC1
    rw [hf']
    exact h3b1_same_symm hAO ⟨(hR1.2.1 (p1 a) hEx.choose).1 hIn, (hR1.2.2.2.2.2.2.1 (p1 a) hEx.choose y hIn).1.symm⟩
  let h_fromF : CalibratedAffineHom β ι := { hc with base := id, Vsrc := O_F.UY, f := fun p => (r1 (p1 p.1), p.2) }
  have hInIff : ∀ a y j, y ∈ O_F.UY a →
      (AtlasInChart O.OY (hc.f (a, y)) j ↔ AtlasInChart O.OY (r1 (p1 a), y) j) ∧
      (AtlasInChart O.OY (hc.f (a, y)) j → atlasCoord O.phiY (hc.f (a, y)) j = atlasCoord O.phiY (r1 (p1 a), y) j) := by
    intro a y j hy
    have hS := hFSame a y hy
    exact ⟨⟨fun h => (h3b1_same_trans hAO (h3b1_same_symm hAO hS) (h3b1_in_coord h)).1,
        fun h => (h3b1_same_trans hAO hS (h3b1_in_coord h)).1⟩,
      fun h => (h3b1_same_trans hAO (h3b1_same_symm hAO hS) (h3b1_in_coord h)).2.symm⟩
  have hMapIff : ∀ p q, AtlasMapsTo O_F.OY O_F.phiY O.OY O.phiY h_fromF.Vsrc h_fromF.f p q ↔
      AtlasMapsTo O_F.OY O_F.phiY O.OY O.phiY hc.Vsrc hc.f p q := fun p q => by
    constructor
    · rintro ⟨⟨a, y⟩, h1, h2, h3⟩; exact ⟨(a, y), h1, hVsEq.symm ▸ h2, h3b1_same_trans hAO (hFSame a y h2) h3⟩
    · rintro ⟨⟨a, y⟩, h1, h2, h3⟩; have hy : y ∈ O_F.UY a := hVsEq ▸ h2
      exact ⟨(a, y), h1, hy, h3b1_same_trans hAO (h3b1_same_symm hAO (hFSame a y hy)) h3⟩
  refine ⟨h_fromF, rfl, rfl, rfl, analyticAt_id, rfl, hasFDerivAt_id 0,
    by show IsAtlasNbhd (opToCalibratedAffine O_F).U O_F.OY O_F.phiY O_F.UY _; rw [← hVsEq]; exact hcCmp.2.2.2.1,
    hcCmp.2.2.2.2.1,
    ⟨fun ⟨a1, y1⟩ ⟨a2, y2⟩ hy1 hy2 hS =>
        h3b1_same_trans hAO (h3b1_same_symm hAO (hFSame a1 y1 hy1))
          (h3b1_same_trans hAO (hcCmp.2.2.2.2.2.1.1 (a1, y1) (a2, y2) (hVsEq.symm ▸ hy1) (hVsEq.symm ▸ hy2) hS)
            (hFSame a2 y2 hy2)),
      fun ⟨a, y⟩ hy => by
        rcases hcCmp.2.2.2.2.2.1.2 (a, y) (hVsEq.symm ▸ hy) with ⟨j, hjEv, hjD⟩
        have hEv : ∀ᶠ y' in 𝓝 y, y' ∈ O_F.UY a := (hAF.1 a).mem_nhds hy
        refine ⟨j, by filter_upwards [hjEv, hEv] with y' h1 h2; exact (hInIff a y' j h2).1.mp h1,
          hjD.congr_of_eventuallyEq (by filter_upwards [hjEv, hEv] with y' h1 h2; exact ((hInIff a y' j h2).2 h1).symm)⟩⟩,
    hcCmp.2.2.2.2.2.2.1,
    fun p q hM => hcCmp.2.2.2.2.2.2.2.1 p q ((hMapIff p q).mp hM),
    fun p q hM => (hMapIff p q).mpr (hcCmp.2.2.2.2.2.2.2.2.1 p q hM),
    fun a j => by
      have hSet : {y | y ∈ O_F.UY a ∧ AtlasInChart O.OY (r1 (p1 a), y) j} =
          {y | y ∈ hc.Vsrc a ∧ AtlasInChart O.OY (hc.f (a, y)) j} := by
        ext y; rw [hVsEq]; exact ⟨fun h => ⟨h.1, (hInIff a y j h.1).1.mpr h.2⟩, fun h => ⟨h.1, (hInIff a y j h.1).1.mp h.2⟩⟩
      simpa [h_fromF, opToCalibratedAffine, hSet] using hcCmp.2.2.2.2.2.2.2.2.2.1 a j,
    fun a y j hy hIn => by
      have h1 := hcCmp.2.2.2.2.2.2.2.2.2.2.1 a y j (hVsEq.symm ▸ hy) ((hInIff a y j hy).1.mpr hIn)
      have hEvC : (fun y' => atlasCoord O.phiY (r1 (p1 a), y') j) =ᶠ[𝓝 y] (fun y' => atlasCoord O.phiY (hc.f (a, y')) j) := by
        have hOpen : IsOpen {y' | y' ∈ O_F.UY a ∧ AtlasInChart O.OY (r1 (p1 a), y') j} :=
          (hAF.1 a).inter ((hAO.2.1 (r1 (p1 a)) j).1)
        filter_upwards [hOpen.mem_nhds ⟨hy, hIn⟩] with y' hy'
        exact ((hInIff a y' j hy'.1).2 ((hInIff a y' j hy'.1).1.mpr hy'.2)).symm
      refine ⟨h1.1, fun w => ?_⟩
      change O.alphaY j (atlasCoord O.phiY (r1 (p1 a), y) j) (fderiv ℂ (fun y' => atlasCoord O.phiY (r1 (p1 a), y') j) y w) =
        hc.unit a j y * O_F.alphaY a y w
      rw [hEvC.fderiv_eq, ← (hInIff a y j hy).2 ((hInIff a y j hy).1.mpr hIn)]; exact h1.2 w,
    fun a1 a2 j1 j2 y1 y2 hy1 hy2 hS hIn1 hIn2 => by
      have h1 := hcCmp.2.2.2.2.2.2.2.2.2.2.2.1 a1 a2 j1 j2 y1 y2 (hVsEq.symm ▸ hy1) (hVsEq.symm ▸ hy2) hS
        ((hInIff a1 y1 j1 hy1).1.mpr hIn1) ((hInIff a2 y2 j2 hy2).1.mpr hIn2)
      have hEq := (hInIff a1 y1 j1 hy1).2 ((hInIff a1 y1 j1 hy1).1.mpr hIn1)
      simpa [h_fromF, opToCalibratedAffine, hEq] using h1,
    by filter_upwards [hcCmp.2.2.2.2.2.2.2.2.2.2.2.2] with x ⟨rA, rB, hr⟩
       refine ⟨rA, rB, fun a b z => ⟨(hMapIff _ _).mpr (by dsimp only [h_fromF, opToCalibratedAffine, id_eq]; have h1 := (hr a b z).1; rwa [hcB] at h1), fun i j hi hy hInF hjQ => ?_⟩⟩
       have hInC := (hInIff i _ j hy).1.mpr hInF
       have h2 := (hr a b z).2 i j hi (hVsEq.symm ▸ hy) hInC (by dsimp only [h_fromF, opToCalibratedAffine] at hjQ ⊢; rwa [hcB])
       simpa [h_fromF, hcB] using h2⟩
private lemma h3b1_comp_to
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    {Λ : ℂ} {ι α β : Type} [Fintype α] [Fintype β]
    (O : IndependentOperatorTuple ι) (O_M : IndependentOperatorTuple α) (O_F : IndependentOperatorTuple β)
    (r1 : α → ι) (p2 : β → α) (x2 : MPt)
    (h_to1 : CalibratedAffineHom ι α) (h_to2 : CalibratedAffineHom α β)
    (hO : IsIndependentOperatorObjectV2 Λ O) (hOM : IsIndependentOperatorObjectV2 Λ O_M)
    (hOF : IsIndependentOperatorObjectV2 Λ O_F)
    (hR1 : IsOpFiniteRefinementV2 O O_M r1) (hR2 : IsOpFiniteRefinementV2 O_M O_F p2)
    (hNear1 : h4IsOpRefinementNear O O_M r1 x2)
    (hT1b : h_to1.base = id) (hT1t : h_to1.Vtgt = O_M.UY) (hT1i : h_to1.fInv = fun p => (r1 p.1, p.2))
    (hT1c : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O_M) h_to1)
    (hT1cov : ∀ a b z j, AtlasInChart O.OY (O.Q x2 a b z) j → atlasCoord O.phiY (O.Q x2 a b z) j ∈ h_to1.Vsrc j)
    (hT2b : h_to2.base = id) (hT2t : h_to2.Vtgt = O_F.UY) (hT2i : h_to2.fInv = fun p => (p2 p.1, p.2))
    (hT2c : IsCalibratedAffineComparison (opToCalibratedAffine O_M) (opToCalibratedAffine O_F) h_to2)
    (hT2cov : ∀ a b z j, AtlasInChart O_M.OY (O_M.Q x2 a b z) j → atlasCoord O_M.phiY (O_M.Q x2 a b z) j ∈ h_to2.Vsrc j) :
    ∃ h_toF : CalibratedAffineHom ι β,
      h_toF.base = id ∧ h_toF.Vtgt = O_F.UY ∧ h_toF.fInv = (fun p => (r1 (p2 p.1), p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O_F) h_toF ∧
      (∀ a b z j, AtlasInChart O.OY (O.Q x2 a b z) j → atlasCoord O.phiY (O.Q x2 a b z) j ∈ h_toF.Vsrc j) := by
  have hAO := h3b1_at hO; have hAM := h3b1_at hOM; have hAF := h3b1_at hOF
  let hc := h4CompAffHom (opToCalibratedAffine O_M) h_to1 h_to2
  have hcB : hc.base = id := by funext u; simp [hc, h4CompAffHom, hT1b, hT2b]
  have hInvSky1 : ∀ a b z, ∃ a' b' z', AtlasMapsTo O_M.OY O_M.phiY O.OY O.phiY h_to1.Vtgt h_to1.fInv
      (O_M.Q 0 a b z) (O.Q 0 a' b' z') := fun a b z => by
    rcases (hR1.2.2.2.2.1.self_of_nhds a b z).1 with ⟨k, hk, hS⟩
    have hwU : atlasCoord O_M.phiY (O_M.Q 0 a b z) k ∈ O_M.UY k := (hAM.2.1 k _).2 (hAM.2.2.2.2.1 _ k hk)
    exact ⟨a, b, z, (k, atlasCoord O_M.phiY (O_M.Q 0 a b z) k), h3b1_in_coord hk, hT1t.symm ▸ hwU, by rw [hT1i]; exact hS⟩
  have hInvSky2 : ∀ a b z, ∃ a' b' z', AtlasMapsTo O_F.OY O_F.phiY O_M.OY O_M.phiY h_to2.Vtgt h_to2.fInv
      (O_F.Q 0 a b z) (O_M.Q 0 a' b' z') := fun a b z => by
    rcases (hR2.2.2.2.2.1.self_of_nhds a b z).1 with ⟨k, hk, hS⟩
    have hwU : atlasCoord O_F.phiY (O_F.Q 0 a b z) k ∈ O_F.UY k := (hAF.2.1 k _).2 (hAF.2.2.2.2.1 _ k hk)
    exact ⟨a, b, z, (k, atlasCoord O_F.phiY (O_F.Q 0 a b z) k), h3b1_in_coord hk, hT2t.symm ▸ hwU, by rw [hT2i]; exact hS⟩
  have hcCmp : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O_F) hc :=
    h3b1_arrow_to_cmp hcB (hAffGerm.2.2.2.1.2.2.1 (h3b1_cal hO) (h3b1_cal hOM) (h3b1_cal hOF) hT1b hT1c
      (h3b1_cmp_to_arrow hT2c) hInvSky1 (by rw [hT2b]; exact hInvSky2)).1
  have hVtEq : hc.Vtgt = O_F.UY := by
    funext b; ext w; constructor
    · intro hw; exact hT2t ▸ hw.1
    · intro hw
      have hwM : w ∈ O_M.UY (p2 b) := (hR2.1 b).2.1 hw
      have hRefM := h3b1_same_refl hAM (p := (p2 b, w)) hwM
      exact ⟨hT2t.symm ▸ hw, p2 b, by rw [hT2i]; exact hRefM.1,
        by rw [hT2i, hT1t]; change O_M.phiY (p2 b) (p2 b) w ∈ O_M.UY (p2 b); rw [hRefM.2]; exact hwM⟩
  have hInvSame : ∀ b, ∀ w ∈ O_F.UY b, AtlasSame O.OY O.phiY (hc.fInv (b, w)) (r1 (p2 b), w) := by
    intro b w hw
    have hwC : w ∈ hc.Vtgt b := hVtEq.symm ▸ hw
    have hEx : ∃ j, AtlasInChart (opToCalibratedAffine O_M).O (h_to2.fInv (b, w)) j ∧
        atlasCoord (opToCalibratedAffine O_M).phi (h_to2.fInv (b, w)) j ∈ h_to1.Vtgt j := hwC.2
    have hfi : hc.fInv (b, w) = h_to1.fInv (hEx.choose, atlasCoord O_M.phiY (h_to2.fInv (b, w)) hEx.choose) := by
      dsimp only [hc, h4CompAffHom]; split_ifs; rfl
    have hIn : AtlasInChart O_M.OY (p2 b, w) hEx.choose :=
      Eq.mp (congrArg (fun x => AtlasInChart O_M.OY x hEx.choose) (congrFun hT2i (b, w))) hEx.choose_spec.1
    have hC1 : atlasCoord O_M.phiY (h_to2.fInv (b, w)) hEx.choose = O_M.phiY (p2 b) hEx.choose w :=
      congrArg (fun x => atlasCoord O_M.phiY x hEx.choose) (congrFun hT2i (b, w))
    have hfi' : hc.fInv (b, w) = (r1 hEx.choose, O_M.phiY (p2 b) hEx.choose w) := by
      rw [hfi, hT1i]; exact congrArg (fun z => (r1 hEx.choose, z)) hC1
    rw [hfi']
    exact h3b1_same_symm hAO ⟨(hR1.2.1 (p2 b) hEx.choose).1 hIn, (hR1.2.2.2.2.2.2.1 (p2 b) hEx.choose w hIn).1.symm⟩
  let h_toF : CalibratedAffineHom ι β := { hc with base := id, Vtgt := O_F.UY, fInv := fun p => (r1 (p2 p.1), p.2) }
  have hInvIff : ∀ p q, AtlasMapsTo O_F.OY O_F.phiY O.OY O.phiY h_toF.Vtgt h_toF.fInv p q ↔
      AtlasMapsTo O_F.OY O_F.phiY O.OY O.phiY hc.Vtgt hc.fInv p q := fun p q => by
    constructor
    · rintro ⟨⟨b, w⟩, h1, h2, h3⟩; exact ⟨(b, w), h1, hVtEq.symm ▸ h2, h3b1_same_trans hAO (hInvSame b w h2) h3⟩
    · rintro ⟨⟨b, w⟩, h1, h2, h3⟩; have hw : w ∈ O_F.UY b := hVtEq ▸ h2
      exact ⟨(b, w), h1, hw, h3b1_same_trans hAO (h3b1_same_symm hAO (hInvSame b w hw)) h3⟩
  have hCmpF : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O_F) h_toF := by
    refine ⟨analyticAt_id, rfl, hasFDerivAt_id 0, hcCmp.2.2.2.1,
      by show IsAtlasNbhd (opToCalibratedAffine O_F).U O_F.OY O_F.phiY O_F.UY _; rw [← hVtEq]; exact hcCmp.2.2.2.2.1,
      hcCmp.2.2.2.2.2.1,
      ⟨fun ⟨b1, w1⟩ ⟨b2, w2⟩ hw1 hw2 hS =>
          h3b1_same_trans hAO (h3b1_same_symm hAO (hInvSame b1 w1 hw1))
            (h3b1_same_trans hAO (hcCmp.2.2.2.2.2.2.1.1 (b1, w1) (b2, w2) (hVtEq.symm ▸ hw1) (hVtEq.symm ▸ hw2) hS)
              (hInvSame b2 w2 hw2)),
        fun ⟨b, w⟩ hw => by
          rcases hcCmp.2.2.2.2.2.2.1.2 (b, w) (hVtEq.symm ▸ hw) with ⟨j, hjEv, hjD⟩
          have hEv : ∀ᶠ w' in 𝓝 w, w' ∈ O_F.UY b := (hAF.1 b).mem_nhds hw
          refine ⟨j, by filter_upwards [hjEv, hEv] with w' h1 h2; exact (h3b1_same_trans hAO (h3b1_same_symm hAO (hInvSame b w' h2)) (h3b1_in_coord h1)).1,
            hjD.congr_of_eventuallyEq (by filter_upwards [hjEv, hEv] with w' h1 h2; exact (h3b1_same_trans hAO (h3b1_same_symm hAO (hInvSame b w' h2)) (h3b1_in_coord h1)).2)⟩⟩,
      fun p q hM => (hInvIff q p).mpr (hcCmp.2.2.2.2.2.2.2.1 p q hM),
      fun p q hM => hcCmp.2.2.2.2.2.2.2.2.1 p q ((hInvIff q p).mp hM),
      hcCmp.2.2.2.2.2.2.2.2.2.1, hcCmp.2.2.2.2.2.2.2.2.2.2.1, hcCmp.2.2.2.2.2.2.2.2.2.2.2.1,
      by simpa [h_toF, hcB] using hcCmp.2.2.2.2.2.2.2.2.2.2.2.2⟩
  refine ⟨h_toF, rfl, rfl, rfl, hCmpF, fun a b z j hj => ?_⟩
  have hy1 : atlasCoord O.phiY (O.Q x2 a b z) j ∈ h_to1.Vsrc j := hT1cov a b z j hj
  rcases ((hNear1.self_of_nhds).1 a b z).1 with ⟨k, hkIn, hkS⟩
  have hwkU : atlasCoord O_M.phiY (O_M.Q x2 a b z) k ∈ O_M.UY k := (hAM.2.1 k _).2 (hAM.2.2.2.2.1 _ k hkIn)
  have hMapInv : AtlasMapsTo O_M.OY O_M.phiY O.OY O.phiY h_to1.Vtgt h_to1.fInv
      (O_M.Q x2 a b z) (j, atlasCoord O.phiY (O.Q x2 a b z) j) :=
    ⟨(k, atlasCoord O_M.phiY (O_M.Q x2 a b z) k), h3b1_in_coord hkIn, hT1t.symm ▸ hwkU,
      by rw [hT1i]; exact h3b1_same_trans hAO hkS (h3b1_in_coord hj)⟩
  rcases hT1c.2.2.2.2.2.2.2.2.1 _ _ hMapInv with ⟨p0, hp0S, hp0V, hp0F⟩
  have hF1 : AtlasSame O_M.OY O_M.phiY (h_to1.f (j, atlasCoord O.phiY (O.Q x2 a b z) j)) (k, atlasCoord O_M.phiY (O_M.Q x2 a b z) k) :=
    h3b1_same_trans hAM (hT1c.2.2.2.2.2.1.1 _ p0 hy1 hp0V hp0S) (h3b1_same_trans hAM hp0F (h3b1_in_coord hkIn))
  exact ⟨hy1, k, hF1.1, by dsimp only [opToCalibratedAffine]; rw [show atlasCoord O_M.phiY (h_to1.f (j, atlasCoord O.phiY (O.Q x2 a b z) j)) k = _ from hF1.2]; exact hT2cov a b z k hkIn⟩
private lemma h3b1_to_of_from {Λ : ℂ} {ι α : Type} [Fintype α]
    (O : IndependentOperatorTuple ι) (O' : IndependentOperatorTuple α)
    (r : α → ι) (h_from : CalibratedAffineHom α ι)
    (hO : IsIndependentOperatorObjectV2 Λ O) (hO' : IsIndependentOperatorObjectV2 Λ O')
    (hR : IsOpFiniteRefinementV2 O O' r)
    (hFb : h_from.base = id) (hFs : h_from.Vsrc = O'.UY) (hFf : h_from.f = fun p => (r p.1, p.2))
    (hFc : IsCalibratedAffineComparison (opToCalibratedAffine O') (opToCalibratedAffine O) h_from) :
    ∃ h_to : CalibratedAffineHom ι α,
      h_to.base = id ∧ h_to.Vtgt = O'.UY ∧ h_to.fInv = (fun p => (r p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O') h_to ∧
      (∀ a b z j, AtlasInChart O.OY (O.Q 0 a b z) j →
        atlasCoord O.phiY (O.Q 0 a b z) j ∈ h_to.Vsrc j) := by
  have _ := hFb
  have hCO := h3b1_cal hO; have hCO' := h3b1_cal hO'
  have hA := hCO.1.1; have hA' := hCO'.1.1
  have hSameLift : ∀ {a a' : α} {w w' : P9Pt}, w ∈ O'.UY a → w' ∈ O'.UY a' →
      AtlasSame O.OY O.phiY (r a, w) (r a', w') → AtlasSame O'.OY O'.phiY (a, w) (a', w') := by
    intro a a' w w' hw hw' hS
    have hM1 : AtlasMapsTo O'.OY O'.phiY O.OY O.phiY h_from.Vsrc h_from.f (a, w) (r a, w) :=
      ⟨(a, w), h3b1_same_refl hA' hw, hFs.symm ▸ hw, by rw [hFf]; exact h3b1_same_refl hA ((hR.1 a).2.1 hw)⟩
    have hM2 : AtlasMapsTo O'.OY O'.phiY O.OY O.phiY h_from.Vsrc h_from.f (a', w') (r a, w) :=
      ⟨(a', w'), h3b1_same_refl hA' hw', hFs.symm ▸ hw', by rw [hFf]; exact h3b1_same_symm hA hS⟩
    rcases hFc.2.2.2.2.2.2.2.1 _ _ hM1 with ⟨q1, hq1S, hq1V, hq1I⟩
    rcases hFc.2.2.2.2.2.2.2.1 _ _ hM2 with ⟨q2, hq2S, hq2V, hq2I⟩
    exact h3b1_same_trans hA' (h3b1_same_symm hA' hq1I)
      (h3b1_same_trans hA' (hFc.2.2.2.2.2.2.1.1 q1 q2 hq1V hq2V (h3b1_same_trans hA (h3b1_same_symm hA hq1S) hq2S)) hq2I)
  let a0 : α := ((hR.2.2.2.2.1.self_of_nhds false false (0, 0)).1).choose
  let h_to : CalibratedAffineHom ι α :=
    { base := id
      Vsrc := fun j => ⋃ a : α, {y | y ∈ O.OY j (r a) ∧ O.phiY j (r a) y ∈ O'.UY a}
      Vtgt := O'.UY
      f := fun p =>
        if h : ∃ a : α, p.2 ∈ O.OY p.1 (r a) ∧ O.phiY p.1 (r a) p.2 ∈ O'.UY a then
          (h.choose, O.phiY p.1 (r h.choose) p.2)
        else (a0, p.2)
      fInv := fun p => (r p.1, p.2)
      unit := fun j a => O.cY j (r a)
      shift := fun j a => O.u1Shift j (r a) }
  have hFChar : ∀ j y, y ∈ h_to.Vsrc j → ∀ a : α, y ∈ O.OY j (r a) → O.phiY j (r a) y ∈ O'.UY a →
      AtlasSame O'.OY O'.phiY (h_to.f (j, y)) (a, O.phiY j (r a) y) := by
    intro j y _ a hOja hUja
    have hEx : ∃ k : α, y ∈ O.OY j (r k) ∧ O.phiY j (r k) y ∈ O'.UY k := ⟨a, hOja, hUja⟩
    have hf : h_to.f (j, y) = (hEx.choose, O.phiY j (r hEx.choose) y) := by dsimp only [h_to]; split_ifs; rfl
    rw [hf]
    exact hSameLift hEx.choose_spec.2 hUja
      (h3b1_same_trans hA
        (h3b1_same_symm hA (show AtlasSame O.OY O.phiY (j, y) (r hEx.choose, O.phiY j (r hEx.choose) y) from ⟨hEx.choose_spec.1, rfl⟩))
        (show AtlasSame O.OY O.phiY (j, y) (r a, O.phiY j (r a) y) from ⟨hOja, rfl⟩))
  have hFIn : ∀ j y b, y ∈ h_to.Vsrc j → AtlasInChart O'.OY (h_to.f (j, y)) b →
      y ∈ O.OY j (r b) ∧ atlasCoord O'.phiY (h_to.f (j, y)) b = O.phiY j (r b) y ∧ O.phiY j (r b) y ∈ O'.UY b := by
    intro j y b hy hb
    rcases Set.mem_iUnion.mp hy with ⟨a, hOja, hUja⟩
    have hS' : AtlasSame O'.OY O'.phiY (a, O.phiY j (r a) y) (b, atlasCoord O'.phiY (h_to.f (j, y)) b) :=
      h3b1_same_trans hA' (h3b1_same_symm hA' (hFChar j y hy a hOja hUja)) (h3b1_in_coord hb)
    have hSO : AtlasSame O.OY O.phiY (r a, O.phiY j (r a) y) (r b, atlasCoord O'.phiY (h_to.f (j, y)) b) :=
      ⟨(hR.2.1 a b).1 hS'.1, (hR.2.2.2.2.2.2.1 a b _ hS'.1).1.symm.trans hS'.2⟩
    have hSj : AtlasSame O.OY O.phiY (j, y) (r b, atlasCoord O'.phiY (h_to.f (j, y)) b) :=
      h3b1_same_trans hA (show AtlasSame O.OY O.phiY (j, y) (r a, O.phiY j (r a) y) from ⟨hOja, rfl⟩) hSO
    have hU : atlasCoord O'.phiY (h_to.f (j, y)) b ∈ O'.UY b := (hA'.2.1 b _).2 (hA'.2.2.2.2.1 _ b hb)
    exact ⟨hSj.1, hSj.2.symm, hSj.2 ▸ hU⟩
  have hCov0 : ∀ a b z j, AtlasInChart O.OY (O.Q 0 a b z) j → atlasCoord O.phiY (O.Q 0 a b z) j ∈ h_to.Vsrc j := by
    intro a b z j hj
    rcases (hR.2.2.2.2.1.self_of_nhds a b z).1 with ⟨k, hkIn, hkS⟩
    have hS : AtlasSame O.OY O.phiY (j, atlasCoord O.phiY (O.Q 0 a b z) j) (r k, atlasCoord O'.phiY (O'.Q 0 a b z) k) :=
      h3b1_same_trans hA (h3b1_same_symm hA (h3b1_in_coord hj)) (h3b1_same_symm hA hkS)
    exact Set.mem_iUnion.mpr ⟨k, hS.1, by rw [hS.2]; exact (hA'.2.1 k _).2 (hA'.2.2.2.2.1 _ k hkIn)⟩
  have hVsrcNb : IsAtlasNbhd O.UY O.OY O.phiY h_to.Vsrc {p | ∃ a b z, p = O.Q 0 a b z} :=
    ⟨fun j => ⟨isOpen_iUnion fun a =>
        (hA.2.2.2.1 j (r a)).continuousOn.isOpen_inter_preimage (hA.2.1 j (r a)).1 (hA'.1 a),
      fun _ hy => let ⟨_, h1, _⟩ := Set.mem_iUnion.mp hy; (hA.2.1 j _).2 h1⟩,
     by rintro _ ⟨a, b, z, rfl⟩
        rcases (hR.2.2.2.2.1.self_of_nhds a b z).1 with ⟨k, hkIn, hkS⟩
        have hwU : atlasCoord O'.phiY (O'.Q 0 a b z) k ∈ O'.UY k := (hA'.2.1 k _).2 (hA'.2.2.2.2.1 _ k hkIn)
        have hrr := h3b1_same_refl hA (p := (r k, atlasCoord O'.phiY (O'.Q 0 a b z) k)) ((hR.1 k).2.1 hwU)
        have hrr2 : O.phiY (r k) (r k) (atlasCoord O'.phiY (O'.Q 0 a b z) k) = atlasCoord O'.phiY (O'.Q 0 a b z) k := hrr.2
        exact ⟨(r k, atlasCoord O'.phiY (O'.Q 0 a b z) k), h3b1_same_symm hA hkS,
          Set.mem_iUnion.mpr ⟨k, hrr.1, by rw [hrr2]; exact hwU⟩⟩⟩
  have hMapF : IsAtlasMapOn O.OY O.phiY O'.OY O'.phiY h_to.Vsrc h_to.f := by
    refine ⟨fun ⟨j1, y1⟩ ⟨j2, y2⟩ hy1 hy2 hS => ?_, fun ⟨j, y⟩ hy => ?_⟩
    · rcases Set.mem_iUnion.mp hy1 with ⟨a1, hO1, hU1⟩
      rcases Set.mem_iUnion.mp hy2 with ⟨a2, hO2, hU2⟩
      exact h3b1_same_trans hA' (hFChar j1 y1 hy1 a1 hO1 hU1)
        (h3b1_same_trans hA' (hSameLift hU1 hU2 (h3b1_same_trans hA
          (h3b1_same_symm hA (show AtlasSame O.OY O.phiY (j1, y1) (r a1, O.phiY j1 (r a1) y1) from ⟨hO1, rfl⟩))
          (h3b1_same_trans hA hS (show AtlasSame O.OY O.phiY (j2, y2) (r a2, O.phiY j2 (r a2) y2) from ⟨hO2, rfl⟩))))
          (h3b1_same_symm hA' (hFChar j2 y2 hy2 a2 hO2 hU2)))
    · rcases Set.mem_iUnion.mp hy with ⟨a, hOa, hUa⟩
      have hOp : IsOpen {y' | y' ∈ O.OY j (r a) ∧ O.phiY j (r a) y' ∈ O'.UY a} :=
        (hA.2.2.2.1 j (r a)).continuousOn.isOpen_inter_preimage (hA.2.1 j (r a)).1 (hA'.1 a)
      have hEv : ∀ᶠ y' in 𝓝 y, y' ∈ O.OY j (r a) ∧ O.phiY j (r a) y' ∈ O'.UY a := hOp.mem_nhds ⟨hOa, hUa⟩
      refine ⟨a, by filter_upwards [hEv] with y' hy'; exact (hFChar j y' (Set.mem_iUnion.mpr ⟨a, hy'⟩) a hy'.1 hy'.2).1,
        ((hA.2.2.2.1 j (r a)).differentiableAt ((hA.2.1 j (r a)).1.mem_nhds hOa)).congr_of_eventuallyEq
          (by filter_upwards [hEv] with y' hy'; exact (hFChar j y' (Set.mem_iUnion.mpr ⟨a, hy'⟩) a hy'.1 hy'.2).2)⟩
  have hCmp : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O') h_to := by
    refine ⟨analyticAt_id, rfl, hasFDerivAt_id 0, hVsrcNb,
      by show IsAtlasNbhd (opToCalibratedAffine O').U O'.OY O'.phiY O'.UY _; rw [← hFs]; exact hFc.2.2.2.1,
      hMapF,
      by show IsAtlasMapOn O'.OY O'.phiY O.OY O.phiY O'.UY (fun p => (r p.1, p.2)); rw [← hFs, ← hFf]; exact hFc.2.2.2.2.2.1,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro p q ⟨⟨j, y⟩, hpS, hyV, hFq⟩
      rcases Set.mem_iUnion.mp hyV with ⟨a, hOa, hUa⟩
      exact ⟨(a, O.phiY j (r a) y), h3b1_same_trans hA' (h3b1_same_symm hA' hFq) (hFChar j y hyV a hOa hUa),
        hUa, h3b1_same_trans hA (h3b1_same_symm hA (show AtlasSame O.OY O.phiY (j, y) (r a, O.phiY j (r a) y) from ⟨hOa, rfl⟩)) (h3b1_same_symm hA hpS)⟩
    · rintro p q ⟨⟨a, w⟩, hqS, hwU, hIp⟩
      have hrr := h3b1_same_refl hA (p := (r a, w)) ((hR.1 a).2.1 hwU)
      have hrr2 : O.phiY (r a) (r a) w = w := hrr.2
      have hV : w ∈ h_to.Vsrc (r a) := Set.mem_iUnion.mpr ⟨a, hrr.1, by rw [hrr2]; exact hwU⟩
      exact ⟨(r a, w), h3b1_same_symm hA hIp, hV,
        h3b1_same_trans hA' (hFChar (r a) w hV a hrr.1 (by rw [hrr2]; exact hwU)) (by rw [hrr2]; exact h3b1_same_symm hA' hqS)⟩
    · intro j b
      have hSub : {y | y ∈ h_to.Vsrc j ∧ AtlasInChart O'.OY (h_to.f (j, y)) b} ⊆ O.OY j (r b) :=
        fun _ hy => (hFIn j _ b hy.1 hy.2).1
      exact ⟨(hCO.1.2.1.1.1 j (r b)).mono hSub, (hCO.2.2.2.1.1 j (r b)).mono hSub⟩
    · intro j y b hy hb
      have hIn := hFIn j y b hy hb
      have hNz : O.cY j (r b) y ≠ 0 := by
        intro h0; have h1 := hCO.1.2.1.1.2.2 j (r b) j y hIn.1 (hA.2.2.2.2.1 _ _ hIn.1)
        have hId : O.cY j j y = 1 := hCO.1.2.1.1.2.1 j y ((hA.2.1 _ _).2 hIn.1)
        dsimp only [opToCalibratedAffine] at h1; rw [h0, mul_zero, hId] at h1; exact one_ne_zero h1.symm
      have hOp : IsOpen {y' | y' ∈ O.OY j (r b) ∧ O.phiY j (r b) y' ∈ O'.UY b} :=
        (hA.2.2.2.1 j (r b)).continuousOn.isOpen_inter_preimage (hA.2.1 j (r b)).1 (hA'.1 b)
      have hEv : (fun y' => atlasCoord O'.phiY (h_to.f (j, y')) b) =ᶠ[𝓝 y] (fun y' => O.phiY j (r b) y') := by
        filter_upwards [hOp.mem_nhds ⟨hIn.1, hIn.2.2⟩] with y' hy'
        exact (hFChar j y' (Set.mem_iUnion.mpr ⟨b, hy'⟩) b hy'.1 hy'.2).2
      refine ⟨hNz, fun w => ?_⟩
      change O'.alphaY b (atlasCoord O'.phiY (h_to.f (j, y)) b) (fderiv ℂ (fun y' => atlasCoord O'.phiY (h_to.f (j, y')) b) y w) =
        O.cY j (r b) y * O.alphaY j y w
      rw [hIn.2.1, hEv.fderiv_eq, hR.2.2.2.2.2.2.2.1 b _ hIn.2.2]
      exact hCO.1.2.1.2.2.2.2 j (r b) y hIn.1 w
    · intro i i2 j j2 y y2 hy hy2 hS hIn1 hIn2
      have h1 := hFIn i y j hy hIn1; have h2 := hFIn i2 y2 j2 hy2 hIn2
      have hSj' : AtlasSame O'.OY O'.phiY (j, O.phiY i (r j) y) (j2, O.phiY i2 (r j2) y2) :=
        h3b1_same_trans hA' (h3b1_same_symm hA' (hFChar i y hy j h1.1 h1.2.2))
          (h3b1_same_trans hA' (hMapF.1 (i, y) (i2, y2) hy hy2 hS) (hFChar i2 y2 hy2 j2 h2.1 h2.2.2))
      have hRjj := hR.2.2.2.2.2.2.1 j j2 _ hSj'.1
      have hc1 : O.cY i2 (r j2) y2 * O.cY i i2 y = O.cY i (r j2) y := by
        have := hCO.1.2.1.1.2.2 i i2 (r j2) y hS.1 (by rw [hS.2]; exact h2.1); rwa [hS.2] at this
      have hc2 : O.cY (r j) (r j2) (O.phiY i (r j) y) * O.cY i (r j) y = O.cY i (r j2) y :=
        hCO.1.2.1.1.2.2 i (r j) (r j2) y h1.1 ((hR.2.1 j j2).1 hSj'.1)
      have ha1 : O.u1Shift i (r j2) y = O.u1Shift i2 (r j2) y2 + (O.cY i2 (r j2) y2)⁻¹ * O.u1Shift i i2 y := by
        have := hCO.2.2.2.1.2.2 i i2 (r j2) y hS.1 (by rw [hS.2]; exact h2.1); rwa [hS.2] at this
      have ha2 : O.u1Shift i (r j2) y = O.u1Shift (r j) (r j2) (O.phiY i (r j) y) + (O.cY (r j) (r j2) (O.phiY i (r j) y))⁻¹ * O.u1Shift i (r j) y :=
        hCO.2.2.2.1.2.2 i (r j) (r j2) y h1.1 ((hR.2.1 j j2).1 hSj'.1)
      dsimp only [h_to, opToCalibratedAffine]
      rw [h1.2.1, hRjj.2.1, hRjj.2.2]
      exact ⟨hc1.trans hc2.symm, by linear_combination ha2 - ha1⟩
    · filter_upwards [hR.2.2.2.2.1, hCO.2.2.2.2.1] with x hRx hLx
      refine ⟨fun a z => (a, z), fun b z => (b, z), fun a b z => ⟨?_, fun i j hi hy hInF hj => ?_⟩⟩
      · rcases (hRx a b z).1 with ⟨k, hkIn, hkS⟩
        have hwU : atlasCoord O'.phiY (O'.Q x a b z) k ∈ O'.UY k := (hA'.2.1 k _).2 (hA'.2.2.2.2.1 _ k hkIn)
        have hrr := h3b1_same_refl hA (p := (r k, atlasCoord O'.phiY (O'.Q x a b z) k)) ((hR.1 k).2.1 hwU)
        have hrr2 : O.phiY (r k) (r k) (atlasCoord O'.phiY (O'.Q x a b z) k) = atlasCoord O'.phiY (O'.Q x a b z) k := hrr.2
        have hVk : atlasCoord O'.phiY (O'.Q x a b z) k ∈ h_to.Vsrc (r k) :=
          Set.mem_iUnion.mpr ⟨k, hrr.1, by rw [hrr2]; exact hwU⟩
        exact ⟨(r k, atlasCoord O'.phiY (O'.Q x a b z) k), h3b1_same_symm hA hkS, hVk,
          h3b1_same_trans hA' (hFChar (r k) _ hVk k hrr.1 (by rw [hrr2]; exact hwU))
            (by rw [hrr2]; exact h3b1_same_symm hA' (h3b1_in_coord hkIn))⟩
      · have hRj := (hRx a b z).2 j hj
        dsimp only [h_to, opToCalibratedAffine, id_eq]
        rw [hRj.2]
        exact hLx.2.2.2.1 a b z i (r j) hi (h3b1_same_symm hA hRj.1).1
  exact ⟨h_to, rfl, rfl, rfl, hCmp, hCov0⟩
private lemma h3b1_same_root_comp_at {ι₀ ι κ α β γ : Type} [Fintype κ] [Fintype α] [Fintype β] [Fintype γ]
    {O₀ : IndependentOperatorTuple ι₀} {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ}
    {x2 : MPt} {rA : MPt → ι₀ → H3ModQ → Prop} {rB : MPt → ι → H3ModQ → Prop} {rC : MPt → κ → H3ModQ → Prop}
    {CA : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O₀) (fun _ => x2) rA}
    {CB : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O) (fun _ => x2) rB}
    {CC : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O') (fun _ => x2) rC}
    {old1 : β → α} {old2 : γ → β} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O O' ref)
    (hNear : h4IsOpRefinementNear O O' ref x2)
    (hSame1 : h4SameOriginalRootSliceV1 CA CB old1)
    (hIdx2 : ∀ c, CB.index (old2 c) = ref (CC.index c))
    (hX : ∀ c, x2 ∈ CB.X (old2 c) ∧ CC.V c ⊆ CB.V (old2 c))
    (hStd : ∀ c s, CC.standard c s = CB.standard (old2 c) x2)
    (hSq : ∀ c s q, (CC.line c).frame.relativeSquare (s, q) = (CB.line (old2 c)).frame.relativeSquare (x2, q))
    (hBf : ∀ c s, (CC.line c).frame.baseFrame s = (CB.line (old2 c)).frame.baseFrame x2)
    (hGerm : ∀ c s (hs : s ∈ CC.X c) p (hp : p ∈ h1SymbolCone (CC.V c)),
      ∃ (hs₀ : x2 ∈ CB.X (old2 c)) (hp₀ : p ∈ h1SymbolCone (CB.V (old2 c)))
        (e : H1RootGermV1 O' x2 (CC.index c) p ≃ H1RootGermV1 O x2 (CB.index (old2 c)) p),
        (∀ v, h1GermAngularReadV1 (CC.line c) s hs p hp v =
          h1GermAngularReadV1 (CB.line (old2 c)) x2 hs₀ p hp₀ (e v)) ∧
        (∀ v : H1RootGermRepV1 O' x2 (CC.index c) p,
          ∃ L : OpModDomLiftsInto O x2 (CB.index (old2 c)) v.U v.W,
            e (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, L, v.at_point, v.rep⟩) ∧
        ∀ v : H1RootGermRepV1 O x2 (CB.index (old2 c)) p,
          let U := v.U ∩ O'.UOp (CC.index c)
          let W := v.W ∩ O'.modDom x2 (CC.index c)
          ∃ (L : OpModDomLiftsInto O' x2 (CC.index c) U W) (hW : p ∈ W) (hv : opModIsAnalytic 0 W v.rep.val),
            e.symm (Quot.mk _ v) = Quot.mk _ ⟨U, W, L, hW, ⟨v.rep.val, hv⟩⟩) :
    h4SameOriginalRootSliceV1 CA CC (old1 ∘ old2) := by
  refine ⟨fun c => ⟨(hSame1.1 (old2 c)).1, (hX c).2.trans (hSame1.1 (old2 c)).2⟩,
    fun c s => (hStd c s).trans (hSame1.2.1 (old2 c) x2),
    fun c s q => (hSq c s q).trans (hSame1.2.2.1 (old2 c) x2 q),
    fun c s => (hBf c s).trans (hSame1.2.2.2.1 (old2 c) x2),
    fun c s hs p hp => ?_⟩
  rcases hGerm c s hs p hp with ⟨hsB, hpB, e1, he1R, he1F, he1B⟩
  rcases hSame1.2.2.2.2 (old2 c) x2 hsB p hpB with ⟨hsA, hpA, e2, he2R, he2F, he2B⟩
  refine ⟨hsA, hpA, e1.trans e2, fun v => (he1R v).trans (he2R (e1 v)), fun v => ?_, fun v => ?_⟩
  · rcases he1F v with ⟨L1, hL1⟩
    rcases he2F ⟨v.U, v.W, L1, v.at_point, v.rep⟩ with ⟨L2, hL2⟩
    exact ⟨L2, by simp [hL1, hL2]⟩
  · rcases he2B v with ⟨L2, hW2, hv2, hEq2⟩
    rcases he1B ⟨v.U ∩ O.UOp (CB.index (old2 c)), v.W ∩ O.modDom x2 (CB.index (old2 c)), L2, hW2, ⟨v.rep.val, hv2⟩⟩ with
      ⟨L1, hW1, hv1, hEq1⟩
    have hUeq : (v.U ∩ O.UOp (CB.index (old2 c))) ∩ O'.UOp (CC.index c) = v.U ∩ O'.UOp (CC.index c) := by
      ext q; constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, hIdx2 c ▸ (hRef.1 (CC.index c)).2.2 h2⟩, h2⟩
    have hWeq : (v.W ∩ O.modDom x2 (CB.index (old2 c))) ∩ O'.modDom x2 (CC.index c) = v.W ∩ O'.modDom x2 (CC.index c) := by
      ext q; constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, hIdx2 c ▸ (hNear.self_of_nhds).2.2.1 (CC.index c) h2⟩, h2⟩
    refine ⟨hUeq ▸ hWeq ▸ L1, hWeq ▸ hW1, hWeq ▸ hv1, ?_⟩
    show e1.symm (e2.symm (Quot.mk _ v)) = _
    rw [hEq2, hEq1]
    exact Quot.sound ⟨v.U ∩ O'.UOp (CC.index c), v.W ∩ O'.modDom x2 (CC.index c),
      hUeq ▸ hWeq ▸ L1, hWeq ▸ hW1, hUeq.symm.subset, Subset.rfl, hWeq.symm.subset, Subset.rfl,
      ⟨v.rep.val, hWeq ▸ hv1⟩, ⟨v.rep.val, hWeq ▸ hv1⟩, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl⟩
/-! ### Section 5: Clause (4) — Guarded Moving Refinement Restriction -/
private lemma h3b1_ref_restr_guarded
    (hChosen : T_h_4c2c_chosen_chart_restriction_v1)
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hRefRestr : T_h_4c2c_refinement_restriction_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hh3m1 : T_j_6e_h3m1_moving_domain_restr_and_shadow_v1)
    (hh3m2 : T_j_6e_h3m2_moving_root_reanchor_v1)
    (hh3m3a : T_j_6e_h3m3a_moving_ref_eval_and_iso_v1)
    (hh3m3b : T_j_6e_h3m3b_moving_germ_comp_and_transfer_v1)
    (hh3m3c : T_j_6e_h3m3c_src_id_rooted_transfer_v1)
    (hh3b2 : T_j_6e_h3b2_moving_ref_germ_helpers_v1)
    {Λ : ℂ} {ι₀ κ₀ ι κ α₀ β₀ γ₁ δ₁ : Type}
    [Fintype ι] [Fintype κ] [Fintype α₀] [Fintype β₀] [Fintype γ₁] [Fintype δ₁] {n₂ : ℕ}
    (O₁₀ : IndependentOperatorTuple ι₀) (O₂₀ : IndependentOperatorTuple κ₀)
    (O₁ : IndependentOperatorTuple ι) (O₂ : IndependentOperatorTuple κ)
    (O₂' : IndependentOperatorTuple (Fin n₂)) (b1 : ι → ι₀) (b2 : κ → κ₀) (r2 : Fin n₂ → κ)
    (h_to2 : CalibratedAffineHom κ (Fin n₂))
    (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point)
    (c : OpPhysicalComparison ι κ)
    (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O₁₀ 0)
    (oldT : H4OriginalRootAtEndpointV1 (α := β₀) O₂₀ (c.affHom.base 0))
    {r1c : MPt → ι → H3ModQ → Prop} {r2c : MPt → κ → H3ModQ → Prop}
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ => O₁) (fun _ => (0 : MPt)) r1c)
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := δ₁) (fun _ => O₂) (fun _ => c.affHom.base 0) r2c)
    (hO₁₀ : IsIndependentOperatorObjectV2 Λ O₁₀) (hO₂₀ : IsIndependentOperatorObjectV2 Λ O₂₀)
    (hO₁ : IsIndependentOperatorObjectV2 Λ O₁) (hO₂ : IsIndependentOperatorObjectV2 Λ O₂)
    (hO₂' : IsIndependentOperatorObjectV2 Λ O₂')
    (hR1₀ : IsOpFiniteRefinementV2 O₁₀ O₁ b1) (hR2₀ : IsOpFiniteRefinementV2 O₂₀ O₂ b2)
    (hR2 : IsOpFiniteRefinementV2 O₂ O₂' r2)
    (hSky2₀ : h4HasLocalSkyModuleDataV1 O₂₀ (c.affHom.base 0))
    (hSky2 : h4HasLocalSkyModuleDataV1 O₂ (c.affHom.base 0))
    (hSky2' : h4HasLocalSkyModuleDataV1 O₂' (c.affHom.base 0))
    (hNear2₀ : h4IsOpRefinementNear O₂₀ O₂ b2 (c.affHom.base 0))
    (hNear2 : h4IsOpRefinementNear O₂ O₂' r2 (c.affHom.base 0))
    (hT2b : h_to2.base = id) (hT2t : h_to2.Vtgt = O₂'.UY) (hT2i : h_to2.fInv = fun p => (r2 p.1, p.2))
    (hT2c : IsCalibratedAffineComparison (opToCalibratedAffine O₂) (opToCalibratedAffine O₂') h_to2)
    (hT2cov : ∀ a b z j, AtlasInChart O₂.OY (O₂.Q (c.affHom.base 0) a b z) j →
      atlasCoord O₂.phiY (O₂.Q (c.affHom.base 0) a b z) j ∈ h_to2.Vsrc j)
    (hAncS : j6eRefRootSliceAnchoredTo b1 oldS Cs)
    (hAncT : j6eRefRootSliceAnchoredTo b2 oldT Ct)
    (hc : IsRootedOpPhysicalComparisonV1 O₁ O₂ ρ E φ ψ c Cs Ct) :
    ∃ (mE : ℕ)
      (O₁_E : IndependentOperatorTuple (Fin mE))
      (r1 : Fin mE → ι)
      (h_from1 : CalibratedAffineHom (Fin mE) ι)
      (c_E : OpPhysicalComparison (Fin mE) (Fin n₂))
      (kE1 kE2 : ℕ)
      (Cs_E : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kE1) (fun _ => O₁_E)
        (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁_E.modDom 0 a))
      (Ct_E : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kE2) (fun _ => O₂')
        (fun _ => c.affHom.base 0) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O₂'.modDom (c.affHom.base 0) b))
      (hcE0 : c_E.affHom.base 0 = c.affHom.base 0),
      IsIndependentOperatorObjectV2 Λ O₁_E ∧
      IsOpFiniteRefinementV2 O₁ O₁_E r1 ∧
      h_from1.base = id ∧ h_from1.Vsrc = O₁_E.UY ∧
      h_from1.f = (fun p => (r1 p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O₁_E) (opToCalibratedAffine O₁) h_from1 ∧
      c_E.affHom.base = c.affHom.base ∧
      c_E.spin = c.spin ∧
      (∀ a b, c_E.kOp a b = c.kOp (r1 a) (r2 b)) ∧
      (∀ a1 a2 b1 b2, c_E.TOp a1 a2 b1 b2 = c.TOp (r1 a1) (r1 a2) (r2 b1) (r2 b2)) ∧
      (∀ a b, c_E.FMod a b = c.FMod (r1 a) (r2 b)) ∧
      (∀ a b, opCompDtgt O₁_E O₂' c_E.affHom a b ⊆ opCompDtgt O₁ O₂ c.affHom (r1 a) (r2 b)) ∧
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O₁_E) (opToCalibratedAffine O₂')
        (c_E.affHom, c_E.spin)
        (h4CompAffHom (opToCalibratedAffine O₂) (h4CompAffHom (opToCalibratedAffine O₁) h_from1 c.affHom) h_to2, c.spin) ∧
      j6eRefRootSliceAnchoredTo (b1 ∘ r1) oldS Cs_E ∧
      j6eRefRootSliceAnchoredTo (b2 ∘ r2) oldT Ct_E ∧
      h4RootSliceStandardAtV1 Cs_E ∧ h4RootSliceStandardAtV1 Ct_E ∧
      Cs_E.flat 0 ((false, false), false) f1CalibratedConePt = O₁_E.coneFrame 0 ∧
      Ct_E.flat (c.affHom.base 0) ((false, false), false) f1CalibratedConePt = O₂'.coneFrame (c.affHom.base 0) ∧
      IsRootedOpPhysicalComparisonV1 O₁_E O₂' ρ E φ ψ c_E Cs_E (hcE0.symm ▸ Ct_E) := by
  have hA1 := h3b1_at hO₁; have hA2 := h3b1_at hO₂; have hA2' := h3b1_at hO₂'
  rcases hAncS with ⟨hKeepS, CsA, old1A, hAnc1A, hIdx1A, hFl1A, hSame1A⟩
  rcases hAncT with ⟨hKeepT, CtA, old2A, hAnc2A, hIdx2A, hFl2A, hSame2A⟩
  let x2 := c.affHom.base 0
  let eι := Fintype.equivFin ι
  let m0 : ℕ := Fintype.card ι
  let r0 : Fin m0 → ι := eι.symm
  have hCov0 : h4c2c_chartsCoverSky O₁ 0 r0 (fun a => c.affHom.Vsrc (r0 a)) := fun a b z => by
    rcases (h3b1_sky0 hO₁).choose_spec.2.2.2 0 (mem_of_mem_nhds (h3b1_sky0 hO₁).choose_spec.1) with ⟨_, _, hMod⟩
    rcases hMod.2.2.2.1 a b z with ⟨i, h1, h2, hIn⟩
    exact ⟨eι i, by simpa [r0] using h1, by simpa [r0] using h2, by simpa [r0] using hIn,
      by simpa [r0] using hc.2.2.1 (O₁.modPatch i).1 (O₁.modPatch i).2 (p1p1Coord (a, b) (O₁.modPatch i) z) i hIn⟩
  rcases hChosen Λ ι m0 O₁ r0 (fun a => c.affHom.Vsrc (r0 a)) hO₁
      (fun a => (hc.1.2.2.2.2.1.1 (r0 a)).1) (fun a => (hc.1.2.2.2.2.1.1 (r0 a)).2) hCov0 with ⟨R0⟩
  let O₁_r := R0.object
  have hO1r : IsIndependentOperatorObjectV2 Λ O₁_r := R0.independent
  have hR0 : IsOpFiniteRefinementV2 O₁ O₁_r r0 := R0.finite
  have hA1r := h3b1_at hO1r
  have hStdS : h4RootSliceStandardAtV1 Cs :=
    hCoverAnc.2.2.2.2.2.1 hO₁₀ (h3b1_sky0 hO₁₀) oldS CsA hAnc1A Cs old1A hSame1A
  have hStdT : h4RootSliceStandardAtV1 Ct :=
    hCoverAnc.2.2.2.2.2.1 hO₂₀ hSky2₀ oldT CtA hAnc2A Ct old2A hSame2A
  have hFlS0 : Cs.flat 0 ((false, false), false) f1CalibratedConePt = O₁.coneFrame 0 := by
    rw [hFl1A 0, hAnc1A.2.2.2.1 0, hR1₀.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact oldS.reference
  have hFlT0 : Ct.flat x2 ((false, false), false) f1CalibratedConePt = O₂.coneFrame x2 := by
    rw [hFl2A x2, hAnc2A.2.2.2.1 0, congrFun hR2₀.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x2]; exact oldT.reference
  rcases hRefRestr.2.1 Cs Ct hO₁ hO₂ hO1r hO₂' hR0 hR2 (h3b1_sky0 hO₁) hSky2 (h3b1_sky0 hO1r) hSky2'
      (h3b1_near0 hR0) hNear2 R0.fromBase (R0.fromSrc.trans R0.chart.symm) R0.fromMap R0.backward hT2b hT2t hT2i hT2c hT2cov
      (fun a => (congrFun R0.chart a).le) hStdS hStdT
      (fun a q hq => hKeepS (r0 a) q (((h3b1_near0 hR0).self_of_nhds).2.2.1 a hq))
      (fun b q hq => hKeepT (r2 b) q ((hNear2.self_of_nhds).2.2.1 b hq))
      hFlS0 hFlT0 hc with
    ⟨c_r, γr, δr, fγr, fδr, Cs_r, Ct_r, old1_r, old2_r, hcr0,
      hcrBase, hcrSpin, hcrK, hcrT, hcrF, hcrGerm, hSameSr, hIdxSr, hFlSr,
      hIdxTr, hXTr, hStdTr, hFlTr, hSqTr, hBfTr, hGermTr, hcrRoot⟩
  let _ := fγr; let _ := fδr
  rcases hcrGerm.1 with ⟨_, W, hWn, _, hWm, hWu⟩
  let U_E : Fin m0 → Set P9Pt := fun a => c_r.affHom.Vsrc a ∩ {y ∈ O₁_r.UY a | AtlasIn O₁_r.OY O₁_r.phiY W (a, y)}
  have hUEo : ∀ a, IsOpen (U_E a) := fun a =>
    (hcrRoot.1.2.2.2.2.1.1 a).1.inter (h3b1_atlasIn_open hA1r (fun k => (hWn.1 k).1) a)
  have hUEsub : ∀ a, U_E a ⊆ O₁_r.UY a := fun a _ hy => hy.2.1
  have hCovE : h4c2c_chartsCoverSky O₁_r 0 id U_E := fun a b z => by
    rcases (h3b1_sky0 hO1r).choose_spec.2.2.2 0 (mem_of_mem_nhds (h3b1_sky0 hO1r).choose_spec.1) with ⟨_, _, hMod⟩
    rcases hMod.2.2.2.1 a b z with ⟨u, h1, h2, hIn⟩
    rcases hWn.2 _ ⟨(O₁_r.modPatch u).1, (O₁_r.modPatch u).2, p1p1Coord (a, b) (O₁_r.modPatch u) z, rfl⟩ with ⟨q, hqS, hqW⟩
    exact ⟨u, h1, h2, hIn, hcrRoot.2.2.1 (O₁_r.modPatch u).1 (O₁_r.modPatch u).2 (p1p1Coord (a, b) (O₁_r.modPatch u) z) u hIn,
      (hA1r.2.1 u _).2 (hA1r.2.2.2.2.1 _ u hIn),
      q, h3b1_same_trans hA1r (h3b1_same_symm hA1r (h3b1_in_coord hIn)) hqS, hqW⟩
  rcases hChosen Λ (Fin m0) m0 O₁_r id U_E hO1r hUEo hUEsub hCovE with ⟨RE⟩
  let O₁_E := RE.object
  have hO1E : IsIndependentOperatorObjectV2 Λ O₁_E := RE.independent
  have hRE : IsOpFiniteRefinementV2 O₁_r O₁_E id := RE.finite
  have hR1OE : IsOpFiniteRefinementV2 O₁ O₁_E r0 := hAffGerm.1 hO₁ hO1r hO1E hR0 hRE
  have hA1E := h3b1_at hO1E
  -- Canonical h_from1_E : O₁_E → O₁ via h3b1_comp_from
  rcases h3b1_comp_from hAffGerm O₁ O₁_r O₁_E r0 id R0.fromHom RE.fromHom hO₁ hO1r hO1E hR0 hRE
      R0.fromBase (R0.fromSrc.trans R0.chart.symm) R0.fromMap R0.backward
      RE.fromBase (RE.fromSrc.trans RE.chart.symm) RE.fromMap RE.backward with
    ⟨h_from1E, hFEb, hFEs, hFEf, hFEc⟩
  have hR2id : IsOpFiniteRefinementV2 O₂' O₂' id :=
    ⟨fun _ => ⟨rfl, Subset.rfl, Subset.rfl⟩,
     fun _ _ => ⟨Subset.rfl, Subset.rfl⟩,
     fun _ _ _ => Subset.rfl,
     fun _ _ _ _ => Subset.rfl,
     by
       filter_upwards [(h3b1_cal hO₂').1.2.2.2] with x hSkyx a b z
       have hSelf : AtlasInChart O₂'.OY (O₂'.Q x a b z) (O₂'.Q x a b z).1 :=
         (hSkyx.1 a b z a b z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
       exact ⟨⟨(O₂'.Q x a b z).1, hSelf, h3b1_same_symm hA2' (h3b1_in_coord hSelf)⟩,
         fun k hk => ⟨h3b1_same_symm hA2' (h3b1_in_coord hk), rfl⟩⟩,
     by
       rcases hO₂'.2.2.2.2.2.2.2.2.1 with ⟨Wph, hWphN, _, hWph⟩
       filter_upwards [hWphN] with x hx a b z t ht
       exact ⟨(hWph x hx a b z t ht).1, (hWph x hx a b z t ht).2.1⟩,
     fun _ _ _ _ => ⟨rfl, rfl, rfl⟩,
     fun _ _ _ => rfl,
     fun _ _ _ _ _ => rfl,
     fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
     fun _ _ _ _ _ _ => rfl,
     Filter.Eventually.of_forall fun _ =>
       ⟨fun _ => Subset.rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
        fun _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩,
     fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl,
     rfl, rfl, rfl, rfl⟩
  have hNear2id : h4IsOpRefinementNear O₂' O₂' id x2 := by
    rcases hSky2' with ⟨Ws, hWsn, _, _, hWs⟩
    filter_upwards [hWsn] with x hx
    have hWx := hWs x hx
    exact ⟨fun a b z =>
      let hSelf : AtlasInChart O₂'.OY (O₂'.Q x a b z) (O₂'.Q x a b z).1 :=
        (hWx.1.1 a b z a b z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
      ⟨⟨(O₂'.Q x a b z).1, hSelf, h3b1_same_symm hA2' (h3b1_in_coord hSelf)⟩,
        fun k hk => ⟨h3b1_same_symm hA2' (h3b1_in_coord hk), rfl⟩⟩,
      fun a b z t ht => ⟨(hWx.2.1 a b z t ht).1, (hWx.2.1 a b z t ht).2.1⟩,
      fun _ => Subset.rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
      fun _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
  let h_to2_id : CalibratedAffineHom (Fin n₂) (Fin n₂) := idCalibratedAffineHom (opToCalibratedAffine O₂')
  have hTidb : h_to2_id.base = id := rfl
  have hTidt : h_to2_id.Vtgt = O₂'.UY := rfl
  have hTidi : h_to2_id.fInv = fun p => (id p.1, p.2) := rfl
  have hTidc : IsCalibratedAffineComparison (opToCalibratedAffine O₂') (opToCalibratedAffine O₂') h_to2_id :=
    h3b1_id_cmp hO₂'
  have hTidcov : ∀ a b z j, AtlasInChart O₂'.OY (O₂'.Q x2 a b z) j →
      atlasCoord O₂'.phiY (O₂'.Q x2 a b z) j ∈ h_to2_id.Vsrc j :=
    fun _ _ _ j hj => (hA2'.2.1 j _).2 (hA2'.2.2.2.2.1 _ j hj)
  have hCrInvSky : ∀ a b z, ∃ a' b' z', AtlasMapsTo O₂'.OY O₂'.phiY O₁_r.OY O₁_r.phiY
      c_r.affHom.Vtgt c_r.affHom.fInv (O₂'.Q (c_r.affHom.base 0) a b z) (O₁_r.Q 0 a' b' z') := by
    intro a b z
    rcases hcrRoot.2.2.2.2.2.2.2.2.2.2 with ⟨cover, hCov, _⟩
    rcases hCov a b z with ⟨R, _, w, hP1, hWin⟩
    rcases hcrRoot.1.2.2.2.2.2.2.2.2.1 _ _ (R.P.spec.2.2.2.2.2.2.2.1 ![w.1, w.2] (R.in_parent hWin)).2.2 with
      ⟨q0, hq0S, hq0V, hq0I⟩
    have hP1S := ((hcr0.symm ▸ hSky2').choose_spec.2.2.2 (c_r.affHom.base 0)
      (mem_of_mem_nhds (hcr0.symm ▸ hSky2').choose_spec.1)).1.1
      a b z (O₂'.modPatch R.P.j).1 (O₂'.modPatch R.P.j).2 w hP1
    exact ⟨(O₁_r.modPatch R.P.i).1, (O₁_r.modPatch R.P.i).2,
      (R.P.angle ![w.1, w.2] 0, R.P.angle ![w.1, w.2] 1),
      q0, h3b1_same_trans hA2' hP1S hq0S, hq0V, hq0I⟩
  rcases hAffGerm.2.2.2.2.2.2 hO1r hO₂' hO1E hO₂' hRE hR2id (hcr0.symm ▸ hSky2') (h3b1_sky0 hO1E) (hcr0.symm ▸ hSky2')
      (h3b1_near0 hRE) (hcr0.symm ▸ hNear2id) RE.fromBase (RE.fromSrc.trans RE.chart.symm) RE.fromMap RE.backward
      hTidb hTidt hTidi hTidc (hcr0.symm ▸ hTidcov) hcrRoot.1 hcrRoot.2.2.1
      (fun a b z j hj => (hcrRoot.2.2.2.1 a b z j hj).1) hCrInvSky with
    ⟨hE, hEb, hEVs, hEVt, _, hEfInv, hEMaps, hEunit, hEArr, hECovS, hECovT, hEGerm⟩
  have hSameS_E_raw : h4SameOriginalRootSliceV1 CsA Cs_r (old1A ∘ old1_r) :=
    hCoverAnc.2.2.2.2.2.2.1 hR0 (h3b1_near0 hR0) hIdxSr hSame1A hSameSr
  have hSameT_E_raw : h4SameOriginalRootSliceV1 CtA Ct_r (old2A ∘ old2_r) :=
    h3b1_same_root_comp_at hR2 hNear2 hSame2A hIdxTr hXTr hStdTr hSqTr hBfTr hGermTr
  have hStdSr : h4RootSliceStandardAtV1 Cs_r :=
    hCoverAnc.2.2.2.2.2.1 hO₁₀ (h3b1_sky0 hO₁₀) oldS CsA hAnc1A Cs_r (old1A ∘ old1_r) hSameS_E_raw
  have hStdTr' : h4RootSliceStandardAtV1 Ct_r :=
    hCoverAnc.2.2.2.2.2.1 hO₂₀ hSky2₀ oldT CtA hAnc2A Ct_r (old2A ∘ old2_r) hSameT_E_raw
  have hFlSr0 : Cs_r.flat 0 ((false, false), false) f1CalibratedConePt = O₁_r.coneFrame 0 := by
    rw [hFlSr 0, hFlS0, congrFun hR0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 0]
  have hFlTr0 : Ct_r.flat x2 ((false, false), false) f1CalibratedConePt = O₂'.coneFrame x2 := by
    rw [hFlTr x2, hFlT0, congrFun hR2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x2]
  have hStdTr_cr : h4RootSliceStandardAtV1 (hcr0.symm ▸ Ct_r) := by
    have hCast : ∀ {y : MPt} (hy : y = c.affHom.base 0), h4RootSliceStandardAtV1 (hy.symm ▸ Ct_r) := by
      intro y hy; subst hy; exact hStdTr'
    exact hCast hcr0
  have hFlTr_cr : (hcr0.symm ▸ Ct_r).flat (c_r.affHom.base 0) ((false, false), false) f1CalibratedConePt =
      O₂'.coneFrame (c_r.affHom.base 0) := by
    have hCast : ∀ {y : MPt} (hy : y = c.affHom.base 0),
        (hy.symm ▸ Ct_r).flat y ((false, false), false) f1CalibratedConePt = O₂'.coneFrame y := by
      intro y hy; subst hy; exact hFlTr0
    exact hCast hcr0
  rcases hRefRestr.2.1 Cs_r (hcr0.symm ▸ Ct_r) hO1r hO₂' hO1E hO₂' hRE hR2id
      (h3b1_sky0 hO1r) (hcr0.symm ▸ hSky2') (h3b1_sky0 hO1E) (hcr0.symm ▸ hSky2')
      (h3b1_near0 hRE) (hcr0.symm ▸ hNear2id) RE.fromBase (RE.fromSrc.trans RE.chart.symm) RE.fromMap RE.backward
      hTidb hTidt hTidi hTidc (hcr0.symm ▸ hTidcov)
      (fun a => (congrFun RE.chart a).le.trans Set.inter_subset_left) hStdSr hStdTr_cr
      (fun a q hq => ((h3b1_near0 hRE).self_of_nhds).2.2.1 a hq)
      (fun b q hq => by simpa [hcr0] using hq) hFlSr0 hFlTr_cr hcrRoot with
    ⟨c_ref0, γe, δe, fγe, fδe, Cs_e0, Ct_e0, old1_e0, old2_e0, hce0,
      hceBase, hceSpin, hceK, hceT, hceF, hceGerm, hSameSe0, hIdxSe0, hFlSe0,
      hIdxTe0, hXTe0, hStdTe0, hFlTe0, hSqTe0, hBfTe0, hGermTe0, hceRoot⟩
  let _ := fγe; let _ := fδe
  have hSameSe : h4SameOriginalRootSliceV1 CsA Cs_e0 ((old1A ∘ old1_r) ∘ old1_e0) :=
    hCoverAnc.2.2.2.2.2.2.1 hRE (h3b1_near0 hRE) hIdxSe0 hSameS_E_raw hSameSe0
  have hce0' : c_ref0.affHom.base 0 = c.affHom.base 0 := hce0.trans hcr0
  have hReanchor : ∀ {y : MPt} (hy : y = c.affHom.base 0)
      (Ct_e : H1SlitProjectiveCalibrationAtlasV1 (α := δe) (fun _ : MPt => O₂') (fun _ => y)
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O₂'.modDom y b))
      (hce : c_ref0.affHom.base 0 = y),
      (∀ b, (hy.symm ▸ Ct_r).index (old2_e0 b) = id (Ct_e.index b)) →
      (∀ b, y ∈ (hy.symm ▸ Ct_r).X (old2_e0 b) ∧ Ct_e.V b ⊆ (hy.symm ▸ Ct_r).V (old2_e0 b)) →
      (∀ b s, Ct_e.standard b s = (hy.symm ▸ Ct_r).standard (old2_e0 b) y) →
      (∀ s, Ct_e.flat s = (hy.symm ▸ Ct_r).flat y) →
      (∀ b s q, (Ct_e.line b).frame.relativeSquare (s, q) = ((hy.symm ▸ Ct_r).line (old2_e0 b)).frame.relativeSquare (y, q)) →
      (∀ b s, (Ct_e.line b).frame.baseFrame s = ((hy.symm ▸ Ct_r).line (old2_e0 b)).frame.baseFrame y) →
      (∀ b s (hs : s ∈ Ct_e.X b) p (hp : p ∈ h1SymbolCone (Ct_e.V b)),
        ∃ (hs₀ : y ∈ (hy.symm ▸ Ct_r).X (old2_e0 b)) (hp₀ : p ∈ h1SymbolCone ((hy.symm ▸ Ct_r).V (old2_e0 b)))
          (e : H1RootGermV1 O₂' y (Ct_e.index b) p ≃ H1RootGermV1 O₂' y ((hy.symm ▸ Ct_r).index (old2_e0 b)) p),
          (∀ v, h1GermAngularReadV1 (Ct_e.line b) s hs p hp v =
            h1GermAngularReadV1 ((hy.symm ▸ Ct_r).line (old2_e0 b)) y hs₀ p hp₀ (e v)) ∧
          (∀ v : H1RootGermRepV1 O₂' y (Ct_e.index b) p,
            ∃ L : OpModDomLiftsInto O₂' y ((hy.symm ▸ Ct_r).index (old2_e0 b)) v.U v.W,
              e (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, L, v.at_point, v.rep⟩) ∧
          ∀ v : H1RootGermRepV1 O₂' y ((hy.symm ▸ Ct_r).index (old2_e0 b)) p,
            let U := v.U ∩ O₂'.UOp (Ct_e.index b)
            let W := v.W ∩ O₂'.modDom y (Ct_e.index b)
            ∃ (L : OpModDomLiftsInto O₂' y (Ct_e.index b) U W) (hW : p ∈ W) (hv : opModIsAnalytic 0 W v.rep.val),
              e.symm (Quot.mk _ v) = Quot.mk _ ⟨U, W, L, hW, ⟨v.rep.val, hv⟩⟩) →
      IsRootedOpPhysicalComparisonV1 O₁_E O₂' ρ E φ ψ c_ref0 Cs_e0 (hce.symm ▸ Ct_e) →
      ∃ (kE1 kE2 : ℕ)
        (Cs_E : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kE1) (fun _ : MPt => O₁_E)
          (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁_E.modDom 0 a))
        (Ct_E : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kE2) (fun _ : MPt => O₂')
          (fun _ => c.affHom.base 0) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O₂'.modDom (c.affHom.base 0) b)),
        j6eRefRootSliceAnchoredTo (b1 ∘ r0) oldS Cs_E ∧ j6eRefRootSliceAnchoredTo (b2 ∘ r2) oldT Ct_E ∧
        h4RootSliceStandardAtV1 Cs_E ∧ h4RootSliceStandardAtV1 Ct_E ∧
        IsRootedOpPhysicalComparisonV1 O₁_E O₂' ρ E φ ψ c_ref0 Cs_E ((hce.trans hy).symm ▸ Ct_E) := by
    rintro _ rfl Ct_e hce hI hX hSt hFl hSq hBf hG hRoot
    have hSameTe : h4SameOriginalRootSliceV1 CtA Ct_e (old2A ∘ (old2_r ∘ old2_e0)) := by
      refine h3b1_same_root_comp_at hR2 hNear2 hSame2A (fun b => by dsimp [Function.comp]; rw [hIdxTr, hI b]; rfl)
        (fun b => ⟨(hXTr (old2_e0 b)).1, (hX b).2.trans (hXTr (old2_e0 b)).2⟩)
        (fun b s => (hSt b s).trans (hStdTr (old2_e0 b) (c.affHom.base 0)))
        (fun b s q => (hSq b s q).trans (hSqTr (old2_e0 b) (c.affHom.base 0) q))
        (fun b s => (hBf b s).trans (hBfTr (old2_e0 b) (c.affHom.base 0))) (fun b s hs p hp => ?_)
      rcases hG b s hs p hp with ⟨hs1, hp1, e1, he1R, he1F, he1B⟩
      rcases hGermTr (old2_e0 b) (c.affHom.base 0) hs1 p hp1 with ⟨hs2, hp2, e2, he2R, he2F, he2B⟩
      refine ⟨hs2, hp2, e1.trans e2, fun v => (he1R v).trans (he2R (e1 v)), fun v => ?_, fun v => ?_⟩
      · rcases he1F v with ⟨L1, hL1⟩; rcases he2F ⟨v.U, v.W, L1, v.at_point, v.rep⟩ with ⟨L2, hL2⟩
        exact ⟨L2, by simp [hL1, hL2]⟩
      · rcases he2B v with ⟨L2, hW2, hv2, hEq2⟩
        rcases he1B ⟨v.U ∩ O₂'.UOp (Ct_r.index (old2_e0 b)), v.W ∩ O₂'.modDom (c.affHom.base 0) (Ct_r.index (old2_e0 b)), L2, hW2, ⟨v.rep.val, hv2⟩⟩ with
          ⟨L1, hW1, hv1, hEq1⟩
        have hIeq : Ct_r.index (old2_e0 b) = Ct_e.index b := hI b
        have hUeq : (v.U ∩ O₂'.UOp (Ct_r.index (old2_e0 b))) ∩ O₂'.UOp (Ct_e.index b) = v.U ∩ O₂'.UOp (Ct_e.index b) := by
          rw [hIeq, Set.inter_assoc, Set.inter_self]
        have hWeq : (v.W ∩ O₂'.modDom (c.affHom.base 0) (Ct_r.index (old2_e0 b))) ∩ O₂'.modDom (c.affHom.base 0) (Ct_e.index b) = v.W ∩ O₂'.modDom (c.affHom.base 0) (Ct_e.index b) := by
          rw [hIeq, Set.inter_assoc, Set.inter_self]
        refine ⟨hUeq ▸ hWeq ▸ L1, hWeq ▸ hW1, hWeq ▸ hv1, ?_⟩
        show e1.symm (e2.symm (Quot.mk _ v)) = _; rw [hEq2, hEq1]
        exact Quot.sound ⟨v.U ∩ O₂'.UOp (Ct_e.index b), v.W ∩ O₂'.modDom (c.affHom.base 0) (Ct_e.index b),
          hUeq ▸ hWeq ▸ L1, hWeq ▸ hW1, hUeq.symm.subset, Subset.rfl, hWeq.symm.subset, Subset.rfl,
          ⟨v.rep.val, hWeq ▸ hv1⟩, ⟨v.rep.val, hWeq ▸ hv1⟩, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl⟩
    let rt0 : MPt → Fin n₂ → H3ModQ → Prop := fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O₂'.modDom (c.affHom.base 0) b
    have hr0 : (fun (_ : MPt) b q => ((q 0, q 1), (1 : ℂ)) ∈ O₂'.modDom (c_ref0.affHom.base 0) b) = rt0 := by
      dsimp only [rt0]; rw [hce]
    have hCastRoot : IsRootedOpPhysicalComparisonV1 O₁_E O₂' ρ E φ ψ c_ref0 Cs_e0
        (@Eq.rec MPt (c.affHom.base 0)
          (fun z _ => H1SlitProjectiveCalibrationAtlasV1 (α := δe) (fun _ => O₂') (fun _ => z) rt0) Ct_e (c_ref0.affHom.base 0) hce.symm) := by
      have hC1 : ∀ {r1 r2 : MPt → Fin n₂ → H3ModQ → Prop} (hr : r1 = r2)
          (C0 : H1SlitProjectiveCalibrationAtlasV1 (α := δe) (fun _ => O₂') (fun _ => c_ref0.affHom.base 0) r1),
          IsRootedOpPhysicalComparisonV1 O₁_E O₂' ρ E φ ψ c_ref0 Cs_e0 C0 →
          IsRootedOpPhysicalComparisonV1 O₁_E O₂' ρ E φ ψ c_ref0 Cs_e0 (hr ▸ C0) := by rintro _ _ rfl _ h; exact h
      have hC2 : ∀ {z : MPt} (hz : z = c.affHom.base 0)
          (hr : (fun (_ : MPt) b q => ((q 0, q 1), (1 : ℂ)) ∈ O₂'.modDom z b) = rt0),
          hr ▸ (hz.symm ▸ Ct_e) = @Eq.rec MPt (c.affHom.base 0)
            (fun t _ => H1SlitProjectiveCalibrationAtlasV1 (α := δe) (fun _ => O₂') (fun _ => t) rt0) Ct_e z hz.symm := by
        rintro _ rfl _; rfl
      exact hC2 hce hr0 ▸ hC1 hr0 (hce.symm ▸ Ct_e) hRoot
    exact hh3m2.2 Λ O₁₀ O₂₀ O₁_E O₂' (b1 ∘ r0) (b2 ∘ r2) b1 b2 ρ E φ ψ (c.affHom.base 0) c_ref0 oldS oldT CsA CtA
      Cs_e0 Ct_e ((old1A ∘ old1_r) ∘ old1_e0) ((old2A ∘ old2_r) ∘ old2_e0) hce
      hO₁₀ hO₂₀ hO1E hO₂' (hAffGerm.1 hO₁₀ hO₁ hO1E hR1₀ hR1OE) (hAffGerm.1 hO₂₀ hO₂ hO₂' hR2₀ hR2)
      hSky2₀ hSky2' (hh3b2.2.2.2.1 hO₂ hR2 hNear2₀ hNear2) hAnc1A hAnc2A
      (fun a => by dsimp [Function.comp]; rw [hIdx1A, hIdxSr, hIdxSe0]; rfl)
      (fun b => by dsimp [Function.comp]; rw [hIdx2A, hIdxTr, hI b]; rfl)
      (fun s => by rw [hFlSe0, hFlSr, hFl1A]) (fun s => by rw [hFl s, hFlTr, hFl2A])
      (fun _ _ h => h) (fun _ _ h => h) hSameSe hSameTe hCastRoot
  rcases hReanchor hcr0 Ct_e0 hce0 hIdxTe0 hXTe0 hStdTe0 hFlTe0 hSqTe0 hBfTe0 hGermTe0 hceRoot with
    ⟨kE1, kE2, Cs_E, Ct_E, hAncSE, hAncTE, hStdSE, hStdTE, hcRefRoot⟩
  let c_E1 : OpPhysicalComparison (Fin m0) (Fin n₂) := { c_r with affHom := hE }
  have hE0 : hE.base 0 = c.affHom.base 0 := (congrFun hEb 0).trans hcr0
  let hMidE := h4CompAffHom (opToCalibratedAffine O₁_r) RE.fromHom c_r.affHom
  let hTri := h4CompAffHom (opToCalibratedAffine O₂') hMidE h_to2_id
  have hTriUnitNz : ∀ i y j, y ∈ hTri.Vsrc i → AtlasInChart O₂'.OY (hTri.f (i, y)) j → hTri.unit i j y ≠ 0 := by
    intro i y j ⟨⟨hy1, hEx1⟩, hEx2⟩ hj
    have h1 := (RE.backward.2.2.2.2.2.2.2.2.2.2.1 i y hEx1.choose hy1 hEx1.choose_spec.1).1
    have hM := h3b1_comp_f (opToCalibratedAffine O₁_r) RE.fromHom c_r.affHom (i, y) hEx1
    have h2 := (hcrRoot.1.2.2.2.2.2.2.2.2.2.2.2.1 hEx1.choose _ hEx2.choose hEx1.choose_spec.2 (hM ▸ hEx2.choose_spec.1)).1
    have hR := h3b1_comp_f (opToCalibratedAffine O₂') hMidE h_to2_id (i, y) hEx2
    have h3 := (hTidc.2.2.2.2.2.2.2.2.2.2.1 hEx2.choose _ j hEx2.choose_spec.2 (hR ▸ hj)).1
    rw [h3b1_comp_unit (opToCalibratedAffine O₂') hMidE h_to2_id i j y hEx2,
      h3b1_comp_unit (opToCalibratedAffine O₁_r) RE.fromHom c_r.affHom i hEx2.choose y hEx1]
    exact mul_ne_zero h3 (mul_ne_zero h2 h1)
  have hTriWell : ∀ p q, p.2 ∈ hTri.Vsrc p.1 → q.2 ∈ hTri.Vsrc q.1 →
      AtlasSame O₁_E.OY O₁_E.phiY p q → AtlasSame O₂'.OY O₂'.phiY (hTri.f p) (hTri.f q) := by
    rintro ⟨pa, py⟩ ⟨qa, qy⟩ ⟨⟨hp1, hEx1p⟩, hEx2p⟩ ⟨⟨hq1, hEx1q⟩, hEx2q⟩ hS
    have hMp := h3b1_comp_f (opToCalibratedAffine O₁_r) RE.fromHom c_r.affHom (pa, py) hEx1p
    have hMq := h3b1_comp_f (opToCalibratedAffine O₁_r) RE.fromHom c_r.affHom (qa, qy) hEx1q
    have hRp := h3b1_comp_f (opToCalibratedAffine O₂') hMidE h_to2_id (pa, py) hEx2p
    have hRq := h3b1_comp_f (opToCalibratedAffine O₂') hMidE h_to2_id (qa, qy) hEx2q
    rw [hRp, hRq]
    have hS1 := h3b1_same_trans hA1r (h3b1_same_symm hA1r (h3b1_in_coord hEx1p.choose_spec.1))
      (h3b1_same_trans hA1r (RE.backward.2.2.2.2.2.1.1 (pa, py) (qa, qy) hp1 hq1 hS) (h3b1_in_coord hEx1q.choose_spec.1))
    have hS2 := h3b1_same_trans hA2' (h3b1_same_symm hA2' (h3b1_in_coord hEx2p.choose_spec.1))
      (h3b1_same_trans hA2' (by rw [hMp, hMq]; exact hcrRoot.1.2.2.2.2.2.2.1.1 _ _ hEx1p.choose_spec.2 hEx1q.choose_spec.2 hS1)
        (h3b1_in_coord hEx2q.choose_spec.1))
    exact hTidc.2.2.2.2.2.1.1 _ _ hEx2p.choose_spec.2 hEx2q.choose_spec.2 hS2
  have hGermRefE : CalibratedAffineComparisonGermEq (opToCalibratedAffine O₁_E) (opToCalibratedAffine O₂')
      c_ref0.affHom hE :=
    hAffGerm.2.1.2.2 (h3b1_cal hO1E) (h3b1_cal hO₂') hTriWell
      (fun i y j hy hj => (hEArr.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hj).1) hceGerm.1
      (hAffGerm.2.1.2.1 (h3b1_cal hO1E) hTriUnitNz hEGerm)
  have hEInvSky : ∀ a b z, ∃ a' b' z', AtlasMapsTo O₂'.OY O₂'.phiY O₁_E.OY O₁_E.phiY
      hE.Vtgt hE.fInv (O₂'.Q (c_ref0.affHom.base 0) a b z) (O₁_E.Q 0 a' b' z') := by
    intro a b z
    rcases hCrInvSky a b z with ⟨a', b', z', q0, hq0S, hq0V, hq0I⟩
    have hSelf : AtlasInChart O₂'.OY (O₂'.Q (c_r.affHom.base 0) a b z) (O₂'.Q (c_r.affHom.base 0) a b z).1 :=
      (((hcr0.symm ▸ hSky2').choose_spec.2.2.2 (c_r.affHom.base 0)
        (mem_of_mem_nhds (hcr0.symm ▸ hSky2').choose_spec.1)).1.1 a b z a b z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
    let j0 := (O₂'.Q (c_r.affHom.base 0) a b z).1
    let w0 := atlasCoord O₂'.phiY (O₂'.Q (c_r.affHom.base 0) a b z) j0
    have hw0E : w0 ∈ hE.Vtgt j0 := hECovT a b z j0 hSelf
    have hSameI : AtlasSame O₁_r.OY O₁_r.phiY (hE.fInv (j0, w0)) (O₁_r.Q 0 a' b' z') :=
      h3b1_same_trans hA1r (h3b1_same_symm hA1r (hEfInv j0 w0 hw0E))
        (h3b1_same_trans hA1r (hcrRoot.1.2.2.2.2.2.2.2.1.1 (j0, w0) q0 (hEVt j0 hw0E).2 hq0V
          (h3b1_same_trans hA2' (h3b1_same_symm hA2' (h3b1_in_coord hSelf)) hq0S)) hq0I)
    have hInE0 : AtlasInChart O₁_E.OY (O₁_E.Q 0 a' b' z') (O₁_E.Q 0 a' b' z').1 :=
      ((h3b1_sky0 hO1E).choose_spec.2.2.2 0 (mem_of_mem_nhds (h3b1_sky0 hO1E).choose_spec.1)).1.1 a' b' z' a' b' z'
        ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩ |>.1
    have hSameQ := (((h3b1_near0 hRE).self_of_nhds).1 a' b' z').2 _ hInE0 |>.1
    have hSE : AtlasSame O₁_r.OY O₁_r.phiY (hE.fInv (j0, w0)) (O₁_E.Q 0 a' b' z') :=
      h3b1_same_trans hA1r hSameI (h3b1_same_trans hA1r (h3b1_same_symm hA1r hSameQ)
        ⟨(hRE.2.1 _ _).1 (h3b1_same_symm hA1E (h3b1_in_coord hInE0)).1,
         (hRE.2.2.2.2.2.2.1 _ _ _ (h3b1_same_symm hA1E (h3b1_in_coord hInE0)).1).1.symm.trans
           (h3b1_same_symm hA1E (h3b1_in_coord hInE0)).2⟩)
    have hInUE : (hE.fInv (j0, w0)).2 ∈ O₁_E.UY (hE.fInv (j0, w0)).1 := by
      rcases hEArr.2.2.2.2.2.2.2.1.2 (j0, w0) hw0E with ⟨i0, hIn0, _⟩
      exact (hA1E.2.1 _ i0).2 hIn0.self_of_nhds
    have hSameE : AtlasSame O₁_E.OY O₁_E.phiY (hE.fInv (j0, w0)) (O₁_E.Q 0 a' b' z') := by
      have hV1 : (hE.fInv (j0, w0)).2 ∈ RE.fromHom.Vsrc (hE.fInv (j0, w0)).1 :=
        (RE.fromSrc.trans RE.chart.symm).symm ▸ hInUE
      have hV2 : (O₁_E.Q 0 a' b' z').2 ∈ RE.fromHom.Vsrc (O₁_E.Q 0 a' b' z').1 :=
        (RE.fromSrc.trans RE.chart.symm).symm ▸ ((hA1E.2.1 _ _).2 hInE0)
      have hM1 : AtlasMapsTo O₁_E.OY O₁_E.phiY O₁_r.OY O₁_r.phiY RE.fromHom.Vsrc RE.fromHom.f
          (hE.fInv (j0, w0)) (hE.fInv (j0, w0)) :=
        ⟨hE.fInv (j0, w0), h3b1_same_refl hA1E hInUE, hV1,
          by rw [RE.fromMap]; exact h3b1_same_refl hA1r ((hRE.1 _).2.1 hInUE)⟩
      have hM2 : AtlasMapsTo O₁_E.OY O₁_E.phiY O₁_r.OY O₁_r.phiY RE.fromHom.Vsrc RE.fromHom.f
          (O₁_E.Q 0 a' b' z') (hE.fInv (j0, w0)) :=
        ⟨O₁_E.Q 0 a' b' z', h3b1_same_refl hA1E ((hA1E.2.1 _ _).2 hInE0), hV2,
          by rw [RE.fromMap]; exact h3b1_same_symm hA1r hSE⟩
      rcases RE.backward.2.2.2.2.2.2.2.1 _ _ hM1 with ⟨q1, hq1S, hq1V, hq1I⟩
      rcases RE.backward.2.2.2.2.2.2.2.1 _ _ hM2 with ⟨q2, hq2S, hq2V, hq2I⟩
      exact h3b1_same_trans hA1E (h3b1_same_symm hA1E hq1I)
        (h3b1_same_trans hA1E (RE.backward.2.2.2.2.2.2.1.1 q1 q2 hq1V hq2V
          (h3b1_same_trans hA1r (h3b1_same_symm hA1r hq1S) hq2S)) hq2I)
    exact ⟨a', b', z', (j0, w0), by rw [hce0]; exact h3b1_in_coord hSelf, hw0E, hSameE⟩
  have hIsoRefE : OpPhysicalHomEquivV2 O₁_E O₂' c_ref0 c_E1 :=
    hh3m3a.2.2.2 Cs_E (hce0'.symm ▸ Ct_E) hO1E hO₂' (hce0'.symm ▸ hSky2')
      (hE0.trans hce0'.symm) hceSpin.symm
      (by funext a b; exact (hceK a b).symm)
      (by funext a1 a2 b1 b2; exact (hceT a1 a2 b1 b2).symm)
      (by funext a b; exact (hceF a b).symm)
      hcRefRoot (hceSpin ▸ hEArr) hECovS (fun a b z j hj => by
        change atlasCoord O₂'.phiY (O₂'.Q (c_ref0.affHom.base 0) a b z) j ∈ hE.Vtgt j
        rw [← (hE0.trans hce0'.symm), hEb] at hj ⊢; exact hECovT a b z j hj)
      hEInvSky hGermRefE
  have hFlSE : Cs_E.flat 0 ((false, false), false) f1CalibratedConePt = O₁_E.coneFrame 0 := by
    rcases hAncSE.2 with ⟨C0, _, hA0, _, hF0, _⟩
    rw [hF0 0, hA0.2.2.2.1 0, oldS.reference, congrFun hR1OE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 0, congrFun hR1₀.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 0]
  have hFlTE : Ct_E.flat x2 ((false, false), false) f1CalibratedConePt = O₂'.coneFrame x2 := by
    rcases hAncTE.2 with ⟨C0, _, hA0, _, hF0, _⟩
    rw [hF0 x2, hA0.2.2.2.1 0, oldT.reference, congrFun hR2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x2, congrFun hR2₀.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x2]
  have hcE1Root : IsRootedOpPhysicalComparisonV1 O₁_E O₂' ρ E φ ψ c_E1 Cs_E (hE0.symm ▸ Ct_E) := by
    have hCastC : ∀ {r1 r2 : MPt → Fin n₂ → H3ModQ → Prop} (hr : r1 = r2)
        (C : H1SlitProjectiveCalibrationAtlasV1 (α := δr) (fun _ : MPt => O₂') (fun _ => c_r.affHom.base 0) r1),
        IsRootedOpPhysicalComparisonV1 O₁_r O₂' ρ E φ ψ c_r Cs_r C →
        IsRootedOpPhysicalComparisonV1 O₁_r O₂' ρ E φ ψ c_r Cs_r (hr ▸ C) := by rintro _ _ rfl _ h; exact h
    let rC : MPt → Fin n₂ → H3ModQ → Prop := fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O₂'.modDom (c.affHom.base 0) b
    have hrEq : (fun (_ : MPt) (b : Fin n₂) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O₂'.modDom (c_r.affHom.base 0) b) = rC := by
      dsimp [rC]; rw [hcr0]
    have hEqAt : ∀ {y : MPt} (hy : y = c.affHom.base 0)
        (hr : (fun (_ : MPt) (b : Fin n₂) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O₂'.modDom y b) = rC),
        hr ▸ (hy.symm ▸ Ct_r) = @Eq.rec MPt (c.affHom.base 0)
          (fun z _ => H1SlitProjectiveCalibrationAtlasV1 (α := δr) (fun _ : MPt => O₂') (fun _ => z) rC) Ct_r y hy.symm := by
      rintro _ rfl _; rfl
    exact hh3m3c (x2 := c.affHom.base 0) (rTC := rC) Cs_r Ct_r Cs_E Ct_E hcr0 hE0 hce0' hO1r hO1E hO₂'
      hRE hSky2' hStdSE hStdTE hFlSE hFlTE (hEqAt hcr0 hrEq ▸ hCastC hrEq (hcr0.symm ▸ Ct_r) hcrRoot)
      hEArr hEb (fun a => (congrFun RE.chart a).le.trans Set.inter_subset_left) hEVs hEVt hEfInv
      (fun p q hM => hEMaps p q hM) hEunit hECovS (by simpa [hEb] using hECovT) hcRefRoot hIsoRefE
  let V2 : Fin n₂ → Set P9Pt := fun b => hE.Vtgt b ∩ c.affHom.Vtgt (r2 b) ∩ h_to2.Vsrc (r2 b)
  have hV2o : ∀ b, IsOpen (V2 b) ∧ V2 b ⊆ hE.Vtgt b := fun b =>
    ⟨((hEArr.2.2.2.2.2.1.1 b).1.inter (hc.1.2.2.2.2.2.1.1 (r2 b)).1).inter (hT2c.2.2.2.1.1 (r2 b)).1,
     fun _ hw => hw.1.1⟩
  have hV2cov : ∀ a b z j, AtlasInChart O₂'.OY (O₂'.Q (c_E1.affHom.base 0) a b z) j →
      atlasCoord O₂'.phiY (O₂'.Q (c_E1.affHom.base 0) a b z) j ∈ V2 j := fun a b z j hj => by
    have hj' : AtlasInChart O₂'.OY (O₂'.Q x2 a b z) j := by dsimp only [x2]; rw [← hE0]; exact hj
    have hSame := ((hNear2.self_of_nhds).1 a b z).2 j hj' |>.1
    have hIn2 : AtlasInChart O₂.OY (O₂.Q x2 a b z) (r2 j) := (h3b1_same_symm hA2 hSame).1
    have hEq2 : atlasCoord O₂.phiY (O₂.Q x2 a b z) (r2 j) = atlasCoord O₂'.phiY (O₂'.Q x2 a b z) j :=
      (h3b1_same_symm hA2 hSame).2
    have hEqE : atlasCoord O₂'.phiY (O₂'.Q (c_E1.affHom.base 0) a b z) j = atlasCoord O₂'.phiY (O₂'.Q x2 a b z) j := by
      change atlasCoord O₂'.phiY (O₂'.Q (hE.base 0) a b z) j = _; rw [hE0]
    refine ⟨⟨(hcE1Root.2.2.2.1 a b z j hj).1, ?_⟩, ?_⟩
    · rw [hEqE, ← hEq2]; exact (hc.2.2.2.1 a b z (r2 j) hIn2).1
    · rw [hEqE, ← hEq2]; exact hT2cov a b z (r2 j) hIn2
  rcases hh3m1.1.1 Cs_E (hE0.symm ▸ Ct_E) hE.Vsrc V2 hO1E hO₂' (hE0.symm ▸ hSky2') hcE1Root
      (fun a => ⟨(hEArr.2.2.2.2.1.1 a).1, Subset.rfl⟩) hV2o hcE1Root.2.2.1 hV2cov with
    ⟨hE', hE'b, hE'f, hE'fi, hE'u, hE's, hE'Vs, hE'Vt, hE'Germ, hcE'Root⟩
  let c_E : OpPhysicalComparison (Fin m0) (Fin n₂) := { c_E1 with affHom := hE' }
  have hcE0 : c_E.affHom.base 0 = c.affHom.base 0 := (congrFun hE'b 0).trans hE0
  have hDtgt : ∀ a b, opCompDtgt O₁_E O₂' c_E.affHom a b ⊆ opCompDtgt O₁ O₂ c.affHom (r0 a) (r2 b) := by
    intro a b q ⟨hqU, hwVt, hInE, hPhE⟩
    set w := f1PhaseToContact q
    have hwV2 : w ∈ V2 b := hE'Vt b hwVt
    have hInE' : AtlasInChart O₁_E.OY (hE.fInv (b, w)) a := hE'fi ▸ hInE
    set y := atlasCoord O₁_E.phiY (hE.fInv (b, w)) a
    have hyUE : y ∈ O₁_E.UY a := (hA1E.2.1 a _).2 (hA1E.2.2.2.2.1 _ a hInE')
    have hyU_spec : y ∈ U_E a := (congrFun RE.chart a) ▸ hyUE
    have hyVr : y ∈ c_r.affHom.Vsrc a := hyU_spec.1
    have hyW : AtlasIn O₁_r.OY O₁_r.phiY W (a, y) := hyU_spec.2.2
    have hyVc : y ∈ c.affHom.Vsrc (r0 a) := (congrFun R0.chart a) ▸ (hRE.1 a).2.1 hyUE
    have hSameInvR : AtlasSame O₁_r.OY O₁_r.phiY (c_r.affHom.fInv (b, w)) (a, y) :=
      h3b1_same_trans hA1r (hEfInv b w hwV2.1.1)
        ⟨(hRE.2.1 _ a).1 hInE', (hRE.2.2.2.2.2.2.1 _ a _ hInE').1.symm⟩
    have hEval := hh3m3a.2.1 hO₁ hO₂ hO1r hO₂' hR0 hR2 (R0.fromSrc.trans R0.chart.symm) R0.fromMap R0.backward
      hT2t hT2i hT2c hc.1 (hcrSpin ▸ hcrRoot.1) hWm
      (fun i1 i2 j y1 y2 h1 h2 h3 h4 h5 h6 => (hWu i1 i2 j y1 y2 h1 h2 h3 h4 h5 h6).1)
      hyVr (hEVt b hwV2.1.1).2 hwV2.2 hyW hyVc (h3b1_same_refl hA1 (p := (r0 a, y)) ((hR0.1 a).2.1 ((hRE.1 a).2.1 hyUE)))
    have hF0 : AtlasSame O₂.OY O₂.phiY (c.affHom.f (r0 a, y)) (r2 b, w) := hEval.1.mp hSameInvR
    have hInvC : AtlasSame O₁.OY O₁.phiY (c.affHom.fInv (r2 b, w)) (r0 a, y) := by
      rcases hc.1.2.2.2.2.2.2.2.2.1 (r0 a, y) (r2 b, w)
        ⟨(r0 a, y), h3b1_same_refl hA1 ((hR0.1 a).2.1 ((hRE.1 a).2.1 hyUE)), hyVc, hF0⟩ with ⟨q0, hq0S, hq0V, hq0I⟩
      exact h3b1_same_trans hA1 (hc.1.2.2.2.2.2.2.2.1.1 (r2 b, w) q0 hwV2.1.2 hq0V hq0S) hq0I
    have hUnitEq : hE'.unit a b y = c.affHom.unit (r0 a) (r2 b) y := by
      have hc1 : O₁.cY (r0 a) (r0 a) y = 1 := (h3b1_cal hO₁).1.2.1.1.2.1 (r0 a) y ((hR0.1 a).2.1 ((hRE.1 a).2.1 hyUE))
      have hU2 : c_r.affHom.unit a b y = c.affHom.unit (r0 a) (r2 b) y * O₁.cY (r0 a) (r0 a) y := hEval.2 hF0
      rw [hE'u, hEunit a b]; dsimp only [id_eq]; rw [hU2, hc1, mul_one]
    have hPhEq : opCompPhaseMap O₁ c.affHom (r0 a) (r2 b) q = opCompPhaseMap O₁_E hE' a b q := by
      unfold opCompPhaseMap; dsimp only
      have hC1 : atlasCoord O₁.phiY (c.affHom.fInv (r2 b, w)) (r0 a) = y := hInvC.2
      have hC2 : atlasCoord O₁_E.phiY (hE'.fInv (b, w)) a = y := by rw [hE'fi]
      rw [hC1, hC2, hUnitEq]
    exact ⟨(hR2.1 b).2.2 hqU, hwV2.1.2, hInvC.1, hPhEq.symm ▸ (hR1OE.1 a).2.2 hPhE⟩
  have hGermFin : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O₁_E) (opToCalibratedAffine O₂')
      (c_E.affHom, c_E.spin)
      (h4CompAffHom (opToCalibratedAffine O₂) (h4CompAffHom (opToCalibratedAffine O₁) h_from1E c.affHom) h_to2, c.spin) := by
    have hG1 : CalibratedAffineComparisonGermEq (opToCalibratedAffine O₁_E) (opToCalibratedAffine O₂')
        hE' hTri :=
      hAffGerm.2.1.2.2 (h3b1_cal hO1E) (h3b1_cal hO₂') hEArr.2.2.2.2.2.2.1.1 hTriUnitNz hE'Germ.1 hEGerm
    have hG2 := hh3m3b.1 hO₁ hO₂ hO1r hO₂' hO1E hO₂' hR0 hR2 hRE hR2id hR1OE hR2
      hSky2 hSky2' hSky2' hNear2 hNear2id hNear2
      R0.fromBase (R0.fromSrc.trans R0.chart.symm) R0.fromMap R0.backward hT2b hT2t hT2i hT2c hT2cov
      RE.fromBase (RE.fromSrc.trans RE.chart.symm) RE.fromMap RE.backward hTidb hTidt hTidi hTidc hTidcov
      hFEb hFEs hFEf hFEc hT2b hT2t hT2i hT2c hT2cov
      hc.1 (hcrSpin ▸ hcrRoot.1) (hcrSpin ▸ hcE'Root.1)
      hcrRoot.2.2.1 (fun a b z j hj => by have h1 := (hcrRoot.2.2.2.1 a b z j (by rwa [hcr0])).1; rwa [hcr0] at h1)
      hcE'Root.2.2.1 (fun a b z j hj => by have h1 := (hcE'Root.2.2.2.1 a b z j (by rwa [hcE0])).1; rwa [hcE0] at h1)
      hcrGerm.1 hG1
    exact ⟨hG2, hcrSpin⟩
  have hCastRoot : IsRootedOpPhysicalComparisonV1 O₁_E O₂' ρ E φ ψ c_E Cs_E (hcE0.symm ▸ Ct_E) := by
    have hCast : ∀ {z y2 : MPt} (hy1 : z = y2) (hy2 : y2 = c.affHom.base 0) (hy3 : z = c.affHom.base 0)
        (P : ∀ {r}, H1SlitProjectiveCalibrationAtlasV1 (α := Fin kE2) (fun _ => O₂') (fun _ => z) r → Prop),
        P (@Eq.rec MPt y2 (fun w _ => H1SlitProjectiveCalibrationAtlasV1 (α := Fin kE2) (fun _ => O₂') (fun _ => w)
          (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O₂'.modDom y2 b)) (hy2.symm ▸ Ct_E) z hy1.symm) →
        P (hy3.symm ▸ Ct_E) := by
      rintro _ _ rfl rfl _ _ h; exact h
    exact hCast (congrFun hE'b 0) hE0 hcE0
      (fun C => IsRootedOpPhysicalComparisonV1 O₁_E O₂' ρ E φ ψ c_E Cs_E C) hcE'Root
  exact ⟨m0, O₁_E, r0, h_from1E, c_E, kE1, kE2, Cs_E, Ct_E, hcE0,
    hO1E, hR1OE, hFEb, hFEs, hFEf, hFEc,
    hE'b.trans (hEb.trans hcrBase), hcrSpin, hcrK, hcrT, hcrF,
    hDtgt, hGermFin, hAncSE, hAncTE, hStdSE, hStdTE, hFlSE, hFlTE, hCastRoot⟩
theorem S_j_6e_h3b1_guarded_ref_restr_and_assoc_v1_v1
    (hChosen : T_h_4c2c_chosen_chart_restriction_v1)
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hRefRestr : T_h_4c2c_refinement_restriction_v1)
    (hFaith : T_h_4c2c_rooted_faithfulness_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hh3m1 : T_j_6e_h3m1_moving_domain_restr_and_shadow_v1)
    (hh3m2 : T_j_6e_h3m2_moving_root_reanchor_v1)
    (hh3m3a : T_j_6e_h3m3a_moving_ref_eval_and_iso_v1)
    (hh3m3b : T_j_6e_h3m3b_moving_germ_comp_and_transfer_v1)
    (hh3m3c : T_j_6e_h3m3c_src_id_rooted_transfer_v1)
    (hh3b1a : T_j_6e_h3b1a_moving_right_assoc_v1)
    (hh3b2 : T_j_6e_h3b2_moving_ref_germ_helpers_v1) :
    T_j_6e_h3b1_guarded_ref_restr_and_assoc_v1 := by
  refine ⟨⟨fun hNorm hρ hb hCmp => h3b1_fixed_to_moving_arrow hNorm hρ hb hCmp,
      fun Cs Ct hNorm hρ hb hs hCmp hc => h3b1_fixed_to_moving_rooted Cs Ct hNorm hρ hb hs hCmp hc⟩,
    hh3b1a,
    ⟨fun O O_M O_F r1 p1 h_from1 h_from2 => h3b1_comp_from hAffGerm O O_M O_F r1 p1 h_from1 h_from2,
     fun O O_M O_F r1 p2 x2 h_to1 h_to2 => h3b1_comp_to hAffGerm O O_M O_F r1 p2 x2 h_to1 h_to2,
     fun O O' r h_from => h3b1_to_of_from O O' r h_from⟩,
    h3b1_ref_restr_guarded hChosen hAffGerm hRefRestr hCoverAnc hh3m1 hh3m2 hh3m3a hh3m3b hh3m3c hh3b2,
    fun Cs Ct hO₁ hO₂ hSky2 hc =>
      hFaith.2.2.2 Cs Ct Ct hO₁ hO₂ hSky2 (fun _ => rfl) hc
        (fun i j Ws Wt hP d v hv => ((hc.2.2.2.2.2.2.2.1 i j).1 Ws Wt hP).2.2.2 d v hv)
        (hFaith.2.2.1.1 Cs Ct hO₁ hO₂ hc)⟩
end ProjectiveTwistorEinsteinGerms.Cards
end
