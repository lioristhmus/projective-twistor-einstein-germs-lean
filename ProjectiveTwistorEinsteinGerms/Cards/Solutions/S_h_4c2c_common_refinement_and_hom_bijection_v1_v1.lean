module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_and_hom_bijection_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_refinement_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_and_arrow_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_aff_germ_cancellation_and_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_cover_and_anchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_composition_and_central_spin_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_comparison_assembly_and_id_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c1b_op_refinement_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_retained_incidence_root_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_refined_slit_root_slice_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_counit_hom_bijection_helper_v1

/-!
# Proof of H.4 Card 1D2b (`S_h_4c2c_common_refinement_and_hom_bijection_v1_v1`)

Closes `T_h_4c2c_common_refinement_and_hom_bijection_v1` from the closed upstream H.4 cards
plus the Clause 3.3 helper card `T_h_4c2c_counit_hom_bijection_helper_v1`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private lemma h4f_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h4f_mod0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : OpIsLocallyStandardModuleAtV2 O 0 :=
  let ⟨_, hWn, _, hM, _⟩ := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1; hM 0 (mem_of_mem_nhds hWn)

private lemma h4f_localSky0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases (h4f_cal hO).1.2.2.1 with ⟨W1, hW1n, hQhol⟩
  rcases mem_nhds_iff.mp hW1n with ⟨W1o, hW1osub, hW1open, h0W1o⟩
  rcases mem_nhds_iff.mp (h4f_cal hO).1.2.2.2 with ⟨W1s, hW1ssub, hW1sopen, h0W1s⟩
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W2, hW2n, hW2o, hPh⟩
  rcases hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨W3, hW3n, hW3o, hMod, _⟩
  exact ⟨((W1o ∩ W1s) ∩ W2) ∩ W3,
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (hW1open.mem_nhds h0W1o)
      (hW1sopen.mem_nhds h0W1s)) hW2n) hW3n,
    ((hW1open.inter hW1sopen).inter hW2o).inter hW3o,
    fun a b y hy => hQhol a b y ⟨hW1osub hy.1.1.1.1, hy.2⟩,
    fun x hx => ⟨hW1ssub hx.1.1.2, hPh x hx.1.2, hMod x hx.2⟩⟩

private lemma h4f_ref_cone {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι}
    {R : IndependentOperatorTuple κ} {ref : κ → ι} (hRef : IsOpFiniteRefinementV2 O R ref) :
    R.coneLocSys = O.coneLocSys ∧ R.coneFrame = O.coneFrame ∧ (∀ a, R.modDom 0 a ⊆ O.modDom 0 (ref a)) :=
  ⟨hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
   hRef.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds.1⟩

private lemma h4f_ref_near_zero {ι κ : Type} [Fintype κ] {O : IndependentOperatorTuple ι}
    {R : IndependentOperatorTuple κ} {ref : κ → ι} (hRef : IsOpFiniteRefinementV2 O R ref) :
    h4IsOpRefinementNear O R ref 0 := by
  filter_upwards [hRef.2.2.2.2.1, hRef.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.1] with x h1 h2 h3
  exact ⟨h1, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩

private lemma h4f_in_same_coord {ι : Type} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    {p : ι × P9Pt} {j : ι} (h : AtlasInChart O p j) : AtlasSame O phi p (j, atlasCoord phi p j) := ⟨h, rfl⟩

private lemma h4f_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    (hAt : IsHoloAtlas 5 U O phi) {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h4f_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    (hAt : IsHoloAtlas 5 U O phi) {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r :=
  let h3 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩

private lemma h4f_c_ne {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {c : ι → ι → P9Pt → ℂ}
    (hAt : IsHoloAtlas 5 U O phi) (hLB : IsHoloLineBundle U O phi c) {i j : ι} {y : P9Pt} (hy : y ∈ O i j) :
    c i j y ≠ 0 := by
  have h1 := hLB.2.2 i j i y hy (hAt.2.2.2.2.1 i j hy)
  rw [hLB.2.1 i y ((hAt.2.1 i j).2 hy)] at h1; exact right_ne_zero_of_mul_eq_one h1

section
variable {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
  {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
  {h : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin}

private lemma h4f_arr_vsrc (hA : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h A) :
    IsAtlasNbhd C1.U C1.O C1.phi h.Vsrc {p | ∃ a b z, p = C1.Q 0 a b z} := hA.2.2.2.2.1

private lemma h4f_arr_map (hA : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h A) :
    IsAtlasMapOn C1.O C1.phi C2.O C2.phi h.Vsrc h.f := hA.2.2.2.2.2.2.1

private lemma h4f_arr_unitNe (hA : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h A) :
    ∀ i y j, y ∈ h.Vsrc i → AtlasInChart C2.O (h.f (i, y)) j → h.unit i j y ≠ 0 :=
  fun i y j h1 h2 => (hA.2.2.2.2.2.2.2.2.2.2.2.1 i y j h1 h2).1

private lemma h4f_arr_coc (hA : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h A) :
    ∀ i i' j j' y y', y ∈ h.Vsrc i → y' ∈ h.Vsrc i' → AtlasSame C1.O C1.phi (i, y) (i', y') →
      AtlasInChart C2.O (h.f (i, y)) j → AtlasInChart C2.O (h.f (i', y')) j' →
      h.unit i' j' y' * C1.c i i' y = C2.c j j' (atlasCoord C2.phi (h.f (i, y)) j) * h.unit i j y ∧
      (h.unit i' j' y')⁻¹ * C1.a i i' y + h.shift i' j' y' =
        (C2.c j j' (atlasCoord C2.phi (h.f (i, y)) j))⁻¹ * h.shift i j y + C2.a j j' (atlasCoord C2.phi (h.f (i, y)) j) :=
  hA.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h4f_arr_sky (hA : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h A) :
    ∀ a b z, ∃ a' b' z', AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f (C1.Q 0 a b z) (C2.Q (h.base 0) a' b' z') := by
  rcases hA.2.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨r1, r2, hS⟩; exact fun a b z => ⟨_, _, _, (hS a b z).1⟩

private lemma h4f_cmp_unitNe (hC : IsCalibratedAffineComparison C1 C2 h) :
    ∀ i y j, y ∈ h.Vsrc i → AtlasInChart C2.O (h.f (i, y)) j → h.unit i j y ≠ 0 :=
  fun i y j h1 h2 => (hC.2.2.2.2.2.2.2.2.2.2.1 i y j h1 h2).1

private lemma h4f_cmp_sky (hB : h.base = id) (hC : IsCalibratedAffineComparison C1 C2 h) :
    ∀ a b z, ∃ a' b' z', AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f (C1.Q 0 a b z) (C2.Q 0 a' b' z') := by
  rcases hC.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds with ⟨r1, r2, hS⟩; rw [hB] at hS
  exact fun a b z => ⟨_, _, _, (hS a b z).1⟩

end

private lemma h4f_diff_atlasCoord {ι κ : Type} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    {U' : κ → Set P9Pt} {O' : κ → κ → Set P9Pt} {phi' : κ → κ → P9Pt → P9Pt}
    {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hAt' : IsHoloAtlas 5 U' O' phi') (hMap : IsAtlasMapOn O phi O' phi' V f)
    {i : ι} {j : κ} {y : P9Pt} (hyV : y ∈ V i) (hyJ : AtlasInChart O' (f (i, y)) j) :
    DifferentiableAt ℂ (fun y' => atlasCoord phi' (f (i, y')) j) y := by
  rcases hMap.2 (i, y) hyV with ⟨k, hEvIn, hDiff⟩
  have hjk : atlasCoord phi' (f (i, y)) k ∈ O' k j :=
    (h4f_same_trans hAt' (h4f_same_symm hAt' (h4f_in_same_coord hEvIn.self_of_nhds))
      (h4f_in_same_coord hyJ)).1
  have hDphi : DifferentiableAt ℂ (phi' k j) (atlasCoord phi' (f (i, y)) k) :=
    (hAt'.2.2.2.1 k j).differentiableAt ((hAt'.2.1 k j).1.mem_nhds hjk)
  refine (hDphi.comp y hDiff).congr_of_eventuallyEq ?_
  filter_upwards [hEvIn, hDiff.continuousAt.preimage_mem_nhds ((hAt'.2.1 k j).1.mem_nhds hjk)] with w hw1 hw2
  exact (h4f_same_trans hAt' (h4f_in_same_coord hw1) (h4f_in_same_coord hw2)).2

private lemma h4f_open_atlasIn {ι κ : Type} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    {U' : κ → Set P9Pt} {O' : κ → κ → Set P9Pt} {phi' : κ → κ → P9Pt → P9Pt}
    {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hAt' : IsHoloAtlas 5 U' O' phi') (hVo : ∀ i, IsOpen (V i))
    (hMap : IsAtlasMapOn O phi O' phi' V f) (i : ι) (j : κ) :
    IsOpen {y ∈ V i | AtlasInChart O' (f (i, y)) j} ∧
    ContinuousOn (fun y => atlasCoord phi' (f (i, y)) j) {y ∈ V i | AtlasInChart O' (f (i, y)) j} := by
  refine ⟨isOpen_iff_mem_nhds.mpr fun y ⟨hyV, hyJ⟩ => ?_,
    fun y hy => (h4f_diff_atlasCoord hAt' hMap hy.1 hy.2).continuousAt.continuousWithinAt⟩
  rcases hMap.2 (i, y) hyV with ⟨k, hEvIn, hDiff⟩
  have hjk : atlasCoord phi' (f (i, y)) k ∈ O' k j :=
    (h4f_same_trans hAt' (h4f_same_symm hAt' (h4f_in_same_coord hEvIn.self_of_nhds))
      (h4f_in_same_coord hyJ)).1
  filter_upwards [hEvIn, (hVo i).mem_nhds hyV,
    hDiff.continuousAt.preimage_mem_nhds ((hAt'.2.1 k j).1.mem_nhds hjk)] with z hz1 hz2 hz3
  exact ⟨hz2, (h4f_same_trans hAt' (h4f_in_same_coord hz1) (h4f_in_same_coord hz3)).1⟩

private lemma h4f_compAff_respects {Lam : ℂ} {ι₁ ι₂ ι₃ : Type}
    {C1 : CalibratedAffineTuple ι₁} {C2 : CalibratedAffineTuple ι₂} {C3 : CalibratedAffineTuple ι₃}
    (hC2 : IsCalibratedAffineObject Lam C2) {h12 : CalibratedAffineHom ι₁ ι₂} {h23 : CalibratedAffineHom ι₂ ι₃}
    (hR12 : ∀ p q : ι₁ × P9Pt, p.2 ∈ h12.Vsrc p.1 → q.2 ∈ h12.Vsrc q.1 →
      AtlasSame C1.O C1.phi p q → AtlasSame C2.O C2.phi (h12.f p) (h12.f q))
    (hR23 : ∀ p q : ι₂ × P9Pt, p.2 ∈ h23.Vsrc p.1 → q.2 ∈ h23.Vsrc q.1 →
      AtlasSame C2.O C2.phi p q → AtlasSame C3.O C3.phi (h23.f p) (h23.f q)) :
    ∀ p q : ι₁ × P9Pt, p.2 ∈ (h4CompAffHom C2 h12 h23).Vsrc p.1 →
      q.2 ∈ (h4CompAffHom C2 h12 h23).Vsrc q.1 → AtlasSame C1.O C1.phi p q →
      AtlasSame C3.O C3.phi ((h4CompAffHom C2 h12 h23).f p) ((h4CompAffHom C2 h12 h23).f q) := by
  intro p q hp hq hsp; simp only [h4CompAffHom, dite_eq_left hp.2, dite_eq_left hq.2]
  exact hR23 _ _ hp.2.choose_spec.2 hq.2.choose_spec.2
    (h4f_same_trans hC2.1.1 (h4f_same_symm hC2.1.1 (h4f_in_same_coord hp.2.choose_spec.1))
      (h4f_same_trans hC2.1.1 (hR12 p q hp.1 hq.1 hsp) (h4f_in_same_coord hq.2.choose_spec.1)))

private lemma h4f_compAff_unit_ne {ι₁ ι₂ ι₃ : Type}
    {C2 : CalibratedAffineTuple ι₂} {C3 : CalibratedAffineTuple ι₃}
    {h12 : CalibratedAffineHom ι₁ ι₂} {h23 : CalibratedAffineHom ι₂ ι₃}
    (hU12 : ∀ i y j, y ∈ h12.Vsrc i → AtlasInChart C2.O (h12.f (i, y)) j → h12.unit i j y ≠ 0)
    (hU23 : ∀ j w k, w ∈ h23.Vsrc j → AtlasInChart C3.O (h23.f (j, w)) k → h23.unit j k w ≠ 0) :
    ∀ i y k, y ∈ (h4CompAffHom C2 h12 h23).Vsrc i →
      AtlasInChart C3.O ((h4CompAffHom C2 h12 h23).f (i, y)) k → (h4CompAffHom C2 h12 h23).unit i k y ≠ 0 := by
  intro i y k hy hk; simp only [h4CompAffHom, dite_eq_left hy.2] at hk ⊢
  exact mul_ne_zero (hU23 _ _ k hy.2.choose_spec.2 hk) (hU12 i y _ hy.1 hy.2.choose_spec.1)

private lemma h4f_compAff_cocycle {Lam : ℂ} {ι₁ ι₂ ι₃ : Type}
    {C1 : CalibratedAffineTuple ι₁} {C2 : CalibratedAffineTuple ι₂} {C3 : CalibratedAffineTuple ι₃}
    (hC2 : IsCalibratedAffineObject Lam C2) {h12 : CalibratedAffineHom ι₁ ι₂} {h23 : CalibratedAffineHom ι₂ ι₃}
    (hR12 : ∀ p q : ι₁ × P9Pt, p.2 ∈ h12.Vsrc p.1 → q.2 ∈ h12.Vsrc q.1 →
      AtlasSame C1.O C1.phi p q → AtlasSame C2.O C2.phi (h12.f p) (h12.f q))
    (hCoc12 : ∀ i i' j j' y y', y ∈ h12.Vsrc i → y' ∈ h12.Vsrc i' → AtlasSame C1.O C1.phi (i, y) (i', y') →
      AtlasInChart C2.O (h12.f (i, y)) j → AtlasInChart C2.O (h12.f (i', y')) j' →
      h12.unit i' j' y' * C1.c i i' y = C2.c j j' (atlasCoord C2.phi (h12.f (i, y)) j) * h12.unit i j y ∧
      (h12.unit i' j' y')⁻¹ * C1.a i i' y + h12.shift i' j' y' =
        (C2.c j j' (atlasCoord C2.phi (h12.f (i, y)) j))⁻¹ * h12.shift i j y + C2.a j j' (atlasCoord C2.phi (h12.f (i, y)) j))
    (hCoc23 : ∀ j j' k k' w w', w ∈ h23.Vsrc j → w' ∈ h23.Vsrc j' → AtlasSame C2.O C2.phi (j, w) (j', w') →
      AtlasInChart C3.O (h23.f (j, w)) k → AtlasInChart C3.O (h23.f (j', w')) k' →
      h23.unit j' k' w' * C2.c j j' w = C3.c k k' (atlasCoord C3.phi (h23.f (j, w)) k) * h23.unit j k w ∧
      (h23.unit j' k' w')⁻¹ * C2.a j j' w + h23.shift j' k' w' =
        (C3.c k k' (atlasCoord C3.phi (h23.f (j, w)) k))⁻¹ * h23.shift j k w + C3.a k k' (atlasCoord C3.phi (h23.f (j, w)) k))
    (hU12 : ∀ i y j, y ∈ h12.Vsrc i → AtlasInChart C2.O (h12.f (i, y)) j → h12.unit i j y ≠ 0)
    (hU23 : ∀ j w k, w ∈ h23.Vsrc j → AtlasInChart C3.O (h23.f (j, w)) k → h23.unit j k w ≠ 0) :
    let h13 := h4CompAffHom C2 h12 h23
    ∀ i i' k k' y y', y ∈ h13.Vsrc i → y' ∈ h13.Vsrc i' → AtlasSame C1.O C1.phi (i, y) (i', y') →
      AtlasInChart C3.O (h13.f (i, y)) k → AtlasInChart C3.O (h13.f (i', y')) k' →
      h13.unit i' k' y' * C1.c i i' y = C3.c k k' (atlasCoord C3.phi (h13.f (i, y)) k) * h13.unit i k y ∧
      (h13.unit i' k' y')⁻¹ * C1.a i i' y + h13.shift i' k' y' =
        (C3.c k k' (atlasCoord C3.phi (h13.f (i, y)) k))⁻¹ * h13.shift i k y + C3.a k k' (atlasCoord C3.phi (h13.f (i, y)) k) := by
  intro h13 i i' k k' y y' hy hy' hS hk hk'
  simp only [h13, h4CompAffHom, dite_eq_left hy.2, dite_eq_left hy'.2] at hk hk' ⊢
  let j := hy.2.choose; let w := atlasCoord C2.phi (h12.f (i, y)) j
  let j' := hy'.2.choose; let w' := atlasCoord C2.phi (h12.f (i', y')) j'
  have hSW := h4f_same_trans hC2.1.1 (h4f_same_symm hC2.1.1 (h4f_in_same_coord hy.2.choose_spec.1))
    (h4f_same_trans hC2.1.1 (hR12 (i, y) (i', y') hy.1 hy'.1 hS) (h4f_in_same_coord hy'.2.choose_spec.1))
  have h1 := hCoc12 i i' j j' y y' hy.1 hy'.1 hS hy.2.choose_spec.1 hy'.2.choose_spec.1
  have h2 := hCoc23 j j' k k' w w' hy.2.choose_spec.2 hy'.2.choose_spec.2 hSW hk hk'
  have hu23 := hU23 j' w' k' hy'.2.choose_spec.2 hk'
  have hc2 := h4f_c_ne hC2.1.1 hC2.1.2.1.1 hSW.1
  have hc3 : C3.c k k' (atlasCoord C3.phi (h23.f (j, w)) k) ≠ 0 :=
    left_ne_zero_of_mul (by rw [← h2.1]; exact mul_ne_zero hu23 hc2)
  refine ⟨by rw [mul_assoc, h1.1, ← mul_assoc, h2.1, mul_assoc], ?_⟩
  calc (h23.unit j' k' w' * h12.unit i' j' y')⁻¹ * C1.a i i' y +
        ((h23.unit j' k' w')⁻¹ * h12.shift i' j' y' + h23.shift j' k' w')
      = (h23.unit j' k' w')⁻¹ * ((h12.unit i' j' y')⁻¹ * C1.a i i' y + h12.shift i' j' y') + h23.shift j' k' w' := by
          field_simp [hu23, hU12 i' y' j' hy'.1 hy'.2.choose_spec.1]; ring
    _ = (h23.unit j' k' w' * C2.c j j' w)⁻¹ * h12.shift i j y +
        ((h23.unit j' k' w')⁻¹ * C2.a j j' w + h23.shift j' k' w') := by
          rw [h1.2]; field_simp [hu23, hc2]; ring
    _ = (C3.c k k' (atlasCoord C3.phi (h23.f (j, w)) k))⁻¹ * ((h23.unit j k w)⁻¹ * h12.shift i j y + h23.shift j k w) +
        C3.a k k' (atlasCoord C3.phi (h23.f (j, w)) k) := by
          rw [h2.1, h2.2]; field_simp [hU23 j w k hy.2.choose_spec.2 hk, hc3]; ring

private lemma h4f_compAff_data {Lam : ℂ} {ι₁ ι₂ ι₃ : Type}
    {C1 : CalibratedAffineTuple ι₁} {C2 : CalibratedAffineTuple ι₂} {C3 : CalibratedAffineTuple ι₃}
    (hC2 : IsCalibratedAffineObject Lam C2) (hC3 : IsCalibratedAffineObject Lam C3)
    {h12 : CalibratedAffineHom ι₁ ι₂} {h23 : CalibratedAffineHom ι₂ ι₃}
    (hV12 : IsAtlasNbhd C1.U C1.O C1.phi h12.Vsrc {p | ∃ a b z, p = C1.Q 0 a b z})
    (hV23 : IsAtlasNbhd C2.U C2.O C2.phi h23.Vsrc {p | ∃ a b z, p = C2.Q 0 a b z})
    (hM12 : IsAtlasMapOn C1.O C1.phi C2.O C2.phi h12.Vsrc h12.f)
    (hM23 : IsAtlasMapOn C2.O C2.phi C3.O C3.phi h23.Vsrc h23.f)
    (hSky12 : ∀ a b z, ∃ a' b' z', AtlasMapsTo C1.O C1.phi C2.O C2.phi h12.Vsrc h12.f (C1.Q 0 a b z) (C2.Q 0 a' b' z'))
    (hSky23 : ∀ a b z, ∃ a' b' z', AtlasMapsTo C2.O C2.phi C3.O C3.phi h23.Vsrc h23.f (C2.Q 0 a b z) (C3.Q (h23.base 0) a' b' z')) :
    IsAtlasNbhd C1.U C1.O C1.phi (h4CompAffHom C2 h12 h23).Vsrc {p | ∃ a b z, p = C1.Q 0 a b z} ∧
    IsAtlasMapOn C1.O C1.phi C3.O C3.phi (h4CompAffHom C2 h12 h23).Vsrc (h4CompAffHom C2 h12 h23).f ∧
    (∀ a b z, ∃ a' b' z', AtlasMapsTo C1.O C1.phi C3.O C3.phi
      (h4CompAffHom C2 h12 h23).Vsrc (h4CompAffHom C2 h12 h23).f (C1.Q 0 a b z) (C3.Q (h23.base 0) a' b' z')) := by
  let h13 := h4CompAffHom C2 h12 h23
  have hfIndep : ∀ i y j, y ∈ h12.Vsrc i → AtlasInChart C2.O (h12.f (i, y)) j →
      atlasCoord C2.phi (h12.f (i, y)) j ∈ h23.Vsrc j →
      AtlasSame C3.O C3.phi (h13.f (i, y)) (h23.f (j, atlasCoord C2.phi (h12.f (i, y)) j)) :=
    fun i y j hy hj hw => by
      have hex : ∃ j', AtlasInChart C2.O (h12.f (i, y)) j' ∧
          atlasCoord C2.phi (h12.f (i, y)) j' ∈ h23.Vsrc j' := ⟨j, hj, hw⟩
      simp only [h13, h4CompAffHom, dite_eq_left hex]
      exact hM23.1 _ _ hex.choose_spec.2 hw
        (h4f_same_trans hC2.1.1 (h4f_same_symm hC2.1.1 (h4f_in_same_coord hex.choose_spec.1)) (h4f_in_same_coord hj))
  refine ⟨⟨fun i => ⟨isOpen_iff_mem_nhds.mpr fun y ⟨hy12, j, hj, hw23⟩ => ?_,
        fun _ hy => (hV12.1 i).2 hy.1⟩, fun p ⟨a, b, z, hp⟩ => ?_⟩,
    ⟨h4f_compAff_respects hC2 hM12.1 hM23.1, fun ⟨i, y⟩ ⟨hy12, j, hj, hw23⟩ => ?_⟩, fun a b z => ?_⟩
  · have hA := h4f_open_atlasIn hC2.1.1 (fun i' => (hV12.1 i').1) hM12 i j
    exact Filter.mem_of_superset ((hA.2.isOpen_inter_preimage hA.1 (hV23.1 j).1).mem_nhds ⟨⟨hy12, hj⟩, hw23⟩)
      fun _ ⟨⟨hz12, hzj⟩, hzw⟩ => ⟨hz12, j, hzj, hzw⟩
  · subst hp
    rcases hSky12 a b z with ⟨a1, b1, z1, p1, hp1s, hp1V, hfp1⟩
    rcases hV23.2 (C2.Q 0 a1 b1 z1) ⟨a1, b1, z1, rfl⟩ with ⟨q2, hq2s, hq2V⟩
    have hSq := h4f_same_trans hC2.1.1 hfp1 hq2s
    refine ⟨p1, hp1s, hp1V, q2.1, hSq.1, ?_⟩
    change C2.phi (h12.f p1).1 q2.1 (h12.f p1).2 ∈ h23.Vsrc q2.1; rw [hSq.2]; exact hq2V
  · have hD1 := h4f_diff_atlasCoord hC2.1.1 hM12 hy12 hj
    have hA1 := h4f_open_atlasIn hC2.1.1 (fun i' => (hV12.1 i').1) hM12 i j
    rcases hM23.2 (j, atlasCoord C2.phi (h12.f (i, y)) j) hw23 with ⟨k, hkEv, hkD⟩
    have hEv : ∀ᶠ u in 𝓝 y, u ∈ h12.Vsrc i ∧ AtlasInChart C2.O (h12.f (i, u)) j ∧
        atlasCoord C2.phi (h12.f (i, u)) j ∈ h23.Vsrc j ∧
        AtlasInChart C3.O (h23.f (j, atlasCoord C2.phi (h12.f (i, u)) j)) k := by
      filter_upwards [(hA1.1.mem_nhds ⟨hy12, hj⟩),
        hD1.continuousAt.preimage_mem_nhds ((hV23.1 j).1.mem_nhds hw23), hD1.continuousAt.eventually hkEv]
        with u h1 h2 h3; exact ⟨h1.1, h1.2, h2, h3⟩
    have hCompD : DifferentiableAt ℂ (fun u => atlasCoord C3.phi (h23.f (j, atlasCoord C2.phi (h12.f (i, u)) j)) k) y :=
      hkD.comp (f := fun u => atlasCoord C2.phi (h12.f (i, u)) j) y hD1
    exact ⟨k, hEv.mono fun u ⟨h1, h2, h3, h4⟩ =>
        (h4f_same_trans hC3.1.1 (hfIndep i u j h1 h2 h3) (h4f_in_same_coord h4)).1,
      hCompD.congr_of_eventuallyEq (hEv.mono fun u ⟨h1, h2, h3, h4⟩ =>
        (h4f_same_trans hC3.1.1 (hfIndep i u j h1 h2 h3) (h4f_in_same_coord h4)).2)⟩
  · rcases hSky12 a b z with ⟨a1, b1, z1, p1, hp1s, hp1V, hfp1⟩
    rcases hSky23 a1 b1 z1 with ⟨a2, b2, z2, q2, hq2s, hq2V, hfq2⟩
    have hSq := h4f_same_trans hC2.1.1 hfp1 hq2s
    have hw2 : atlasCoord C2.phi (h12.f (p1.1, p1.2)) q2.1 ∈ h23.Vsrc q2.1 := by
      change C2.phi (h12.f p1).1 q2.1 (h12.f p1).2 ∈ h23.Vsrc q2.1; rw [hSq.2]; exact hq2V
    have hEq : (q2.1, atlasCoord C2.phi (h12.f (p1.1, p1.2)) q2.1) = q2 := Prod.ext rfl hSq.2
    exact ⟨a2, b2, z2, p1, hp1s, ⟨hp1V, q2.1, hSq.1, hw2⟩,
      h4f_same_trans hC3.1.1 (hfIndep p1.1 p1.2 q2.1 hp1V hSq.1 hw2) (by rw [hEq]; exact hfq2)⟩

private lemma h4f_id_data {Lam : ℂ} {ι : Type} {C : CalibratedAffineTuple ι}
    (hC : IsCalibratedAffineObject Lam C) :
    let h := idCalibratedAffineHom C
    IsAtlasNbhd C.U C.O C.phi h.Vsrc {p | ∃ a b z, p = C.Q 0 a b z} ∧
    IsAtlasMapOn C.O C.phi C.O C.phi h.Vsrc h.f ∧
    (∀ i y j, y ∈ h.Vsrc i → AtlasInChart C.O (h.f (i, y)) j → h.unit i j y ≠ 0) ∧
    (∀ i i' j j' y y', y ∈ h.Vsrc i → y' ∈ h.Vsrc i' → AtlasSame C.O C.phi (i, y) (i', y') →
      AtlasInChart C.O (h.f (i, y)) j → AtlasInChart C.O (h.f (i', y')) j' →
      h.unit i' j' y' * C.c i i' y = C.c j j' (atlasCoord C.phi (h.f (i, y)) j) * h.unit i j y ∧
      (h.unit i' j' y')⁻¹ * C.a i i' y + h.shift i' j' y' =
        (C.c j j' (atlasCoord C.phi (h.f (i, y)) j))⁻¹ * h.shift i j y + C.a j j' (atlasCoord C.phi (h.f (i, y)) j)) := by
  intro h; have hAt := hC.1.1; have hLB := hC.1.2.1.1; have hTor := hC.2.2.2.1
  have hSky0 := hC.1.2.2.2.self_of_nhds
  refine ⟨⟨fun i => ⟨hAt.1 i, Subset.rfl⟩, fun p ⟨a, b, z, hp⟩ => by
      subst hp; have hS := hSky0.1 a b z a b z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      exact ⟨C.Q 0 a b z, hS, (hAt.2.1 _ _).2 hS.1⟩⟩,
    ⟨fun _ _ _ _ hs => hs, fun ⟨i, y⟩ hy => ⟨i,
      Filter.Eventually.mono ((hAt.1 i).mem_nhds hy) fun w hw => by change w ∈ C.O i i; rw [(hAt.2.2.1 i).1]; exact hw,
      differentiableAt_id.congr_of_eventuallyEq
        (Filter.Eventually.mono ((hAt.1 i).mem_nhds hy) fun w hw => (hAt.2.2.1 i).2 w hw)⟩⟩,
    fun i y j _ hj => h4f_c_ne hAt hLB hj,
    fun i i' j j' y y' _ _ hS hj hj' => by
      have hSy : C.phi i i' y = y' := hS.2
      have h1 := hLB.2.2 i i' j' y hS.1 (by rw [hSy]; exact hj')
      have h2 := hLB.2.2 i j j' y hj (h4f_same_trans hAt (h4f_same_symm hAt (h4f_in_same_coord hj))
        (h4f_same_trans hAt hS (h4f_in_same_coord hj'))).1
      have ht1 := hTor.2.2 i i' j' y hS.1 (by rw [hSy]; exact hj')
      have ht2 := hTor.2.2 i j j' y hj (h4f_same_trans hAt (h4f_same_symm hAt (h4f_in_same_coord hj))
        (h4f_same_trans hAt hS (h4f_in_same_coord hj'))).1
      refine ⟨by change C.c i' j' y' * C.c i i' y = C.c j j' (C.phi i j y) * C.c i j y; rw [← hSy, h1, h2], ?_⟩
      change (C.c i' j' y')⁻¹ * C.a i i' y + C.a i' j' y' = (C.c j j' (C.phi i j y))⁻¹ * C.a i j y + C.a j j' (C.phi i j y)
      rw [← hSy, add_comm, ← ht1, ht2, add_comm]⟩

private lemma h4f_id_isPhysArrow {Lam : ℂ} {ι κ : Type} {C : CalibratedAffineTuple ι} {C' : CalibratedAffineTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    (hC' : IsCalibratedAffineObject Lam C')
    (hArr : IsCalibratedAffinePhysicalArrow C C rho E phi psi (idCalibratedAffineHom C) 1)
    (A : FullSpinGroup.Spin) (hVA : FullSpinGroup.vectorMatrix A = 1) :
    IsCalibratedAffinePhysicalArrow C' C' rho E phi psi (idCalibratedAffineHom C') A := by
  have hAt := hC'.1.1; have hLB := hC'.1.2.1.1; have hCon := hC'.1.2.1; have hTor := hC'.2.2.2.1
  have hD := h4f_id_data hC'
  have hFderiv : HasFDerivAt (idCalibratedAffineHom C').base
      (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian phi (psi 0) * E (psi 0)) *
        FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 := by
    have h1 := hArr.2.2.2.1
    change HasFDerivAt id (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian phi (psi 0) *
      E (psi 0)) * FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap 0 at h1
    rw [hVA, ← FullSpinGroup.vectorMatrix_one]; exact h1
  have hSym : ∀ p q, AtlasMapsTo C'.O C'.phi C'.O C'.phi C'.U id p q →
      AtlasMapsTo C'.O C'.phi C'.O C'.phi C'.U id q p :=
    fun _ _ ⟨p0, hp0s, hp0V, hfp0⟩ => ⟨p0, h4f_same_symm hAt hfp0, hp0V, h4f_same_symm hAt hp0s⟩
  refine ⟨hArr.1, hArr.2.1, hArr.2.2.1, hFderiv, hD.1, hD.1, hD.2.1, hD.2.1, hSym, fun p q => hSym q p,
    fun i j => ⟨(hLB.1 i j).mono fun y hy => hy.2, (hTor.1 i j).mono fun y hy => hy.2⟩,
    fun i y j _ hj => ⟨h4f_c_ne hAt hLB hj, fun w => hCon.2.2.2.2 i j y hj w⟩, hD.2.2.2, ?_⟩
  filter_upwards [hC'.1.2.2.2, hC'.2.2.2.2.1] with x hSky hLift
  refine ⟨fun a z => (a, z), fun b z => (b, z), fun a b z => ⟨?_, fun i j hi _ _ hj => hLift.2.2.2.1 a b z i j hi hj⟩⟩
  have hS := hSky.1 a b z a b z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
  exact ⟨C'.Q x a b z, hS, (hAt.2.1 _ _).2 hS.1, hS⟩

private lemma h4f_central_sq : FullSpinGroup.central * FullSpinGroup.central = (1 : FullSpinGroup.Spin) := by
  have hm : FullSpinGroup.minusIdentity * FullSpinGroup.minusIdentity = 1 := by
    apply Subtype.ext; change (-1 : Matrix _ _ ℂ) * (-1) = 1; simp
  exact Prod.ext hm hm

private lemma h4f_quot_eq_iff {α : Type} {r : α → α → Prop} (hEq : Equivalence r) (a b : α) :
    Quot.mk r a = Quot.mk r b ↔ r a b :=
  ⟨fun h => by
    let f : Quot r → Prop := Quot.lift (fun x => r a x) fun _ _ hxy =>
      propext ⟨fun h1 => hEq.trans h1 hxy, fun h1 => hEq.trans h1 (hEq.symm hxy)⟩
    exact (congrArg f h).mp (hEq.refl a), fun h => Quot.sound h⟩

private lemma h4f_calAff_equiv (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    {Lam : ℂ} {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    (hC1 : IsCalibratedAffineObject Lam C1) (hC2 : IsCalibratedAffineObject Lam C2) :
    Equivalence (fun q1 q2 : {q : CalibratedAffineHom ι κ × FullSpinGroup.Spin //
        IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi q.1 q.2} =>
      CalibratedAffinePhysicalArrowGermEq C1 C2 q1.1 q2.1) :=
  ⟨fun q => ⟨hAffGerm.2.1.1 hC1 hC2 (h4f_arr_vsrc q.2) (h4f_arr_coc q.2), rfl⟩,
   fun {_ q2} h => ⟨hAffGerm.2.1.2.1 hC1 (h4f_arr_unitNe q2.2) h.1, h.2.symm⟩,
   fun {_ q2 q3} h12 h23 => ⟨hAffGerm.2.1.2.2 hC1 hC2 (h4f_arr_map q2.2).1
     (h4f_arr_unitNe q3.2) h12.1 h23.1, h12.2.trans h23.2⟩⟩

private lemma h4f_conj_germ_congr (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    {Lam : ℂ} {ι κ α β : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1' : IndependentOperatorTuple α} {O2' : IndependentOperatorTuple β}
    {h_from1 : CalibratedAffineHom α ι} {h_to2 : CalibratedAffineHom κ β}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h1 h2 : CalibratedAffineHom ι κ} {s1 s2 : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1' : IsIndependentOperatorObjectV2 Lam O1') (hO2' : IsIndependentOperatorObjectV2 Lam O2')
    (hFromB : h_from1.base = id) (hFromC : IsCalibratedAffineComparison (opToCalibratedAffine O1') (opToCalibratedAffine O1) h_from1)
    (hToB : h_to2.base = id) (hToC : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2') h_to2)
    (hToCov : ∀ a b z j, AtlasInChart O2.OY (O2.Q (h1.base 0) a b z) j → atlasCoord O2.phiY (O2.Q (h1.base 0) a b z) j ∈ h_to2.Vsrc j)
    (h1A : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h1 s1)
    (h2A : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h2 s2)
    (hEq : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) (h1, s1) (h2, s2)) :
    CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1') (opToCalibratedAffine O2')
      (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1 h1) h_to2, s1)
      (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1 h2) h_to2, s2) := by
  let C1 := opToCalibratedAffine O1; let C2 := opToCalibratedAffine O2
  let C1' := opToCalibratedAffine O1'; let C2' := opToCalibratedAffine O2'
  have hC1 := h4f_cal hO1; have hC2 := h4f_cal hO2; have hC1' := h4f_cal hO1'; have hC2' := h4f_cal hO2'
  have hSkyF := h4f_cmp_sky hFromB hFromC
  have hL : CalibratedAffineComparisonGermEq C1' C2 (h4CompAffHom C1 h_from1 h1) (h4CompAffHom C1 h_from1 h2) :=
    hAffGerm.2.2.1 hC1' hC1 hC2 hFromC.1.continuousAt hFromC.2.1 hFromC.2.2.2.1 hFromC.2.2.2.1
      (h4f_arr_vsrc h1A) (h4f_arr_vsrc h2A) hFromC.2.2.2.2.2.1 hFromC.2.2.2.2.2.1
      (h4f_arr_map h1A) (h4f_arr_map h2A) hSkyF (h4f_cmp_unitNe hFromC) (h4f_cmp_unitNe hFromC)
      (h4f_arr_unitNe h1A) (h4f_arr_unitNe h2A) hFromC.2.2.2.2.2.2.2.2.2.2.2.1 hFromC.2.2.2.2.2.2.2.2.2.2.2.1
      (h4f_arr_coc h1A) (h4f_arr_coc h2A) (hAffGerm.2.1.1 hC1' hC1 hFromC.2.2.2.1 hFromC.2.2.2.2.2.2.2.2.2.2.2.1) hEq.1
  have hD1 := h4f_compAff_data hC1 hC2 hFromC.2.2.2.1 (h4f_arr_vsrc h1A) hFromC.2.2.2.2.2.1 (h4f_arr_map h1A) hSkyF (h4f_arr_sky h1A)
  have hD2 := h4f_compAff_data hC1 hC2 hFromC.2.2.2.1 (h4f_arr_vsrc h2A) hFromC.2.2.2.2.2.1 (h4f_arr_map h2A) hSkyF (h4f_arr_sky h2A)
  have hU1 := h4f_compAff_unit_ne (C2 := C1) (C3 := C2) (h4f_cmp_unitNe hFromC) (h4f_arr_unitNe h1A)
  have hU2 := h4f_compAff_unit_ne (C2 := C1) (C3 := C2) (h4f_cmp_unitNe hFromC) (h4f_arr_unitNe h2A)
  have hCoc1 := h4f_compAff_cocycle hC1 hFromC.2.2.2.2.2.1.1 hFromC.2.2.2.2.2.2.2.2.2.2.2.1 (h4f_arr_coc h1A) (h4f_cmp_unitNe hFromC) (h4f_arr_unitNe h1A)
  have hCoc2 := h4f_compAff_cocycle hC1 hFromC.2.2.2.2.2.1.1 hFromC.2.2.2.2.2.2.2.2.2.2.2.1 (h4f_arr_coc h2A) (h4f_cmp_unitNe hFromC) (h4f_arr_unitNe h2A)
  have hCov1 : ∀ a b z j, AtlasInChart C2.O (C2.Q ((h4CompAffHom C1 h_from1 h1).base 0) a b z) j →
      atlasCoord C2.phi (C2.Q ((h4CompAffHom C1 h_from1 h1).base 0) a b z) j ∈ h_to2.Vsrc j := by
    change ∀ a b z j, AtlasInChart O2.OY (O2.Q (h1.base (h_from1.base 0)) a b z) j →
      atlasCoord O2.phiY (O2.Q (h1.base (h_from1.base 0)) a b z) j ∈ h_to2.Vsrc j
    rw [hFromC.2.1]; exact hToCov
  have hSkyD1 : ∀ a b z, ∃ a' b' z', AtlasMapsTo C1'.O C1'.phi C2.O C2.phi
      (h4CompAffHom C1 h_from1 h1).Vsrc (h4CompAffHom C1 h_from1 h1).f (C1'.Q 0 a b z) (C2.Q ((h4CompAffHom C1 h_from1 h1).base 0) a' b' z') := by
    change ∀ a b z, ∃ a' b' z', AtlasMapsTo C1'.O C1'.phi C2.O C2.phi _ _ (C1'.Q 0 a b z) (C2.Q (h1.base (h_from1.base 0)) a' b' z')
    rw [hFromC.2.1]; exact hD1.2.2
  exact ⟨hAffGerm.2.2.2.1.2.2.2.1 hC1' hC2 hC2' hToB hD1.1 hD2.1 hD1.2.1 hD2.2.1
    hToC.2.2.2.2.2.1 hToC.2.2.2.1.1 hSkyD1 hCov1 hU1 hU2 (h4f_cmp_unitNe hToC)
    hCoc1 hCoc2 hToC.2.2.2.2.2.2.2.2.2.2.2.1 hL, hEq.2⟩

private lemma h4f_conj_unit_ne {ι κ α β : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1' : IndependentOperatorTuple α} {O2' : IndependentOperatorTuple β}
    {h_from1 : CalibratedAffineHom α ι} {h_to2 : CalibratedAffineHom κ β}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hFromC : IsCalibratedAffineComparison (opToCalibratedAffine O1') (opToCalibratedAffine O1) h_from1)
    (hToC : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2') h_to2)
    (hA : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h s) :
    let h' := h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1 h) h_to2
    ∀ i y k, y ∈ h'.Vsrc i → AtlasInChart (opToCalibratedAffine O2').O (h'.f (i, y)) k → h'.unit i k y ≠ 0 :=
  h4f_compAff_unit_ne (C2 := opToCalibratedAffine O2) (C3 := opToCalibratedAffine O2')
    (h4f_compAff_unit_ne (C2 := opToCalibratedAffine O1) (C3 := opToCalibratedAffine O2)
      (h4f_cmp_unitNe hFromC) (h4f_arr_unitNe hA)) (h4f_cmp_unitNe hToC)

private lemma h4f_rebase_conj_germ (hRefRestr : T_h_4c2c_refinement_restriction_v1)
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    {Lam : ℂ} {ι κ α₁ α₂ β₁ β₂ : Type} [Fintype α₁] [Fintype α₂]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1A : IndependentOperatorTuple α₁} {O2A : IndependentOperatorTuple α₂}
    {O1C : IndependentOperatorTuple β₁} {O2C : IndependentOperatorTuple β₂}
    {r1A : α₁ → ι} {r2A : α₂ → κ} {hFA : CalibratedAffineHom α₁ ι} {hTA : CalibratedAffineHom κ α₂}
    {hFC : CalibratedAffineHom β₁ ι} {hTC : CalibratedAffineHom κ β₂}
    {cA : OpPhysicalComparison α₁ α₂} {cC : OpPhysicalComparison β₁ β₂}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {hA hA' : CalibratedAffineHom ι κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1A : IsIndependentOperatorObjectV2 Lam O1A) (hO2A : IsIndependentOperatorObjectV2 Lam O2A)
    (hO1C : IsIndependentOperatorObjectV2 Lam O1C) (hO2C : IsIndependentOperatorObjectV2 Lam O2C)
    (hR1A : IsOpFiniteRefinementV2 O1 O1A r1A)
    (hFAb : hFA.base = id) (hFAs : hFA.Vsrc = O1A.UY) (hFAf : hFA.f = fun p => (r1A p.1, p.2))
    (hFAc : IsCalibratedAffineComparison (opToCalibratedAffine O1A) (opToCalibratedAffine O1) hFA)
    (hTAb : hTA.base = id) (hTAt : hTA.Vtgt = O2A.UY) (hTAi : hTA.fInv = fun p => (r2A p.1, p.2))
    (hTAc : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2A) hTA)
    (hTAcov : ∀ a b z j, AtlasInChart O2.OY (O2.Q (hA.base 0) a b z) j → atlasCoord O2.phiY (O2.Q (hA.base 0) a b z) j ∈ hTA.Vsrc j)
    (hFCb : hFC.base = id) (hFCc : IsCalibratedAffineComparison (opToCalibratedAffine O1C) (opToCalibratedAffine O1) hFC)
    (hTCb : hTC.base = id) (hTCc : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2C) hTC)
    (hTCcov : ∀ a b z j, AtlasInChart O2.OY (O2.Q (hA.base 0) a b z) j → atlasCoord O2.phiY (O2.Q (hA.base 0) a b z) j ∈ hTC.Vsrc j)
    (hArrA : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi hA cA.spin)
    (hArrA' : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi hA' cA.spin)
    (hCA_arr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1A) (opToCalibratedAffine O2A) rho E phi psi cA.affHom cA.spin)
    (hGA : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1A) (opToCalibratedAffine O2A) (cA.affHom, cA.spin)
      (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) hFA hA) hTA, cA.spin))
    (hGA' : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1A) (opToCalibratedAffine O2A) (cA.affHom, cA.spin)
      (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) hFA hA') hTA, cA.spin))
    (hGC : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1C) (opToCalibratedAffine O2C) (cC.affHom, cC.spin)
      (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) hFC hA) hTC, cA.spin)) :
    CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1C) (opToCalibratedAffine O2C) (cC.affHom, cC.spin)
      (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) hFC hA') hTC, cA.spin) := by
  have hSym := hAffGerm.2.1.2.1 (h4f_cal hO1A) (h4f_conj_unit_ne hFAc hTAc hArrA) hGA.1
  have hTr := hAffGerm.2.1.2.2 (h4f_cal hO1A) (h4f_cal hO2A) (h4f_arr_map hCA_arr).1 (h4f_conj_unit_ne hFAc hTAc hArrA') hSym hGA'.1
  have hBase := hRefRestr.1.1 hO1 hO2 hO1A hO2A hR1A hFAb hFAs hFAf hFAc hTAb hTAt hTAi hTAc hTAcov hArrA hArrA' ⟨hTr, rfl⟩
  have hConj := h4f_conj_germ_congr hAffGerm hO1 hO2 hO1C hO2C hFCb hFCc hTCb hTCc hTCcov hArrA hArrA' hBase
  exact ⟨hAffGerm.2.1.2.2 (h4f_cal hO1C) (h4f_cal hO2C)
    (h4f_compAff_respects (h4f_cal hO2) (h4f_compAff_respects (h4f_cal hO1) hFCc.2.2.2.2.2.1.1 (h4f_arr_map hArrA).1) hTCc.2.2.2.2.2.1.1)
    (h4f_conj_unit_ne hFCc hTCc hArrA') hGC.1 hConj.1, hGC.2.trans hConj.2⟩

private lemma h4f_transport_lift_atlas {κ β₀ : Type} [Fintype β₀] {m n : ℕ} {O2 : IndependentOperatorTuple κ}
    {O1' : IndependentOperatorTuple (Fin m)} {O2' : IndependentOperatorTuple (Fin n)} {ref2 : Fin n → κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {comp : OpPhysicalComparison (Fin m) (Fin n)} {x2 : MPt} {W2 : Set MPt}
    (oldT : ∀ x, x ∈ W2 → H4OriginalRootAtEndpointV1 (α := β₀) O2 x) (hx2 : x2 ∈ W2) (hc0 : comp.affHom.base 0 = x2)
    {γ δ : Type} [Fintype γ] [Fintype δ]
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n × β₀) (fun _ => O2) (fun _ => x2)
      (fun _ j q => (∃ b, ref2 b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom x2 j))
    (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O1') (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a))
    (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2') (fun _ => x2) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom x2 b))
    (old2 : δ → Fin n × β₀) (hAnchT : h4AnchoredEndpointRootV1 (C := oldT x2 hx2) ref2 Ct)
    (hIdx2 : ∀ a, Ct.index (old2 a) = ref2 (N2.index a)) (hFlat2 : ∀ s, N2.flat s = Ct.flat 0)
    (hSame2 : h4SameOriginalRootSliceV1 Ct N2 old2)
    (hRoot : IsRootedOpPhysicalComparisonV1 O1' O2' rho E phi psi comp N1
      (Eq.ndrec (motive := fun y => H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2') (fun _ => y)
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom x2 b)) N2 hc0.symm)) :
    let x := comp.affHom.base 0
    ∃ (hx : x ∈ W2)
      (Ct' : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n × β₀) (fun _ => O2) (fun _ => x) (fun _ j q => (∃ b, ref2 b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom x j))
      (N2' : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2') (fun _ => x) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom x b)),
      h4AnchoredEndpointRootV1 (C := oldT x hx) ref2 Ct' ∧ (∀ a, Ct'.index (old2 a) = ref2 (N2'.index a)) ∧
      (∀ s, N2'.flat s = Ct'.flat 0) ∧ h4SameOriginalRootSliceV1 Ct' N2' old2 ∧
      IsRootedOpPhysicalComparisonV1 O1' O2' rho E phi psi comp N1 N2' := by
  cases hc0; exact ⟨hx2, Ct, N2, hAnchT, hIdx2, hFlat2, hSame2, hRoot⟩

private lemma h4f_transport_rooted_motive {m n : ℕ}
    {O1 : IndependentOperatorTuple (Fin m)} {O2 : IndependentOperatorTuple (Fin n)}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {comp : OpPhysicalComparison (Fin m) (Fin n)} {γ δ : Type} [Fintype γ] [Fintype δ]
    {x : MPt} (h : comp.affHom.base 0 = x)
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O1) (fun _ => (0 : MPt))
      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 a))
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2) (fun _ => x)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom x b))
    (hR : IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi comp Cs
      (Eq.ndrec (motive := fun z => H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2) (fun _ => z)
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom x b)) Ct h.symm)) :
    IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi comp Cs (h.symm ▸ Ct) := by
  cases h; exact hR

private lemma h4f_part2b_common_mpr
    (hRefRestr : T_h_4c2c_refinement_restriction_v1)
    (hCommonRef : T_h_4c2c_common_refinement_and_arrow_lift_v1)
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    {Lam : ℂ} {ι κ α₀ β₀ γ1 δ1 γ2 δ2 : Type} [Fintype α₀] [Fintype β₀]
    [Fintype γ1] [Fintype δ1] [Fintype γ2] [Fintype δ2] {n1A n2A n1B n2B : ℕ}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1_A : IndependentOperatorTuple (Fin n1A)} {O2_A : IndependentOperatorTuple (Fin n2A)}
    {O1_B : IndependentOperatorTuple (Fin n1B)} {O2_B : IndependentOperatorTuple (Fin n2B)}
    {r1A : Fin n1A → ι} {r2A : Fin n2A → κ} {r1B : Fin n1B → ι} {r2B : Fin n2B → κ}
    {h_from1A : CalibratedAffineHom (Fin n1A) ι} {h_to2A : CalibratedAffineHom κ (Fin n2A)}
    {h_from1B : CalibratedAffineHom (Fin n1B) ι} {h_to2B : CalibratedAffineHom κ (Fin n2B)}
    {c1 : OpPhysicalComparison (Fin n1A) (Fin n2A)} {c2 : OpPhysicalComparison (Fin n1B) (Fin n2B)}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h1_O h2_O : CalibratedAffineHom ι κ} {W2 : Set MPt} {xA xB : MPt}
    (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0)
    (oldT : ∀ x, x ∈ W2 → H4OriginalRootAtEndpointV1 (α := β₀) O2 x)
    (hxB : c2.affHom.base 0 = xB)
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1A : IsIndependentOperatorObjectV2 Lam O1_A) (hO2A : IsIndependentOperatorObjectV2 Lam O2_A)
    (hO1B : IsIndependentOperatorObjectV2 Lam O1_B) (hO2B : IsIndependentOperatorObjectV2 Lam O2_B)
    (hW2Loc : ∀ x ∈ W2, h4HasLocalSkyModuleDataV1 O2 x ∧ ∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 O2 u)
    (hR1A : IsOpFiniteRefinementV2 O1 O1_A r1A) (hR2A : IsOpFiniteRefinementV2 O2 O2_A r2A)
    (hR1B : IsOpFiniteRefinementV2 O1 O1_B r1B) (hR2B : IsOpFiniteRefinementV2 O2 O2_B r2B)
    (hLoc2A : h4HasLocalSkyModuleDataV1 O2_A xA) (hLoc2B : h4HasLocalSkyModuleDataV1 O2_B xB)
    (hNear2A : h4IsOpRefinementNear O2 O2_A r2A xA) (hNear2B : h4IsOpRefinementNear O2 O2_B r2B xB)
    (hFAb : h_from1A.base = id) (hFAs : h_from1A.Vsrc = O1_A.UY) (hFAf : h_from1A.f = fun p => (r1A p.1, p.2))
    (hFAc : IsCalibratedAffineComparison (opToCalibratedAffine O1_A) (opToCalibratedAffine O1) h_from1A)
    (hTAb : h_to2A.base = id) (hTAt : h_to2A.Vtgt = O2_A.UY) (hTAi : h_to2A.fInv = fun p => (r2A p.1, p.2))
    (hTAc : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2_A) h_to2A)
    (hTAcov : ∀ a b z j, AtlasInChart O2.OY (O2.Q xA a b z) j → atlasCoord O2.phiY (O2.Q xA a b z) j ∈ h_to2A.Vsrc j)
    (hFBb : h_from1B.base = id) (hFBs : h_from1B.Vsrc = O1_B.UY) (hFBf : h_from1B.f = fun p => (r1B p.1, p.2))
    (hFBc : IsCalibratedAffineComparison (opToCalibratedAffine O1_B) (opToCalibratedAffine O1) h_from1B)
    (hTBb : h_to2B.base = id) (hTBt : h_to2B.Vtgt = O2_B.UY) (hTBi : h_to2B.fInv = fun p => (r2B p.1, p.2))
    (hTBc : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2_B) h_to2B)
    (hTBcov : ∀ a b z j, AtlasInChart O2.OY (O2.Q xB a b z) j → atlasCoord O2.phiY (O2.Q xB a b z) j ∈ h_to2B.Vsrc j)
    (h1A : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h1_O c1.spin)
    (h2A : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h2_O c2.spin)
    (h10 : h1_O.base 0 = xA) (h20 : h2_O.base 0 = xB)
    (h1G : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_A) (opToCalibratedAffine O2_A)
      (c1.affHom, c1.spin) (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1A h1_O) h_to2A, c1.spin))
    (h2G : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_B) (opToCalibratedAffine O2_B)
      (c2.affHom, c2.spin) (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1B h2_O) h_to2B, c2.spin))
    (hEq0 : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) (h1_O, c1.spin) (h2_O, c2.spin))
    (hx2A : xA ∈ W2) (hx2B : xB ∈ W2)
    (CsA : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n1A × α₀) (fun _ => O1) (fun _ => (0 : MPt))
      (fun _ i q => (∃ a, r1A a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i))
    (CtA : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n2A × β₀) (fun _ => O2) (fun _ => xA)
      (fun _ j q => (∃ b, r2A b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom xA j))
    (CsB : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n1B × α₀) (fun _ => O1) (fun _ => (0 : MPt))
      (fun _ i q => (∃ a, r1B a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i))
    (CtB : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n2B × β₀) (fun _ => O2) (fun _ => xB)
      (fun _ j q => (∃ b, r2B b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom xB j))
    (A1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ1) (fun _ => O1_A) (fun _ => (0 : MPt))
      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1_A.modDom 0 a))
    (A2 : H1SlitProjectiveCalibrationAtlasV1 (α := δ1) (fun _ => O2_A) (fun _ => c1.affHom.base 0)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_A.modDom (c1.affHom.base 0) b))
    (B1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ2) (fun _ => O1_B) (fun _ => (0 : MPt))
      (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1_B.modDom 0 a))
    (B2 : H1SlitProjectiveCalibrationAtlasV1 (α := δ2) (fun _ => O2_B) (fun _ => c2.affHom.base 0)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_B.modDom (c2.affHom.base 0) b))
    (oldAS : γ1 → Fin n1A × α₀) (oldAT : δ1 → Fin n2A × β₀) (oldBS : γ2 → Fin n1B × α₀) (oldBT : δ2 → Fin n2B × β₀)
    (hAnchSA : h4AnchoredEndpointRootV1 (C := oldS) r1A CsA) (hAnchTA : h4AnchoredEndpointRootV1 (C := oldT xA hx2A) r2A CtA)
    (hAnchSB : h4AnchoredEndpointRootV1 (C := oldS) r1B CsB) (hAnchTB : h4AnchoredEndpointRootV1 (C := oldT xB hx2B) r2B CtB)
    (hIdxSA : ∀ a, CsA.index (oldAS a) = r1A (A1.index a)) (hIdxTA : ∀ a, CtA.index (oldAT a) = r2A (A2.index a))
    (hIdxSB : ∀ a, CsB.index (oldBS a) = r1B (B1.index a)) (hIdxTB : ∀ a, CtB.index (oldBT a) = r2B (B2.index a))
    (hFlSA : ∀ s, A1.flat s = CsA.flat 0) (hFlTA : ∀ s, A2.flat s = CtA.flat 0)
    (hFlSB : ∀ s, B1.flat s = CsB.flat 0) (hFlTB : ∀ s, B2.flat s = CtB.flat 0)
    (hSameSA : h4SameOriginalRootSliceV1 CsA A1 oldAS) (hSameTA : h4SameOriginalRootSliceV1 CtA A2 oldAT)
    (hSameSB : h4SameOriginalRootSliceV1 CsB B1 oldBS) (hSameTB : h4SameOriginalRootSliceV1 CtB B2 oldBT)
    (hRootA : IsRootedOpPhysicalComparisonV1 O1_A O2_A rho E phi psi c1 A1 A2)
    (hRootB : IsRootedOpPhysicalComparisonV1 O1_B O2_B rho E phi psi c2 B1 B2) :
    let C1 := opToCalibratedAffine O1; let C2 := opToCalibratedAffine O2
    ∃ (m n : ℕ) (O1_C : IndependentOperatorTuple (Fin m)) (O2_C : IndependentOperatorTuple (Fin n))
      (p1A : Fin m → Fin n1A) (p2A : Fin n → Fin n2A) (p1B : Fin m → Fin n1B) (p2B : Fin n → Fin n2B)
      (h_from1C : CalibratedAffineHom (Fin m) ι) (h_to2C : CalibratedAffineHom κ (Fin n))
      (c1_C c2_C : OpPhysicalComparison (Fin m) (Fin n)),
      let r1C : Fin m → ι := r1A ∘ p1A; let r2C : Fin n → κ := r2A ∘ p2A
      IsIndependentOperatorObjectV2 Lam O1_C ∧ IsIndependentOperatorObjectV2 Lam O2_C ∧
      IsOpFiniteRefinementV2 O1 O1_C r1C ∧ IsOpFiniteRefinementV2 O2 O2_C r2C ∧
      IsOpFiniteRefinementV2 O1_A O1_C p1A ∧ IsOpFiniteRefinementV2 O2_A O2_C p2A ∧
      h_from1C.base = id ∧ h_from1C.Vsrc = O1_C.UY ∧ h_from1C.f = (fun p => (r1C p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O1_C) C1 h_from1C ∧
      h_to2C.base = id ∧ h_to2C.Vtgt = O2_C.UY ∧ h_to2C.fInv = (fun p => (r2C p.1, p.2)) ∧
      IsCalibratedAffineComparison C2 (opToCalibratedAffine O2_C) h_to2C ∧
      (∀ a b z j, AtlasInChart O2.OY (O2.Q xA a b z) j → atlasCoord O2.phiY (O2.Q xA a b z) j ∈ h_to2C.Vsrc j) ∧
      c1_C.spin = c1.spin ∧ c2_C.spin = c2.spin ∧
      (∀ a b, c1_C.kOp a b = c1.kOp (p1A a) (p2A b)) ∧
      (∀ a1 a2 b1 b2, c1_C.TOp a1 a2 b1 b2 = c1.TOp (p1A a1) (p1A a2) (p2A b1) (p2A b2)) ∧
      (∀ a b, c1_C.FMod a b = c1.FMod (p1A a) (p2A b)) ∧
      (∀ a b, c2_C.kOp a b = O2.phiOp (r2C b) (r2B (p2B b)) ∘ c2.kOp (p1B a) (p2B b) ∘ O1.phiOp (r1B (p1B a)) (r1C a)) ∧
      (∀ a1 a2 b1 b2,
        let dS := f1ZProd 0 0 (O1.COp (r1B (p1B a1)) (r1C a1) (r1C a2)) (f1ZAdjoint 0 (O1.COp (r1B (p1B a1)) (r1B (p1B a2)) (r1C a2)))
        let dT := f1ZProd 0 0 (O2.COp (r2C b1) (r2B (p2B b1)) (r2B (p2B b2))) (f1ZAdjoint 0 (O2.COp (r2C b1) (r2C b2) (r2B (p2B b2))))
        c2_C.TOp a1 a2 b1 b2 = f1ZProd 0 0 (O2.phiOp (r2C b1) (r2B (p2B b1))
          (f1ZProd 0 0 (c2.kOp (p1B a1) (p2B b1) dS) (c2.TOp (p1B a1) (p1B a2) (p2B b1) (p2B b2)))) dT) ∧
      (∀ a b, c2_C.FMod a b = O2.tauMod (c2.affHom.base 0) (r2C b) (r2B (p2B b)) ∘ c2.FMod (p1B a) (p2B b) ∘ O1.tauMod 0 (r1B (p1B a)) (r1C a)) ∧
      (∀ h1', IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h1' c1.spin →
        CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_A) (opToCalibratedAffine O2_A)
          (c1.affHom, c1.spin) (h4CompAffHom C2 (h4CompAffHom C1 h_from1A h1') h_to2A, c1.spin) →
        CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
          (c1_C.affHom, c1_C.spin) (h4CompAffHom C2 (h4CompAffHom C1 h_from1C h1') h_to2C, c1.spin)) ∧
      (∀ h2', IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h2' c2.spin →
        CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_B) (opToCalibratedAffine O2_B)
          (c2.affHom, c2.spin) (h4CompAffHom C2 (h4CompAffHom C1 h_from1B h2') h_to2B, c2.spin) →
        CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
          (c2_C.affHom, c2_C.spin) (h4CompAffHom C2 (h4CompAffHom C1 h_from1C h2') h_to2C, c2.spin)) ∧
      (∃ (γC δC : Type) (fγC : Fintype γC) (fδC : Fintype δC), letI := fγC; letI := fδC
        ∃ (Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := γC) (fun _ => O1_C) (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1_C.modDom 0 a))
          (Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := δC) (fun _ => O2_C) (fun _ => xA) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom xA b))
          (h1C0 : c1_C.affHom.base 0 = xA) (h2C0 : c2_C.affHom.base 0 = xA),
          IsRootedOpPhysicalComparisonV1 O1_C O2_C rho E phi psi c1_C Cs_C (h1C0.symm ▸ Ct_C) ∧
          IsRootedOpPhysicalComparisonV1 O1_C O2_C rho E phi psi c2_C Cs_C (h2C0.symm ▸ Ct_C)) ∧
      OpPhysicalHomEquivV2 O1_C O2_C c1_C c2_C := by
  have hxBA : xB = xA := by rw [← h20, ← h10]; exact hEq0.1.1.self_of_nhds.symm
  cases hxBA; cases h10
  have hOut := hCommonRef.1 (r1A := r1A) (r2A := r2A) (r1B := r1B) (r2B := r2B)
    (h1_O := h1_O) (h2_O := h2_O) (c1 := c1) (c2 := c2) (oldS := oldS) (oldT := oldT (h1_O.base 0) hx2A)
    CsA CtA CsB CtB A1 A2 B1 B2 oldAS oldAT oldBS oldBT
    hO1 hO2 hO1A hO2A hO1B hO2B (hW2Loc _ hx2A).1 (hW2Loc _ hx2A).2 hR1A hR2A hR1B hR2B
    hLoc2A hLoc2B hNear2A hNear2B hFAb hFAs hFAf hFAc hTAb hTAt hTAi hTAc hTAcov
    hFBb hFBs hFBf hFBc hTBb hTBt hTBi hTBc hTBcov h1A h2A h1G h2G
    hAnchSA hAnchTA hAnchSB hAnchTB hIdxSA hIdxTA hIdxSB hIdxTB hFlSA hFlTA hFlSB hFlTB
    (fun _ _ h => h) (fun _ _ h => h) hSameSA hSameTA hSameSB hSameTB hRootA hRootB hEq0
  have hRootA1 := hRootA.1; have hRootB1 := hRootB.1
  clear hCommonRef oldS oldT hW2Loc hR2A hR2B hLoc2A hLoc2B hNear2A hNear2B hEq0 hx2A hx2B
    hAnchSA hAnchTA hAnchSB hAnchTB hIdxSA hIdxTA hIdxSB hIdxTB hFlSA hFlTA hFlSB hFlTB
    hSameSA hSameTA hSameSB hSameTB hRootA hRootB oldAS oldBS oldBT CsA CsB CtB B1 B2
  rcases hOut with ⟨m, n, O1_C, O2_C, p1A, p2A, p1B, p2B, h_from1C, h_to2C, c1_C, c2_C,
    γC, δC, fγC, fδC, Cs_C, Ct_C, _, _, h1C0, h2C0, hC⟩
  let _ := fγC; let _ := fδC
  have k1 := hC.2.2.2.2.2.2; have k2 := k1.2.2.2.2.2.2; have k3 := k2.2.2.2.2.2.2
  have k4 := k3.2.2.2.2.2.2.2.2; have k5 := k4.2.2.2.2.2.2; have k6 := k5.2.2.2.2.2.2
  exact ⟨m, n, O1_C, O2_C, p1A, p2A, p1B, p2B, h_from1C, h_to2C, c1_C, c2_C,
    hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1, hC.2.2.2.2.2.1,
    k2.1, k2.2.1, k2.2.2.1, k2.2.2.2.1, k2.2.2.2.2.1, k2.2.2.2.2.2.1, k3.1, k3.2.1, k3.2.2.1,
    k4.1, k5.1, k4.2.2.1, k4.2.2.2.1, k4.2.2.2.2.1, k5.2.2.1, k5.2.2.2.1, by rw [hxB]; exact k5.2.2.2.2.1,
    fun h1' h1'A h1'G => h4f_rebase_conj_germ hRefRestr hAffGerm hO1 hO2 hO1A hO2A hC.1 hC.2.1 hR1A
      hFAb hFAs hFAf hFAc hTAb hTAt hTAi hTAc hTAcov k2.1 k2.2.2.2.1 k2.2.2.2.2.1 k3.2.1 k3.2.2.1
      h1A h1'A hRootA1 h1G h1'G k4.2.2.2.2.2.1,
    fun h2' h2'A h2'G => h4f_rebase_conj_germ hRefRestr hAffGerm hO1 hO2 hO1B hO2B hC.1 hC.2.1 hR1B
      hFBb hFBs hFBf hFBc hTBb hTBt hTBi hTBc (by rw [h20]; exact hTBcov)
      k2.1 k2.2.2.2.1 k2.2.2.2.2.1 k3.2.1 (by rw [h20]; exact k3.2.2.1) h2A h2'A hRootB1 h2G h2'G k5.2.2.2.2.2.1,
    ⟨γC, δC, fγC, fδC, Cs_C, Ct_C, h1C0, h2C0,
      h4f_transport_rooted_motive h1C0 Cs_C Ct_C k6.1,
      h4f_transport_rooted_motive h2C0 Cs_C Ct_C k6.2.1⟩, k6.2.2⟩

private lemma h4f_sat_id_rooted (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hCover : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hAsmId : T_h_4c2c_rooted_comparison_assembly_and_id_v1)
    (hOpRef : T_h_4c1b_op_refinement_v1)
    (hRetRoot : T_h_4c2c_moving_retained_incidence_root_atlas_v1)
    (hRefSlice : T_h_1_refined_slit_root_slice_v1)
    (hGluing : T_h_4c2c_fixed_slice_designated_root_gluing_v1)
    {Lam : ℂ} {ι α₀ : Type} [Fintype α₀]
    (O : IndependentOperatorTuple ι) (rho : ℝ) (E : Point → Matrix Index Index ℂ)
    (phi psi : Point → Point) (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O 0)
    (hO : IsIndependentOperatorObjectV2 Lam O)
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O) (opToCalibratedAffine O)
      rho E phi psi (idCalibratedAffineHom (opToCalibratedAffine O)) 1) :
    ∃ (n : ℕ) (R : IndependentOperatorTuple (Fin n)) (ref : Fin n → ι) (γ : Type) (fγ : Fintype γ),
      letI := fγ
      let keepS : MPt → ι → H3ModQ → Prop := fun _ i q => (∃ a, ref a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 i
      let keepR : MPt → Fin n → H3ModQ → Prop := fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a
      ∃ (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n × α₀) (fun _ => O) (fun _ => (0 : MPt)) keepS)
        (CR : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => (0 : MPt)) keepR)
        (oldR : γ → Fin n × α₀),
        IsIndependentOperatorObjectV2 Lam R ∧ IsOpFiniteRefinementV2 O R ref ∧
        h4AnchoredEndpointRootV1 (C := oldS) ref Cs ∧ h4SameOriginalRootSliceV1 Cs CR oldR ∧
        IsRootedOpPhysicalComparisonV1 R R rho E phi psi (h4IdOpComparison R 1) CR CR ∧
        IsRootedOpPhysicalComparisonV1 R R rho E phi psi (h4IdOpComparison R FullSpinGroup.central) CR CR ∧
        ¬ OpPhysicalHomEquivV2 R R (h4IdOpComparison R 1) (h4IdOpComparison R FullSpinGroup.central) := by
  rcases hOpRef.1 Lam ι O (fun _ _ => 1) hO (fun _ _ _ _ _ => zero_lt_one) with ⟨n₁, O₁, ref₁, _, _, _, _, hO₁, hRef₁, _⟩
  have hArr₁ := h4f_id_isPhysArrow (h4f_cal hO₁) hArr 1 FullSpinGroup.vectorMatrix_one
  rcases hAsmId.2 Lam (Fin n₁) O₁ rho E phi psi hO₁ hArr₁ with ⟨n, R, ref₂, hR, hRef₂, hId1, hIdC_R, hNeqR, hSlitAll⟩
  let ref : Fin n → ι := ref₁ ∘ ref₂
  have hRef : IsOpFiniteRefinementV2 O R ref := hAffGerm.1 hO hO₁ hR hRef₁ hRef₂
  rcases hRetRoot (x := 0) ref (fun _ => 0) oldS.atlas rfl hO (h4f_localSky0 hO)
      oldS.standard oldS.rootAnalytic oldS.canonical oldS.canonicalBase
      (fun k q _ => oldS.cover (O.modPatch (ref k)).1 (O.modPatch (ref k)).2 (q 0, q 1)) with
    ⟨Cs, hCsIdx, hCsV, hCsX, hCsFl, hCsLine, hCsStd, hCsAng, _⟩
  have hAnchS : h4AnchoredEndpointRootV1 (C := oldS) ref Cs := ⟨hCsIdx, hCsV, hCsX, hCsFl, hCsLine, hCsStd, hCsAng⟩
  rcases hRefSlice (B := MPt) (E := MPt) (fun _ => O) (fun _ => (0 : MPt)) Cs 0 R ref
      (fun a q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a) (h4f_cal hO).1.1 hRef (h4f_ref_near_zero hRef)
      (h4f_mod0 hO) (h4f_mod0 hR) (fun a => hR.1.1 a) (fun a q hq => ⟨hq, ⟨a, rfl⟩, (h4f_ref_cone hRef).2.2 a hq⟩) with
    ⟨γ, fγ, CR, oldR, _, hxR, hVR, _, hStdR', hFlR', _, hSqR', hBfR', _, _, hGermR⟩
  let _ := fγ
  have hSameR : h4SameOriginalRootSliceV1 Cs CR oldR :=
    ⟨fun a => ⟨hxR a, by rw [hVR a]; exact Set.inter_subset_left⟩, hStdR', hSqR', hBfR',
     fun a s hs p hp => ⟨hxR a, ⟨(hVR a ▸ hp.1).1, hp.2⟩, hGermR a s hs p hp⟩⟩
  have hStdR : h4RootSliceStandardAtV1 CR := hCover.2.2.2.2.2.1 hO (h4f_localSky0 hO) oldS Cs hAnchS CR oldR hSameR
  have hFlR : CR.flat 0 ((false, false), false) f1CalibratedConePt = R.coneFrame 0 := by
    rw [hFlR' 0, hCsFl 0, (h4f_ref_cone hRef).2.1]; exact oldS.reference
  rcases hGluing R R (h4IdOpComparison R 1).affHom 1 (h4IdOpComparison R 1).kOp
      hR hR hId1.1 hId1.2.2.2.2.1 hId1.1.1.continuousAt hId1.1.2.2.2.2.2.2.2.2.2.2.2.2.2
      (h4f_localSky0 hR) (h4f_localSky0 hR)
      (fun s t u => let ⟨i, h1, h2, hi⟩ := (h4f_mod0 hR).2.2.2.1 s t u; ⟨i, h1, h2, hi, hId1.2.2.1 _ _ _ i hi⟩)
      (fun s t u => let ⟨j, h1, h2, hj⟩ := (h4f_mod0 hR).2.2.2.1 s t u; ⟨j, h1, h2, hj, (hId1.2.2.2.1 _ _ _ j hj).1⟩)
      (h4IdOpComparison R 1).TOp hId1.2.2.2.2.2.1 CR CR hStdR hStdR
      (fun _ _ _ h => h.1.1) (fun _ _ _ h => h.1.1) hFlR hFlR with ⟨covR, _, _, hCovR, _⟩
  rcases hId1 with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, hF1, hF1ev, _, _⟩
  rcases hIdC_R with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, hFC, hFCev, _, _⟩
  exact ⟨n, R, ref, γ, fγ, Cs, CR, oldR, hR, hRef, hAnchS, hSameR,
    ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, ⟨hF1, hF1ev⟩, ⟨covR, hCovR, fun W _ => hSlitAll CR 1 W⟩⟩,
    ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, ⟨hFC, hFCev⟩, ⟨covR, hCovR, fun W _ => hSlitAll CR FullSpinGroup.central W⟩⟩,
    hNeqR⟩

private lemma h4f_toCalIff_core
    (hRefRestr : T_h_4c2c_refinement_restriction_v1)
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    {Lam : ℂ} {ι κ : Type} {m n : ℕ}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1' : IndependentOperatorTuple (Fin m)} {O2' : IndependentOperatorTuple (Fin n)}
    {ref1 : Fin m → ι} {ref2 : Fin n → κ}
    {h_from1 : CalibratedAffineHom (Fin m) ι} {h_to2 : CalibratedAffineHom κ (Fin n)}
    {comp : OpPhysicalComparison (Fin m) (Fin n)}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {hB : CalibratedAffineHom ι κ} {hQ : CalibratedAffineHom ι κ} {sQ : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1' : IsIndependentOperatorObjectV2 Lam O1') (hO2' : IsIndependentOperatorObjectV2 Lam O2')
    (hRef1 : IsOpFiniteRefinementV2 O1 O1' ref1)
    (hF1b : h_from1.base = id) (hF1v : h_from1.Vsrc = O1'.UY)
    (hF1f : h_from1.f = fun p => (ref1 p.1, p.2))
    (hF1c : IsCalibratedAffineComparison (opToCalibratedAffine O1') (opToCalibratedAffine O1) h_from1)
    (hT2b : h_to2.base = id) (hT2v : h_to2.Vtgt = O2'.UY)
    (hT2f : h_to2.fInv = fun p => (ref2 p.1, p.2))
    (hT2c : IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2') h_to2)
    (hT2cov : ∀ a b z j, AtlasInChart O2.OY (O2.Q (comp.affHom.base 0) a b z) j →
      atlasCoord O2.phiY (O2.Q (comp.affHom.base 0) a b z) j ∈ h_to2.Vsrc j)
    (hB1 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi hB comp.spin)
    (hB0 : hB.base 0 = comp.affHom.base 0)
    (hBG : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1') (opToCalibratedAffine O2')
      (comp.affHom, comp.spin)
      (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1 hB) h_to2, comp.spin))
    (hCompArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1') (opToCalibratedAffine O2')
      rho E phi psi comp.affHom comp.spin)
    (hQ1 : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi hQ sQ) :
    CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      (hB, comp.spin) (hQ, sQ) ↔
    CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1') (opToCalibratedAffine O2')
      (comp.affHom, comp.spin)
      (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1 hQ) h_to2, sQ) := by
  constructor
  · intro hEq
    have hConj := h4f_conj_germ_congr hAffGerm hO1 hO2 hO1' hO2' hF1b hF1c hT2b hT2c
      (by rw [hB0]; exact hT2cov) hB1 hQ1 hEq
    exact ⟨hAffGerm.2.1.2.2 (h4f_cal hO1') (h4f_cal hO2')
      (h4f_compAff_respects (h4f_cal hO2) (h4f_compAff_respects (h4f_cal hO1) hF1c.2.2.2.2.2.1.1 (h4f_arr_map hB1).1) hT2c.2.2.2.2.2.1.1)
      (h4f_conj_unit_ne hF1c hT2c hQ1) hBG.1 hConj.1, hBG.2.trans hConj.2⟩
  · intro hEq
    have hSym := hAffGerm.2.1.2.1 (h4f_cal hO1') (h4f_conj_unit_ne hF1c hT2c hB1) hBG.1
    have hTrans := hAffGerm.2.1.2.2 (h4f_cal hO1') (h4f_cal hO2') (h4f_arr_map hCompArr).1
      (h4f_conj_unit_ne hF1c hT2c hQ1) hSym hEq.1
    exact hRefRestr.1.1 hO1 hO2 hO1' hO2' hRef1 hF1b hF1v hF1f hF1c
      hT2b hT2v hT2f hT2c (by rw [hB0]; exact hT2cov) hB1 hQ1 ⟨hTrans, hBG.2.symm.trans hEq.2⟩

theorem S_h_4c2c_common_refinement_and_hom_bijection_v1_v1
    (hRefRestr : T_h_4c2c_refinement_restriction_v1)
    (hCommonRef : T_h_4c2c_common_refinement_and_arrow_lift_v1)
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hCover : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hRootComp : T_h_4c2c_rooted_composition_and_central_spin_v1)
    (hAsmId : T_h_4c2c_rooted_comparison_assembly_and_id_v1)
    (hOpRef : T_h_4c1b_op_refinement_v1)
    (hRetRoot : T_h_4c2c_moving_retained_incidence_root_atlas_v1)
    (hRefSlice : T_h_1_refined_slit_root_slice_v1)
    (hGluing : T_h_4c2c_fixed_slice_designated_root_gluing_v1)
    (hClause33 : T_h_4c2c_counit_hom_bijection_helper_v1) :
    T_h_4c2c_common_refinement_and_hom_bijection_v1 := by
  refine ⟨⟨hRefRestr.2.1, hRefRestr.2.2.1, hCommonRef.1, hRefRestr.2.2.2⟩,
    ⟨hCommonRef.2, ?_⟩,
    ⟨?_, ⟨hRefRestr.1.2, ?_, ⟨hRootComp.1, hRootComp.2.1⟩⟩, hClause33⟩⟩
  · -- Part (2b): Common-refinement equivalence and explicit bijection `QRootedOpRef ≃ QCalAff`
    intro Lam ι κ α₀ β₀ _ _ O1 O2 rho E phi psi oldS W2 oldT C1 C2 hO1 hO2 hW2o hW2Loc hW2Cone hW2In
      CalAff CalAffGermRel QCalAff RootedOpRef CommonRefOpEquiv QRootedOpRef
    have hCalEq : Equivalence CalAffGermRel := h4f_calAff_equiv hAffGerm (h4f_cal hO1) (h4f_cal hO2)
    have hQCalIff : ∀ q1 q2 : CalAff, Quot.mk CalAffGermRel q1 = Quot.mk CalAffGermRel q2 ↔
        CalAffGermRel q1 q2 := h4f_quot_eq_iff hCalEq
    let baseArrow : RootedOpRef → CalAff := fun d =>
      let hb := d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      ⟨(hb.choose, d.1.2.2.2.2.2.2.2.2.spin), hb.choose_spec.1⟩
    let toCal0 : RootedOpRef → QCalAff := fun d => Quot.mk CalAffGermRel (baseArrow d)
    have hToCalIff : ∀ (d : RootedOpRef) (q : CalAff),
        toCal0 d = Quot.mk CalAffGermRel q ↔
          CalibratedAffinePhysicalArrowGermEq
            (opToCalibratedAffine d.1.2.2.1) (opToCalibratedAffine d.1.2.2.2.1)
            (d.1.2.2.2.2.2.2.2.2.affHom, d.1.2.2.2.2.2.2.2.2.spin)
            (h4CompAffHom C2 (h4CompAffHom C1 d.1.2.2.2.2.2.2.1 q.1.1) d.1.2.2.2.2.2.2.2.1, q.1.2) := by
      intro d q
      have p1 := d.2; have p2 := p1.2.2.2.2.2; have p3 := p2.2.2.2.2.2; have p4 := p3.2.2.2.2.2
      rcases p4.2 with ⟨_, _, _, _, _, _, _, _, _, _, _, hPR⟩
      exact (hQCalIff (baseArrow d) q).trans (h4f_toCalIff_core hRefRestr hAffGerm hO1 hO2 p1.1 p1.2.1 p1.2.2.1
        p2.2.1 p2.2.2.1 p2.2.2.2.1 p2.2.2.2.2.1 p3.1 p3.2.1 p3.2.2.1 p3.2.2.2.1 p3.2.2.2.2.1
        p4.1.choose_spec.1 p4.1.choose_spec.2.1 p4.1.choose_spec.2.2 hPR.2.2.2.2.2.2.2.2.1 q.2)
    have hCommonIff : ∀ d1 d2 : RootedOpRef, CommonRefOpEquiv d1 d2 ↔ toCal0 d1 = toCal0 d2 := by
      intro d1 d2; constructor
      · rintro ⟨m, n, O1_C, O2_C, p1A, p2A, p1B, p2B, h_from1C, h_to2C, c1_C, c2_C, hC⟩
        have a2 := hC.2.2.2.2.2; have a3 := a2.2.2.2.2.2; have a5 := a3.2.2.2.2.2.2.2.2.2.2
        have hB1 := d1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec
        have hB2 := d2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec
        exact (hQCalIff (baseArrow d1) (baseArrow d2)).mpr
          (hRefRestr.2.2.2 hO1 hO2 hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.1 a2.2.1 a2.2.2.1 a2.2.2.2.1 a2.2.2.2.2.1
            a3.1 a3.2.1 a3.2.2.1 a3.2.2.2.1 (by rw [hB1.2.1]; exact a3.2.2.2.2.1)
            hB1.1 hB2.1 (a5.2.2.2.1 _ hB1.1 hB1.2.2) (a5.2.2.2.2.1 _ hB2.1 hB2.2.2) a5.2.2.2.2.2.2)
      · intro hEq
        have hEq0 : CalAffGermRel (baseArrow d1) (baseArrow d2) := (hQCalIff (baseArrow d1) (baseArrow d2)).mp hEq
        clear hEq hToCalIff hQCalIff hCalEq
        have p1 := d1.2; have p2 := p1.2.2.2.2.2; have p3 := p2.2.2.2.2.2; have p4 := p3.2.2.2.2.2
        have q1 := d2.2; have q2 := q1.2.2.2.2.2; have q3 := q2.2.2.2.2.2; have q4 := q3.2.2.2.2.2
        rcases p4.2 with ⟨hx2A, γ1, δ1, fγ1, fδ1, CsA, CtA, A1, A2, oldAS, oldAT, hP1⟩
        rcases q4.2 with ⟨hx2B, γ2, δ2, fγ2, fδ2, CsB, CtB, B1, B2, oldBS, oldBT, hP2⟩
        let _ := fγ1; let _ := fδ1; let _ := fγ2; let _ := fδ2
        exact h4f_part2b_common_mpr hRefRestr hCommonRef hAffGerm
          (r1A := d1.1.2.2.2.2.1) (r2A := d1.1.2.2.2.2.2.1) (r1B := d2.1.2.2.2.2.1) (r2B := d2.1.2.2.2.2.2.1)
          (h1_O := p4.1.choose) (h2_O := q4.1.choose) (c1 := d1.1.2.2.2.2.2.2.2.2) (c2 := d2.1.2.2.2.2.2.2.2.2)
          oldS oldT rfl hO1 hO2 p1.1 p1.2.1 q1.1 q1.2.1 hW2Loc
          p1.2.2.1 p1.2.2.2.1 q1.2.2.1 q1.2.2.2.1 p1.2.2.2.2.1 q1.2.2.2.2.1 p2.1 q2.1
          p2.2.1 p2.2.2.1 p2.2.2.2.1 p2.2.2.2.2.1 p3.1 p3.2.1 p3.2.2.1 p3.2.2.2.1 p3.2.2.2.2.1
          q2.2.1 q2.2.2.1 q2.2.2.2.1 q2.2.2.2.2.1 q3.1 q3.2.1 q3.2.2.1 q3.2.2.2.1 q3.2.2.2.2.1
          p4.1.choose_spec.1 q4.1.choose_spec.1 p4.1.choose_spec.2.1 q4.1.choose_spec.2.1
          p4.1.choose_spec.2.2 q4.1.choose_spec.2.2 hEq0 hx2A hx2B
          CsA CtA CsB CtB A1 A2 B1 B2 oldAS oldAT oldBS oldBT
          hP1.1 hP1.2.1 hP2.1 hP2.2.1 hP1.2.2.1 hP1.2.2.2.1 hP2.2.2.1 hP2.2.2.2.1
          hP1.2.2.2.2.1 hP1.2.2.2.2.2.1 hP2.2.2.2.2.1 hP2.2.2.2.2.2.1
          hP1.2.2.2.2.2.2.1 hP1.2.2.2.2.2.2.2.1 hP2.2.2.2.2.2.2.1 hP2.2.2.2.2.2.2.2.1
          hP1.2.2.2.2.2.2.2.2 hP2.2.2.2.2.2.2.2.2
    have hComEq : Equivalence CommonRefOpEquiv :=
      ⟨fun d => (hCommonIff d d).mpr rfl,
       fun h => (hCommonIff _ _).mpr ((hCommonIff _ _).mp h).symm,
       fun h1 h2 => (hCommonIff _ _).mpr (((hCommonIff _ _).mp h1).trans ((hCommonIff _ _).mp h2))⟩
    let toCal : QRootedOpRef → QCalAff := Quot.lift toCal0 (fun d1 d2 h => (hCommonIff d1 d2).mp h)
    have hBij : Function.Bijective toCal := by
      refine ⟨fun x y hxy => ?_, fun z => ?_⟩
      · rcases Quot.exists_rep x with ⟨d1, rfl⟩; rcases Quot.exists_rep y with ⟨d2, rfl⟩
        exact Quot.sound ((hCommonIff d1 d2).mpr hxy)
      · rcases Quot.exists_rep z with ⟨⟨⟨h, A⟩, hArr⟩, rfl⟩
        have hx2W : h.base 0 ∈ W2 := hW2In h A hArr
        rcases hW2Cone with ⟨f₂, hf2at, hf2an⟩
        rcases hCommonRef.2 O1 O2 rho E phi psi h A oldS (oldT (h.base 0) hx2W) hO1 hO2 hArr
            (hW2Loc _ hx2W).1 (hW2Loc _ hx2W).2 ⟨W2, f₂, hW2o.mem_nhds hx2W, hW2o, hf2at, hf2an⟩ with
          ⟨m, n, O1', O2', ref1, ref2, h_from1, h_to2, comp, γ, δ, fγ, fδ,
           Cs, Ct, N1, N2, old1, old2, hc0, hL⟩
        let _ := fγ; let _ := fδ
        have l1 := hL.2.2.2.2.2.2; have l2 := l1.2.2.2.2.2.2
        have l3 := l2.2.2.2.2.2.2; have l4 := l3.2.2.2.2.2.2
        rcases h4f_transport_lift_atlas (O1' := O1') (O2' := O2') (ref2 := ref2) (comp := comp)
          oldT hx2W hc0 Ct N1 N2 old2 l3.2.1 l3.2.2.2.1 l3.2.2.2.2.2.1 l4.2.1 l4.2.2 with
          ⟨hx2', Ct', N2', hAnchT', hIdx2', hFl2', hSame2', hRoot'⟩
        let d : RootedOpRef := ⟨⟨m, n, O1', O2', ref1, ref2, h_from1, h_to2, comp⟩,
          hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, by rw [hc0]; exact hL.2.2.2.2.1, by rw [hc0]; exact hL.2.2.2.2.2.1,
          l1.1, l1.2.1, l1.2.2.1, l1.2.2.2.1, l1.2.2.2.2.1, l1.2.2.2.2.2.1, l2.1, l2.2.1, by rw [hc0]; exact l2.2.2.1,
          ⟨h, by rw [l2.2.2.2.2.1]; exact hArr, hc0.symm, ⟨l2.2.2.2.2.2.1.1, rfl⟩⟩,
          ⟨hx2', γ, δ, fγ, fδ, Cs, Ct', N1, N2', old1, old2, l3.1, hAnchT',
            l3.2.2.1, hIdx2', l3.2.2.2.2.1, hFl2', l4.1, hSame2', hRoot'⟩⟩
        exact ⟨Quot.mk CommonRefOpEquiv d, (hToCalIff d ⟨(h, A), hArr⟩).mpr l2.2.2.2.2.2.1⟩
    let e : QRootedOpRef ≃ QCalAff := Equiv.ofBijective toCal hBij
    refine ⟨hComEq, hCalEq, e, fun d q => hToCalIff d q, fun d1 d2 => hCommonIff d1 d2, ?_,
      FullSpinGroup.central_ne_one⟩
    intro h h1 hC
    have hSep : (Quot.mk CalAffGermRel ⟨(h, 1), h1⟩ : QCalAff) ≠
        Quot.mk CalAffGermRel ⟨(h, FullSpinGroup.central), hC⟩ := fun heq =>
      FullSpinGroup.central_ne_one ((hQCalIff _ _).mp heq).2.symm
    exact ⟨hSep, fun heq => hSep (e.symm.injective heq)⟩
  · -- Part (3a): Identity vs central Spin `(-1, -1)` distinction & saturated finite refinement
    intro Lam ι α₀ _ O rho E phi psi oldS C hO hArr CalAff QCalAff
    have hIdC := h4f_id_isPhysArrow (h4f_cal hO) hArr FullSpinGroup.central FullSpinGroup.vectorMatrix_central
    have hSepQ : (Quot.mk (fun q1 q2 : CalAff => CalibratedAffinePhysicalArrowGermEq C C q1.1 q2.1)
        ⟨(idCalibratedAffineHom C, 1), hArr⟩ : QCalAff) ≠
      Quot.mk _ ⟨(idCalibratedAffineHom C, FullSpinGroup.central), hIdC⟩ := fun heq =>
      FullSpinGroup.central_ne_one
        (congrArg (Quot.lift (fun q : CalAff => q.1.2) (fun _ _ h => h.2)) heq).symm
    exact ⟨hArr, hIdC, hSepQ, h4f_central_sq, fun _ e heq => hSepQ (e.symm.injective heq),
      h4f_sat_id_rooted hAffGerm hCover hAsmId hOpRef hRetRoot hRefSlice hGluing O rho E phi psi oldS hO hArr⟩
  · -- Part (3b.2): Moving-first + fixed-second composition congruence
    intro Lam ι₁ ι₂ ι₃ O1 O2 O3 rho2 E2 phi2 psi2 C1 C2 C3 hO1 hO2 hO3
      h12 h12' h23 s12 s12' s23 h12A h12'A h23B h23C h23Cov hEq
    exact ⟨hAffGerm.2.2.2.1.2.2.2.1 (h4f_cal hO1) (h4f_cal hO2) (h4f_cal hO3) h23B
      (h4f_arr_vsrc h12A) (h4f_arr_vsrc h12'A) (h4f_arr_map h12A) (h4f_arr_map h12'A) h23C.2.2.2.2.2.1
      h23C.2.2.2.1.1 (h4f_arr_sky h12A) h23Cov (h4f_arr_unitNe h12A) (h4f_arr_unitNe h12'A) (h4f_cmp_unitNe h23C)
      (h4f_arr_coc h12A) (h4f_arr_coc h12'A) h23C.2.2.2.2.2.2.2.2.2.2.2.1 hEq.1,
      congrArg (s23 * ·) hEq.2⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
