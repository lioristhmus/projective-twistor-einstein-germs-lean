module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_counit_hom_bijection_helper_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_refinement_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_and_arrow_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_aff_germ_cancellation_and_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c1_direct_rooted_quantizer_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_root_chart_selected_counit_v1

/-!
# Proof of H.4 Card 1D2b Helper (`S_h_4c2c_counit_hom_bijection_helper_v1_v1`)

Closes Clause 3.3 `(3c.1) ∧ (3c.2) ∧ (3c.3)` of H.4 Card 1D2b using only the five closed
upstream H.4 cards (`refinement_restriction`, `common_refinement_and_arrow_lift`,
`aff_germ_cancellation_and_restriction`, `direct_rooted_quantizer`,
`fixed_mark_root_chart_selected_counit`).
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

private lemma h4f_counit_inv_sky {Lam : ℂ} {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {h12 : CalibratedAffineHom ι κ} {h21 : CalibratedAffineHom κ ι}
    (hC1 : IsCalibratedAffineObject Lam C1) (hC2 : IsCalibratedAffineObject Lam C2)
    (hB12 : h12.base = id) (hB21 : h21.base = id)
    (h12c : IsCalibratedAffineComparison C1 C2 h12) (h21c : IsCalibratedAffineComparison C2 C1 h21)
    (hRT : CalibratedAffineComparisonGermEq C2 C2 (h4CompAffHom C1 h21 h12) (idCalibratedAffineHom C2)) :
    ∀ a b z, ∃ a' b' z', AtlasMapsTo C2.O C2.phi C1.O C1.phi h12.Vtgt h12.fInv (C2.Q 0 a b z) (C1.Q 0 a' b' z') := by
  intro a b z
  rcases h4f_cmp_sky hB21 h21c a b z with ⟨a1, b1, z1, p0, hp0s, hp0V, hfp0⟩
  rcases h4f_cmp_sky hB12 h12c a1 b1 z1 with ⟨a2, b2, z2, q0, hq0s, hq0V, hfq0⟩
  rcases hRT.2 with ⟨W, hWN, _, hWeq⟩
  have hSq := h4f_same_trans hC1.1.1 hfp0 hq0s
  have hCompMap : AtlasMapsTo C2.O C2.phi C2.O C2.phi
      (h4CompAffHom C1 h21 h12).Vsrc (h4CompAffHom C1 h21 h12).f (C2.Q 0 a b z) (C2.Q 0 a2 b2 z2) := by
    have hV : p0.2 ∈ (h4CompAffHom C1 h21 h12).Vsrc p0.1 :=
      ⟨hp0V, q0.1, hSq.1, by change C1.phi (h21.f p0).1 q0.1 (h21.f p0).2 ∈ h12.Vsrc q0.1; rw [hSq.2]; exact hq0V⟩
    have hMid := h4f_same_trans hC1.1.1 (h4f_same_symm hC1.1.1 (h4f_in_same_coord hV.2.choose_spec.1)) hSq
    refine ⟨p0, hp0s, hV, ?_⟩
    simp only [h4CompAffHom, dite_eq_left hV.2]
    exact h4f_same_trans hC2.1.1 (h12c.2.2.2.2.2.1.1 _ q0 hV.2.choose_spec.2 hq0V hMid) hfq0
  rcases (hWeq.1 (C2.Q 0 a b z) (C2.Q 0 a2 b2 z2) (hWN.2 _ ⟨a, b, z, rfl⟩)).mp hCompMap with ⟨r0, hr0s, _, hr0q⟩
  have hSameEnd := h4f_same_symm hC2.1.1 (h4f_same_trans hC2.1.1 hr0s hr0q)
  exact ⟨a1, b1, z1, h12c.2.2.2.2.2.2.2.1 (C1.Q 0 a1 b1 z1) (C2.Q 0 a b z)
    ⟨q0, hq0s, hq0V, h4f_same_trans hC2.1.1 hfq0 hSameEnd⟩⟩

private lemma h4f_counit_roundtrip_germ (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    {Lam : ℂ} {ι κ μ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ} {C3 : CalibratedAffineTuple μ}
    {h12 : CalibratedAffineHom ι κ} {h21 : CalibratedAffineHom κ ι} {h13 : CalibratedAffineHom ι μ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point} {s : FullSpinGroup.Spin}
    (hC1 : IsCalibratedAffineObject Lam C1) (hC2 : IsCalibratedAffineObject Lam C2) (hC3 : IsCalibratedAffineObject Lam C3)
    (hB12 : h12.base = id) (hB21 : h21.base = id)
    (h12c : IsCalibratedAffineComparison C1 C2 h12) (h21c : IsCalibratedAffineComparison C2 C1 h21)
    (hRT : CalibratedAffineComparisonGermEq C1 C1 (h4CompAffHom C2 h12 h21) (idCalibratedAffineHom C1))
    (h13A : IsCalibratedAffinePhysicalArrow C1 C3 rho E phi psi h13 s) :
    CalibratedAffineComparisonGermEq C1 C3 (h4CompAffHom C2 h12 (h4CompAffHom C1 h21 h13)) h13 := by
  have hId := h4f_id_data hC1
  have hD := h4f_compAff_data hC2 hC1 h12c.2.2.2.1 h21c.2.2.2.1
    h12c.2.2.2.2.2.1 h21c.2.2.2.2.2.1 (h4f_cmp_sky hB12 h12c) (by rw [h21c.2.1]; exact h4f_cmp_sky hB21 h21c)
  have hU121 := h4f_compAff_unit_ne (C2 := C2) (C3 := C1) (h4f_cmp_unitNe h12c) (h4f_cmp_unitNe h21c)
  have hCoc121 := h4f_compAff_cocycle hC2 h12c.2.2.2.2.2.1.1
    h12c.2.2.2.2.2.2.2.2.2.2.2.1 h21c.2.2.2.2.2.2.2.2.2.2.2.1 (h4f_cmp_unitNe h12c) (h4f_cmp_unitNe h21c)
  have hU12_213 := h4f_compAff_unit_ne (C2 := C2) (C3 := C3) (h4f_cmp_unitNe h12c)
    (h4f_compAff_unit_ne (C2 := C1) (C3 := C3) (h4f_cmp_unitNe h21c) (h4f_arr_unitNe h13A))
  have hAssoc := hAffGerm.2.1.2.1 hC1 hU12_213 (hAffGerm.2.2.2.1.1 hC1 hC2 hC1 hC3 h12c h21c h13A)
  have hB121 : (h4CompAffHom C2 h12 h21).base = id := by funext x; simp [h4CompAffHom, hB12, hB21]
  have hCong := hAffGerm.2.2.1 hC1 hC1 hC3 (by rw [hB121]; exact continuousAt_id) (by rw [hB121]; rfl)
    hD.1 hId.1 (h4f_arr_vsrc h13A) (h4f_arr_vsrc h13A) hD.2.1 hId.2.1 (h4f_arr_map h13A) (h4f_arr_map h13A)
    (by rw [h21c.2.1] at hD; exact hD.2.2) hU121 hId.2.2.1 (h4f_arr_unitNe h13A) (h4f_arr_unitNe h13A)
    hCoc121 hId.2.2.2 (h4f_arr_coc h13A) (h4f_arr_coc h13A) hRT (hAffGerm.2.1.1 hC1 hC3 (h4f_arr_vsrc h13A) (h4f_arr_coc h13A))
  have hStep := hAffGerm.2.1.2.2 hC1 hC3 (h4f_compAff_respects hC1 hId.2.1.1 (h4f_arr_map h13A).1)
    (h4f_arr_unitNe h13A) hCong (hAffGerm.2.2.2.1.2.1 hC1 hC3 h13A)
  exact hAffGerm.2.1.2.2 hC1 hC3 (h4f_compAff_respects hC1 hD.2.1.1 (h4f_arr_map h13A).1) (h4f_arr_unitNe h13A) hAssoc hStep

private lemma h4f_p1Same_symm {a b : Bool} {z w : ℂ} (h : P1Same a z b w) : P1Same b w a z := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hne, hnz, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨hne.symm, inv_ne_zero hnz, (inv_inv z).symm⟩

private lemma h4f_old_cover {ι α₀ : Type} [Fintype α₀]
    {O : IndependentOperatorTuple ι} (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O 0) :
    ∀ a b (q : ℂ × ℂ), ∃ c : α₀, 0 ∈ oldS.atlas.X c ∧
      let τ := O.modPatch (oldS.atlas.index c)
      (a ≠ τ.1 → q.1 ≠ 0) ∧ (b ≠ τ.2 → q.2 ≠ 0) ∧
      let w := p1p1Coord (a, b) τ q; (![w.1, w.2] : H3ModQ) ∈ oldS.atlas.V c := by
  intro a b q; rcases oldS.cover a b q with ⟨c, q', hcX, hq'V, hP1, hP2⟩
  have h1 : (a ≠ (O.modPatch (oldS.atlas.index c)).1 → q.1 ≠ 0) ∧
      (p1p1Coord (a, b) (O.modPatch (oldS.atlas.index c)) q).1 = q' 0 := by
    rcases hP1 with ⟨ha, hq⟩ | ⟨ha, hne, hq⟩
    · exact ⟨fun h => absurd ha h, by simp [p1p1Coord, p1FactorCoord, ha, hq]⟩
    · exact ⟨fun _ => hne, by simp [p1p1Coord, p1FactorCoord, ha]; exact hq.symm⟩
  have h2 : (b ≠ (O.modPatch (oldS.atlas.index c)).2 → q.2 ≠ 0) ∧
      (p1p1Coord (a, b) (O.modPatch (oldS.atlas.index c)) q).2 = q' 1 := by
    rcases hP2 with ⟨hb, hq⟩ | ⟨hb, hne, hq⟩
    · exact ⟨fun h => absurd hb h, by simp [p1p1Coord, p1FactorCoord, hb, hq]⟩
    · exact ⟨fun _ => hne, by simp [p1p1Coord, p1FactorCoord, hb]; exact hq.symm⟩
  have hVec : (![(p1p1Coord (a, b) (O.modPatch (oldS.atlas.index c)) q).1,
      (p1p1Coord (a, b) (O.modPatch (oldS.atlas.index c)) q).2] : H3ModQ) = q' := by
    funext k; match k with | ⟨0, _⟩ => exact h1.2 | ⟨1, _⟩ => exact h2.2
  exact ⟨c, hcX, h1.1, h2.1, by dsimp only; rw [hVec]; exact hq'V⟩

private lemma h4f_oldQ_of_quantizer {Lam : ℂ} {n : ℕ}
    {Q_C : IndependentOperatorTuple (Fin n)}
    (hQC : IsIndependentOperatorObjectV2 Lam Q_C)
    (A_Q : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n) (fun _ : MPt => Q_C) (fun _ => (0 : MPt))
      (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ Q_C.modDom 0 i))
    (hAQ_idx : ∀ i : Fin n, A_Q.index i = i ∧ A_Q.X i = univ ∧
      A_Q.V i = {q | ((q 0, q 1), (1 : ℂ)) ∈ Q_C.modDom 0 i})
    (hAQ_std : ∀ (i : Fin n) (s : MPt), A_Q.standard i s = id)
    (hAQ_fl : ∀ s : MPt, A_Q.flat s ((false, false), false) f1CalibratedConePt = Q_C.coneFrame 0) :
    ∃ oldQ : H4OriginalRootAtEndpointV1 (α := Fin n) Q_C 0,
      oldQ.keep = (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ Q_C.modDom 0 i) := by
  rcases hQC.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with
    ⟨W, hWn, _, _, _, hRoot, _, _, _, hBase, _, hBaseCoc, _⟩
  have h0W : (0 : MPt) ∈ W := mem_of_mem_nhds hWn
  refine ⟨
    { keep := fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ Q_C.modDom 0 i
      atlas := A_Q
      cover := fun l m z => by
        rcases (h4f_mod0 hQC).2.2.2.1 l m z with ⟨i, h1, h2, hIn⟩
        let w := p1p1Coord (l, m) (Q_C.modPatch i) z
        refine ⟨i, ![w.1, w.2], by rw [(hAQ_idx i).2.1]; trivial, ?_, ?_, ?_⟩
        · rw [(hAQ_idx i).2.2]; exact ((h4f_mod0 hQC).2.1 i w 1).mpr ⟨one_ne_zero, hIn⟩
        · rw [(hAQ_idx i).1]
          by_cases hl : l = (Q_C.modPatch i).1
          · exact Or.inl ⟨hl, by simp [w, p1p1Coord, p1FactorCoord, hl]⟩
          · exact Or.inr ⟨hl, h1 hl, by simp [w, p1p1Coord, p1FactorCoord, hl]⟩
        · rw [(hAQ_idx i).1]
          by_cases hm : m = (Q_C.modPatch i).2
          · exact Or.inl ⟨hm, by simp [w, p1p1Coord, p1FactorCoord, hm]⟩
          · exact Or.inr ⟨hm, h2 hm, by simp [w, p1p1Coord, p1FactorCoord, hm]⟩
      standard := fun a _ _ _ _ =>
        ⟨fun v hv => by rw [hAQ_std a 0]; exact hv,
         fun c v _ => by rw [hAQ_std a 0]; exact fun _ _ _ => rfl,
         fun v w _ _ hvw => by rw [hAQ_std a 0]; exact hvw⟩
      rootAnalytic := fun i j q hq => by
        have hA := (hRoot i j (Q_C.modPatch i).1 (Q_C.modPatch i).2 0 h0W (q 0, q 1)
          hq.2.2.2.1 hq.2.2.2.2.1).1
        let L : H3ModQ →L[ℂ] (MPt × (ℂ × ℂ)) :=
          (0 : H3ModQ →L[ℂ] MPt).prod
            ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).prod
              (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)))
        exact AnalyticAt.comp
          (g := fun xp : MPt × (ℂ × ℂ) => Q_C.rootTrans i j xp.1 (Q_C.modPatch i).1 (Q_C.modPatch i).2 xp.2)
          (f := (L : H3ModQ → MPt × (ℂ × ℂ))) hA (L.analyticAt q)
      canonical := fun i j q hq => by
        have hR := hRoot i j (Q_C.modPatch i).1 (Q_C.modPatch i).2 0 h0W (q 0, q 1)
          hq.2.2.2.1 hq.2.2.2.2.1
        exact ⟨hR.2.2.1, (hBase i j).2 0 h0W, hR.2.2.2⟩
      canonicalBase := fun i j k _ _ => hBaseCoc i j k 0 h0W
      reference := hAQ_fl 0 }, rfl⟩

private lemma h4f_counit_selected_gen (hCounit : T_h_4c2c_fixed_mark_root_chart_selected_counit_v1)
    {Lam : ℂ} {ι μ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀]
    (O : IndependentOperatorTuple ι) (Q_C : IndependentOperatorTuple μ)
    (h_to : CalibratedAffineHom ι μ) (h_from : CalibratedAffineHom μ ι)
    (oldO : H4OriginalRootAtEndpointV1 (α := α₀) O 0)
    (oldQ : H4OriginalRootAtEndpointV1 (α := β₀) Q_C 0)
    (hO : IsIndependentOperatorObjectV2 Lam O) (hQC : IsIndependentOperatorObjectV2 Lam Q_C)
    (hToC : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine Q_C) h_to)
    (hFromC : IsCalibratedAffineComparison (opToCalibratedAffine Q_C) (opToCalibratedAffine O) h_from)
    (hRT1 : (h_from.base ∘ h_to.base) =ᶠ[𝓝 (0 : MPt)] id)
    (hRT2 : (h_to.base ∘ h_from.base) =ᶠ[𝓝 (0 : MPt)] id) :
    h4FixedRootChartSelectedPhysicalCounitV1 Lam O Q_C 1 (fun _ => 1) id id
      h_to h_from (fun _ => 0) (fun _ => 0) oldO.atlas oldQ.atlas :=
  hCounit Lam ι μ α₀ β₀ O Q_C 1 (fun _ => 1) id id h_to h_from hO hQC
    zero_lt_one rfl rfl rfl (hasFDerivAt_id (0 : Point)) hToC hFromC hRT1 hRT2
    (fun _ => 0) (fun _ => 0) oldO.atlas oldQ.atlas rfl rfl
    (fun a ha W hWo hWs => ⟨(oldO.standard a ha W hWo hWs).1, (oldO.standard a ha W hWo hWs).2.1⟩)
    (fun a ha W hWo hWs => ⟨(oldQ.standard a ha W hWo hWs).1, (oldQ.standard a ha W hWo hWs).2.1⟩)
    (h4f_old_cover oldO) (h4f_old_cover oldQ) oldO.reference oldQ.reference

private lemma h4f_comp_surj_of_rooted {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {c : OpPhysicalComparison ι κ}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => c.affHom.base 0) rt}
    (hO2 : IsIndependentOperatorObjectV2 Lam O2) (hSky2 : h4HasLocalSkyModuleDataV1 O2 (c.affHom.base 0))
    (hc : IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c Cs Ct) :
    ∀ a b z, ∃ a' b' z',
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY c.affHom.Vtgt c.affHom.fInv
        (O2.Q (c.affHom.base 0) a b z) (O1.Q 0 a' b' z') := by
  have hAt2 := (h4f_cal hO2).1.1
  have hS2 := (hSky2.choose_spec.2.2.2 (c.affHom.base 0) (mem_of_mem_nhds hSky2.choose_spec.1)).1
  rcases hc.2.2.2.2.2.2.2.2.2.2 with ⟨cover, hCov, _⟩
  intro a b z
  rcases hCov a b z with ⟨R, _, w, hSame2, hw⟩
  have hM := (R.P.spec.2.2.2.2.2.2.2.1 ![w.1, w.2] (R.in_parent hw)).2.2
  have hSameQ := hS2.1 _ _ _ _ _ _ ⟨h4f_p1Same_symm hSame2.1, h4f_p1Same_symm hSame2.2⟩
  rcases hM with ⟨p0, hp0s, hp0v, hfp0⟩
  exact ⟨(O1.modPatch R.P.i).1, (O1.modPatch R.P.i).2,
    (R.P.angle ![w.1, w.2] 0, R.P.angle ![w.1, w.2] 1),
    hc.1.2.2.2.2.2.2.2.2.1 _ _ ⟨p0, hp0s, hp0v, h4f_same_trans hAt2 hfp0 hSameQ⟩⟩

private lemma h4f_phys_arrow_inv_sky (hCommonRef : T_h_4c2c_common_refinement_and_arrow_lift_v1)
    {Lam : ℂ} {ι κ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀]
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
    (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0)
    (W2 : Set MPt) (oldT : ∀ x, x ∈ W2 → H4OriginalRootAtEndpointV1 (α := β₀) O2 x)
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hW2o : IsOpen W2)
    (hW2Loc : ∀ x ∈ W2, h4HasLocalSkyModuleDataV1 O2 x ∧ ∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 O2 u)
    (hW2Cone : ∃ f₂ : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
      (∀ x ∈ W2, f1IsConeLocalSystemIso (O2.coneLocSys x) f1TrivialConeLocalSystem (f₂ x) ∧
        f₂ x ((false, false), false) f1CalibratedConePt = O2.coneFrame x ∧ O2.coneFrame x ≠ 0) ∧
      ∀ I z, z ∈ f1SkyConeSlitDom I → AnalyticOnNhd ℂ (fun x => f₂ x I z) W2)
    {h : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin}
    (hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h A)
    (hx2W : h.base 0 ∈ W2) :
    ∀ a b z, ∃ a' b' z',
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv (O2.Q (h.base 0) a b z) (O1.Q 0 a' b' z') := by
  rcases hW2Cone with ⟨f₂, hf2at, hf2an⟩
  rcases hCommonRef.2 O1 O2 rho E phi psi h A oldS (oldT (h.base 0) hx2W) hO1 hO2 hArr
      (hW2Loc _ hx2W).1 (hW2Loc _ hx2W).2 ⟨W2, f₂, hW2o.mem_nhds hx2W, hW2o, hf2at, hf2an⟩ with
    ⟨m, n, O1', O2', ref1, ref2, h_from1, h_to2, comp, γ, δ, fγ, fδ,
     Cs, Ct, N1, N2, old1, old2, hc0, hL⟩
  let _ := fγ; let _ := fδ
  have hO1' := hL.1; have hO2' := hL.2.1
  have hRef1 := hL.2.2.1; have hRef2 := hL.2.2.2.1
  have hSky2' := hL.2.2.2.2.1; have hNear2 := hL.2.2.2.2.2.1
  have l1 := hL.2.2.2.2.2.2; have l2 := l1.2.2.2.2.2.2
  have l3 := l2.2.2.2.2.2.2; have l4 := l3.2.2.2.2.2.2
  have hAt1 := (h4f_cal hO1).1.1; have hAt2 := (h4f_cal hO2).1.1
  have hAt1' := (h4f_cal hO1').1.1; have hAt2' := (h4f_cal hO2').1.1
  have hSurj' := h4f_comp_surj_of_rooted hO2' (by rw [hc0]; exact hSky2') l4.2.2
  rcases l2.2.2.2.2.2.1.1.2 with ⟨W, hW, _, hWeq⟩
  intro a b z
  rcases hSurj' a b z with ⟨a', b', z', hMapInv'⟩
  have hMapFwd' : AtlasMapsTo O1'.OY O1'.phiY O2'.OY O2'.phiY comp.affHom.Vsrc comp.affHom.f
      (O1'.Q 0 a' b' z') (O2'.Q (h.base 0) a b z) := by
    rw [hc0] at hMapInv'; exact l4.2.2.1.2.2.2.2.2.2.2.2.2.1 _ _ hMapInv'
  rcases (hWeq.1 _ _ (hW.2 _ ⟨a', b', z', rfl⟩)).mp hMapFwd' with ⟨p1, hp1s, hp1V, hp1f⟩
  let C1 := opToCalibratedAffine O1; let C2 := opToCalibratedAffine O2
  let hMid := h4CompAffHom C1 h_from1 h
  let hComp := h4CompAffHom C2 hMid h_to2
  have hEx1 : ∃ j1, AtlasInChart C1.O (h_from1.f p1) j1 ∧ atlasCoord C1.phi (h_from1.f p1) j1 ∈ h.Vsrc j1 :=
    hp1V.1.2
  have hEx2 : ∃ j2, AtlasInChart C2.O (hMid.f p1) j2 ∧ atlasCoord C2.phi (hMid.f p1) j2 ∈ h_to2.Vsrc j2 :=
    hp1V.2
  let j1 := hEx1.choose; let p_mid : ι × P9Pt := (j1, atlasCoord C1.phi (h_from1.f p1) j1)
  have hMidEq : hMid.f p1 = h.f p_mid := by
    show (h4CompAffHom C1 h_from1 h).f p1 = h.f p_mid
    simp only [h4CompAffHom, dite_eq_left hEx1]; rfl
  let j2 := hEx2.choose; let q_mid : κ × P9Pt := (j2, atlasCoord C2.phi (hMid.f p1) j2)
  have hCompEq : hComp.f p1 = h_to2.f q_mid := by
    show (h4CompAffHom C2 hMid h_to2).f p1 = h_to2.f q_mid
    simp only [h4CompAffHom, dite_eq_left hEx2]; rfl
  have hqMidU : q_mid.2 ∈ C2.U q_mid.1 := (l2.2.1.2.2.2.1.1 q_mid.1).2 hEx2.choose_spec.2
  have hTo2Map : AtlasMapsTo O2.OY O2.phiY O2'.OY O2'.phiY h_to2.Vsrc h_to2.f
      q_mid (O2'.Q (h.base 0) a b z) :=
    ⟨q_mid, ⟨by show q_mid.2 ∈ C2.O q_mid.1 q_mid.1; rw [(hAt2.2.2.1 q_mid.1).1]; exact hqMidU,
      (hAt2.2.2.1 q_mid.1).2 q_mid.2 hqMidU⟩,
      hEx2.choose_spec.2, by rw [← hCompEq]; exact hp1f⟩
  rcases l2.2.1.2.2.2.2.2.2.2.1 _ _ hTo2Map with ⟨r2, hr2s, _, hr2f⟩
  rcases (hRef1.2.2.2.2.1.self_of_nhds a' b' z').1 with ⟨a0, ha0In, ha0Same⟩
  have hS1' := h4f_same_trans hAt1' (h4f_same_symm hAt1' (h4f_in_same_coord ha0In)) hp1s
  have hS1 : AtlasSame O1.OY O1.phiY (ref1 a0, atlasCoord O1'.phiY (O1'.Q 0 a' b' z') a0) (ref1 p1.1, p1.2) :=
    ⟨(hRef1.2.1 a0 p1.1).1 hS1'.1, (hRef1.2.2.2.2.2.2.1 a0 p1.1 _ hS1'.1).1.symm.trans hS1'.2⟩
  have hQ1_pmid : AtlasSame O1.OY O1.phiY (O1.Q 0 a' b' z') p_mid :=
    h4f_same_trans hAt1
      (by rw [← (congrFun l1.2.2.1 p1)] at hS1; exact h4f_same_trans hAt1 (h4f_same_symm hAt1 ha0Same) hS1)
      (h4f_in_same_coord hEx1.choose_spec.1)
  rcases (hNear2.self_of_nhds.1 a b z).1 with ⟨b0, hb0In, hb0Same⟩
  have hS2' := h4f_same_trans hAt2' (h4f_same_symm hAt2' (h4f_in_same_coord hb0In)) hr2s
  have hS2 : AtlasSame O2.OY O2.phiY (ref2 b0, atlasCoord O2'.phiY (O2'.Q (h.base 0) a b z) b0) (ref2 r2.1, r2.2) :=
    ⟨(hRef2.2.1 b0 r2.1).1 hS2'.1, (hRef2.2.2.2.2.2.2.1 b0 r2.1 _ hS2'.1).1.symm.trans hS2'.2⟩
  have hQ2_qmid : AtlasSame O2.OY O2.phiY (O2.Q (h.base 0) a b z) q_mid := by
    rw [← (congrFun l2.1 r2)] at hS2
    exact h4f_same_trans hAt2 (h4f_same_trans hAt2 (h4f_same_symm hAt2 hb0Same) hS2) hr2f
  have hFpmid : AtlasSame O2.OY O2.phiY (h.f p_mid) (O2.Q (h.base 0) a b z) :=
    h4f_same_trans hAt2
      (by rw [← hMidEq]; exact h4f_in_same_coord hEx2.choose_spec.1)
      (h4f_same_symm hAt2 hQ2_qmid)
  exact ⟨a', b', z', hArr.2.2.2.2.2.2.2.2.1 _ _ ⟨p_mid, hQ1_pmid, hEx1.choose_spec.2, hFpmid⟩⟩

private lemma h4f_part3c3_assemble
    (hCommonRef : T_h_4c2c_common_refinement_and_arrow_lift_v1)
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    {Lam : ℂ} {ι μ κ α₀ β₀ γ₀ : Type} [Fintype α₀] [Fintype β₀] [Fintype γ₀]
    (O : IndependentOperatorTuple ι) (Q_C : IndependentOperatorTuple μ)
    (O2 : IndependentOperatorTuple κ)
    (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
    (oldO : H4OriginalRootAtEndpointV1 (α := α₀) O 0)
    (oldQ : H4OriginalRootAtEndpointV1 (α := β₀) Q_C 0)
    (W2 : Set MPt)
    (oldT : ∀ x, x ∈ W2 → H4OriginalRootAtEndpointV1 (α := γ₀) O2 x)
    (h_to : CalibratedAffineHom ι μ) (h_from : CalibratedAffineHom μ ι)
    (hO : IsIndependentOperatorObjectV2 Lam O)
    (hQC : IsIndependentOperatorObjectV2 Lam Q_C)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hToB : h_to.base = id) (hFromB : h_from.base = id)
    (hToC : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine Q_C) h_to)
    (hFromC : IsCalibratedAffineComparison (opToCalibratedAffine Q_C) (opToCalibratedAffine O) h_from)
    (hRT_O : CalibratedAffineComparisonGermEq (opToCalibratedAffine O) (opToCalibratedAffine O)
      (h4CompAffHom (opToCalibratedAffine Q_C) h_to h_from) (idCalibratedAffineHom (opToCalibratedAffine O)))
    (hRT_Q : CalibratedAffineComparisonGermEq (opToCalibratedAffine Q_C) (opToCalibratedAffine Q_C)
      (h4CompAffHom (opToCalibratedAffine O) h_from h_to) (idCalibratedAffineHom (opToCalibratedAffine Q_C)))
    (hW2o : IsOpen W2)
    (hW2Loc : ∀ x ∈ W2, h4HasLocalSkyModuleDataV1 O2 x ∧ ∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 O2 u)
    (hW2Cone : ∃ f₂ : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
      (∀ x ∈ W2, f1IsConeLocalSystemIso (O2.coneLocSys x) f1TrivialConeLocalSystem (f₂ x) ∧
        f₂ x ((false, false), false) f1CalibratedConePt = O2.coneFrame x ∧ O2.coneFrame x ≠ 0) ∧
      ∀ I z, z ∈ f1SkyConeSlitDom I → AnalyticOnNhd ℂ (fun x => f₂ x I z) W2)
    (hW2InO : ∀ (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin),
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O) (opToCalibratedAffine O2) rho E phi psi h A → h.base 0 ∈ W2)
    (hW2InQ : ∀ (h : CalibratedAffineHom μ κ) (A : FullSpinGroup.Spin),
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine Q_C) (opToCalibratedAffine O2) rho E phi psi h A → h.base 0 ∈ W2)
    (RO_T : Type)
    (projO : RO_T → Σ (n1 n2 : ℕ), IndependentOperatorTuple (Fin n1) × IndependentOperatorTuple (Fin n2) ×
      (Fin n1 → ι) × (Fin n2 → κ) × CalibratedAffineHom (Fin n1) ι × CalibratedAffineHom κ (Fin n2) ×
      OpPhysicalComparison (Fin n1) (Fin n2))
    (RO : RO_T → RO_T → Prop)
    (RQ_T : Type)
    (projQ : RQ_T → Σ (n1 n2 : ℕ), IndependentOperatorTuple (Fin n1) × IndependentOperatorTuple (Fin n2) ×
      (Fin n1 → μ) × (Fin n2 → κ) × CalibratedAffineHom (Fin n1) μ × CalibratedAffineHom κ (Fin n2) ×
      OpPhysicalComparison (Fin n1) (Fin n2))
    (RQ : RQ_T → RQ_T → Prop)
    (hCalEqO : Equivalence (fun q1 q2 : {q : CalibratedAffineHom ι κ × FullSpinGroup.Spin //
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O) (opToCalibratedAffine O2) rho E phi psi q.1 q.2} =>
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O) (opToCalibratedAffine O2) q1.1 q2.1))
    (toCalO : Quot RO ≃ Quot (fun q1 q2 : {q : CalibratedAffineHom ι κ × FullSpinGroup.Spin //
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O) (opToCalibratedAffine O2) rho E phi psi q.1 q.2} =>
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O) (opToCalibratedAffine O2) q1.1 q2.1))
    (baseArrowO : RO_T → {q : CalibratedAffineHom ι κ × FullSpinGroup.Spin //
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O) (opToCalibratedAffine O2) rho E phi psi q.1 q.2})
    (liftO : {q : CalibratedAffineHom ι κ × FullSpinGroup.Spin //
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O) (opToCalibratedAffine O2) rho E phi psi q.1 q.2} → RO_T)
    (hToCalIffO : ∀ (d : RO_T) (q : {q : CalibratedAffineHom ι κ × FullSpinGroup.Spin //
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O) (opToCalibratedAffine O2) rho E phi psi q.1 q.2}),
      toCalO (Quot.mk RO d) = Quot.mk _ q ↔
        CalibratedAffinePhysicalArrowGermEq
          (opToCalibratedAffine (projO d).2.2.1) (opToCalibratedAffine (projO d).2.2.2.1)
          ((projO d).2.2.2.2.2.2.2.2.affHom, (projO d).2.2.2.2.2.2.2.2.spin)
          (h4CompAffHom (opToCalibratedAffine O2)
            (h4CompAffHom (opToCalibratedAffine O) (projO d).2.2.2.2.2.2.1 q.1.1) (projO d).2.2.2.2.2.2.2.1, q.1.2))
    (hCommonIffO : ∀ d1 d2 : RO_T, RO d1 d2 ↔ toCalO (Quot.mk RO d1) = toCalO (Quot.mk RO d2))
    (hBaseO : ∀ d : RO_T,
      (baseArrowO d).1.2 = (projO d).2.2.2.2.2.2.2.2.spin ∧
      toCalO (Quot.mk RO d) = Quot.mk _ (baseArrowO d) ∧
      CalibratedAffinePhysicalArrowGermEq
        (opToCalibratedAffine (projO d).2.2.1) (opToCalibratedAffine (projO d).2.2.2.1)
        ((projO d).2.2.2.2.2.2.2.2.affHom, (projO d).2.2.2.2.2.2.2.2.spin)
        (h4CompAffHom (opToCalibratedAffine O2)
          (h4CompAffHom (opToCalibratedAffine O) (projO d).2.2.2.2.2.2.1 (baseArrowO d).1.1) (projO d).2.2.2.2.2.2.2.1,
          (projO d).2.2.2.2.2.2.2.2.spin))
    (hLiftO : ∀ q, toCalO (Quot.mk RO (liftO q)) = Quot.mk _ q)
    (toCalQ : Quot RQ ≃ Quot (fun q1 q2 : {q : CalibratedAffineHom μ κ × FullSpinGroup.Spin //
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine Q_C) (opToCalibratedAffine O2) rho E phi psi q.1 q.2} =>
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine Q_C) (opToCalibratedAffine O2) q1.1 q2.1))
    (baseArrowQ : RQ_T → {q : CalibratedAffineHom μ κ × FullSpinGroup.Spin //
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine Q_C) (opToCalibratedAffine O2) rho E phi psi q.1 q.2})
    (liftQ : {q : CalibratedAffineHom μ κ × FullSpinGroup.Spin //
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine Q_C) (opToCalibratedAffine O2) rho E phi psi q.1 q.2} → RQ_T)
    (hToCalIffQ : ∀ (d : RQ_T) (q : {q : CalibratedAffineHom μ κ × FullSpinGroup.Spin //
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine Q_C) (opToCalibratedAffine O2) rho E phi psi q.1 q.2}),
      toCalQ (Quot.mk RQ d) = Quot.mk _ q ↔
        CalibratedAffinePhysicalArrowGermEq
          (opToCalibratedAffine (projQ d).2.2.1) (opToCalibratedAffine (projQ d).2.2.2.1)
          ((projQ d).2.2.2.2.2.2.2.2.affHom, (projQ d).2.2.2.2.2.2.2.2.spin)
          (h4CompAffHom (opToCalibratedAffine O2)
            (h4CompAffHom (opToCalibratedAffine Q_C) (projQ d).2.2.2.2.2.2.1 q.1.1) (projQ d).2.2.2.2.2.2.2.1, q.1.2))
    (hCommonIffQ : ∀ d1 d2 : RQ_T, RQ d1 d2 ↔ toCalQ (Quot.mk RQ d1) = toCalQ (Quot.mk RQ d2))
    (hBaseQ : ∀ d : RQ_T,
      (baseArrowQ d).1.2 = (projQ d).2.2.2.2.2.2.2.2.spin ∧
      toCalQ (Quot.mk RQ d) = Quot.mk _ (baseArrowQ d) ∧
      CalibratedAffinePhysicalArrowGermEq
        (opToCalibratedAffine (projQ d).2.2.1) (opToCalibratedAffine (projQ d).2.2.2.1)
        ((projQ d).2.2.2.2.2.2.2.2.affHom, (projQ d).2.2.2.2.2.2.2.2.spin)
        (h4CompAffHom (opToCalibratedAffine O2)
          (h4CompAffHom (opToCalibratedAffine Q_C) (projQ d).2.2.2.2.2.2.1 (baseArrowQ d).1.1) (projQ d).2.2.2.2.2.2.2.1,
          (projQ d).2.2.2.2.2.2.2.2.spin))
    (hLiftQ : ∀ q, toCalQ (Quot.mk RQ (liftQ q)) = Quot.mk _ q) :
    let C := opToCalibratedAffine O
    let C_Q := opToCalibratedAffine Q_C
    let C2 := opToCalibratedAffine O2
    let CalAffO := {q : CalibratedAffineHom ι κ × FullSpinGroup.Spin //
      IsCalibratedAffinePhysicalArrow C C2 rho E phi psi q.1 q.2}
    let CalAffGermRelO : CalAffO → CalAffO → Prop := fun q1 q2 =>
      CalibratedAffinePhysicalArrowGermEq C C2 q1.1 q2.1
    let QCalAffO := Quot CalAffGermRelO
    let CalAffQ := {q : CalibratedAffineHom μ κ × FullSpinGroup.Spin //
      IsCalibratedAffinePhysicalArrow C_Q C2 rho E phi psi q.1 q.2}
    let CalAffGermRelQ : CalAffQ → CalAffQ → Prop := fun q1 q2 =>
      CalibratedAffinePhysicalArrowGermEq C_Q C2 q1.1 q2.1
    let QCalAffQ := Quot CalAffGermRelQ
    ∃ (Φ_cal : QCalAffO ≃ QCalAffQ) (Φ_op : Quot RO ≃ Quot RQ),
      (∀ (q : CalAffO),
        ∃ hq : IsCalibratedAffinePhysicalArrow C_Q C2 rho E phi psi
            (h4CompAffHom C h_from q.1.1) q.1.2,
          Φ_cal (Quot.mk _ q) = Quot.mk _ ⟨(h4CompAffHom C h_from q.1.1, q.1.2), hq⟩) ∧
      (∀ (q : CalAffQ),
        ∃ hq : IsCalibratedAffinePhysicalArrow C C2 rho E phi psi
            (h4CompAffHom C_Q h_to q.1.1) q.1.2,
          Φ_cal.symm (Quot.mk _ q) = Quot.mk _ ⟨(h4CompAffHom C_Q h_to q.1.1, q.1.2), hq⟩) ∧
      (∀ (dO : RO_T) (dQ : RQ_T),
        Φ_op (Quot.mk _ dO) = Quot.mk _ dQ ↔
          ∃ (hO : CalibratedAffineHom ι κ),
            IsCalibratedAffinePhysicalArrow C C2 rho E phi psi hO (projO dO).2.2.2.2.2.2.2.2.spin ∧
            CalibratedAffinePhysicalArrowGermEq
              (opToCalibratedAffine (projO dO).2.2.1) (opToCalibratedAffine (projO dO).2.2.2.1)
              ((projO dO).2.2.2.2.2.2.2.2.affHom, (projO dO).2.2.2.2.2.2.2.2.spin)
              (h4CompAffHom C2 (h4CompAffHom C (projO dO).2.2.2.2.2.2.1 hO) (projO dO).2.2.2.2.2.2.2.1,
                (projO dO).2.2.2.2.2.2.2.2.spin) ∧
            CalibratedAffinePhysicalArrowGermEq
              (opToCalibratedAffine (projQ dQ).2.2.1) (opToCalibratedAffine (projQ dQ).2.2.2.1)
              ((projQ dQ).2.2.2.2.2.2.2.2.affHom, (projQ dQ).2.2.2.2.2.2.2.2.spin)
              (h4CompAffHom C2
                (h4CompAffHom C_Q (projQ dQ).2.2.2.2.2.2.1 (h4CompAffHom C h_from hO))
                (projQ dQ).2.2.2.2.2.2.2.1,
                (projO dO).2.2.2.2.2.2.2.2.spin)) ∧
      (∀ (dQ : RQ_T) (dO : RO_T),
        Φ_op.symm (Quot.mk _ dQ) = Quot.mk _ dO ↔
          ∃ (hQ : CalibratedAffineHom μ κ),
            IsCalibratedAffinePhysicalArrow C_Q C2 rho E phi psi hQ (projQ dQ).2.2.2.2.2.2.2.2.spin ∧
            CalibratedAffinePhysicalArrowGermEq
              (opToCalibratedAffine (projQ dQ).2.2.1) (opToCalibratedAffine (projQ dQ).2.2.2.1)
              ((projQ dQ).2.2.2.2.2.2.2.2.affHom, (projQ dQ).2.2.2.2.2.2.2.2.spin)
              (h4CompAffHom C2 (h4CompAffHom C_Q (projQ dQ).2.2.2.2.2.2.1 hQ) (projQ dQ).2.2.2.2.2.2.2.1,
                (projQ dQ).2.2.2.2.2.2.2.2.spin) ∧
            CalibratedAffinePhysicalArrowGermEq
              (opToCalibratedAffine (projO dO).2.2.1) (opToCalibratedAffine (projO dO).2.2.2.1)
              ((projO dO).2.2.2.2.2.2.2.2.affHom, (projO dO).2.2.2.2.2.2.2.2.spin)
              (h4CompAffHom C2
                (h4CompAffHom C (projO dO).2.2.2.2.2.2.1 (h4CompAffHom C_Q h_to hQ))
                (projO dO).2.2.2.2.2.2.2.1,
                (projQ dQ).2.2.2.2.2.2.2.2.spin)) ∧
      (∀ (h : CalibratedAffineHom ι κ)
        (h1 : IsCalibratedAffinePhysicalArrow C C2 rho E phi psi h 1)
        (hC : IsCalibratedAffinePhysicalArrow C C2 rho E phi psi h FullSpinGroup.central)
        (d1 dC : RO_T),
        CalibratedAffinePhysicalArrowGermEq
          (opToCalibratedAffine (projO d1).2.2.1) (opToCalibratedAffine (projO d1).2.2.2.1)
          ((projO d1).2.2.2.2.2.2.2.2.affHom, (projO d1).2.2.2.2.2.2.2.2.spin)
          (h4CompAffHom C2 (h4CompAffHom C (projO d1).2.2.2.2.2.2.1 h) (projO d1).2.2.2.2.2.2.2.1, 1) →
        CalibratedAffinePhysicalArrowGermEq
          (opToCalibratedAffine (projO dC).2.2.1) (opToCalibratedAffine (projO dC).2.2.2.1)
          ((projO dC).2.2.2.2.2.2.2.2.affHom, (projO dC).2.2.2.2.2.2.2.2.spin)
          (h4CompAffHom C2 (h4CompAffHom C (projO dC).2.2.2.2.2.2.1 h) (projO dC).2.2.2.2.2.2.2.1,
            FullSpinGroup.central) →
        (Quot.mk CalAffGermRelO ⟨(h, 1), h1⟩ : QCalAffO) ≠
          Quot.mk CalAffGermRelO ⟨(h, FullSpinGroup.central), hC⟩ ∧
        Φ_cal (Quot.mk CalAffGermRelO ⟨(h, 1), h1⟩) ≠
          Φ_cal (Quot.mk CalAffGermRelO ⟨(h, FullSpinGroup.central), hC⟩) ∧
        (Quot.mk RO d1 : Quot RO) ≠ Quot.mk RO dC ∧
        Φ_op (Quot.mk RO d1) ≠ Φ_op (Quot.mk RO dC)) ∧
      (∀ (eO : Quot RO ≃ QCalAffO) (eQ : Quot RQ ≃ QCalAffQ),
        (∀ (d : RO_T) (q : CalAffO),
          eO (Quot.mk _ d) = Quot.mk _ q ↔
            CalibratedAffinePhysicalArrowGermEq
              (opToCalibratedAffine (projO d).2.2.1) (opToCalibratedAffine (projO d).2.2.2.1)
              ((projO d).2.2.2.2.2.2.2.2.affHom, (projO d).2.2.2.2.2.2.2.2.spin)
              (h4CompAffHom C2 (h4CompAffHom C (projO d).2.2.2.2.2.2.1 q.1.1) (projO d).2.2.2.2.2.2.2.1,
                q.1.2)) →
        (∀ (d : RQ_T) (q : CalAffQ),
          eQ (Quot.mk _ d) = Quot.mk _ q ↔
            CalibratedAffinePhysicalArrowGermEq
              (opToCalibratedAffine (projQ d).2.2.1) (opToCalibratedAffine (projQ d).2.2.2.1)
              ((projQ d).2.2.2.2.2.2.2.2.affHom, (projQ d).2.2.2.2.2.2.2.2.spin)
              (h4CompAffHom C2 (h4CompAffHom C_Q (projQ d).2.2.2.2.2.2.1 q.1.1) (projQ d).2.2.2.2.2.2.2.1,
                q.1.2)) →
        ∀ z : Quot RO, eQ (Φ_op z) = Φ_cal (eO z)) := by
  intro C C_Q C2 CalAffO CalAffGermRelO QCalAffO CalAffQ CalAffGermRelQ QCalAffQ
  have hC := h4f_cal hO; have hCQ := h4f_cal hQC; have hC2 := h4f_cal hO2
  have hQCalIffO := h4f_quot_eq_iff hCalEqO
  have hInvFrom := h4f_counit_inv_sky hCQ hC hFromB hToB hFromC hToC hRT_O
  have hInvTo := h4f_counit_inv_sky hC hCQ hToB hFromB hToC hFromC hRT_Q
  have hInvO : ∀ q : CalAffO, ∀ a b z, ∃ a' b' z',
      AtlasMapsTo C2.O C2.phi C.O C.phi q.1.1.Vtgt q.1.1.fInv (C2.Q (q.1.1.base 0) a b z) (C.Q 0 a' b' z') :=
    fun q => h4f_phys_arrow_inv_sky hCommonRef O O2 rho E phi psi oldO W2 oldT hO hO2 hW2o hW2Loc hW2Cone
      q.2 (hW2InO q.1.1 q.1.2 q.2)
  have hInvQ : ∀ q : CalAffQ, ∀ a b z, ∃ a' b' z',
      AtlasMapsTo C2.O C2.phi C_Q.O C_Q.phi q.1.1.Vtgt q.1.1.fInv (C2.Q (q.1.1.base 0) a b z) (C_Q.Q 0 a' b' z') :=
    fun q => h4f_phys_arrow_inv_sky hCommonRef Q_C O2 rho E phi psi oldQ W2 oldT hQC hO2 hW2o hW2Loc hW2Cone
      q.2 (hW2InQ q.1.1 q.1.2 q.2)
  let mapOQ0 : CalAffO → CalAffQ := fun q =>
    ⟨(h4CompAffHom C h_from q.1.1, q.1.2),
      (hAffGerm.2.2.2.1.2.2.1 hCQ hC hC2 hFromB hFromC q.2 hInvFrom (hInvO q)).1⟩
  let mapQO0 : CalAffQ → CalAffO := fun q =>
    ⟨(h4CompAffHom C_Q h_to q.1.1, q.1.2),
      (hAffGerm.2.2.2.1.2.2.1 hC hCQ hC2 hToB hToC q.2 hInvTo (hInvQ q)).1⟩
  let toQ : QCalAffO → QCalAffQ := Quot.lift (fun q => Quot.mk CalAffGermRelQ (mapOQ0 q)) fun q1 q2 h =>
    Quot.sound ⟨hAffGerm.2.2.1 hCQ hC hC2 hFromC.1.continuousAt hFromC.2.1 hFromC.2.2.2.1 hFromC.2.2.2.1
      (h4f_arr_vsrc q1.2) (h4f_arr_vsrc q2.2) hFromC.2.2.2.2.2.1 hFromC.2.2.2.2.2.1 (h4f_arr_map q1.2) (h4f_arr_map q2.2)
      (h4f_cmp_sky hFromB hFromC) (h4f_cmp_unitNe hFromC) (h4f_cmp_unitNe hFromC) (h4f_arr_unitNe q1.2) (h4f_arr_unitNe q2.2)
      hFromC.2.2.2.2.2.2.2.2.2.2.2.1 hFromC.2.2.2.2.2.2.2.2.2.2.2.1 (h4f_arr_coc q1.2) (h4f_arr_coc q2.2)
      (hAffGerm.2.1.1 hCQ hC hFromC.2.2.2.1 hFromC.2.2.2.2.2.2.2.2.2.2.2.1) h.1, h.2⟩
  let toO : QCalAffQ → QCalAffO := Quot.lift (fun q => Quot.mk CalAffGermRelO (mapQO0 q)) fun q1 q2 h =>
    Quot.sound ⟨hAffGerm.2.2.1 hC hCQ hC2 hToC.1.continuousAt hToC.2.1 hToC.2.2.2.1 hToC.2.2.2.1
      (h4f_arr_vsrc q1.2) (h4f_arr_vsrc q2.2) hToC.2.2.2.2.2.1 hToC.2.2.2.2.2.1 (h4f_arr_map q1.2) (h4f_arr_map q2.2)
      (h4f_cmp_sky hToB hToC) (h4f_cmp_unitNe hToC) (h4f_cmp_unitNe hToC) (h4f_arr_unitNe q1.2) (h4f_arr_unitNe q2.2)
      hToC.2.2.2.2.2.2.2.2.2.2.2.1 hToC.2.2.2.2.2.2.2.2.2.2.2.1 (h4f_arr_coc q1.2) (h4f_arr_coc q2.2)
      (hAffGerm.2.1.1 hC hCQ hToC.2.2.2.1 hToC.2.2.2.2.2.2.2.2.2.2.2.1) h.1, h.2⟩
  let Φ_cal : QCalAffO ≃ QCalAffQ :=
    { toFun := toQ, invFun := toO,
      left_inv := fun z => by rcases Quot.exists_rep z with ⟨q, rfl⟩
                              exact Quot.sound ⟨h4f_counit_roundtrip_germ hAffGerm hC hCQ hC2 hToB hFromB hToC hFromC hRT_O q.2, rfl⟩,
      right_inv := fun z => by rcases Quot.exists_rep z with ⟨q, rfl⟩
                               exact Quot.sound ⟨h4f_counit_roundtrip_germ hAffGerm hCQ hC hC2 hFromB hToB hFromC hToC hRT_Q q.2, rfl⟩ }
  let toOpQ : Quot RO → Quot RQ :=
    Quot.lift (fun dO => Quot.mk RQ (liftQ (mapOQ0 (baseArrowO dO)))) fun d1 d2 h => by
      apply Quot.sound; rw [hCommonIffQ, hLiftQ, hLiftQ]
      have hEq : Quot.mk CalAffGermRelO (baseArrowO d1) = Quot.mk CalAffGermRelO (baseArrowO d2) := by
        rw [← (hBaseO d1).2.1, ← (hBaseO d2).2.1]; exact (hCommonIffO d1 d2).mp h
      exact congrArg Φ_cal hEq
  let toOpO : Quot RQ → Quot RO :=
    Quot.lift (fun dQ => Quot.mk RO (liftO (mapQO0 (baseArrowQ dQ)))) fun d1 d2 h => by
      apply Quot.sound; rw [hCommonIffO, hLiftO, hLiftO]
      have hEq : Quot.mk CalAffGermRelQ (baseArrowQ d1) = Quot.mk CalAffGermRelQ (baseArrowQ d2) := by
        rw [← (hBaseQ d1).2.1, ← (hBaseQ d2).2.1]; exact (hCommonIffQ d1 d2).mp h
      exact congrArg Φ_cal.symm hEq
  have hCommToCal : ∀ z : Quot RO, toCalQ (toOpQ z) = Φ_cal (toCalO z) := fun z => by
    rcases Quot.exists_rep z with ⟨dO, rfl⟩
    show toCalQ (Quot.mk RQ (liftQ (mapOQ0 (baseArrowO dO)))) = Φ_cal (toCalO (Quot.mk RO dO))
    rw [hLiftQ, (hBaseO dO).2.1]; rfl
  have hCommToCalInv : ∀ z : Quot RQ, toCalO (toOpO z) = Φ_cal.symm (toCalQ z) := fun z => by
    rcases Quot.exists_rep z with ⟨dQ, rfl⟩
    show toCalO (Quot.mk RO (liftO (mapQO0 (baseArrowQ dQ)))) = Φ_cal.symm (toCalQ (Quot.mk RQ dQ))
    rw [hLiftO, (hBaseQ dQ).2.1]; rfl
  let Φ_op : Quot RO ≃ Quot RQ :=
    { toFun := toOpQ, invFun := toOpO,
      left_inv := fun z => toCalO.injective (by rw [hCommToCalInv, hCommToCal, Φ_cal.symm_apply_apply]),
      right_inv := fun z => toCalQ.injective (by rw [hCommToCal, hCommToCalInv, Φ_cal.apply_symm_apply]) }
  refine ⟨Φ_cal, Φ_op, fun q => ⟨(mapOQ0 q).2, rfl⟩, fun q => ⟨(mapQO0 q).2, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro dO dQ; constructor
    · intro hEq
      have hQ : toCalQ (Quot.mk RQ dQ) = Quot.mk CalAffGermRelQ (mapOQ0 (baseArrowO dO)) := by
        rw [← hEq]; exact hLiftQ (mapOQ0 (baseArrowO dO))
      have hSpin := (hBaseO dO).1
      exact ⟨(baseArrowO dO).1.1, hSpin ▸ (baseArrowO dO).2, (hBaseO dO).2.2,
        by have hG := (hToCalIffQ dQ (mapOQ0 (baseArrowO dO))).mp hQ; rw [hSpin] at hG; exact hG⟩
    · rintro ⟨hO_, hArrO_, hGermO_, hGermQ_⟩
      have hEqO : toCalO (Quot.mk RO dO) = Quot.mk CalAffGermRelO ⟨(hO_, (projO dO).2.2.2.2.2.2.2.2.spin), hArrO_⟩ :=
        (hToCalIffO dO ⟨(hO_, (projO dO).2.2.2.2.2.2.2.2.spin), hArrO_⟩).mpr hGermO_
      exact toCalQ.injective ((hCommToCal (Quot.mk RO dO)).trans <|
        (congrArg Φ_cal hEqO).trans
          ((hToCalIffQ dQ (mapOQ0 ⟨(hO_, (projO dO).2.2.2.2.2.2.2.2.spin), hArrO_⟩)).mpr hGermQ_).symm)
  · intro dQ dO; constructor
    · intro hEq
      have hO' : toCalO (Quot.mk RO dO) = Quot.mk CalAffGermRelO (mapQO0 (baseArrowQ dQ)) := by
        rw [← hEq]; exact hLiftO (mapQO0 (baseArrowQ dQ))
      have hSpin := (hBaseQ dQ).1
      exact ⟨(baseArrowQ dQ).1.1, hSpin ▸ (baseArrowQ dQ).2, (hBaseQ dQ).2.2,
        by have hG := (hToCalIffO dO (mapQO0 (baseArrowQ dQ))).mp hO'; rw [hSpin] at hG; exact hG⟩
    · rintro ⟨hQ_, hArrQ_, hGermQ_, hGermO_⟩
      have hEqQ : toCalQ (Quot.mk RQ dQ) = Quot.mk CalAffGermRelQ ⟨(hQ_, (projQ dQ).2.2.2.2.2.2.2.2.spin), hArrQ_⟩ :=
        (hToCalIffQ dQ ⟨(hQ_, (projQ dQ).2.2.2.2.2.2.2.2.spin), hArrQ_⟩).mpr hGermQ_
      exact toCalO.injective ((hCommToCalInv (Quot.mk RQ dQ)).trans <|
        (congrArg Φ_cal.symm hEqQ).trans
          ((hToCalIffO dO (mapQO0 ⟨(hQ_, (projQ dQ).2.2.2.2.2.2.2.2.spin), hArrQ_⟩)).mpr hGermO_).symm)
  · intro h h1 hC_ d1 dC hd1 hdC
    have hSepCal : (Quot.mk CalAffGermRelO ⟨(h, 1), h1⟩ : QCalAffO) ≠
        Quot.mk CalAffGermRelO ⟨(h, FullSpinGroup.central), hC_⟩ := fun heq =>
      FullSpinGroup.central_ne_one ((hQCalIffO _ _).mp heq).2.symm
    have hSepOp : (Quot.mk RO d1 : Quot RO) ≠ Quot.mk RO dC := fun heq => by
      have h1' := (hToCalIffO d1 ⟨(h, 1), h1⟩).mpr hd1
      have hC' := (hToCalIffO dC ⟨(h, FullSpinGroup.central), hC_⟩).mpr hdC
      exact hSepCal (h1'.symm.trans ((congrArg toCalO heq).trans hC'))
    exact ⟨hSepCal, fun heq => hSepCal (Φ_cal.injective heq), hSepOp, fun heq => hSepOp (Φ_op.injective heq)⟩
  · intro eO eQ heO heQ z
    rcases Quot.exists_rep z with ⟨dO, rfl⟩
    have heO_eq : eO (Quot.mk RO dO) = Quot.mk CalAffGermRelO (baseArrowO dO) :=
      (heO dO (baseArrowO dO)).mpr ((hToCalIffO dO (baseArrowO dO)).mp (hBaseO dO).2.1)
    let dQ := liftQ (mapOQ0 (baseArrowO dO))
    have heQ_eq : eQ (Quot.mk RQ dQ) = Quot.mk CalAffGermRelQ (mapOQ0 (baseArrowO dO)) :=
      (heQ dQ (mapOQ0 (baseArrowO dO))).mpr ((hToCalIffQ dQ (mapOQ0 (baseArrowO dO))).mp (hLiftQ _))
    rw [heO_eq]; exact heQ_eq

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

private lemma h4f_part3c3_step
    (hCommonRef : T_h_4c2c_common_refinement_and_arrow_lift_v1)
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    {Lam : ℂ} {ι μ κ α₀ β₀ γ₀ : Type} [Fintype α₀] [Fintype β₀] [Fintype γ₀]
    (O : IndependentOperatorTuple ι) (Q_C : IndependentOperatorTuple μ)
    (O2 : IndependentOperatorTuple κ)
    (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
    (oldO : H4OriginalRootAtEndpointV1 (α := α₀) O 0)
    (oldQ : H4OriginalRootAtEndpointV1 (α := β₀) Q_C 0)
    (W2 : Set MPt)
    (oldT : ∀ x, x ∈ W2 → H4OriginalRootAtEndpointV1 (α := γ₀) O2 x)
    (h_to : CalibratedAffineHom ι μ) (h_from : CalibratedAffineHom μ ι)
    (hO : IsIndependentOperatorObjectV2 Lam O)
    (hQC : IsIndependentOperatorObjectV2 Lam Q_C)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hToB : h_to.base = id) (hFromB : h_from.base = id)
    (hToC : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine Q_C) h_to)
    (hFromC : IsCalibratedAffineComparison (opToCalibratedAffine Q_C) (opToCalibratedAffine O) h_from)
    (hRT_O : CalibratedAffineComparisonGermEq (opToCalibratedAffine O) (opToCalibratedAffine O)
      (h4CompAffHom (opToCalibratedAffine Q_C) h_to h_from) (idCalibratedAffineHom (opToCalibratedAffine O)))
    (hRT_Q : CalibratedAffineComparisonGermEq (opToCalibratedAffine Q_C) (opToCalibratedAffine Q_C)
      (h4CompAffHom (opToCalibratedAffine O) h_from h_to) (idCalibratedAffineHom (opToCalibratedAffine Q_C)))
    (hW2o : IsOpen W2)
    (hW2Loc : ∀ x ∈ W2, h4HasLocalSkyModuleDataV1 O2 x ∧ ∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 O2 u)
    (hW2Cone : ∃ f₂ : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
      (∀ x ∈ W2, f1IsConeLocalSystemIso (O2.coneLocSys x) f1TrivialConeLocalSystem (f₂ x) ∧
        f₂ x ((false, false), false) f1CalibratedConePt = O2.coneFrame x ∧ O2.coneFrame x ≠ 0) ∧
      ∀ I z, z ∈ f1SkyConeSlitDom I → AnalyticOnNhd ℂ (fun x => f₂ x I z) W2)
    (hW2InO : ∀ (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin),
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O) (opToCalibratedAffine O2) rho E phi psi h A → h.base 0 ∈ W2)
    (hW2InQ : ∀ (h : CalibratedAffineHom μ κ) (A : FullSpinGroup.Spin),
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine Q_C) (opToCalibratedAffine O2) rho E phi psi h A → h.base 0 ∈ W2)
    (mkR : ∀ {ν α' : Type} [Fintype α']
      (O1 : IndependentOperatorTuple ν),
      H4OriginalRootAtEndpointV1 (α := α') O1 0 → Type)
    (mkProj : ∀ {ν α' : Type} [Fintype α']
      (O1 : IndependentOperatorTuple ν)
      (oldS : H4OriginalRootAtEndpointV1 (α := α') O1 0),
      mkR O1 oldS → Σ (n1 n2 : ℕ),
        IndependentOperatorTuple (Fin n1) × IndependentOperatorTuple (Fin n2) ×
        (Fin n1 → ν) × (Fin n2 → κ) ×
        CalibratedAffineHom (Fin n1) ν × CalibratedAffineHom κ (Fin n2) ×
        OpPhysicalComparison (Fin n1) (Fin n2))
    (mkE : ∀ {ν α' : Type} [Fintype α']
      (O1 : IndependentOperatorTuple ν)
      (oldS : H4OriginalRootAtEndpointV1 (α := α') O1 0),
      mkR O1 oldS → mkR O1 oldS → Prop)
    (h2b : ∀ {ν α' : Type} [Fintype α']
      (O1 : IndependentOperatorTuple ν)
      (oldS : H4OriginalRootAtEndpointV1 (α := α') O1 0),
      IsIndependentOperatorObjectV2 Lam O1 →
      (∀ (h : CalibratedAffineHom ν κ) (A : FullSpinGroup.Spin),
        IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h A →
          h.base 0 ∈ W2) →
      Equivalence (fun q1 q2 : {q : CalibratedAffineHom ν κ × FullSpinGroup.Spin //
        IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi q.1 q.2} =>
        CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) q1.1 q2.1) ∧
      ∃ (e : Quot (mkE O1 oldS) ≃ Quot (fun q1 q2 : {q : CalibratedAffineHom ν κ × FullSpinGroup.Spin //
          IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi q.1 q.2} =>
          CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2) q1.1 q2.1))
        (baseArrow : mkR O1 oldS → {q : CalibratedAffineHom ν κ × FullSpinGroup.Spin //
          IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi q.1 q.2})
        (liftOp : {q : CalibratedAffineHom ν κ × FullSpinGroup.Spin //
          IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi q.1 q.2} →
          mkR O1 oldS),
        (∀ (d : mkR O1 oldS) (q : {q : CalibratedAffineHom ν κ × FullSpinGroup.Spin //
          IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi q.1 q.2}),
          e (Quot.mk _ d) = Quot.mk _ q ↔
            CalibratedAffinePhysicalArrowGermEq
              (opToCalibratedAffine (mkProj O1 oldS d).2.2.1) (opToCalibratedAffine (mkProj O1 oldS d).2.2.2.1)
              ((mkProj O1 oldS d).2.2.2.2.2.2.2.2.affHom, (mkProj O1 oldS d).2.2.2.2.2.2.2.2.spin)
              (h4CompAffHom (opToCalibratedAffine O2)
                (h4CompAffHom (opToCalibratedAffine O1) (mkProj O1 oldS d).2.2.2.2.2.2.1 q.1.1)
                (mkProj O1 oldS d).2.2.2.2.2.2.2.1, q.1.2)) ∧
        (∀ d1 d2 : mkR O1 oldS, mkE O1 oldS d1 d2 ↔ e (Quot.mk _ d1) = e (Quot.mk _ d2)) ∧
        (∀ d : mkR O1 oldS,
          (baseArrow d).1.2 = (mkProj O1 oldS d).2.2.2.2.2.2.2.2.spin ∧
          e (Quot.mk _ d) = Quot.mk _ (baseArrow d) ∧
          CalibratedAffinePhysicalArrowGermEq
            (opToCalibratedAffine (mkProj O1 oldS d).2.2.1) (opToCalibratedAffine (mkProj O1 oldS d).2.2.2.1)
            ((mkProj O1 oldS d).2.2.2.2.2.2.2.2.affHom, (mkProj O1 oldS d).2.2.2.2.2.2.2.2.spin)
            (h4CompAffHom (opToCalibratedAffine O2)
              (h4CompAffHom (opToCalibratedAffine O1) (mkProj O1 oldS d).2.2.2.2.2.2.1 (baseArrow d).1.1)
              (mkProj O1 oldS d).2.2.2.2.2.2.2.1, (mkProj O1 oldS d).2.2.2.2.2.2.2.2.spin)) ∧
        (∀ q, e (Quot.mk _ (liftOp q)) = Quot.mk _ q)) :
    let C := opToCalibratedAffine O
    let C_Q := opToCalibratedAffine Q_C
    let C2 := opToCalibratedAffine O2
    let CalAffO := {q : CalibratedAffineHom ι κ × FullSpinGroup.Spin //
      IsCalibratedAffinePhysicalArrow C C2 rho E phi psi q.1 q.2}
    let CalAffGermRelO : CalAffO → CalAffO → Prop := fun q1 q2 =>
      CalibratedAffinePhysicalArrowGermEq C C2 q1.1 q2.1
    let QCalAffO := Quot CalAffGermRelO
    let CalAffQ := {q : CalibratedAffineHom μ κ × FullSpinGroup.Spin //
      IsCalibratedAffinePhysicalArrow C_Q C2 rho E phi psi q.1 q.2}
    let CalAffGermRelQ : CalAffQ → CalAffQ → Prop := fun q1 q2 =>
      CalibratedAffinePhysicalArrowGermEq C_Q C2 q1.1 q2.1
    let QCalAffQ := Quot CalAffGermRelQ
    let RootedOpRefO := mkR O oldO
    let CommonRefOpEquivO := mkE O oldO
    let QRootedOpRefO := Quot CommonRefOpEquivO
    let RootedOpRefQ := mkR Q_C oldQ
    let CommonRefOpEquivQ := mkE Q_C oldQ
    let QRootedOpRefQ := Quot CommonRefOpEquivQ
    ∃ (Φ_cal : QCalAffO ≃ QCalAffQ) (Φ_op : QRootedOpRefO ≃ QRootedOpRefQ),
      (∀ (q : CalAffO),
        ∃ hq : IsCalibratedAffinePhysicalArrow C_Q C2 rho E phi psi
            (h4CompAffHom C h_from q.1.1) q.1.2,
          Φ_cal (Quot.mk _ q) = Quot.mk _ ⟨(h4CompAffHom C h_from q.1.1, q.1.2), hq⟩) ∧
      (∀ (q : CalAffQ),
        ∃ hq : IsCalibratedAffinePhysicalArrow C C2 rho E phi psi
            (h4CompAffHom C_Q h_to q.1.1) q.1.2,
          Φ_cal.symm (Quot.mk _ q) = Quot.mk _ ⟨(h4CompAffHom C_Q h_to q.1.1, q.1.2), hq⟩) ∧
      (∀ (dO : RootedOpRefO) (dQ : RootedOpRefQ),
        Φ_op (Quot.mk _ dO) = Quot.mk _ dQ ↔
          ∃ (hO : CalibratedAffineHom ι κ),
            IsCalibratedAffinePhysicalArrow C C2 rho E phi psi hO (mkProj O oldO dO).2.2.2.2.2.2.2.2.spin ∧
            CalibratedAffinePhysicalArrowGermEq
              (opToCalibratedAffine (mkProj O oldO dO).2.2.1) (opToCalibratedAffine (mkProj O oldO dO).2.2.2.1)
              ((mkProj O oldO dO).2.2.2.2.2.2.2.2.affHom, (mkProj O oldO dO).2.2.2.2.2.2.2.2.spin)
              (h4CompAffHom C2 (h4CompAffHom C (mkProj O oldO dO).2.2.2.2.2.2.1 hO) (mkProj O oldO dO).2.2.2.2.2.2.2.1,
                (mkProj O oldO dO).2.2.2.2.2.2.2.2.spin) ∧
            CalibratedAffinePhysicalArrowGermEq
              (opToCalibratedAffine (mkProj Q_C oldQ dQ).2.2.1) (opToCalibratedAffine (mkProj Q_C oldQ dQ).2.2.2.1)
              ((mkProj Q_C oldQ dQ).2.2.2.2.2.2.2.2.affHom, (mkProj Q_C oldQ dQ).2.2.2.2.2.2.2.2.spin)
              (h4CompAffHom C2
                (h4CompAffHom C_Q (mkProj Q_C oldQ dQ).2.2.2.2.2.2.1 (h4CompAffHom C h_from hO))
                (mkProj Q_C oldQ dQ).2.2.2.2.2.2.2.1,
                (mkProj O oldO dO).2.2.2.2.2.2.2.2.spin)) ∧
      (∀ (dQ : RootedOpRefQ) (dO : RootedOpRefO),
        Φ_op.symm (Quot.mk _ dQ) = Quot.mk _ dO ↔
          ∃ (hQ : CalibratedAffineHom μ κ),
            IsCalibratedAffinePhysicalArrow C_Q C2 rho E phi psi hQ (mkProj Q_C oldQ dQ).2.2.2.2.2.2.2.2.spin ∧
            CalibratedAffinePhysicalArrowGermEq
              (opToCalibratedAffine (mkProj Q_C oldQ dQ).2.2.1) (opToCalibratedAffine (mkProj Q_C oldQ dQ).2.2.2.1)
              ((mkProj Q_C oldQ dQ).2.2.2.2.2.2.2.2.affHom, (mkProj Q_C oldQ dQ).2.2.2.2.2.2.2.2.spin)
              (h4CompAffHom C2 (h4CompAffHom C_Q (mkProj Q_C oldQ dQ).2.2.2.2.2.2.1 hQ) (mkProj Q_C oldQ dQ).2.2.2.2.2.2.2.1,
                (mkProj Q_C oldQ dQ).2.2.2.2.2.2.2.2.spin) ∧
            CalibratedAffinePhysicalArrowGermEq
              (opToCalibratedAffine (mkProj O oldO dO).2.2.1) (opToCalibratedAffine (mkProj O oldO dO).2.2.2.1)
              ((mkProj O oldO dO).2.2.2.2.2.2.2.2.affHom, (mkProj O oldO dO).2.2.2.2.2.2.2.2.spin)
              (h4CompAffHom C2
                (h4CompAffHom C (mkProj O oldO dO).2.2.2.2.2.2.1 (h4CompAffHom C_Q h_to hQ))
                (mkProj O oldO dO).2.2.2.2.2.2.2.1,
                (mkProj Q_C oldQ dQ).2.2.2.2.2.2.2.2.spin)) ∧
      (∀ (h : CalibratedAffineHom ι κ)
        (h1 : IsCalibratedAffinePhysicalArrow C C2 rho E phi psi h 1)
        (hC : IsCalibratedAffinePhysicalArrow C C2 rho E phi psi h FullSpinGroup.central)
        (d1 dC : RootedOpRefO),
        CalibratedAffinePhysicalArrowGermEq
          (opToCalibratedAffine (mkProj O oldO d1).2.2.1) (opToCalibratedAffine (mkProj O oldO d1).2.2.2.1)
          ((mkProj O oldO d1).2.2.2.2.2.2.2.2.affHom, (mkProj O oldO d1).2.2.2.2.2.2.2.2.spin)
          (h4CompAffHom C2 (h4CompAffHom C (mkProj O oldO d1).2.2.2.2.2.2.1 h) (mkProj O oldO d1).2.2.2.2.2.2.2.1, 1) →
        CalibratedAffinePhysicalArrowGermEq
          (opToCalibratedAffine (mkProj O oldO dC).2.2.1) (opToCalibratedAffine (mkProj O oldO dC).2.2.2.1)
          ((mkProj O oldO dC).2.2.2.2.2.2.2.2.affHom, (mkProj O oldO dC).2.2.2.2.2.2.2.2.spin)
          (h4CompAffHom C2 (h4CompAffHom C (mkProj O oldO dC).2.2.2.2.2.2.1 h) (mkProj O oldO dC).2.2.2.2.2.2.2.1,
            FullSpinGroup.central) →
        (Quot.mk CalAffGermRelO ⟨(h, 1), h1⟩ : QCalAffO) ≠
          Quot.mk CalAffGermRelO ⟨(h, FullSpinGroup.central), hC⟩ ∧
        Φ_cal (Quot.mk CalAffGermRelO ⟨(h, 1), h1⟩) ≠
          Φ_cal (Quot.mk CalAffGermRelO ⟨(h, FullSpinGroup.central), hC⟩) ∧
        (Quot.mk CommonRefOpEquivO d1 : QRootedOpRefO) ≠ Quot.mk CommonRefOpEquivO dC ∧
        Φ_op (Quot.mk CommonRefOpEquivO d1) ≠ Φ_op (Quot.mk CommonRefOpEquivO dC)) ∧
      (∀ (eO : QRootedOpRefO ≃ QCalAffO) (eQ : QRootedOpRefQ ≃ QCalAffQ),
        (∀ (d : RootedOpRefO) (q : CalAffO),
          eO (Quot.mk _ d) = Quot.mk _ q ↔
            CalibratedAffinePhysicalArrowGermEq
              (opToCalibratedAffine (mkProj O oldO d).2.2.1) (opToCalibratedAffine (mkProj O oldO d).2.2.2.1)
              ((mkProj O oldO d).2.2.2.2.2.2.2.2.affHom, (mkProj O oldO d).2.2.2.2.2.2.2.2.spin)
              (h4CompAffHom C2 (h4CompAffHom C (mkProj O oldO d).2.2.2.2.2.2.1 q.1.1) (mkProj O oldO d).2.2.2.2.2.2.2.1,
                q.1.2)) →
        (∀ (d : RootedOpRefQ) (q : CalAffQ),
          eQ (Quot.mk _ d) = Quot.mk _ q ↔
            CalibratedAffinePhysicalArrowGermEq
              (opToCalibratedAffine (mkProj Q_C oldQ d).2.2.1) (opToCalibratedAffine (mkProj Q_C oldQ d).2.2.2.1)
              ((mkProj Q_C oldQ d).2.2.2.2.2.2.2.2.affHom, (mkProj Q_C oldQ d).2.2.2.2.2.2.2.2.spin)
              (h4CompAffHom C2 (h4CompAffHom C_Q (mkProj Q_C oldQ d).2.2.2.2.2.2.1 q.1.1) (mkProj Q_C oldQ d).2.2.2.2.2.2.2.1,
                q.1.2)) →
        ∀ z : QRootedOpRefO, eQ (Φ_op z) = Φ_cal (eO z)) := by
  rcases h2b O oldO hO hW2InO with ⟨hCalEqO, toCalO, baseArrowO, liftO, hToCalIffO, hCommonIffO, hBaseO, hLiftO⟩
  rcases h2b Q_C oldQ hQC hW2InQ with ⟨_, toCalQ, baseArrowQ, liftQ, hToCalIffQ, hCommonIffQ, hBaseQ, hLiftQ⟩
  exact h4f_part3c3_assemble hCommonRef hAffGerm O Q_C O2 rho E phi psi oldO oldQ W2 oldT
    h_to h_from hO hQC hO2 hToB hFromB hToC hFromC hRT_O hRT_Q hW2o hW2Loc hW2Cone hW2InO hW2InQ
    (mkR O oldO) (mkProj O oldO) (mkE O oldO) (mkR Q_C oldQ) (mkProj Q_C oldQ) (mkE Q_C oldQ)
    hCalEqO toCalO baseArrowO liftO hToCalIffO hCommonIffO hBaseO hLiftO
    toCalQ baseArrowQ liftQ hToCalIffQ hCommonIffQ hBaseQ hLiftQ

theorem S_h_4c2c_counit_hom_bijection_helper_v1_v1
    (hRefRestr : T_h_4c2c_refinement_restriction_v1)
    (hCommonRef : T_h_4c2c_common_refinement_and_arrow_lift_v1)
    (hAffGerm : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (hQuant : T_h_4c1_direct_rooted_quantizer_v1)
    (hCounit : T_h_4c2c_fixed_mark_root_chart_selected_counit_v1) :
    T_h_4c2c_counit_hom_bijection_helper_v1 := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part (3c.1): Universal direct quantizer `Q(C)` independent of `O`, with H.4 counit for every `O` over `C`
    intro Lam ι C hC
    rcases hQuant Lam ι C hC with
      ⟨n, Q_C, h_to, h_from, hQC, _, _, he0, hbeta0, _, _, _, _, hToB, hFromB, hToC, hFromC,
       hRT_O, hRT_Q, A_Q, hAQ_idx, hAQ_std, _, hAQ_fl⟩
    rcases h4f_oldQ_of_quantizer hQC A_Q hAQ_idx hAQ_std hAQ_fl with ⟨oldQ, _⟩
    refine ⟨n, Q_C, h_to, h_from, oldQ, hQC, he0, hbeta0, hToB, hFromB, hToC, hFromC, hRT_O, hRT_Q, ?_⟩
    intro α₀ _ O oldS hO hOC
    exact h4f_counit_selected_gen hCounit O Q_C h_to h_from oldS oldQ hO hQC
      (hOC.symm ▸ hToC) (hOC.symm ▸ hFromC)
      (Filter.Eventually.of_forall fun x => by simp [hToB, hFromB])
      (Filter.Eventually.of_forall fun x => by simp [hToB, hFromB])
  · -- Part (3c.2): Universal fixed-mark rooted physical counit for ANY independently admitted `(O, Q_C)`
    intro Lam ι μ α₀ β₀ _ _ O Q_C oldO oldQ h_to h_from _ _ hO hQC hToC hFromC hRT1 hRT2
    exact h4f_counit_selected_gen hCounit O Q_C h_to h_from oldO oldQ hO hQC hToC hFromC hRT1 hRT2
  · -- Part (3c.3): Genuine operator-level precomposition bijection `Φ_op : QRootedOpRefO ≃ QRootedOpRefQ`
    intro Lam ι μ κ α₀ β₀ γ₀ _ _ _ O Q_C O2 rho E phi psi oldO oldQ W2 oldT h_to h_from
      C C_Q C2 hO hQC hO2 hToB hFromB hToC hFromC hRT_O hRT_Q hW2o hW2Loc hW2Cone hW2InO hW2InQ
      CalAffO CalAffGermRelO QCalAffO CalAffQ CalAffGermRelQ QCalAffQ
      mkRootedOpRef mkCommonRefOpEquiv
      RootedOpRefO CommonRefOpEquivO QRootedOpRefO RootedOpRefQ CommonRefOpEquivQ QRootedOpRefQ
    refine h4f_part3c3_step hCommonRef hAffGerm O Q_C O2 rho E phi psi oldO oldQ W2 oldT
      h_to h_from hO hQC hO2 hToB hFromB hToC hFromC hRT_O hRT_Q hW2o hW2Loc hW2Cone hW2InO hW2InQ
      mkRootedOpRef (fun _ _ d => d.1) mkCommonRefOpEquiv ?_
    intro ν α' _ O1 oldS hO1 hW2In
    let C1 := opToCalibratedAffine O1
    let CalAff := {q : CalibratedAffineHom ν κ × FullSpinGroup.Spin //
      IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi q.1 q.2}
    let CalAffGermRel : CalAff → CalAff → Prop := fun q1 q2 =>
      CalibratedAffinePhysicalArrowGermEq C1 C2 q1.1 q2.1
    let QCalAff := Quot CalAffGermRel
    have hCalEq : Equivalence CalAffGermRel := h4f_calAff_equiv hAffGerm (h4f_cal hO1) (h4f_cal hO2)
    have hQCalIff : ∀ q1 q2 : CalAff, Quot.mk CalAffGermRel q1 = Quot.mk CalAffGermRel q2 ↔
        CalAffGermRel q1 q2 := h4f_quot_eq_iff hCalEq
    let baseArrow : mkRootedOpRef O1 oldS → CalAff := fun d =>
      let hb := d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      ⟨(hb.choose, d.1.2.2.2.2.2.2.2.2.spin), hb.choose_spec.1⟩
    let toCal0 : mkRootedOpRef O1 oldS → QCalAff := fun d => Quot.mk CalAffGermRel (baseArrow d)
    have hToCalIff : ∀ (d : mkRootedOpRef O1 oldS) (q : CalAff),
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
    have hCommonIff : ∀ d1 d2 : mkRootedOpRef O1 oldS, mkCommonRefOpEquiv O1 oldS d1 d2 ↔ toCal0 d1 = toCal0 d2 := by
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
    let toCal : Quot (mkCommonRefOpEquiv O1 oldS) → QCalAff :=
      Quot.lift toCal0 (fun d1 d2 h => (hCommonIff d1 d2).mp h)
    have hLiftEx : ∀ q : CalAff, ∃ d : mkRootedOpRef O1 oldS,
        toCal (Quot.mk (mkCommonRefOpEquiv O1 oldS) d) = Quot.mk CalAffGermRel q := by
      rintro ⟨⟨h, A⟩, hArr⟩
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
      let d : mkRootedOpRef O1 oldS := ⟨⟨m, n, O1', O2', ref1, ref2, h_from1, h_to2, comp⟩,
        hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, by rw [hc0]; exact hL.2.2.2.2.1, by rw [hc0]; exact hL.2.2.2.2.2.1,
        l1.1, l1.2.1, l1.2.2.1, l1.2.2.2.1, l1.2.2.2.2.1, l1.2.2.2.2.2.1, l2.1, l2.2.1, by rw [hc0]; exact l2.2.2.1,
        ⟨h, by rw [l2.2.2.2.2.1]; exact hArr, hc0.symm, ⟨l2.2.2.2.2.2.1.1, rfl⟩⟩,
        ⟨hx2', γ, δ, fγ, fδ, Cs, Ct', N1, N2', old1, old2, l3.1, hAnchT',
          l3.2.2.1, hIdx2', l3.2.2.2.2.1, hFl2', l4.1, hSame2', hRoot'⟩⟩
      exact ⟨d, (hToCalIff d ⟨(h, A), hArr⟩).mpr l2.2.2.2.2.2.1⟩
    let liftOp : CalAff → mkRootedOpRef O1 oldS := fun q => (hLiftEx q).choose
    have hLiftSpec : ∀ q : CalAff, toCal (Quot.mk (mkCommonRefOpEquiv O1 oldS) (liftOp q)) = Quot.mk CalAffGermRel q :=
      fun q => (hLiftEx q).choose_spec
    have hBij : Function.Bijective toCal :=
      ⟨fun x y hxy => by
         rcases Quot.exists_rep x with ⟨d1, rfl⟩; rcases Quot.exists_rep y with ⟨d2, rfl⟩
         exact Quot.sound ((hCommonIff d1 d2).mpr hxy),
       fun z => by
         rcases Quot.exists_rep z with ⟨q, rfl⟩
         exact ⟨Quot.mk (mkCommonRefOpEquiv O1 oldS) (liftOp q), hLiftSpec q⟩⟩
    let e : Quot (mkCommonRefOpEquiv O1 oldS) ≃ QCalAff := Equiv.ofBijective toCal hBij
    exact ⟨hCalEq, e, baseArrow, liftOp, hToCalIff, hCommonIff,
      fun d => ⟨rfl, rfl, d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec.2.2⟩, hLiftSpec⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
