module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_ray_affine_pullback_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6a_curved_lt_bundle_and_beta_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c2_chart_generic_can_aff_nat_v1

/-!
# Solution of `T_j_6e_h3c2_chart_generic_can_aff_nat_v1`

The proof of `h3a1` (2a-aff) with the canonical chart of `Can(ℛ(O₂))` replaced by an arbitrary
admissible chart: the moving left/right composition lemmas of `h3a1` (1) are chart-generic, and
the uniqueness of physical arrows comes from `T_5_7` applied to a ray model of `g`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma h3c2_arrow_radius_shrink {ι κ : Type}
    {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    {ρ₁ ρ₂ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hball : ψ (h.base 0) ∈ Metric.ball (0 : Point) ρ₁)
    (hArr : IsCalibratedAffinePhysicalArrow C₁ C₂ ρ₂ E φ ψ h s) :
    IsCalibratedAffinePhysicalArrow C₁ C₂ ρ₁ E φ ψ h s :=
  ⟨hArr.1, hball, hArr.2.2⟩

private lemma h3c2_ray_model (hj6a : T_j_6a_curved_lt_bundle_and_beta_v1)
    {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} {g : MetricField}
    (hO : IsIndependentOperatorObjectV2 Λ O)
    (hRec : CalibratedAffineRecovers (opToCalibratedAffine O) g)
    (hg : IsMarkedEinsteinGerm Λ g) {G : Prop}
    (k : ∀ (κ : Type) (_ : Fintype κ) (S : RayTuple κ),
      IsRayObjectT Λ S → RayRecoversT S g → G) : G := by
  have hT := hj6a.2.2.2.2.2 Λ ι O g hO hRec hg
  rcases hT with ⟨κ, hfin, _, S, _, _, _, _, _, _, hspec⟩
  exact k κ hfin S hspec.1.1 hspec.1.2.1

private lemma h3c2_equiv57 (h57 : T_5_7_calibrated_affine_equivalence_v1)
    {Λ : ℂ} {κ κ' : Type} (hfin : Fintype κ')
    {C₂ : CalibratedAffineTuple κ} {S₂ : RayTuple κ'} {g₂ : MetricField}
    (hC₂ : IsCalibratedAffineObject Λ C₂) (hRec₂ : CalibratedAffineRecovers C₂ g₂)
    (hS₂ : IsRayObjectT Λ S₂) (hSR₂ : RayRecoversT S₂ g₂)
    {hN₂ : MetricField} {ρ₂ : ℝ} {E₂ : Point → Matrix Index Index ℂ} {φ₂ ψ₂ : Point → Point}
    (hAdm : IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂) {G : Prop}
    (k : ∀ ρ₂' : ℝ, 0 < ρ₂' →
      (∀ (ι ι' : Type) (_ : Fintype ι') (C₁ : CalibratedAffineTuple ι) (S₁ : RayTuple ι')
          (g₁ : MetricField),
        IsCalibratedAffineObject Λ C₁ → CalibratedAffineRecovers C₁ g₁ →
        IsRayObjectT Λ S₁ → RayRecoversT S₁ g₁ →
        ∀ ρ' : ℝ, 0 < ρ' → ρ' ≤ ρ₂' →
        (∀ (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin),
          IsCalibratedAffinePhysicalArrow C₁ C₂ ρ' E₂ φ₂ ψ₂ h A →
          IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ h.base A) ∧
        (∀ (h₁ h₂ : CalibratedAffineHom ι κ) (A₁ A₂ : FullSpinGroup.Spin),
          IsCalibratedAffinePhysicalArrow C₁ C₂ ρ' E₂ φ₂ ψ₂ h₁ A₁ →
          IsCalibratedAffinePhysicalArrow C₁ C₂ ρ' E₂ φ₂ ψ₂ h₂ A₂ →
          h₁.base =ᶠ[𝓝 (0 : Point)] h₂.base → A₁ = A₂ →
          CalibratedAffinePhysicalArrowGermEq C₁ C₂ (h₁, A₁) (h₂, A₂)) ∧
        ∃ eSrc : {p : Point × FullSpinGroup.Spin //
              p.1 ∈ Metric.ball (0 : Point) ρ' ∧
              IsSourceArrow Λ (germRecordPair Λ g₂) p.1 p.2 (germRecordPair Λ g₁)} ≃
            Quot (fun q₁ q₂ : {q : CalibratedAffineHom ι κ × FullSpinGroup.Spin //
                IsCalibratedAffinePhysicalArrow C₁ C₂ ρ' E₂ φ₂ ψ₂ q.1 q.2} =>
              CalibratedAffinePhysicalArrowGermEq C₁ C₂ q₁.1 q₂.1),
          ∀ q : {q : CalibratedAffineHom ι κ × FullSpinGroup.Spin //
              IsCalibratedAffinePhysicalArrow C₁ C₂ ρ' E₂ φ₂ ψ₂ q.1 q.2},
            (eSrc.symm (Quot.mk _ q)).1 = (ψ₂ (q.1.1.base 0), q.1.2)) → G) : G := by
  have hT := h57.2.1.2 Λ κ κ' hfin C₂ S₂ g₂ hC₂ hRec₂ hS₂ hSR₂ hN₂ ρ₂ E₂ φ₂ ψ₂ hAdm
  rcases hT with ⟨ρ₂', hpos, _, _, hEq, _⟩
  refine k ρ₂' hpos (fun ι ι' hfin₁ C₁ S₁ g₁ hC₁ hR₁ hS₁ hSR₁ ρ' hp hl => ?_)
  have H := hEq ι ι' hfin₁ C₁ S₁ g₁ hC₁ hR₁ hS₁ hSR₁ ρ' hp hl
  refine ⟨fun h A hA => (H.1 h A hA).1, H.2.1, ?_⟩
  have H3 := H.2.2
  rcases H3 with ⟨_, _, _, e, _, _, _, _, _, _, hInv, _, _, _⟩
  exact ⟨e, hInv⟩

private lemma h3c2_unpack_beta_entry {Λ : ℂ} {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} {root : H4OriginalRootAtEndpointV1 (α := α) O 0}
    {Can : J6eCanonicalModelAssignment} {E : J6eObjectBetaEntry Λ O root Can}
    (hB : IsValidJ6eObjectBetaEntry Λ O root Can E) :
    CalibratedAffineRecovers (opToCalibratedAffine O) E.gE ∧
    IsCalibratedAffineComparison (opToCalibratedAffine O)
      (opToCalibratedAffine (Can Λ E.gE E.hgE).Q_can) E.data.h_beta ∧
    E.data.h_beta.base = id ∧
    IsCalibratedAffineComparison (opToCalibratedAffine (Can Λ E.gE E.hgE).Q_can)
      (opToCalibratedAffine O) E.data.h_betaInv ∧
    E.data.h_betaInv.base = id ∧
    E.data.h_betaInv.Vsrc = E.data.h_beta.Vtgt :=
  ⟨hB.1,
   hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

private lemma h3c2_unpack_beta_tail {Λ : ℂ} {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} {root : H4OriginalRootAtEndpointV1 (α := α) O 0}
    {Can : J6eCanonicalModelAssignment} {E : J6eObjectBetaEntry Λ O root Can}
    (hB : IsValidJ6eObjectBetaEntry Λ O root Can E) :
    IsOpen E.data.W_beta ∧ (0 : MPt) ∈ E.data.W_beta ∧ E.data.W_beta ⊆ (Can Λ E.gE E.hgE).W_can ∧
    (∃ f_O : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
      (∀ x ∈ E.data.W_beta,
        f1IsConeLocalSystemIso (O.coneLocSys x) f1TrivialConeLocalSystem (f_O x) ∧
        f_O x ((false, false), false) f1CalibratedConePt = O.coneFrame x ∧
        O.coneFrame x ≠ 0) ∧
      (∀ I, ∀ z ∈ f1SkyConeSlitDom I, AnalyticOnNhd ℂ (fun x => f_O x I z) E.data.W_beta)) ∧
    (∀ x ∈ E.data.W_beta, h4HasLocalSkyModuleDataV1 O x ∧ (∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 O u)) ∧
    0 < E.data.ρ_O ∧
    j6eCalPullbackAdm Λ (opToCalibratedAffine O) E.gE (Can Λ E.gE E.hgE).hN_can E.data.ρ_O (Can Λ E.gE E.hgE).E_can (Can Λ E.gE E.hgE).φ_can (Can Λ E.gE E.hgE).ψ_can ∧
    j6eCalPullbackAdm Λ (opToCalibratedAffine (Can Λ E.gE E.hgE).Q_can) E.gE (Can Λ E.gE E.hgE).hN_can E.data.ρ_O (Can Λ E.gE E.hgE).E_can (Can Λ E.gE E.hgE).φ_can (Can Λ E.gE E.hgE).ψ_can := by
  have hT := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1,
    fun x hx => ⟨(hT.2.2.2.2.1 x hx).1, (hT.2.2.2.2.1 x hx).2.1⟩,
    hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.2.1⟩

theorem S_j_6e_h3c2_chart_generic_can_aff_nat_v1_v1
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (h83pb : T_8_3_ray_affine_pullback_v1)
    (hj6a : T_j_6a_curved_lt_bundle_and_beta_v1)
    (hh3a1 : T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1) :
    T_j_6e_h3c2_chart_generic_can_aff_nat_v1 := by
  intro Can β hCan hβ Λ ι₂ α₂ _ _ O₂ root₂ hO₂ g hN ρ₀ E φ ψ B₂ M₂ C_O₂ C_Qcan₂
    hg hRecO₂ hRecQ₂ hρ₀ hAdmO₂ hAdmQ₂
  have hM₂ := hCan Λ B₂.gE B₂.hgE
  have hB₂ := hβ Λ O₂ root₂ hO₂
  have hQcan₂ : IsIndependentOperatorObjectV2 Λ M₂.Q_can := hM₂.2.2.1.2.2.2.2.2.2.1
  have hC_Qcan₂ : IsCalibratedAffineObject Λ C_Qcan₂ := hQcan₂.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hT5 := h3c2_unpack_beta_entry hB₂
  have hT5b := h3c2_unpack_beta_tail hB₂
  have hWbeta₂_o := hT5b.1
  have h0_Wbeta₂ := hT5b.2.1
  have hWbeta₂_sub := hT5b.2.2.1
  have hR := hh3a1.1.1 hT5.2.1 hT5.2.2.1 hT5.2.2.2.1 hT5.2.2.2.2.1 hT5.2.2.2.2.2 hAdmO₂ hAdmQ₂
  obtain ⟨W_pb₂, hWpb₂_o, h0_Wpb₂, hCompR₂⟩ := hR
  refine h3c2_ray_model hj6a hO₂ hRecO₂ hg (fun κ_ray₂ hfin_ray₂ S_ray₂ hSray₂ hSray₂_rec => ?_)
  have hT8 := h83pb.1 Λ κ_ray₂ hfin_ray₂ S_ray₂ hSray₂ g hSray₂_rec hN ρ₀ E φ ψ hAdmO₂.1
  refine Exists.elim hT8 (fun ρ_adm hT8' => ?_)
  refine h3c2_equiv57 h57 hfin_ray₂ hC_Qcan₂ hRecQ₂ hSray₂ hSray₂_rec hT8'.2.2
    (fun ρ_Q2 hρQ2_pos hEquiv_Q2 => ?_)
  have hW_pre : φ ⁻¹' (W_pb₂ ∩ B₂.data.W_beta) ∈ 𝓝 (0 : Point) :=
    hAdmO₂.1.2.2.1.continuousAt.preimage_mem_nhds
      (by rw [hAdmO₂.1.2.2.2.1]; exact (hWpb₂_o.inter hWbeta₂_o).mem_nhds ⟨h0_Wpb₂, h0_Wbeta₂⟩)
  refine Exists.elim (Metric.mem_nhds_iff.mp hW_pre) (fun ρ_W hT11 => ?_)
  let δ : ℝ := min ρ₀ (min ρ_Q2 ρ_W)
  have hδ_pos : 0 < δ := lt_min hρ₀ (lt_min hρQ2_pos hT11.1)
  have hδ_le_Q2 : δ ≤ ρ_Q2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_W : δ ≤ ρ_W := (min_le_right _ _).trans (min_le_right _ _)
  have hδ_in_W : ∀ x : MPt, ψ x ∈ Metric.ball (0 : Point) δ → φ (ψ x) = x →
      x ∈ W_pb₂ ∧ x ∈ B₂.data.W_beta ∧ x ∈ M₂.W_can := fun x hball hφψ => by
    have hmem : φ (ψ x) ∈ W_pb₂ ∩ B₂.data.W_beta := hT11.2 (Metric.ball_subset_ball hδ_le_W hball)
    rw [hφψ] at hmem
    exact ⟨hmem.1, hmem.2, hWbeta₂_sub hmem.2⟩
  refine ⟨δ, hδ_pos, min_le_left _ _, fun x hb hφψ => (hδ_in_W x hb hφψ).2, ?_⟩
  intro ι₁ α₁ _ O₁ root₁ hO₁ ρ' h s B₁ M₁ C_O₁ C_Qcan₁ h_CanRf _ hρ'_le hArr hball
  have hM₁ := hCan Λ B₁.gE B₁.hgE
  have hB₁ := hβ Λ O₁ root₁ hO₁
  have hQcan₁ : IsIndependentOperatorObjectV2 Λ M₁.Q_can := hM₁.2.2.1.2.2.2.2.2.2.1
  have hC_O₁ : IsCalibratedAffineObject Λ C_O₁ := hO₁.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hC_Qcan₁ : IsCalibratedAffineObject Λ C_Qcan₁ := hQcan₁.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hT12 := h3c2_unpack_beta_entry hB₁
  have h0_Wpb : h.base 0 ∈ W_pb₂ := (hδ_in_W (h.base 0) hball hArr.2.2.1).1
  have hSide1 := hCompR₂ hC_O₁ hρ'_le hArr h0_Wpb
  have hCanRf := hh3a1.1.2 hC_Qcan₁ hC_O₁ hT12.2.2.2.1 hT12.2.2.2.2.1 hAdmQ₂ hρ'_le hSide1.2
  have hSide2 := hh3a1.1.2 hC_O₁ hC_Qcan₁ hT12.2.1 hT12.2.2.1 hAdmQ₂ hρ'_le hCanRf.2
  have hSide1_δ := h3c2_arrow_radius_shrink (by rw [hSide1.1]; exact hball) hSide1.2
  have hSide2_δ := h3c2_arrow_radius_shrink (by rw [hSide2.1, hCanRf.1, hSide1.1]; exact hball) hSide2.2
  refine h3c2_ray_model hj6a hO₁ hT12.1 B₁.hgE (fun κ_ray₁ hfin_ray₁ S_ray₁ hSray₁ hSray₁_rec => ?_)
  have hNatSq : CalibratedAffinePhysicalArrowGermEq C_O₁ C_Qcan₂
      (h4CompAffHom C_O₂ h B₂.data.h_beta, s)
      (h4CompAffHom C_Qcan₁ B₁.data.h_beta h_CanRf, s) :=
    (hEquiv_Q2 ι₁ κ_ray₁ hfin_ray₁ C_O₁ S_ray₁ B₁.gE hC_O₁ hT12.1 hSray₁ hSray₁_rec
      δ hδ_pos hδ_le_Q2).2.1 _ _ s s hSide1_δ hSide2_δ
      (by rw [hSide1.1, hSide2.1, hCanRf.1, hSide1.1]) rfl
  exact ⟨hCanRf.1.trans hSide1.1, hCanRf.2, hSide1.2, hSide2.2, hNatSq⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
