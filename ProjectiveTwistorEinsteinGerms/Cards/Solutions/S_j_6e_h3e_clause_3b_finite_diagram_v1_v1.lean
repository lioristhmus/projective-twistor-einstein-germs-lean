module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_ray_affine_pullback_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_cover_and_anchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_rooted_composition_and_coherence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6a_curved_lt_bundle_and_beta_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m1_moving_domain_restr_and_shadow_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b_moving_actual_nat_square_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3e_clause_3b_finite_diagram_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma h3e_arrow_radius_shrink {ι κ : Type}
    {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    {ρ ρ' : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hball : ψ (h.base 0) ∈ Metric.ball (0 : Point) ρ')
    (hArr : IsCalibratedAffinePhysicalArrow C₁ C₂ ρ E φ ψ h s) :
    IsCalibratedAffinePhysicalArrow C₁ C₂ ρ' E φ ψ h s :=
  ⟨hArr.1, hball, hArr.2.2⟩

theorem S_j_6e_h3e_clause_3b_finite_diagram_v1_v1
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (h83pb : T_8_3_ray_affine_pullback_v1)
    (hCoverAnc : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hS2 : T_h_4c2c_moving_rooted_composition_and_coherence_v1)
    (hj6a : T_j_6a_curved_lt_bundle_and_beta_v1)
    (hh3m1 : T_j_6e_h3m1_moving_domain_restr_and_shadow_v1)
    (hh3a1 : T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1)
    (hh3b : T_j_6e_h3b_moving_actual_nat_square_v1) :
    T_j_6e_h3e_clause_3b_finite_diagram_v1 := by
  intro Can β hCan hβ Λ V E _ _ src tgt ι _ α_r _ O root hO B M
  -- For each vertex v, collect:
  --   (a) h3a1 uniform radius δ_aff v and edgewise naturality builder,
  --   (b) h3b.1 uniform radius δ_sq v and general J6eActualNaturalitySquare builder,
  --   (c) T_5_7 radius δ_eq v for calibrated-affine arrow germ uniqueness into (M v).Q_can.
  have hVert : ∀ v : V,
      ∃ (δ_v : ℝ), 0 < δ_v ∧ δ_v ≤ (B v).data.ρ_O ∧
        (∀ x : MPt, (M v).ψ_can x ∈ Metric.ball (0 : Point) δ_v →
          (M v).φ_can ((M v).ψ_can x) = x → x ∈ (B v).data.W_beta ∧ x ∈ (M v).W_can) ∧
        (∀ {ι₁ α₁ : Type} [Fintype α₁]
            (O₁ : IndependentOperatorTuple ι₁)
            (root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0)
            (hO₁ : IsIndependentOperatorObjectV2 Λ O₁)
            (h : CalibratedAffineHom ι₁ (ι v)) (s : FullSpinGroup.Spin),
          let B₁ := β Λ O₁ root₁ hO₁
          let M₁ := Can Λ B₁.gE B₁.hgE
          let h_Can := h4CompAffHom (opToCalibratedAffine O₁) B₁.data.h_betaInv
            (h4CompAffHom (opToCalibratedAffine (O v)) h (B v).data.h_beta)
          IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine (O v))
            (B v).data.ρ_O (M v).E_can (M v).φ_can (M v).ψ_can h s →
          (M v).ψ_can (h.base 0) ∈ Metric.ball (0 : Point) δ_v →
          h_Can.base = h.base ∧
          IsCalibratedAffinePhysicalArrow (opToCalibratedAffine M₁.Q_can) (opToCalibratedAffine (M v).Q_can)
            (B v).data.ρ_O (M v).E_can (M v).φ_can (M v).ψ_can h_Can s ∧
          IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine (M v).Q_can)
            (B v).data.ρ_O (M v).E_can (M v).φ_can (M v).ψ_can
            (h4CompAffHom (opToCalibratedAffine (O v)) h (B v).data.h_beta) s ∧
          IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine (M v).Q_can)
            (B v).data.ρ_O (M v).E_can (M v).φ_can (M v).ψ_can
            (h4CompAffHom (opToCalibratedAffine M₁.Q_can) B₁.data.h_beta h_Can) s ∧
          CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O₁) (opToCalibratedAffine (M v).Q_can)
            (h4CompAffHom (opToCalibratedAffine (O v)) h (B v).data.h_beta, s)
            (h4CompAffHom (opToCalibratedAffine M₁.Q_can) B₁.data.h_beta h_Can, s)) ∧
        (∀ {ι₁ α₁ : Type} [Fintype α₁]
            (O₁ : IndependentOperatorTuple ι₁)
            (root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0)
            (hO₁ : IsIndependentOperatorObjectV2 Λ O₁)
            (h₁ h₂ : CalibratedAffineHom ι₁ (Fin (M v).n_can)) (s : FullSpinGroup.Spin),
          IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine (M v).Q_can)
            (B v).data.ρ_O (M v).E_can (M v).φ_can (M v).ψ_can h₁ s →
          IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine (M v).Q_can)
            (B v).data.ρ_O (M v).E_can (M v).φ_can (M v).ψ_can h₂ s →
          (M v).ψ_can (h₁.base 0) ∈ Metric.ball (0 : Point) δ_v →
          (M v).ψ_can (h₂.base 0) ∈ Metric.ball (0 : Point) δ_v →
          h₁.base =ᶠ[𝓝 (0 : Point)] h₂.base →
          CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O₁) (opToCalibratedAffine (M v).Q_can)
            (h₁, s) (h₂, s)) ∧
        (∀ {ι₁ α₁ γ₁ γ₂ α₂' : Type} [Fintype ι₁] [Fintype α₁] [Fintype γ₁] [Fintype γ₂] [Fintype α₂']
            (O₁ : IndependentOperatorTuple ι₁)
            (root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0)
            (hO₁ : IsIndependentOperatorObjectV2 Λ O₁)
            (f : OpPhysicalComparison ι₁ (ι v))
            (oldO₂_x2 : H4OriginalRootAtEndpointV1 (α := α₂') (O v) (f.affHom.base 0))
            {r1 : MPt → ι₁ → H3ModQ → Prop} {r2 : MPt → ι v → H3ModQ → Prop}
            (C1_f : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ : MPt => O₁) (fun _ => (0 : MPt)) r1)
            (C2_f : H1SlitProjectiveCalibrationAtlasV1 (α := γ₂) (fun _ : MPt => O v) (fun _ => f.affHom.base 0) r2)
            (h_can : CalibratedAffineHom (Fin (Can Λ (β Λ O₁ root₁ hO₁).gE (β Λ O₁ root₁ hO₁).hgE).n_can)
              (Fin (M v).n_can))
            (h0₁ : (0 : MPt) ∈ (Can Λ (β Λ O₁ root₁ hO₁).gE (β Λ O₁ root₁ hO₁).hgE).W_can)
            (hx₂ : (B v).data.h_beta.base (f.affHom.base 0) ∈ (M v).W_can),
          let B₁ := β Λ O₁ root₁ hO₁
          let M₁ := Can Λ B₁.gE B₁.hgE
          (M v).ψ_can (f.affHom.base 0) ∈ Metric.ball (0 : Point) δ_v →
          j6eRootSliceAnchoredTo root₁ C1_f →
          j6eRootSliceAnchoredTo oldO₂_x2 C2_f →
          IsRootedOpPhysicalComparisonV1 O₁ (O v) (B v).data.ρ_O (M v).E_can (M v).φ_can (M v).ψ_can f C1_f C2_f →
          h_can.base 0 = f.affHom.base 0 →
          IsCalibratedAffinePhysicalArrow (opToCalibratedAffine M₁.Q_can) (opToCalibratedAffine (M v).Q_can)
            (B v).data.ρ_O (M v).E_can (M v).φ_can (M v).ψ_can h_can f.spin →
          IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine (M v).Q_can)
            (B v).data.ρ_O (M v).E_can (M v).φ_can (M v).ψ_can
            (h4CompAffHom (opToCalibratedAffine (O v)) f.affHom (B v).data.h_beta) f.spin →
          IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine (M v).Q_can)
            (B v).data.ρ_O (M v).E_can (M v).φ_can (M v).ψ_can
            (h4CompAffHom (opToCalibratedAffine M₁.Q_can) B₁.data.h_beta h_can) f.spin →
          CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O₁) (opToCalibratedAffine (M v).Q_can)
            (h4CompAffHom (opToCalibratedAffine (O v)) f.affHom (B v).data.h_beta, f.spin)
            (h4CompAffHom (opToCalibratedAffine M₁.Q_can) B₁.data.h_beta h_can, f.spin) →
          J6eActualNaturalitySquare Λ O₁ (O v) M₁.Q_can (M v).Q_can
            f root₁ oldO₂_x2 (M₁.oldQ_can 0 h0₁)
            (B v).data.ρ_O (M v).E_can (M v).φ_can (M v).ψ_can
            B₁.data.h_beta (B v).data.h_beta
            ((M v).oldQ_can ((B v).data.h_beta.base (f.affHom.base 0)) hx₂)
            B₁.data.betaLeg (B v).data.betaLeg h_can) := by
    intro v
    have hM := hCan Λ (B v).gE (B v).hgE
    have hB := hβ Λ (O v) (root v) (hO v)
    have hQcan : IsIndependentOperatorObjectV2 Λ (M v).Q_can := hM.2.2.1.2.2.2.2.2.2.1
    rcases hh3a1.2 Can β hCan hβ Λ (O v) (root v) (hO v) with ⟨δ_a, hδa_pos, hδa_le, hδa_W, hAffNat, _⟩
    rcases hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with
      ⟨h0_M, _, hBetaLeg, _⟩
    have hB_tail := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hWbeta_sub : (B v).data.W_beta ⊆ (M v).W_can := hB_tail.2.2.1
    have hρO_pos : 0 < (B v).data.ρ_O := hB_tail.2.2.2.2.2.1
    have hAdmO := hB_tail.2.2.2.2.2.2.2.1
    have hAdmSrc := hB_tail.2.2.2.2.2.2.2.2.1
    have hAdmQ := hB_tail.2.2.2.2.2.2.2.2.2.1
    have hAdmTgt := hB_tail.2.2.2.2.2.2.2.2.2.2
    have hMovB := hB_tail.2.2.2.2.1
    have hMovM := hM.2.2.2.2.2.2.2.2.1
    have hFlatM_an := hM.2.2.2.2.2.2.2.2.2.1
    rcases hh3b.1 Λ (O v) (M v).Q_can (root v) ((M v).oldQ_can 0 h0_M) (B v).gE (M v).hN_can
        (B v).data.ρ_O (M v).E_can (M v).φ_can (M v).ψ_can (B v).data.h_beta (B v).data.h_betaInv
        (B v).data.betaLeg (B v).data.W_beta (M v).f_can (hO v) hQcan (B v).hgE hB.1 hM.2.2.2.2.1
        hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hBetaLeg hB_tail.1 hB_tail.2.1
        (fun x hx =>
          let h1 := hMovB x hx; let h2 := hMovM x (hWbeta_sub hx)
          ⟨h1.1, h1.2.1, h2.1, h2.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
           h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2,
           h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩)
        (fun I z hz => (hFlatM_an I z hz).mono hWbeta_sub)
        hρO_pos hAdmO hAdmSrc hAdmQ hAdmTgt with
      ⟨δ_sq, hδsq_pos, _, _, hBuildSq⟩
    rcases hj6a.2.2.2.2.2 Λ (ι v) (O v) (B v).gE (hO v) hB.1 (B v).hgE with
      ⟨κ_ray, hfin_ray, _, S_ray, _, _, _, _, _, _, hRay_spec⟩
    rcases h83pb.1 Λ κ_ray hfin_ray S_ray hRay_spec.1.1 (B v).gE hRay_spec.1.2.1
        (M v).hN_can (B v).data.ρ_O (M v).E_can (M v).φ_can (M v).ψ_can hAdmQ.1 with
      ⟨ρ_adm, _, _, hRayAdm⟩
    rcases h57.2.1.2 Λ (Fin (M v).n_can) κ_ray hfin_ray (opToCalibratedAffine (M v).Q_can) S_ray (B v).gE
        hQcan.2.2.2.2.2.2.2.2.2.2.2.2.1 hM.2.2.2.2.1 hRay_spec.1.1 hRay_spec.1.2.1
        (M v).hN_can ρ_adm (M v).E_can (M v).φ_can (M v).ψ_can hRayAdm with
      ⟨δ_eq, hδeq_pos, _, _, hEquiv_Q, _⟩
    let δ_v : ℝ := min δ_a (min δ_sq δ_eq)
    have hδv_pos : 0 < δ_v := lt_min hδa_pos (lt_min hδsq_pos hδeq_pos)
    have hδv_le_a : δ_v ≤ δ_a := min_le_left _ _
    have hδv_le_sq : δ_v ≤ δ_sq := (min_le_right _ _).trans (min_le_left _ _)
    have hδv_le_eq : δ_v ≤ δ_eq := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨δ_v, hδv_pos, hδv_le_a.trans hδa_le,
      fun x hb hφψ => hδa_W x (Metric.ball_subset_ball hδv_le_a hb) hφψ, ?_, ?_, ?_⟩
    · intro ι₁ α₁ _ O₁ root₁ hO₁ h s B₁ M₁ h_Can hArr hBall
      have hA := hAffNat O₁ root₁ hO₁ (B v).data.ρ_O h s hρO_pos le_rfl hArr
        (Metric.ball_subset_ball hδv_le_a hBall)
      exact ⟨hA.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2⟩
    · intro ι₁ α₁ _ O₁ root₁ hO₁ h₁ h₂ s hA1 hA2 hb1 hb2 hBaseEq
      have hB₁ := hβ Λ O₁ root₁ hO₁
      rcases hj6a.2.2.2.2.2 Λ ι₁ O₁ (β Λ O₁ root₁ hO₁).gE hO₁ hB₁.1 (β Λ O₁ root₁ hO₁).hgE with
        ⟨κ₁, hfin₁, _, S₁, _, _, _, _, _, _, hRay1⟩
      exact (hEquiv_Q ι₁ κ₁ hfin₁ (opToCalibratedAffine O₁) S₁ (β Λ O₁ root₁ hO₁).gE
        hO₁.2.2.2.2.2.2.2.2.2.2.2.2.1 hB₁.1 hRay1.1.1 hRay1.1.2.1 δ_v hδv_pos hδv_le_eq).2.1
        h₁ h₂ s s (h3e_arrow_radius_shrink hb1 hA1) (h3e_arrow_radius_shrink hb2 hA2) hBaseEq rfl
    · intro ι₁ α₁ γ₁ γ₂ α₂' _ _ _ _ _ O₁ root₁ hO₁ f oldO₂_x2 r1 r2 C1_f C2_f h_can h0₁ hx₂ B₁ M₁
        hBall hAnc1 hAnc2 hfRoot hCan0 hCanArr hTopArr hBotArr hSqGerm
      have hM₁ := hCan Λ B₁.gE B₁.hgE
      have hB₁ := hβ Λ O₁ root₁ hO₁
      have hQcan₁ : IsIndependentOperatorObjectV2 Λ M₁.Q_can := hM₁.2.2.1.2.2.2.2.2.2.1
      rcases hB₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with
        ⟨h0₁', _, hBetaLeg₁, _⟩
      have hOldEq : M₁.oldQ_can 0 h0₁' = M₁.oldQ_can 0 h0₁ := rfl
      exact hBuildSq O₁ M₁.Q_can root₁ (M₁.oldQ_can 0 h0₁) B₁.data.h_beta B₁.data.h_betaInv
        B₁.data.betaLeg f oldO₂_x2 ((M v).oldQ_can ((B v).data.h_beta.base (f.affHom.base 0)) hx₂)
        C1_f C2_f h_can hO₁ hQcan₁ ⟨B₁.gE, B₁.hgE, hB₁.1⟩
        hB₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hB₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hB₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hB₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (hOldEq ▸ hBetaLeg₁) (Metric.ball_subset_ball hδv_le_sq hBall) hAnc1 hAnc2 hfRoot
        hCan0 hCanArr hTopArr hBotArr hSqGerm
  let δ_diag : V → ℝ := fun v => (hVert v).choose
  refine ⟨δ_diag, fun v => ⟨(hVert v).choose_spec.1, (hVert v).choose_spec.2.1⟩, ?_⟩
  intro h_e s_e hEdges
  let h_CanRe : ∀ e : E, CalibratedAffineHom (Fin (M (src e)).n_can) (Fin (M (tgt e)).n_can) :=
    fun e => h4CompAffHom (opToCalibratedAffine (O (src e))) (B (src e)).data.h_betaInv
      (h4CompAffHom (opToCalibratedAffine (O (tgt e))) (h_e e) (B (tgt e)).data.h_beta)
  have hEdgeNat : ∀ e : E,
      (h_CanRe e).base = (h_e e).base ∧
      IsCalibratedAffinePhysicalArrow
        (opToCalibratedAffine (M (src e)).Q_can) (opToCalibratedAffine (M (tgt e)).Q_can)
        ((B (tgt e)).data.ρ_O) ((M (tgt e)).E_can) ((M (tgt e)).φ_can) ((M (tgt e)).ψ_can)
        (h_CanRe e) (s_e e) ∧
      CalibratedAffinePhysicalArrowGermEq
        (opToCalibratedAffine (O (src e))) (opToCalibratedAffine (M (tgt e)).Q_can)
        (h4CompAffHom (opToCalibratedAffine (O (tgt e))) (h_e e) (B (tgt e)).data.h_beta, s_e e)
        (h4CompAffHom (opToCalibratedAffine (M (src e)).Q_can) (B (src e)).data.h_beta (h_CanRe e), s_e e) := by
    intro e
    have hE := (hVert (tgt e)).choose_spec.2.2.2.1 (O (src e)) (root (src e)) (hO (src e))
      (h_e e) (s_e e) (hEdges e).1 (hEdges e).2
    exact ⟨hE.1, hE.2.1, hE.2.2.2.2⟩
  refine ⟨h_CanRe, fun e => ⟨(hEdgeNat e).2.1, (hEdgeNat e).1, (hEdgeNat e).2.2⟩, ?_⟩
  intro v_s v_t k1 k2 v1 e1 base1 spin1 v2 e2 base2 spin2
    hv1s hv1t he1 hb10 hs10 hStep1 hv2s hv2t he2 hb20 hs20 hStep2 b1 s1 b2 s2
  have h4d := hS2.2.2.2.2.2.2.2 src tgt ι O (fun v => (B v).gE) (fun v => (M v).hN_can)
    (fun v => (B v).data.ρ_O) (fun v => (M v).E_can) (fun v => (M v).φ_can) (fun v => (M v).ψ_can)
    h_e s_e
    (fun v =>
      let hBv := hβ Λ (O v) (root v) (hO v)
      ⟨hO v, hBv.1, hBv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
    (fun e => (hEdges e).1)
    v_s v_t k1 k2 v1 e1 base1 spin1 v2 e2 base2 spin2
    hv1s hv1t he1 hb10 hs10 hStep1 hv2s hv2t he2 hb20 hs20 hStep2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro base1' spin1' hb0' hs0' hStep1'
    exact h4d.1.1 base1' spin1' hb0' hs0' (fun i => by
      have h := hStep1' i; rw [(hEdgeNat (e1 i)).1] at h; exact h)
  · intro base2' spin2' hb0' hs0' hStep2'
    exact h4d.1.2 base2' spin2' hb0' hs0' (fun i => by
      have h := hStep2' i; rw [(hEdgeNat (e2 i)).1] at h; exact h)
  · intro hb1Ball hb2Ball α_t1 α_t2 γ₁ γ₂ _ _ _ _ c_p c_q oldO_t1 oldO_t2 r_s r_t Cs Ct1 Ct2
      hcp_b hcp_s hcq_b hcq_s hAncS hAncT1 hAncT2 hCtEq hcpRoot hcqRoot
    have hcp0 : c_p.affHom.base 0 = b1 0 := hcp_b.self_of_nhds
    have hcq0 : c_q.affHom.base 0 = b2 0 := hcq_b.self_of_nhds
    have hcpBall : (M v_t).ψ_can (c_p.affHom.base 0) ∈ Metric.ball (0 : Point) (δ_diag v_t) := by
      rw [hcp0]; exact hb1Ball
    have hcqBall : (M v_t).ψ_can (c_q.affHom.base 0) ∈ Metric.ball (0 : Point) (δ_diag v_t) := by
      rw [hcq0]; exact hb2Ball
    have hcpW := (hVert v_t).choose_spec.2.2.1 (c_p.affHom.base 0) hcpBall hcpRoot.1.2.2.1
    have hcqW := (hVert v_t).choose_spec.2.2.1 (c_q.affHom.base 0) hcqBall hcqRoot.1.2.2.1
    have hBt := hβ Λ (O v_t) (root v_t) (hO v_t)
    have hSky_cp : h4HasLocalSkyModuleDataV1 (O v_t) (c_p.affHom.base 0) :=
      (hBt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (c_p.affHom.base 0) hcpW.1).1
    have hStd_Ct1 : h4RootSliceStandardAtV1 Ct1 := by
      rcases hAncT1.2 with ⟨CtA, old1, hAncA, _, _, hSameA⟩
      exact hCoverAnc.2.2.2.2.2.1 (hO v_t) hSky_cp oldO_t1 CtA hAncA Ct1 old1 hSameA
    have hCoh := h4d.2.1 Cs Ct1 Ct2 hSky_cp hStd_Ct1 hCtEq hcpRoot hcqRoot hcp_b hcp_s hcq_b hcq_s
    refine ⟨?_, hCoh.2⟩
    intro ⟨hb12, hs12⟩
    have hUniq : j6eUniqueCompIsoWithShadow (O v_s) (O v_t) c_p c_q :=
      hh3m1.2.2 Cs Ct1 Cs Ct2 (hO v_s) (hO v_t) hSky_cp hcpRoot hcqRoot (hCoh.1 ⟨hb12, hs12⟩).1
    let h_CanPath : CalibratedAffineHom (Fin (M v_s).n_can) (Fin (M v_t).n_can) :=
      h4CompAffHom (opToCalibratedAffine (O v_s)) (B v_s).data.h_betaInv
        (h4CompAffHom (opToCalibratedAffine (O v_t)) c_p.affHom (B v_t).data.h_beta)
    have hNat_p := (hVert v_t).choose_spec.2.2.2.1 (O v_s) (root v_s) (hO v_s)
      c_p.affHom c_p.spin hcpRoot.1 hcpBall
    have hNat_q := (hVert v_t).choose_spec.2.2.2.1 (O v_s) (root v_s) (hO v_s)
      c_q.affHom c_q.spin hcqRoot.1 hcqBall
    have hSpinEq : c_p.spin = c_q.spin := hcp_s.trans (hs12.trans hcq_s.symm)
    have hBase0Eq : c_p.affHom.base 0 = c_q.affHom.base 0 :=
      hcp0.trans (hb12.self_of_nhds.trans hcq0.symm)
    have h0_s : (0 : MPt) ∈ (M v_s).W_can := (hCan Λ (B v_s).gE (B v_s).hgE).2.2.2.2.2.2.2.1
    have hBeta_t_b : (B v_t).data.h_beta.base = id :=
      hBt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hxt1 : (B v_t).data.h_beta.base (c_p.affHom.base 0) ∈ (M v_t).W_can := by
      rw [hBeta_t_b, id_eq]; exact hcpW.2
    have hxt2 : (B v_t).data.h_beta.base (c_q.affHom.base 0) ∈ (M v_t).W_can := by
      rw [hBeta_t_b, id_eq]; exact hcqW.2
    have hTopQ_base : (h4CompAffHom (opToCalibratedAffine (O v_t)) c_q.affHom (B v_t).data.h_beta).base =
        c_q.affHom.base := by
      funext u; change (B v_t).data.h_beta.base (c_q.affHom.base u) = c_q.affHom.base u
      rw [hBeta_t_b, id_eq]
    have hBotP_base : (h4CompAffHom (opToCalibratedAffine (M v_s).Q_can) (B v_s).data.h_beta h_CanPath).base =
        c_p.affHom.base := by
      funext u; change h_CanPath.base ((B v_s).data.h_beta.base u) = c_p.affHom.base u
      have hBs_b : (B v_s).data.h_beta.base = id :=
        (hβ Λ (O v_s) (root v_s) (hO v_s)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [hBs_b, id_eq, hNat_p.1]
    have hGermQ : CalibratedAffinePhysicalArrowGermEq
        (opToCalibratedAffine (O v_s)) (opToCalibratedAffine (M v_t).Q_can)
        (h4CompAffHom (opToCalibratedAffine (O v_t)) c_q.affHom (B v_t).data.h_beta, c_q.spin)
        (h4CompAffHom (opToCalibratedAffine (M v_s).Q_can) (B v_s).data.h_beta h_CanPath, c_q.spin) :=
      (hVert v_t).choose_spec.2.2.2.2.1 (O v_s) (root v_s) (hO v_s) _ _ c_q.spin
        hNat_q.2.2.1 (hSpinEq ▸ hNat_p.2.2.2.1)
        (by rw [hTopQ_base]; exact hcqBall)
        (by rw [hBotP_base]; exact hcpBall)
        (by rw [hTopQ_base, hBotP_base]; exact hcq_b.trans (hb12.symm.trans hcp_b.symm))
    have hSqP := (hVert v_t).choose_spec.2.2.2.2.2 (O v_s) (root v_s) (hO v_s)
      c_p oldO_t1 Cs Ct1 h_CanPath h0_s hxt1 hcpBall hAncS hAncT1 hcpRoot
      (congrFun hNat_p.1 0) hNat_p.2.1 hNat_p.2.2.1 hNat_p.2.2.2.1 hNat_p.2.2.2.2
    have hSqQ := (hVert v_t).choose_spec.2.2.2.2.2 (O v_s) (root v_s) (hO v_s)
      c_q oldO_t2 Cs Ct2 h_CanPath h0_s hxt2 hcqBall hAncS hAncT2 hcqRoot
      ((congrFun hNat_p.1 0).trans hBase0Eq) (hSpinEq ▸ hNat_p.2.1) hNat_q.2.2.1
      (hSpinEq ▸ hNat_p.2.2.2.1) hGermQ
    refine ⟨hUniq, h_CanPath, h0_s, hxt1, hxt2, ?_, hSqP, hSqQ⟩
    rw [hNat_p.1]; exact hcp_b

end ProjectiveTwistorEinsteinGerms.Cards

end
